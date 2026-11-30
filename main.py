#IMPORTS
from datetime import datetime, timedelta, date, time, timezone           #importovanie potrebných knižníc
import datetime as dt
import math
import numpy as np
import pandas
import re
from PyQt5 import QtWidgets, uic
from PyQt5.QtWidgets import QDialog, QVBoxLayout, QGridLayout, QLabel, QLineEdit, QPushButton, QTableWidgetItem, QFileDialog, QMessageBox, QHeaderView, QCheckBox, QTextEdit
from decimal import *
import matplotlib.pyplot as plt
from matplotlib.backends.backend_qt5agg import FigureCanvasQTAgg as FigureCanvas
from matplotlib.backends.backend_qt5agg import (NavigationToolbar2QT as NavigationToolbar)
from PyQt5.QtGui import QColor, QStandardItem, QStandardItemModel
import ephem
from PyQt5 import QtCore
from PyQt5.QtCore import Qt, QRunnable, QThreadPool, pyqtSignal, QObject, pyqtSlot, QDateTime, QDate, QTime
import matplotlib.dates as mdates
from astropy.coordinates import SkyCoord
import astropy.units as u
from astroquery import simbad
import matplotlib.lines as mlines
from astroquery.mast import Observations
from astropy.io import fits
import os
from astroquery.mast import Tesscut
import pandas as pd
import webbrowser
from selenium import webdriver
from selenium.webdriver.common.by import By
from selenium.webdriver.chrome.options import Options
import pickle
import log.log as log
from astropy.coordinates import SkyCoord, EarthLocation, AltAz
from astropy.time import Time
import csv

#CLASSES
class Location:                                                          #trieda pre lokáciu observatória
    def __init__(self, name, long, lat_deg, altitute, tbz_gmt, obs_code):
        self.name = name
        self.long = long
        self.long_h = float(long)
        self.lat_deg = float(lat_deg)
        self.altitute = float(altitute)
        self.tbz_gmt = int(tbz_gmt)
        self.obs_code = obs_code
        
class Telescope:                                                         #triada pre teleskopy
    def __init__(
        self, instr_abrev, ra, dec, gain, readout_noise, pixel_size,
        ts_diameter, ts_focal_length, fov_ra, fov_dec, pixel_tolerance, obs,
        b, v, r, i, g, z
    ):
        self.instr_abrev = instr_abrev
        self.ra = float(ra)
        self.dec = float(dec)
        self.gain = float(gain)
        self.readout_noise = float(readout_noise)
        self.pixel_size = float(pixel_size)
        self.ts_diameter = float(ts_diameter)
        self.ts_focal_length = float(ts_focal_length)
        self.fov_ra = float(fov_ra)
        self.fov_dec = float(fov_dec)
        self.pixel_tolerance = float(pixel_tolerance)
        self.obs = obs
        self.b = self._convert_bool(b)
        self.v = self._convert_bool(v)
        self.r = self._convert_bool(r)
        self.i = self._convert_bool(i)
        self.g = self._convert_bool(g)
        self.z = self._convert_bool(z)

    def max_mag(self):
        return 2.5 + 5 * math.log10(self.ts_diameter)
    
    @staticmethod
    def _convert_bool(value):
        if isinstance(value, str):
            return value.strip().lower() == "true"
        return bool(value)
 
class Star:                                                              #trieada pre hviezdy
    def __init__(self, name, ra_h, dec_deg, t_zero, period, mag, eclipse_filt=None, brigh_filt=None, pmra=None, pmdec=None, min_start=np.nan):
        
        for i in stars:
            if i.name == name:
                raise IndexError(f"This Star Already Added: {name}")

        self.name = name
        
        # Proper motion
        self.pmra = pmra if pmra is not None else 0
        self.pmdec = pmdec if pmdec is not None else 0

        # Coordinate transformation
        self.ra = float(self._hours_to_h(ra_h))
        self.dec = float(self._deg_to_float(dec_deg))
        self.t_zero = float(t_zero)
        self.E = self.t_zero - 2400000
        self.P = float(period)
        self.mag = float(mag)
        self.ra_str = ra_h
        self.dec_str = dec_deg
        self.h = []
        self.mintimes = []
        self.mintimes2 = []
        self.minstart = min_start
        self.eclipse_filt = str(eclipse_filt) if pd.notna(eclipse_filt) else "None"
        self.brigh_filt = str(brigh_filt) if pd.notna(brigh_filt) else "None"
        
    @staticmethod
    def get_proper_motion_from_simbad(object_name):
        custom_simbad = simbad.Simbad()
        custom_simbad.add_votable_fields('pmra', 'pmdec')
        result_table = custom_simbad.query_object(object_name)

        if result_table is not None and len(result_table) > 0:
            pmra = result_table['PMRA'][0]
            pmdec = result_table['PMDEC'][0]
            return pmra / 3600000.0, pmdec / 3600000.0
        else:
            return 0, 0
    
    def can_be_observed_by_telescope(self, telescope):
        return self.mag <= telescope.max_mag()
    
    def _hours_to_h(self, ra_h):
        global start_date
        try:
            ra_h = float(ra_h)
        except:
            pass
        if isinstance(ra_h, str):
            self.ra_str = ra_h
            ra_h = ra_h.strip()
            if (ra_h.find(":") != -1):
                splitter = ":"
            else:
                ra_h = re.sub(r'\s+', ' ', ra_h)
                splitter = " "
            h, min, sec = ra_h.split(splitter)
            hours_float = (int(h) + int(min)/60 + float(sec)/3600)
            return hours_float/24 + (start_date.year-2000)*self.pmra/360
        else:
            return ra_h + (start_date.year-2000)*self.pmra/360

    def _deg_to_float(self, lat_deg):
        global start_date
        try:
            if lat_deg is None:
                raise ValueError("Declination is None.")
        
            lat_deg = lat_deg.strip() if isinstance(lat_deg, str) else str(lat_deg)
            if ":" in lat_deg:
                splitter = ":"
            elif " " in lat_deg:
                splitter = " "
            else:
                raise ValueError(f"Invalid declination format: {lat_deg}")

            parts = lat_deg.split(splitter)
            if len(parts) != 3:
                raise ValueError(f"Declination string must have three parts: {lat_deg}")

            deg, arcmin, arcsec = parts
            sign = -1 if deg.startswith("-") else 1
            degrees_float = (int(deg) + int(arcmin) / 60 * sign + float(arcsec) / 3600 * sign)

            if not (-90 <= degrees_float <= 90):
                raise ValueError(f"Declination value {degrees_float} is out of valid range (-90 to 90 degrees).")
            pmdec = getattr(self, "pmdec", 0)  # Ensure pmdec exists
            return degrees_float + (start_date.year - 2000) * pmdec
        except Exception as e:
            raise ValueError(f"Error parsing declination: {lat_deg}, Error: {e}")
       
class WorkerSignals(QObject):                                            #trieda pomocných signálov pre pracovníka programu
    finished = pyqtSignal(object)

class Worker(QRunnable):                                                 #trieda pre pracovníka programu
    def __init__(self, function):
        super().__init__()
        self.function = function
        self.signals = WorkerSignals()

    @pyqtSlot()
    def run(self):
        try:
            result = self.function()
            self.signals.finished.emit(result)
        except:
            pass

#DATA LOADING AND CALCULATING
def load():                                                              #načítanie dát z databáz
    global obs_loc
    global star_file
    global observatory_file
    global telescope_file
    global stars
    global telescopes
    global df
    global observatories
    
    dlg.star_table.clearContents()
    df = pd.DataFrame()
    stars = []
    observatories = []
    telescopes = []
    error_star_list = []
    
    # Load stars
    if star_file.endswith(".csv"):
        with open(star_file, "r") as file:
            first_line = file.readline()
            if "," in first_line:
                loaded_data = pd.read_csv(star_file, delimiter=",", on_bad_lines="skip", encoding="utf-8")
            else:
                loaded_data = pd.read_csv(star_file, delimiter=";", on_bad_lines="skip", encoding="utf-8")
        loaded_data.columns = loaded_data.columns.str.strip()
        required_columns = ["s_name", "RA(2000)", "DEC(2000)", "T-ZERO", "period", "normal_mag", "eclipse_filt", "brigh_filt"]
        
        for col in required_columns:
            if col not in loaded_data.columns:
                raise ValueError(f"Column '{col}' is missing from star.csv.")
        loaded_data["eclipse_filt"] = loaded_data["eclipse_filt"].fillna("None")
        loaded_data["brigh_filt"] = loaded_data["brigh_filt"].fillna("None")
        error_star_list = []
        
        for index, row in loaded_data.iterrows():
            sname = row["s_name"] if pd.notna(row["s_name"]) else row.get("l_name", "Unknown")
            sra = row["RA(2000)"]
            sdec = row["DEC(2000)"]
            sT_zero = row["T-ZERO"]
            sP = row["period"]
            seclipse_filt = row["eclipse_filt"]  
            sbrigh_filt = row["brigh_filt"]     

            try:
                sE = sT_zero - 2400000
            except TypeError:
                error_star_list.append(sname)
                continue
            
            if pd.isna(sE) or pd.isna(sP) or pd.isna(sra) or pd.isna(sdec):
                error_star_list.append(sname)
                continue
            smag = row["normal_mag"]
            mintime_start = row.get("Mintime_Start", np.nan)
            
            if any(star.name == sname for star in stars):
                print(f"Duplicate star found: {sname}, skipping...")
                continue
            
            try:
                dec_float = Star._deg_to_float(None, sdec)
                if dec_float is None or not (-90 <= dec_float <= 90):
                    print(f"Skipping star '{sname}' due to invalid declination: {sdec}")
                    error_star_list.append(sname)
                    continue
            except Exception as e:
                print(f"Error parsing declination for star '{sname}': {sdec}, Error: {e}")
                error_star_list.append(sname)
                continue
            try:
                stars.append(Star(sname, sra, sdec, sE, sP, smag, seclipse_filt, sbrigh_filt, min_start=mintime_start))
            except Exception as e:
                print(f"Error adding star '{sname}': {e}")
                error_star_list.append(sname)
                continue

        if len(error_star_list) > 0:
            message_box = QMessageBox()
            message_box.setIcon(QMessageBox.Critical)
            message_box.setWindowTitle("Warning")
            message = "These stars couldn't be added due to information errors: "
            for i in error_star_list:
                message += i + " "
            message_box.setText(message)
            message_box.exec_()
    else:
        raise ValueError("Star file must be .csv")
    
    # Load observatories
    if observatory_file.endswith(".csv"):
        obs_df = pd.read_csv(observatory_file, sep=",")
        for index, row in obs_df.iterrows():
            oname = row["Observatory"]
            olong = row["Longitude"]
            olat = row["Latitude"]
            oaltitute = row["Altitude"]
            otbz_gmt = row["TBZ_GMT"]
            oobs_code = row["Obs_code"]
            observatories.append(Location(oname, olong, olat, oaltitute, otbz_gmt, oobs_code))
        if obs_loc is None:
            obs_loc = observatories[0]
    else:
        raise ValueError("Observatory file must be .txt or .csv")
    
    # Load telescopes
    if telescope_file.endswith(".csv"):
        tel_df = pd.read_csv(telescope_file, sep=",")
        for index, row in tel_df.iterrows():
            tinstr_abrev = row["Instr_abrev"]
            tra = row["RA(NoP)"]
            tdec = row["DEC(NoP)"]
            tgain = row["Gain_e-/ADU"]
            treadout_noise = row["R-outNoise"]
            tpixel_size = row["PxSz(um)"]
            tts_diameter = row["TsDiam(mm)"]
            tts_focal_length = row["TsFocLng(mm)"]
            tfov_ra = row["FoVRA[arcmin]"]
            tfov_dec = row["FoVDEC[arcmin]"]
            tpixel_tolerance = row["pToler[px]"]
            tobs = row["Obs"]
            tb = row["B"]
            tv = row["V"]
            tr = row["R"]
            ti = row["I"]
            tg = row["G"]
            tz = row["Z"]
            telescopes.append(Telescope(tinstr_abrev, tra, tdec, tgain, treadout_noise, tpixel_size, tts_diameter, tts_focal_length,
                                        tfov_ra, tfov_dec, tpixel_tolerance, tobs, tb, tv, tr, ti, tg, tz))
    else:
        raise ValueError("Telescope file must be .txt or .csv")
                
def dataframe_refresh():                                                 #funkcia pre obnovenie tabuľky
    global s
    global min_alt
    global M
    global twilight_start
    global twilight_end
    global observer
    global df
    global columns_active
    
    if 'observer' not in globals() or observer is None:
        observer = ephem.Observer()
        observer.lat = obs_loc.lat_deg
        observer.lon = obs_loc.long_h
        observer.elev = 20

    if "obs" in df.columns:
        df.drop("obs", axis=1, inplace=True)
    if "_mintime_start_h" in df.columns:
        df.drop("_mintime_start_h", axis=1, inplace=True)

    observer.date = f"{start_date.year}/{start_date.month}/{start_date.day} {start_date.hour-obs_loc.tbz_gmt}:{start_date.minute}"
    M = ephem.Moon(observer)
    M.compute(observer)
    stars[-1].ra = stars[-1]._hours_to_h(str(M.ra))
    stars[-1].dec = stars[-1]._deg_to_float(str(M.dec))
    moon_skycoord = SkyCoord(ra=stars[-1].ra * 360 * u.deg, dec=stars[-1].dec * u.deg, frame='icrs')

    fred = ephem.Observer()

    if start_date.hour < 12:
        fred.date = start_date.replace(hour=12) - timedelta(days=1)
    else:
        fred.date = start_date.replace(hour=12)

    fred.lon = str(obs_loc.long_h * -1)
    fred.lat = str(obs_loc.lat_deg)
    fred.elev = 20
    fred.pressure = 0
    fred.horizon = '-18'
    twilight_end = fred.next_rising(ephem.Sun(), use_center=True).datetime() + timedelta(hours=obs_loc.tbz_gmt)
    twilight_start = fred.next_setting(ephem.Sun(), use_center=True).datetime() + timedelta(hours=obs_loc.tbz_gmt)

    times = []
    if start_date > twilight_start:
        current_time = start_date
    else:
        current_time = twilight_start

    while current_time < twilight_end:
        times.append(current_time)
        current_time += timedelta(minutes=1)

    for star in stars:
        gst, jd = gst_jd_calculator(start_date)
        h = h_calculator(start_date, star)
        if not hasattr(star, '_warning_printed'):
            star._warning_printed = False
        if not star.P or star.P == 0:
            if not star._warning_printed:
                print(f"Warning: Star '{star.name}' has an invalid period: {star.P}. Skipping phase calculation.")
                star._warning_printed = True
            ph = np.nan
            continue
        else:
            ph = ((jd - star.E) / star.P) % 1

        star.mintimes = []
        star.countable_mintimes = []
        time = start_date
        ph = ((jd - star.E) / star.P) % 1
        while time > twilight_start - timedelta(hours=5):
            time -= timedelta(hours=(ph) * star.P * 24)
            ph = 1
            if time > twilight_start - timedelta(hours=5):
                star.mintimes.append(time)
        ph = ((jd - star.E) / star.P) % 1
        time = start_date
        while time < twilight_end + timedelta(hours=5):
            time += timedelta(hours=(1 - ph) * star.P * 24)
            ph = 0
            if time < twilight_end + timedelta(hours=5) and time > twilight_start - timedelta(hours=5):
                star.mintimes.append(time)

        star.mintimes2 = []
        star.countable_mintimes2 = []
        time = start_date
        ph = ((jd - star.E) / star.P) % 1 + .5
        while time > twilight_start - timedelta(hours=5):
            time -= timedelta(hours=(ph) * star.P * 24)
            ph = 1
            if time > twilight_start - timedelta(hours=5):
                star.mintimes2.append(time)
        ph = ((jd - star.E) / star.P) % 1 + .5
        time = start_date
        while time < twilight_end + timedelta(hours=5):
            time += timedelta(hours=(1 - ph) * star.P * 24)
            ph = 0
            if time < twilight_end + timedelta(hours=5) and time > twilight_start - timedelta(hours=5):
                star.mintimes2.append(time)

        if mst != 0:
            for m in star.mintimes:
                if star.minstart is not None and isinstance(star.minstart, (int, float)) and not np.isnan(star.minstart):
                    mintime_9 = m - timedelta(minutes=star.minstart)
                else:
                    mintime_9 = m - timedelta(minutes=mst)
                if mintime_9 > start_date:
                    if h_calculator(mintime_9, star) > min_alt:
                        mintime = m
                        if h_calculator(mintime, star) > min_alt:
                            if star.minstart is not None and isinstance(star.minstart, (int, float)) and not np.isnan(star.minstart):
                                mintime_11 = m + timedelta(minutes=star.minstart)
                            else:
                                mintime_11 = m + timedelta(minutes=mst)
                            if mintime_11 < twilight_end and h_calculator(mintime_11, star) > min_alt and mintime_9 > twilight_start:
                                observable = True
                                break

            else:
                for m in star.mintimes:
                    if mintime_9 > start_date:
                        if star.minstart is not None and isinstance(star.minstart, (int, float)) and not np.isnan(star.minstart):
                            mintime_9 = m - timedelta(minutes=star.minstart)
                        else:
                            mintime_9 = m - timedelta(minutes=mst)
                        mintime = m
                        if star.minstart is not None and isinstance(star.minstart, (int, float)) and not np.isnan(star.minstart):
                            mintime_11 = m + timedelta(minutes=star.minstart)
                        else:
                            mintime_11 = m + timedelta(minutes=mst)
                        observable = False
                        break
                else:
                    mintime_9 = start_date + timedelta(days=1)
                    mintime = start_date + timedelta(days=1)
                    mintime_11 = start_date + timedelta(days=1)
                    observable = False
        else:
            for m in star.mintimes:
                mintime_9 = m - timedelta(minutes=mst)
                mintime = m
                mintime_11 = m + timedelta(minutes=mst)

            for t in times:
                if h_calculator(t, star) > min_alt:
                    observable = True
                    break
            else:
                observable = False

        ph = ((jd - star.E) / star.P) % 1

        if star.name == "moon":
            dlg.moon_phase.setText(f"%{M.phase:.2f}")
        else:
            df.loc[star.name, "Star Name"] = star.name
            if columns_active[0]:
                df.loc[star.name, "Cur Altitude"] = round(h, 3)
            elif "Cur Altitude" in df.columns:
                df.drop("Cur Altitude", axis=1, inplace=True)
            if columns_active[1]:
                df.loc[star.name, "Cur Phase"] = round(ph, 3)
            elif "Cur Phase" in df.columns:
                df.drop("Cur Phase", axis=1, inplace=True)
            min_time_start = mintime_9
            min_time_min = mintime
            min_time_end = mintime_11
            if columns_active[2]:
                df.loc[star.name, "Period"] = f"{star.P:.4f}"
            elif "Period" in df.columns:
                df.drop("Period", axis=1, inplace=True)
            if columns_active[3]:
                df.loc[star.name, "Start"] = f"{min_time_start.hour:02d}:{min_time_start.minute:02d}"
            elif "Start" in df.columns:
                df.drop("Start", axis=1, inplace=True)
            if columns_active[4]:
                df.loc[star.name, "End"] = f"{min_time_end.hour:02d}:{min_time_end.minute:02d}"
            elif "End" in df.columns:
                df.drop("End", axis=1, inplace=True)
            if columns_active[5]:
                df.loc[star.name, "Mintime"] = f"{min_time_min.hour:02d}:{min_time_min.minute:02d}"
            elif "Mintime" in df.columns:
                df.drop("Mintime", axis=1, inplace=True)
            if columns_active[6]:
                df.loc[star.name, "Mag"] = star.mag
            elif "Mag" in df.columns:
                df.drop("Mag", axis=1, inplace=True)
            if columns_active[7]:
                df.loc[star.name, "Eclip Filt"] = star.eclipse_filt
            elif "Eclip Filt" in df.columns:
                df.drop("Eclip Filt", axis=1, inplace=True)
            if columns_active[8]:
                df.loc[star.name, "Bright Filt"] = star.brigh_filt
            elif "Bright Filt" in df.columns:
                df.drop("Bright Filt", axis=1, inplace=True)
            star_skycoord = SkyCoord(ra=star.ra * 360 * u.deg, dec=star.dec * u.deg, frame='icrs')
            if columns_active[7]:
                df.loc[star.name, "Mintime Alt"] = int(round(h_calculator(min_time_min, star)))
            elif "Mintime Alt" in df.columns:
                df.drop("Mintime Alt", axis=1, inplace=True)
            if columns_active[8]:
                df.loc[star.name, "Moon Distance"] = int(str(star_skycoord.separation(moon_skycoord)).split("d")[0])
            elif "Moon Distance" in df.columns:
                df.drop("Moon Distance", axis=1, inplace=True)
                
            try:
                starcsv = pd.read_csv("star.csv")
                starcsv['last_observ'] = pd.to_datetime(starcsv['last_observ'], errors='coerce')
                starcsv['remind'] = pd.to_datetime(starcsv['remind'], errors='coerce')
                sname = star.name if pd.notna(star.name) else star.long_name
                star_record = starcsv[(starcsv['s_name'] == sname) | (starcsv['l_name'] == sname)]
                if columns_active[9]:
                    if not star_record.empty:
                        last_observ_date = star_record.iloc[0]['last_observ']
                        if pd.notna(last_observ_date):
                            df.loc[star.name, "Last Log"] = last_observ_date.strftime('%Y-%m-%d %H:%M:%S')
                        else:
                            df.loc[star.name, "Last Log"] = "Invalid Date"
                    else:
                        df.loc[star.name, "Last Log"] = "Never"
                elif "Last Log" in df.columns:
                    df.drop("Last Log", axis=1, inplace=True)
                if columns_active[10]:
                    if not star_record.empty:
                        remind_date = star_record.iloc[0]['remind']
                        if pd.notna(remind_date):
                            df.loc[star.name, "Reminder"] = remind_date.strftime('%Y-%m-%d %H:%M:%S')
                        else:
                            df.loc[star.name, "Reminder"] = "Invalid Date"  
                    else:
                        df.loc[star.name, "Reminder"] = "None"
                elif "Reminder" in df.columns:
                    df.drop("Reminder", axis=1, inplace=True)
            except Exception as e:
                df.loc[star.name, "Last Log"] = f"Error: {str(e)}"
                df.loc[star.name, "Reminder"] = f"Error: {str(e)}"
            if observable:
                tel_index = dlg.telescope_select.currentIndex()
                telescope = get_tel(obs_loc.obs_code, telescopes)[tel_index]
                if star.can_be_observed_by_telescope(telescope):
                    df.loc[star.name, "obs"] = 1
                else:
                    df.loc[star.name, "obs"] = 0
            else:
                df.loc[star.name, "obs"] = 0
            df.loc[star.name, "_mintime_start_h"] = round((min_time_start.day - start_date.day + (min_time_start.hour - start_date.hour) / 24 + (min_time_start.minute - start_date.minute) / 24 / 60), 4)

def add_moon():                                                          #pridanie mesiaca do zoznamu hviezd
    global stars
    observer = ephem.Observer()
    observer.lat = obs_loc.lat_deg
    observer.lon = obs_loc.long_h
    observer.date = f"{start_date.year}/{start_date.month}/{start_date.day} {start_date.hour}:{start_date.minute}"
    M = ephem.Moon(observer)
    M.compute(observer)
    
    stars.append(
        Star(
            name="moon",        
            ra_h=str(M.ra),  
            dec_deg=str(M.dec), 
            t_zero=60099.65417,
            period=29.530588,   
            mag=0,            
            pmra=0,             
            pmdec=0             
        )
    )
 
#DATE AND TIME CALCULATING   
def get_julian_datetime(date):                                           #výpočet juliánskeho dátumu
    if not isinstance(date, dt.datetime):
        raise TypeError('Invalid type for parameter "date" - expecting datetime')
    elif date.year < 1801 or date.year > 2099:
        raise ValueError('Datetime must be between year 1801 and 2099')
    date = datetime(date.year, date.month, date.day)
    julian_datetime = 367 * date.year - int((7 * (date.year + int((date.month + 9) / 12.0))) / 4.0) + int((275 * date.month) / 9.0) + date.day + 1721013.5 + (date.hour + date.minute / 60.0 + date.second / math.pow(60, 2)) / 24.0 - 0.5 * math.copysign(1, 100 * date.year + date.month - 190002.5) + 0.5
    return julian_datetime - 2400000

def hours_to_days(hour=0, minute=0, seconds=0):                          #konverzia hodín na dni
    d = hour + minute/60 + seconds/3600
    return d/24

def gst_jd_calculator(time):                                             #výpočet strednej slnečnej doby a juliánskeho dátumu
    if time.hour < 12:
        jd_ut = get_julian_datetime(time) - 1
    else:
        jd_ut = get_julian_datetime(time)
    T = (jd_ut-15020)/36525
    gst_ut = (((0.276919398)+100.0021359*T+0.000001075*T**2)-int(0.276919398+100.0021359*T+0.000001075*T**2))*24
    
    tbz = time
    ut = tbz - timedelta(hours = obs_loc.tbz_gmt)
    if ut.hour >= 0 and ut.hour < 9:
        mult = 1
    else:
        mult = 0
    gst = gst_ut + (hours_to_days(ut.hour+24*mult, ut.minute, ut.second)*24*1.002737908)
    jd = jd_ut + hours_to_days(ut.hour+24*mult + ut.minute/60 + ut.second/3600)
    return gst, jd

def h_calculator(t, star):                                               #výpočet výšky hviezdy nad obzorom
    global s
    global times
    global min_alt
    global M
    
    gst, jd = gst_jd_calculator(t)
    LST = (gst - obs_loc.long_h/15)/24
    
    if math.copysign(1, LST - star.ra) == -1:
        HA = abs((LST-star.ra) - math.trunc(LST-star.ra))
    elif ((LST-star.ra)-math.trunc(LST-star.ra))*24>12:
        HA = 1-((LST-star.ra) - math.trunc(LST-star.ra))
    else:
        HA = (LST-star.ra) - math.trunc(LST-star.ra)
    if math.copysign(1, LST - star.ra) == -1:
        sign_HA = -1
    elif ((LST - star.ra)-math.trunc(LST - star.ra))*24>12:
        sign_HA = -1
    else:
        sign_HA = 1
    HA = abs((LST-star.ra) - math.trunc(LST-star.ra))
    h = math.degrees(math.asin(math.sin(math.radians(obs_loc.lat_deg))*math.sin(math.radians(star.dec))+math.cos(math.radians(obs_loc.lat_deg))*
                            math.cos(math.radians(star.dec))*math.cos(math.radians(HA*15*sign_HA*24))))
    return h

#MENU
def load_stars():                                                        #načítanie hviezd z vlastného súboru 
    global star_file
    star_file_old = star_file
    options = QFileDialog.Options()
    options |= QFileDialog.DontUseNativeDialog 
    file_dialog = QFileDialog()
    file_dialog.setOptions(options)
    file_dialog.setFileMode(QFileDialog.ExistingFile)
    
    if file_dialog.exec_():
        selected_files = file_dialog.selectedFiles()
        star_file = selected_files[0]
        try:
            load()
            deselect_button_clicked()
        except Exception as e:
            print(e)
            message_box = QMessageBox()
            message_box.setIcon(QMessageBox.Critical)
            message_box.setWindowTitle("Error")
            message_box.setText(str(e))
            message_box.exec_()
            star_file = star_file_old
            load()
        settings_changed()
        add_moon()
        refresh()
    
def load_observatories():                                                #načítanie observatórií z vlastného súboru
    global observatory_file
    observatory_file_old = observatory_file
    options = QFileDialog.Options()
    options |= QFileDialog.DontUseNativeDialog 
    file_dialog = QFileDialog()
    file_dialog.setOptions(options)
    file_dialog.setFileMode(QFileDialog.ExistingFile)
    
    if file_dialog.exec_():
        selected_files = file_dialog.selectedFiles()
        observatory_file = selected_files[0]
        try:
            load()
        except:
            message_box = QMessageBox()
            message_box.setIcon(QMessageBox.Critical)
            message_box.setWindowTitle("Error")
            message_box.setText("Observatory file couldn't be loaded")
            message_box.exec_()
            observatory_file = observatory_file_old
            load()
        settings_changed()
        add_moon()
        refresh()

def load_telescopes():                                                   #načítanie teleskopov z vlastného súboru
    global telescope_file
    telescope_file_old = telescope_file
    options = QFileDialog.Options()
    options |= QFileDialog.DontUseNativeDialog 
    file_dialog = QFileDialog()
    file_dialog.setOptions(options)
    file_dialog.setFileMode(QFileDialog.ExistingFile)
    
    if file_dialog.exec_():
        selected_files = file_dialog.selectedFiles()
        telescope_file = selected_files[0]
        try:
            load()
        except:
            message_box = QMessageBox()
            message_box.setIcon(QMessageBox.Critical)
            message_box.setWindowTitle("Error")
            message_box.setText("Telescope file couldn't be loaded")
            message_box.exec_()
            telescope_file = telescope_file_old
            load()
        settings_changed()
        add_moon()
        refresh()
 
#GENERAL FUNCTIONS
def close_dialog(close_event):                                           #zatvorenie dialógového okna
    refresh()
   
def back(dialog):                                                        #tlačidlo "Späť" pre návrat z dialógového okna
    dialog.close()

def settings_changed():                                                  #zmena nastavení v súbore settings.dat
    global columns_active
    if os.path.exists("settings.dat"):
        os.remove("settings.dat")
    selected_text = dlg.observatory_select.currentIndex()
    selected_scope = dlg.telescope_select.currentIndex()
    settings = {
    'star_file': star_file,
    'observatory_file': observatory_file,
    'telescope_file': telescope_file,
    'mst': mst,
    'min_alt': min_alt,
    'selected_obs': selected_text,
    'selected_tel': selected_scope,
    'columns_active':columns_active
    }
    with open('settings.dat', 'wb') as file:
        pickle.dump(settings, file)
    
#DATE AND TIME       
def date_changed(datetype, value):                                       #zmena dátumu
    global start_date
    global day_changed
    if day_changed == True:
        if datetype==0:
            if value - start_date.day == 1:
                start_date += timedelta(days=1)
                correct_date()
            elif value - start_date.day == -1:
                start_date -= timedelta(days=1)
                correct_date()
            else:
                try:
                    start_date = start_date.replace(day=value)
                except:
                    correct_date()
        elif datetype==1:
            if value - start_date.month == 1:
                start_date += timedelta(days=30)
                correct_date()
            elif value - start_date.month == -1:
                start_date -= timedelta(days=30)
                correct_date()
            else:
                try:
                    start_date = start_date.replace(month=value)
                except:
                    correct_date()
        elif datetype==2:
            if 1930 < value < 2050:
                try:
                    start_date = start_date.replace(year=value)
                    correct_date()
                except:
                    start_date.replace(year=value, day=start_date.day-1)
                    correct_date()
        elif datetype==3:
            if value - start_date.hour == 1:
                start_date += timedelta(hours=1)
                correct_date()
            elif value - start_date.hour == -1:
                start_date -= timedelta(hours=1)
                correct_date()
            else:
                try:
                    start_date = start_date.replace(hour=value)
                except:
                    correct_date()
        elif datetype==4:
            if value - start_date.minute == 1:
                start_date += timedelta(minutes=1)
                correct_date()
            elif value - start_date.minute == -1:
                start_date -= timedelta(minutes=1)
                correct_date()
            else:
                try:
                    start_date = start_date.replace(minute=value)
                except:
                    correct_date()
        refresh()
        
def year_changed_f():                                                    #zmena roka
    if 1930 < int(dlg.sdy.text()) < 2050:
        pass
    else:
        correct_date()
    
def correct_date():                                                      #výpočet správneho/aktuálneho dátumu 
    global day_changed
    day_changed = False
    dlg.sdd.setValue(start_date.day)
    dlg.sdm.setValue(start_date.month)
    dlg.sdy.setValue(start_date.year)
    dlg.sdhour.setValue(start_date.hour)
    dlg.sdmin.setValue(start_date.minute)
    day_changed = True

def go_time(given_time):                                                 #zmena dátumu a času na aktuálny
    global start_date
    global twilight_start
    if given_time == "now":
        start_date = datetime.now().replace(second=0)
        correct_date()
        refresh()
        return
            
    desired_time = time(twilight_start.hour, 0, 0)
    start_date = datetime.combine(start_date, desired_time)
    correct_date()
    refresh()

#STAR TABLE / DROPDOWN MENU
def refresh():                                                           #obnova tabuľky hviezd
    global df
    global M
    global start_date
    global observer
    global telescopes
    
    moon_index = next((index for index, star in enumerate(stars) if star.name == "moon"), None)
    if moon_index is not None:
        stars.append(stars.pop(moon_index))
    
    sorted_column_index = dlg.star_table.horizontalHeader().sortIndicatorSection()
    sort_order = dlg.star_table.horizontalHeader().sortIndicatorOrder()
    dlg.star_table.horizontalHeader().setSortIndicator(-1, Qt.AscendingOrder)
    selected_items = dlg.star_table.selectedItems()
    
    if selected_items:
        selected_row = dlg.star_table.selectedItems()[0].row()
        selected_star = dlg.star_table.item(selected_row,0).text()
    else:
        selected_star = None
    
    dataframe_refresh()
    nrows, ncols = df.shape
    if not df.empty:
        df = df.sort_values(by = ["obs", "_mintime_start_h"], ascending=[False, True])
        dlg.star_table.setColumnCount(len(df.columns)-2)
        dlg.star_table.setRowCount(len(df))
        dlg.star_table.setHorizontalHeaderLabels(df.columns)
        header = dlg.star_table.horizontalHeader()  
        header.setSectionResizeMode(0, QHeaderView.Stretch)

    max_len = []
    for row in df:
        l = 0
        for i in df[row].values:
            if len(str(i)) > l:
                l = len(str(i))
        if (len(row) > l):
            l = len(row)
        max_len.append(l)
    for i in range(len(df.columns)):
        dlg.star_table.setColumnWidth(i, max_len[i]*9)

    for row, row_data in enumerate(df.values):
        for col, cell_data in enumerate(row_data):
            item = QTableWidgetItem(str(df.iloc[row, col]))
            if isinstance(cell_data, (int, float)):
                item.setData(Qt.EditRole, float(cell_data))
            dlg.star_table.setItem(row, col, item)
            if df.iloc[row]["obs"] == 1:
                item.setBackground(QColor("light green"))
            else:
                item.setBackground(QColor(255, 192, 192))
            
    
    if selected_star is not None:
        for row in range(dlg.star_table.rowCount()):
            item_text = dlg.star_table.item(row, 0).text()
            if item_text == selected_star:
                on_cell_clicked(row, 0)
                break
            
    if sort_order == 0:
        dlg.star_table.horizontalHeader().setSortIndicator(sorted_column_index, Qt.AscendingOrder)
    else:
        dlg.star_table.horizontalHeader().setSortIndicator(sorted_column_index, Qt.DescendingOrder)

def on_cell_double_clicked(item):                                        #funkcia pre zobrazenie okna s informáciami o hviezde - MONTH.UI
    global star_for_month
    
    found = 1
    month_min_altitude.setText(str(min_alt)) 
    row = dlg.star_table.selectedItems()[0].row()
    star_name = dlg.star_table.item(row, 0).text()
    for i in stars:
        if i.name == star_name:
            star_for_month = i
            break
    else:
        found = 0
    if found == 1:
        month_refresh()
        month.show()
        month.activateWindow()

def on_item_selection_changed():                                         #zmena výberu hviezdy v tabuľke
     selected_items = dlg.star_table.selectedItems()
     if selected_items:
         dlg.clear_button.setDisabled(False)
         dlg.star_page_button.setDisabled(False)
     else:
         dlg.clear_button.setDisabled(True)
         dlg.star_page_button.setDisabled(True) 

def observatory_selected(index):                                         #výber observatória z dropdown menu
    global obs_loc
    
    selected_text = dlg.observatory_select.currentIndex()
    obs_window.obs_gmt.setText("+" + str(obs_loc.tbz_gmt))
    obs_loc = observatories[selected_text]
    if(str(obs_loc.tbz_gmt)[0] != "-"):
        dlg.gmt_text.setText(f"GMT: +{obs_loc.tbz_gmt}")
    else:
        dlg.gmt_text.setText(f"GMT: {obs_loc.tbz_gmt}")
    tel_combobox(index)
    settings_changed()
    refresh()
    
def get_tel(obs_code, telescopes):                                       #výber teleskopov na základe aktívneho observatória
    return [tel for tel in telescopes if tel.obs == obs_code]

def tel_combobox(obs_index):                                             #výber teleskopu z dropdown menu
    selected_obs = observatories[obs_index]
    telmodel = QStandardItemModel()
    for telescope in get_tel(selected_obs.obs_code, telescopes):
        telitem = QStandardItem(telescope.instr_abrev)
        telitem.setTextAlignment(Qt.AlignCenter)
        telmodel.appendRow(telitem)
    dlg.telescope_select.setModel(telmodel)

#MAX-MIN LABELS  
def msp_changed():                                                       #zmena minimálneho času začiatku pozorovania
    global mst
    text = dlg.min_start_period_input.text()
    try:
        msp = float(text)
        if msp >= 1000:
            raise ValueError("Msp can't be more than 1")
        elif msp < 0:
            raise ValueError("Msp can't be less than 0")
        else:
            mst = msp
        settings_changed()
        refresh()
    except:
        dlg.min_start_period_input .setText("40")

def min_alt_changed():                                                   #zmena minimálnej výšky nad obzorom
    global min_alt
    try:
        ma = float(dlg.min_altitude.text())
        if ma < 0:
            raise ValueError("Min altitude can't be less than 0")
        elif ma > 90:
            raise ValueError("Min altitude can't be more than 90")
        else:
            min_alt = ma
            refresh()
        settings_changed()
    except:
        dlg.min_altitude.setText("30")

#COLUMNS ACTIVE AND SORTING
def columns_clicked():                                                   #zobrazenie dialógového okna pre výber stĺpcov do tabuľky hviezd
    global columns_active
    global columns_active_old
    global col_dialog
    
    columns_active_old = columns_active
    col_dialog = QDialog()
    col_dialog.setWindowTitle('Select Columns')
    layout = QVBoxLayout()
    checkboxes = []
    current_alt_checkbox = QCheckBox('Current Altitude', col_dialog)
    layout.addWidget(current_alt_checkbox)
    checkboxes.append(current_alt_checkbox)
    current_phase_checkbox = QCheckBox('Current Phase', col_dialog)
    layout.addWidget(current_phase_checkbox)
    checkboxes.append(current_phase_checkbox)
    period_checkbox = QCheckBox('Period', col_dialog)
    layout.addWidget(period_checkbox)
    checkboxes.append(period_checkbox)
    min_time_start_checkbox = QCheckBox('Min Time Start', col_dialog)
    layout.addWidget(min_time_start_checkbox)
    checkboxes.append(min_time_start_checkbox)
    min_time_end_checkbox = QCheckBox('Min Time End', col_dialog)
    layout.addWidget(min_time_end_checkbox)
    checkboxes.append(min_time_end_checkbox)
    min_time_checkbox = QCheckBox('Min Time', col_dialog)
    layout.addWidget(min_time_checkbox)
    checkboxes.append(min_time_checkbox)
    mag_checkbox = QCheckBox('Magnitude', col_dialog)
    layout.addWidget(mag_checkbox)
    checkboxes.append(mag_checkbox)
    mintime_h_checkbox = QCheckBox('Altitude At Mintime', col_dialog)
    layout.addWidget(mintime_h_checkbox)
    checkboxes.append(mintime_h_checkbox)
    moon_distance_checkbox = QCheckBox('Moon Distance', col_dialog)
    layout.addWidget(moon_distance_checkbox)
    checkboxes.append(moon_distance_checkbox)
    last_log_checkbox = QCheckBox('Last Log', col_dialog)
    layout.addWidget(last_log_checkbox)
    checkboxes.append(last_log_checkbox)
    reminder_checkbox = QCheckBox('Reminder', col_dialog)
    layout.addWidget(reminder_checkbox)
    checkboxes.append(reminder_checkbox)
    
    for i, checkbox in enumerate(checkboxes):
        checkbox.setChecked(columns_active[i])
        checkbox.stateChanged.connect(lambda state, checkbox=checkbox, i=i: on_checkbox_state_changed(checkbox, columns_active, i))

    save_button = QPushButton('Save', col_dialog)
    cancel_button = QPushButton('Cancel', col_dialog)
    save_button.clicked.connect(columns_save_clicked)
    cancel_button.clicked.connect(columns_cancel_clicked)
    layout.addWidget(save_button)
    layout.addWidget(cancel_button)
    col_dialog.setLayout(layout)
    result = col_dialog.exec_()
        
def on_checkbox_state_changed(checkbox, columns_active, checkbox_index): #zakliknutie aktívnych a neaktívnych stĺpcov v dialógovom okne
    columns_active[checkbox_index] = checkbox.isChecked()

def columns_save_clicked():                                              #uloženie zmien v dialógovom okne pre výber stĺpcov
    col_dialog.accept()
    settings_changed()
    refresh()

def columns_cancel_clicked():                                            #zrušenie zmien v dialógovom okne pre výber stĺpcov
    global columns_active_old
    global columns_active
    columns_active = columns_active_old
    col_dialog.reject()
    settings_changed()
    refresh()
      
def sorting_changed():                                                   #zmena zobrazenia stĺpcov v tabuľke hviezd
    sorting = dlg.sorting_combobox.currentText()
    if sorting == "Sorting: Standard":
        dlg.star_table.setSortingEnabled(False)
    else:
        dlg.star_table.setSortingEnabled(True)
    refresh()
 
#GRAPH FUNCTIONS
def moon_h_calculator(times):                                            #výpočet výšky mesiaca nad obzorom
    hs_moon = []
    for t in times:
        M = ephem.Moon(observer)
        M.compute(observer)
        stars[-1].ra = stars[-1]._hours_to_h(str(M.ra))
        stars[-1].dec = stars[-1]._deg_to_float(str(M.dec))
        hs_moon.append(h_calculator(t, stars[-1]))
    return hs_moon

def time_h_plot(star_name):                                              #vykreslenie grafu výšky hviezdy nad obzorom
    global s
    global min_alt
    global twilight_start
    global twilight_end
    
    times = []
    
    delta = timedelta(minutes=1)
    t = twilight_start - timedelta(hours=2)
    while t <= twilight_end + timedelta(hours=2):
        times.append(t)
        t += delta
        
    for i in stars:
        if i.name == star_name:
            plotting_star = i
            break
    else:
        ValueError("Couldn't find star")
        
    fig, ax = plt.subplots()
    hs = [h_calculator(time, plotting_star) for time in times]
    hs_moon = moon_h_calculator(times)
    
    ax.plot(times, hs, "r-", label="Hviezda")
    ax.plot(times, hs_moon, "k--", linewidth=1, label="Mesiac")
    ax.axhline(y=min_alt, color='b', linestyle='-', label="Minimálna výška")

    for i in plotting_star.mintimes:
        mintime1 = np.datetime64(i)
        ax.axvline(x=mintime1, color="g", alpha=.4)
    for i in plotting_star.mintimes2:
        mintime2 = np.datetime64(i)
        ax.axvline(x=mintime2, color="y", alpha=.4)
    all_min_times = np.append(plotting_star.mintimes, plotting_star.mintimes2)
    ax2 = ax.secondary_xaxis("top")
    ax2.tick_params(axis="x", color="red")
    ax2.set_xticks([*all_min_times], minor=False)
    min_labels = [f"{t.hour:02d}:{t.minute:02d}" for t in all_min_times]
    ax2.set_xticklabels(min_labels)
    ax2.tick_params(labelsize=8)  
    ax2.set_xlabel("Čas minima")
    ax.set_ylabel("Výška nad obzorom")
    ax.set_xlabel("Čas")
    ax.axvline(twilight_start, color="m", linestyle="--")
    ax.axvline(twilight_end, color="m", linestyle="--")
    bx = plt.gca()
    bx.xaxis.set_major_locator(mdates.AutoDateLocator())
    bx.xaxis.set_major_formatter(mdates.DateFormatter('%H:%M'))
    bx.tick_params(axis='x', labelsize=8)
    ax.set_ylim(0, 90)
    ax.set_xlim(twilight_start - timedelta(minutes=30), twilight_end + timedelta(minutes=30))
    
    for i in plotting_star.mintimes:
        if ~np.isnan(plotting_star.minstart):
            som = i - timedelta(minutes=plotting_star.minstart)
            eom = i + timedelta(minutes=plotting_star.minstart)
        else:
            som = i - timedelta(minutes=mst)
            eom = i + timedelta(minutes=mst)
        x = som + np.arange(10) * (eom - som) / (10 - 1)
        y_min = -200
        y_max = 200
        plt.fill_between(x, y_min, y_max, color='gray', alpha=0.3)
        
    current_h = h_calculator(start_date, plotting_star)
    ax.plot(start_date, current_h, 'go', label="Aktuálny čas") 
    dlg.star_name.setText(star_name)
    
    if legend:
        mintime1_legend = mlines.Line2D([], [], color='g', alpha=.4, label="Primárne Minimum", linestyle='-')
        mintime2_legend = mlines.Line2D([], [], color='y', alpha=.4, label="Sekundárne Minimum", linestyle='-')
        night_legend = mlines.Line2D([], [], color='m', alpha=.4, label="Začiatok/Koniec Noci", linestyle='--')
        plt.legend()
        handles, labels = ax.get_legend_handles_labels()
        handles.append(mintime1_legend)
        handles.append(mintime2_legend)
        handles.append(night_legend)
        plt.legend(handles=handles)

    if dlg.graph_layout.count() == 0:
        canvas = FigureCanvas(fig)
        dlg.graph_layout.addWidget(canvas)
        toolbar = NavigationToolbar(canvas, dlg.graph_grid)
        dlg.graph_layout.addWidget(toolbar)
    else:
        while dlg.graph_layout.count():
            item = dlg.graph_layout.takeAt(0)
            widget = item.widget()
            if widget:
                widget.deleteLater()
        canvas = FigureCanvas(fig)
        dlg.graph_layout.addWidget(canvas)
        toolbar = NavigationToolbar(canvas, dlg.graph_grid)
        dlg.graph_layout.addWidget(toolbar)

    plt.close()

def plot_lightcurve(result):                                             #vykreslenie grafu TESS lightcurve
    global monthing_star
    if not result:
        dlg.async_label.setText(f"{monthing_star} has no TESS lightcurve")
        return
    tess_times = result[0]
    tess_sap_flux = result[1]
    tess_sap_flux_err = result[2]
    tess_t = result[3]
    plotting_star_tess = result[4]
    if monthing_star == plotting_star_tess.name and int(dlg.graph_layout.count()) < 4:
        fig, ax = plt.subplots()
        ax.plot(tess_times, tess_sap_flux, "r.")
        ax.set_xlim(min(tess_t), max(tess_t))
        ax.set_xlabel("Fáza")
        ax.set_ylabel("Jasnosť")
        canvas = FigureCanvas(fig)
        dlg.graph_layout.addWidget(canvas)
        toolbar = NavigationToolbar(canvas)
        dlg.graph_layout.addWidget(toolbar)
        dlg.async_label.setText(f"{monthing_star} TESS lightcurve downloaded")
        plt.close()

def on_cell_clicked(row, column):                                        #výber hviezdy z tabuľky
    global lightcurve
    global monthing_star
    dlg.star_table.selectRow(row)
    selected_row = dlg.star_table.currentRow()
    item = dlg.star_table.item(selected_row, 0)
    monthing_star = item.text()
    time_h_plot(monthing_star)
    if lightcurve:
        try:
            worker = Worker(lambda: tess_analysis(monthing_star))
            worker.signals.finished.connect(plot_lightcurve)
            pool = QThreadPool.globalInstance()
            pool.start(worker)
        except:
            pass
  
def tess_analysis(object_name):                                          #stiahnuť TESS lightcurve
    dlg.async_label.setText(f"Downloading {object_name} lightcurve")
    folder_path = "lightcurves"
    if not os.path.exists(folder_path):
        os.makedirs(folder_path)
    else:
        pass
    file_name = f"{object_name}.txt"
    files = [name for name in os.listdir(folder_path) if os.path.isfile(os.path.join(folder_path, name))]
    
    for i in stars:
        if i.name == object_name:
            plotting_star_tess = i
            break
    else:
        dlg.async_label.setText("Couldn't find lightcurve")

    if file_name not in files:
        sector_numbers = sector_query(object_name)
        for sn in sector_numbers[::-1]:
            print(sn)
            try:
                sector = sn
                query = Observations.query_criteria(obs_collection="TESS",
                                                    objectname=object_name,
                                                    dataproduct_type="timeseries",
                                                    sequence_number=sector,
                                                    t_exptime = 120,
                                                    radius=0)

                products = Observations.get_product_list(query)
                filtered = Observations.filter_products(products,
                                                        productSubGroupDescription="LC")

                downloaded_data = Observations.download_products(filtered)
                path = downloaded_data["Local Path"][0]
                hdul = fits.open(path)
                file = open(folder_path + "/" + file_name, "w")
                data = ""
                """
                flux = flux[mask]
                error = error[mask]
                """
                for j in range(len(hdul[1].data["TIME"])):
                    data += str(hdul[1].data["TIME"][j]) + " " + str(hdul[1].data["PDCSAP_FLUX"][j]) + " " + str(hdul[1].data["PDCSAP_FLUX_ERR"][j]) + "\n"
                file.write(data)
                file.close()
                hdul.close()
                os.remove(path)
                break
            except Exception as e:
                pass
        else:
            file = open(folder_path + "/" + file_name, "w")
            file.write("No Tess Found")
        
    try:
        file = np.loadtxt(folder_path + "/" + file_name)
        tess_times = file[:, 0]
        tess_sap_flux = file[:, 1]
        tess_sap_flux_err = file[:, 2]
    except:
        return False
    
    tess_t = tess_times
    mid = int(len(tess_t)/2)
    start_cand = tess_t[mid]
    i = mid
    a = start_cand + plotting_star_tess.P * 2
    while tess_t[i] < start_cand + plotting_star_tess.P * 2 or np.isnan(tess_t[i]):
        if i == len(tess_t)-1:
            i = tess_t[mid]
            break
        if np.isnan(tess_t[i]) or np.isnan(tess_sap_flux[i]):
            i = i+1
            while np.isnan(tess_t[i]):
                i = i+1
            start_cand = tess_t[i]
        else:
            i = i+1
    else:
        start_time = start_cand
        
    mask = np.where((tess_t > start_time) & (tess_t < start_time + plotting_star_tess.P * 2))
    tess_t = tess_t[mask]
    return tess_times, tess_sap_flux, tess_sap_flux_err, tess_t, plotting_star_tess

def deselect_button_clicked():                                           #zrušenie výberu hviezdy z tabuľky
    dlg.star_table.clearSelection()
    while dlg.graph_layout.count():
        item = dlg.graph_layout.itemAt(0)
        widget = item.widget()
        dlg.graph_layout.removeItem(item)
        widget.setParent(None)
 
def legend_box_clicked(state):                                           #zobrazenie legendy grafu výšky hviezdy nad obzorom
    global legend
    if state == 2: 
        legend = True
        refresh()
    else:
        legend = False
        refresh()
        
def lightcurve_box_clicked(state):                                       #zobrazenie grafov výšky hviezdy nad obzorom a  TESS lightcurve 
    global lightcurve
    if state == 2: 
        lightcurve = True
        refresh()
    else:
        lightcurve = False
        refresh()
        
def sector_query(star_name):                                             #získanie údajov pre vykreslenie grafu TESS lightcurve
    try:
        query = Tesscut.get_sectors(objectname=star_name)
        sectors = [sector for sector in query["sector"]]
        return sectors  
    except:
        pass
     
#ADD STAR
def add_star_dialog():                                                   #funkcia otvorenia dialógového okna pre pridanie hviezdy
    dialog = QDialog()
    dialog.setWindowTitle('Add Star')
    dialog.closeEvent = close_dialog
    grid_layout = QGridLayout()
    
    labels_and_inputs = [
        ('Star Name', QLineEdit()),
        ('Long Name', QLineEdit()),
        ('RA (2000)', QLineEdit()),
        ('DEC (2000)', QLineEdit()),
        ('Period', QLineEdit()),
        ('Normal Magnitude', QLineEdit()),
        ('Primary Minimum Magnitude', QLineEdit()),
        ('Eclipse Filter', QLineEdit()),
        ('Observation Rule', QCheckBox()),
        ('T-ZERO', QLineEdit()),
        ('WD Companion', QCheckBox()),
        ('Brightness Filter', QLineEdit()),
        ('Last Observation', QLineEdit()),
        ('Exposure Time', QLineEdit()),
        ('Observation Longitude Phase', QLineEdit()),
        ('Observation Longitude Minute', QLineEdit()),
        ('Period with ETVs', QLineEdit()),
        ('#MIN in P ETV', QLineEdit()),
        ('Project', QLineEdit()),
    ]

    input_fields = []
    for i, (label_text, input_field) in enumerate(labels_and_inputs):
        row = i // 2
        col = (i % 2) * 2
        label = QLabel(label_text)
        grid_layout.addWidget(label, row, col)
        grid_layout.addWidget(input_field, row, col + 1)
        input_fields.append(input_field)

    feedback_label = QLabel()
    grid_layout.addWidget(feedback_label, len(labels_and_inputs) // 2 + 1, 0, 1, 2)
    button_layout = QVBoxLayout()
    add_button = QPushButton("Add")
    add_button.clicked.connect(lambda: new_star_add(
        *[field.text() if isinstance(field, QLineEdit) else field.isChecked() for field in input_fields], feedback_label, dialog))
    button_layout.addWidget(add_button)
    back_button = QPushButton("Back")
    back_button.clicked.connect(lambda: back(dialog))
    button_layout.addWidget(back_button)
    grid_layout.addLayout(button_layout, len(labels_and_inputs) // 2 + 2, 0, 1, 2)
    dialog.setLayout(grid_layout)
    dialog.exec_()

def new_star_add(s_name, l_name, ra_2000, dec_2000, period, normal_mag,  #pridanie novej hviezdy
                 prim_min_mag, eclipse_filt, obs_rule, t_zero, wd_compan, 
                 brigh_filt, last_observ, exposure_t, observ_lng_phase, 
                 observ_lng_min, period_etvs, min_in_petv, project, label, dialog):
    if star_file.endswith(".csv"):
        try:
            label.setStyleSheet("color: green;")
            if any(star.name == s_name for star in stars):
                label.setStyleSheet("color: red;")
                label.setText(f"Error: Star {s_name} already exists.")
                return
            new_star = Star(
                name=s_name,
                ra_h=ra_2000,
                dec_deg=dec_2000,
                t_zero=t_zero,
                period=period,
                mag=normal_mag,
                eclipse_filt=eclipse_filt,
                brigh_filt=brigh_filt,
                min_start=None,
            )
            stars.append(new_star)
            with open(star_file, "a", newline="", encoding="utf-8") as star_data:
                star_data.write(
                    f"{s_name},{l_name},{ra_2000},{dec_2000},{period},{normal_mag},{prim_min_mag},"
                    f"{eclipse_filt},{int(obs_rule)},{t_zero},{int(wd_compan)},{brigh_filt},{last_observ},"
                    f"{exposure_t},{observ_lng_phase},{observ_lng_min},{period_etvs},{min_in_petv},{project}\n"
                )
            label.setText("Star Added Successfully")
            refresh()
            
        except Exception as e:
            label.setStyleSheet("color: red;")
            label.setText(f"Error: {str(e)}")
    else:
        label.setStyleSheet("color: red;")
        label.setText("Invalid file type. Please select a .csv file.")

#MONTH.UI
def month_refresh():                                                     #obnova údajov a otvorenie okna MONTH.UI
    global star_for_month
    monthing_star = star_for_month
    month.month_star_name.setText(monthing_star.name)
    month.month_ra.setText(str(monthing_star.ra_str))
    month.month_dec.setText(str(monthing_star.dec_str))
    month_mag.setText(str(monthing_star.mag))
    month.month_phase.setText(str(monthing_star.P))
    
    fred = ephem.Observer()
    if start_date.hour < 12:
        fred.date = start_date.replace(hour=12) - timedelta(days=1)
    else:
        fred.date = start_date.replace(hour=12)
    fred.lon = str(obs_loc.long_h*-1) 
    fred.lat = str(obs_loc.lat_deg)      
    fred.elev = 20
    fred.pressure= 0
    fred.horizon = '-18'
    
    datess = []
    phase_df = pd.DataFrame()
    alt_df = pd.DataFrame()
    s_date = datetime(month_start_date.date().year(), month_start_date.date().month(), month_start_date.date().day(), month_start_date.time().hour(), minute=month_start_date.time().minute())
    e_date = datetime(month_end_date.date().year(), month_end_date.date().month(), month_end_date.date().day(), month_end_date.time().hour(), minute=month_end_date.time().minute())
    date_delta = timedelta(days = 1)
    d = s_date
    while d <= e_date:
        datess.append(d)
        d += date_delta
    earliest_tw_start = 23
    latest_tw_end = 1
    for i in datess:
        fred.date = i.replace(hour=12)
        tw_end=fred.next_rising(ephem.Sun(), use_center=True).datetime() + timedelta(hours=obs_loc.tbz_gmt)
        tw_start=fred.next_setting(ephem.Sun(), use_center=True).datetime() + timedelta(hours=obs_loc.tbz_gmt)
        if tw_start.hour < earliest_tw_start:
            earliest_tw_start = tw_start.hour
        if tw_end.hour > latest_tw_end:
            latest_tw_end = tw_end.hour
    for i in datess:
        t = i.replace(hour=earliest_tw_start)
        while t <= (i + timedelta(days=1)).replace(hour=latest_tw_end):
            t += timedelta(hours=1)
            phase_df.loc[f"{i.day:02d}.{i.month:02d}.{i.year:02d}", f"{t.hour:02d}:00"] = phase_calculator(t, monthing_star)
            alt_df.loc[f"{i.day:02d}.{i.month:02d}.{i.year:02d}", f"{t.hour:02d}:00"] = h_calculator(t, monthing_star)
    
    month.month_table_widget.setRowCount(phase_df.shape[0])
    month.month_table_widget.setColumnCount(phase_df.shape[1])
    month.month_table_widget.setHorizontalHeaderLabels(phase_df.columns)
    month.month_table_widget.setVerticalHeaderLabels(phase_df.index)

    for row in range(phase_df.shape[0]):
        
        mintimes = []
        d, m, y = phase_df.index[row].split(".")
        time = s_date.replace(day=int(d), month=int(m), year=int(y))
        gst, jd = gst_jd_calculator(time)
        ph = ((jd-monthing_star.E)/monthing_star.P)%1
        first = time.replace(hour=earliest_tw_start)
        last = time.replace(hour=latest_tw_end) + timedelta(days=1)
        while time > first:
            time -= timedelta(hours=(ph)*monthing_star.P*24)
            ph = 1
            if time > first and time > first:
                mintimes.append(time)
        ph = ((jd-monthing_star.E)/monthing_star.P)%1
        time = s_date.replace(day=int(d), month=int(m), year=int(y))
        while time < last:
            time += timedelta(hours=(1-ph)*monthing_star.P*24)
            ph = 0
            if time < last and time > first:
                mintimes.append(time)
                
        mintimes2 = []
        d, m, y = phase_df.index[row].split(".")
        time = s_date.replace(day=int(d), month=int(m), year=int(y))
        gst, jd = gst_jd_calculator(time)
        ph = ((jd-monthing_star.E)/monthing_star.P)%1 + .5
        while time > first:
            time -= timedelta(hours=(ph)*monthing_star.P*24)
            ph = 1
            if time > first and time > first:
                mintimes2.append(time)
        ph = ((jd-monthing_star.E)/monthing_star.P)%1 + .5
        time = s_date.replace(day=int(d), month=int(m), year=int(y))
        while time < last:
            time += timedelta(hours=(1-ph)*monthing_star.P*24)
            ph = 0
            if time < last and time > first:
                mintimes2.append(time)
        
        mintimes_hour = []
        mintimes_hour2 = []
        for i in mintimes:
            mintimes_hour.append(find_closest_hour(i))
        for i in mintimes2:
            mintimes_hour2.append(find_closest_hour(i))
        for col in range(phase_df.shape[1]):
            phase = phase_df.iat[row, col]
            alt = alt_df.iat[row, col]
            item = QTableWidgetItem(f"{phase_df.iloc[row, col]:.4f}")
            month.month_table_widget.setItem(row, col, item)
            if float(alt) > month_min_alt:
                item.setBackground(QColor(150, 250, 150))
            else:
                item.setBackground(QColor(250, 150, 150))
            if int(phase_df.columns[col][:2]) in mintimes_hour:
                closest_item = month.month_table_widget.item(row, col)
                closest_item.setForeground(QColor(60, 60, 250))
            if int(phase_df.columns[col][:2]) in mintimes_hour2:
                closest_item = month.month_table_widget.item(row, col)
                closest_item.setForeground(QColor(150, 0, 250))
                
    for row_index in range(month.month_table_widget.rowCount()):
        set_row_alignment(month.month_table_widget, row_index, Qt.AlignCenter)
 
def find_closest_hour(dt):                                               #nájdenie najbližšej hodiny k zadanému času 
    hour = dt.hour
    minutes = dt.minute
    if minutes >= 30:
        closest_hour = (hour + 1) % 24
    else:
        closest_hour = hour
    return closest_hour
    
def set_row_alignment(table_widget, row_index, alignment):               #nastavenie zarovnania riadkov v tabuľke hviezdy
    for col in range(table_widget.columnCount()):
        item = table_widget.item(row_index, col)
        if item:
            item.setTextAlignment(alignment)
            
def phase_calculator(gdate, star):                                       #výpočet fázy hviezdy
    gst, jd = gst_jd_calculator(gdate)
    ph = ((jd-star.E)/star.P)%1
    return ph     
      
def delete_star():                                                       #vymazanie hviezdy z tabuľky
    global stars
    global star_for_month
    global df
    
    with open(star_file, 'r') as file:
        lines = file.readlines()
    for i, line in enumerate(lines):
        if line[:len(star_for_month.name)] == star_for_month.name:
            target_line_number = i
            break
    file.close()
    if target_line_number >= 1 and target_line_number <= len(lines):
        del lines[target_line_number]

        with open(star_file, 'w') as file:
            file.writelines(lines)
    month.close()  
    stars = []
    dlg.star_table.clearContents()
    df = pandas.DataFrame()
    load()
    add_moon()
    refresh()
 
def edit_star():                                                         #úprava údajov hviezdy v dialógovom okne o úprave hviezdy
    global star_for_month
    dialog = QDialog()
    dialog.setWindowTitle(f'Edit Star - {star_for_month.name}')
    dialog.closeEvent = close_dialog
    grid_layout = QGridLayout()

    labels_and_inputs = [
        ('RA (2000)', QLineEdit("")),
        ('DEC (2000)', QLineEdit("")),
        ('Period', QLineEdit("")),
        ('Normal Magnitude', QLineEdit("")),
        ('Primary Minimum Magnitude', QLineEdit("")),
        ('Eclipse Filter', QLineEdit("")),
        ('Observation Rule', QCheckBox()),
        ('T-ZERO', QLineEdit("")),
        ('WD Companion', QCheckBox()),
        ('Brightness Filter', QLineEdit("")),
        ('Last Observation', QLineEdit("")),
        ('Exposure Time', QLineEdit("")),
        ('Observation Longitude Phase', QLineEdit("")),
        ('Observation Longitude Minute', QLineEdit("")),
        ('Period with ETVs', QLineEdit("")),
        ('#MIN in P ETV', QLineEdit("")),
        ('Project', QLineEdit("")),
        ('Reminder', QLineEdit(""))
    ]

    input_fields = []
    for i, (label_text, input_field) in enumerate(labels_and_inputs):
        row = i // 2
        col = (i % 2) * 2
        label = QLabel(label_text)
        grid_layout.addWidget(label, row, col)
        grid_layout.addWidget(input_field, row, col + 1)
        input_fields.append(input_field)

    try:
        starcsv = pd.read_csv("star.csv")
        sname = star_for_month.name if pd.notna(star_for_month.name) else star_for_month.long_name
        star_record = starcsv[(starcsv['s_name'] == sname) | (starcsv['l_name'] == sname)]
        if not star_record.empty:
            star_data = star_record.iloc[0]
            input_fields[0].setText(str(star_data['RA(2000)']))
            input_fields[1].setText(str(star_data['DEC(2000)']))
            input_fields[2].setText(str(star_data['period']))
            input_fields[3].setText(str(star_data['normal_mag']))
            input_fields[4].setText(str(star_data['prim_min_mag']))
            input_fields[5].setText(str(star_data['eclipse_filt']))
            input_fields[6].setChecked(bool(star_data['obs_rule']))
            input_fields[7].setText(str(star_data['T-ZERO']))
            input_fields[8].setChecked(bool(star_data['WD compan']))
            input_fields[9].setText(str(star_data['brigh_filt']))
            input_fields[10].setText(str(star_data['last_observ']))
            input_fields[11].setText(str(star_data['exposure_t']))
            input_fields[12].setText(str(star_data['observ_lng_phase']))
            input_fields[13].setText(str(star_data['observ_lng_min']))
            input_fields[14].setText(str(star_data['period_ETVs']))
            input_fields[15].setText(str(star_data['MIN_in_Petv']))
            input_fields[16].setText(str(star_data['project']))
            input_fields[17].setText(str(star_data['remind']))
    except Exception as e:
        print(f"Error loading star data: {str(e)}")

    feedback_label = QLabel()
    grid_layout.addWidget(feedback_label, (len(labels_and_inputs) + 1) // 2 + 1, 0, 1, 2)
    button_layout = QVBoxLayout()
    edit_button = QPushButton("Edit")
    edit_button.clicked.connect(lambda: star_edited(
        star_for_month.name, *[field.text() if isinstance(field, QLineEdit) else field.isChecked() for field in input_fields], feedback_label, dialog))
    button_layout.addWidget(edit_button)
    back_button = QPushButton("Back")
    back_button.clicked.connect(lambda: back(dialog))
    button_layout.addWidget(back_button)
    grid_layout.addLayout(button_layout, (len(labels_and_inputs) + 1) // 2 + 2, 0, 1, 2)
    dialog.setLayout(grid_layout)
    dialog.exec_()

def star_edited(s_name, ra_2000, dec_2000, period, normal_mag,           #úprava údajov hviezdy v tabuľke
                prim_min_mag, eclipse_filt, obs_rule, t_zero, wd_compan, 
                brigh_filt, last_observ, exposure_t, observ_lng_phase, 
                observ_lng_min, period_etvs, min_in_petv, project, reminder, label, dialog):
    if star_file.endswith(".csv"):
        try:
            label.setStyleSheet("color: green;")
            target_star = next((star for star in stars if star.name == s_name), None)
            if not target_star:
                label.setStyleSheet("color: red;")
                label.setText("Error: Star not found.")
                return
            target_star.ra = target_star._hours_to_h(ra_2000)
            target_star.dec = target_star._deg_to_float(dec_2000)
            target_star.t_zero = float(t_zero)
            target_star.P = float(period)
            target_star.mag = float(normal_mag)
            target_star.eclipse_filt = eclipse_filt
            target_star.brigh_filt = brigh_filt
            with open(star_file, "r", encoding="utf-8") as file:
                lines = file.readlines()

            for i, line in enumerate(lines):
                if line.startswith(s_name):
                    columns = line.strip().split(',')
                    while len(columns) < 20:
                        columns.append('')
                    columns[2] = ra_2000
                    columns[3] = dec_2000
                    columns[4] = period
                    columns[5] = normal_mag
                    columns[6] = prim_min_mag
                    columns[7] = eclipse_filt
                    columns[8] = str(int(obs_rule))
                    columns[9] = t_zero
                    columns[10] = str(int(wd_compan))
                    columns[11] = brigh_filt
                    columns[12] = last_observ
                    columns[13] = exposure_t
                    columns[14] = observ_lng_phase
                    columns[15] = observ_lng_min
                    columns[16] = period_etvs
                    columns[17] = min_in_petv
                    columns[18] = project
                    columns[19] = reminder
                    lines[i] = ','.join(columns) + '\n'
                    break
            with open(star_file, "w", encoding="utf-8") as file:
                file.writelines(lines)
            label.setText("Star Edited Successfully")
            refresh()
        except Exception as e:
            label.setStyleSheet("color: red;")
            label.setText(f"Error: {str(e)}")
    else:
        label.setStyleSheet("color: red;")
        label.setText("Invalid file type. Please select a .csv file.")

def go_to_simbad():                                                      #otvorenie online databázy SIMBAD pre vybranú hviezdu
    try:
        starcsv = pd.read_csv("star.csv")
        star_record = starcsv[starcsv['s_name'] == monthing_star]
        star_name = star_record.iloc[0]['l_name']
        star_name = star_name.replace("+", "%2B")
        if " " in star_name:
            star_name = star_name.replace(" ", "+")
        base_url = f"https://simbad.cds.unistra.fr/simbad/sim-basic?Ident={star_name}&submit=SIMBAD+search"
        webbrowser.open_new_tab(base_url)
    except Exception as e:
        print(f"Error opening SIMBAD page: {e}")

def month_min_altitude_changed(value):                                   #zmena minimálnej výšky nad obzorom v okne MONTH.UI
    global month_min_alt
    try:
        value = int(value)
        month_min_alt = value
        month_refresh()
        settings_changed()
    except:
        month_min_altitude.setText(str(min_alt))     
        
def on_month_double_clicked(item):                                       #zobrazenie pozorovateľnosti hviezdy v hlavnom okne po dvojkliku na dané pole v tabuľke MONTH.UI
    global star_for_month
    global start_date
    month_min_altitude.setText(str(min_alt)) 
    row = item.row()
    col = item.column()
    row_label = month.month_table_widget.verticalHeaderItem(row).text()
    column_label = month.month_table_widget.horizontalHeaderItem(col).text()
    d, m, y = row_label.split(".")
    h, min = column_label.split(":")
    date = datetime(int(y), int(m), int(d), int(h), int(min))
    if int(h)<12:
        date = date + timedelta(days=1)
    dt = date
    start_date = dt
    correct_date()
    for row in range(dlg.star_table.rowCount()):
        item = dlg.star_table.item(row, 0) 
        if item.text() == star_for_month.name:
            on_cell_clicked(row,0)
    refresh()
    dlg.show()
    dlg.activateWindow()

#OBS.UI
def add_observatory_dialog(name="", long="", lat="", altitute="",        #dialogové okno pre pridanie observatória
                           gmt="",  obs_code="", edit=False):      
    dialog = QDialog()
    dialog.closeEvent = close_dialog
    dialog_layout = QVBoxLayout()
    dialog.setWindowTitle('Observatory')

    label1 = QLabel('Name')
    text1 = QLineEdit(str(name))
    label2 = QLabel("Longitude")
    text2 = QLineEdit(str(long))
    label3 = QLabel("Latitute")
    text3 = QLineEdit(str(lat))
    label4 = QLabel('Altitude')
    text4 = QLineEdit(str(altitute))
    label5 = QLabel('GMT - Timezone')
    text5 = QLineEdit(str(gmt))
    label6 = QLabel('Observatory Code')
    text6 = QLineEdit(str(obs_code))
    label7 = QLabel()
    add_button = QPushButton("Add")
    add_button.clicked.connect(lambda: new_obs_add(text1.text(), text2.text(), text3.text(), text4.text(), text5.text(), text6.text(), label7, dialog))
    edit_button = QPushButton("Edit")
    edit_button.clicked.connect(lambda: new_obs_edit(text1.text(), text2.text(), text3.text(), text4.text(), text5.text(), text6.text(), label7, dialog))
    back_button = QPushButton("Back")
    back_button.clicked.connect(lambda: back(dialog))

    dialog_layout.addWidget(label1)
    dialog_layout.addWidget(text1)
    dialog_layout.addWidget(label2)
    dialog_layout.addWidget(text2)
    dialog_layout.addWidget(label3)
    dialog_layout.addWidget(text3)
    dialog_layout.addWidget(label4)
    dialog_layout.addWidget(text4)
    dialog_layout.addWidget(label5)
    dialog_layout.addWidget(text5)
    dialog_layout.addWidget(label6)
    dialog_layout.addWidget(text6)
    dialog_layout.addWidget(label7)
    if not edit:
        dialog_layout.addWidget(add_button)
    else:
        dialog_layout.addWidget(edit_button)
    dialog_layout.addWidget(back_button)

    dialog.setLayout(dialog_layout)
    dialog.exec_()

def new_obs_add(name, long, lat, altitute,                               #pridanie nového observatória do tabuľky
                tbz_gmt, obs_code, label7, dialog):      #pridanie nového observatória do tabuľky
    global observatories
    if observatory_file.endswith(".csv"):
        try:
            label7.setStyleSheet("color: green;")
            observatories.append(Location(name, long , lat, altitute, tbz_gmt, obs_code))
            label7.setText("Obs Added")
            obs_data = open(observatory_file, "a")
            obs_data.write(f"{name},{long*15},{lat},{altitute},{tbz_gmt},{obs_code}\n")
            obs_data.close()
            dlg.observatory_select.addItems([f"{len(observatories)-1}: {observatories[len(observatories)-1].name}"])
            refresh()
            dialog.close()
        except Exception as e:
            label7.setStyleSheet("color: red;")
            label7.setText(str(e))
            
def new_obs_edit(name, long, lat, altitute,                              #úprava údajov observatória v tabuľke
                 tbz_gmt, obs_code, label7, dialog):
    global observatories
    if observatory_file.endswith(".csv"):
        try:
            label7.setStyleSheet("color: green;")
            new_obs = Location(name, long , lat, altitute, tbz_gmt, obs_code)
            selected_row = obs_window.obs_table.currentRow()
            observatories[selected_row] = new_obs
            label7.setText("Obs Added")
            with open(observatory_file, 'r') as file:
                lines = file.readlines()
            if 1 <= selected_row <= len(lines):
                lines[selected_row + 1] = f"{name},{long},{lat},{altitute},{tbz_gmt},{obs_code}\n"
            with open(observatory_file, 'w') as file:
                file.writelines(lines)
            dlg.observatory_select.addItems([f"{observatories[len(observatories)-1].name}"])
            refresh()
            dialog.close() 
        except Exception as e:
            label7.setStyleSheet("color: red;")
            label7.setText(str(e))
      
def open_obs():                                                          #otvorenie okna OBS.UI
    obs_window.obs_table.clearContents()
    obs_window.show()
    obs_window.obs_table.setRowCount(len(observatories))
    obs_window.obs_table.setColumnCount(2)
    obs_window.obs_table.setHorizontalHeaderLabels(["Observatory", "GMT"])
    for row, location in enumerate(observatories):
        name_item = QTableWidgetItem(location.name)
        if str(location.tbz_gmt)[0] != "-":
            tbz_item = QTableWidgetItem("+" + str(location.tbz_gmt))
        else:
            tbz_item = QTableWidgetItem(str(location.tbz_gmt))
        name_item.setTextAlignment(Qt.AlignCenter)
        tbz_item.setTextAlignment(Qt.AlignCenter)
        obs_window.obs_table.setItem(row, 0, name_item)
        obs_window.obs_table.setItem(row, 1, tbz_item)
    obs_window.activateWindow()
    
def on_cell_clicked_obs(row, column):                                    #zobrazenie údajov o observatóriu v dialógovom okne OBS.UI
    obs_window.obs_table.selectRow(row)
    selected_row = obs_window.obs_table.currentRow()
    obs_window.obs_lon.setText(str(observatories[selected_row].long))
    obs_window.obs_lat.setText(str(observatories[selected_row].lat_deg))
    obs_window.obs_alt.setText(str(observatories[selected_row].altitute))
    obs_window.obs_gmt.setText(str(observatories[selected_row].tbz_gmt))
    obs_window.obs_code.setText(str(observatories[selected_row].obs_code))
    settings_changed()

def select_obs():                                                        #výber observatória z tabuľky observatórií do hlavného okna
    global obs_loc
    selected_row = obs_window.obs_table.currentRow()
    dlg.observatory_select.setCurrentIndex(selected_row)
    settings_changed()
    
def edit_obs():                                                          #uloženie zmien úpravy observatória do tabuľky
    global obs_loc
    selected_row = obs_window.obs_table.currentRow()
    sel_obs = observatories[selected_row]
    add_observatory_dialog(name=sel_obs.name, long=sel_obs.long_h, lat=sel_obs.lat_deg, altitute=sel_obs.altitute, gmt=sel_obs.tbz_gmt, obs_code=sel_obs.obs_code, edit=True)
    dlg.observatory_select.setItemText(selected_row, observatories[selected_row].name)
    open_obs()
    settings_changed()
    
def del_obs():                                                           #vymazanie observatória z tabuľky
    global observatories
    selected_row = obs_window.obs_table.currentRow()
    observatories = observatories[:selected_row] + observatories[selected_row + 1:]
    obs_window.obs_table.removeRow(selected_row)

    with open(observatory_file, 'r') as file:
        lines = file.readlines()
    if 1 <= selected_row <= len(lines):
        lines.pop(selected_row + 1)
    with open(observatory_file, 'w') as file:
        file.writelines(lines)
        
    dlg.observatory_select.removeItem(selected_row)
        
    refresh()
    
def add_obs():                                                           #uloženie zmien pridania observatória do tabuľky
    global obs_loc
    add_observatory_dialog()
    open_obs()

#TEL.UI
def add_telescope_dialog(instr_abrev="", ra="", dec="", gain="",         #dialogové okno pre pridanie teleskopu
                         readout_noise="", pixel_size="", ts_diameter="", 
                         ts_focal_length="", fov_ra="", fov_dec="", pixel_tolerance="", obs="",
                         b=False, v=False, r=False, i=False, g=False, z=False, edit=False):
    dialog = QDialog()
    dialog.closeEvent = close_dialog
    dialog_layout = QGridLayout()
    dialog.setWindowTitle('Telescope')

    label1 = QLabel('Instr. Abrev')
    text1 = QLineEdit(str(instr_abrev))
    label2 = QLabel('RA')
    text2 = QLineEdit(str(ra))
    label3 = QLabel('DEC')
    text3 = QLineEdit(str(dec))
    label4 = QLabel('Gain')
    text4 = QLineEdit(str(gain))
    label5 = QLabel('Readout Noise')
    text5 = QLineEdit(str(readout_noise))
    label6 = QLabel('Pixel Size')
    text6 = QLineEdit(str(pixel_size))
    label7 = QLabel('Diameter')
    text7 = QLineEdit(str(ts_diameter))
    label8 = QLabel('Focal Length')
    text8 = QLineEdit(str(ts_focal_length))
    label9 = QLabel('FOV RA')
    text9 = QLineEdit(str(fov_ra))
    label10 = QLabel('FOV DEC')
    text10 = QLineEdit(str(fov_dec))
    label11 = QLabel('Pixel Tolerance')
    text11 = QLineEdit(str(pixel_tolerance))
    label12 = QLabel('Obs Code')
    text12 = QLineEdit(str(obs))
    label13 = QLabel('B')
    checkbox_b = QCheckBox()
    checkbox_b.setChecked(b)
    label14 = QLabel('V')
    checkbox_v = QCheckBox()
    checkbox_v.setChecked(v)
    label15 = QLabel('R')
    checkbox_r = QCheckBox()
    checkbox_r.setChecked(r)
    label16 = QLabel('I')
    checkbox_i = QCheckBox()
    checkbox_i.setChecked(i)
    label17 = QLabel('G')
    checkbox_g = QCheckBox()
    checkbox_g.setChecked(g)
    label18 = QLabel('Z')
    checkbox_z = QCheckBox()
    checkbox_z.setChecked(z)
    label19 = QLabel()

    add_button = QPushButton("Add")
    add_button.clicked.connect(lambda: new_tel_add(
        text1.text(), text2.text(), text3.text(), text4.text(), text5.text(), text6.text(),
        text7.text(), text8.text(), text9.text(), text10.text(), text11.text(), text12.text(),
        checkbox_b.isChecked(), checkbox_v.isChecked(), checkbox_r.isChecked(), 
        checkbox_i.isChecked(), checkbox_g.isChecked(), checkbox_z.isChecked(),
        label19, dialog
    ))
    edit_button = QPushButton("Edit")
    edit_button.clicked.connect(lambda: new_tel_edit(
        text1.text(), text2.text(), text3.text(), text4.text(), text5.text(), text6.text(),
        text7.text(), text8.text(), text9.text(), text10.text(), text11.text(), text12.text(),
        checkbox_b.isChecked(), checkbox_v.isChecked(), checkbox_r.isChecked(), 
        checkbox_i.isChecked(), checkbox_g.isChecked(), checkbox_z.isChecked(),
        label19, dialog
    ))
    back_button = QPushButton("Back")
    back_button.clicked.connect(lambda: back(dialog))

    dialog_layout.addWidget(label1, 0, 0)
    dialog_layout.addWidget(text1, 0, 1)
    dialog_layout.addWidget(label2, 1, 0)
    dialog_layout.addWidget(text2, 1, 1)
    dialog_layout.addWidget(label3, 2, 0)
    dialog_layout.addWidget(text3, 2, 1)
    dialog_layout.addWidget(label4, 3, 0)
    dialog_layout.addWidget(text4, 3, 1)
    dialog_layout.addWidget(label5, 4, 0)
    dialog_layout.addWidget(text5, 4, 1)
    dialog_layout.addWidget(label6, 5, 0)
    dialog_layout.addWidget(text6, 5, 1)
    dialog_layout.addWidget(label7, 6, 0)
    dialog_layout.addWidget(text7, 6, 1)
    dialog_layout.addWidget(label8, 7, 0)
    dialog_layout.addWidget(text8, 7, 1)
    dialog_layout.addWidget(label9, 8, 0)
    dialog_layout.addWidget(text9, 8, 1)
    dialog_layout.addWidget(label10, 9, 0)
    dialog_layout.addWidget(text10, 9, 1)
    dialog_layout.addWidget(label11, 10, 0)
    dialog_layout.addWidget(text11, 10, 1)
    dialog_layout.addWidget(label12, 0, 2)
    dialog_layout.addWidget(text12, 0, 3)
    dialog_layout.addWidget(label13, 1, 2)
    dialog_layout.addWidget(checkbox_b, 1, 3)
    dialog_layout.addWidget(label14, 2, 2)
    dialog_layout.addWidget(checkbox_v, 2, 3)
    dialog_layout.addWidget(label15, 3, 2)
    dialog_layout.addWidget(checkbox_r, 3, 3)
    dialog_layout.addWidget(label16, 4, 2)
    dialog_layout.addWidget(checkbox_i, 4, 3)
    dialog_layout.addWidget(label17, 5, 2)
    dialog_layout.addWidget(checkbox_g, 5, 3)
    dialog_layout.addWidget(label18, 6, 2)
    dialog_layout.addWidget(checkbox_z, 6, 3)
    dialog_layout.addWidget(label19, 7, 2, 1, 2)

    if not edit:
        dialog_layout.addWidget(add_button, 8, 2, 1, 2)
    else:
        dialog_layout.addWidget(edit_button, 8, 2, 1, 2)

    dialog_layout.addWidget(back_button, 9, 2, 1, 2)
    dialog.setLayout(dialog_layout)
    dialog.exec_()
    
def new_tel_add(instr_abrev, ra, dec, gain,                              #pridanie nového teleskopu do tabuľky 
                readout_noise, pixel_size, ts_diameter, ts_focal_length,
                fov_ra, fov_dec, pixel_tolerance, obs, 
                b, v, r, i, g, z, label7, dialog):
    global telescopes
    if telescope_file.endswith(".csv"):
        try:
            label7.setStyleSheet("color: green;")
            new_telescope = Telescope(instr_abrev, ra, dec, gain, readout_noise, pixel_size, ts_diameter, ts_focal_length, fov_ra, fov_dec, pixel_tolerance, obs, b, v, r, i, g, z)
            telescopes.append(new_telescope)
            label7.setText("Telescope Added")
            
            with open(telescope_file, "a") as tel_data:
                tel_data.write(f"{instr_abrev},{ra},{dec},{gain},{readout_noise},{pixel_size},{ts_diameter},{ts_focal_length}, {fov_ra},{fov_dec},{pixel_tolerance},{obs},{b},{v},{r},{i},{g},{z}\n")
            
            dlg.telescope_select.addItem(f"{instr_abrev}")
            refresh()
            dialog.close()
        except Exception as e:
            label7.setStyleSheet("color: red;")
            label7.setText(str(e))
        
def new_tel_edit(instr_abrev, ra, dec, gain,                             #úprava údajov teleskopu v tabuľke
                 readout_noise, pixel_size, ts_diameter, ts_focal_length,       #úprava údajov teleskopu v tabuľke
                 fov_ra, fov_dec, pixel_tolerance, obs,
                 b, v, r, i, g, z, label7, dialog):
    global telescopes
    if telescope_file.endswith(".csv"):
        try:
            label7.setStyleSheet("color: green;")
            new_tel = Telescope(instr_abrev, ra, dec, gain, readout_noise, pixel_size, ts_diameter, ts_focal_length, fov_ra, fov_dec, pixel_tolerance, obs, b, v, r, i, g, z)
            selected_row = tel_window.tel_table.currentRow()
            original_index = filtered_telescope_indices[selected_row]
            telescopes[original_index] = new_tel
            label7.setText("Telescope Edited")

            with open(telescope_file, 'r', encoding='utf-8') as file:
                lines = file.readlines()
            if 0 <= original_index < len(lines):
                lines[original_index + 1] = f"{instr_abrev},{ra},{dec},{gain},{readout_noise},{pixel_size},{ts_diameter},{ts_focal_length},{fov_ra},{fov_dec},{pixel_tolerance},{obs},{b},{v},{r},{i},{g},{z}\n"
            with open(telescope_file, 'w', encoding='utf-8') as file:
                file.writelines(lines)

            dlg.telescope_select.setItemText(original_index, instr_abrev)
            refresh()
            dialog.close()
        except Exception as e:
            label7.setStyleSheet("color: red;")
            label7.setText(str(e))

def get_telescopes_for_observatory(observatory_code):                    #získanie teleskopov pre zvolené observatórium
    return [tel for tel in telescopes if tel.obs == observatory_code]

def open_tel():                                                          #otvorenie okna TEL.UI
    global filtered_telescope_indices
    filtered_telescope_indices = []

    tel_window.tel_table.clearContents()
    filtered_telescopes = get_telescopes_for_observatory(obs_loc.obs_code)
    filtered_telescope_indices = [telescopes.index(tel) for tel in filtered_telescopes]
    tel_window.show()
    tel_window.tel_table.setRowCount(len(filtered_telescopes))
    tel_window.tel_table.setColumnCount(2)
    tel_window.tel_table.setHorizontalHeaderLabels(["Telescope", "Obs Code"])

    for row, telescope in enumerate(filtered_telescopes):
        instr_abrev_item = QTableWidgetItem(telescope.instr_abrev)
        instr_abrev_item.setTextAlignment(Qt.AlignCenter)
        obs_code_item = QTableWidgetItem(telescope.obs)
        obs_code_item.setTextAlignment(Qt.AlignCenter)
        tel_window.tel_table.setItem(row, 0, instr_abrev_item)
        tel_window.tel_table.setItem(row, 1, obs_code_item)
    dlg.telescope_select.clear()
    for telescope in filtered_telescopes:
        dlg.telescope_select.addItem(telescope.instr_abrev)

    tel_window.activateWindow()

def on_cell_clicked_tel(row, column):                                    #zobrazenie údajov o teleskope v dialógovom okne TEL.UI
    tel_window.tel_table.selectRow(row)
    selected_row = tel_window.tel_table.currentRow()
    if selected_row == -1:
        return
    if selected_row >= len(filtered_telescope_indices):
        print(f"Invalid row selection: {selected_row}, filtered indices length: {len(filtered_telescope_indices)}")
        return
    original_index = filtered_telescope_indices[selected_row]
    telescope = telescopes[original_index]
    tel_window.tel_ra.setText(str(telescope.ra))
    tel_window.tel_dec.setText(str(telescope.dec))
    tel_window.tel_gain.setText(str(telescope.gain))
    tel_window.tel_readout_noise.setText(str(telescope.readout_noise))
    tel_window.tel_pixel_size.setText(str(telescope.pixel_size))
    tel_window.tel_ts_diameter.setText(str(telescope.ts_diameter))
    tel_window.tel_ts_focal_length.setText(str(telescope.ts_focal_length))
    tel_window.tel_fov_ra.setText(str(telescope.fov_ra))
    tel_window.tel_fov_dec.setText(str(telescope.fov_dec))
    tel_window.tel_pixel_tolerance.setText(str(telescope.pixel_tolerance))
    settings_changed()
    
def select_tel():                                                        #výber teleskopu z tabuľky teleskopov do hlavného okna
    global filtered_telescope_indices

    selected_row = tel_window.tel_table.currentRow()
    if selected_row == -1:
        print("No row selected in tel_table.")
        return
    if selected_row >= len(filtered_telescope_indices):
        print(f"Invalid row selection: {selected_row}, filtered indices length: {len(filtered_telescope_indices)}")
        return
    original_index = filtered_telescope_indices[selected_row]

    try:
        telescope_name = telescopes[original_index].instr_abrev
        dropdown_index = dlg.telescope_select.findText(telescope_name)
        if dropdown_index != -1:
            dlg.telescope_select.setCurrentIndex(dropdown_index)
            print(f"Telescope {telescope_name} selected in dropdown.")
        else:
            print(f"Telescope {telescope_name} not found in dropdown.")
    except IndexError as e:
        print(f"Error setting telescope index: {e}")

    settings_changed()

def edit_tel():                                                          #uloženie zmien úpravy teleskopu do tabuľky
    global filtered_telescope_indices

    selected_row = tel_window.tel_table.currentRow()
    if selected_row == -1:
        return
    original_index = filtered_telescope_indices[selected_row]
    sel_tel = telescopes[original_index]

    add_telescope_dialog(
        instr_abrev=sel_tel.instr_abrev,
        ra=sel_tel.ra,
        dec=sel_tel.dec,
        gain=sel_tel.gain,
        readout_noise=sel_tel.readout_noise,
        pixel_size=sel_tel.pixel_size,
        ts_diameter=sel_tel.ts_diameter,
        ts_focal_length=sel_tel.ts_focal_length,
        fov_ra=sel_tel.fov_ra,
        fov_dec=sel_tel.fov_dec,
        pixel_tolerance=sel_tel.pixel_tolerance,
        obs=sel_tel.obs,
        b=sel_tel.b,
        v=sel_tel.v,
        r=sel_tel.r,
        i=sel_tel.i,
        g=sel_tel.g,
        z=sel_tel.z,
        edit=True
    )

    open_tel()

def del_tel():                                                           #vymazanie teleskopu z tabuľky
    global telescopes, filtered_telescope_indices

    selected_row = tel_window.tel_table.currentRow()
    if selected_row == -1:
        return
    original_index = filtered_telescope_indices[selected_row]
    telescopes.pop(original_index)
    with open(telescope_file, 'r') as file:
        lines = file.readlines()
    if 0 <= original_index < len(lines):
        lines.pop(original_index + 1)
    with open(telescope_file, 'w') as file:
        file.writelines(lines)

    open_tel()

def add_tel():                                                           #uloženie zmien pridania teleskopu do tabuľky
    add_telescope_dialog()
    open_tel()
  
#GUI START
if __name__ == "__main__":                                               #spustenie grafického rozhrania programu
    app = QtWidgets.QApplication([])
    dlg = uic.loadUi("prog.ui")
    dlg.star_table.clearContents()
    if os.path.exists("settings.dat"):
        with open('settings.dat', 'rb') as file:
            loaded_settings = pickle.load(file)
        if os.path.isfile(loaded_settings['star_file'].split('/')[-1]):
            star_file = loaded_settings['star_file'].split('/')[-1]
        else:
            star_file = loaded_settings['star_file']
        if os.path.isfile(loaded_settings['observatory_file'].split('/')[-1]):
            observatory_file = loaded_settings['observatory_file'].split('/')[-1]
        else:
            observatory_file = loaded_settings['observatory_file']
        if os.path.isfile(loaded_settings['telescope_file'].split('/')[-1]):
            telescope_file = loaded_settings['telescope_file'].split('/')[-1]
        else:
            telescope_file = loaded_settings['telescope_file']
        mst = float(loaded_settings['mst'])
        min_alt = float(loaded_settings['min_alt'])
        print (loaded_settings)
        if 'selected_obs' in loaded_settings:
            selected_obs = loaded_settings['selected_obs']
        else:
            selected_obs = None
            print ("No selected obs")
        selected_obs = loaded_settings.get('selected_obs', 0)
        columns_active = list(loaded_settings['columns_active'])
        if 'selected_tel' in loaded_settings:
            selected_tel = loaded_settings['selected_tel']
        else:
            selected_tel = None
            print ("No selected tel")
        selected_tel = loaded_settings.get('selected_tel', 0 )
    else:
        settings = {
        'star_file': 'star.csv',
        'observatory_file': 'obs.csv',
        'telescope_file': 'tls.csv',
        'mst': 40,
        'min_alt': 30,
        'columns_active': [False, False, True, True, True, True, True, True, True, False, False]
        }
        star_file = "star.csv"
        observatory_file = "obs.csv"
        telescope_file = "tls.csv"
        mst = 40
        min_alt = 30
        columns_active = [False, False, True, True, True, True, True, True, True, False, False]
        with open('settings.dat', 'wb') as file:
            pickle.dump(settings, file)
            
    observatories = []
    stars = []
    telescopes = []
    obs_loc = None
    df = pandas.DataFrame()
    start_date = datetime.now()
    times = []
    s = None
    month_min_alt = min_alt
    filtered_telescope_indices = []
    
    try:
        load()
    except:
        print("settings couldn't loaded returning default settings")
        os.remove("settings.dat")
        star_file = "star.csv"
        observatory_file = "obs.csv"
        telescope_file = "tls.csv"
        if not os.path.isfile(star_file):
            with open(star_file, mode='w', newline='') as csv_file:
                fieldnames = ['s_name', 'RA(2000)', 'DEC(2000)', 'T-ZERO', 'period', 'normal_mag', 'Mintime_Start', 'eclipse_filt', 'brigh_filt']
                writer = csv.DictWriter(csv_file, fieldnames=fieldnames)
                writer.writeheader()
        load()
        
    #MOON
    if(str(obs_loc.tbz_gmt)[0] != "-"):
        dlg.gmt_text.setText(f"GMT: +{obs_loc.tbz_gmt}")
        
    add_moon()
    obs_loc = observatories[selected_obs]
    
    #PROG.UI
    dlg.star_table.cellClicked.connect(on_cell_clicked)
    dlg.star_table.itemDoubleClicked.connect(on_cell_double_clicked)
    dlg.star_table.itemSelectionChanged.connect(on_item_selection_changed)
    dlg.now_button.clicked.connect(lambda: go_time("now"))
    obsmodel = QStandardItemModel()
    dlg.observatory_select.setEditable(True)
    dlg.observatory_select.lineEdit().setAlignment(Qt.AlignCenter)
    dlg.observatory_select.lineEdit().setReadOnly(True)
    for observatory in observatories:
        obsitem = QStandardItem(observatory.name)
        obsitem.setTextAlignment(Qt.AlignCenter)
        obsmodel.appendRow(obsitem)
    dlg.observatory_select.setModel(obsmodel)
    dlg.observatory_select.setCurrentIndex(selected_obs)
    dlg.observatory_select.currentIndexChanged.connect(observatory_selected)
    dlg.telescope_select.setEditable(True)
    dlg.telescope_select.lineEdit().setAlignment(Qt.AlignCenter)
    dlg.telescope_select.lineEdit().setReadOnly(True)
    dlg.telescope_select.setCurrentIndex(selected_tel)
    dlg.telescope_select.currentIndexChanged.connect(lambda: refresh())
    dlg.min_start_period_input.setText(str(mst))
    dlg.min_start_period_input.editingFinished.connect(msp_changed)
    dlg.min_altitude.setText(str(min_alt))
    dlg.min_altitude.editingFinished.connect(min_alt_changed)
    dlg.sdd.setValue(start_date.day)
    dlg.sdm.setValue(start_date.month)
    dlg.sdy.setValue(start_date.year)
    dlg.sdhour.setValue(start_date.hour)
    dlg.sdmin.setValue(start_date.minute)
    day_changed = True
    dlg.sdd.valueChanged.connect(lambda value: date_changed(0, value))
    dlg.sdm.valueChanged.connect(lambda value: date_changed(1, value))
    dlg.sdy.valueChanged.connect(lambda value: date_changed(2, value))
    dlg.sdy.editingFinished.connect(year_changed_f)
    dlg.sdhour.valueChanged.connect(lambda value: date_changed(3, value))
    dlg.sdmin.valueChanged.connect(lambda value: date_changed(4, value))
    dlg.clear_button.clicked.connect(deselect_button_clicked)
    legend = True
    dlg.legend_box.stateChanged.connect(legend_box_clicked)
    lightcurve = False
    dlg.lightcurve_box.stateChanged.connect(lightcurve_box_clicked)
    dlg.action_load_stars.triggered.connect(load_stars)
    dlg.action_load_observatories.triggered.connect(load_observatories)
    dlg.action_load_telescopes.triggered.connect(load_telescopes)
    dlg.sorting_combobox.addItems(["Sorting: Standard", "Sorting: Free"])
    dlg.sorting_combobox.setCurrentIndex(0)
    dlg.sorting_combobox.currentIndexChanged.connect(sorting_changed)
    dlg.sorting_combobox.setStyleSheet("QComboBox { text-align: center; }")
    dlg.star_page_button.clicked.connect(lambda: on_cell_double_clicked(dlg.star_table.selectedItems()[0]) if dlg.star_table.selectedItems() else print("No item selected"))
    dlg.columns_button.clicked.connect(columns_clicked)
    dlg.add_star_button.clicked.connect(add_star_dialog)
    
    #MONTH.UI
    month = uic.loadUi("month.ui")
    flags = month.windowFlags()
    flags &= ~Qt.WindowMinimizeButtonHint
    month.setWindowFlags(flags)
    month.month_table_widget.itemDoubleClicked.connect(on_month_double_clicked)
    month_mag = month.month_mag
    month_start_date = month.month_start_date
    month_start_date.setDate(start_date)
    month_end_date = month.month_end_date
    month_end_date.setDate(month_start_date.date().addDays(90))
    month_submit_date = month.month_submit_date
    month_submit_date.clicked.connect(month_refresh)
    month_min_altitude = month.month_min_altitude
    month_min_altitude.textChanged.connect(month_min_altitude_changed)
    month_edit_star = month.edit_star
    month_edit_star.clicked.connect(edit_star)
    month_delete_star = month.delete_star  
    month_delete_star.clicked.connect(delete_star)
    month_simbad = month.month_simbad
    month_simbad.clicked.connect(go_to_simbad) 
        
    #OBS.UI
    obs_window = uic.loadUi("obs.ui")
    dlg.observatories_button.clicked.connect(open_obs)
    obs_window.obs_table.cellClicked.connect(on_cell_clicked_obs)
    obs_window.obs_select_button.clicked.connect(select_obs) 
    obs_window.obs_edit_button.clicked.connect(edit_obs)   
    obs_window.obs_del_button.clicked.connect(del_obs)
    obs_window.obs_add_button.clicked.connect(add_obs)
    obs_window.obs_back_button.clicked.connect(obs_window.close)
    cell_selected = False
    observatory_selected(selected_obs)
    refresh()
    
    #TEL.UI
    tel_window = uic.loadUi("tel.ui")
    dlg.telescopes_button.clicked.connect(open_tel)
    tel_window.tel_table.cellClicked.connect(on_cell_clicked_tel)
    tel_window.tel_select_button.clicked.connect(select_tel)
    tel_window.tel_edit_button.clicked.connect(edit_tel)
    tel_window.tel_del_button.clicked.connect(del_tel)
    tel_window.tel_add_button.clicked.connect(add_tel)
    tel_window.tel_back_button.clicked.connect(tel_window.close)
    cell_selected = False
    refresh()

    dlg.show()
    app.exec()