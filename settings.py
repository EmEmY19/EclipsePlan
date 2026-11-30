import pickle

settings = {
    'star_file': 'main_table.csv',
    'observatory_file': 'obs.csv',
    'telescope_file': 'tls.csv',
    'mst': 40.0,
    'min_alt': 30.0,
    'selected_obs': 5,
    'selected_tls': 5,
    'columns_active': [False, False, True, True, True, True, True, True, True, False, False]
}

with open('settings.dat', 'wb') as file:
    pickle.dump(settings, file)