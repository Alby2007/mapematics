"""Snapshot daemon: polls every 30s for open windows and snapshots changed files.
Run in background for the whole session: python extract/generalise_v5/snapshot_daemon.py
"""
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(__file__))
sys.stdout.reconfigure(encoding='utf-8', errors='replace')
import harness

POLL = 30

def open_positions():
    if not os.path.exists(harness.LOG):
        return []
    open_seqs = {}
    for line in open(harness.LOG, encoding='utf-8'):
        rec = json.loads(line)
        if 'seq' not in rec or not isinstance(rec['seq'], int):
            continue
        if rec['event'] == 'start':
            open_seqs[rec['seq']] = True
        elif rec['event'] == 'end':
            open_seqs.pop(rec['seq'], None)
    return sorted(open_seqs)

def main():
    print('snapshot daemon running', flush=True)
    while True:
        for seq in open_positions():
            try:
                if harness.snapshot(seq):
                    print(f'{time.strftime("%H:%M:%S")} pos{seq}: new snapshot', flush=True)
            except Exception as e:
                print(f'pos{seq} snapshot error: {e}', flush=True)
        time.sleep(POLL)

if __name__ == '__main__':
    main()
