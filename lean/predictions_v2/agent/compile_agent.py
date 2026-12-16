"""Compile agent proof attempts in parallel, report pass/fail."""
import subprocess, sys, os, json
from concurrent.futures import ThreadPoolExecutor

def compile_one(path):
    env = dict(os.environ); env['ELAN_HOME'] = os.path.abspath('.tools/elan-home')
    try:
        lake = os.path.abspath('.tools/elan-home/bin/lake.exe')
        p = subprocess.run([lake, 'env', 'lean', path], capture_output=True, text=True, encoding='utf-8', errors='replace',
                           cwd='lean', timeout=300, env=env)
        out = ((p.stdout or '') + (p.stderr or '')).strip()
        return path, p.returncode, out
    except subprocess.TimeoutExpired:
        return path, -1, 'TIMEOUT'

def main(ids):
    paths = [f'predictions_v2/agent/{i}.lean' for i in ids]
    results = {}
    with ThreadPoolExecutor(max_workers=5) as ex:
        for path, rc, out in ex.map(compile_one, paths):
            rid = os.path.basename(path).replace('.lean','')
            results[rid] = {'rc': rc, 'output': out[-1500:] if out else ''}
            status = 'PASS' if rc == 0 else 'FAIL'
            first = out.split('\n')[0][:150] if out else '(clean)'
            print(f'{status} {rid:28s} {first}', flush=True)
    json.dump(results, open('data/predictions_v2/agent_compile.json','w'), indent=1)

if __name__ == '__main__':
    main(sys.argv[1:])
