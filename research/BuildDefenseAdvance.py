"""Build the opening certificate with four local Lean compiler processes.

Requires the baseline modules from ClockAndEndgames.md. No services are started.
Every compiler has a timeout, and interruption terminates its child processes.
"""
import concurrent.futures
import os
import pathlib
import signal
import subprocess
import threading
import time

root = pathlib.Path(__file__).parent.resolve()
fc = pathlib.Path(os.environ.get('OMA_FC', root.parent/'formal-conjectures'))
if not fc.exists():
    fc = root.parent/'.oma'/'formal-conjectures'
env = dict(os.environ, LEAN_PATH=str(root))
start = time.monotonic()
deadline = start + 1500
stopped = threading.Event()
lock = threading.Lock()
children = set()

def stop(signum, frame):
    stopped.set()
    with lock:
        for child in list(children):
            child.terminate()
    raise KeyboardInterrupt

signal.signal(signal.SIGINT, stop)
signal.signal(signal.SIGTERM, stop)

def compile_module(name, log):
    if stopped.is_set(): return 130
    if time.monotonic() >= deadline: return 125
    cmd = ['lake','env','lean','-DautoImplicit=false',
           '-DrelaxedAutoImplicit=false','-DwarningAsError=true',
           '-R',str(root),'-o',str(root/(name+'.olean')),str(root/(name+'.lean'))]
    child = subprocess.Popen(cmd,cwd=fc,env=env,stdout=log,stderr=subprocess.STDOUT)
    with lock:
        children.add(child)
    try:
        return child.wait(timeout=max(1,min(750,deadline-time.monotonic())))
    except subprocess.TimeoutExpired:
        child.kill()
        child.wait()
        return 124
    finally:
        with lock:
            children.discard(child)

def build(i):
    name = f'ChessDefenseAdvanceData{i:02d}'
    log_path = root/(name+'.log')
    with log_path.open('w') as log:
        code = compile_module(name,log)
        if code == 0: code = compile_module(f'ChessDefenseAdvance{i:02d}',log)
    return i,code,round(time.monotonic()-start,1),str(log_path)

if __name__ == '__main__':
    for module in ['ChessBlackThreatsF6','ChessDefenseAdvance','ChessDefenseAdvanceControls']:
        with (root/(module+'.log')).open('w') as log:
            code = compile_module(module,log)
        if code: raise SystemExit(code)
    order = [0,9,17,8,1,2,3,4,5,6,7,10,11,12,13,14,15,16,18,19]
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
        tasks = [executor.submit(build,i) for i in order]
        for done in concurrent.futures.as_completed(tasks):
            result = done.result()
            results.append(result)
            print(result,flush=True)
    if any(result[1] for result in results): raise SystemExit(1)
    with (root/'ChessDefenseAdvanceRoot.log').open('w') as log:
        code = compile_module('ChessDefenseAdvanceRoot',log)
    print('root',code,flush=True)
    raise SystemExit(code)
