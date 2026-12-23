"""Fresh compilation and transitive axiom audit, with no network calls."""
import concurrent.futures as cf
import os
from pathlib import Path
import re
import subprocess
import tempfile
import sys

def modules(f):
    return set(re.findall(r"^import (Feasibility(?:\.\w+)*)\s*$", f.read_text(), re.M))

def run():
    os.chdir(Path(__file__).resolve().parent)
    files = {"Feasibility." + f.stem: f for f in sorted(Path("Feasibility").glob("*.lean"))}
    if not files or modules(Path("Feasibility.lean")) != set(files):
        raise SystemExit("Feasibility.lean must import every local proof module directly.")
    files["Feasibility"] = Path("Feasibility.lean")
    needs = {m: modules(f) for m,f in files.items()}
    for m, f in files.items():
        if not needs[m] <= files.keys():
            raise SystemExit(f"Unknown local import in {m}")
    n = int(os.environ.get("CHECK_JOBS", "3"))
    if n < 1:
        raise SystemExit("CHECK_JOBS must be positive.")
    subprocess.run(["lean","--version"],check=True)
    with tempfile.TemporaryDirectory(prefix=".proofcheck.",dir=".") as name:
        dest=Path(name).resolve()
        (dest / "Feasibility").mkdir()
        env = dict(os.environ,LEAN_NUM_THREADS="2")
        env["LEAN_PATH"] = os.pathsep.join([str(dest),env.get("LEAN_PATH","")])
        def compile_one(m):
            f=files[m]
            proc=subprocess.run(["lean","-DwarningAsError=true","-o",str(dest/f.with_suffix(".olean")),str(f)],
                                env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if proc.returncode:
                raise RuntimeError(f"Compilation failed for {m}\n{proc.stdout}")
            if proc.stdout.strip():
                print(proc.stdout,flush=True)
            print("checked",m,flush=True)
        with cf.ThreadPoolExecutor(max_workers=n) as pool:
            todo=set(files)
            done=set()
            active={}
            while todo or active:
                ready=[m for m in sorted(todo,key=lambda m:(m.endswith('FixedReplay'), m)) if needs[m] <= done]
                for m in ready[:n-len(active)]:
                    active[pool.submit(compile_one,m)]=m
                    todo.remove(m)
                if not active:
                    raise RuntimeError("Circular local imports")
                for f in cf.wait(active,return_when=cf.FIRST_COMPLETED).done:
                    f.result()
                    done.add(active.pop(f))
        print(f"Compiled {len(files)-1} modules plus the aggregate in an empty output directory.",flush=True)
        for f in ["Audit.lean","Endpoints.lean"]:
            print("lean -t0 -DwarningAsError=true",f,flush=True)
            subprocess.run(["lean","-t0","-DwarningAsError=true",f],env=env,check=True)
    expected=Path("grid.txt").read_text().splitlines()
    actual=subprocess.check_output([sys.executable,"audit_grid.py"],text=True).splitlines()
    if expected != actual:
        raise RuntimeError("Grid regression differs from grid.txt")
    print("Finite grid output agrees with grid.txt. All checks passed.",flush=True)

if __name__ == "__main__":
    run()
