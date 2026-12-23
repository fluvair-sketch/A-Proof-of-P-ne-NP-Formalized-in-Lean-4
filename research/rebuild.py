"""Check this distribution of local Lean sources, with no local .olean inputs.

On a fresh machine use --fetch to prepare the selected pinned upstream imports.
Alternatively point --deps at an existing .lake/packages directory. The
output cache lives under this distribution. Use a new directory for an
independent cold check. No generated Lean objects are in the archive.
"""
from pathlib import Path
import argparse
import concurrent.futures as futures
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
import threading
import time

ROOT = Path(__file__).resolve().parent
DEST = ROOT/"build"
LOG = DEST/"logs"
MANIFEST = json.loads((ROOT/"modules.json").read_text(encoding="utf8"))
MODULES = MANIFEST["modules"]
LOCK = threading.Lock()


def save(file, data):
    tmp = file.with_suffix(".partial")
    tmp.write_text(json.dumps(data, indent=1, ensure_ascii=False)+"\n",
                   encoding="utf-8", newline="\n")
    # Windows can refuse an atomic replace while a reader holds
    # the progress report open. Never re-run a compiler for this.
    for attempt in range(9):
        try:
            os.replace(tmp, file)
            return
        except PermissionError:
            if os.name != "nt" or attempt == 8:
                raise
            time.sleep(min(0.025 * 2**attempt, 1.0))


def timestamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


def event(kind, **data):
    rec = dict(utc=timestamp(), event=kind, **data)
    with LOCK, (DEST/"events.jsonl").open("a", encoding="utf8") as f:
        f.write(json.dumps(rec, ensure_ascii=False)+"\n")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def free_gib():
    if os.name == "nt":
        import ctypes as c
        buf = (c.c_ulonglong * 8)()
        buf[0] = c.sizeof(buf)
        if c.windll.kernel32.GlobalMemoryStatusEx(c.byref(buf)):
            return buf[2]/2**30
    return float("inf")


def select(roots):
    seen, chosen = set(), []
    def visit(m):
        if m in seen:
            return
        seen.add(m)
        info = MODULES[m]
        for dep in info["imports"]:
            if dep in MODULES:
                visit(dep)
        chosen.append(m)
    for root in roots:
        visit(root)
    return chosen


def verify(args, chosen):
    version = (ROOT/"lean-toolchain").read_text(encoding="utf8").strip().split(":v")[-1]
    actual = subprocess.check_output([args.lean, "--version"], cwd=ROOT, text=True).strip()
    if f"version {version}," not in actual:
        raise RuntimeError(f"need Lean {version}, found {actual}")
    print(actual, flush=True)
    deps = args.deps.resolve()
    libraries = sorted(deps.glob("*/.lake/build/lib/lean"))
    uses = sorted({d for m in chosen for d in MODULES[m]["imports"] if d not in MODULES
                   and d.split(".")[0] not in {"Init", "Lean", "Std", "Lake"}})
    if args.fetch:
        if deps != (ROOT/".lake/packages").resolve():
            raise ValueError("--fetch works only in the bundle's own .lake/packages")
        for i in range(0, len(uses), 24):
            subprocess.run([args.lake, "build", *("+"+d+":olean" for d in uses[i:i+24])],
                           cwd=ROOT, check=True)
        libraries = sorted(deps.glob("*/.lake/build/lib/lean"))
    upstream = json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf8"))
    pinned = {}
    for p in upstream["packages"]:
        name = p["name"].strip("«»")
        git = deps/name/".git"
        if (git/"HEAD").is_file():
            head = (git/"HEAD").read_text().strip()
            if head.startswith("ref: "):
                ref = head[5:]
                if (git/ref).is_file():
                    head = (git/ref).read_text().strip()
                elif (git/"packed-refs").is_file():
                    head = next((r.split()[0] for r in (git/"packed-refs").read_text().splitlines()
                                 if r.endswith(" "+ref)), "")
            if p["rev"] != head:
                raise RuntimeError(f"dependency revision differs for {name}: {head}")
            pinned[name] = head
    no_records = sorted(set(p["name"].strip("«»") for p in upstream["packages"])-pinned.keys())
    if no_records:
        print("No readable Git HEAD for: "+", ".join(no_records)+". Trust in these prebuilt libraries is external.",flush=True)
    missing = [d for d in uses
               if not any((p/Path(*d.split("."))).with_suffix(".olean").is_file() for p in libraries)]
    if missing:
        raise RuntimeError(f"prepare upstream dependencies with --fetch: {missing[:10]}")
    built = {}
    for m in chosen:
        meta = MODULES[m]
        path = Path(*m.split(".")).with_suffix(".lean")
        if path.as_posix() != meta["path"] or not re.fullmatch(r"\w+(?:\.\w+)*",m):
            raise ValueError(m)
        content = (ROOT/"src"/path).read_bytes()
        if digest(content) != meta["sha256"]:
            raise RuntimeError("source differs from manifest: "+m)
        depsig = [built[d] for d in meta["imports"] if d in MODULES]
        built[m] = digest(json.dumps([actual, meta["sha256"], depsig, upstream],
                                     sort_keys=True).encode())
    ctx = dict(os.environ)
    ctx["LEAN_NUM_THREADS"] = str(args.threads)
    ctx["LEAN_PATH"] = os.pathsep.join([str(DEST/"lib"), *map(str,libraries)])
    return dict(compiler=actual, upstream_HEAD=pinned, imports=len(uses)), ctx, built


def compile_one(m, sig, env, args):
    src = ROOT/"src"/MODULES[m]["path"]
    dst = (DEST/"lib"/MODULES[m]["path"]).with_suffix(".olean")
    dst.parent.mkdir(parents=True, exist_ok=True)
    ok = LOG/(m+".ok.json")
    # A module-system source also has .server/.private metadata. Missing
    # companion files invalidate that particular local build cache.
    section = any(line.strip()=="module" for line in src.read_text(encoding="utf-8-sig").splitlines()[:20])
    extra_ok = not section or all(Path(str(dst)+ext).is_file() for ext in (".server",".private"))
    if dst.exists() and ok.exists() and extra_ok:
        prev = json.loads(ok.read_text(encoding="utf8"))
        if prev.get("signature") == sig and digest(dst.read_bytes()) == prev.get("object"):
            return True, True, 0
    t0 = time.monotonic()
    with (LOG/(m+".log")).open("wb") as f:
        heavy = m == "K15Board"
        # The upstream K15 uniqueness argument has two large omega calls.
        # Keep this source unmodified and check it with one Lean thread.
        command = [args.lean, "-M11000" if heavy else "-M6144",
                   "-j1" if heavy else "-j"+str(args.threads), "-R", str(ROOT/"src"),
                   "-o", str(dst), str(src)]
        proc = subprocess.Popen(command, env=env, cwd=ROOT, stdout=f, stderr=subprocess.STDOUT,
                                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        event("start", module=m, pid=proc.pid)
        code = proc.wait()
    duration = round(time.monotonic()-t0, 2)
    event("exit", module=m, pid=proc.pid, code=code, seconds=duration)
    if code or not dst.is_file():
        return False, False, code or 98
    if m.startswith("Audit") and m in MANIFEST["roots"]:
        if "PASS " not in (LOG/(m+".log")).read_text(encoding="utf8", errors="replace"):
            return False, False, 97
    save(ok, dict(module=m, signature=sig, object=digest(dst.read_bytes()), seconds=duration))
    return True, False, 0


def build(args, rec):
    chosen = select(args.root or MANIFEST["roots"])
    rec.update(roots=args.root or MANIFEST["roots"], modules=len(chosen))
    summary, env, checksums = verify(args, chosen)
    rec.update(summary)
    order = {m:i for i,m in enumerate(chosen)}
    queue = {m:{d for d in MODULES[m]["imports"] if d in order} for m in chosen}
    done = set()
    active = {}
    failures = []
    fresh, reused = 0,0
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while active or queue:
            if not failures:
                for m in sorted(queue, key=order.get):
                    if len(active) >= args.jobs or (active and free_gib() < args.headroom):
                        break
                    if "K15Board" in active.values():
                        break
                    if queue[m] <= done:
                        if m == "K15Board" and active:
                            break
                        active[pool.submit(compile_one,m,checksums[m],env,args)] = m
                        del queue[m]
            save(DEST/"progress.json",dict(checked=len(done),target=len(chosen),
                                           active=list(active.values()),failures=failures,
                                           fresh=fresh,reused=reused,utc=timestamp(),pid=os.getpid()))
            if not active:
                if failures:
                    break
                raise RuntimeError("No available module, check dependency graph")
            complete, _ = futures.wait(active,return_when=futures.FIRST_COMPLETED)
            for f in complete:
                m = active.pop(f)
                passed, cache, code = f.result()
                if passed:
                    done.add(m)
                    reused += int(cache)
                    fresh += int(not cache)
                    if m in rec["roots"] or len(done)%50 == 0:
                        print(timestamp(),len(done),"/",len(chosen),m,flush=True)
                else:
                    failures.append(dict(module=m,exit=code))
                    print("FAILED",m,code,LOG/(m+".log"),flush=True)
    rec.update(checked=len(done),fresh=fresh,reused=reused,failures=failures)
    save(DEST/"progress.json",dict(checked=len(done),target=len(chosen),active=[],
                                   failures=failures,fresh=fresh,reused=reused,
                                   utc=timestamp(),pid=os.getpid()))
    return 1 if failures or len(done)!=len(chosen) else 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean",default="lean")
    ap.add_argument("--lake",default="lake")
    ap.add_argument("--fetch",action="store_true")
    ap.add_argument("--deps",type=Path,default=ROOT/".lake/packages")
    ap.add_argument("--root",nargs="+",metavar="MODULE")
    ap.add_argument("--jobs",type=int,default=1,choices=(1,2))
    ap.add_argument("--threads",type=int,default=2,choices=(1,2,3,4))
    ap.add_argument("--headroom",type=float,default=4.5)
    ap.add_argument("--inputs-only",action="store_true")
    args=ap.parse_args()
    for name in args.root or []:
        if name not in MODULES:
            ap.error("Unknown local root: "+name)
    if args.inputs_only:
        # Read-only local source and dependency checks. No object cache.
        verify(args, select(args.root or MANIFEST["roots"]))
        print("Inputs resolved. No local module compiled.", flush=True)
        sys.exit(0)
    LOG.mkdir(parents=True,exist_ok=True)
    rec = dict(pid=os.getpid(),started=timestamp(),exit=99)
    event("worker",pid=os.getpid())
    try:
        rec["exit"]=build(args,rec)
    except BaseException as exc:
        rec["error"]=repr(exc)
        raise
    finally:
        rec["finished"]=timestamp()
        save(DEST/("finish-"+str(os.getpid())+".json"),rec)
    sys.exit(rec["exit"])
