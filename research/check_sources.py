"""Check the shipped Lean text and its local import graph without running Lean."""
from pathlib import Path
from hashlib import sha256
import argparse
import graphlib
import json
import re

ROOT = Path(__file__).resolve().parent
DEPS = {"Lean", "Init", "Mathlib", "Complexitylib", "Std", "Lake"}
IMP = re.compile(r"^[ \t]*(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)[ \t]*$", re.M)
PROHIBITED = {"PNP", "FinalGate", "PNP.Main", "PNP.OpenProblems"}

def code(text):
    # Remove nested block comments, single-line comments and strings.
    # Imports of this distribution use one unquoted name per line.
    pos, depth, out = 0, 0, []
    for m in re.finditer(r'/-|-/|--|"(?:[^"\\\n]|\\.)*"',text):
        if m.start() < pos:
            continue
        t = m.group()
        if depth:
            if t == "/-":
                depth += 1
            if t == "-/":
                depth -= 1
                if not depth:
                    out.append("\n" * text[pos:m.end()].count("\n"))
                    pos = m.end()
        elif t == "/-":
            out.append(text[pos:m.start()] + " ")
            pos,depth = m.start(),1
        elif t == "--":
            out.append(text[pos:m.start()])
            pos = text.find("\n",m.end())
            if pos < 0:
                pos = len(text)
        elif t.startswith('"'):
            out.append(text[pos:m.start()] + " ")
            pos = m.end()
    if depth:
        raise ValueError("Unclosed block comment")
    return "".join(out) + text[pos:]

def need(ok, detail):
    if not ok:
        raise ValueError(detail)

def focused(mods, roots, queries, compare_build):
    record = json.loads((ROOT/"FocusedChecks.json").read_text(encoding="utf8"))
    need(record["toolchain"]==(ROOT/"lean-toolchain").read_text(encoding="utf8").strip(),
         "Check the recorded toolchain")
    results, groups = record["results"],record["groups"]
    checked = groups["queried"]
    need(checked["modules"]==sorted(m for m in mods if m.startswith("FW") and
        not mods[m]["same_as_pre3"]), "New FW module coverage differs")
    need(checked["roots"]==sorted(set(roots)&set(checked["modules"])), "Query roots differ")
    need(set(groups["reproduced"]["modules"])<=set(checked["modules"]), "Invalid source check")
    need(set(results)==set(checked["modules"])|set(groups["retained"]["modules"]),
         "Inconsistent result index")
    for group in [checked,groups["retained"]]:
        need(sum(len(results[m]["declarations"]) for m in group["modules"])==group["count"],
             "Inconsistent query count")
    names = set()
    for m, info in results.items():
        need(info["exit"]==0 and info["file"]==mods[m]["source"] and
             info["sha256"]==mods[m]["sha256"], "Record differs from source: "+m)
        decls = info["declarations"]
        need(len(queries[m])==len(decls) and all(n==q or n.endswith("."+q)
             for n,q in zip(decls,queries[m])), "Query names differ: "+m)
        for n, ax in decls.items():
            need(n not in names and set(ax.split(", "))<={"propext","Classical.choice","Quot.sound"},n)
            names.add(n)
        if compare_build:
            log = (ROOT/"build"/"logs"/(m+".log")).read_text(encoding="utf-8-sig")
            got = re.findall(r"^'(.+)' depends on axioms: \[([^\]]*)\]",log,re.M)
            need(got==list(decls.items()),"Lean output differs: "+m)
    need(len(names)==record["count"],"Total query count differs")
    print(f"{len(names)} recorded axiom queries checked against source and manifest")
    if compare_build:
        print("Recorded axiom lists also match local rebuild logs.")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-build",action="store_true",
                        help="also compare all focused axiom lists with complete local rebuild logs")
    args = parser.parse_args()
    index = json.loads((ROOT/"modules.json").read_text(encoding="utf8"))
    mods = index["modules"]
    core = {m for m,v in mods.items() if v["same_as_pre3"]}
    edited = {m for m,v in mods.items() if v.get("comments_only_since_pre3")}
    need(not core.intersection(edited),"Edited modules marked unchanged")
    need(sorted(edited)==json.loads((ROOT/"FocusedChecks.json").read_text(encoding="utf8"))
         ["comment_only_changes"],"Comment-only change list differs")
    graph,external,queries = {},set(),{}
    actual = {f.relative_to(ROOT/"src").as_posix() for f in (ROOT/"src").rglob("*") if f.is_file()}
    expected = {v["path"] for v in mods.values()}
    need(actual==expected, "File set differs: "+repr(sorted(actual ^ expected)[:5]))
    need(len(expected)==len(mods)==len({p.casefold() for p in expected}),"Duplicate module paths")
    for m,meta in mods.items():
        need(m not in PROHIBITED and re.fullmatch(r'\w+(?:\.\w+)*',m),m)
        path = m.replace(".", "/")+".lean"
        need(meta["path"]==path and meta["source"]=="src/"+path,m)
        b = (ROOT/"src"/path).read_bytes()
        need(sha256(b).hexdigest()==meta["sha256"],"Digest differs: "+m)
        content = code(b.decode("utf-8-sig").replace("\r\n","\n"))
        direct = list(dict.fromkeys(IMP.findall(content)))
        need(direct==meta["imports"],"Imports differ: "+m)
        # This is a spelling check on these sources, not an axiom audit.
        # OwnSweepBand uses "admit" as a named hypothesis.
        need(not re.search(r'\b(?:sorry|sorryAx)\b|^\s*(?:(?:private|public)\s+)?(?:axiom|admit)\b'
                           r'|\bby\s+admit\b',content,re.M),
             "Review placeholder or axiom command: "+m)
        queries[m] = re.findall(r'^#print axioms (\S+)',content,re.M)
        graph[m] = set(direct)&mods.keys()
        for dep in set(direct)-graph[m]:
            need(dep.split(".")[0] in DEPS,"Missing module: "+m+" imports "+dep)
            external.add(dep)
    order = list(graphlib.TopologicalSorter(graph).static_order())
    roots = sorted(mods.keys()-set().union(*graph.values()))
    need(roots==index["roots"] and len(order)==len(mods),"Check local roots")
    need(sorted(external)==index["upstream"],"Upstream import list differs")
    focused(mods,roots,queries,args.compare_build)
    print("Sources and direct imports checked. Lean was not run.")
    print(f"{len(mods)} files, {len(roots)} roots, {len(external)} upstream imports")
    print(f"{len(core)} marked as byte-identical to pre3, {len(edited)} comment-only edits, "
          f"{len(mods)-len(core)-len(edited)} additional sources")

if __name__=="__main__":
    main()
