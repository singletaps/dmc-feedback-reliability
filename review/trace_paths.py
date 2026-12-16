"""Generate per-root reachability and path tables using Trace.lean TSV output.

Run python3 review/trace_paths.py /path/to/edges.tsv from the revision root.
"""
from collections import deque
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent.parent
review = root / "review"
rows = [line.split("\t") for line in Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()]
graph = {name:(mod, kind, ty.split(), both.split()) for mod,kind,name,ty,both in rows}
assert len(graph)==len(rows)
names = re.findall(r"^#print axioms (\S+)", (root/"Lean/AuditFeedbackDMC.lean").read_text(),re.M)
assert len(names)==len(set(names))==79

def closure(start, types):
    parents = {start:None}
    todo = deque([start])
    while todo:
        x=todo.popleft()
        _,kind,ty,both=graph[x]
        # Follow each theorem's type only in the statement view.
        # For non-theorems also visit the body (including bundled proof fields).
        for y in sorted(ty if types and kind=="thm" else both):
            if y not in parents:
                parents[y]=x
                todo.append(y)
    return parents

def path(parents, target):
    trail=[]
    while target is not None:
        trail.append(target)
        target=parents[target]
    return " -> ".join(reversed(trail))

cover=["root\tmodule\tdeclaration_line\tstatement_local\tstatement_plus_proof_local\tlocal_theorem_entries\tlocal_modules\tother_named_roots_reached"]
traces=["root\ttarget\thops\tone_shortest_local_path"]
all_local=set()
prefix="FeedbackDMC."
key_names=[prefix+n for n in [
    "DMC","FeedbackEncoder","FeedbackCode","pathProb","condErr","optAvgErr","optMaxErr",
    "exactMsgCount","expAv","expMax","disjointSupportCount","kappa","spherePackingExp",
    "TrackA.E_game","TrackA.S_msg","TrackA.A_msg","TrackB.E_smooth_A","TrackD.criticalExp",
    "TrackD.P_eQ","TrackD.P_e","TrackD.DQParams","TrackD.DQFeasible_rat","TrackD.duEncoder",
    "TrackD.duDecoder","TrackD.duCode","TrackD.duCode_condErr_le","TrackD.extract_DR_expAvReal_eventually_le",
    "TrackD.restore_DU_achievability_sharp","TrackD.dtRun","TrackD.optAvgErr_exactMsgCount_pos",
    "TrackD.ds_integer_block_core","TrackD.dmSetup","TrackC.optDelayedMaxErr","U_n","g_n","T_n"]]
key_names.append("RateChecks.Endpoint.endpoint_limits")
for i,start in enumerate(names):
    decl=graph[start]
    assert decl[1]=="thm"
    source=(root/"Lean"/(decl[0].replace(".","/")+".lean")).read_text()
    hit=re.search(r'^(?:theorem|lemma) '+re.escape(start.split('.')[-1])+r'(?=\s|$)',source,re.M)
    if not hit: raise ValueError(start)
    line=source[:hit.start()].count("\n")+1
    p=closure(start,False)
    all_local.update(p)
    named=[x for x in names if x!=start and x in p]
    cover.append("\t".join(map(str,[start,decl[0],line,len(closure(start,True)),len(p),
                           sum(graph[node][1]=="thm" for node in p),len({graph[node][0] for node in p}),",".join(named)])))
    if i in [0,1,2,3,11,23,47,48,50,55,63,64,65,77,78]:
        for x in dict.fromkeys(named+key_names):
            if x not in p or x==start: continue
            trail=path(p,x)
            traces.append(f"{start}\t{x}\t{trail.count(' -> ')}\t{trail}")
for filename,data in (("declarations.tsv",cover),("proof_paths.tsv",traces)):
    (review/filename).write_text("\n".join(data)+"\n",encoding="utf-8")
print("Local names (including generated entries)",len(graph))
print("Local names reached from 79 roots",len(all_local))
print("Representative paths",len(traces)-1)
print("Root, module, line and counts",*cover[1].split("\t")[:7])

