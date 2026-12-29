"""Finite extensional reference tables; no source or Lean implementation input."""
from itertools import product
from pathlib import Path
import csv
root = Path(__file__).parent
parties = {"U1": 1, "U2": 2, "S": None, "A": None}
relations = {("U1", "U2"), ("U2", "U1")}
eligible = {("created", a, t, True, True) for a,t in relations}
rows = []
for k,a,t,c,v in product(("created", "edited"), parties, parties, (False,True), (False,True)):
    actor,target = parties[a],parties[t]
    relation = (a,t) in relations
    edge = (actor,target) if (k,a,t,c,v) in eligible else None
    rows.append((k,a,t,c,v,actor,target,relation,edge,k=="edited"))
assert len(rows)==128
with (root/"EventOpsEditProjectionTraces.tsv").open("w") as f:
    w=csv.writer(f, delimiter="\t", lineterminator="\n")
    w.writerow(["kind","author","reply_target","nonempty_command","valid_shape","actor","target","reply_other","interaction","subscribed_edit"])
    w.writerows(rows)

def party(p): return {"U1":".user 1","U2":".user 2","S":".senderChat","A":".absent"}[p]
def option(x): return "none" if x is None else f"some {x}"
def b(x): return str(x).lower()
def edge(x): return "none" if x is None else f"some ⟨{x[0]},{x[1]}⟩"
lines=["import EventOpsEditProjectionContract", ""]
for k,a,t,c,v,actor,target,rel,e,sub in rows:
    obs=f"⟨.{k},{party(a)},{party(t)},{b(c)},{b(v)}⟩"
    expect=f"⟨{option(actor)},{option(target)},.notIndependentlyObserved,{b(rel)},{edge(e)},.{k}⟩"
    lines.append(f"example : normalize {obs} = {expect} ∧ editSubscriber true (normalize {obs}) = {b(sub)} ∧ editSubscriber false (normalize {obs}) = false := by decide")
(root/"EventOpsEditProjectionWitnesses.lean").write_text("\n".join(lines)+"\n")

# Explicit negative controls by altering one expected observable at a time.
mutations = {
    "edited creates interaction": lambda r: r[0]=="edited" and r[7] and r[3] and r[4],
    "edited actor hidden": lambda r: r[0]=="edited" and r[5] is not None,
    "sender-chat fake user": lambda r: r[1]=="S",
    "self reply target removed": lambda r: r[1]==r[2] and r[6] is not None,
    "empty command admitted": lambda r: r[0]=="created" and r[7] and not r[3] and r[4],
    "invalid shape admitted": lambda r: r[0]=="created" and r[7] and r[3] and not r[4],
    "edit subscription suppressed": lambda r: r[9],
}
for name, violates in mutations.items():
    failures=[r for r in rows if violates(r)]
    assert failures
    print(f"negative control {name}: {len(failures)}/{len(rows)} differ; witness {failures[0]}")
print(f"{len(rows)} finite expectation rows; {sum(r[8] is not None for r in rows)} new interaction rows; {sum(r[0]=='edited' for r in rows)} edit rows")
