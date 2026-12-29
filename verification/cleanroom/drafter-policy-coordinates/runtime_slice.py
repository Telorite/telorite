"""Small independent first mock projection, exact rows from full products."""
import json
from pathlib import Path
R=Path(__file__).parent
terminal=[json.loads(l) for l in (R/"terminal-coordinate.jsonl").read_text().splitlines()]
refresh=[json.loads(l) for l in (R/"refresh-coordinate.jsonl").read_text().splitlines()]
f8=[r for r in terminal if r["input"]["class"]=={"kind":"RetryAfter","scope":"global","delay":3}
    and ((r["input"]["budget"]==1 and r["input"]["fits_deadline"]) or
         (r["input"]["delivery"]=="Rejected" and not r["input"]["matching_receipt"] and
          ((r["input"]["budget"]==0 and r["input"]["fits_deadline"]) or
           (r["input"]["budget"]==1 and not r["input"]["fits_deadline"]))))]
assert len(f8)==16
def get(**kw):
    base={"now":10,"expires":True,"receipt":"confirmed","dirty":True,"phase":"ready",
          "refresh_at":10,"coalesce_at":15,"min_at":9,"retry_at":9}
    base.update(kw)
    hits=[r for r in refresh if r["input"]==base]
    assert len(hits)==1,(base,len(hits))
    return hits[0]
f9=[
 get(), # due while dirty still coalescing
 get(coalesce_at=9), # due plus ordinary dirty eligibility
 get(refresh_at=11), # maintenance future before long coalesce
 get(refresh_at=15,coalesce_at=11), # dirty wake before maintenance
 get(min_at=12), # independent minimum gate
 get(retry_at=13), # independent retry gate
 get(dirty=False), # due independently of dirty
 get(expires=False), # no periodic maintenance, ordinary coalesce
 get(receipt="absent",coalesce_at=9), # initial dirty preview
 get(receipt="unknown",coalesce_at=9), # no confirmed maintenance anchor
 get(phase="busy"), # no concurrent backend
 get(phase="terminal"), # closed worker
 get(now=11,refresh_at=15,coalesce_at=11), # ordinary ready before maintenance
]
assert len({r["id"] for r in f9})==13
rows=f8+f9
(R/"runtime-priority-slice.jsonl").write_text("".join(json.dumps(r,sort_keys=True,separators=(",",":"))+"\n" for r in rows))
print(f"Priority slice: {len(f8)} terminal retry coordinates + {len(f9)} refresh deadline/order coordinates; abstract expected policy, no runtime observation")
