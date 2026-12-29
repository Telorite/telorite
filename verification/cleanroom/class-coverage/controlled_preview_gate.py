"""Frozen independent public projection, not full model refinement or release admission."""
import hashlib,json,re
from collections import Counter
from pathlib import Path
DOMAIN='drafter_controlled_v2'
TEST='drafter_controlled_preview::independent_drafter_preview_refresh_controlled_classes_v2'
FIXTURE='crates/teloxide/tests/fixtures/cleanroom/drafter-controlled-preview-v2.jsonl'
PLAN='crates/teloxide/tests/fixtures/cleanroom/drafter-controlled-preview-plan-v2.json'
HASHES={FIXTURE:'fcb71209832fce7f1e70de41e97d8f5c33e81a227a1ee203090a935c87da520a',PLAN:'618ca5f341ed77d9614f53ab119825a5f39a519241e0d98133bc28861ce26616'}
MARKER='CLASS_TRACE_RAW'
class Invalid(ValueError): pass
def check(value,why):
    if not value: raise Invalid(why)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def unique_json(raw):
    def pairs(xs):
        d={}
        for k,v in xs:
            check(k not in d,'duplicate JSON field '+k); d[k]=v
        return d
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=lambda x: (_ for _ in ()).throw(Invalid('invalid JSON constant')))
def canon(x): return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def load(root):
    source={p:(root/p).read_bytes() for p in HASHES}
    check(all(sha(source[p])==h for p,h in HASHES.items()),'frozen controlled-preview input drift')
    plan=unique_json(source[PLAN]); rows=[unique_json(l) for l in source[FIXTURE].splitlines()]
    check(plan['schema']=='drafter-preview-controlled-adapter-plan-v2' and plan['raw_marker_domain']==DOMAIN and plan['selected_count']==len(rows)==24,'wrong selected domain')
    check(plan['fixture_sha256']==HASHES[FIXTURE] and len(set(plan['selected_ids']))==24,'wrong frozen plan identity')
    pending=plan['mapping']['pending_original_recovery']; check(len(pending)==4 and plan['pending_count']==4,'recovery pending boundary drift')
    ws={}; diagnostics=set()
    all_fields={'backend_calls','outcome','permit','error_observer','error_metrics','grant_refusal'}
    for r in rows:
        tid=r['trace_id']; check(re.fullmatch(r'DMK2?-[0-9a-f]{20}',tid) and tid not in ws,'duplicate or invalid ID')
        check(r['schema'] in ('drafter-controlled-preview-v2','drafter-controlled-mock-v1'),'unsupported row schema')
        steps=r['steps']; projected=[]
        for i,s in enumerate(steps):
            v=s['expected']; keys=set(v); check(keys<=all_fields,'unknown projected field')
            if s['cut']=='flush_confirmed_barrier':
                check(i==len(steps)-1 and v=={'outcome':{'kind':'flush_confirmed'}},'barrier projection must be terminal and result-only')
                diagnostics.update(((tid,'barrier'),(tid,'final')))
            elif 'grant_refusal' in keys:
                check(keys in ({'backend_calls','grant_refusal','permit'},{'backend_calls','grant_refusal','permit','outcome'}) and v['backend_calls']==v['permit']==[] and v['grant_refusal']==[{'op':'preview','error':'QueueFull'}],'refusal projection drift')
                if 'outcome' in keys: check(v['outcome']=={'kind':'flush_rate_limiter'},'wrong typed refusal')
                diagnostics.add((tid,'refusal:'+str(i)))
            elif keys:
                check({'backend_calls','permit','error_observer','error_metrics'}<=keys,'ordinary cut lost required projected field')
            projected.append(v)
        ws[tid]=projected
    check(set(ws)==set(plan['selected_ids']) and not(set(ws)&set(pending)), 'selected or pending ID mismatch')
    check(sum(k=='barrier' for _,k in diagnostics)==5 and sum(k=='final' for _,k in diagnostics)==5 and sum(k.startswith('refusal:') for _,k in diagnostics)==3,'diagnostic inventory drift')
    return ws,diagnostics,pending

def diagnostic_key(line):
    # Deliberately validate presence/identity, never require empty diagnostic values.
    m=re.fullmatch(r'(DMK2?-[0-9a-f]{20}): barrier-only actual method count=\d+, prior observed=\d+, optional refusal=.+, classified errors since prior cut=.+, error metric deltas=.+; absolute absence not projected',line)
    if m:return (m[1],'barrier')
    m=re.fullmatch(r'(DMK2?-[0-9a-f]{20}): final barrier actual pending gate=(?:true|false), backend method count=\d+, previous count=\d+, extra actual completions=.+; no absolute absence claim',line)
    if m:return (m[1],'final')
    m=re.fullmatch(r'(DMK2?-[0-9a-f]{20}) cut (\d+): actual optional classified observer=.+, metrics=.+',line)
    if m:return (m[1],'refusal:'+m[2])
    return None

def verify_section(root, raw):
    ws,required,pending=load(root)
    actual={}; diag={}; section=False; count=0; sections=0; group=False; group_success=False
    for no,line in enumerate(raw.decode('utf-8').splitlines(),1):
        if re.fullmatch(r'running \d+ tests?',line):
            check(not group,'unfinished test group');group=True
        if line.startswith('test '+TEST+' ... '):
            check(group and line=='test '+TEST+' ... ok','observer failed/skipped');count+=1
        if re.fullmatch(r'---- .+ stdout ----',line):
            section=line=='---- '+TEST+' stdout ----'
            if section: check(group and count==1,'wrong stdout group');sections+=1
        elif line in ('successes:','failures:','----'): section=False
        elif line.startswith('test result:'):
            if sections and not group_success:
                check(group and re.fullmatch(r'test result: ok\. \d+ passed; 0 failed; \d+ ignored; \d+ measured; \d+ filtered out; finished in [0-9.]+s',line),'unsuccessful observer group');group_success=True
            group=False;section=False
        if line.startswith(MARKER+'\t'+DOMAIN+'\t'):
            parts=line.split('\t',3);check(section and len(parts)==4,'controlled witness outside exact stdout')
            tid=parts[2];check(tid in ws and tid not in actual,'unknown/duplicate witness '+tid)
            check(canon(unique_json(parts[3]))==canon(ws[tid]),'actual projected fields differ: '+tid)
            actual[tid]={'line':no,'raw_line_sha256':sha(line.encode())}
        elif section and MARKER in line:
            raise Invalid('foreign or malformed marker inside controlled section')
        key=diagnostic_key(line)
        if key:
            check(section and key in required and key not in diag,'unknown/duplicate/misplaced diagnostic')
            diag[key]={'line':no,'raw_line_sha256':sha(line.encode())}
        elif section and ('barrier-only actual' in line or 'final barrier actual' in line or 'actual optional classified observer' in line): raise Invalid('malformed boundary diagnostic')
    check(not group and count==sections==1 and group_success,'missing exact successful observer group')
    check(set(actual)==set(ws) and set(diag)==required,'missing actual observations or boundary diagnostics')
    return {'domain':DOMAIN,'raw_sha256':sha(raw),'projection_receipts':actual,'boundary_diagnostics':{':'.join(k):v for k,v in diag.items()},'pending_recovery':pending,'scope':'bounded runtime comparison only; CI authentication and semantic admission separate'}

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--root',required=True,type=Path);p.add_argument('--log',required=True,type=Path);a=p.parse_args()
    print(json.dumps(verify_section(a.root,a.log.read_bytes()),indent=2,sort_keys=True))
