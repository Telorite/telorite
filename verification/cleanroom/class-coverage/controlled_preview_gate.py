"""Frozen independent public projection, not full model refinement or release admission."""
import hashlib,json,re
from collections import Counter
from pathlib import Path
DOMAIN='drafter_controlled_v3'
TEST='drafter_controlled_preview::independent_drafter_preview_refresh_controlled_classes_v3'
FIXTURE='crates/teloxide/tests/fixtures/cleanroom/drafter-controlled-preview-v3.jsonl'
PLAN='crates/teloxide/tests/fixtures/cleanroom/drafter-controlled-preview-plan-v3.json'
PREVIOUS_FIXTURE='crates/teloxide/tests/fixtures/cleanroom/drafter-controlled-preview-v2.jsonl'
PREVIOUS_PLAN='crates/teloxide/tests/fixtures/cleanroom/drafter-controlled-preview-plan-v2.json'
HASHES={FIXTURE:'9adf75488f8835598a1ac75e88e6d855361708eb1c37913410837fddbd1bd69a',PLAN:'8e9879aa5e73a69e6300e9ae331468eb59958bd6761aa0be6b0e7f57970ac643',PREVIOUS_FIXTURE:'fcb71209832fce7f1e70de41e97d8f5c33e81a227a1ee203090a935c87da520a',PREVIOUS_PLAN:'618ca5f341ed77d9614f53ab119825a5f39a519241e0d98133bc28861ce26616'}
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
    check(plan['schema']=='drafter-preview-controlled-adapter-plan-v3' and plan['raw_marker_domain']==DOMAIN and plan['selected_count']==len(rows)==24,'wrong selected domain')
    check(plan['fixture_sha256']==HASHES[FIXTURE] and len(set(plan['selected_ids']))==24,'wrong frozen plan identity')
    original=plan['pending_original_recovery']; later=plan['pending_later_admission']
    check(len(original)==4 and set(later)=={'after_refusal'} and isinstance(later['after_refusal'],str) and later['after_refusal'],'pending boundary drift')
    check(plan['source_v2_fixture_sha256']==HASHES[PREVIOUS_FIXTURE] and plan['source_v2_plan_sha256']==HASHES[PREVIOUS_PLAN],'v2 source provenance drift')
    old={r['trace_id']:r for r in map(unique_json,source[PREVIOUS_FIXTURE].splitlines())}
    replaced=plan['replaced_v2_ids']; retained=set(plan['retained_v2_ids'])
    check(len(old)==24 and len(retained)==22 and len(replaced)==2 and retained.isdisjoint(replaced) and retained|set(replaced)==set(old),'v2 identity crosswalk drift')
    check(set(plan['selected_ids'])==retained|set(replaced.values()) and all(i.startswith('DMK3-') for i in replaced.values()),'wrong v3 replacement identity')
    pending={'original_recovery':original,'later_admission':later}
    ws={}; diagnostics=set(); admission_cuts={}
    all_fields={'backend_calls','outcome','permit','error_observer','error_metrics','grant_refusal','flush_admission'}
    for r in rows:
        tid=r['trace_id']; check(re.fullmatch(r'DMK[23]?-[0-9a-f]{20}',tid) and tid not in ws,'duplicate or invalid ID')
        check(r['schema'] in ('drafter-controlled-preview-v3','drafter-controlled-preview-v2','drafter-controlled-mock-v1'),'unsupported row schema')
        if tid in retained: check(canon(r)==canon(old[tid]),'retained v2 row changed')
        steps=r['steps']; projected=[]; admitted={}
        for i,s in enumerate(steps):
            v=s['expected']; keys=set(v); check(keys<=all_fields,'unknown projected field')
            if 'flush_admission' in keys:
                check(keys=={'flush_admission'} and s['cut']=='flush' and tid in replaced.values(),'admission must be a dedicated actual cut')
                entries=v['flush_admission'];check(isinstance(entries,list) and len(entries)==1,'missing or extra admitted caller')
                witness=entries[0];check(set(witness)=={'caller','revision_from_push','segment_from'} and witness['segment_from']=='spawn','malformed FlushStart witness')
                actions=s['actions']; matches=[x for x in actions if x['kind']=='wait_flush_admission']
                check(len(matches)==1 and {k:matches[0][k] for k in witness}==witness and witness['caller'] not in admitted,'admission action/witness mismatch')
                admitted[witness['caller']]=i;admission_cuts[tid]=i
            elif s['cut']=='flush_confirmed_barrier':
                check(i==len(steps)-1 and v=={'outcome':{'kind':'flush_confirmed'}},'barrier projection must be terminal and result-only')
                diagnostics.update(((tid,'barrier'),(tid,'final')))
            elif 'grant_refusal' in keys:
                check(keys in ({'backend_calls','grant_refusal','permit'},{'backend_calls','grant_refusal','permit','outcome'}) and v['backend_calls']==v['permit']==[] and v['grant_refusal']==[{'op':'preview','error':'QueueFull'}],'refusal projection drift')
                if 'outcome' in keys:
                    check(v['outcome']=={'kind':'flush_rate_limiter'},'wrong typed refusal')
                    caller=[a['caller'] for a in s['actions'] if a['kind']=='poll_result' and a.get('mode')=='rate_limiter']
                    check(len(caller)==1 and caller[0] in admitted and admitted[caller[0]]<i,'typed refusal has no earlier actual FlushStart cut')
                diagnostics.add((tid,'refusal:'+str(i)))
            elif keys:
                check({'backend_calls','permit','error_observer','error_metrics'}<=keys,'ordinary cut lost required projected field')
            projected.append(v)
        ws[tid]=projected
    check(set(ws)==set(plan['selected_ids']) and not(set(ws)&set(original)) and set(admission_cuts)==set(replaced.values()), 'selected, pending or actual admission ID mismatch')
    check(sum(k=='barrier' for _,k in diagnostics)==5 and sum(k=='final' for _,k in diagnostics)==5 and sum(k.startswith('refusal:') for _,k in diagnostics)==3,'diagnostic inventory drift')
    return ws,diagnostics,pending,admission_cuts

def diagnostic_key(line):
    # Deliberately validate presence/identity, never require empty diagnostic values.
    m=re.fullmatch(r'(DMK[23]?-[0-9a-f]{20}): barrier-only actual method count=\d+, prior observed=\d+, optional refusal=.+, classified errors since prior cut=.+, error metric deltas=.+; absolute absence not projected',line)
    if m:return (m[1],'barrier')
    m=re.fullmatch(r'(DMK[23]?-[0-9a-f]{20}): final barrier actual pending gate=(?:true|false), backend method count=\d+, previous count=\d+, extra actual completions=.+; no absolute absence claim',line)
    if m:return (m[1],'final')
    m=re.fullmatch(r'(DMK[23]?-[0-9a-f]{20}) cut (\d+): actual optional classified observer=.+, metrics=.+',line)
    if m:return (m[1],'refusal:'+m[2])
    return None

def verify_section(root, raw):
    ws,required,pending,admission_cuts=load(root)
    actual={}; diag={}; admission_receipts={}; section=False; count=0; sections=0; group=False; group_success=False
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
            observed=unique_json(parts[3]);check(canon(observed)==canon(ws[tid]),'actual projected fields differ: '+tid)
            actual[tid]={'line':no,'raw_line_sha256':sha(line.encode())}
            if tid in admission_cuts:
                cut=admission_cuts[tid]
                admission_receipts[tid]={'cut':cut,'line':no,'raw_line_sha256':sha(line.encode()),'actual':observed[cut]['flush_admission']}
        elif section and MARKER in line:
            raise Invalid('foreign or malformed marker inside controlled section')
        key=diagnostic_key(line)
        if key:
            check(section and key in required and key not in diag,'unknown/duplicate/misplaced diagnostic')
            diag[key]={'line':no,'raw_line_sha256':sha(line.encode())}
        elif section and ('barrier-only actual' in line or 'final barrier actual' in line or 'actual optional classified observer' in line): raise Invalid('malformed boundary diagnostic')
    check(not group and count==sections==1 and group_success,'missing exact successful observer group')
    check(set(actual)==set(ws) and set(diag)==required and set(admission_receipts)==set(admission_cuts),'missing actual observations, FlushStart receipts or boundary diagnostics')
    return {'domain':DOMAIN,'raw_sha256':sha(raw),'projection_receipts':actual,'boundary_diagnostics':{':'.join(k):v for k,v in diag.items()},'actual_flush_admissions':admission_receipts,'pending_boundaries':pending,'scope':'bounded runtime comparison only; CI authentication and semantic admission separate'}

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--root',required=True,type=Path);p.add_argument('--log',required=True,type=Path);a=p.parse_args()
    print(json.dumps(verify_section(a.root,a.log.read_bytes()),indent=2,sort_keys=True))
