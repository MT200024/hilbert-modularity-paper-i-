"""Bounded completion-driven public Paper I verification.
No private manuscript, paid API, default-branch write, or theorem weakening.
"""
import ast, hashlib, json, os, re, subprocess, time, zipfile
from pathlib import Path
from amrfvs import article_pipeline, article_projects, resource_manager, reuse_audit
from amrfvs import public_prerequisite_campaign, research_synthesis, mathematical_proof_agent, semantic_formalizer
from amrfvs.prerequisite_developer import suggest

BASE="ffffe2338f1d68210f51c95936e3db222ac51194"
ENGINE="4225d75873afc8a3882afdf5c4d0477ca5f60360"
BRANCH="amrfvs/deep-cusp-continuous"
ROOT=Path(os.environ["GITHUB_WORKSPACE"])/"research"
ENG=Path(os.environ["GITHUB_WORKSPACE"])/"engine"
OUT=Path(os.environ["GITHUB_WORKSPACE"])/"evidence"
OUT.mkdir(exist_ok=True)
FILES={"helper":"HilbertModularity/NumberTheory/LocalFieldMorphisms.lean",
45:"HilbertModularity/Hypergeometric/PrimePlusConductorResidueComparison.lean",
46:"HilbertModularity/Hypergeometric/PrimePlusExtendedChecklist.lean"}
TARGETS={41:"AlgebraicGeometry.Scheme.functionFieldMapOfGenericPoint_comp_of_curves",
45:"HilbertModularity.Hypergeometric.chosenConductorNativeIntegerMap_isLocalHom",
46:"HilbertModularity.Cyclotomic.realToFullConductorIntegerMap_isLocalHom"}
CONTROL={"scripts/amrfvs_continuous.py",".github/workflows/amrfvs-deep-cusp-continuous.yml",".amrfvs/continuous-state.json"}
PRIORITY=(48,12,26,51,52)
MODULE="HilbertModularity"

def git(*args,root=ROOT):
    return subprocess.check_output(["git","-C",str(root),*args],text=True)

def save(name,value):
    path=OUT/name
    path.parent.mkdir(parents=True,exist_ok=True)
    temp=path.with_suffix(path.suffix+".tmp")
    temp.write_text(json.dumps(value,indent=2,ensure_ascii=False)+"\n")
    temp.replace(path)

def guard():
    assert os.environ["GITHUB_REF"]=="refs/heads/"+BRANCH
    assert git("rev-parse","HEAD").strip()==os.environ["GITHUB_SHA"]
    assert git("rev-parse","HEAD",root=ENG).strip()==ENGINE
    source=(ENG/".github/workflows/local-field-prerequisites.yml").read_text()
    helper=ast.literal_eval(next(l.strip()[7:] for l in source.splitlines() if l.strip().startswith("helper=")))
    bodies=ast.literal_eval(next(l.strip()[7:] for l in source.splitlines() if l.strip().startswith("bodies=")))
    # The standalone helper does not use NumberField scope; its minimal module does not import it.
    helper=helper.replace("open scoped ValuativeRel NumberField\n","open scoped ValuativeRel\n")
    old=git("show",BASE+":"+FILES["helper"])
    assert (ROOT/FILES["helper"]).read_text()==old.rstrip()+"\n\n"+helper+"\n"
    for n in (45,46):
        body,count=re.subn(r"^  intro [^\n]+\n  letI : Fact p.Prime := inst\n","",bodies[n],count=1)
        assert count==1
        expected=research_synthesis.replace_single_admission(git("show",BASE+":"+FILES[n]),TARGETS[n].split(".")[-1],body)
        assert (ROOT/FILES[n]).read_text()==expected
    changed=set(git("diff","--name-only",BASE,"HEAD").splitlines())
    assert set(FILES.values())<=changed and not changed-set(FILES.values())-CONTROL,changed
    assert not git("status","--porcelain","--untracked-files=no").strip()

def build(module,label):
    for i in (1,2):
        result=resource_manager.build(ROOT,module,OUT/"build"/(label+"-"+str(i)),trusted=True,threads=4,timeout=3600)
        save("build-"+label+"-"+str(i)+".json",result)
        if result["status"]=="passed": return
        for attempt in result["attempts"]:
            log=Path(attempt["log"])
            if log.is_file():
                lines=log.read_text(errors="replace").splitlines()
                for line in [x for x in lines if x.startswith("error:")][-20:]:
                    print(line[:1000],flush=True)
        if not any(a["timed_out"] or a["resource_failure"] for a in result["attempts"]): break
    raise RuntimeError("Build blocked: "+module)

def strict(module,names,label):
    result=reuse_audit.audit(ROOT,module,names,trusted=True,timeout=240)
    save("audit-"+label+".json",result)
    if result["strict_reuse_candidates"]!=len(names): raise RuntimeError("Strict audit failed: "+label)

def run():
    guard()
    rows,_=public_prerequisite_campaign.inventory(ROOT)
    assert len(rows)==72 and len({r["number"] for r in rows})==72
    state={"schema":1,"source_revision":git("rev-parse","HEAD").strip(),"engine_revision":ENGINE,"branch":BRANCH,
           "phase":"initialization","status":"running","admissions":sorted(rows,key=lambda r:r["number"]),
           "original_admissions_discharged":[],"strict_candidate_numbers":[],
           "manuscript_obligations":[{"id":"M%02d"%i,"status":"private fidelity not assessed"} for i in range(1,31)],
           "manuscript_certified_count":0,"paid_requests":0,"private_manuscript_transferred":False,"events":[]}
    for r in state["admissions"]:
        r["status"]="integration pending strict replay" if r["number"] in TARGETS else "unresolved"
    def event(phase,status,**extra):
        state["phase"]=phase
        state["events"].append(dict(phase=phase,status=status,**extra))
        save("queue.json",state)
        print(json.dumps(state["events"][-1],ensure_ascii=False),flush=True)
    try:
        event("integration","started")
        build(FILES["helper"].removesuffix(".lean").replace("/","."),"helper")
        for n in (45,46):
            mod=FILES[n].removesuffix(".lean").replace("/",".")
            build(mod,"module-"+str(n))
            strict(mod,[TARGETS[n]],"module-"+str(n))
            event("module-audit","passed",admission=n)
        build(MODULE,"full-library")
        strict(MODULE,list(TARGETS.values())+["AMRFVSLocalField.integerMap_local"],"original-integrations")
        state["original_admissions_discharged"]=sorted(TARGETS)
        state["strict_candidate_numbers"]=sorted(TARGETS)
        for r in state["admissions"]:
            if r["number"] in TARGETS: r["status"]="original integrated; full build and strict target audit passed"
        event("integration","passed",discharged=sorted(TARGETS))
        names=list(dict.fromkeys(article_pipeline.documented(ROOT)["audit_targets"]))
        for i in range(0,len(names),8):
            save("downstream-%02d.json"%i,reuse_audit.audit(ROOT,MODULE,names[i:i+8],trusted=True,timeout=240))
        event("downstream-audit","executed")
        sources,pin=article_projects.source_snapshot(ROOT,MODULE)
        data={n:p.read_bytes() for n,p in sources.items()}
        for n in ("ASSUMPTIONS.md","MANUSCRIPT_ALIGNMENT.md","references.bib"):
            if (ROOT/n).is_file(): data[n]=(ROOT/n).read_bytes()
        data["AMRFVS-Verification/queue.json"]=(OUT/"queue.json").read_bytes()
        data["AMRFVS-Verification/strict-original.json"]=(OUT/"audit-original-integrations.json").read_bytes()
        data["AMRFVS-Verification/source-sha256.json"]=json.dumps({n:hashlib.sha256(b).hexdigest() for n,b in data.items()},indent=2).encode()
        data["AMRFVS-VERIFY.md"]=b"Partial verification only. Three original admissions audited; other admissions and manuscript fidelity remain unresolved. Use the pinned toolchain, lake exe cache get, lake build, and repeat strict target audits.\n"
        with zipfile.ZipFile(OUT/"DeepCusp-PARTIAL.zip","w",zipfile.ZIP_DEFLATED) as z:
            for n,b in sorted(data.items()): z.writestr(n,b)
        event("export","passed")
        event("research","started",priorities=list(PRIORITY))
        d=OUT/"prior-diagnostics";d.mkdir(exist_ok=True)
        p=OUT/"research-packets";p.mkdir(exist_ok=True)
        research_synthesis.SOURCE_MAP.update({n:("Mathlib/RingTheory/DedekindDomain/AdicValuation.lean","Mathlib/NumberTheory/LocalField/Basic.lean") for n in (51,52)})
        research_synthesis.KEYWORDS.update({51:("completion","integer","equiv"),52:("completion","integer","coe")})
        packets={r["number"]:r for r in research_synthesis.packets(ROOT,d,p)}
        ctx=mathematical_proof_agent.context(ROOT,MODULE,trusted=True)
        accepted=[];deadline=time.monotonic()+900
        for n in PRIORITY:
            packet=packets.get(n)
            if not packet or not packet["origin"]:
                event("research-item","unresolved",admission=n,reason="missing exact target")
                continue
            goal=semantic_formalizer.existing_goal(packet["origin"],"documented prerequisite")
            for i,(label,block,_) in enumerate(research_synthesis.candidate_blocks(packet)[:4]):
                if time.monotonic()>=deadline: break
                ev=mathematical_proof_agent.check(ctx,[block],[goal["target"]],trusted=True,timeout=45)
                save("research-attempts/%02d-%02d.json"%(n,i+1),ev)
                save("research-attempts/%02d-%02d-suggestion.json"%(n,i+1),suggest(goal,ev))
                event("research-attempt","accepted candidate" if ev["accepted"] else "not accepted",admission=n,strategy=label)
                if ev["accepted"]:
                    accepted.append((n,goal["target"],block));break
            if time.monotonic()>=deadline: break
        if accepted:
            replay=mathematical_proof_agent.check(ctx,[b for _,_,b in accepted],[t for _,t,_ in accepted],trusted=True,timeout=180)
            save("research-combined-replay.json",replay)
            if replay["accepted"]:
                for n,_,_ in accepted:
                    state["strict_candidate_numbers"].append(n)
                    next(r for r in state["admissions"] if r["number"]==n)["status"]="strict exact-type candidate; original integration pending"
                (OUT/"VerifiedNextCandidates.lean").write_text(replay["compilation"]["source"])
        state["status"]="bounded campaign finished; unresolved mathematical or fidelity obligations remain"
        event("research","finished",accepted=state["strict_candidate_numbers"])
    except Exception as e:
        state["status"]="blocked; evidence preserved"
        event(state["phase"],"blocked",reason=str(e))
        raise

if __name__=="__main__":
    run()
