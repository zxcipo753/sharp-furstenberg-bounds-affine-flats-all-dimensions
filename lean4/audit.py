"""Check the evidence without executing Lean or the companion program."""
from pathlib import Path
import collections, hashlib, json, lzma, re, sys

if not __debug__:
    raise SystemExit("Enable assertions")
assert sys.argv[1:] in ([], ["--record"])
def read(name):
    return Path(name).read_text(encoding="utf-8")
def sha(name):
    return hashlib.sha256(Path(name).read_bytes()).hexdigest()
def hashes(name):
    pairs = [s.split("  ", 1) for s in read(name).splitlines()]
    assert len(pairs) == len(dict(pairs)) and all(re.fullmatch("[0-9a-f]{64}", a) for a,b in pairs)
    return {b:a for a,b in pairs}
def checkhash(name):
    for file,h in hashes(name).items():
        assert sha(file) == h, file

allowed = ["Classical.choice", "Quot.sound", "propext"]
checkhash("logs/inputs.sha256")
checkhash("logs/compressed.sha256")
assert read("SHA256.before") == read("SHA256.after")
paper = {k.removeprefix("./"):v for k,v in hashes("SHA256.before").items()}
assert sorted(paper) == ["CITATION.cff","README.md","main.pdf","main.tex","verify.py"]
assert sha("verify.py") == paper["verify.py"]
assert "PASS. Finite arithmetic and model checks only." in read("logs/finite.log")
for name in ["README.md","LICENSE","SCOPE.md"]:
    assert read(name).index("Qian Peng") < read(name).index("Peiwei Wu")
files = [Path("KFlats.lean")] + sorted(Path("KFlats").glob("*.lean"))
modules = sorted(".".join(p.with_suffix("").parts) for p in files)
inventory = {}
for file in files:
    assert not re.search(r"\b(sorry|sorryAx|axiom|admit|unsafe|implemented_by|extern|native_decide|partial|opaque|dbg_trace|structure|class|run_tac|run_cmd)\b",read(file)), file
    for n,line in enumerate(read(file).splitlines(),1):
        match = re.match(r"^(theorem|def|abbrev) (\S+)",line)
        if match:
            kind, short = match.groups()
            root = "KFlats." + short
            assert root not in inventory
            inventory[root] = dict(file=str(file), line=n, kind=kind)
            if kind=="theorem":
                assert f"| {n} {short} |" in read("SCOPE.md"), root
roots = list(inventory)
assert roots == read("roots.txt").splitlines()
assert len(roots) == 141
for item in ("autoImplicit = false","relaxedAutoImplicit = false","warningAsError = true"):
    assert item in read("lakefile.toml").split("[leanOptions]")[1]
stages = read("logs/stages.log")
for key in ("version","finite","build","checker","axioms","statements","export","paranoid","nanoda","compression"):
    assert f" {key} PASS\n" in stages, key
    if key!="compression":
        assert not re.search(r"warning:|error:|kernel rejects",read("logs/"+key+".log"),re.I), key
assert "Build completed successfully" in read("logs/build.log")
assert sorted(re.findall(r"Built (KFlats[\w.]*) ",read("logs/build.log"))) == modules
assert sorted(re.findall(r"^replaying (\S+)$",read("logs/checker.log"),re.M)) == modules
assert "Lean default kernel accepts the solution" in read("logs/paranoid.log")
assert re.findall(r"^(KFlats\.\w+)",read("logs/statements.log"),re.M) == roots
pat = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
parsed = re.findall(pat,read("logs/axioms.log"))
assert [r for r,_ in parsed] == roots
for root,claims in parsed:
    used = sorted(s.strip() for s in claims.split(",") if s.strip())
    assert set(used) <= set(allowed), (root,used)
    inventory[root]["axioms"] = used
config = json.loads(read("nanoda_config.json"))
assert config["unpermitted_axiom_hard_error"] and sorted(config["permitted_axioms"]) == allowed
assert config["num_threads"]==6 and config["export_file_path"]=="KFlats.ndjson"
nanoda = read("logs/nanoda.log")
assert sorted(re.findall(r"^axiom ([\w.]+?)(?:\.\{| )",nanoda,re.M))==allowed
count = int(re.search(r"Checked (\d+) declarations with no errors",nanoda)[1])
env = read("logs/environment.log").splitlines()
for cell in ["LEAN_NUM_THREADS=6","RAYON_NUM_THREADS=6","LAKE_JOBS=6"]:
    assert cell in env
assert 'moreLeanArgs = ["-j", "6"]' in read("lakefile.toml")
assert read("logs/python.log")==read("logs/finite.log")
assert len(modules) == 25
assert len(re.findall(r"^\| \d+ \w+ \|",read("SCOPE.md"),re.M))==107
assert (Path("KFlats.lean").read_text().strip().splitlines()[1:]==
        ["public import "+m for m in modules if m!="KFlats"])
assert sum(1 for _ in Path("KFlats").rglob("*.lean"))==24
assert read("lean-toolchain").strip()=="leanprover/lean4:v4.35.0"
assert hashes("logs/inputs.sha256").keys() >= {str(f) for f in files}
assert all(not re.search(r"^\s*(set_option|#|macro|elab|syntax|instance|private)\b",read(f),re.M) for f in files)
assert sum(d["kind"]=="theorem" for d in inventory.values()) == 107
for doc in ["README.md","SCOPE.md","LICENSE"]:
    assert "Qian Peng and Peiwei Wu" in read(doc)
    assert "Qian Peng <qianpeng@student.unimelb.edu.au>" in read(doc)
rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"
assert rev in env and rev in read("lakefile.toml")
assert json.loads(read("lake-manifest.json"))["packages"][0]["rev"]==rev
xz = "KFlats.ndjson.xz"
assert not Path("KFlats.ndjson").exists()
names = {0:""}
decl = {}
raw = hashlib.sha256()
size = 0
with lzma.open(xz,"rb") as stream:
    for chunk in iter(lambda:stream.read(1048576),b""):
        chunk += stream.readline()
        raw.update(chunk)
        size += len(chunk)
        for line in re.findall(rb'^\{"(?:meta|in|def|thm|axiom|quot|opaque|inductive)":.*$',chunk,re.M):
            obj = json.loads(line)
            if "meta" in obj:
                meta = obj["meta"]
                assert meta==json.loads(read("logs/header.json"))["meta"]
            elif "in" in obj:
                node=obj.get("str",obj.get("num"))
                parent=names[node["pre"]]
                names[obj["in"]]=(parent+"." if parent else "")+str(node.get("str",node.get("i")))
            else:
                (kind,body),=obj.items()
                entries = [(kind,body)] if kind!="inductive" else [(k,d) for k in ("types","ctors","recs") for d in body[k]]
                for k,d in entries:
                    full=names[d["name"]]
                    assert full not in decl,full
                    decl[full]=k
                    if full.startswith("KFlats.") or ".KFlats." in full:
                        assert not d.get("isUnsafe",False) and d.get("safety","safe")=="safe"
                        assert k not in ("axiom","opaque")
                    if full in inventory:
                        assert k==("thm" if inventory[full]["kind"]=="theorem" else "def")
                        assert "value" in d and "type" in d
assert meta["exporter"] == {"name":"lean4export","version":"3.1.0"}
assert meta["lean"]["version"]=="4.35.0" and meta["lean"]["githash"] in read("logs/version.log")
assert raw.hexdigest()==hashes("logs/export.sha256")["KFlats.ndjson"]
assert set(roots)<=set(decl)
assert sorted(n for n,k in decl.items() if k=="axiom")==allowed
assert count==len(decl),(count,len(decl))
report=dict(title="Sharp Furstenberg bounds for affine flats in all dimensions",
    authors=["Qian Peng","Peiwei Wu"],byline="Qian Peng and Peiwei Wu",
    corresponding_author="Qian Peng <qianpeng@student.unimelb.edu.au>",paper=112,task="L242",
    paper_complete=False,scope="SCOPE.md",manuscript_sha256=paper,source_before_after_equal=True,
    theorem_coverage={
        "Theorem_1_general_lower_bound":False,
        "Theorem_1_all_compact_examples":False,
        "full_affine_Grassmannian_metric_transfer":False,
        "graph_chart_lower_bound":"max(s,s+dimH(P)-km) for s>0, and max(0,dimH(P)-km) for nonempty hits",
        "sharp_lower_cases":["zero gain","s=0 in a graph chart","full parameter dimension in a graph chart"],
        "graph_chart_compact_witnesses":["s=0","t<=mb","0<u<=sigma","2-sigma<=u<=h+1"],
        "unproved_compact_branch":"sigma<u<2-sigma",
        "planes_in_R4":"complete index table and both example values, general minimality remains open",
        "Lemma_1":False,"Lemma_2":False,"Lemma_3":False,
        "equation_2":False,"equation_22":"finite weighted marks, continuous slopes, stated ball hypotheses"
    },
    scope_summary="Unconditional graph-chart incidence bound and sharp full-family and zero-hit-dimension bounds, zero gain, compact examples on both outer branches, the full index, weighted covers, column selection and continuous slice collisions. The general fractional lower bound, middle-branch sharpness and Grassmannian comparison are incomplete.",
    lean=meta["lean"],mathlib_revision=rev,exporter=meta["exporter"],tools_sha256=hashes("logs/tools.sha256"),
    host="linux-x86_64",hostname=env[1],threads=6,
    gates_passed=4,gates_total=4,gates={"1_clean_build_and_axioms":"pass","2_leanchecker":"pass",
    "3_lean4export_xz_roundtrip":"pass","4_nanoda_bin":"pass"},
    additional_check="leanchecker-paranoid --from-export passed",
    warnings=0,errors=0,modules=modules,root_counts=dict(collections.Counter(d["kind"] for d in inventory.values())),
    export_roots=len(roots),declarations_by_kind=dict(collections.Counter(decl.values())),
    nanoda_declarations=count,axioms=allowed,project_axioms=0,project_opaques=0,project_unsafe=0,
    export_sha256=raw.hexdigest(),export_bytes=size,compressed_sha256=sha(xz),raw_export_removed=True,
    compressed_bytes=Path(xz).stat().st_size,custom_structures=0,custom_classes=0,
    verifier="pass locally and on CPU10, identical finite checks only",declarations=inventory)
out=json.dumps(report,ensure_ascii=False,indent=2)+"\n"
if sys.argv[1:]:
    Path("verification.json").write_text(out,encoding="utf-8")
else:
    assert out==read("verification.json")
print("Evidence verified",report["root_counts"],len(modules),"modules,",count,"declarations")
