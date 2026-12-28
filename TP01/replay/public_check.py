#!/usr/bin/env python3
"""Validate selected public theorems against independent, explicit target signatures."""
from __future__ import annotations
import argparse
from pathlib import Path
import json
import re
import sys
import tempfile
import os

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"verification"))
from run_checks import audited_axioms, capture, check_lean_version, digest, require
CFG = json.loads((HERE/"replay-sources.json").read_text(encoding="utf-8"))

THIN12=("Thinning CountLimit Transfer12 RealPos Power12 Cubic12 Uniform12 "
        "Boundary12 Profile12 Panel12 Union12 Probes12").split()
INQUIRY=("Limits Diagonal Levels Stages Windows Events Rows Signals Channels "
         "Upper Tails Shadows Ladder Complete").split()

MAGNITUDE=("Size Bands Mass Peaks Access SameTable Readings Bounded Unchanged Reverse "
           "Dual Recover Patch Fibre Coding Cells Within Dichotomy").split()
SCALES=("Quadratic Capacity Edges Pressure Envelope SharpEdge FinitePool Release Printed Translations DigitTotals DigitProfile SmallTail Fading").split()
CODE=("Stable Frame Gate Judgement Combined BasePR Canonical FiniteSearch Slow Controlled "
      "FiniteFrame RateCode Compact").split()
SAMPLING=("Coverage Horizon Gaps Schedules Quotas ReadingsQ TracesQ Impact LocalQ AmpleCost "
          "HardQ Spacing Sheets ThreeCases Achievable").split()
READINGS=("Endpoints Steps Sites Congruences Repeat Registers Plateau Hidden Rounding "
          "Realize OneTest ReadingClass Consequences").split()
GROUPS={"profiles":THIN12,"inquiry":INQUIRY,"magnitude":MAGNITUDE,
        "scales":SCALES,"code":CODE,"sampling":SAMPLING,"readings":READINGS}
PROJECT={name:folder for folder,group in GROUPS.items() for name in group}

def pin(folder, commit):
    actual = capture(["git", "rev-parse", "HEAD"], cwd=folder).strip()
    require(actual == commit, f"HEAD mismatch: {folder.name} {actual}")
    state = capture(["git", "status", "--porcelain", "-uno"], cwd=folder).strip()
    require(not state, f"Tracked source edits in {folder.name}:\n{state[:800]}")

def check_root(nexus):
    pin(nexus, CFG["commit"])
    require(digest(nexus/"lake-manifest.json") == CFG["lake_manifest_sha256"], "Lake manifest changed")
    modules = nexus/".lake"/"packages"
    for name, rev in CFG["dependencies"].items():
        pin(modules/name, rev)
    density = modules/"formal_conjectures"/"FormalConjecturesForMathlib"/"Data"/"Set"/"Density.lean"
    require(digest(density) == CFG["density_sha256"], "Check the density definitions")

def full_imports_12(body):
    # Only the TP01 additions. Importing the catalogue introduces extra
    # tokens for computability notation, the keyword "over", and opens Nat.
    body = re.sub(r"([≤<])m", r"\1 m", body)
    body = body.replace("theorem over (", "theorem «over» (").replace("over h v s","«over» h v s")
    return re.sub(r"(?<![.\w])pow_succ'", "_root_.pow_succ'", body)

def jobs(ident, item, nexus, extras):
    src = (nexus if item["location"]=="nexus" else extras) / item["path"]
    require(digest(src)==item["sha256"], f"source hash mismatch: {src}")
    text = src.read_bytes().decode("utf-8")
    target = item["target"]
    appendix = (HERE/"targets"/(item["kind"]+".leaninc")).read_text(encoding="utf-8")
    appendix = appendix.replace("UPSTREAM_TARGET",target)
    checked = {"N741":"checkedN","B741":"checkedB","U741":"checkedU","L125":"checkedL",
               "L741":"checkedL741","T26":"checked26","D138":"checked138",
               "A12":"checked12A","B12":"checked12B","I152":"checked152","P846":"checked846"}[item["kind"]]
    names = [target,"TP01.Replay."+checked]
    if item["kind"]=="L125": names.append("TP01.Replay.zeroL")
    if item["kind"]=="B12":
        components=[]
        for label,folder in PROJECT.items():
            code=(HERE/folder/(label+".lean")).read_text(encoding="utf-8")
            body="\n".join(x for x in code.splitlines()
                           if not x.startswith(("import ","#print axioms ")))
            require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b",body),label)
            components.append(full_imports_12(body))
        special=(HERE/"targets"/"U12.leaninc").read_text(encoding="utf-8")
        special=special.replace("TP01_UNIFORM_12","\n".join(components))
        special+="\n"+(HERE/"targets"/"Probes12.leaninc").read_text(encoding="utf-8")
        special+="\n"+(HERE/"targets"/"Inquiry12.leaninc").read_text(encoding="utf-8")
        for asset in ("Magnitude12","Code12","Scale12","Sampling12","Reading12"):
            special+="\n"+(HERE/"targets"/(asset+".leaninc")).read_text(encoding="utf-8")
        lines=text.splitlines(keepends=True)
        retained=[(1,358),(377,411),(623,636)]
        part="".join("".join(lines[a-1:b]) for a,b in retained)
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|exists_valid_M_seq|target_theorem_0)\b",part),ident)
        checked_special=["Erdos12."+n for n in ("sarkozy_primes","sarkozy_CRT",
                                "P_n_bound","B_seq_ncard","sarkozy_implies_good")]
        checked_special+=["TP01.Cubic.from_counts","TP01.Replay.simultaneous12",
                          "TP01.Replay.simultaneous12_strict","TP01.Range.panel_cut",
                          "TP01.Range.indistinguishable","TP01.Replay.actual_limit12",
                          "TP01.Inquiry.exact_heights","TP01.Inquiry.complete_levels",
                          "TP01.Replay.actual_heights12"]
        checked_special+=["TP01.Size.global_contrast","TP01.Size.Cell.dichotomy",
          "TP01.Size.Cell.nontrivial","TP01.Size.Cell.threshold_sharp","TP01.Size.recode_iff",
          "TP01.Size.no_raw_least","TP01.Replay.actual_difference12",
          "TP01.Replay.available12","TP01.Replay.concrete12","TP01.Effective.source_pr",
          "TP01.Effective.complete","TP01.Effective.simple_table","TP01.Scripts.any_record",
          "TP01.Scripts.one_flip","TP01.Scripts.guess_primitive","TP01.Scripts.Frame.two_sides",
          "TP01.Scripts.Frame.membership_primitive","TP01.Replay.actual_codes12",
          "TP01.Replay.measured12","TP01.Quadratic.exact_profile","TP01.Quadratic.no_pool",
          "TP01.Replay.all_fixed12","TP01.Replay.concrete_fixed12",
          "TP01.Sampling.transmit","TP01.Sampling.simulation","TP01.Sampling.level",
          "TP01.Sampling.criterion","TP01.Sampling.Sheet.trichotomy",
          "TP01.Sampling.Sheet.closed_cost","TP01.Sampling.Sheet.open_cost","TP01.Replay.sampling12",
          "TP01.Printed.fading","TP01.Printed.vanishes","TP01.Printed.mixed",
          "TP01.Reading.equivalent","TP01.Reading.Layout.strong_iff",
          "TP01.Reading.Layout.any_rounding","TP01.Reading.Layout.same_table",
          "TP01.Reading.Layout.injective","TP01.Reading.Layout.class_cost",
          "TP01.Replay.realize12","TP01.Replay.allowed12","TP01.Replay.conventions12"]
        require(special.count("#print axioms ")==len(checked_special),"Audit #12 additions")
        # These are local extensions rather than catalogue entries. Leave
        # the public source untouched, suppress metadata-only style warnings
        # on TP01 additions. Keep all proof checks and warnings about sorry.
        style = ("\nset_option linter.style.copyright false\n"
                 "set_option linter.style.ams_attribute false\n"
                 "set_option linter.style.category_attribute false\n")
        yield ident+"UniformOnly",part+"\nend Erdos12\n"+style+full_imports_12(special),checked_special,"new_scale"
        appendix=style+appendix.replace("TP01_THIN_12","\n".join(components[:9]))
        names.extend(["TP01.Thin.transform","TP01.Thin.transferB",
                      "TP01.Replay.changed12","TP01.Replay.from12B",
                      "TP01.Replay.no_selection12"])
    if item["kind"]=="T26":
        general=(HERE/"profiles"/"Bound26.lean").read_text(encoding="utf-8")
        bridge=general.split("-- BEGIN BRIDGE")[1].split("-- END BRIDGE")[0]
        blocks=[]
        for a,b,label in ((917,927,"zero"),(966,1005,"pos")):
            block="\n".join(text.splitlines()[a-1:b])
            token="lemma multiples_card_bound_"+label
            require(block.startswith(token) and block.count("37 / 90")==1,"Review #26 script")
            blocks.append(block.replace(token,"lemma tp01_"+label).replace("37 / 90","14 / 45"))
        tighter="namespace Erdos26\nopen scoped Classical\n"+"\n".join(blocks)+"\nend Erdos26"
        appendix=appendix.replace("TP01_COUNTS_BRIDGE",bridge).replace("TP01_TIGHTER_BLOCKS",tighter)
        names.extend(["TP01.Replay.from_all_counts","Erdos26.multiples_card_bound",
                      "TP01.Replay.all_shifts_upper","TP01.Replay.written26",
                      "Erdos26.tp01_zero","Erdos26.tp01_pos","TP01.Replay.sharper26"])
    if "port_lines_inclusive" in item:
        src_lines=text.splitlines()
        a,b=item["port_lines_inclusive"]
        body="\n".join(s for s in src_lines[a-1:b] if not s.startswith("@[category"))
        require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b",body), ident)
        pre="\n".join(src_lines[:15])+"""
/- TP01 port of Pauzner's lower-density proof. Original 4.33.1 source at
aa88a549. Only the indicated slice, replacing imports and metadata.
Lean 4.27 reached the default elaboration limit on sumset_scale_bound.
The following option only raises the resource budget for this port. -/
import FormalConjectures.Util.ProblemImports
set_option maxHeartbeats 1800000
open scoped Pointwise
open Set
namespace Erdos741
"""
        yield ident,pre+body+"\nend Erdos741\n\n"+appendix,names,"port"
        return
    for also in item.get("also",[]):
        extra=(HERE/"targets"/(also+".leaninc")).read_text(encoding="utf-8")
        if also=="B741":
            second="Erdos741.erdos_741.parts.ii"
            extra=extra.replace("UPSTREAM_TARGET",second)
            names+= [second,"TP01.Replay.checkedB"]
        elif also=="Zone741":
            names+= ["TP01.Replay.zone_formula","Erdos741.A_is_basis","Erdos741.no_syndetic"]
        else:
            raise ValueError(also)
        appendix+="\n"+extra
    if item["close_namespace"]:
        text += "\nend " + item["close_namespace"] + "\n"
    yield ident, text + "\n" + appendix, names, "whole"
    if item["isolate_lines_inclusive"]:
        lines = text.splitlines(keepends=True)
        excerpt = "".join("".join(lines[a-1:b]) for a,b in item["isolate_lines_inclusive"])
        require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b",excerpt), ident)
        excerpt += "\nend " + target.partition(".")[0] + "\n\n" + appendix
        yield ident+"Only", excerpt, names, "isolated"

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--nexus", required=True, type=Path, help="Pinned APN checkout with package dependencies")
    cli.add_argument("--extras", required=True, type=Path, help="Directory of pinned external sources")
    cli.add_argument("--case", action="append", choices=tuple(CFG["cases"]))
    cli.add_argument("--sources-only",action="store_true",help="Check hashes and wrapper assembly only")
    cli.add_argument("--save-evidence", type=Path, help="Output a receipt for each replay")
    args = cli.parse_args()
    work, files = args.nexus.resolve(), args.extras.resolve()
    check_root(work)
    if args.save_evidence: args.save_evidence.mkdir(parents=True,exist_ok=True)
    if not args.sources_only:
        v = capture(["lake","env","lean","--version"],cwd=work).strip()
        check_lean_version(v)
    for key in args.case or CFG["cases"]:
        spec = CFG["cases"][key]
        for ident, text, names, mode in jobs(key,spec,work,files):
            with tempfile.TemporaryDirectory(prefix="tp01-") as td:
                path = Path(td)/(ident+".lean")
                path.write_bytes(text.encode("utf-8"))
                print(f"{ident} / pinned source OK / test file {digest(path)}",flush=True)
                if args.sources_only: continue
                raw = capture(["lake","env","lean","-j","1",str(path)],cwd=work,
                              env=dict(os.environ,LEAN_NUM_THREADS="1"))
                require("error:" not in raw,raw)
                rows = audited_axioms(raw,names)
                warnings = [x.partition("warning:")[2].strip() for x in raw.splitlines()
                            if "warning:" in x]
                admitted = sum("sorry" in line.lower() for line in warnings)
                if mode=="isolated" or not spec["isolate_lines_inclusive"]:
                    require(not admitted, "Investigate sorry in "+ident)
                receipt = {"id":ident,"part":mode,"source":spec["url"],"source_sha256":spec["sha256"],
                           "test_sha256":digest(path), "lean":v,
                           "environment_manifest":CFG["lake_manifest_sha256"],
                           "warning_count":len(warnings),"sorry_warnings_in_entire_test_file":admitted,
                           "target_axioms":rows}
                if args.save_evidence:
                    f = args.save_evidence/(ident+".json")
                    f.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
                    # Do not redistribute full upstream code. Store command messages and signatures.
                    log = raw.replace(str(path),path.name).replace(str(work),"<APN>")
                    (args.save_evidence/(ident+".txt")).write_text(log,encoding="utf-8")
                print(f"PASS {ident}: {len(rows)} axiom checks, {admitted} file-wide sorry warnings",flush=True)
    if args.sources_only:
        print("No theorem was run. Checked pinned inputs only.")
    else:
        print("All selected public targets passed in the pinned APN environment.")

if __name__=="__main__":
    main()
