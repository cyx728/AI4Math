"""Compile from source in a new directory. Pass --packages to reuse a pinned Mathlib cache."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
FILES = [Path("ImageLayers") / (m + ".lean") for m in
         ("Basic", "Rounding", "Optimum", "Images", "Slices", "Tiles")] + [Path("ImageLayers.lean")]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

def run(cmd, env=None):
    print(">", " ".join(str(x) for x in cmd), flush=True)
    result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8", errors="replace")
    if result.stdout:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout.strip()

def declarations():
    result = []
    for path in FILES:
        parts = []
        text = (ROOT/path).read_text(encoding="utf-8")
        if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", text):
            raise ValueError(f"Unexpected proof escape in {path}")
        for line in text.splitlines():
            if line.startswith("namespace "):
                parts.append(line.split()[1])
            elif line.startswith("end "):
                if parts.pop() != line.split()[1]:
                    raise ValueError(f"Unexpected namespace boundary: {line}")
            elif line.startswith("theorem "):
                result.append(".".join(parts + [line.split()[1]]))
        if parts:
            raise ValueError(f"Unclosed namespace in {path}")
    if not result or len(result) != len(set(result)):
        raise ValueError("Invalid declaration inventory")
    return result

def audit_source():
    return "import ImageLayers\n\n" + "".join("#print axioms " + n + "\n" for n in declarations())

def check_audit(report):
    found = set()
    for name, axioms in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", report):
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        if used - STANDARD:
            raise ValueError(f"Unexpected axioms for {name}: {used - STANDARD}")
        found.add(name)
    if found != set(declarations()):
        raise ValueError(f"Audit mismatch: {found ^ set(declarations())}")
    print(f"PASS: all {len(found)} named theorems checked; only standard Lean axioms allowed.",flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=ROOT/".lake"/"packages")
    parser.add_argument("--fresh", action="store_true", help="replay the transitive import closure in the kernel")
    parser.add_argument("--write-audit", action="store_true", help="regenerate the audit file only")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    audit = ROOT/"Audit.lean"
    if args.write_audit:
        audit.write_bytes(audit_source().encode("utf-8"))
        return
    if audit.read_text(encoding="utf-8") != audit_source():
        raise ValueError("Audit.lean must cover every named theorem")
    spec = json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf-8"))
    deps = []
    for pkg in spec["packages"]:
        path = args.packages.resolve()/pkg["name"]
        if not path.exists():
            raise FileNotFoundError("Missing Lean dependencies. Run lake exe cache get first.")
        rev = subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()
        if rev != pkg["rev"]:
            raise ValueError(f"{pkg['name']} revision is {rev}, expected {pkg['rev']}")
        print(pkg["name"],rev,flush=True)
        build = path/".lake"/"build"/"lib"/"lean"
        if build.is_dir():
            deps.append(str(build))
    version = run(["lean","--version"])
    toolchain = (ROOT/"lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    if f"version {toolchain}," not in version:
        raise ValueError("Unexpected Lean version")
    prefix = Path(run(["lean","--print-prefix"]))
    with tempfile.TemporaryDirectory(prefix="layer-proof-") as d:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([d]+deps), LEAN_NUM_THREADS="2")
        lean = ["lean", "-j2", "-s16384", "-DautoImplicit=false", "-DwarningAsError=true"]
        for f in FILES:
            obj = Path(d)/f.with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True, parents=True)
            run(lean + ["-o",obj,f],env)
        report = run(lean + ["Audit.lean"],env)
        check_audit(report)
        if args.fresh:
            exe = prefix/"bin"/("leanchecker.exe" if os.name == "nt" else "leanchecker")
            run([exe, "--fresh", "-v", "ImageLayers"],env)
            print("PASS: fresh kernel replay")
        print("PASS: clean source build and axiom audit")

if __name__ == "__main__":
    main()
