"""Rebuild the conditional ray transfer proof with the pinned Lean and a prebuilt mathlib."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
REV = "d13f23b723b8a846827a245b89c10fc7d3f11612"
TOOLCHAIN = "leanprover/lean4:v4.34.1"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read_command(cwd, *cmd):
    return subprocess.check_output(cmd, cwd=cwd, encoding="utf-8").strip()


def inventory():
    sources = {p.stem: p.read_bytes() for p in sorted(ROOT.glob("Angle*.lean"))}
    deps, names = {}, []
    for m, raw in sources.items():
        src = raw.decode("utf-8")
        if re.search(r"\b(sorry|axiom|admit|unsafe|sorryAx|native_decide|implemented_by)\b", src):
            raise SystemExit(f"Review prohibited token in {m}")
        deps[m] = set(re.findall(r"^import (Angle\w+)$", src.replace("\r\n", "\n"), re.M))
        ns = []
        for line in src.splitlines():
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end ") and ns and line.split()[1] == ns[-1]:
                ns.pop()
            match = re.match(r"^(?:theorem|lemma) ([^\s:(]+)", line)
            if match:
                names.append(".".join([*ns, match[1]]))
        print(sha256(raw).hexdigest(), m + ".lean", flush=True)
    reached = set()

    def visit(m):
        if m not in reached:
            reached.add(m)
            for imported in deps[m]:
                visit(imported)

    visit("AngleProof")
    if reached != set(sources):
        raise SystemExit(f"Unconnected modules: {reached ^ set(sources)}")
    if not {"Ray.transfer", "Ray.gain", "Ray.local_comparison", "Ray.local_ray"} <= set(names) or len(set(names)) != len(names):
        raise SystemExit("Incorrect declaration inventory")
    return sources, deps, names


def check_dependencies(report, names):
    for name in names:
        if f"'{name}' does not depend on any axioms" in report:
            continue
        pattern = re.escape(f"'{name}'") + r" depends on axioms:\s*\[([^\]]*)\]"
        match = re.search(pattern, report)
        if not match or not set(map(str.strip, match[1].split(","))) <= ALLOWED:
            raise SystemExit(f"Missing or unexpected axiom report for {name}")
    print(f"PASS axiom reports for {len(names)} theorems and lemmas", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="Prebuilt checkout of pinned mathlib")
    parser.add_argument("--jobs", type=int, default=2, help="Concurrent Lean processes")
    parser.add_argument("--compile-only", action="store_true", help="Skip leanchecker after axiom audit")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    lib = args.mathlib.resolve() if args.mathlib else ROOT / ".lake/packages/mathlib"
    if not lib.is_dir() or read_command(lib, "git", "rev-parse", "HEAD") != REV:
        raise SystemExit("Use the checkout pinned in lakefile.toml.")
    if read_command(lib, "git", "status", "--porcelain", "--untracked-files=no"):
        raise SystemExit("Tracked changes in the mathlib checkout.")
    base = lib if args.mathlib else ROOT
    paths = [lib / ".lake/build/lib/lean", *sorted((base / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    if not (paths[0] / "Mathlib/Analysis/SpecialFunctions/Log/Basic.olean").is_file():
        raise SystemExit("Use --mathlib with a prebuilt checkout or run lake exe cache get.")
    if (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
        raise SystemExit("Unexpected toolchain pin")
    lean = Path(read_command(ROOT, "elan", "which", "lean")).resolve()
    version = read_command(ROOT, lean, "--version")
    if "version 4.34.1," not in version:
        raise SystemExit(version)
    print(version, flush=True)
    print("Mathlib", REV, flush=True)
    sources, deps, names = inventory()
    with tempfile.TemporaryDirectory(prefix="proof-", dir=ROOT) as temp:
        wd = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [wd, *paths])),
                   LEAN_NUM_THREADS="2", ELAN_TOOLCHAIN=TOOLCHAIN)
        env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
        if Path(shutil.which("lean", path=env["PATH"]) or "").resolve() != lean:
            raise SystemExit("Kernel subprocess would use a different Lean executable.")
        for m, data in sources.items():
            (wd / (m + ".lean")).write_bytes(data)

        def run(*cmd):
            res = subprocess.run(cmd, cwd=wd, env=env, encoding="utf-8", errors="replace",
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if res.returncode:
                raise RuntimeError(f"{cmd}\n{res.stdout}")
            return res.stdout

        def build(m):
            return run(lean, "-j2", "-DwarningAsError=true", "-o", m + ".olean", m + ".lean")

        pending, done, active = set(sources), set(), {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while pending or active:
                for m in sorted(pending):
                    if deps[m] <= done and len(active) < args.jobs:
                        active[pool.submit(build, m)] = m
                        pending.remove(m)
                if not active:
                    raise RuntimeError("Cyclic imports")
                for job in wait(active, return_when=FIRST_COMPLETED).done:
                    m = active.pop(job)
                    output = job.result()
                    if output.strip():
                        print(output)
                    print("PASS", m, flush=True)
                    done.add(m)

        audit = "import AngleProof\n" + "".join(f"#print axioms {n}\n" for n in names)
        (wd / "Audit.lean").write_text(audit, encoding="utf-8")
        report = run(lean, "-j2", "-DwarningAsError=true", "Audit.lean")
        print(report.strip(), flush=True)
        check_dependencies(report, names)
        if not args.compile_only:
            checker = lean.with_name("leanchecker" + lean.suffix)
            print(run(checker, "-v", *sorted(done)).strip(), flush=True)
            print(f"PASS leanchecker for {len(done)} project modules", flush=True)


if __name__ == "__main__":
    main()

