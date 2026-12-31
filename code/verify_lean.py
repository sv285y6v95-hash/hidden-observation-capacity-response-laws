#!/usr/bin/env python3
"""Build, audit and replay the local Lean modules of both paper projects."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys

CODE = Path(__file__).resolve().parent
PROJECTS = (("trees", "TreeLaw"), ("observations", "Rotor"))


def run(root, *args, threads="3"):
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", threads)
    result = subprocess.run(args, cwd=root, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise RuntimeError(f"{root.name} / {' '.join(args)} exited with {result.returncode}")
    return result.stdout


def local_modules(root):
    names = set()
    for here, dirs, files in os.walk(root):
        dirs[:] = [d for d in dirs if d != ".lake"]
        for file in files:
            if file.endswith(".lean"):
                path = (Path(here) / file).relative_to(root)
                names.add(".".join(path.with_suffix("").parts))
    return names


def same_names(label, expected, actual):
    if expected != actual:
        raise RuntimeError(f"{label} mismatch. Missing {sorted(expected - actual)}. "
                           f"Unexpected {sorted(actual - expected)}.")


def verify(folder, library):
    project = CODE / folder / "lean"
    modules = local_modules(project)
    roots = sorted(name for name in modules if "." not in name)
    if not {library, "Audit"} <= modules:
        raise RuntimeError(f"Missing library or audit in {project}")
    print(f"{library}  |  {len(modules)} sources  |  building", flush=True)
    build = run(project, "lake", "build")
    if re.search(r"^warning: .*\.lean:", build, re.MULTILINE):
        raise RuntimeError("\n".join(line for line in build.splitlines()
                                     if line.startswith("warning: ")))
    # A successful default target alone does not establish source coverage.
    out = project / ".lake" / "build" / "lib" / "lean"
    missing = [name for name in sorted(modules)
               if not out.joinpath(*name.split(".")).with_suffix(".olean").is_file()]
    if missing:
        raise RuntimeError(f"Unbuilt source modules {missing}")
    report = run(project, "lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    count = re.search(rf"^{library} audit passed \((\d+) modules, .*\)$", report, re.M)
    if not count or int(count[1]) != len(modules) - 1:
        raise RuntimeError(f"Incomplete imported-module audit for {library}\n{report}")
    listed = re.findall(r"^#print axioms\s+(\S+)", (project / "Audit.lean").read_text(), re.M)
    printed = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",
                         report, re.M)
    if not listed or len(listed) != len(set(listed)):
        raise RuntimeError(f"Empty or repeated named audit entry in {library}")
    same_names("Named axiom reports", set(listed), set(printed))
    print(f"{count[0]}  |  {len(listed)} named reports", flush=True)

    # Replay each project's declarations against its imports using Lean's kernel.
    # Prefix arguments cover submodules. Check the output against the source tree.
    replay = run(project, "lake", "env", "leanchecker", "--verbose", *roots, threads="1")
    checked = set(re.findall(r"^replaying (\S+)$", replay, re.M))
    same_names(f"{library} kernel replay", modules, checked)
    print(f"{library}  |  {len(checked)} modules replayed", flush=True)
    return len(checked), len(listed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--with-tables", action="store_true",
                        help="also regenerate the finite graph data with the Python dependencies")
    args = parser.parse_args()
    try:
        if args.with_tables:
            tables = CODE / "observations" / "tools" / "export_initials.py"
            subprocess.run([sys.executable, str(tables), "--check"], check=True)

        results = [verify(folder, name) for folder, name in PROJECTS]
    except (OSError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"FAIL  |  {error}", file=sys.stderr)
        return 1
    print(f"PASS  |  {sum(n for n, _ in results)} Lean files  |  "
          f"{sum(n for _, n in results)} named axiom reports")
    return 0


if __name__ == "__main__":
    sys.exit(main())
