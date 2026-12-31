"""Compare the seven Lean input tables with the exact calculation from edges."""
from pathlib import Path
import argparse
import difflib
import sys

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from certificate import recompute

LETTERS = dict(zip("MIDEUZPJ", ("mat", "ind", "det", "cov", "u", "z", "p", "j")))
ROWS = (("M", "matching"), ("E", "cover"), ("I", "independent"),
        ("ind", "induced"), ("cut", "cut"), ("full", "spin"))

HEADER = """import Rotor.Initial
import Rotor.Schedule
/-! Initial values imported from the exact graph calculation. -/
namespace Rotor.Tables
open Rotor.Initial
inductive Letter where | mat | ind | det | cov | u | z | p | j
  deriving Repr, DecidableEq
open Letter
"""


def render(data, spectral):
    if set(data) != {k for k, _ in ROWS} or set(spectral) != set(LETTERS):
        raise ValueError("Unexpected graph or model in the certificate")
    out = [HEADER]
    for key, function in ROWS:
        if set(data[key]) != set(LETTERS):
            raise ValueError(f"Incomplete matrix row {key}")
        out.append(f"def {function}Data : Letter → Nat × List Int")
        for letter, tag in LETTERS.items():
            degree, entries = data[key][letter]
            if len(entries) != 9 or any(type(v) is not int for v in entries):
                raise ValueError(f"Expected a 3 by 3 integer matrix at {key}/{letter}")
            out.append(f"| .{tag} => ({degree},[{','.join(map(str, entries))}])")
        out.append("")
    out.append("def spectralData : Letter → Nat × Int")
    for letter, tag in LETTERS.items():
        degree, coefficient = spectral[letter]
        out.append(f"| .{tag} => ({degree},{coefficient})")
    out.append("end Rotor.Tables")
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="compare without writing (default)")
    mode.add_argument("--write", action="store_true", help="replace the generated Lean table")
    args = parser.parse_args()
    path = HERE / "lean" / "Rotor" / "Tables.lean"
    expected = render(*recompute())
    if args.write:
        path.write_text(expected, encoding="utf-8")
        print(f"Wrote {path.name}")
        return
    observed = path.read_text(encoding="utf-8")
    if observed != expected:
        print("".join(difflib.unified_diff(observed.splitlines(True), expected.splitlines(True),
                                           fromfile="Tables.lean", tofile="recomputed")),
              file=sys.stderr)
        raise SystemExit("FAIL  |  graph data disagree with the Lean source")
    print("PASS  |  48 binary matrices and 8 spectral terms agree with Tables.lean", flush=True)


if __name__ == "__main__":
    main()
