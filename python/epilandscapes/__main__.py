"""python -m epilandscapes [experiments|market|studies|all|theorems|markets]

"all" writes what the paper prints. "theorems" and "markets" write the further analyses in analysis/."""
import argparse
import importlib
from pathlib import Path

from .output import Output

MODULES = ["experiments", "market", "studies"]
FURTHER = ["theorems", "markets"]


def main():
    parser = argparse.ArgumentParser(prog="epilandscapes", description="Regenerate the results and figures.")
    parser.add_argument("part", nargs="?", default="all", choices=[*MODULES, *FURTHER, "all"])
    parser.add_argument("--root", type=Path, default=Path.cwd(), help="repository root")
    args = parser.parse_args()
    for name in MODULES if args.part == "all" else [args.part]:
        importlib.import_module(f".{name}", __package__).run(Output(args.root))
        print(f"{name}: done")


if __name__ == "__main__":
    main()
