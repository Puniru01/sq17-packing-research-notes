"""Compile the round-six proofs with the existing pinned project toolchain."""

import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "square-packing-467553-round05"))
import check_lean


def register_sources():
    sources = sorted(HERE.glob("*.lean"))
    names = set(check_lean.MODULES).union(source.stem for source in sources)
    for source in sources:
        imports = [line.split()[1] for line in source.read_text(encoding="utf-8").splitlines()
                   if line.startswith("import ")]
        check_lean.MODULES[source.stem] = (HERE, [name for name in imports if name in names])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", default=["ExactCriticalFamily", "TwoStepSupport"])
    parser.add_argument("--build-dir", type=Path)
    options = parser.parse_args()
    register_sources()
    sys.argv[1:] = options.targets
    if options.build_dir is not None:
        sys.argv.extend(["--build-dir", str(options.build_dir)])
    check_lean.main()
