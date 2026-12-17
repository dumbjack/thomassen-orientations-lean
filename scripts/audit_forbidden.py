#!/usr/bin/env python3
"""Comment/string-stripping forbidden-token scanner for Lean 4 sources."""
from pathlib import Path
import re
import sys

TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bsorryAx\b",
    r"\bnative_decide\b",
    r"\btrustCompiler\b",
    r"\bofReduceBool\b",
    r"\bofNatAxiom\b",
    r"\blcProof\b",
    r"\bimplemented_by\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bextern\b",
    r"^\s*(?:private\s+|protected\s+)?axiom\b",
]
PAT = re.compile("|".join(TOKENS), re.MULTILINE)


def strip_lean(text: str) -> str:
    out = []
    i, n = 0, len(text)
    block_depth = 0
    in_line = False
    in_str = False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if c == "\n":
                in_line = False
                out.append("\n")
            i += 1
        elif block_depth > 0:
            if c == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if c == "\\":
                i += 2
            elif c == '"':
                in_str = False
                i += 1
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        else:
            if c == "-" and nxt == "-":
                in_line = True
                i += 2
            elif c == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif c == '"':
                in_str = True
                i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)


def main() -> int:
    targets = [Path(p) for p in sys.argv[1:]]
    if not targets:
        src_dir = Path(__file__).resolve().parent.parent / "src"
        targets = sorted(src_dir.rglob("*.lean"))

    hits = []
    for p in targets:
        clean = strip_lean(p.read_text(encoding="utf-8"))
        for m in PAT.finditer(clean):
            line = clean[: m.start()].count("\n") + 1
            hits.append((str(p), line, m.group(0).strip()))

    print(f"SCANNED {len(targets)} files, hits={len(hits)}")
    for f, ln, tok in hits[:40]:
        print(f"  HIT {f}:{ln} -> {tok!r}")
    return 1 if hits else 0


if __name__ == "__main__":
    sys.exit(main())
