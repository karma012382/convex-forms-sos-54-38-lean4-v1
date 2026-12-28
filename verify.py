"""Check source integrity and selected finite identities using integer arithmetic."""
import argparse
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
import re


def rank(rows):
    a = [row[:] for row in rows]
    r = 0
    for j in range(len(a[0])):
        k = next((i for i in range(r, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        for i in range(r + 1, len(a)):
            if a[i][j]:
                a[i] = [a[r][j]*x - a[i][j]*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def models():
    grid = [(1, y, z) for y in range(3) for z in range(4)]
    cube = [p for p in product((-1, 0, 1), repeat=3) if next(filter(bool, p), 0) == 1]
    for points, r in ((grid, 10), (cube, 11)):
        yield len(points) == r + 2
        ratios = [(4*y+z, x) if r == 10 else (2*y+z, x+3*y+9*z)
                  for x, y, z in points]
        yield all(b for a, b in ratios)
        yield all(a*d != b*c for (a, b), (c, d) in combinations(ratios, 2))
        for s in range(4, 9):
            rows = [[x**i * y**j * z**(s-i-j)
                     for i in range(s+1) for j in range(s-i+1)]
                    for x, y, z in points]
            yield rank(rows) == r + (1 if s == 4 else 2)


def identities(change):
    yield 147 - 5*29 == 2 and 590 - 4*147 == 2 and 295*2 == 590
    yield (49+98, 49*3, -49-40) == (118+29, 118+29, -118+29)
    yield 118*(-8) + 29*28 == -132
    yield 28*142164 < 118*34164 <= 29*142164
    for n in range(1, 6):
        for t in range(1, n+1):
            yield 2401 - 400*t*(n-t) >= 1
    for k, j, value in [(-1, 4, -5), (1, 5, 16)]:
        yield sum(k**a.count(2) for a in product(range(3), repeat=4)
                  if sum(a) == j) == value
    yield 2001*4 - 3000*12 + 3000*9 == -996
    yield 4*2*7*6 == 7*3*16
    lines = [(1, 0, 6334+change), (0, 1, 6334), (1, 1, 724), (1, -1, 724)]
    for k in (2, 3):
        for sign in (-1, 1):
            lines.extend([(k, sign, 1), (1, sign*k, 1)])
    for j in range(9):
        yield sum(w*comb(8, j)*a**(8-j)*b**j for a, b, w in lines) == (
            0 if j % 2 else 21420*comb(4, j//2))
    yield from models()


def integrity():
    root = Path(__file__).resolve().parent
    manifest = root / "SHA256SUMS.txt"
    entries = {}
    for line in manifest.read_text(encoding="utf8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([\w./-]+)", line)
        if not match or match[2] in entries:
            return False
        entries[match[2]] = match[1]
    actual = {}
    for path in root.rglob("*"):
        rel = path.relative_to(root)
        if ".lake" in rel.parts or rel.name == "lake-manifest.json":
            continue
        if path.is_symlink():
            return False
        if rel.as_posix().startswith(".git/") or rel.as_posix() == ".gitattributes":
            continue
        if path.is_file() and path != manifest:
            actual[rel.as_posix()] = sha256(path.read_bytes()).hexdigest()
    return bool(entries) and entries == actual


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--force-fail", action="store_true")
    args = parser.parse_args()
    try:
        valid = integrity()
    except (OSError, UnicodeError):
        valid = False
    results = [valid, *identities(int(args.force_fail))]
    bad = results.count(False)
    print(f"FloatOps=0 CHECKS={len(results)} BAD={bad} EXIT={int(bool(bad))}")
    raise SystemExit(int(bool(bad)))
