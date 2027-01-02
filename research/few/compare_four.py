"""Compare standalone retrograde counts to the union with forward paths.

The union cannot have fewer members than the backward set. Equal counts in
each row mean no forward witness was rejected. The reverse implication is
still open on any row with a nonzero gap.
"""
from pathlib import Path
import sys


def read(path, extra):
    lines = Path(path).read_text().splitlines()
    depth, d, label, candidate = lines[-1].split()
    if depth != "depth" or label != "cumulative_candidate":
        raise ValueError("Missing footer")
    data = {}
    for line in lines[1:-1]:
        men, field, *numbers = line.split()
        nums = tuple(map(int, numbers))
        key = men, field
        if key in data or len(nums) != 4 + extra or min(nums) < 0:
            raise ValueError(f"Malformed row {line}")
        total, passed, rejected, double = nums[:4]
        if total != passed + rejected or double > passed or (extra and sum(nums[4:]) != passed):
            raise ValueError(f"Inconsistent totals in {line}")
        data[key] = nums
    if len([k for k in data if k[1] == "0" and k[0] != "sum"]) != 55:
        raise ValueError("Missing material class")
    for field in "012E":
        parts = [v for (m, f), v in data.items() if f == field and m != "sum"]
        if tuple(map(sum, zip(*parts))) != data["sum", field]:
            raise ValueError(f"Bad subtotal for {field}")
    if tuple(map(sum, zip(*(data["sum", f] for f in "012E")))) != data["sum", "all"]:
        raise ValueError("Bad grand total")
    if data["sum", "all"][1] + 3895474 != int(candidate):
        raise ValueError("Bad cumulative count")
    return d, data


def compare(backward, forward):
    d, upper = read(backward, 0)
    e, union = read(forward, 2)
    if d != e or upper.keys() != union.keys():
        raise ValueError("Different depths or rows")
    for key, numbers in upper.items():
        if numbers != union[key][:4]:
            raise ValueError(f"Disagreement on {key}: {numbers} vs {union[key]}")
    print(f"All rows agree at depth {d}")
    passed, reached, gap = (union["sum", "0"][i] for i in (1, 4, 5))
    print(f"No rights or target: {reached} reached, {passed} candidates, {gap} unresolved")
    for key, row in sorted(union.items(), key=lambda x: -x[1][5]):
        if key[0] != "sum" and key[1] == "0" and row[5]:
            print(key[0], row[5])


if __name__ == "__main__":
    compare(*sys.argv[1:])
