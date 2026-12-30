"""Verify the raw Git blob and the complete contiguous block of four definitions."""
import hashlib
from pathlib import Path
import sys

src = sys.stdin.buffer.read()
expected = "0f13aa0b89f662d2985b5c34c79483029e0b6d15"
blob = hashlib.sha1(b"blob " + str(len(src)).encode() + b"\0" + src).hexdigest()
print("Git blob", blob)
print("SHA256", hashlib.sha256(src).hexdigest())
if blob != expected:
    raise SystemExit("Unexpected upstream file")
start = src.index(b"def piltzDivisor :")
end = src.index(b"/--\n**Piltz divisor problem", start)
if src[start:end] not in Path("Definitions.lean").read_bytes():
    raise SystemExit("Mismatched definitions")
print("piltzDivisor piltzSummatory piltzMainTerm piltzError byte comparison PASS")
