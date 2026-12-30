"""Hash the complete set of tracked sources. Run after staging any new files."""
import hashlib
from pathlib import Path
import subprocess
import sys

def manifest():
    paths = subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")
    for path in sorted(filter(None, paths)):
        if path == "SHA256SUMS":
            continue
        f = Path(path)
        if f.is_symlink() or not f.is_file() or "\n" in path or "\\" in path:
            raise SystemExit(f"Unexpected source path {path!r}")
        yield f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {path}\n"

if __name__ == "__main__":
    data = "".join(manifest())
    if sys.argv[1:] == ["--check"]:
        if Path("SHA256SUMS").read_bytes() != data.encode():
            raise SystemExit("Manifest or file inventory mismatch")
        print(f"Manifest and tracked source set agree ({len(data.splitlines())} entries)")
    elif len(sys.argv) == 1:
        sys.stdout.write(data)
    else:
        raise SystemExit("Usage: python3 scripts/manifest.py [--check]")
