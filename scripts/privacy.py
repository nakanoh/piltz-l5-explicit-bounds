"""Run GNU grep on each unpacked file, including its name. No network access."""
from pathlib import Path
import os
import re
import subprocess
import sys

patterns = {
    "local-path": r"(/(working_dir|Users|home|workspace|tmp|private|mnt|root|var/folders|run/user)/|[A-Za-z]:[\\/]+Users[\\/])",
    "email": r"[A-Za-z0-9_.%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}",
    "credential": r"(gh[pousr]_[[:alnum:]_]{20,}|github_pat_[[:alnum:]_]{15,}|[Bb]earer [^[:space:]]{12,}|AKIA[0-9A-Z]{16}|sk-[[:alnum:]_-]{24,}|BEGIN (RSA |EC |OPENSSH )?PRIVATE KEY|[?&](sig|access_token|token)=)",
    "palomar-url": r"https?://[^[:space:]\"<>]*palomar[^[:space:]\"<>]*",
}
mail = b"548145+nakanoh" + b"@users.noreply.github.com"
public = b"https://data.palomar-registry.org/api/v1/results"
root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(".")
paths = sorted(p for p in root.rglob("*") if not {".git", ".lake", "verification-logs"}.intersection(p.relative_to(root).parts) and not p.is_dir())
if not paths or any(p.is_symlink() for p in paths):
    raise SystemExit("Missing inventory or symbolic link")
data = b"".join(p.relative_to(root).as_posix().encode() + b"\n" + p.read_bytes() + b"\n" for p in paths)
print("GNU grep -aEino, filenames and contents, files =", len(paths))
print("Only the specified GitHub no-reply address and public registry results endpoint are allowed.")
for name, pattern in patterns.items():
    part = data
    if name == "email":
        part = part.replace(mail, b"")
    if name == "palomar-url":
        part = re.sub(re.escape(public) + rb'(?=[?/"\x27\s]|$)', b"", part)
    run = subprocess.run(["grep", "-aEino", pattern], input=part, stdout=subprocess.PIPE,
                         env=dict(os.environ, LC_ALL="C"))
    print(name, "grep_exit=" + str(run.returncode), "stdout_bytes=" + str(len(run.stdout)),
          "hits=" + str(len(run.stdout.splitlines())))
    if run.returncode != 1 or run.stdout:
        raise SystemExit("Review required for " + name)
print("PASS")
