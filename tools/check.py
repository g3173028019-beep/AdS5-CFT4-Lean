"""Verify the bytes in the public source manifest. No Lean build is run."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parents[1]
entries = (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
errors = []
for row in entries:
    expected, rel = row.split("  ", 1)
    path = (root / rel).resolve()
    if not path.is_relative_to(root) or not path.is_file() or sha256(path.read_bytes()).hexdigest() != expected:
        errors.append(rel)
if errors:
    raise SystemExit("Missing or changed files\n" + "\n".join(errors))
print(f"{len(entries)} files match SHA256SUMS.")
