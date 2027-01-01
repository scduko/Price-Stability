"""Check local Markdown links and direct links to Lean declarations."""
import argparse
from pathlib import Path
import re
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--update", action="store_true",
                    help="repair shifted line numbers for unambiguous declarations")
args = parser.parse_args()
link = re.compile(r"\[([^\]\n]+)\]\(([^()\n]+)\)")
errors = []
checked = 0
root = Path.cwd()
files = {}


def check(match):
    global checked
    label, target = match.groups()
    if "://" in target or target.startswith(("#", "mailto:")):
        return match[0]
    filename, _, anchor = target.partition("#")
    path = (page.parent / filename).resolve()
    checked += 1
    if not path.is_relative_to(root) or not path.exists():
        errors.append(f"{page} links to missing file {target}")
    elif path.suffix == ".lean" and anchor:
        name = label.strip("`").split(".")[-1]
        declaration = re.compile(
            r"\b(?:def|abbrev|lemma|theorem|structure|inductive|class|instance|alias) "
            r"(?:[\w.]+\.)?" + re.escape(name) + r"(?=[ :({\[]|$)"
        )
        if path not in files:
            files[path] = path.read_text().splitlines()
        lines = files[path]
        if re.fullmatch(r"L[1-9]\d*", anchor):
            number = int(anchor[1:])
            if number <= len(lines) and declaration.search(lines[number - 1]):
                return match[0]
        candidates = [i for i, line in enumerate(lines, 1) if declaration.search(line)]
        if args.update and len(candidates) == 1:
            return f"[{label}]({filename}#L{candidates[0]})"
        errors.append(f"{page} links {label} to {target}, possible lines {candidates}")
    return match[0]


for page in sorted([Path("README.md"), *Path().glob("*/README.md"), *Path("docs").glob("*.md")]):
    original = page.read_text()
    updated = link.sub(check, original)
    if args.update and original != updated:
        page.write_text(updated)
if errors:
    sys.exit("\n".join(errors))
print(f"Checked {checked} local Markdown links.")
