"""Generate Lake roots and check the import boundaries between the project libraries."""
import argparse
import graphlib
import os
from pathlib import Path
import subprocess
import sys
import tomllib

parser = argparse.ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group(required=True)
mode.add_argument("--check", action="store_true")
mode.add_argument("--write", action="store_true")
args = parser.parse_args()

config = tomllib.loads(Path("lakefile.toml").read_text())
libs = {lib["name"] for lib in config["lean_lib"]}
common = "PostedPrices"
paper = "CompetitiveEquilibriumStability"
allowed = {
    common: {common},
    common + "Test": {common, common + "Test"},
    paper: {common, paper},
    paper + "Examples": {common, paper, paper + "Examples"},
    paper + "Test": {common, paper, paper + "Examples", paper + "Test"},
}

errors = []
if set(config["defaultTargets"]) != libs:
    errors.append("Every library must be built by default.")
if set(config["lintDriverArgs"]) != libs:
    errors.append("Every library must be linted.")
if libs != allowed.keys():
    errors.append(f"Check the Lake libraries and import rules for {sorted(libs ^ allowed.keys())}.")

sources = {}
roots = {}
for name in sorted(libs):
    files = sorted(Path(name).rglob("*.lean"))
    if not files:
        errors.append(f"Empty library {name}")
    root = Path(name + ".lean")
    modules = [".".join(f.with_suffix("").parts) for f in files]
    roots[root] = "module\n\n" + "".join(f"public import {m}\n" for m in modules)
    sources[root] = name
    sources.update(zip(files, modules))

# Do not let an unregistered source bypass both the roots and the dependency rules.
for directory, dirs, files in os.walk("."):
    dirs[:] = [d for d in dirs if d not in {".git", ".lake", "node_modules", ".venv"}]
    for file in files:
        path = Path(directory) / file
        if path.suffix == ".lean" and path not in sources:
            errors.append(f"{path} is outside the declared libraries.")
if errors:
    sys.exit("\n".join(errors))

for root, content in roots.items():
    if args.write:
        root.write_text(content)
    elif not root.exists() or root.read_text() != content:
        errors.append(f"{root} is stale. Run scripts/update_roots.sh")
if errors:
    sys.exit("\n".join(errors))

# Ask Lean to parse the actual headers, including comments and multi-line imports.
project = {path.resolve(): module for path, module in sources.items()}
graph = {}
for file, module in sources.items():
    try:
        deps = subprocess.check_output(["lean", "--src-deps", str(file)], text=True)
    except subprocess.CalledProcessError:
        sys.exit(f"Lean could not read the imports in {file}.")
    graph[module] = set()
    for line in deps.splitlines():
        source = Path(line).resolve()
        if source.is_relative_to(Path.cwd()) and not source.is_file():
            errors.append(f"{file} imports missing source {source.relative_to(Path.cwd())}")
            continue
        dep = project.get(source)
        if dep is None:
            continue
        if dep.partition(".")[0] not in allowed[module.partition(".")[0]]:
            errors.append(f"{file} cannot import {dep}")
        graph[module].add(dep)
for root in roots:
    name = sources[root]
    if graph[name] != {m for m in graph if m.startswith(name + ".")}:
        errors.append(f"Lean did not resolve all the modules in {root}. Run inside lake env.")
try:
    tuple(graphlib.TopologicalSorter(graph).static_order())
except graphlib.CycleError as error:
    errors.append(str(error))
if errors:
    sys.exit("\n".join(errors))
print(f"Checked {len(graph)} modules in {len(libs)} libraries.")
