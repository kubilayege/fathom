"""licenses.py OUT: the license and notice texts of every crate in the fathom binary, in one file"""
import glob, json, os, subprocess, sys

tree = subprocess.run(['cargo', 'tree', '--locked', '-e', 'normal,build', '--target', 'all', '--prefix', 'none', '-f', '{p}'],
                      check=True, capture_output=True, text=True).stdout
used = {tuple(line.split()[:2]) for line in tree.splitlines() if line.strip()}
metadata = json.loads(subprocess.run(['cargo', 'metadata', '--locked', '--format-version', '1'],
                                     check=True, capture_output=True, text=True).stdout)
own = set(metadata['workspace_members'])
parts, missing = [], []
for package in sorted(metadata['packages'], key=lambda p: (p['name'], p['version'])):
    if package['id'] in own or (package['name'], 'v' + package['version']) not in used:
        continue
    root = os.path.dirname(package['manifest_path'])
    files = sorted({f for name in ('LICENSE*', 'LICENCE*', 'NOTICE*', 'COPYING*', 'UNLICENSE*', '*/LICENSE*', '*/NOTICE*')
                    for f in glob.glob(os.path.join(root, name)) if os.path.isfile(f)})
    if not files:
        missing.append(package['name'])
    head = f"{package['name']} {package['version']} ({package['license']})\n{package['repository'] or ''}\n"
    texts = [f"--- {os.path.relpath(f, root).replace(os.sep, '/')} ---\n" + open(f, encoding='utf-8', errors='replace').read().strip() + '\n'
             for f in files]
    parts.append('=' * 78 + '\n' + head + '\n' + '\n'.join(texts))
with open(sys.argv[1], 'w', encoding='utf-8', newline='\n') as out:
    out.write('Fathom is built with these libraries.\n\n' + '\n'.join(parts))
print(len(parts), 'crates; no license file in:', ', '.join(missing) or 'none')
