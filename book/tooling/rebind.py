"""Rewrite Lean names and module names in the book after a rename pass."""
import re, sys, pathlib
names = dict(l.rstrip('\n').split('\t') for l in open(sys.argv[1]) if not l.startswith('old\t'))
mods = dict(l.rstrip('\n').split('\t') for l in open(sys.argv[2]) if not l.startswith('old\t'))
tok = re.compile(r"(?<![\w.'])[A-Za-z_][\w'.₀-₉]*[\w'₀-₉]")
count = 0
def sub(m):
    global count
    t = m.group(0)
    new = names.get(t) or mods.get(t)
    if new: count += 1; return new
    return t
for p in sys.argv[3:]:
    p = pathlib.Path(p); s = p.read_text(); t = tok.sub(sub, s)
    if t != s: p.write_text(t); print('rewrote', p)
print(count, 'replacements')
