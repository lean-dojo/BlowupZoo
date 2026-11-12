#!/usr/bin/env python3
"""Analyses of the declaration graph that `Export.lean` writes.

    python3 tooling/graph/proofgraph.py --export DIR --roots tooling/graph/roots.tsv \
        --groups tooling/graph/groups.tsv --src . --src .lake/packages/LeanPDE ... \
        --build-log LOG ... --out OUT

Everything here is plain Python with numpy; nothing is built, started or fetched. `README.md` in
this folder says what each analysis computes, what is new and what the limits are.

`run.sh` in this folder runs the export and then this script.

Vocabulary. A *constant* is one line of `decls.tsv`. A *node* is a source declaration: the
constants whose recorded ranges are nested in one maximal range of a module, with the generated
constants (`_proof_1`, `match_1`, `casesOn`, ...) attached to the declaration whose name they
extend. Nodes that use each other (an inductive type and a later lemma that Lean attached to it,
for example) are merged, so the node graph is acyclic. An edge `a -> b` means that `a` uses `b`.
Node ids are a topological order: a node only uses nodes with smaller ids.
"""
import argparse
import bisect
import heapq
import os
import re
import sys
import time
from array import array
from collections import Counter, defaultdict

import numpy as np

T0 = time.time()


def log(message):
    print(f"[{time.time() - T0:7.1f}s] {message}", file=sys.stderr, flush=True)


# ----------------------------------------------------------------------------------------------
# Loading
# ----------------------------------------------------------------------------------------------

# The columns of `decls.tsv`, as `Export.lean` names them in its header line (`GraphExport.columns`).
DECL_COLUMNS = ("idx", "name", "kind", "flags", "module", "line", "endLine", "typeSize", "valueSize", "typeExt",
                "valueExt", "typeShape", "typeShapeB", "typeShapeN", "valueShape", "nLit", "litBits", "typeUses",
                "valueUses", "typeProjs", "valueProjs", "extra", "typeLitHash", "valueLitHash")

ORIGINAL_REASON = ("`<Level>/Original/` holds the original proofs of the steps that the default libraries replaced; "
                   "it restates the same declarations by design, so it is outside the duplicate analyses.")


def is_original(module):
    """Whether the second component of a module name is `Original` (see `ORIGINAL_REASON`)."""
    parts = module.split(".")
    return len(parts) > 1 and parts[1] == "Original"


class Export:
    """The tables written by `Export.lean`.

    `tprojs` and `vprojs` give, for the constants that have any, the kernel projections of in-scope
    structures in the type and in the value, as pairs of structure and field index. An export written
    before the two were separated has one column `projs` for both; it is still read, with every
    projection counted on both sides (`legacy_projs`), which the analysis of fields can use as it is
    (see `Analysis.fields`)."""

    def __init__(self, directory):
        self.mod_name, self.mod_scope, self.mod_imports = [], [], []
        with open(os.path.join(directory, "modules.tsv"), encoding="utf-8") as handle:
            next(handle)
            for line in handle:
                _, name, scope, imports = line.rstrip("\n").split("\t")
                self.mod_name.append(name)
                self.mod_scope.append(scope == "1")
                self.mod_imports.append([] if imports == "-" else [int(x) for x in imports.split()])
        original = [m for m, scope in zip(self.mod_name, self.mod_scope) if scope and is_original(m)]
        if original:
            raise SystemExit(f"{os.path.join(directory, 'modules.tsv')}: {len(original)} modules of an `Original` "
                             f"library are in scope (the first is {original[0]}). {ORIGINAL_REASON} Export again "
                             "without them: `run.sh` does not list them and `Export.lean` keeps them out of scope.")
        names, kinds, flags, extra = [], [], [], {}
        mod, line0, line1 = array("i"), array("i"), array("i")
        tsize, vsize, text, vext = array("q"), array("q"), array("i"), array("i")
        t_a, t_b, t_n, v_a = array("Q"), array("Q"), array("Q"), array("Q")
        nlit, litbits, tlit, vlit = array("q"), array("q"), array("Q"), array("Q")
        tu, tu_off, vu, vu_off = array("i"), array("q", [0]), array("i"), array("q", [0])
        tprojs, vprojs = {}, {}
        pairs = lambda field: [tuple(map(int, x.split("."))) for x in field.split()]
        path = os.path.join(directory, "decls.tsv")
        with open(path, encoding="utf-8") as handle:
            header = next(handle, "").rstrip("\n").split("\t")
            col = {name: k for k, name in enumerate(header)}
            legacy = "projs" in col and "typeProjs" not in col
            wanted = [c for c in DECL_COLUMNS if not (legacy and c in ("typeProjs", "valueProjs"))]
            absent = [c for c in wanted if c not in col]
            if absent:
                raise SystemExit(f"{path}: the header has no column {', '.join(absent)}. The export was written by "
                                 "another version of `Export.lean`; export again.")
            at = lambda *columns: [col[c] for c in columns]
            k_idx, k_name, k_kind, k_flags, k_mod, k_line0, k_line1 = at("idx", "name", "kind", "flags", "module",
                                                                         "line", "endLine")
            k_tsize, k_vsize, k_text, k_vext = at("typeSize", "valueSize", "typeExt", "valueExt")
            k_ta, k_tb, k_tn, k_va = at("typeShape", "typeShapeB", "typeShapeN", "valueShape")
            k_nlit, k_litbits, k_tu, k_vu = at("nLit", "litBits", "typeUses", "valueUses")
            k_extra, k_tlit, k_vlit = at("extra", "typeLitHash", "valueLitHash")
            k_tp, k_vp = at("projs", "projs") if legacy else at("typeProjs", "valueProjs")
            for row in handle:
                p = row.rstrip("\n").split("\t")
                i = len(names)
                if len(p) != len(header):
                    raise SystemExit(f"{path}: row {i} has {len(p)} fields and the header {len(header)}")
                if int(p[k_idx]) != i:
                    raise SystemExit(f"{path}: row {i} has index {p[k_idx]}")
                names.append(p[k_name]); kinds.append(p[k_kind]); flags.append(p[k_flags])
                mod.append(int(p[k_mod])); line0.append(int(p[k_line0])); line1.append(int(p[k_line1]))
                tsize.append(int(p[k_tsize])); vsize.append(int(p[k_vsize]))
                text.append(int(p[k_text])); vext.append(int(p[k_vext]))
                t_a.append(int(p[k_ta])); t_b.append(int(p[k_tb])); t_n.append(int(p[k_tn]))
                v_a.append(int(p[k_va])); nlit.append(int(p[k_nlit])); litbits.append(int(p[k_litbits]))
                if p[k_tu] != "-":
                    tu.extend(map(int, p[k_tu].split()))
                tu_off.append(len(tu))
                if p[k_vu] != "-":
                    vu.extend(map(int, p[k_vu].split()))
                vu_off.append(len(vu))
                if p[k_tp] != "-":
                    tprojs[i] = pairs(p[k_tp])
                if p[k_vp] != "-":
                    vprojs[i] = pairs(p[k_vp])
                if p[k_extra] != "-":
                    extra[i] = p[k_extra]
                tlit.append(int(p[k_tlit])); vlit.append(int(p[k_vlit]))
        self.n = len(names)
        self.name, self.kind, self.flags, self.extra = names, kinds, flags, extra
        self.tprojs, self.vprojs, self.legacy_projs = tprojs, vprojs, legacy
        as_np = lambda a, t: np.frombuffer(a, dtype=t).copy() if len(a) else np.zeros(0, t)
        self.mod, self.line0, self.line1 = as_np(mod, np.int32), as_np(line0, np.int32), as_np(line1, np.int32)
        self.tsize, self.vsize = as_np(tsize, np.int64), as_np(vsize, np.int64)
        self.text, self.vext = as_np(text, np.int32), as_np(vext, np.int32)
        self.t_a, self.t_b, self.t_n, self.v_a = (as_np(x, np.uint64) for x in (t_a, t_b, t_n, v_a))
        self.nlit, self.litbits = as_np(nlit, np.int64), as_np(litbits, np.int64)
        self.tlit, self.vlit = as_np(tlit, np.uint64), as_np(vlit, np.uint64)
        self.tu, self.tu_off = as_np(tu, np.int32), as_np(tu_off, np.int64)
        self.vu, self.vu_off = as_np(vu, np.int32), as_np(vu_off, np.int64)
        self.index = {name: i for i, name in enumerate(names)}
        # Constants out of scope used by the type and the value of each constant, if exported.
        self.ext_name, self.xt, self.xt_off, self.xv, self.xv_off = [], None, None, None, None
        path = os.path.join(directory, "ext.tsv")
        if os.path.isfile(path):
            xt, xt_off, xv, xv_off = array("i"), array("q", [0]), array("i"), array("q", [0])
            with open(path, encoding="utf-8") as handle:
                next(handle)
                for row in handle:
                    a, b = row.rstrip("\n").split("\t")
                    if a != "-":
                        xt.extend(map(int, a.split()))
                    xt_off.append(len(xt))
                    if b != "-":
                        xv.extend(map(int, b.split()))
                    xv_off.append(len(xv))
            self.xt, self.xt_off = as_np(xt, np.int32), as_np(xt_off, np.int64)
            self.xv, self.xv_off = as_np(xv, np.int32), as_np(xv_off, np.int64)
            with open(os.path.join(directory, "extnames.tsv"), encoding="utf-8") as handle:
                next(handle)
                self.ext_name = [row.rstrip("\n").split("\t")[1] for row in handle]
        # What the field arguments of structure constructors use, if exported: per constant, the
        # in-scope constants outside those arguments and, per (structure, field), those inside.
        self.ctor = {}
        path = os.path.join(directory, "ctor.tsv")
        if os.path.isfile(path):
            with open(path, encoding="utf-8") as handle:
                next(handle)
                for row in handle:
                    i, rest, fields = row.rstrip("\n").split("\t")
                    ids = lambda text: [] if text == "-" else [int(x) for x in text.split()]
                    args = []
                    for entry in fields.split(";") if fields else []:
                        key, _, used = entry.partition("=")
                        structure, _, field = key.partition(".")
                        args.append((int(structure), int(field), ids(used)))
                    self.ctor[int(i)] = (ids(rest), args)
        # A module of no library for the generated constants that belong to no source file (see `Nodes`).
        self.floating_module = len(self.mod_name)
        self.mod_name.append("(generated)")
        self.mod_scope.append(False)
        self.mod_imports.append([])

    def type_uses(self, i):
        return self.tu[self.tu_off[i]:self.tu_off[i + 1]]

    def value_uses(self, i):
        return self.vu[self.vu_off[i]:self.vu_off[i + 1]]


def read_table(path, columns):
    """Rows of a tab-separated file without blank lines and `#` comments."""
    rows = []
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) < columns:
                raise SystemExit(f"{path}: expected {columns} tab-separated columns in: {line}")
            rows.append(parts)
    return rows


def read_roots(path, index):
    """The rows `(name, level, role)` of a roots file, checked against the constants of the export
    (`index`). The run stops if a name is not a constant in scope, if a name is listed twice, if a role
    is not `main` or `library`, or if no row is `main`: each of these would silently change what the
    tables of the report mean."""
    rows = [tuple(r[:3]) for r in read_table(path, 3)]
    problems, seen = [], set()
    for name, _, role in rows:
        if name not in index:
            problems.append(f"{name} is not a constant in scope")
        if name in seen:
            problems.append(f"{name} is listed twice")
        seen.add(name)
        if role not in ("main", "library"):
            problems.append(f"the role of {name} is `{role}`; it must be `main` or `library`")
    if not any(role == "main" for _, _, role in rows):
        problems.append("no row has the role `main`")
    if problems:
        raise SystemExit(f"{path}: the roots cannot be used\n" + "".join(f"  {p}\n" for p in problems))
    return rows


class Groups:
    """Module name prefixes with the label and the ladder level of the library they belong to."""

    def __init__(self, path):
        self.rows = sorted(((p[0], p[1], p[2]) for p in read_table(path, 3)), key=lambda r: -len(r[0]))
        self.labels = []
        for _, label, _ in sorted(self.rows, key=lambda r: (r[2], r[1])):
            if label not in self.labels:
                self.labels.append(label)
        self.level = {label: level for _, label, level in self.rows}

    def of(self, module):
        for prefix, label, _ in self.rows:
            if module == prefix or module.startswith(prefix + "."):
                return label
        return "other"


class Sources:
    """Source files of modules, looked up in the given roots in order."""

    def __init__(self, roots):
        self.roots = []
        for root in roots:
            path, _, label = root.partition("=")
            self.roots.append((path, label))
        self.cache = {}

    def path(self, module):
        """`(file path or None, display path)` of a module."""
        hit = self.cache.get(module)
        if hit is None:
            relative = module.replace(".", "/") + ".lean"
            hit = (None, relative)
            for root, label in self.roots:
                candidate = os.path.join(root, relative)
                if os.path.isfile(candidate):
                    hit = (candidate, (label + "/" if label else "") + relative)
                    break
            self.cache[module] = hit
        return hit

    def lines(self, module):
        path, _ = self.path(module)
        if path is None:
            return []
        key = ("lines", module)
        if key not in self.cache:
            with open(path, encoding="utf-8", errors="replace") as handle:
                self.cache[key] = handle.read().split("\n")
        return self.cache[key]

    def count(self, module):
        path, _ = self.path(module)
        if path is None:
            return 0
        key = ("count", module)
        if key not in self.cache:
            with open(path, "rb") as handle:
                self.cache[key] = handle.read().count(b"\n")
        return self.cache[key]


def build_times(paths):
    """Seconds per module from Lake's `Built X (Ns)` or `(Nms)` lines; the first occurrence wins."""
    times = {}
    pattern = re.compile(r"Built (\S+) \(([0-9.]+)(ms|s)\)")
    for path in paths:
        with open(path, encoding="utf-8", errors="replace") as handle:
            for line in handle:
                found = pattern.search(line)
                if found and found.group(1) not in times:
                    times[found.group(1)] = float(found.group(2)) / (1000 if found.group(3) == "ms" else 1)
    return times


# ----------------------------------------------------------------------------------------------
# Graph helpers
# ----------------------------------------------------------------------------------------------

def csr(n, src, dst):
    """Sorted, duplicate-free adjacency of the edges `src -> dst` without loops."""
    keep = src != dst
    key = np.unique(src[keep].astype(np.int64) * n + dst[keep].astype(np.int64))
    s, d = (key // n).astype(np.int64), (key % n).astype(np.int32)
    off = np.zeros(n + 1, np.int64)
    np.add.at(off, s + 1, 1)
    return np.cumsum(off), d


def reverse(n, off, adj):
    src = np.repeat(np.arange(n, dtype=np.int64), np.diff(off))
    return csr(n, adj.astype(np.int64), src)


def gather(off, adj, nodes):
    """All neighbours of `nodes`, with repetitions."""
    starts, counts = off[nodes], off[nodes + 1] - off[nodes]
    total = int(counts.sum())
    if total == 0:
        return np.zeros(0, adj.dtype)
    base = np.repeat(starts - np.concatenate(([0], np.cumsum(counts)[:-1])), counts)
    return adj[base + np.arange(total)]


def reach(off, adj, seeds, n):
    """Boolean mask of the vertices reachable from `seeds` (the seeds included)."""
    seen = np.zeros(n, bool)
    frontier = np.unique(np.asarray(seeds, np.int64))
    seen[frontier] = True
    while len(frontier):
        nxt = np.unique(gather(off, adj, frontier))
        nxt = nxt[~seen[nxt]]
        seen[nxt] = True
        frontier = nxt.astype(np.int64)
    return seen


def tarjan(n, off, adj):
    """Strongly connected components. Component ids are a topological order: a component only
    has edges into components with smaller ids."""
    off, adj = off.tolist(), adj.tolist()
    index, low, comp = [0] * n, [0] * n, [-1] * n
    on = bytearray(n)
    stack, counter, ncomp = [], 1, 0
    for root in range(n):
        if index[root]:
            continue
        index[root] = low[root] = counter; counter += 1
        stack.append(root); on[root] = 1
        work = [(root, off[root])]
        while work:
            v, p = work[-1]
            if p < off[v + 1]:
                w = adj[p]
                work[-1] = (v, p + 1)
                if not index[w]:
                    index[w] = low[w] = counter; counter += 1
                    stack.append(w); on[w] = 1
                    work.append((w, off[w]))
                elif on[w] and index[w] < low[v]:
                    low[v] = index[w]
            else:
                work.pop()
                if work and low[v] < low[work[-1][0]]:
                    low[work[-1][0]] = low[v]
                if low[v] == index[v]:
                    while True:
                        w = stack.pop(); on[w] = 0; comp[w] = ncomp
                        if w == v:
                            break
                    ncomp += 1
    return np.array(comp, np.int32), ncomp


def parent_names(name):
    """The proper prefixes of a name, longest first; for a private name also the public forms."""
    out, depth, cuts = [], 0, []
    for position, char in enumerate(name):
        if char == "«":
            depth += 1
        elif char == "»":
            depth -= 1
        elif char == "." and depth == 0:
            cuts.append(position)
    marker = name.find(".0.") if name.startswith("_private.") else -1
    for cut in reversed(cuts):
        out.append(name[:cut])
        if marker >= 0 and cut > marker + 2:
            out.append(name[marker + 3:cut])
    return out


def display(name):
    """A constant name without the private prefix."""
    if name.startswith("_private."):
        marker = name.find(".0.")
        if marker >= 0:
            return name[marker + 3:]
    return name


# ----------------------------------------------------------------------------------------------
# Nodes
# ----------------------------------------------------------------------------------------------

KIND_RANK = {"I": 0, "T": 1, "D": 1, "O": 1, "A": 1, "C": 2, "R": 3, "Q": 3}

# Last name components of the constants that Lean generates for a declaration, possibly later and
# in another module.
ON_DEMAND = re.compile(r"\.(congr_simp|congr_eq_\d+|hcongr_\d+|splitter|eq_def|eq_unfold|eq_\d+|induct|"
                       r"induct_unfolding|fun_cases|fun_cases_unfolding|mutual_induct|mutual_induct_unfolding|"
                       r"sizeOf_spec|injEq|inj|noConfusion|noConfusionType|ctorIdx|toCtorIdx|elim|below|brecOn|"
                       r"binductionOn|recOn|casesOn|ofNat)$")


class Nodes:
    """Source declarations and the acyclic graph between them.

    A node with lines is a source declaration: its primary constant and the generated constants
    that only it uses. Every other constant is a node of its own without lines: a matcher or an
    auxiliary lemma that a later declaration reuses, a projection, a recursor, a second theorem
    generated from the same source range. A node is therefore entered from outside only through
    its primary constant, and all its constants are reachable from the primary inside it, so a
    node is reached exactly when its constants are. `Analysis.routes` checks this for every root on its
    own and stops the run if it fails, which happens when a root is not the primary constant of its
    node."""

    def __init__(self, ex):
        n = ex.n
        item = np.full(n, -1, np.int64)
        spans = []                                   # per item: [module, first line, last line]
        by_module = defaultdict(list)
        for i in np.flatnonzero(ex.line0 > 0).tolist():
            by_module[int(ex.mod[i])].append(i)
        rank = lambda i: (int(ex.line0[i]), -int(ex.line1[i]), KIND_RANK[ex.kind[i]] + (5 if "x" in ex.flags[i] else 0),
                          len(ex.name[i]), i)
        primary = []
        for module in sorted(by_module):
            last = -1
            for i in sorted(by_module[module], key=rank):
                if spans and spans[-1][0] == module and ex.line1[i] <= last:
                    pass                             # nested in the current maximal range
                else:
                    spans.append([module, int(ex.line0[i]), int(ex.line1[i])]); primary.append(i)
                    last = int(ex.line1[i])
                item[i] = len(spans) - 1
        self.ranged_items = len(spans)
        # Generated constants go to the nearest constant whose name is a prefix of theirs. Lean
        # makes some of them on demand (equation and congruence lemmas) in whatever module first
        # needs them, and the environment keeps the copy of the first module in import order. Such
        # a constant follows its declaration into another module; when that declaration is outside
        # the project it belongs to no source file and goes to the module `(generated)`.
        outside = set(ex.ext_name)
        orphans = floating = 0
        for i in range(n):
            if item[i] >= 0:
                continue
            chain, owner = [i], -1
            while owner < 0:
                current, found = chain[-1], -1
                where = int(ex.mod[current])
                on_demand = "x" in ex.flags[current] or bool(ON_DEMAND.search(ex.name[current]))
                for parent in parent_names(ex.name[current]):
                    j = ex.index.get(parent)
                    if j is not None and (ex.mod[j] == where or on_demand):
                        found = j
                        break
                    if j is None and on_demand and parent in outside:
                        where = ex.floating_module
                        break
                if found < 0:
                    spans.append([where, 0, 0]); primary.append(current)
                    owner = len(spans) - 1; orphans += 1
                    floating += where == ex.floating_module
                elif item[found] >= 0:
                    owner = item[found]
                else:
                    chain.append(found)
            for c in chain:
                item[c] = owner
        self.orphan_items, self.floating_items = orphans, floating
        item_lines = [e - b + 1 if b > 0 else 0 for _, b, e in spans]
        tcount, vcount = np.diff(ex.tu_off), np.diff(ex.vu_off)
        # Keep in an item only its core: the primary and the constants that are reachable from it
        # inside the item and have no user outside the core. The others get items of their own.
        src_c = np.concatenate((np.repeat(np.arange(n, dtype=np.int64), tcount),
                                np.repeat(np.arange(n, dtype=np.int64), vcount)))
        dst_c = np.concatenate((ex.tu, ex.vu)).astype(np.int64)
        shared = np.zeros(n, bool)
        shared[dst_c[item[src_c] != item[dst_c]]] = True
        tu, tu_off, vu, vu_off = ex.tu.tolist(), ex.tu_off.tolist(), ex.vu.tolist(), ex.vu_off.tolist()
        uses = lambda c: tu[tu_off[c]:tu_off[c + 1]] + vu[vu_off[c]:vu_off[c + 1]]
        order = np.argsort(item, kind="stable").tolist()
        sizes = np.bincount(item, minlength=len(spans)).tolist()
        start, detached = 0, 0
        for it in range(len(sizes)):
            members, start = order[start:start + sizes[it]], start + sizes[it]
            if len(members) == 1:
                continue
            head, inside = primary[it], set(members)
            users = defaultdict(list)
            for c in members:
                for d in uses(c):
                    if d in inside and d != c:
                        users[d].append(c)
            core = set(c for c in members if c == head or not shared[c])
            while True:
                reached, stack = {head}, [head]
                while stack:
                    for d in uses(stack.pop()):
                        if d in core and d not in reached:
                            reached.add(d); stack.append(d)
                core = {c for c in reached if c == head or all(u in reached for u in users[c])}
                if len(core) == len(reached):
                    break
            for c in members:
                if c not in core:
                    spans.append([spans[it][0], int(ex.line0[c]), int(ex.line1[c])])
                    item_lines.append(0); primary.append(c)
                    item[c] = len(spans) - 1; detached += 1
        self.detached = detached
        m = len(spans)
        t_src, v_src = np.repeat(item, tcount), np.repeat(item, vcount)
        t_dst, v_dst = item[ex.tu], item[ex.vu]
        off, adj = csr(m, np.concatenate((t_src, v_src)), np.concatenate((t_dst, v_dst)))
        comp, ncomp = tarjan(m, off, adj)
        self.merged_items = m - ncomp
        modules_of = defaultdict(set)
        for it in range(m):
            modules_of[int(comp[it])].add(spans[it][0])
        self.cross_module = sum(1 for mods in modules_of.values() if len(mods) > 1)
        self.n = ncomp
        self.of_const = comp[item]
        self.off, self.adj = csr(ncomp, comp[np.concatenate((t_src, v_src))].astype(np.int64),
                                 comp[np.concatenate((t_dst, v_dst))].astype(np.int64))
        self.roff, self.radj = reverse(ncomp, self.off, self.adj)
        # Statement edges: from the types of the constants that carry a source range.
        stated = np.repeat(ex.line0 > 0, tcount)
        self.soff, self.sadj = csr(ncomp, comp[t_src[stated]].astype(np.int64), comp[t_dst[stated]].astype(np.int64))
        spans = np.array(spans, np.int64).reshape(-1, 3)
        lines = np.array(item_lines, np.int64)
        self.lines = np.zeros(ncomp, np.int64)
        np.add.at(self.lines, comp, lines)
        # The primary constant of a node: the best-ranked primary of its items.
        best = {}
        for it in range(m):
            c, p = int(comp[it]), primary[it]
            key = (0 if lines[it] > 0 else 1, KIND_RANK[ex.kind[p]] + (5 if "x" in ex.flags[p] else 0), p)
            if c not in best or key < best[c][0]:
                best[c] = (key, p, it)
        self.primary = np.array([best[c][1] for c in range(ncomp)], np.int64)
        head = np.array([best[c][2] for c in range(ncomp)], np.int64)
        self.mod = spans[head, 0].astype(np.int32)
        self.line0, self.line1 = spans[head, 1], spans[head, 2]
        assert bool(np.all(np.repeat(np.arange(ncomp), np.diff(self.off)) > self.adj)), "node ids are not topological"


def dominators(n, off, adj, roff, radj, roots, alive):
    """Immediate dominators in the graph with a virtual root `n` that uses every node of `roots`,
    restricted to `alive` (the nodes reachable from the roots). Returns `(idom, depth)`; `idom` is
    `-1` outside `alive`. Node ids are topological, so one pass from the users down is exact."""
    idom = np.full(n + 1, -1, np.int64)
    depth = np.zeros(n + 1, np.int64)
    idom_l, depth_l = idom.tolist(), depth.tolist()
    roff_l, radj_l, alive_l = roff.tolist(), radj.tolist(), alive.tolist()
    is_root = bytearray(n)
    for r in roots:
        is_root[r] = 1
    for v in range(n - 1, -1, -1):
        if not alive_l[v]:
            continue
        cur = n if is_root[v] else -1
        for p in range(roff_l[v], roff_l[v + 1]):
            u = radj_l[p]
            if not alive_l[u]:
                continue
            if cur < 0:
                cur = u
                continue
            a, b = cur, u
            while a != b:
                da, db = depth_l[a], depth_l[b]
                if da >= db:
                    a = idom_l[a]
                if db >= da:
                    b = idom_l[b]
            cur = a
        idom_l[v] = cur
        depth_l[v] = depth_l[cur] + 1
    return np.array(idom_l, np.int64), np.array(depth_l, np.int64)


def retained(n, idom, weight):
    """Sum of `weight` over the dominator subtree of every node; index `n` is the virtual root."""
    total = np.zeros(n + 1, weight.dtype)
    total[:n] = weight
    total_l, idom_l = total.tolist(), idom.tolist()
    for v in range(n):
        if idom_l[v] >= 0:
            total_l[idom_l[v]] += total_l[v]
        else:
            total_l[v] = 0
    return np.array(total_l, weight.dtype)


# ----------------------------------------------------------------------------------------------
# Structural hashing
# ----------------------------------------------------------------------------------------------

MASK = (1 << 64) - 1


def merkle(ex):
    """A hash of every constant that is equal for two constants when they are the same up to a
    renaming of in-scope constants, all the way down: same shape of the type, of the value for
    definitions, and the same hashes of the constants they use, in order of first occurrence.
    For a theorem only the statement counts."""
    n = ex.n
    src = np.concatenate((np.repeat(np.arange(n, dtype=np.int64), np.diff(ex.tu_off)),
                          np.repeat(np.arange(n, dtype=np.int64), np.diff(ex.vu_off))))
    dst = np.concatenate((ex.tu, ex.vu)).astype(np.int64)
    off, adj = csr(n, src, dst)
    comp, ncomp = tarjan(n, off, adj)
    members = defaultdict(list)
    order = np.argsort(comp, kind="stable")
    comp_l = comp.tolist()
    for i in order.tolist():
        members[comp_l[i]].append(i)
    h = [0] * n
    kind, extra = ex.kind, ex.extra
    t_a, t_b, tsize, text = ex.t_a.tolist(), ex.t_b.tolist(), ex.tsize.tolist(), ex.text.tolist()
    v_a, vsize, vext = ex.v_a.tolist(), ex.vsize.tolist(), ex.vext.tolist()
    tlit, vlit = ex.tlit.tolist(), ex.vlit.tolist()
    tu, tu_off, vu, vu_off = ex.tu.tolist(), ex.tu_off.tolist(), ex.vu.tolist(), ex.vu_off.tolist()

    def local(i, position):
        if "H" in ex.flags[i]:
            return ("unique", i)
        ref = lambda d: ("s", position[d]) if d in position else h[d]
        tpart = (t_a[i], t_b[i], tsize[i], text[i], tlit[i],
                 tuple(ref(d) for d in tu[tu_off[i]:tu_off[i + 1]]))
        k = kind[i]
        if k in "DO":
            if v_a[i] == 0 and vsize[i] > 0:
                return ("unique", i)
            return (k, tpart, v_a[i], vsize[i], vext[i], vlit[i],
                    tuple(ref(d) for d in vu[vu_off[i]:vu_off[i + 1]]))
        if k == "Q":
            return ("unique", i)
        if k == "I":
            return (k, tpart, extra.get(i, ""))
        if k == "C":
            return (k, tpart, tuple(extra.get(i, "").split(":")[2:]))
        return (k, tpart)

    def ctor_index(i):
        parts = extra.get(i, "").split(":")
        return int(parts[2]) if kind[i] == "C" and len(parts) > 2 else 0

    for c in range(ncomp):
        group = members[c]
        if len(group) == 1:
            i = group[0]
            h[i] = hash(local(i, {})) & MASK
            continue
        ctor_shapes = lambda i: tuple(t_a[c] for c in vu[vu_off[i]:vu_off[i + 1]]) if kind[i] == "I" else ()
        group.sort(key=lambda i: (KIND_RANK[kind[i]], ctor_index(i), t_a[i], tsize[i], ctor_shapes(i), v_a[i],
                                  vsize[i], i))
        position = {i: k for k, i in enumerate(group)}
        whole = hash(tuple(local(i, position) for i in group)) & MASK
        for k, i in enumerate(group):
            h[i] = hash((whole, k)) & MASK
    return np.array(h, np.uint64)


# ----------------------------------------------------------------------------------------------
# The analysis
# ----------------------------------------------------------------------------------------------

def md_table(headers, rows, align=None):
    align = align or ["l"] * len(headers)
    out = ["| " + " | ".join(headers) + " |",
           "|" + "|".join("---:" if a == "r" else "---" for a in align) + "|"]
    for row in rows:
        out.append("| " + " | ".join(str(x) for x in row) + " |")
    return "\n".join(out) + "\n\n"


def fmt(x):
    return f"{int(x):,}"


class Analysis:
    def __init__(self, args):
        self.args = args
        self.ex = Export(args.export)
        log(f"loaded {self.ex.n:,} constants, {len(self.ex.mod_name):,} modules")
        if self.ex.legacy_projs:
            log("the export has one column `projs` for the kernel projections of types and of values")
        root_rows = read_roots(args.roots, self.ex.index)
        self.groups = Groups(args.groups)
        self.src = Sources(args.src)
        self.times = build_times(args.build_log or [])
        self.fallback_times = {m: t for m, t in build_times(args.build_log_fallback or []).items()
                               if m not in self.times}
        self.times.update(self.fallback_times)
        self.nodes = Nodes(self.ex)
        nd = self.nodes
        log(f"{nd.n:,} nodes: {int((nd.lines > 0).sum()):,} source declarations and {int((nd.lines == 0).sum()):,} "
            f"generated constants on their own ({nd.detached:,} taken out of a declaration, {nd.orphan_items:,} "
            f"without one, {nd.floating_items:,} of these in no source file); {nd.merged_items:,} merged into "
            f"cycles, {nd.cross_module:,} nodes with parts in several modules; {len(nd.adj):,} edges")
        self.mod_group = [self.groups.of(m) for m in self.ex.mod_name]
        self.node_group = [self.mod_group[m] for m in nd.mod.tolist()]
        self.mod_seconds = np.array([self.times.get(m, 0.0) for m in self.ex.mod_name])
        self.mod_timed = np.array([m in self.times for m in self.ex.mod_name])
        self.roots = [(name, level, role, self.ex.index[name], int(nd.of_const[self.ex.index[name]]))
                      for name, level, role in root_rows]      # (name, level, role, constant, node)
        self.main = [r for r in self.roots if r[2] == "main"]
        if len(self.main) > 64:
            raise SystemExit(f"{args.roots}: {len(self.main)} main theorems; at most 64 are supported")
        self.out = args.out
        os.makedirs(self.out, exist_ok=True)
        self.report = []

    # -- helpers -------------------------------------------------------------------------------

    def where(self, v):
        """`file:line` of a node."""
        nd = self.nodes
        if nd.mod[v] == self.ex.floating_module:
            return "(generated)"
        _, shown = self.src.path(self.ex.mod_name[int(nd.mod[v])])
        return f"{shown}:{int(nd.line0[v])}" if nd.line0[v] > 0 else shown

    def modules(self, nodes):
        """The source modules of the given nodes (a mask or indices)."""
        found = set(self.nodes.mod[nodes].tolist())
        found.discard(self.ex.floating_module)
        return found

    def name(self, v):
        return display(self.ex.name[int(self.nodes.primary[v])])

    def kind(self, v):
        c = int(self.nodes.primary[v])
        k, f = self.ex.kind[c], self.ex.flags[c]
        if k == "T":
            return "theorem"
        if k == "I":
            return "class" if "c" in f else "structure" if "s" in f else "inductive"
        if k == "D":
            return "instance" if "i" in f else "def"
        return {"O": "opaque", "A": "axiom", "C": "constructor", "R": "recursor", "Q": "quot"}[k]

    def statement(self, v, limit=3):
        """The first lines of the declaration of a node, without its docstring."""
        nd = self.nodes
        if nd.line0[v] <= 0:
            return ""
        text = self.src.lines(self.ex.mod_name[int(nd.mod[v])])[int(nd.line0[v]) - 1:int(nd.line1[v])]
        out, in_doc = [], False
        for line in text:
            stripped = line.strip()
            if in_doc:
                in_doc = "-/" not in stripped
                continue
            if stripped.startswith("/--") or stripped.startswith("/-!"):
                in_doc = "-/" not in stripped
                continue
            if stripped.startswith("@[") and stripped.endswith("]"):
                continue
            out.append(stripped)
            if len(out) >= limit or ":=" in stripped:
                break
        return " ".join(out)[:260]

    def emit(self, text):
        self.report.append(text)

    def vocabulary(self):
        """For every root, the nodes its statement talks about: the constants reached from the type
        of the root through types, and through values of constants that are not theorems."""
        if hasattr(self, "vocab"):
            return self.vocab
        ex, nd = self.ex, self.nodes
        body = np.array([k != "T" for k in ex.kind])
        v_src = np.repeat(np.arange(ex.n, dtype=np.int64), np.diff(ex.vu_off))
        keep = body[v_src]
        off, adj = csr(ex.n, np.concatenate((np.repeat(np.arange(ex.n, dtype=np.int64), np.diff(ex.tu_off)),
                                             v_src[keep])),
                       np.concatenate((ex.tu, ex.vu[keep])).astype(np.int64))
        self.vocab = {}
        for name, _, _, c, _ in self.roots:
            mask = np.zeros(nd.n, bool)
            start = ex.type_uses(c)
            if len(start):
                mask[nd.of_const[reach(off, adj, start, ex.n)]] = True
            self.vocab[name] = mask
        return self.vocab

    def shapes(self):
        """For every constant, a key that is equal for two constants when their statements agree up
        to a renaming of project constants and the values of numerals, and the project constants
        they mention, in order, have statements of the same shape and bodies of the same size."""
        if hasattr(self, "shape"):
            return self.shape
        ex = self.ex
        kind, t_n, tsize, text, vsize = ex.kind, ex.t_n.tolist(), ex.tsize.tolist(), ex.text.tolist(), ex.vsize.tolist()
        tu, tu_off = ex.tu.tolist(), ex.tu_off.tolist()
        near = [(kind[d], t_n[d], tsize[d], vsize[d] if kind[d] in "DO" else 0) for d in range(ex.n)]
        self.shape = [hash(("unknown", i)) if "H" in ex.flags[i] else
                      hash((kind[i], t_n[i], tsize[i], text[i], tuple(near[d] for d in tu[tu_off[i]:tu_off[i + 1]])))
                      for i in range(ex.n)]
        return self.shape

    def write(self, name, text):
        with open(os.path.join(self.out, name), "w", encoding="utf-8") as handle:
            handle.write(text)

    def module_seconds(self, modules):
        """Seconds of the given module indices, and how many of them have a recorded time."""
        modules = np.asarray(sorted(modules), np.int64)
        if not len(modules):
            return 0.0, 0
        return float(self.mod_seconds[modules].sum()), int(self.mod_timed[modules].sum())

    # -- 0. inventory --------------------------------------------------------------------------

    def inventory(self):
        ex, nd = self.ex, self.nodes
        self.mod_lines = np.array([self.src.count(m) if s else 0 for m, s in zip(ex.mod_name, ex.mod_scope)], np.int64)
        per = defaultdict(lambda: [0, 0, 0, 0, 0, 0.0, 0, 0])
        for m, (scope, label) in enumerate(zip(ex.mod_scope, self.mod_group)):
            if scope:
                row = per[label]
                row[0] += 1; row[1] += int(self.mod_lines[m])
                row[5] += float(self.mod_seconds[m]); row[6] += int(self.mod_timed[m])
                row[7] += int(ex.mod_name[m] in self.fallback_times)
        const_group = np.array([self.groups.labels.index(g) if g in self.groups.labels else -1
                                for g in self.mod_group])[ex.mod]
        for k, label in enumerate(self.groups.labels):
            per[label][2] = int((const_group == k).sum())
        for v in range(nd.n):
            row = per[self.node_group[v]]
            row[3] += int(nd.lines[v] > 0); row[4] += int(nd.lines[v])
        self.emit("## 1. Inventory\n\n"
                  "Modules, file lines (`wc -l`), constants in the kernel environment, source declarations (nodes) "
                  "and the lines inside their ranges, and Lake's recorded build time. `Timed` counts the modules "
                  "with a `Built` line in the given logs, `older` those whose time comes from a fallback log of an "
                  "earlier tree; modules without a time count as zero, so the hours are lower bounds.\n\n")
        rows = []
        for label in self.groups.labels:
            m, fl, c, n_, dl, sec, timed, old = per[label]
            rows.append([label, self.groups.level[label], fmt(m), fmt(fl), fmt(c), fmt(n_), fmt(dl),
                         f"{sec / 3600:.2f}", f"{timed}/{m}", old])
        self.emit(md_table(["Library", "Level", "Modules", "File lines", "Constants", "Declarations", "Declaration lines",
                            "Build h", "Timed", "older"], rows, ["l", "r", "r", "r", "r", "r", "r", "r", "r", "r"]))

    # -- 1. reachability, exclusive cones, dominators ---------------------------------------------

    def routes(self):
        ex, nd = self.ex, self.nodes
        n = nd.n
        main = self.main
        # The kernel graph: the uses between constants, without the grouping into nodes.
        coff, cadj = csr(ex.n, np.concatenate((np.repeat(np.arange(ex.n, dtype=np.int64), np.diff(ex.tu_off)),
                                               np.repeat(np.arange(ex.n, dtype=np.int64), np.diff(ex.vu_off)))),
                         np.concatenate((ex.tu, ex.vu)).astype(np.int64))
        self.coff, self.cadj = coff, cadj
        # What each row of the roots file reaches. The nodes must give, for every root on its own, exactly
        # the constants that the kernel graph gives. Agreement on the union of the roots is not enough:
        # what only one root reaches is a difference of these sets.
        self.cone = {}
        self.const_alive = np.zeros(ex.n, bool)
        for name, _, role, c, node in self.roots:
            seen = reach(nd.off, nd.adj, [node], n)
            exact = reach(coff, cadj, [c], ex.n)
            if not np.array_equal(seen[nd.of_const], exact):
                raise SystemExit(
                    f"{self.args.roots}: the reach of {name} is not exact. Its node reaches "
                    f"{int(seen[nd.of_const].sum()):,} constants and the constant itself reaches {int(exact.sum()):,} "
                    "in the kernel graph. The root is not the entry of its node: it shares the node with another "
                    "declaration, for instance one that contains it and uses it. What only this root reaches "
                    "cannot be reported.")
            self.cone[name] = seen
            if role == "main":
                self.const_alive |= exact
        mask = np.zeros(n, np.uint64)
        self.reach_of = {}
        for bit, (name, _, _, _, node) in enumerate(main):
            self.reach_of[name] = self.cone[name]
            mask[self.cone[name]] |= np.uint64(1 << bit)
        self.mask = mask
        alive = mask != 0
        self.alive = alive
        idom, _ = dominators(n, nd.off, nd.adj, nd.roff, nd.radj, [r[4] for r in main], alive)
        self.idom = idom
        self.ret_lines = retained(n, idom, nd.lines)
        decl = nd.lines > 0
        self.decl = decl
        self.ret_nodes = retained(n, idom, decl.astype(np.int64))
        log("reachability and dominators done")

        group_index = {g: k for k, g in enumerate(self.groups.labels)}
        node_gid = np.array([group_index.get(g, -1) for g in self.node_group])
        mod_alive = np.zeros(len(ex.mod_name), bool)
        mod_alive[nd.mod[alive]] = True

        self.emit("## 2. What each main theorem reaches\n\n"
                  "`Reached` counts the declarations on some chain of uses from the theorem, through statements and "
                  "proofs. The reach of every row of the roots file was compared with the kernel graph, constant "
                  "by constant, for that row alone. `Only this one` counts the nodes that this theorem reaches and "
                  "no other main theorem does. That compares the main theorems with each other: a library theorem "
                  "or a theorem outside the roots file may still use such a node. Lines are declaration lines. "
                  "`Modules` are the modules with a reached node, `Build h` their recorded build time.\n\n")
        rows = []
        self.exclusive = {}
        for bit, (name, level, _, _, node) in enumerate(main):
            seen = self.reach_of[name]
            only = mask == np.uint64(1 << bit)
            self.exclusive[name] = only
            mods = self.modules(seen)
            sec, _ = self.module_seconds(mods)
            rows.append([level, f"`{name}`", fmt((seen & decl).sum()), fmt(nd.lines[seen].sum()), fmt(len(mods)),
                         f"{sec / 3600:.2f}", fmt((only & decl).sum()), fmt(nd.lines[only].sum())])
        self.emit(md_table(["Level", "Main theorem", "Reached declarations", "Reached lines", "Modules", "Build h",
                            "Only this one: declarations", "lines"], rows, ["r", "l", "r", "r", "r", "r", "r", "r"]))
        library = [r for r in self.roots if r[2] != "main"]
        if library:
            self.emit("The library theorems of the roots file are stronger or auxiliary statements next to the main "
                      f"theorems. `Adds` counts what such a theorem reaches and none of the {len(main)} main theorems "
                      "does. `Modules` counts the modules that hold a node it reaches and no node that a main "
                      "theorem reaches, and `Build h` adds the build durations that the logs record for those "
                      "modules. This compares one theorem with the selected main theorems only. It does not show "
                      "that nothing else needs those modules, because the other theorems of the libraries are not "
                      "roots, and the hours are recorded durations of modules, not a measured saving: nothing was "
                      "rebuilt without them.\n\n")
            rows = []
            for name, level, _, _, node in library:
                seen = self.cone[name]
                add = seen & ~alive
                mods = [m for m in self.modules(add) if not mod_alive[m]]
                sec, _ = self.module_seconds(mods)
                rows.append([level, f"`{name}`", fmt((seen & decl).sum()), fmt(nd.lines[seen].sum()),
                             fmt((add & decl).sum()),
                             fmt(nd.lines[add].sum()), fmt(len(mods)), f"{sec / 3600:.2f}"])
            self.emit(md_table(["Level", "Library theorem", "Reached declarations", "Reached lines",
                                "Adds: declarations", "lines",
                                "Modules", "Build h"], rows, ["r", "l", "r", "r", "r", "r", "r", "r"]))

        # Every row of the roots file as a root: what one row reaches and no other row does.
        nmod = len(ex.mod_name)
        hits, mod_hits, row_mods = np.zeros(n, np.int32), np.zeros(nmod, np.int32), {}
        for name, *_ in self.roots:
            hits += self.cone[name]
            row_mods[name] = np.zeros(nmod, bool)
            row_mods[name][np.array(sorted(self.modules(self.cone[name])), np.int64)] = True
            mod_hits += row_mods[name]
        self.only_row = {name: self.cone[name] & (hits == 1) for name, *_ in self.roots}
        self.only_row_modules = {name: set(np.flatnonzero(row_mods[name] & (mod_hits == 1)).tolist())
                                 for name, *_ in self.roots}
        if library:
            self.emit(f"### All {len(self.roots)} rows of the roots file as roots\n\n"
                      "The same comparison with every row of the roots file as a root, main and library alike. `Only "
                      "this row` counts the nodes that the row reaches and no other row does, `Modules` the modules "
                      "that hold a node it reaches and no node that another row reaches, and `Build h` the build "
                      "durations that the logs record for those modules. A row that another row uses has nothing "
                      "of its own, and a row that uses another row keeps only what that row does not reach. The "
                      "two cautions above apply here too: the rows are the theorems that the roots file selects, "
                      "not every public theorem, and recorded durations are not a measured saving.\n\n")
            rows = []
            for name, level, role, _, _ in self.roots:
                seen, only = self.cone[name], self.only_row[name]
                sec, _ = self.module_seconds(self.only_row_modules[name])
                rows.append([level, role, f"`{name}`", fmt((seen & decl).sum()), fmt(nd.lines[seen].sum()),
                             fmt((only & decl).sum()), fmt(nd.lines[only].sum()),
                             fmt(len(self.only_row_modules[name])), f"{sec / 3600:.2f}"])
            self.emit(md_table(["Level", "Role", "Theorem", "Reached declarations", "Reached lines",
                                "Only this row: declarations", "lines", "Modules", "Build h"], rows,
                               ["r", "l", "l", "r", "r", "r", "r", "r", "r"]))

        # Where the exclusive lines are, by library.
        self.emit("Lines that only one main theorem reaches, by the library that holds them (rows) and the theorem "
                  "(columns, in the order of the table above; zero columns are dropped):\n\n")
        columns = [k for k, r in enumerate(main) if self.exclusive[r[0]].any()]
        rows = []
        for label in self.groups.labels:
            sel = node_gid == group_index[label]
            cells = [int(nd.lines[sel & self.exclusive[main[k][0]]].sum()) for k in columns]
            if any(cells):
                rows.append([label] + [fmt(c) if c else "" for c in cells])
        self.emit(md_table(["Library"] + [f"L{main[k][1]} `{main[k][0].split('.')[-1]}`" for k in columns], rows,
                           ["l"] + ["r"] * len(columns)))

        # Sharing between libraries: which library's declarations are reached from which levels.
        self.emit("### Reached, shared and unreached lines per library\n\n"
                  "`By several` counts the declaration lines reached by main theorems of at least two different "
                  "levels, `Unreached` the lines that no main theorem reaches.\n\n")
        level_of_bit = [r[1] for r in main]
        levels = sorted(set(level_of_bit))
        level_mask = {lv: np.uint64(sum(1 << b for b, x in enumerate(level_of_bit) if x == lv)) for lv in levels}
        nlevels = np.zeros(n, np.int64)
        for lv in levels:
            nlevels += (mask & level_mask[lv]) != 0
        rows = []
        for label in self.groups.labels:
            sel = node_gid == group_index[label]
            total = int(nd.lines[sel].sum())
            if not total:
                continue
            dead = int(nd.lines[sel & ~alive].sum())
            several = int(nd.lines[sel & (nlevels >= 2)].sum())
            by_level = [fmt(nd.lines[sel & ((mask & level_mask[lv]) != 0)].sum()) for lv in levels]
            rows.append([label, fmt(total)] + by_level + [fmt(several), fmt(dead), f"{100 * dead / total:.1f}%"])
        self.emit(md_table(["Library", "Declaration lines"] + [f"L{lv}" for lv in levels] +
                           ["By several", "Unreached", "share"], rows, ["l"] + ["r"] * (len(levels) + 4)))

        # Top dominators.
        self.emit("### Single points of entry (dominators)\n\n"
                  "A declaration `d` *dominates* `x` when every chain of uses from every main theorem to `x` "
                  "passes through `d`. `Behind it` is the number of declaration lines that `d` dominates, itself "
                  "included: exactly what the main theorems stop reaching if `d` is deleted from the graph. `Behind "
                  "its proof` leaves out `d` and what the statement of `d` uses: what the main theorems stop "
                  "reaching if `d` keeps its statement and "
                  "gets a proof that uses none of it, for instance as a corollary of a theorem of another level. "
                  "The table lists the declarations with the most lines behind them, leaving out the main theorems "
                  "and any declaration whose dominator is already listed with at most 25% more lines (so each row "
                  "is a different piece). `Own` is the declaration's own lines, `Modules` the modules that lie "
                  "wholly behind it and their recorded build time.\n\n")
        root_nodes = {r[4] for r in main}
        cand = [v for v in np.argsort(-self.ret_lines[:n]).tolist() if alive[v] and v not in root_nodes][:4000]
        listed, rows = {}, []
        mod_nodes = defaultdict(list)
        for v in np.flatnonzero(alive).tolist():
            mod_nodes[int(nd.mod[v])].append(v)
        tin, tout = self.euler()
        self.tin, self.tout = tin, tout
        for v in cand:
            p, skip = int(idom[v]), False
            while p != n and p >= 0:
                if p in listed and self.ret_lines[p] <= 1.25 * self.ret_lines[v]:
                    skip = True
                    break
                p = int(idom[p])
            if skip:
                continue
            listed[v] = True
            whole = [m for m in self.modules(self.subtree(v))
                     if all(tin[v] <= tin[x] <= tout[v] for x in mod_nodes[m])
                     and not ((nd.mod == m) & ~alive & (nd.lines > 0)).any()]
            sec, _ = self.module_seconds(whole)
            proof = np.zeros(n, bool)
            proof[self.subtree(v)] = True
            proof[v] = False
            stated = nd.sadj[nd.soff[v]:nd.soff[v + 1]]
            if len(stated):
                proof &= ~reach(nd.off, nd.adj, stated, n)
            rows.append([f"`{self.name(v)}`", self.where(v), self.kind(v), fmt(self.ret_lines[v]),
                         fmt(nd.lines[proof].sum()), fmt(nd.lines[v]), fmt(self.ret_nodes[v]),
                         f"{len(whole)} / {sec / 60:.1f} min", self.reached_by(v)])
            if len(rows) >= self.args.top:
                break
        self.emit(md_table(["Declaration", "Where", "Kind", "Behind it: lines", "Behind its proof", "Own",
                            "Declarations",
                            "Whole modules", "Reached by"], rows, ["l", "l", "l", "r", "r", "r", "r", "r", "l"]))
        if self.args.selfcheck:
            checked = self.deletion_check(root_nodes, self.args.selfcheck)
            self.emit(f"Deletion check: for {checked} declarations (the {min(10, checked)} with the most lines "
                      "behind them and a random sample of the others) the declaration was deleted from the graph "
                      "and the search from the main theorems repeated. What became unreachable was each time "
                      "exactly what the declaration dominates.\n\n")
        data = ["node\tname\twhere\tkind\tlines\tlines_behind\tdeclarations_behind\tdominator\tmask\n"]
        for v in range(n):
            if alive[v] and self.ret_lines[v] >= 200:
                data.append(f"{v}\t{self.name(v)}\t{self.where(v)}\t{self.kind(v)}\t{int(nd.lines[v])}\t"
                            f"{int(self.ret_lines[v])}\t{int(self.ret_nodes[v])}\t"
                            f"{self.name(int(idom[v])) if idom[v] != n else '(root)'}\t{int(mask[v])}\n")
        self.write("dominators.tsv", "".join(data))
        # Every node, for queries the report does not make. `mask` has bit k set when the k-th main
        # theorem of roots.tsv reaches the node.
        data = ["node\tname\tfile\tline\tend_line\tlines\tkind\tgroup\tmask\tdominator\tlines_behind\n"]
        for v in range(n):
            data.append(f"{v}\t{self.name(v)}\t{self.where(v).rsplit(':', 1)[0]}\t{int(nd.line0[v])}\t"
                        f"{int(nd.line1[v])}\t{int(nd.lines[v])}\t{self.kind(v)}\t{self.node_group[v]}\t"
                        f"{int(mask[v])}\t{'' if idom[v] < 0 else '(root)' if idom[v] == n else self.name(int(idom[v]))}\t"
                        f"{int(self.ret_lines[v])}\n")
        self.write("nodes.tsv", "".join(data))

    def deletion_check(self, root_nodes, count):
        """Compare the dominator tree with its definition on `count` declarations: delete one, search
        again, and see that exactly its subtree is lost. Stops the run on a disagreement."""
        nd = self.nodes
        n = nd.n
        heavy = [v for v in np.argsort(-self.ret_lines[:n]).tolist() if self.alive[v] and v not in root_nodes]
        rng = np.random.default_rng(7)
        others = [int(v) for v in rng.choice(heavy[10:], size=min(max(count - 10, 0), len(heavy) - 10),
                                             replace=False)] if len(heavy) > 10 else []
        sample = heavy[:min(10, count)] + others
        src = np.repeat(np.arange(n, dtype=np.int64), np.diff(nd.off))
        roots = sorted(root_nodes)
        for d in sample:
            keep = (src != d) & (nd.adj != d)
            off, adj = csr(n, src[keep], nd.adj[keep].astype(np.int64))
            lost = self.alive & ~reach(off, adj, roots, n)
            lost[d] = True
            behind = np.zeros(n, bool)
            behind[self.subtree(d)] = True
            if not np.array_equal(lost, behind):
                raise SystemExit(f"deletion check failed at {self.name(d)}: deleting it frees {int(lost.sum())} "
                                 f"nodes, the dominator tree has {int(behind.sum())} behind it")
        return len(sample)

    def reached_by(self, v):
        bits = int(self.mask[v])
        names = [r[0].split(".")[-1] for b, r in enumerate(self.main) if bits >> b & 1]
        return ", ".join(names) if len(names) <= 3 else f"{len(names)} main theorems"

    def euler(self):
        """Entry and exit times of a depth-first walk of the dominator tree."""
        n, idom = self.nodes.n, self.idom
        children = defaultdict(list)
        for v in range(n):
            if idom[v] >= 0:
                children[int(idom[v])].append(v)
        tin, tout = np.full(n + 1, -1, np.int64), np.full(n + 1, -1, np.int64)
        clock, stack = 0, [(n, 0)]
        tin[n] = 0
        while stack:
            v, k = stack[-1]
            kids = children.get(v, ())
            if k < len(kids):
                stack[-1] = (v, k + 1)
                clock += 1
                tin[kids[k]] = clock
                stack.append((kids[k], 0))
            else:
                tout[v] = clock
                stack.pop()
        order = np.full(clock + 1, -1, np.int64)
        valid = tin >= 0
        order[tin[valid]] = np.flatnonzero(valid)
        self.euler_order = order
        return tin, tout

    def subtree(self, v):
        """The nodes that `v` dominates, `v` included."""
        return self.euler_order[self.tin[v]:self.tout[v] + 1]

    # -- 2. dead declarations ------------------------------------------------------------------------

    def dead(self):
        ex, nd = self.ex, self.nodes
        n, alive = nd.n, self.alive
        any_root = np.zeros(n, bool)
        for seen in self.cone.values():
            any_root |= seen
        # Nodes that are syntax, macros, elaborators or other code that runs when Lean reads a file.
        flagged = any("M" in f for f in ex.flags)
        pattern = re.compile(r"(^|\.)(_aux_|«?term|«?tactic|«?command|«?stx|delab|unexpand)|"
                             r"(Parser|Elab|Macro|Delab|Syntax|Unexpander|Attr|Simproc)")
        meta = np.zeros(n, bool)
        for v in range(n):
            c = int(nd.primary[v])
            f = ex.flags[c]
            meta[v] = "u" in f or ("M" in f if flagged else bool(pattern.search(ex.name[c])))
        dead = ~alive & (nd.lines > 0)
        project = np.array([self.groups.level.get(g, "lib") != "lib" for g in self.node_group])
        bits = np.zeros(n, np.int64)                 # numeral bits stored in the constants of a node
        np.add.at(bits, nd.of_const, ex.litbits)
        table = bits >= 4096
        table[nd.of_const[[i for i in range(ex.n) if "H" in ex.flags[i]]]] = True
        self.emit("## 3. Declarations no main theorem reaches\n\n"
                  "A declaration is *unreached* when no chain of uses leads to it from a main theorem. That is exact "
                  "for kernel dependencies: a declaration is reached exactly when its constant is (checked for "
                  "every root on its own). It is not a licence to delete: syntax, macros, tactics and attributes "
                  "act when Lean elaborates a file and leave no trace in the terms (`Meta` counts the unreached "
                  "nodes that are unsafe or mention Lean's elaboration layers), and a library keeps theorems for "
                  "its users. `Tables` counts the unreached nodes that store at least 4,096 bits of numerals: "
                  "certificate data that no main theorem reads. `Also unreached from the library theorems` uses "
                  "the extra roots of `roots.tsv`.\n\n")
        rows = []
        for label in self.groups.labels:
            sel = np.array([g == label for g in self.node_group], bool)
            total = int(nd.lines[sel].sum())
            if not total:
                continue
            d = sel & dead
            rows.append([label, fmt(d.sum()), fmt(nd.lines[d].sum()), f"{100 * nd.lines[d].sum() / total:.1f}%",
                         fmt((d & meta).sum()), f"{fmt((d & table).sum())} / {fmt(nd.lines[d & table].sum())}",
                         fmt(nd.lines[d & ~any_root].sum()), fmt((d & table & ~any_root).sum())])
        self.emit(md_table(["Library", "Unreached declarations", "lines", "share of its declaration lines", "Meta",
                            "Tables: nodes / lines", "Also unreached from the library theorems: lines", "tables"],
                           rows, ["l", "r", "r", "r", "r", "r", "r", "r"]))
        # Whole modules with no reached declaration.
        mod_has = np.zeros(len(ex.mod_name), bool)
        mod_has[nd.mod[alive]] = True
        mod_any = np.zeros(len(ex.mod_name), bool)
        mod_any[nd.mod[any_root]] = True
        rows, listing = [], ["module\tfile\tlines\tseconds\tgroup\treached_from_library_roots\n"]
        for label in self.groups.labels:
            idx = [m for m, (s, g) in enumerate(zip(ex.mod_scope, self.mod_group)) if s and g == label]
            none = [m for m in idx if not mod_has[m]]
            none2 = [m for m in none if not mod_any[m]]
            sec, timed = self.module_seconds(none)
            sec2, _ = self.module_seconds(none2)
            rows.append([label, fmt(len(idx)), fmt(len(none)), fmt(self.mod_lines[none].sum() if none else 0),
                         f"{sec / 3600:.2f}", f"{timed}/{len(none)}", fmt(len(none2)),
                         fmt(self.mod_lines[none2].sum() if none2 else 0), f"{sec2 / 3600:.2f}"])
            for m in none:
                listing.append(f"{ex.mod_name[m]}\t{self.src.path(ex.mod_name[m])[1]}\t{int(self.mod_lines[m])}\t"
                               f"{self.mod_seconds[m]:.1f}\t{label}\t{int(mod_any[m])}\n")
        self.emit("Modules in which no declaration is reached from a main theorem (file lines, recorded build "
                  "time), and those in which none is reached from a library theorem either:\n\n")
        self.emit(md_table(["Library", "Modules", "Nothing reached", "File lines", "Build h", "Timed",
                            "Nor from library theorems", "File lines", "Build h"], rows,
                           ["l", "r", "r", "r", "r", "r", "r", "r", "r"]))
        self.write("unreached-modules.tsv", "".join(listing))
        # Heads: declarations that nothing uses. One dominator tree rooted at all of them gives, for
        # each head, the lines that only it reaches.
        heads = np.flatnonzero(np.diff(nd.roff) == 0)
        idom, _ = dominators(n, nd.off, nd.adj, nd.roff, nd.radj, heads.tolist(), np.ones(n, bool))
        only_lines = retained(n, idom, nd.lines)
        only_nodes = retained(n, idom, (nd.lines > 0).astype(np.int64))
        main_nodes = {r[4] for r in self.roots}
        self.emit("### Heads\n\n"
                  "A *head* is a declaration that nothing uses. A main theorem is a head unless another "
                  "declaration uses it; every other head is either a result in its own right or a loose end. `Only it` counts the declaration lines that "
                  "this head reaches and no other head does. For the ladder libraries the table lists the heads "
                  "other than the roots of `roots.tsv` with the most lines behind them alone.\n\n")
        chosen = [v for v in heads.tolist() if project[v] and v not in main_nodes and not meta[v] and nd.lines[v] > 0]
        chosen.sort(key=lambda v: -int(only_lines[v]))
        rows = [[f"`{self.name(v)}`", self.where(v), self.kind(v), fmt(only_lines[v]), fmt(only_nodes[v])]
                for v in chosen[:self.args.top]]
        self.emit(md_table(["Head", "Where", "Kind", "Only it: lines", "nodes"], rows, ["l", "l", "l", "r", "r"]))
        self.emit("Heads per library. `Theorem heads` are theorems that nothing uses; `bare` ones have nothing "
                  "behind them alone except themselves.\n\n")
        rows = []
        for label in self.groups.labels:
            mine = [v for v in heads.tolist() if self.node_group[v] == label and not meta[v] and nd.lines[v] > 0]
            thm = [v for v in mine if ex.kind[int(nd.primary[v])] == "T"]
            bare = [v for v in thm if only_nodes[v] == 1]
            rows.append([label, fmt(len(mine)), fmt(len(thm)), fmt(len(bare)),
                         fmt(sum(int(nd.lines[v]) for v in bare)), fmt(sum(int(only_lines[v]) for v in mine))])
        self.emit(md_table(["Library", "Heads", "Theorem heads", "bare", "lines of bare heads",
                            "Lines behind one head only"], rows, ["l", "r", "r", "r", "r", "r"]))
        for label in self.groups.labels:
            if self.groups.level[label] != "lib":
                continue
            mine = [v for v in heads.tolist() if self.node_group[v] == label and not meta[v] and nd.lines[v] > 0]
            mine.sort(key=lambda v: -int(only_lines[v]))
            self.emit(f"The heads of {label} with the most lines behind them alone:\n\n")
            rows = [[f"`{self.name(v)}`", self.where(v), self.kind(v), fmt(only_lines[v]), fmt(only_nodes[v]),
                     "yes" if alive[v] else "no"] for v in mine[:12]]
            self.emit(md_table(["Head", "Where", "Kind", "Only it: lines", "nodes", "Reached by the ladder"], rows,
                               ["l", "l", "l", "r", "r", "l"]))
        listing = ["node\tname\twhere\tkind\tlines\tgroup\tmeta\treached_from_library_roots\thead\tonly_lines\n"]
        is_head = np.zeros(n, bool)
        is_head[heads] = True
        for v in np.flatnonzero(dead).tolist():
            listing.append(f"{v}\t{self.name(v)}\t{self.where(v)}\t{self.kind(v)}\t{int(nd.lines[v])}\t"
                           f"{self.node_group[v]}\t{int(meta[v])}\t{int(any_root[v])}\t{int(is_head[v])}\t"
                           f"{int(only_lines[v]) if is_head[v] else 0}\n")
        self.write("unreached.tsv", "".join(listing))

    # -- 3. unread structure fields -----------------------------------------------------------------

    def fields(self):
        ex, nd = self.ex, self.nodes
        alive = self.const_alive
        stated = np.zeros(nd.n, bool)
        for name, _, role, _, _ in self.roots:
            if role == "main":
                stated |= self.vocabulary()[name]
        structures = defaultdict(dict)               # structure constant -> field index -> projection
        for i, e in ex.extra.items():
            if e.startswith("proj:"):
                _, s, f = e.split(":")
                structures[int(s)][int(f)] = i
        # The constants that Lean generates for a structure itself (`S.rec`, `S.casesOn`,
        # `S.mk.injEq`, ...): unranged, and their nearest existing ancestor by name is the
        # structure, its constructor, one of its projections, or another such constant. A matcher of
        # a function declared in the namespace of the structure is not one of them: it is a reader.
        home = {}
        for s_, fields_ in structures.items():
            home[s_] = s_
            for c in ex.value_uses(s_).tolist():
                home[c] = s_
            for proj in fields_.values():
                home[proj] = s_

        def generated_for(i):
            if i not in home:
                home[i] = None
                if ex.line0[i] == 0:
                    for parent in parent_names(ex.name[i]):
                        j = ex.index.get(parent)
                        if j is not None:
                            home[i] = generated_for(j) if (j in home or ex.line0[j] == 0) else None
                            break
            return home[i]

        own = defaultdict(set)
        for i in range(ex.n):
            if ex.line0[i] == 0 and generated_for(i) is not None:
                own[home[i]].add(i)
        # A reached constant that was too large to traverse may read anything it mentions.
        unknown = set()
        for i in range(ex.n):
            if "H" in ex.flags[i] and alive[i]:
                unknown.update(ex.type_uses(i).tolist() + ex.value_uses(i).tolist())
        uoff, uadj = reverse(ex.n, self.coff, self.cadj)
        # Kernel projections in the statement or in the value of a reached constant: field and reader.
        read_proj = defaultdict(set)
        for projections in (ex.tprojs, ex.vprojs):
            for i, entries in projections.items():
                if alive[i]:
                    for s, f in entries:
                        read_proj[s].add((f, i))
        rows, listing = [], ["structure\tfield\tfile\tline\tkind\tconstructed_in\tgroup\n"]
        totals = Counter()
        everything = set()                           # the unread fields of the ladder structures
        for s, fields in sorted(structures.items()):
            if not alive[s]:
                continue
            lib = self.groups.level.get(self.mod_group[int(ex.mod[s])], "lib") == "lib"
            tag = "library " if lib else ""
            totals[tag + "structures"] += 1
            totals[tag + "fields"] += len(fields)
            if stated[int(nd.of_const[s])]:
                totals[tag + "in a main statement"] += 1
                continue
            mine = own[s] | set(fields.values()) | {s}
            outside = lambda c: any(alive[u] and u not in mine for u in uadj[uoff[c]:uoff[c + 1]].tolist())
            # A reached use of a recursor, `casesOn` or any other generated companion reads everything.
            if s in unknown or any(outside(g) for g in own[s]):
                totals[tag + "read wholesale"] += 1
                continue
            read = {f for f, proj in fields.items()
                    if outside(proj) or any(i not in mine for g, i in read_proj.get(s, ()) if g == f)}
            # A field that the statement of a read field mentions is read with it. The statement can name
            # the projection function of the field or contain a kernel projection with its index. For the
            # second form Lean's list of the constants of a term has only the name of the structure, so
            # it is taken from the projections that the exporter records for types. In an export that
            # does not separate them from those of values the list also has the projection in the body
            # of the projection function, which is the field itself and changes nothing.
            field_of = {proj: f for f, proj in fields.items()}
            mentions = {}
            for g, pg in fields.items():
                named = {field_of[c] for c in ex.type_uses(pg).tolist() if c in field_of}
                kernel = {f for owner, f in ex.tprojs.get(pg, ()) if owner == s and f in fields}
                mentions[g] = named | kernel
            pending = sorted(read)
            while pending:
                for f in mentions[pending.pop()]:
                    if f not in read:
                        read.add(f); pending.append(f)
            unread = sorted((f, proj) for f, proj in fields.items() if f not in read)
            if not unread:
                continue
            built = sum(1 for c in ex.value_uses(s).tolist() for u in uadj[uoff[c]:uoff[c + 1]].tolist()
                        if alive[u] and u not in mine)
            clauses = [(f, proj) for f, proj in unread if ex.kind[proj] == "T"]
            totals[tag + "with an unread field"] += 1
            totals[tag + "unread clauses"] += len(clauses)
            totals[tag + "unread data fields"] += len(unread) - len(clauses)
            for f, proj in unread:
                _, shown = self.src.path(ex.mod_name[int(ex.mod[proj])])
                listing.append(f"{display(ex.name[s])}\t{display(ex.name[proj]).split('.')[-1]}\t{shown}\t"
                               f"{int(ex.line0[proj])}\t{'clause' if ex.kind[proj] == 'T' else 'data'}\t{built}\t"
                               f"{self.mod_group[int(ex.mod[s])]}\n")
            if not lib:
                everything.update((s, f) for f, _ in unread)
            if not lib and clauses:
                rows.append([len(clauses), built, s, clauses, len(fields), {(s, f) for f, _ in unread}, 0])
        self.write("unread-fields.tsv", "".join(listing))
        # What is used only to fill unread fields: drop, at every construction site, the uses that
        # occur only in the arguments of unread fields, and search again.
        freed_text = ""
        if ex.ctor:
            freed, modules = self.freed_by(everything)
            sec, _ = self.module_seconds(modules)
            self.write("freed-by-unread-fields.tsv", "name\twhere\tlines\n" + "".join(
                f"{self.name(v)}\t{self.where(v)}\t{int(nd.lines[v])}\n"
                for v in np.flatnonzero(freed & (nd.lines > 0)).tolist()))
            for r in rows:
                r[6] = int(nd.lines[self.freed_by(r[5])[0]].sum())
            freed_text = (
                "`Frees` is what would lose its last reader if the unread fields of the structure were dropped: "
                "at every place where the structure is built, the uses that occur only in the arguments of those "
                "fields are removed and the search from the main theorems is repeated. It counts whole "
                "declarations; the lines of a clause's proof inside the declaration that builds the structure are "
                "not counted, and a structure built inside a field argument of another is not priced on its own. "
                f"Dropping every unread field of the ladder structures at once frees "
                f"{fmt((freed & (nd.lines > 0)).sum())} declarations with {fmt(nd.lines[freed].sum())} lines, and leaves "
                f"{fmt(len(modules))} modules with nothing reached ({sec / 60:.0f} recorded build minutes). ")
        rows.sort(key=lambda r: (-r[6], -r[0], -r[1]))
        t = totals
        legacy_text = ""
        if ex.legacy_projs:
            legacy_text = ("This export has one column for the kernel projections of types and of values: it was "
                           "written before `Export.lean` separated them. Every projection of a field's projection "
                           "function is then taken as part of its statement. The body of a projection function "
                           "contains only the projection of its own field, so the result is the same. ")
        self.emit("## 4. Clauses that no reached proof reads\n\n"
                  "For every structure that a main theorem reaches, a field counts as *read* in one of two ways. "
                  "Either a reached constant outside the structure's own generated code uses its projection "
                  "function or contains a kernel projection with its index, in its statement or in its proof or "
                  "body. Or the statement of a read field mentions it, by its projection function or by a kernel "
                  "projection; this rule is applied until nothing changes. " + legacy_text + "A reached use of "
                  "the recursor, of `casesOn` or of any other constant that Lean generates for the structure counts "
                  "as reading every field, and so does a reached term that was too large to traverse. Structures "
                  "that the statement of a main theorem talks about are left out: their fields are what the "
                  "theorem promises. An unread `Prop` field is a clause that every construction of the structure "
                  "proves and no reached constant uses in its kernel term.\n\n"
                  "An unread field is a lead, not a field that can be deleted. `Read` is relative to the main "
                  "theorems: a field that only a library theorem or an unreached declaration reads is listed. Only "
                  "kernel terms count: a field that a tactic, an attribute or a `deriving` handler needs when a "
                  "file is elaborated is not seen as read. A structure that is read through its recursor is left "
                  "out as a whole, so the list is not complete.\n\n"
                  f"In the ladder libraries, {fmt(t['structures'])} structures with {fmt(t['fields'])} fields are "
                  f"reached; {fmt(t['in a main statement'])} are in a main statement, {fmt(t['read wholesale'])} are "
                  f"read wholesale, and {fmt(t['with an unread field'])} have {fmt(t['unread clauses'])} unread "
                  f"clauses and {fmt(t['unread data fields'])} unread data fields. In LeanPDE, SymLean and FloatLib, "
                  f"{fmt(t['library structures'])} structures are reached and {fmt(t['library with an unread field'])} "
                  f"have {fmt(t['library unread clauses'])} unread clauses and "
                  f"{fmt(t['library unread data fields'])} unread data fields (a library states more than one user "
                  "needs). " + freed_text + "The table lists the ladder structures by the lines their unread "
                  "fields free, then by the number of unread clauses; `Built in` counts the reached constants that "
                  "mention the constructor. The full list is `unread-fields.tsv`.\n\n")
        table = []
        for count, built, s, clauses, total, _, lines in rows[:self.args.top]:
            _, shown = self.src.path(ex.mod_name[int(ex.mod[s])])
            names = ", ".join(f"`{display(ex.name[p]).split('.')[-1]}`" for _, p in clauses[:6])
            table.append([f"`{display(ex.name[s])}`", f"{shown}:{int(ex.line0[s])}", f"{count}/{total}", built,
                          fmt(lines) if ex.ctor else "", names + (" ..." if len(clauses) > 6 else "")])
        self.emit(md_table(["Structure", "Where", "Unread clauses / fields", "Built in", "Frees: lines",
                            "Unread clauses"], table, ["l", "l", "r", "r", "r", "l"]))

    def freed_by(self, unread):
        """The nodes that lose their last reader when the fields `unread` (pairs of structure and
        field index) are dropped, and the modules in which nothing stays reached."""
        ex, nd = self.ex, self.nodes
        keep = np.ones(len(ex.vu), bool)
        changed = False
        for c, (rest, args) in ex.ctor.items():
            if not any((s, f) in unread for s, f, _ in args):
                continue
            allowed = set(rest)
            for s, f, used in args:
                if (s, f) not in unread:
                    allowed.update(used)
            lo, hi = int(ex.vu_off[c]), int(ex.vu_off[c + 1])
            stay = np.isin(ex.vu[lo:hi], np.fromiter(allowed, np.int64, len(allowed)))
            changed |= not stay.all()
            keep[lo:hi] = stay
        before = np.zeros(nd.n, bool)
        before[nd.of_const[self.const_alive]] = True
        if not changed:
            return np.zeros(nd.n, bool), set()
        src = np.concatenate((np.repeat(np.arange(ex.n, dtype=np.int64), np.diff(ex.tu_off)),
                              np.repeat(np.arange(ex.n, dtype=np.int64), np.diff(ex.vu_off))[keep]))
        off, adj = csr(ex.n, src, np.concatenate((ex.tu, ex.vu[keep])).astype(np.int64))
        after = np.zeros(nd.n, bool)
        after[nd.of_const[reach(off, adj, [r[3] for r in self.main], ex.n)]] = True
        freed = before & ~after
        modules = self.modules(before) - self.modules(after)
        return freed, modules

    # -- 4. parallel families under one consumer ------------------------------------------------------

    def fan_in(self):
        ex, nd = self.ex, self.nodes
        shape = self.shapes()
        facing = np.array([ex.line0[i] > 0 and "x" not in ex.flags[i] for i in range(ex.n)])
        found, seen_family = [], set()
        for i in np.flatnonzero(facing & self.const_alive).tolist():
            groups = defaultdict(list)
            for d in set(ex.value_uses(i).tolist()) | set(ex.type_uses(i).tolist()):
                if facing[d]:
                    groups[shape[d]].append(d)
            for members in groups.values():
                member_nodes = tuple(sorted({int(nd.of_const[d]) for d in members}))
                if len(member_nodes) < 4 or member_nodes in seen_family:
                    continue
                seen_family.add(member_nodes)
                # Cells of one table cost about the same: keep the members within a factor of
                # four of the median.
                median = sorted(int(self.ret_lines[v]) for v in member_nodes)[len(member_nodes) // 2]
                member_nodes = tuple(v for v in member_nodes if median <= 4 * self.ret_lines[v] <= 16 * median)
                weights = [int(self.ret_lines[v]) for v in member_nodes]
                if len(member_nodes) >= 4 and sum(weights) >= 1500:
                    found.append((sum(weights), i, member_nodes, weights))
        found.sort(key=lambda r: -r[0])
        self.emit("## 5. Parallel families under one consumer\n\n"
                  "A consumer that uses four or more declarations with the same statement shape (equal up to a "
                  "renaming of project constants and the values of numerals, about objects of the same shape) is "
                  "a candidate for a place where a table of certificate cells or a case split is assembled. Only "
                  "members whose cost is "
                  "within a factor of four of the family's median are kept. `Behind the family` adds the lines "
                  "that each member dominates; `Build` is the recorded time of the modules those lines are in. The "
                  "graph cannot tell how many of the members the later proofs need: these rows are the places to "
                  "look, with the cost of each cell.\n\n")
        rows = []
        for total, i, member_nodes, weights in found[:self.args.top]:
            v = int(nd.of_const[i])
            names = ", ".join(f"`{'.'.join(self.name(m).split('.')[-2:])}`" for m in member_nodes[:3])
            modules = set()
            for m in member_nodes:
                modules |= self.modules(self.subtree(m))
            sec, _ = self.module_seconds(modules)
            rows.append([f"`{self.name(v)}`", self.where(v), len(member_nodes), fmt(total),
                         f"{fmt(min(weights))} to {fmt(max(weights))}", f"{len(modules)} / {sec / 60:.0f} min",
                         names + (" ..." if len(member_nodes) > 3 else "")])
        self.emit(md_table(["Consumer", "Where", "Members", "Behind the family: lines", "Per member",
                            "Modules / build", "Members"], rows, ["l", "l", "r", "r", "r", "r", "l"]))

    # -- 5. import slack -----------------------------------------------------------------------------

    def imports(self):
        ex, nd = self.ex, self.nodes
        nm = len(ex.mod_name)
        src = np.repeat(np.arange(nm, dtype=np.int64), [len(x) for x in ex.mod_imports])
        dst = np.array([d for x in ex.mod_imports for d in x], np.int64)
        moff, madj = csr(nm, src, dst)
        scope = np.array(ex.mod_scope)
        self.emit("## 6. Modules a level builds but does not use\n\n"
                  "`Imported` is the import closure of the module that states the theorem, restricted to the "
                  "libraries in scope: what `lake build` compiles for it. `Used` are the modules with a declaration "
                  "that the theorem reaches. The difference is built without contributing a term. Part of it is "
                  "needed all the same, because notation, tactics and attributes act at elaboration time; the rest "
                  "is import slack. The seconds are Lake's recorded times.\n\n")
        rows = []
        self.slack = {}
        for name, level, _, c, node in self.main:
            everything = reach(moff, madj, [int(ex.mod[c])], nm)
            closure = everything & scope
            used = np.zeros(nm, bool)
            used[nd.mod[self.reach_of[name]]] = True
            used[int(ex.mod[c])] = True
            slack = closure & ~used
            self.slack[name] = (everything, used)
            sec_c, _ = self.module_seconds(np.flatnonzero(closure))
            sec_s, _ = self.module_seconds(np.flatnonzero(slack))
            rows.append([level, f"`{name}`", fmt(closure.sum()), fmt(self.mod_lines[closure].sum()),
                         f"{sec_c / 3600:.2f}", fmt(slack.sum()), fmt(self.mod_lines[slack].sum()),
                         f"{sec_s / 3600:.2f}"])
        self.emit(md_table(["Level", "Main theorem", "Imported modules", "File lines", "Build h",
                            "Not used: modules", "File lines", "Build h"], rows,
                           ["r", "l", "r", "r", "r", "r", "r", "r"]))
        # Thin imports: a module whose import subtree is large and of which little is used.
        self.emit("### Thin imports\n\n"
                  "In the import graph of one theorem, module `M` dominates the modules that are imported only "
                  "through `M`. A thin import is an `M` with much build time behind it of which the theorem uses "
                  "few declarations: moving those declarations to a lighter module would drop the rest from that "
                  "level's build. `Used` lists how many declarations of the dominated modules the theorem reaches "
                  "and their lines.\n\n")
        mroff, mradj = reverse(nm, moff, madj)
        rows = []
        for name, level, _, c, node in self.main:
            closure, used = self.slack[name]
            root = int(ex.mod[c])
            order = self.module_topo(moff, madj, closure, root)
            if order is None:
                continue
            idom = {root: root}
            depth = {root: 0}
            for m in order[1:]:
                cur = None
                for u in mradj[mroff[m]:mroff[m + 1]].tolist():
                    if u not in idom:
                        continue
                    if cur is None:
                        cur = u
                        continue
                    a, b = cur, u
                    while a != b:
                        if depth[a] >= depth[b]:
                            a = idom[a]
                        else:
                            b = idom[b]
                    cur = a
                idom[m] = cur
                depth[m] = depth[cur] + 1
            sec = {m: float(self.mod_seconds[m]) for m in order}
            lines = {m: int(self.mod_lines[m]) for m in order}
            count = {m: int(scope[m]) for m in order}
            reached = self.reach_of[name]
            use_lines, use_nodes = Counter(), Counter()
            for v in np.flatnonzero(reached).tolist():
                m = int(nd.mod[v])
                if m in idom and nd.lines[v] > 0:
                    use_lines[m] += int(nd.lines[v]); use_nodes[m] += 1
            for m in reversed(order[1:]):
                p = idom[m]
                sec[p] += sec[m]; lines[p] += lines[m]; count[p] += count[m]
                use_lines[p] += use_lines[m]; use_nodes[p] += use_nodes[m]
            best = sorted((m for m in order[1:] if scope[m] and count[m] >= 5 and use_lines[m] <= 0.03 * lines[m]),
                          key=lambda m: -sec[m])
            taken = set()
            for m in best:
                p, inside = idom[m], False
                while p != root:
                    if p in taken:
                        inside = True
                        break
                    p = idom[p]
                if inside:
                    continue
                taken.add(m)
                importers = [ex.mod_name[u] for u in mradj[mroff[m]:mroff[m + 1]].tolist() if u in idom]
                rows.append((sec[m], m, name, [level, "", f"`{ex.mod_name[m]}`", count[m],
                                               fmt(lines[m]), f"{sec[m] / 60:.1f}",
                                               f"{use_nodes[m]} / {fmt(use_lines[m])}",
                                               ", ".join(f"`{x}`" for x in importers[:2]) +
                                               (" ..." if len(importers) > 2 else "")]))
                if len(taken) >= 6:
                    break
        rows.sort(key=lambda r: -r[0])
        merged, order = {}, []
        for _, m, name, row in rows:
            if m not in merged:
                merged[m] = (row, [name])
                order.append(m)
            else:
                merged[m][1].append(name)
        table = []
        for m in order[:self.args.top]:
            row, names = merged[m]
            row[1] = f"`{names[0].split('.')[-1]}`" + (f" (+{len(names) - 1})" if len(names) > 1 else "")
            table.append(row)
        self.emit(md_table(["Level", "Theorem", "Module", "Modules behind it", "File lines", "Build min",
                            "Used: declarations / lines", "Imported by"], table,
                           ["r", "l", "l", "r", "r", "r", "r", "l"]))

    @staticmethod
    def module_topo(moff, madj, closure, root):
        """The modules of `closure` in an order in which importers come first."""
        indeg = Counter()
        members = np.flatnonzero(closure).tolist()
        inside = set(members)
        for m in members:
            for d in madj[moff[m]:moff[m + 1]].tolist():
                if d in inside:
                    indeg[d] += 1
        ready, order = [root], []
        if indeg[root]:
            return None
        while ready:
            m = ready.pop()
            order.append(m)
            for d in madj[moff[m]:moff[m + 1]].tolist():
                if d in inside:
                    indeg[d] -= 1
                    if indeg[d] == 0:
                        ready.append(d)
        return order

    # -- 6. repeated structure -----------------------------------------------------------------------

    def twins(self):
        ex, nd = self.ex, self.nodes
        h = merkle(ex)
        self.hash = h
        log("structural hashes done")
        derived = re.compile(r"(^|\.)inst[A-Z]")
        facing = np.array([ex.line0[i] > 0 and "x" not in ex.flags[i] and ex.kind[i] in "TDIO"
                           and "i" not in ex.flags[i] and "p" not in ex.flags[i]
                           and not derived.search(ex.name[i]) for i in range(ex.n)])
        const_group = [self.mod_group[m] for m in ex.mod.tolist()]
        # An enumeration (constructors without arguments, no parameters) is the same as any other
        # with as many constructors; that says nothing about the two notions.
        fields_of = lambda c: int(ex.extra.get(c, "ctor:0:0:1").split(":")[3])
        for i in np.flatnonzero(facing).tolist():
            if ex.kind[i] == "I" and ex.extra.get(i, "").startswith("ind:0:0:") and \
                    all(fields_of(c) == 0 for c in ex.value_uses(i).tolist()):
                facing[i] = False
        classes = defaultdict(list)
        for i in np.flatnonzero(facing).tolist():
            classes[int(h[i])].append(i)
        # One row per set of nodes: the fields of twin structures would repeat it.
        by_nodes = {}
        for members in classes.values():
            nodes_ = tuple(sorted({int(nd.of_const[i]) for i in members}))
            if len(nodes_) > 1 and (nodes_ not in by_nodes or len(members) > len(by_nodes[nodes_])):
                by_nodes[nodes_] = members
        rows = []
        pair_lines, pair_count = Counter(), Counter()
        listing = ["class\tname\tkind\twhere\tline\tlines\tgroup\n"]
        stats = Counter()
        order = sorted(by_nodes.items(), key=lambda kv: -(sum(int(nd.lines[v]) for v in kv[0]) -
                                                           max(int(nd.lines[v]) for v in kv[0])))
        for k, (nodes_, members) in enumerate(order):
            groups_ = sorted({self.node_group[v] for v in nodes_})
            kind = ex.kind[members[0]]
            lines = [int(nd.lines[v]) for v in nodes_]
            spare = sum(lines) - max(lines)
            stats["classes"] += 1; stats["members"] += len(nodes_); stats["spare lines"] += spare
            if kind == "T":
                stats["theorem classes"] += 1; stats["theorem spare lines"] += spare
            if len(groups_) > 1:
                stats["cross-library classes"] += 1; stats["cross-library spare lines"] += spare
                for a in groups_:
                    for b in groups_:
                        if a < b:
                            pair_count[(a, b)] += 1; pair_lines[(a, b)] += spare
            for v in nodes_:
                c = next(i for i in members if int(nd.of_const[i]) == v)
                listing.append(f"{k}\t{display(ex.name[c])}\t{ex.kind[c]}\t{self.where(v)}\t{int(nd.line0[v])}\t"
                               f"{int(nd.lines[v])}\t{self.node_group[v]}\n")
            rows.append((spare, len(groups_) > 1, members, nodes_))
        self.write("twins.tsv", "".join(listing))
        self.emit("## 7. Repeated structure\n\n"
                  "Every class in this section is a candidate for reuse, found by comparing hashes. Equal hashes "
                  "and a renaming do not prove that two declarations say the same thing or that one proof serves "
                  "both, even when no two hashes collide: to merge a class someone has to read its members, check "
                  "the hypotheses and write the shared statement and proof.\n\n"
                  "### 7.1 Twins: the same shape up to renaming, all the way down\n\n"
                  "Two declarations are *twins* when their statements have the same shape and use twins at the "
                  "same places, all the way down to constants outside the project; for definitions the bodies must "
                  "agree in the same way, for theorems only the statements. A twin class with a theorem in it is "
                  "a candidate for one statement that is proved more than once, and a class of definitions is a "
                  "candidate for one notion that is defined more than once. Instances, projections and "
                  "enumerations are left out. `Spare lines` are the declaration "
                  "lines beyond the largest member: what a merge could save at most if the class really is one "
                  f"declaration. There are {fmt(stats['classes'])} twin classes with {fmt(stats['members'])} "
                  f"declarations and {fmt(stats['spare lines'])} spare lines; {fmt(stats['theorem classes'])} are "
                  f"classes of theorems ({fmt(stats['theorem spare lines'])} spare lines), and "
                  f"{fmt(stats['cross-library classes'])} span two libraries "
                  f"({fmt(stats['cross-library spare lines'])} spare lines). The full list is `twins.tsv`.\n\n")
        if pair_count:
            self.emit("Twin classes between libraries:\n\n")
            self.emit(md_table(["Libraries", "Classes", "Spare lines"],
                               [[f"{a} and {b}", fmt(pair_count[(a, b)]), fmt(pair_lines[(a, b)])]
                                for (a, b) in sorted(pair_count, key=lambda p: -pair_lines[p])[:20]],
                               ["l", "r", "r"]))
        for title, want_cross in (("The largest twin classes across libraries", True),
                                  ("The largest twin classes inside one library", False)):
            self.emit(f"{title}:\n\n")
            table = []
            for spare, cross, members, nodes_ in rows:
                if cross != want_cross:
                    continue
                a = nodes_[0]
                b = next((v for v in nodes_[1:] if self.node_group[v] != self.node_group[a]), nodes_[1])
                member = lambda v: display(ex.name[next(i for i in members if int(nd.of_const[i]) == v)])
                table.append([f"`{member(a)}`", self.where(a), f"`{member(b)}`", self.where(b),
                              {"T": "theorem", "D": "def", "I": "type", "O": "opaque"}[ex.kind[members[0]]],
                              len(nodes_), fmt(spare)])
                if len(table) >= self.args.top:
                    break
            self.emit(md_table(["One member", "Where", "Another", "Where", "Kind", "Members", "Spare lines"], table,
                               ["l", "l", "l", "l", "l", "r", "r"]))

    def families(self):
        ex, nd = self.ex, self.nodes
        shape = self.shapes()
        facing = [i for i in range(ex.n) if ex.line0[i] > 0 and "x" not in ex.flags[i] and ex.kind[i] == "T"]
        clones, shapes = defaultdict(list), defaultdict(list)
        for i in facing:
            if len(ex.type_uses(i)):
                shapes[shape[i]].append(i)
            if ex.vsize[i] >= 40 and ex.v_a[i] != 0:
                clones[(int(ex.t_n[i]), int(ex.tsize[i]), int(ex.text[i]), len(ex.type_uses(i)), int(ex.v_a[i]),
                        int(ex.vsize[i]), int(ex.vext[i]), len(ex.value_uses(i)), int(ex.vlit[i]))].append(i)
        self.emit("### 7.2 Clones: the same statement shape with the same proof shape\n\n"
                  "Theorems whose statements agree up to a renaming of project constants and the values of "
                  "numerals, and whose proof terms have the same shape hash, size, counts and numerals, so that "
                  "they agree up to a renaming of project constants unless hashes collide. "
                  "They are candidates for one general theorem, or for one tactic or command "
                  "that produces the instances; whether the common statement is provable in general is for a "
                  "reader to judge. Classes whose members "
                  "are twins are counted in 7.1 and left out here. `Spare lines` as above.\n\n")
        rows, listing = [], ["class\tname\twhere\tline\tlines\n"]
        total_spare = total_classes = total_members = 0
        for members in clones.values():
            nodes_ = sorted({int(nd.of_const[i]) for i in members})
            if len(nodes_) < 2 or len({int(self.hash[i]) for i in members}) == 1:
                continue
            lines = [int(nd.lines[v]) for v in nodes_]
            spare = sum(lines) - max(lines)
            total_spare += spare; total_classes += 1; total_members += len(nodes_)
            rows.append((spare, members, nodes_))
        rows.sort(key=lambda r: -r[0])
        for k, (spare, members, nodes_) in enumerate(rows):
            for i in members:
                listing.append(f"{k}\t{display(ex.name[i])}\t{self.where(int(nd.of_const[i]))}\t"
                               f"{int(ex.line0[i])}\t{int(nd.lines[int(nd.of_const[i])])}\n")
        self.write("clones.tsv", "".join(listing))
        self.emit(f"There are {fmt(total_classes)} clone classes with {fmt(total_members)} theorems and "
                  f"{fmt(total_spare)} spare lines. The largest (`clones.tsv` has all):\n\n")
        table = []
        for spare, members, nodes_ in rows[:self.args.top]:
            mods = {int(ex.mod[i]) for i in members}
            table.append([f"`{display(ex.name[members[0]])}`", self.where(int(nd.of_const[members[0]])),
                          f"`{display(ex.name[members[-1]])}`", len(nodes_), len(mods), fmt(spare)])
        self.emit(md_table(["One member", "Where", "Another", "Members", "Files", "Spare lines"], table,
                           ["l", "l", "l", "r", "r", "r"]))
        self.emit("### 7.3 Families: the same statement shape with different proofs\n\n"
                  "Theorems whose statements agree up to renaming and numerals and are about objects of the same "
                  "shape, whatever their proofs. A family with many members is a candidate for a statement schema "
                  "that is instantiated by hand or by a generator. `Proof shapes` counts the different pairs of "
                  "proof shape hash and proof size among the members. One proof shape makes the family a "
                  "candidate for one general theorem. It does not show that one proof serves all members: the "
                  "renamed constants can differ in what they satisfy, so a general statement needs its hypotheses "
                  "checked and its proof written. Only families with at least six "
                  "members whose statements mention a project constant are counted.\n\n")
        fam = []
        for members in shapes.values():
            nodes_ = sorted({int(nd.of_const[i]) for i in members})
            if len(nodes_) < 6:
                continue
            lines = sum(int(nd.lines[v]) for v in nodes_)
            proofs = len({(int(ex.v_a[i]), int(ex.vsize[i])) for i in members})
            fam.append((lines, members, nodes_, proofs))
        fam.sort(key=lambda r: -r[0])
        table, listing = [], ["family\tname\twhere\tline\tlines\n"]
        for k, (lines, members, nodes_, proofs) in enumerate(fam):
            if k < self.args.top:
                mods = {int(ex.mod[i]) for i in members}
                sec, _ = self.module_seconds(mods)
                table.append([f"`{display(ex.name[members[0]])}`", self.where(int(nd.of_const[members[0]])),
                              len(nodes_), len(mods), proofs, fmt(lines), f"{sec / 60:.0f}"])
            for i in members:
                listing.append(f"{k}\t{display(ex.name[i])}\t{self.where(int(nd.of_const[i]))}\t"
                               f"{int(ex.line0[i])}\t{int(nd.lines[int(nd.of_const[i])])}\n")
        self.write("families.tsv", "".join(listing))
        one = [r for r in fam if r[3] == 1]
        self.emit(f"There are {fmt(len(fam))} such families with {fmt(sum(len(r[2]) for r in fam))} theorems and "
                  f"{fmt(sum(r[0] for r in fam))} declaration lines; in {fmt(len(one))} of them "
                  f"({fmt(sum(len(r[2]) for r in one))} theorems, {fmt(sum(r[0] for r in one))} lines) every member "
                  "has the same proof shape, which makes them the first candidates. The largest by lines (`Build "
                  "min` is the recorded time of the modules that hold the members):\n\n")
        self.emit(md_table(["One member", "Where", "Members", "Files", "Proof shapes", "Lines", "Build min"], table,
                           ["l", "l", "r", "r", "r", "r", "r"]))

    def similar_modules(self):
        ex, nd = self.ex, self.nodes
        shape = self.shapes()
        labels = defaultdict(Counter)                # module -> label -> count
        sizes = Counter()
        for i in range(ex.n):
            if ex.line0[i] > 0 and "x" not in ex.flags[i] and ex.kind[i] in "TD":
                m = int(ex.mod[i])
                labels[m][shape[i]] += 1
                sizes[m] += 1
        index = defaultdict(list)
        for m, counter in labels.items():
            if sizes[m] >= 8:
                for label, count in counter.items():
                    index[label].append((m, count))
        candidates = set()
        for label, where in index.items():
            if 2 <= len(where) <= 30:
                for a in range(len(where)):
                    for b in range(a + 1, len(where)):
                        m1, m2 = where[a][0], where[b][0]
                        candidates.add((m1, m2) if m1 < m2 else (m2, m1))
        pairs = []
        for a, b in candidates:
            common = sum((labels[a] & labels[b]).values())
            sim = common / (sizes[a] + sizes[b] - common)
            if sim >= 0.35 and common >= 6:
                pairs.append((sim, common, a, b))
        pairs.sort(reverse=True)
        self.emit("### 7.4 Similar modules\n\n"
                  "Each theorem and definition gets a label: its statement shape (project constants and numerals "
                  "abstracted) together with the shapes of the project constants it mentions. The similarity of "
                  "two modules is the weighted Jaccard index of their label multisets: labels in common, counted "
                  "with multiplicity, over labels in either. Two modules are compared when they share a label that "
                  "occurs in at most 30 modules; modules with fewer than eight labelled declarations are skipped. "
                  "1.00 means that the two modules have the same labels with the same counts, which makes them "
                  "candidates for two instances of one template.\n\n")
        listing = ["similarity\tcommon\tmodule_a\tsize_a\tlines_a\tmodule_b\tsize_b\tlines_b\tgroups\n"]
        for sim, common, a, b in pairs:
            listing.append(f"{sim:.3f}\t{common}\t{ex.mod_name[a]}\t{sizes[a]}\t{int(self.mod_lines[a])}\t"
                           f"{ex.mod_name[b]}\t{sizes[b]}\t{int(self.mod_lines[b])}\t"
                           f"{self.mod_group[a]}|{self.mod_group[b]}\n")
        self.write("similar-modules.tsv", "".join(listing))
        cross = [p for p in pairs if self.mod_group[p[2]] != self.mod_group[p[3]]]
        within = [p for p in pairs if self.mod_group[p[2]] == self.mod_group[p[3]]]
        self.emit(f"{fmt(len(pairs))} pairs of modules have similarity at least 0.35 with at least six labels in "
                  f"common: {fmt(len(cross))} across libraries and {fmt(len(within))} inside one "
                  "(`similar-modules.tsv`).\n\n")
        if cross:
            self.emit("Across libraries:\n\n")
            table = [[f"{sim:.2f}", common, f"`{ex.mod_name[a]}`", f"{sizes[a]} / {fmt(self.mod_lines[a])}",
                      f"`{ex.mod_name[b]}`", f"{sizes[b]} / {fmt(self.mod_lines[b])}"]
                     for sim, common, a, b in sorted(cross, key=lambda p: -p[1])[:self.args.top]]
            self.emit(md_table(["Similarity", "Common", "Module", "Declarations / lines", "Module",
                                "Declarations / lines"], table, ["r", "r", "l", "r", "l", "r"]))
        # Groups of mutually similar modules: connected components at similarity >= 0.6.
        parent = {}

        def find(x):
            while parent.setdefault(x, x) != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for sim, common, a, b in pairs:
            if sim >= 0.6:
                parent[find(a)] = find(b)
        comps = defaultdict(list)
        for x in list(parent):
            comps[find(x)].append(x)
        groups_ = sorted(comps.values(), key=lambda c: -(sum(int(self.mod_lines[m]) for m in c) -
                                                         max(int(self.mod_lines[m]) for m in c)))
        spare = sum(sum(int(self.mod_lines[m]) for m in c) - max(int(self.mod_lines[m]) for m in c) for c in groups_)
        self.emit(f"Chaining the pairs with similarity 0.60 or more gives {fmt(len(groups_))} connected groups, "
                  f"{fmt(sum(len(c) for c in groups_))} modules in all, with {fmt(spare)} file lines beyond the "
                  "largest module of each group. Each module of a group is similar to another one; the two ends of "
                  "a long chain need not be similar to each other. The largest by spare lines:\n\n")
        table = []
        for c in groups_[:self.args.top]:
            c.sort()
            sec, _ = self.module_seconds(c)
            total = sum(int(self.mod_lines[m]) for m in c)
            table.append([len(c), fmt(total), fmt(total - max(int(self.mod_lines[m]) for m in c)), f"{sec / 60:.1f}",
                          ", ".join(sorted({self.mod_group[m] for m in c})),
                          f"`{ex.mod_name[c[0]]}`, `{ex.mod_name[c[-1]]}`"])
        self.emit(md_table(["Modules", "File lines", "Spare", "Build min", "Libraries", "First and last"], table,
                           ["r", "r", "r", "r", "l", "l"]))
        # Parallel folders: modules whose names differ in one component, compared directly.
        by_pattern = defaultdict(list)
        for m in labels:
            if sizes[m] >= 2 and ex.mod_scope[m]:
                parts = ex.mod_name[m].split(".")
                for k in range(1, len(parts)):
                    by_pattern[(tuple(parts[:k]), tuple(parts[k + 1:]))].append((parts[k], m))
        roll = defaultdict(lambda: [set(), 0, 0, 0, set()])
        union = {}

        def root(x):
            while union.setdefault(x, x) != x:
                union[x] = union[union[x]]
                x = union[x]
            return x

        for (prefix, suffix), members in by_pattern.items():
            if len(members) < 2:
                continue
            link = {m: m for _, m in members}

            def top(x):
                while link[x] != x:
                    link[x] = link[link[x]]
                    x = link[x]
                return x

            # Every pair in a small group; in a large one every member against the first of each
            # class found so far, which is enough to recover classes of mutual copies.
            firsts = []
            for a in range(len(members)):
                ma = members[a][1]
                others = [members[b][1] for b in range(a)] if len(members) <= 60 else firsts
                matched = False
                for mb in others:
                    common = sum((labels[ma] & labels[mb]).values())
                    if common >= 0.8 * (sizes[ma] + sizes[mb] - common):
                        link[top(ma)] = top(mb); union[root(ma)] = root(mb); matched = True
                        if len(members) > 60:
                            break
                if not matched:
                    firsts.append(ma)
            comps = defaultdict(list)
            for value, m in members:
                comps[top(m)].append((value, m))
            for comp in comps.values():
                if len(comp) >= 2:
                    row = roll[prefix]
                    lines = [int(self.mod_lines[m]) for _, m in comp]
                    row[0] |= {value for value, _ in comp}
                    row[1] += 1; row[2] += len(comp); row[3] += sum(lines) - max(lines)
                    row[4] |= {m for _, m in comp}
        ranked = sorted(roll.items(), key=lambda kv: -kv[1][3])
        self.emit("### Parallel folders and files\n\n"
                  "Modules whose names differ in exactly one component (`...Lower.X` and `...Upper.X`, or "
                  "`...Rows0` and `...Rows1`) are compared directly, whatever the frequency of their labels (all "
                  "pairs when at most 60 names differ in that component, otherwise each against one member of "
                  "every class found so far). Under "
                  "each prefix the table counts the groups of such modules with similarity at least 0.80, the "
                  "modules in them, and the file lines beyond the largest module of each group: what one "
                  "parameterized development, or one command that generates the instances, could replace if the "
                  "modules of a group turn out to be instances of one template.\n\n")
        table = []
        for prefix, (values, groups_n, modules_n, spare_lines, mods) in ranked[:self.args.top]:
            shown = sorted(values)
            sec, _ = self.module_seconds(mods)
            table.append([f"`{'.'.join(prefix)}`", ", ".join(shown[:4]) + (f" ... ({len(shown)})" if len(shown) > 4 else ""),
                          fmt(groups_n), fmt(modules_n), fmt(spare_lines), f"{sec / 60:.0f}"])
        classes = defaultdict(list)
        for m in list(union):
            classes[root(m)].append(int(self.mod_lines[m]))
        total = sum(sum(v) - max(v) for v in classes.values())
        self.emit(f"In all, {fmt(len(roll))} prefixes have such groups. A module can be in a group under two "
                  f"prefixes, so the rows overlap; counted once, the modules of all groups have {fmt(total)} file "
                  "lines beyond the largest module of each connected set.\n\n")
        self.emit(md_table(["Under", "Components that vary", "Groups", "Modules", "Spare file lines", "Build min"],
                           table, ["l", "l", "r", "r", "r", "r"]))
        listing = ["prefix\tvalues\tgroups\tmodules\tspare_lines\n"]
        for prefix, (values, groups_n, modules_n, spare_lines, _) in ranked:
            listing.append(f"{'.'.join(prefix)}\t{' '.join(sorted(values))}\t{groups_n}\t{modules_n}\t{spare_lines}\n")
        self.write("parallel-folders.tsv", "".join(listing))

    def premises(self):
        """Which results from outside the project two modules both rely on in their proofs."""
        ex, nd = self.ex, self.nodes
        if ex.xv is None:
            return
        n = nd.n
        # Citations of a node: the out-of-scope constants in the values of its constants.
        src = np.repeat(nd.of_const.astype(np.int64), np.diff(ex.xv_off))
        nx = len(ex.ext_name)
        key = np.unique(src * nx + ex.xv.astype(np.int64))
        cite_node, cite_ext = key // nx, key % nx
        df = np.bincount(cite_ext, minlength=nx)
        # Constants that tactics leave in proof terms say how a proof was found, not what it uses.
        plumbing = ("Lean.", "Qq.", "Aesop.", "Mathlib.Tactic.", "Mathlib.Meta.", "Batteries.Tactic.", "Linarith.",
                    "Nat.Linear.", "Int.Linear.", "Std.Tactic.", "Mathlib.Linter.", "Lean")
        mathematical = np.array([not name.startswith(plumbing) for name in ex.ext_name], bool)
        rare = (df >= 2) & (df <= self.args.rare) & mathematical
        weight = np.zeros(nx)
        weight[rare] = np.log(n / df[rare])
        keep = rare[cite_ext]
        cite_node, cite_ext = cite_node[keep], cite_ext[keep]
        mod_of = nd.mod[cite_node].astype(np.int64)
        mkey = np.unique(mod_of * nx + cite_ext)
        m_mod, m_ext = (mkey // nx).tolist(), (mkey % nx).tolist()
        profile = defaultdict(set)
        by_ext = defaultdict(list)
        for m, e in zip(m_mod, m_ext):
            if m != ex.floating_module:
                profile[m].add(e)
                by_ext[e].append(m)
        total = {m: float(weight[list(es)].sum()) for m, es in profile.items()}
        candidates = set()
        for e, mods in by_ext.items():
            if 2 <= len(mods) <= 40:
                for a in range(len(mods)):
                    for b in range(a + 1, len(mods)):
                        if self.mod_group[mods[a]] != self.mod_group[mods[b]]:
                            candidates.add((mods[a], mods[b]))
        pairs = []
        for a, b in candidates:
            common = profile[a] & profile[b]
            if len(common) >= 10:
                w = float(weight[list(common)].sum())
                sim = w / (total[a] + total[b] - w) if total[a] + total[b] > w else 0.0
                if sim >= 0.15:
                    pairs.append((sim, len(common), a, b))
        pairs.sort(key=lambda r: -r[0] * r[1])
        self.emit("### 7.5 Modules of different libraries that rely on the same outside results\n\n"
                  "Statement shapes only match when two developments are written alike. A softer signal is what "
                  f"the proofs cite. A *rare* citation is a constant from outside the project (Mathlib, the core "
                  f"library) that occurs in the proof terms of at most {self.args.rare} nodes and at least two and "
                  "is not part of Lean's elaborator or of the proof terms that tactics such as `grind`, `omega`, "
                  f"`ring` or `linarith` build; {fmt(int(rare.sum()))} of the {fmt(int((df > 0).sum()))} cited "
                  "outside constants are rare. "
                  "The similarity of two modules is the Jaccard index of their sets of rare citations, each "
                  "weighted by log(nodes / nodes that cite it). Two modules of different libraries that share "
                  "many rare citations prove things with the same tools: a candidate for one shared lemma or "
                  "module. Two modules are compared when they share a rare citation that at most 40 modules "
                  "have. The table lists pairs with at least ten shared rare citations and similarity at least "
                  "0.15, by similarity times count (`shared-citations.tsv` has all).\n\n")
        listing = ["similarity\tshared\tmodule_a\tgroup_a\tmodule_b\tgroup_b\texamples\n"]
        table = []
        for k, (sim, shared, a, b) in enumerate(pairs):
            common = sorted(profile[a] & profile[b], key=lambda e: -weight[e])
            examples = ", ".join(ex.ext_name[e] for e in common[:4])
            listing.append(f"{sim:.3f}\t{shared}\t{ex.mod_name[a]}\t{self.mod_group[a]}\t{ex.mod_name[b]}\t"
                           f"{self.mod_group[b]}\t{examples}\n")
            if k < self.args.top:
                table.append([f"{sim:.2f}", shared, f"`{ex.mod_name[a]}`", f"`{ex.mod_name[b]}`",
                              ", ".join(f"`{ex.ext_name[e]}`" for e in common[:3])])
        self.write("shared-citations.tsv", "".join(listing))
        self.emit(md_table(["Similarity", "Shared", "Module", "Module", "Rarest shared citations"], table,
                           ["r", "r", "l", "l", "l"]))
        # Library by library: the rare citations two libraries share.
        lib_sets = defaultdict(set)
        for m, es in profile.items():
            lib_sets[self.mod_group[m]] |= es
        labels = [g for g in self.groups.labels if lib_sets[g]]
        self.emit("Rare citations per library, and for each pair of libraries the number they share (a rare "
                  "citation that two libraries share is a piece of outside mathematics that both needed):\n\n")
        rows = [[a, fmt(len(lib_sets[a]))] + [("" if a == b else fmt(len(lib_sets[a] & lib_sets[b]))) for b in labels]
                for a in labels]
        self.emit(md_table(["Library", "Rare citations"] + labels, rows, ["l", "r"] + ["r"] * len(labels)))

    # -- 7. statements of the main theorems ------------------------------------------------------------

    def statements(self):
        ex, nd = self.ex, self.nodes
        skeleton = {}
        path = os.path.join(self.args.export, "skeletons.tsv")
        if os.path.isfile(path):
            for name, _, text in (r[:3] for r in read_table(path, 3)[1:]):
                skeleton[name] = text
        # An export made with another roots file has no skeleton for the roots it did not know.
        bare = [r[0] for r in self.roots if r[0] not in skeleton]
        if bare:
            log(f"the export has no skeleton for {len(bare)} roots: {', '.join(bare)}")
        # What a statement talks about, as classes of twins.
        vocab = {name: {int(self.hash[int(nd.primary[v])]) for v in np.flatnonzero(cone).tolist()}
                 for name, cone in self.vocabulary().items()}
        self.emit("## 8. Statements of the main theorems, compared\n\n"
                  "The *vocabulary* of a theorem is what its statement talks about: the project definitions "
                  "reached from the statement through statements and bodies of definitions (never through proofs), "
                  "with twins identified. If the vocabulary of `B` is contained in that of `A`, then `A` speaks "
                  "about everything `B` speaks about, which makes it a candidate source for `B`. This is a "
                  "heuristic: it is neither necessary nor sufficient for one statement to follow from the other. "
                  "`Contained` is the share of the smaller vocabulary that lies in the larger "
                  "one, `Jaccard` the common part over the union. `Linked` says whether one of the two already "
                  "uses the other. The pairs that are not linked and have a high containment are the ones to "
                  "read: whether one implies the other is for a reader to decide from the skeletons in "
                  "`skeletons.md`. Pairs with containment at least 0.5 are listed.\n\n")
        if bare:
            self.emit(f"The export has no skeleton for {len(bare)} of the {len(self.roots)} rows of the roots file "
                      f"({', '.join(f'`{name}`' for name in bare)}): it was made with another roots file. Their "
                      "binders and atoms are missing below. `run.sh` exports the skeletons of the roots file it is "
                      "given.\n\n")
        rows = []
        names = [r[0] for r in self.roots]
        node_of = {r[0]: r[4] for r in self.roots}
        cone = self.cone
        for a_ in range(len(names)):
            for b_ in range(a_ + 1, len(names)):
                x, y = names[a_], names[b_]
                va, vb = vocab[x], vocab[y]
                if len(va) < 3 or len(vb) < 3:
                    continue
                common = len(va & vb)
                contained = common / min(len(va), len(vb))
                if contained >= 0.5:
                    linked = "yes" if cone[x][node_of[y]] or cone[y][node_of[x]] else "no"
                    rows.append((linked == "yes", -contained, -common, x, y, len(va), len(vb), common, linked))
        rows.sort()
        self.emit(md_table(["Theorem", "Vocabulary", "Theorem", "Vocabulary", "Common", "Contained", "Jaccard",
                            "Linked"],
                           [[f"`{x}`", la, f"`{y}`", lb, c, f"{-cont:.2f}", f"{c / (la + lb - c):.2f}", linked]
                            for _, cont, _, x, y, la, lb, c, linked in rows],
                           ["l", "r", "l", "r", "r", "r", "r", "l"]))
        # For the unlinked pairs with the highest containment: the quantifiers in front of each
        # statement and the atoms the two skeletons share, with twins identified.
        def atoms(name):
            found = Counter()
            for atom in re.findall(r"⟪([^⟫]+)⟫|⟦([^:⟧]+):=", skeleton.get(name, "")):
                atom = atom[0] or atom[1]
                found[int(self.hash[ex.index[atom]]) if atom in ex.index else atom] += 1
            return found

        first = {}
        for i, key in enumerate(self.hash.tolist()):
            first.setdefault(key, i)

        def label(key):
            return key if isinstance(key, str) else display(ex.name[first[key]]).split(".")[-1]

        def prefix(name):
            text, out = skeleton.get(name, ""), []
            while True:
                opened = re.match(r"⟦[^:⟧]+:= ", text)
                step = re.match(r"(∀\[[^\]]*\]|∃\[[^\]]*\]) ", text)
                if opened:
                    text = text[opened.end():]
                elif step:
                    out.append(step.group(1)); text = text[step.end():]
                elif text.startswith("("):
                    depth = 0
                    for k, char in enumerate(text):
                        depth += (char == "(") - (char == ")")
                        if depth == 0:
                            break
                    if not text[k + 1:].startswith(" → "):
                        break
                    out.append("hyp"); text = text[k + 4:]
                else:
                    break
            runs = []
            for token in out:
                if runs and runs[-1][0] == token:
                    runs[-1][1] += 1
                else:
                    runs.append([token, 1])
            return " ".join(token if count == 1 else f"{token}×{count}" for token, count in runs) or "(none)"

        chosen = [r for r in rows if r[8] == "no" and -r[1] >= 0.8][:12]
        if chosen and skeleton:
            self.emit("For the unlinked pairs with containment at least 0.8, the binders in front of each statement "
                      "(`∀[T]` a variable of a type with head `T`, `hyp` a binder that the rest of the statement "
                      "does not mention, which is a hypothesis in most statements, `∃[T]` a witness) and the atoms "
                      "of the two skeletons, twins counted as equal:\n\n")
            for _, _, _, x, y, *_ in chosen:
                ax, ay = atoms(x), atoms(y)
                both = sum((ax & ay).values())
                only = lambda a, b: ", ".join(f"`{label(k)}`" + (f"×{v}" if v > 1 else "")
                                              for k, v in sorted((a - b).items(), key=lambda kv: -kv[1])[:8]) or "none"
                self.emit(f"- `{x}` has `{prefix(x)}`; `{y}` has `{prefix(y)}`. Atoms in common: {both}. "
                          f"Only in the first: {only(ax, ay)}. Only in the second: {only(ay, ax)}.\n")
            self.emit("\n")
        text = ["# Logical skeletons of the root theorems\n\n",
                "Written by `Export.lean`: `∀[T]` is a binder that the rest of the statement mentions, with the "
                "head of its type; `(A) → B` a binder that `B` does not mention, a hypothesis in most "
                "statements; `⟪c⟫` an atom with head constant `c`; and `⟦d:= ...⟧` a project definition `d` "
                "unfolded in place.\n\n"]
        for name, level, role, c, node in self.roots:
            text.append(f"## `{name}` (level {level}, {role})\n\n{self.where(node)}\n\n```\n"
                        f"{skeleton.get(name, '(no skeleton)')}\n```\n\n")
        self.write("skeletons.md", "".join(text))

    # -- 8. units for a reader ---------------------------------------------------------------------------

    def units(self):
        ex, nd = self.ex, self.nodes
        n = nd.n
        self.emit("## 9. Units and key statements for a reader\n\n"
                  "For one main theorem, the dominator tree of its own cone cuts the proof into nested pieces: "
                  "the piece of a declaration `d` is what `d` dominates. Two facts make the pieces usable as "
                  "units of exposition, and the tool checks both on every edge. First, the only declaration of a "
                  "piece that anything outside the piece uses is `d` itself, so a reader of the rest needs one "
                  "statement per piece. Second, the pieces of the children of one declaration use each other "
                  "without cycles, so there is a reading order in which every piece is contiguous and each "
                  "declaration comes after everything it uses.\n\n"
                  f"A piece becomes a unit when it has at most {self.args.unit_max:,} lines or no child piece "
                  f"with at least {self.args.unit_min:,}; larger pieces are split into their large child pieces, "
                  "and the small ones between them are collected, in order, into support units that are closed "
                  f"once they pass {self.args.unit_max:,} lines. So most units stay below that size, but a piece "
                  "with many small children and no large one stays whole, and a single small piece can carry a "
                  "support unit over the limit. The *statements at scale M* are the heads of the pieces with at "
                  "least `M` declaration lines: the outline a reader follows. `Used across units` counts the "
                  "declarations that a unit other than their own uses; `Checked edges` the uses between different "
                  "units, each of which points to an earlier unit and to the head of a piece. The ordered unit "
                  "lists and outlines are in `units-*.md`.\n\n")
        rows = []
        for name, level, _, c, node in self.main:
            alive = self.reach_of[name]
            rows.append([level, f"`{name}`", fmt((alive & (nd.lines > 0)).sum()), fmt(nd.lines[alive].sum())] +
                        self.cut_units(name, node, alive))
            log(f"units for {name} done")
        self.emit(md_table(["Level", "Main theorem", "Declarations", "Lines", "Units",
                            f"Statements at scale {self.args.unit_min:,}", "1,000", "3,000", "Used across units",
                            "Checked edges"], rows, ["r", "l", "r", "r", "r", "r", "r", "r", "r", "r"]))

    def cut_units(self, name, root, alive):
        nd = self.nodes
        n = nd.n
        idom, depth = dominators(n, nd.off, nd.adj, nd.roff, nd.radj, [root], alive)
        ret = retained(n, idom, nd.lines)
        children = defaultdict(list)
        ids = np.flatnonzero(alive).tolist()
        for v in ids:
            if v != root:
                children[int(idom[v])].append(v)
        # Entry and exit times, to find the child of `p` above a node.
        tin, tout = {}, {}
        clock, stack = 0, [(root, 0)]
        tin[root] = 0
        while stack:
            v, k = stack[-1]
            kids = children.get(v, ())
            if k < len(kids):
                stack[-1] = (v, k + 1)
                clock += 1
                tin[kids[k]] = clock
                stack.append((kids[k], 0))
            else:
                tout[v] = clock
                stack.pop()
        child_tin = {p: [tin[c] for c in kids] for p, kids in children.items()}
        # Uses between the pieces of siblings: `a -> b` with `idom b = p` and `a` below the child `c`.
        needs = defaultdict(set)
        off, adj = nd.off.tolist(), nd.adj.tolist()
        idom_l = idom.tolist()
        for a in ids:
            ta = tin[a]
            for p_ in range(off[a], off[a + 1]):
                b = adj[p_]
                p = idom_l[b]
                if p == a:
                    continue
                kids = children[p]
                c = kids[bisect.bisect_right(child_tin[p], ta) - 1]
                assert tin[c] <= ta <= tout[c] and c != b, "an edge enters a piece below its head"
                needs[c].add(b)
        # Order the children of every node: what a piece uses comes first; ties follow the source.
        ordered = {}
        for p, kids in children.items():
            pending = {c: len(needs[c]) for c in kids}
            users = defaultdict(list)
            for c in kids:
                for b in needs[c]:
                    users[b].append(c)
            heap = [c for c in kids if pending[c] == 0]
            heapq.heapify(heap)
            out = []
            while heap:
                c = heapq.heappop(heap)
                out.append(c)
                for u in users[c]:
                    pending[u] -= 1
                    if pending[u] == 0:
                        heapq.heappush(heap, u)
            assert len(out) == len(kids), "sibling pieces use each other in a cycle"
            ordered[p] = out
        umin, umax = self.args.unit_min, self.args.unit_max
        units = []                                   # (title node, kind, heads of the member pieces)
        unit_of = {}

        def piece(v):
            out, stack = [], [v]
            while stack:
                x = stack.pop()
                out.append(x)
                stack.extend(children.get(x, ()))
            return out

        def walk(v):
            stack = [("open", v)]
            while stack:
                step = stack.pop()
                if step[0] == "support":
                    units.append((step[1][0], "support", list(step[1])))
                elif step[0] == "head":
                    units.append((step[1], "head", [step[1]] + list(step[2])))
                else:
                    x = step[1]
                    kids = ordered.get(x, [])
                    if ret[x] <= umax or not any(ret[c] >= umin for c in kids):
                        units.append((x, "piece", [x]))
                        continue
                    plan, run, run_lines = [], [], 0
                    for c in kids:
                        if ret[c] >= umin:
                            if run:
                                plan.append(("support", tuple(run))); run, run_lines = [], 0
                            plan.append(("open", c))
                        else:
                            if run and run_lines + ret[c] > umax:
                                plan.append(("support", tuple(run))); run, run_lines = [], 0
                            run.append(c); run_lines += int(ret[c])
                    if run and run_lines + int(nd.lines[x]) > umax:
                        plan.append(("support", tuple(run))); run = []
                    plan.append(("head", x, tuple(run)))
                    stack.extend(reversed(plan))

        walk(root)
        for k, (title, kind, heads) in enumerate(units):
            for h in heads:
                if kind == "head" and h == title:
                    unit_of[h] = k
                else:
                    for x in piece(h):
                        unit_of[x] = k
        assert len(unit_of) == len(ids), "the units do not cover the cone"
        # Check: every use between units goes to an earlier unit and lands on a key statement.
        keys, checked = set(), 0
        unit_uses = defaultdict(set)
        head_set = [set(h for h in heads) for _, _, heads in units]
        for a in ids:
            ua = unit_of[a]
            for p_ in range(off[a], off[a + 1]):
                b = adj[p_]
                ub = unit_of[b]
                if ua != ub:
                    assert ub < ua, f"unit order violated: {self.name(a)} uses {self.name(b)}"
                    assert b in head_set[ub], f"{self.name(b)} is used from outside its unit but is not a head"
                    keys.add(b); checked += 1
                    unit_uses[ua].add(ub)
        unit_lines = [0] * len(units)
        unit_nodes = [0] * len(units)
        for x, k in unit_of.items():
            unit_lines[k] += int(nd.lines[x]); unit_nodes[k] += int(nd.lines[x] > 0)
        # The reading order: the pieces of the children in order, then the declaration itself.
        linear, stack = [], [(root, 0)]
        while stack:
            v, k = stack[-1]
            kids = ordered.get(v, ())
            if k < len(kids):
                stack[-1] = (v, k + 1)
                stack.append((kids[k], 0))
            else:
                linear.append(v)
                stack.pop()
        position = {v: k for k, v in enumerate(linear)}
        assert len(linear) == len(ids), "the reading order does not cover the cone"
        for a in ids:
            pa = position[a]
            for p_ in range(off[a], off[a + 1]):
                assert position[adj[p_]] < pa, "the reading order puts a declaration before something it uses"
        scale = [sum(1 for v in ids if ret[v] >= m) for m in (umin, 1000, 3000)]
        short = re.sub(r"[^A-Za-z0-9_]+", "-", name)
        text = [f"# Units of `{name}`\n\n",
                f"{len(units)} units in reading order. {len(keys):,} declarations are used across units; every one "
                f"of the {checked:,} uses between units points to an earlier unit and to the head of a piece. "
                f"The outline below lists the {scale[0]:,} statements with at least {umin:,} declaration lines "
                "behind them, in reading order.\n\n## Units\n\n"]
        table = []
        for k, (title, kind, heads) in enumerate(units):
            label = {"piece": "piece", "head": "assembly", "support": "support"}[kind]
            uses = sorted(unit_uses[k])
            table.append([k + 1, label, f"`{self.name(title)}`", self.where(title), fmt(unit_lines[k]), unit_nodes[k],
                          sum(1 for h in heads if h in keys),
                          " ".join(str(u + 1) for u in uses[-12:]) + (" ..." if len(uses) > 12 else "")])
        text.append(md_table(["#", "Type", "Unit (its head or first piece)", "Where", "Lines", "Declarations",
                              "Used from other units", "Uses units"], table, ["r", "l", "l", "l", "r", "r", "r", "l"]))
        text.append(f"## Outline at scale {umin:,}\n\n")
        table = [[k + 1, unit_of[v] + 1, f"`{self.name(v)}`", self.where(v), self.kind(v), fmt(ret[v]),
                  self.statement(v).replace("|", "\\|")]
                 for k, v in enumerate(v for v in linear if ret[v] >= umin)]
        text.append(md_table(["#", "Unit", "Statement", "Where", "Kind", "Lines behind it", "Source"], table,
                             ["r", "r", "l", "l", "l", "r", "l"]))
        self.write(f"units-{short}.md", "".join(text))
        return [fmt(len(units)), fmt(scale[0]), fmt(scale[1]), fmt(scale[2]), fmt(len(keys)), fmt(checked)]

    # -- driver -------------------------------------------------------------------------------------------

    def users(self, names):
        """Print the constants that use each of the given constants, for checking a lead by hand."""
        ex = self.ex
        coff, cadj = csr(ex.n, np.concatenate((np.repeat(np.arange(ex.n, dtype=np.int64), np.diff(ex.tu_off)),
                                               np.repeat(np.arange(ex.n, dtype=np.int64), np.diff(ex.vu_off)))),
                         np.concatenate((ex.tu, ex.vu)).astype(np.int64))
        uoff, uadj = reverse(ex.n, coff, cadj)
        for name in names:
            if name not in ex.index:
                print(f"{name}: not a constant in scope")
                continue
            i = ex.index[name]
            found = uadj[uoff[i]:uoff[i + 1]].tolist()
            print(f"{name}: {len(found)} users")
            for u in found:
                _, shown = self.src.path(ex.mod_name[int(ex.mod[u])])
                where = f"{shown}:{int(ex.line0[u])}" if ex.line0[u] > 0 else shown
                print(f"    {display(ex.name[u])}  ({where})")

    def run(self):
        self.emit("# Declaration graph report\n\n"
                  f"Export: `{self.args.export}`. Roots: `{self.args.roots}`. "
                  f"{fmt(self.ex.n)} constants in scope, {fmt((self.nodes.lines > 0).sum())} source declarations and "
                  f"{fmt((self.nodes.lines == 0).sum())} generated constants on their own (nodes), "
                  f"{fmt(len(self.nodes.adj))} uses between nodes. Main theorems: {len(self.main)}.\n\n")
        self.inventory(); log("inventory done")
        self.routes()
        self.dead(); log("unreached done")
        self.fields(); log("fields done")
        self.fan_in(); log("families under one consumer done")
        self.imports(); log("imports done")
        self.twins()
        self.families(); log("clones and families done")
        self.similar_modules(); log("similar modules done")
        self.premises(); log("shared citations done")
        self.statements(); log("statements done")
        if not self.args.no_units:
            self.units()
        self.write("report.md", "".join(self.report))
        log(f"wrote {os.path.join(self.out, 'report.md')}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--export", required=True, help="directory written by Export.lean")
    parser.add_argument("--roots", required=True, help="roots.tsv: name, level, role (main or library)")
    parser.add_argument("--groups", required=True, help="groups.tsv: module prefix, library label, level")
    parser.add_argument("--src", action="append", default=[], help="source root, optionally DIR=label; repeatable")
    parser.add_argument("--build-log", action="append", help="Lake build log with `Built X (Ns)` lines; repeatable")
    parser.add_argument("--build-log-fallback", action="append",
                        help="older build log, used only for modules without a time in the --build-log files")
    parser.add_argument("--out", required=True, help="output directory")
    parser.add_argument("--top", type=int, default=25, help="rows per table")
    parser.add_argument("--rare", type=int, default=60,
                        help="an outside constant is a rare citation when at most this many nodes cite it")
    parser.add_argument("--unit-min", type=int, default=300)
    parser.add_argument("--unit-max", type=int, default=3000)
    parser.add_argument("--no-units", action="store_true")
    parser.add_argument("--selfcheck", type=int, default=40,
                        help="number of declarations on which the dominator tree is compared with deletion (0: none)")
    parser.add_argument("--users", nargs="+", metavar="NAME",
                        help="only print the constants that use each of these constants, then stop")
    args = parser.parse_args()
    analysis = Analysis(args)
    if args.users:
        analysis.users(args.users)
    else:
        analysis.run()


if __name__ == "__main__":
    main()
