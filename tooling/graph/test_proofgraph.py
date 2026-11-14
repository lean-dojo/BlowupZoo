#!/usr/bin/env python3
"""Small exports with known answers, to test `proofgraph.py`.

    python3 tooling/graph/test_proofgraph.py

The main export has three modules. `A` has a definition and its copy, a structure `S` with a data
field `x` and a clause `h`, two lemmas, a helper, a structure `T` with one clause `k` that the theorem
`T.read` reads by pattern matching (through a matcher and `T.casesOn`, never through the projection),
and a structure `U` whose fields depend on each other. `C` has one lemma. `B` builds an `S` (the
helper is used only for the clause `h`), has two main theorems `main` and `other`, and a theorem
`dead` that no main theorem uses and that is a library row of the roots file; only `dead` uses the
lemma of `C`. `main` reads `x` and never `h`. `other` reuses the matcher of `T.read`, as Lean does
when two declarations match in the same way, without using `T.read`.

`U` is the case of fields that mention each other. Its fields are `v`, `n`, `w`, `q`, `z`, in this
order, and `main` reads the clause `w` and no other field. The statement of `w` names the projection
function of `n`. The type of `n` mentions `v` only by a kernel projection, for which Lean's list of
the constants of a term has the name `U` and not `U.v`. The statement of the clause `z` mentions `q`
by a kernel projection, and nothing reads `z`. So `w`, `n` and `v` are read and `q` and `z` are not.
An analysis that follows only the named form calls `v` unread. A field type with a kernel projection
of its own structure is not known to come out of Lean's `structure` command (see `README.md`); this
export is written by hand, so that the answer of the analysis does not depend on that.

The export is written twice: with the columns of `Export.lean`, and with the single column `projs`
of the exports made before type and value projections were separated. Both must give these answers.

The other checks use variants of this export: roots files that must be refused, a root that is
declared inside another declaration (`NESTED`), a header from another version, a module of an
`Original` library in scope. A last check runs `run.sh` in an empty tree.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import types

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import proofgraph as pg  # noqa: E402

# The header that `Export.lean` writes, and the one it wrote before `projs` was split.
COLUMNS = ["idx", "name", "kind", "flags", "module", "line", "endLine", "typeSize", "valueSize", "typeExt", "valueExt",
           "typeShape", "typeShapeB", "typeShapeN", "valueShape", "nLit", "litBits", "typeUses", "valueUses",
           "typeProjs", "valueProjs", "extra", "typeLitHash", "valueLitHash"]
LEGACY_COLUMNS = [c for c in COLUMNS if c != "valueProjs"]
LEGACY_COLUMNS[LEGACY_COLUMNS.index("typeProjs")] = "projs"

MODULES = [("A", []), ("C", []), ("B", [0, 1])]      # name, imports
# name, kind, flags, module, first line, last line, type shape, value shape, type uses, value uses,
# kernel projections of the type, kernel projections of the value, extra
CONSTANTS = [
    ("A.def1", "D", "-", 0, 1, 2, 11, 21, [], [], [], [], "-"),
    ("A.def1'", "D", "-", 0, 3, 4, 11, 21, [], [], [], [], "-"),
    ("A.S", "I", "s", 0, 5, 8, 12, 0, [], [3], [], [], "ind:0:0:0"),
    ("A.S.mk", "C", "-", 0, 5, 8, 13, 0, [2], [], [], [], "ctor:2:0:2"),
    ("A.S.x", "D", "p", 0, 6, 6, 14, 22, [2], [2], [], [(2, 0)], "proj:2:0"),
    ("A.S.h", "T", "p", 0, 7, 7, 15, 23, [2, 4], [2], [], [(2, 1)], "proj:2:1"),
    ("A.lem1", "T", "-", 0, 10, 12, 16, 24, [0], [0], [], [], "-"),
    ("A.lem2", "T", "-", 0, 13, 15, 17, 25, [0], [6, 8], [], [], "-"),
    ("A.lem2._proof_1", "T", "x", 0, 0, 0, 18, 26, [], [6], [], [], "-"),
    ("A.helper", "T", "-", 0, 16, 17, 19, 27, [], [], [], [], "-"),
    ("B.build", "T", "-", 2, 1, 5, 31, 41, [2], [3, 9, 7], [], [], "-"),
    ("B.main", "T", "-", 2, 6, 9, 32, 42, [0], [10, 4, 7, 19, 25], [], [], "-"),
    ("B.other", "T", "-", 2, 10, 12, 33, 43, [1], [7, 20], [], [], "-"),
    ("B.dead", "T", "-", 2, 13, 14, 34, 44, [], [0, 28], [], [], "-"),
    ("A.T", "I", "s", 0, 18, 20, 51, 0, [], [15], [], [], "ind:0:0:0"),
    ("A.T.mk", "C", "-", 0, 18, 20, 52, 0, [14], [], [], [], "ctor:14:0:1"),
    ("A.T.k", "T", "p", 0, 19, 19, 53, 61, [14], [14], [], [(14, 0)], "proj:14:0"),
    ("A.T.casesOn", "D", "a", 0, 0, 0, 54, 62, [14], [18], [], [], "-"),
    ("A.T.rec", "R", "-", 0, 0, 0, 55, 0, [14, 15], [14], [], [], "rec"),
    ("A.T.read", "T", "-", 0, 21, 22, 56, 63, [14], [20], [], [], "-"),
    ("A.T.read.match_1", "D", "mx", 0, 0, 0, 57, 64, [14], [17], [], [], "-"),
    ("A.U", "I", "s", 0, 23, 29, 71, 0, [], [22], [], [], "ind:0:0:0"),
    ("A.U.mk", "C", "-", 0, 23, 29, 72, 0, [21], [], [], [], "ctor:21:0:5"),
    ("A.U.v", "D", "p", 0, 24, 24, 73, 91, [21], [21], [], [(21, 0)], "proj:21:0"),
    ("A.U.n", "D", "p", 0, 25, 25, 74, 92, [21], [21], [(21, 0)], [(21, 1)], "proj:21:1"),
    ("A.U.w", "T", "p", 0, 26, 26, 75, 93, [21, 24], [21], [], [(21, 2)], "proj:21:2"),
    ("A.U.q", "D", "p", 0, 27, 27, 76, 94, [21], [21], [], [(21, 3)], "proj:21:3"),
    ("A.U.z", "T", "p", 0, 28, 28, 77, 95, [21], [21], [(21, 3)], [(21, 4)], "proj:21:4"),
    ("C.side", "T", "-", 1, 1, 3, 81, 96, [], [], [], [], "-"),
]
ROOTS = "B.main\t1\tmain\nB.other\t2\tmain\nB.dead\t2\tlibrary\n"

# A root that is declared inside another declaration. `wrap` spans lines 1 to 10 and uses `inner`
# (lines 3 to 5) and `extra`; `top` uses `wrap`. `inner` belongs to the node of `wrap`, so the nodes
# say that the root `inner` reaches `extra`, which it does not. The union of the two roots is right.
NESTED = [
    ("A.wrap", "T", "-", 0, 1, 10, 11, 21, [], [1, 2], [], [], "-"),
    ("A.inner", "T", "-", 0, 3, 5, 12, 22, [], [], [], [], "-"),
    ("A.extra", "T", "-", 0, 11, 12, 13, 23, [], [], [], [], "-"),
    ("A.top", "T", "-", 0, 13, 14, 14, 24, [], [0], [], [], "-"),
]


def write_export(root, constants=CONSTANTS, modules=MODULES, roots=ROOTS, columns=COLUMNS,
                 ctor="10\t3 7\t2.0=-;2.1=9\n"):
    """Write the export, the roots, the groups, a build log and the sources below `root`; return the
    arguments of an analysis of them. `ctor` says that `B.build` applies `S.mk`, with the helper in
    the argument of the clause `h` only."""
    export = os.path.join(root, "export")
    os.makedirs(export)
    ids = lambda xs: " ".join(map(str, xs)) if xs else "-"
    pairs = lambda ps: " ".join(f"{s}.{f}" for s, f in ps) if ps else "-"
    with open(os.path.join(export, "modules.tsv"), "w") as out:
        out.write("idx\tmodule\tinScope\timports\n")
        for k, (name, imports) in enumerate(modules):
            out.write(f"{k}\t{name}\t1\t{ids(imports)}\n")
    with open(os.path.join(export, "decls.tsv"), "w") as out:
        out.write("\t".join(columns) + "\n")
        for i, (name, kind, flags, mod, l0, l1, tshape, vshape, tuses, vuses, tprojs, vprojs, extra) in enumerate(
                constants):
            row = {"idx": i, "name": name, "kind": kind, "flags": flags, "module": mod, "line": l0, "endLine": l1,
                   "typeSize": 5, "valueSize": 7 if vshape else 0, "typeExt": 1, "valueExt": 1, "typeShape": tshape,
                   "typeShapeB": tshape + 100, "typeShapeN": tshape, "valueShape": vshape, "nLit": 0, "litBits": 0,
                   "typeUses": ids(tuses), "valueUses": ids(vuses), "typeProjs": pairs(tprojs),
                   "valueProjs": pairs(vprojs), "projs": pairs(tprojs + vprojs), "extra": extra, "typeLitHash": 0,
                   "valueLitHash": 0}
            out.write("\t".join(str(row[c]) for c in columns) + "\n")
    with open(os.path.join(export, "ctor.tsv"), "w") as out:
        out.write("idx\trest\tfieldArgs\n" + ctor)
    with open(os.path.join(root, "roots.tsv"), "w") as out:
        out.write(roots)
    with open(os.path.join(root, "groups.tsv"), "w") as out:
        out.write("A\tA\t1\nB\tB\t2\nC\tC\t2\n")
    with open(os.path.join(root, "build.log"), "w") as out:
        out.write("Built A (10s)\nBuilt C (360s)\nBuilt B (20s)\n")
    for module, lines in (("A", 29), ("B", 14), ("C", 3)):
        with open(os.path.join(root, module + ".lean"), "w") as out:
            out.write("".join(f"-- line {k + 1}\n" for k in range(lines)))
    return types.SimpleNamespace(
        export=export, roots=os.path.join(root, "roots.tsv"), groups=os.path.join(root, "groups.tsv"),
        src=[root], build_log=[os.path.join(root, "build.log")], build_log_fallback=None,
        out=os.path.join(root, "report"), top=10, rare=60, unit_min=3, unit_max=8, no_units=False, selfcheck=5,
        users=None)


def stopped(action):
    """The message with which `action` stops the run."""
    try:
        action()
    except SystemExit as stop:
        return str(stop)
    raise AssertionError("the run did not stop")


def check_graph(columns):
    """Nodes, reach, dominators, unread fields, twins, units and the report, on the main export."""
    with tempfile.TemporaryDirectory() as root:
        args = write_export(root, columns=columns)
        a = pg.Analysis(args)
        nd = a.nodes
        node = {name: int(nd.of_const[i]) for i, (name, *_) in enumerate(CONSTANTS)}
        named = lambda mask: {a.name(v) for v in np.flatnonzero(mask & (nd.lines > 0)).tolist()}

        # Nodes: a structure and its constructor are one declaration; a generated proof belongs to
        # its lemma; projections, recursors and a matcher that another declaration reuses are nodes
        # of their own without lines; ids are topological.
        assert int((nd.lines > 0).sum()) == 14 and nd.n == 25, (nd.n, int((nd.lines > 0).sum()))
        assert node["A.S"] == node["A.S.mk"] != node["A.S.x"] != node["A.S.h"]
        assert node["A.T"] == node["A.T.mk"] and len({node["A.T"], node["A.T.casesOn"], node["A.T.rec"]}) == 3
        assert node["A.T.read"] != node["A.T.read.match_1"]
        assert node["A.lem2"] == node["A.lem2._proof_1"]
        assert int(nd.lines[node["A.S"]]) == 4 and int(nd.lines[node["B.build"]]) == 5
        assert int(nd.lines[node["A.S.x"]]) == 0 and int(nd.lines[node["A.T.read.match_1"]]) == 0
        assert node["A.U"] == node["A.U.mk"] and int(nd.lines[node["A.U"]]) == 7
        assert len({node["A.U"]} | {node["A.U." + f] for f in "vnwqz"}) == 6

        a.run()
        # Reach and what only one main theorem reaches. `other` reaches the structure `T` through
        # the matcher, and not the theorem that the matcher was generated for.
        assert named(a.reach_of["B.main"]) == {"B.main", "B.build", "A.S", "A.helper", "A.lem2", "A.lem1", "A.def1",
                                               "A.T", "A.T.read", "A.U"}
        assert named(a.reach_of["B.other"]) == {"B.other", "A.lem2", "A.lem1", "A.def1", "A.def1'", "A.T"}
        assert named(a.exclusive["B.main"]) == {"B.main", "B.build", "A.S", "A.helper", "A.T.read", "A.U"}
        assert named(a.exclusive["B.other"]) == {"B.other", "A.def1'"}
        # Dominators and the lines behind a declaration.
        top = nd.n
        dominator = lambda name: "(root)" if a.idom[node[name]] == top else a.name(int(a.idom[node[name]]))
        assert dominator("B.build") == "B.main" and dominator("A.S") == "B.main"
        assert dominator("A.helper") == "B.build" and dominator("A.lem1") == "A.lem2"
        assert dominator("A.lem2") == "(root)" and dominator("A.def1") == "(root)"
        assert dominator("A.T") == "(root)" and dominator("A.T.read") == "B.main"
        assert dominator("A.U") == "A.U.w" and dominator("A.U.w") == "B.main"
        assert int(a.ret_lines[node["B.main"]]) == 4 + 5 + 4 + 2 + 2 + 7
        assert int(a.ret_lines[node["A.lem2"]]) == 3 + 3
        assert a.idom[node["B.dead"]] == -1
        # Unread fields. The clause `h` of `S` has no reader, and dropping it frees the helper. The
        # clause `k` of `T` is read by the matcher of `T.read`, so `T` is not listed. In `U` the read
        # clause `w` names `n`, whose type has a kernel projection of `v`: both are read with it.
        with open(os.path.join(args.out, "unread-fields.tsv")) as handle:
            unread = [line.split("\t")[:2] + [line.split("\t")[4]] for line in handle][1:]
        assert unread == [["A.S", "h", "clause"], ["A.U", "q", "data"], ["A.U", "z", "clause"]], unread
        freed, _ = a.freed_by({(2, 1)})
        assert named(freed) == {"A.helper"}
        assert not a.freed_by({(2, 0)})[0].any()
        # The definition and its copy are twins; nothing else is.
        with open(os.path.join(args.out, "twins.tsv")) as handle:
            twins = sorted(line.split("\t")[1] for line in handle if not line.startswith("class"))
        assert twins == ["A.def1", "A.def1'"], twins
        # Units: the checks inside `cut_units` are assertions; here only the shape of the answer.
        units = a.cut_units("B.main", node["B.main"], a.reach_of["B.main"])
        assert int(units[0]) >= 2 and units[-1] != "0", units

        # The library row `dead` against the main theorems, and every row against every other row.
        # `dead` adds itself and the lemma of `C`; `C` is the one module that only it reaches, and
        # the log gives that module 360 seconds.
        assert named(a.cone["B.dead"]) == {"B.dead", "A.def1", "C.side"}
        assert named(a.only_row["B.main"]) == named(a.exclusive["B.main"])
        assert named(a.only_row["B.other"]) == named(a.exclusive["B.other"])
        assert named(a.only_row["B.dead"]) == {"B.dead", "C.side"}
        assert a.only_row_modules == {"B.main": set(), "B.other": set(), "B.dead": {1}}, a.only_row_modules
        with open(os.path.join(args.out, "report.md")) as handle:
            report = handle.read()
        assert "| 2 | `B.dead` | 3 | 7 | 2 | 5 | 1 | 0.10 |" in report
        assert "### All 3 rows of the roots file as roots" in report
        assert "| 2 | library | `B.dead` | 3 | 7 | 2 | 5 | 1 | 0.10 |" in report
        assert "| 1 | main | `B.main` | 10 | 35 | 6 | 24 | 0 | 0.00 |" in report
        assert "not a measured saving" in report
        # The report calls repeated shapes candidates, and says when the export has the old column.
        assert "candidate for one statement that is proved more than once" in report
        assert "It does not show that one proof serves all members" in report
        assert "one statement proved more than once" not in report and "(1 means one proof serves all)" not in report
        assert ("This export has one column for the kernel projections" in report) == ("projs" in columns)
        assert "Deletion check: for 5 declarations" in report


def check_roots():
    """A roots file that names a constant outside the export, names one twice, or misspells a role
    stops the run: none of them may silently change the tables."""
    with tempfile.TemporaryDirectory() as root:
        args = write_export(root)
        for text, wanted in (
                ("B.main\t1\tmain\nB.gone\t1\tmain\nA.gone\t1\tlibrary\n",
                 ["B.gone is not a constant in scope", "A.gone is not a constant in scope"]),
                ("B.main\t1\tmain\nB.main\t1\tlibrary\n", ["B.main is listed twice"]),
                ("B.main\t1\tmian\n", ["the role of B.main is `mian`", "no row has the role `main`"])):
            with open(args.roots, "w") as out:
                out.write(text)
            message = stopped(lambda: pg.Analysis(args))
            assert all(w in message for w in wanted), message


def check_reach_of_each_root():
    """The reach of every root is compared with the kernel graph for that root alone. In `NESTED` the
    union of the two roots agrees with the kernel graph and the root `inner` does not."""
    with tempfile.TemporaryDirectory() as root:
        args = write_export(root, constants=NESTED, modules=[("A", [])], roots="A.inner\t1\tmain\nA.top\t1\tmain\n",
                            ctor="")
        a = pg.Analysis(args)
        nd, ex = a.nodes, a.ex
        assert nd.of_const[ex.index["A.inner"]] == nd.of_const[ex.index["A.wrap"]]
        message = stopped(a.run)
        assert "the reach of A.inner is not exact" in message, message
        assert "reaches 3 constants and the constant itself reaches 1" in message, message
        roots = [ex.index["A.inner"], ex.index["A.top"]]
        union = pg.reach(nd.off, nd.adj, [int(nd.of_const[c]) for c in roots], nd.n)
        assert np.array_equal(union[nd.of_const], pg.reach(a.coff, a.cadj, roots, ex.n))


def check_other_exports():
    """The columns of `decls.tsv` are those that `Export.lean` writes; an export without them is
    refused, and so is one with a module of an `Original` library in scope."""
    with open(os.path.join(HERE, "Export.lean"), encoding="utf-8") as handle:
        listed = re.search(r"def columns : List String :=\s*\[(.*?)\]", handle.read(), re.S)
    assert listed and re.findall(r'"([^"]+)"', listed.group(1)) == COLUMNS == list(pg.DECL_COLUMNS)
    with tempfile.TemporaryDirectory() as root:
        args = write_export(root, columns=[c for c in COLUMNS if not c.endswith("Projs")])
        message = stopped(lambda: pg.Analysis(args))
        assert "no column typeProjs, valueProjs" in message and "export again" in message, message
    assert pg.is_original("BoussinesqBlowup.Original.Tower.Basic") and pg.is_original("Euler.Original")
    assert not pg.is_original("NavierStokes.Nonuniqueness.Original.Basic")
    assert not pg.is_original("Original.Basic") and not pg.is_original("Euler.Originals.Basic")
    with tempfile.TemporaryDirectory() as root:
        args = write_export(root, modules=[("A", []), ("C.Original.Side", []), ("B", [0, 1])])
        message = stopped(lambda: pg.Analysis(args))
        assert "C.Original.Side" in message and pg.ORIGINAL_REASON in message, message


def check_run_sh():
    """`run.sh` lists the modules that have a source file and an `.olean`, leaves out every path whose
    second component is `Original`, and hands the exporter the roots of the files of this folder and of
    the file it is given. It runs here in a copy of the folder inside an empty tree, with two scripts
    that only record their arguments in the place of Lean and Python."""
    with tempfile.TemporaryDirectory() as root:
        graph = os.path.join(root, "tooling", "graph")
        os.makedirs(graph)
        for name in ("run.sh", "groups.tsv", "roots.tsv", "roots-leanpde.tsv"):
            shutil.copy(os.path.join(HERE, name), graph)
        packages = {"": ["PowerODE", "Burgers", "Heat", "Stretching", "DeGregorio", "AffineCore", "BoussinesqBlowup",
                         "EulerBlowup", "Euler", "NavierStokes", "Core"],
                    ".lake/packages/LeanPDE": ["PDE"], ".lake/packages/SymLean": ["CAS"],
                    ".lake/packages/floatlib": ["FloatLib"]}
        for package, folders in packages.items():
            for folder in folders:
                os.makedirs(os.path.join(root, package, folder))
        # source file, and whether it has an `.olean`
        files = [("", "PowerODE/Blowup", True), ("", "PowerODE/Original/Blowup", True), ("", "PowerODE/Original", True),
                 ("", "Euler/Deep/Original/Kept", True), ("", "Burgers/Unbuilt", False),
                 (".lake/packages/LeanPDE", "PDE", True), (".lake/packages/LeanPDE", "PDE/Basic", True),
                 (".lake/packages/LeanPDE", "PDE/Original/Basic", True), (".lake/packages/SymLean", "CAS", False)]
        for package, module, built in files:
            for path in [os.path.join(root, package, module + ".lean")] + (
                    [os.path.join(root, package, ".lake/build/lib/lean", module + ".olean")] if built else []):
                os.makedirs(os.path.dirname(path), exist_ok=True)
                open(path, "w").close()
        custom = os.path.join(root, "custom.tsv")
        with open(custom, "w") as out:
            out.write("Custom.only_here\t9\tmain\n")
        for tool in ("lean", "python"):
            with open(os.path.join(root, tool + ".sh"), "w") as out:
                out.write(f"printf '%s\\n' \"$@\" > {tool}.args\n")
        run = lambda roots, lean: subprocess.run(
            ["bash", os.path.join(graph, "run.sh"), "out", roots], cwd=root, capture_output=True, text=True,
            env=dict(os.environ, GRAPH_LEAN=lean, GRAPH_PYTHON="sh python.sh"))
        arguments = lambda tool: open(os.path.join(root, tool + ".args")).read().split("\n")[:-1]
        done = run(custom, "sh lean.sh")
        assert done.returncode == 0, done.stderr
        with open(os.path.join(root, "out", "modules.txt")) as handle:
            assert handle.read().split() == ["Euler.Deep.Original.Kept", "PowerODE.Blowup", "PDE", "PDE.Basic"]
        with open(os.path.join(root, "out", "roots-all.tsv")) as handle:
            listed = [line.split("\t")[0] for line in handle if line.strip() and not line.startswith("#")]
        assert "Custom.only_here" in listed and "PowerODE.blowup" in listed, listed
        assert "SobolevSpace.exists_fullENorm_morreyBound" in listed, listed
        assert arguments("lean") == ["--run", os.path.join(graph, "Export.lean"), "out/modules.txt", "out/scope.txt",
                                     "out/roots-all.tsv", "out/export"], arguments("lean")
        assert arguments("python")[:5] == [os.path.join(graph, "proofgraph.py"), "--export", "out/export", "--roots",
                                           custom], arguments("python")
        # The analysis does not start when the exporter fails, and a roots file must exist.
        os.remove(os.path.join(root, "python.args"))
        assert run(custom, "false").returncode != 0 and not os.path.exists(os.path.join(root, "python.args"))
        absent = run(os.path.join(root, "absent.tsv"), "sh lean.sh")
        assert absent.returncode != 0 and "absent.tsv does not exist" in absent.stderr, absent.stderr


def main():
    for columns in (LEGACY_COLUMNS, COLUMNS):
        check_graph(columns)
    check_roots()
    check_reach_of_each_root()
    check_other_exports()
    check_run_sh()
    print("test_proofgraph: all checks passed")


if __name__ == "__main__":
    main()
