"""Figure 13.1: which classical facts of the plane feed which step of the proofs.

The five fields of PotentialTheoryR2 (newtonian, schauder, harmonicInterior, weyl,
sobolevEmbedding) and the Bogovskii proposition BogovskiiAnnulusR2 are stated in
BoussinesqBlowup.Hypotheses and proved in the Lit tree. The modules below the proofs take them as
hypotheses hP and hB, the others start from the proofs (have hP := Lit.potential_theory_R2), and
both read a field with hP.newtonian, hP.weyl and so on. This script reads the
Lean source at run time, strips comments, splits every module of BoussinesqBlowup and EulerBlowup
outside Lit into declarations and records which declarations use which field. A field is drawn as
used by a step when a declaration of that step mentions it:

* Biot and Savart law: declarations biotSavart_* of BoussinesqBlowup.Hypotheses and
  BoussinesqBlowup.Hypotheses.BiotSavart.
* Leray kernel: declarations lerayQ_ker* of the same two modules.
* Curl inversion: the declarations of BoussinesqBlowup.CurlInversion.Basic and
  BoussinesqBlowup.CurlInversion.Basic.Construction. The Bogovskii proposition counts as used
  there because bogovskiiOn_of_H2 and exists_odd_curl_inverse take it apart.

A step is drawn as an arrow into a consumer when a module of that consumer mentions a name of the
step: biotSavart or a biotSavart_ lemma, lerayQ_ker, or one of exists_odd_curl_inverse,
recOp_supportedIn_div_eq, recOp and forceRec (so a helper lemma borrowed from CurlInversion does
not count). A field that a consumer reads directly is drawn as a dot of the field's colour on the
consumer's box. For the Bogovskii proposition a direct read means a call of bogovskiiOn_of_H2. For
a potential theory field the declaration must also mention PotentialTheoryR2 or its proof
potential_theory_R2, because the three dimensional PotentialTheoryR3 of the Euler ring has a field
of the same name. Consumers group modules, each with its submodules: uniqueness (Uniqueness), the
force of each stage (Layer.Force), velocity and iteration bounds (the other Layer modules but
Layer.Regularity and Layer.Strain), the blowup readout (SolutionConstruction.Readout and
SolutionConstruction.TimeRegularity), the classical solution (Outline and
SolutionConstruction.DesignedSolution) and the Euler ring (every EulerBlowup module).
Hypotheses that are only passed along are not drawn.

The planar modules are those of the original planar proof of the Boussinesq theorem, the library
BoussinesqBlowupOriginal: a module is read from BoussinesqBlowup/Original/ when it has a copy there
and else from BoussinesqBlowup/. The blowup readout and the classical solution of that proof exist
only there. The default library keeps the planar modules that the affine-core proof and the forced
Euler proof use.

Data sources: BoussinesqBlowup/**/*.lean, with BoussinesqBlowup/Original/**/*.lean in the place
of the modules it copies, and EulerBlowup/**/*.lean.
"""

from __future__ import annotations

import re
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

SRC = fs.REPO

FACTS = [  # (key, label, regex for a direct read)
    ("newtonian", "Newtonian potential", r"\.newtonian\b"),
    ("schauder", "Schauder estimate", r"\.schauder\b"),
    ("harmonic", "interior harmonic bounds", r"\.harmonicInterior\b"),
    ("weyl", "Weyl's lemma", r"\.weyl\b"),
    ("sobolev", "Sobolev embedding", r"\.sobolevEmbedding\b"),
    ("bogovskii", "Bogovskii on an annulus", r"\bBogovskiiAnnulusR2\b"),
]
DIRECT_BOG = r"\bbogovskiiOn_of_H2\b"

STEPS = [  # (key, label, regex a consumer uses to refer to the step)
    ("biot", "Biot and Savart law\nvelocity from vorticity", r"\bbiotSavart\b|\bbiotSavart_\w+"),
    ("leray", "Leray kernel\nthe gradient part of a field", r"\blerayQ_ker\b"),
    ("lemma02", "curl inversion",
     r"\b(?:exists_odd_curl_inverse|recOp_supportedIn_div_eq|recOp|forceRec)\b"),
]

CONSUMERS = [
    ("uniq", "uniqueness"),
    ("force", "force of each stage"),
    ("velocity", "velocity and\niteration bounds"),
    ("readout", "blowup readout"),
    ("classical", "classical solution"),
    ("euler", "Euler ring"),
]

HYPOTHESES = ("BoussinesqBlowup.Hypotheses", "BoussinesqBlowup.Hypotheses.BiotSavart")
LEMMA02 = ("BoussinesqBlowup.CurlInversion.Basic",
           "BoussinesqBlowup.CurlInversion.Basic.Construction")

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                  r"(?:theorem|lemma|def|structure|abbrev|instance)\s+(\S+)", re.M)


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def modules():
    for root in ("BoussinesqBlowup", "EulerBlowup"):
        for rel, path in fs.original_files(root, "", "*.lean", recursive=True):
            name = ".".join((root, *Path(rel).with_suffix("").parts))
            if ".Lit." in name:
                continue
            yield name, strip_comments(path.read_text())


def declarations(text: str):
    starts = [(m.start(), m.group(1)) for m in DECL.finditer(text)]
    for i, (pos, name) in enumerate(starts):
        end = starts[i + 1][0] if i + 1 < len(starts) else len(text)
        yield name, text[pos:end]


def consumer_of(module: str) -> str | None:
    if module.startswith("EulerBlowup."):
        return "euler"
    tail = module.removeprefix("BoussinesqBlowup.")

    def within(*parts: str) -> bool:
        return any(tail == part or tail.startswith(part + ".") for part in parts)

    if within("Uniqueness"):
        return "uniq"
    if within("Layer.Force"):
        return "force"
    if within("Layer") and not within("Layer.Regularity", "Layer.Strain"):
        return "velocity"
    if within("SolutionConstruction.Readout", "SolutionConstruction.TimeRegularity"):
        return "readout"
    if within("Outline", "SolutionConstruction.DesignedSolution"):
        return "classical"
    return None


def probe():
    fact_step, fact_use, step_use = set(), set(), set()
    for module, text in modules():
        consumer = consumer_of(module)
        if module in HYPOTHESES:
            for name, body in declarations(text):
                step = ("biot" if name.startswith("biotSavart_") else
                        "leray" if name.startswith("lerayQ_ker") else None)
                if step is None:
                    continue
                for key, _, rx in FACTS:
                    if key != "bogovskii" and re.search(rx, body):
                        fact_step.add((key, step))
        if module in LEMMA02:
            for key, _, rx in FACTS:
                if re.search(rx, text):
                    fact_step.add((key, "lemma02"))
        if consumer is None:
            continue
        for name, body in declarations(text):
            for key, _, rx in FACTS:
                if key == "bogovskii":
                    hit = re.search(DIRECT_BOG, body)
                else:
                    hit = re.search(rx, body) and ("PotentialTheoryR2" in body
                                                   or "potential_theory_R2" in body)
                if hit:
                    fact_use.add((key, consumer))
        for key, _, rx in STEPS:
            if re.search(rx, text):
                step_use.add((key, consumer))
    return fact_step, fact_use, step_use


def main() -> None:
    fact_step, fact_use, step_use = probe()
    for kind, edges in (("fact to step", fact_step), ("fact to use", fact_use),
                        ("step to use", step_use)):
        print(kind, sorted(edges))

    fig = plt.figure(figsize=(fs.WIDTH, 5.6))
    ax = fs.diagram_axes(fig, (0, 18), (0, 11.2))
    ax.set_aspect("auto")

    w_fact, w_step, w_use, h = 3.9, 4.1, 3.9, 0.95
    x_fact, x_step, x_use = 0.2, 6.95, 13.9
    fact_y = {key: 9.4 - 1.62 * i for i, (key, _, _) in enumerate(FACTS)}
    step_y = {"biot": 8.2, "leray": 5.2, "lemma02": 2.2}
    use_y = {key: 9.4 - 1.62 * i for i, (key, _) in enumerate(CONSUMERS)}

    ax.text(x_fact + w_fact / 2, 10.75, "proved in the Lit tree", ha="center", fontsize=10.5,
            color=fs.MUTED)
    ax.text(x_step + w_step / 2, 10.75, "steps that read them", ha="center", fontsize=10.5,
            color=fs.MUTED)
    ax.text(x_use + w_use / 2, 10.75, "where the steps are used", ha="center", fontsize=10.5,
            color=fs.MUTED)

    colour = {"newtonian": fs.BLUE, "schauder": fs.ORANGE, "harmonic": fs.GREEN,
              "weyl": fs.VERMILION, "sobolev": fs.PURPLE, "bogovskii": fs.SKY}
    for key, label, _ in FACTS:
        fs.box(ax, x_fact, fact_y[key], w_fact, h, label, facecolor="white",
               edgecolor=colour[key], linewidth=1.6)
    for key, label, _ in STEPS:
        fs.box(ax, x_step, step_y[key], w_step, h + 0.35, label, facecolor=fs.PAPER_2)
    for key, label in CONSUMERS:
        fs.box(ax, x_use, use_y[key], w_use, h, label, facecolor=fs.PAPER_2, edgecolor=fs.MUTED)

    def right(x, y, width, height):
        return (x + width, y + height / 2)

    def left(x, y, height):
        return (x, y + height / 2)

    for fact, step in sorted(fact_step):
        ax.annotate("", xy=left(x_step, step_y[step], h + 0.35),
                    xytext=right(x_fact, fact_y[fact], w_fact, h),
                    arrowprops=dict(arrowstyle="-|>", color=colour[fact], lw=1.4,
                                    shrinkA=2, shrinkB=2))
    dots = defaultdict(list)
    for fact, use in sorted(fact_use, key=lambda e: [k for k, _, _ in FACTS].index(e[0])):
        dots[use].append(fact)
    for use, facts in dots.items():
        for i, fact in enumerate(facts):
            ax.plot(x_use + w_use - 0.3 - 0.32 * i, use_y[use] + h - 0.22, marker="o",
                    markersize=7, color=colour[fact], markeredgecolor=fs.INK, markeredgewidth=0.6)
    for step, use in sorted(step_use):
        ax.annotate("", xy=left(x_use, use_y[use], h),
                    xytext=right(x_step, step_y[step], w_step, h + 0.35),
                    arrowprops=dict(arrowstyle="-|>", color=fs.INK, lw=1.1, shrinkA=2, shrinkB=2))

    ax.text(9.0, 0.35, "a coloured dot on a box: those modules also read that fact directly",
            ha="center", fontsize=9, color=fs.MUTED)
    fs.save(fig, "ch13-library.png")


if __name__ == "__main__":
    main()
