"""Figure 6.4: the certificate families, by number of files and of piece certificates.

Data: a scan of the certificates of the original planar proof of the Boussinesq theorem, the files
of BoussinesqBlowup/Original/Num/Cert together with the one file of BoussinesqBlowup/Num/Cert that
has no copy there (ch06_certs.py). Each subdirectory is one family. For each it counts the .lean
files, the piece certificate literals (every `PieceCert` record `{ u0 := ... }`) and the
occurrences of `decide +kernel`. The three top-level files All.lean, DAll.lean and Final01.lean
are counted in the totals printed at the end.
"""

from __future__ import annotations

import re

import figstyle as fsy
from ch06_certs import cert_families, cert_files

ROLE = {
    "SubBox": ("one cell of the C0 axis each (pre-crossing tubes)", fsy.BLUE),
    "OT3H": ("undressed over-tilt window", fsy.ORANGE),
    "HB": ("dressed Big hulls", fsy.GREEN),
    "HS": ("dressed Small hulls", fsy.SKY),
}
PIECE = re.compile(r"\{ u0 :=")


def role(name):
    for k in ("OT3H", "HB", "HS", "SubBox"):
        if name.startswith(k):
            return k
    raise KeyError(name)


def main():
    fsy.setup()
    rows = []
    for family in cert_families():
        files = cert_files(family)
        text = [f.read_text() for f in files]
        rows.append((family, len(files), sum(len(PIECE.findall(t)) for t in text),
                     sum(t.count("decide +kernel") for t in text)))
    top = cert_files("")
    top_decide = sum(f.read_text().count("decide +kernel") for f in top)
    order = [r for r in rows if r[0].startswith("SubBox")] + [r for r in rows if not r[0].startswith("SubBox")]

    fig, (a, b) = fsy.figure(4.4, ncols=2, sharey=True)
    ys = range(len(order))
    for y, (name, nf, npc, _) in zip(ys, order):
        col = ROLE[role(name)][1]
        a.barh(y, nf, color=col, alpha=0.85)
        b.barh(y, npc, color=col, alpha=0.85)
        a.text(nf + 0.01 * max(r[1] for r in order), y, str(nf), va="center", fontsize=8.5)
        b.text(npc + 0.01 * max(r[2] for r in order), y, str(npc), va="center", fontsize=8.5)
    a.set_yticks(list(ys))
    a.set_yticklabels([r[0] for r in order])
    a.invert_yaxis()
    a.set_xlabel("files")
    b.set_xlabel("piece certificates")
    a.set_xlim(0, 1.3 * max(r[1] for r in order))
    b.set_xlim(0, 1.3 * max(r[2] for r in order))
    for ax in (a, b):
        ax.grid(axis="y", visible=False)
    handles = [fsy.plt.Rectangle((0, 0), 1, 1, color=c, alpha=0.85, label=f"{k}: {t}") for k, (t, c) in ROLE.items()]
    fig.legend(handles=handles, loc="lower center", ncol=3, fontsize=8.5, bbox_to_anchor=(0.5, -0.01))
    nf = sum(r[1] for r in rows) + len(top)
    npc = sum(r[2] for r in rows)
    nd = sum(r[3] for r in rows) + top_decide
    fig.suptitle(f"{nf} certificate files, {npc} piece certificates, {nd} calls to decide +kernel",
                 fontsize=10.5)
    fig.tight_layout(rect=(0, 0.1, 1, 1))
    fsy.save(fig, "ch06-families.png")
    for r in order:
        print(*r)
    print("top-level", [f.name for f in top], "decide", top_decide)
    print("files", nf, "pieces", npc, "decide", nd)


if __name__ == "__main__":
    main()
