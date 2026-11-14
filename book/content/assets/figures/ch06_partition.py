"""Figure 6.4: how the certificate families cover the C0 axis.

Data, read from BoussinesqBlowup:

* The eight cells: `cellA` and `cellBq` in Num/Cert/SB<i>/DAll.lean, which run 0, 1/800, ..., 8/800 =
  1/100. `dCellsCover` (Num/DressedAssembly.lean) checks that consecutive cells meet and that the
  list starts at 0 and ends at 1/100.
* The undressed windows: `subBoxes = [SubBox0.sb0]` in Num/Cert/All.lean, and `subBoxesCover`
  (Num/UndressedRows.lean) checks that its start range contains C0 = 0.
  C0 = psi0 c0, and `InBox` (Reduced.lean) has 0 < psi0 <= 1/100 and c0 in [0, 1], so C0 runs over
  [0, 1/100].
* The shared families: the imports of SB<i>/DB3_Chunks.lean (HB01234 for cells 0 to 4, HB567 for
  cells 5 to 7) and of SB<i>/DS3_Chunks.lean (cell 0 its own chunks, HS123 for 1 to 3, HS45 for 4 and
  5, HS67 for 6 and 7). The undressed SB0 also imports OT3H.
* The branch constants of the landing root bracket in the original proof: `rbZlo`, `rbZhi`, `rsZlo`,
  `rsZhi` in Original/ReducedSystem/LandingWindows/Basic.lean, integers over 2^32, and the checks
  `rbBranchOK`, `rsBranchOK` in Original/Num/DressedAssembly.lean. The default library keeps the
  constants of the first cell.
* The first cell is marked because the tower's stages have psi0 c0 <= 1/800
  (StageStep/Landing/PreCrossing.lean, `hC0` inside `hii_of_W`),
  so they only read the constants for C0 <= 1/800.
"""

from __future__ import annotations

import figstyle as fsy

U = 1 / 800
RB = [(0, 5, 6468109919, 6674268347), (5, 8, 6485289788, 6691448216)]
RS_LO = [(0, 4, 6528239461), (4, 8, 6545419330)]
RS_HI = [(0, 1, 6596958937), (1, 6, 6614138806), (6, 8, 6631318675)]
HB = [(0, 5, "HB01234"), (5, 8, "HB567")]
HS = [(0, 1, "SB0 (own)"), (1, 4, "HS123"), (4, 6, "HS45"), (6, 8, "HS67")]


def bar(ax, y, a, b, text, face, edge, h=0.62, fs=9):
    ax.add_patch(fsy.Rectangle((a, y - h / 2), b - a, h, facecolor=face, edgecolor=edge, lw=1.1, alpha=1.0))
    ax.text((a + b) / 2, y, text, ha="center", va="center", fontsize=fs, color=fsy.INK)


def d(n):
    return f"{n / 2 ** 32:.5f}"


def main():
    fsy.setup()
    fig, ax = fsy.figure(4.6)
    ax.axvspan(0, 1, color=fsy.YELLOW, alpha=0.18, lw=0, zorder=0)
    rows = {
        "undressed windows\n(c₀ = 0)": 6.0,
        "sub-boxes (dressed\npre-crossing tubes)": 5.0,
        "dressed Big hulls": 4.0,
        "dressed Small hulls": 3.0,
        "Big root bracket": 2.0,
        "Small bracket, left end": 1.0,
        "Small bracket, right end": 0.0,
    }
    for k in range(8):
        bar(ax, rows["sub-boxes (dressed\npre-crossing tubes)"], k, k + 1, f"SB{k}", fsy.SKY, fsy.BLUE)
    bar(ax, rows["undressed windows\n(c₀ = 0)"], 0, 1, "SB0, OT3H", fsy.YELLOW, fsy.INK, fs=8.5)
    for a, b, name in HB:
        bar(ax, rows["dressed Big hulls"], a, b, name, fsy.GREEN, fsy.INK)
    for a, b, name in HS:
        bar(ax, rows["dressed Small hulls"], a, b, name, fsy.SKY if name.startswith("SB") else fsy.ORANGE, fsy.INK)
    for a, b, lo, hi in RB:
        bar(ax, rows["Big root bracket"], a, b, f"[{d(lo)}, {d(hi)}]", fsy.PAPER_2, fsy.MUTED)
    for a, b, lo in RS_LO:
        bar(ax, rows["Small bracket, left end"], a, b, d(lo), fsy.PAPER_2, fsy.MUTED)
    for a, b, hi in RS_HI:
        bar(ax, rows["Small bracket, right end"], a, b, d(hi), fsy.PAPER_2, fsy.MUTED, fs=8.5)
    ax.vlines([1, 4, 5, 6], -0.45, 6.45, color=fsy.VERMILION, lw=0.9, ls=":", zorder=0)
    ax.set_yticks(list(rows.values()))
    ax.set_yticklabels(list(rows.keys()))
    ax.set_xticks(range(9))
    ax.set_xticklabels(["0"] + [f"{k}/800" for k in range(1, 9)])
    ax.set_xlim(-0.05, 8.05)
    ax.set_ylim(-0.6, 7.1)
    ax.set_xlabel("C0 = ψ₀c₀ (the parameter box has ψ₀ ≤ 1/100 and c₀ ≤ 1, so C0 ≤ 8/800 = 1/100)")
    ax.text(0.5, 6.75, "later stages\nlive here", ha="center", va="center", fontsize=8.5, color=fsy.INK)
    ax.grid(False)
    for s in ("top", "right", "left"):
        ax.spines[s].set_visible(False)
    ax.tick_params(axis="y", length=0)
    fig.tight_layout()
    fsy.check_no_dashes(fig)
    fsy.save(fig, "ch06-partition.png")


if __name__ == "__main__":
    main()
