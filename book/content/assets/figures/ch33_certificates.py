"""The constant certificates in Core/Numerics/CertifiedBounds.lean.

Top: FloatLib's `interval` tactic proves the Euler bound by enclosing the square root on a grid of
endpoints with 64 fractional bits, the hyperbolic tangent by a Taylor enclosure of degree 16, and
the scaled quotient by interval division. Its last comparison is a closed Boolean check evaluated
by Lean's kernel.

Bottom: numerical slack at the seven public endpoints of the six certificates.
Endpoints are read as exact fractions from the Lean statements. The elementary
expressions are evaluated with mpmath at 80 decimal digits for illustration;
these numerical evaluations are not the certificate proofs. Lower-endpoint
slack is value minus endpoint, upper-endpoint slack is endpoint minus value.

Output: content/assets/ch33-certificates.png.
"""
from __future__ import annotations

from fractions import Fraction
import re
import sys
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402


def statement(name: str) -> str:
    """Read one public theorem statement, excluding its proof."""
    source = (fs.REPO / "Core/Numerics/CertifiedBounds.lean").read_text()
    return source.split(f"theorem {name} :", 1)[1].split(":= by", 1)[0]


def endpoints(name: str) -> list[Fraction]:
    """Extract the integer fractions in a theorem statement."""
    return [
        Fraction(int(n), int(d))
        for n, d in re.findall(r"(?<![\w-])(\d+)\s*/\s*(\d+)", statement(name))
    ]


def decimal(q: Fraction) -> str:
    """Display an endpoint with a terminating decimal expansion exactly."""
    denominator = q.denominator
    twos = fives = 0
    while denominator % 2 == 0:
        denominator //= 2
        twos += 1
    while denominator % 5 == 0:
        denominator //= 5
        fives += 1
    if denominator != 1:
        raise ValueError(f"nonterminating decimal endpoint: {q}")
    places = max(twos, fives)
    scaled = q.numerator * 10**places // q.denominator
    whole, tail = divmod(scaled, 10**places)
    return f"{whole}.{tail:0{places}d}" if places else str(whole)


def real(q: Fraction) -> mp.mpf:
    return mp.mpf(q.numerator) / q.denominator


def certificate_rows() -> list[tuple[str, Fraction, mp.mpf, str]]:
    """The six source expressions, with the chart's two endpoints separated."""
    sqrt_two = mp.sqrt(2)
    rho = mp.log(4 - sqrt_two) / mp.log(4 + sqrt_two)
    exp_ramp = mp.exp(-mp.mpf(1) / 25)
    euler = endpoints("euler_reduction_integral_lower")[0]
    chart_lo, chart_hi = endpoints("chart_log_ratio_mem_Ioo")
    debt = endpoints("pulse_energy_debt_lower")[0]
    pulse_lo = endpoints("pulse_integral_lower")[0]
    pulse_hi = endpoints("pulse_integral_upper")[-1]
    exterior = endpoints("exterior_exp_upper")[-1]
    return [
        ("Euler lower", euler,
         mp.mpf(256) / 257 * mp.tanh(sqrt_two) / sqrt_two - real(euler), fs.GREEN),
        ("Chart lower", chart_lo, rho - real(chart_lo), fs.SKY),
        ("Chart upper", chart_hi, real(chart_hi) - rho, fs.SKY),
        ("Pulse debt lower", debt, (1 - mp.exp(-26)) / 4 - real(debt), fs.ORANGE),
        ("Pulse integral lower", pulse_lo,
         mp.mpf(5101) / 20000 * exp_ramp
         - mp.mpf(1102901) / 20000 * mp.exp(-20) - real(pulse_lo), fs.ORANGE),
        ("Pulse integral upper", pulse_hi,
         real(pulse_hi) - (mp.mpf(1) / 4 - mp.mpf(103) / 20000 * exp_ramp), fs.ORANGE),
        ("Exterior exp upper", exterior,
         real(exterior) - mp.exp(mp.mpf(1) / 5), fs.PURPLE),
    ]


def draw_proof(ax, euler: Fraction) -> None:
    """Draw the actual interval-composition steps; box widths are schematic."""
    ax.set_xlim(0, 9)
    ax.set_ylim(0, 3.5)
    ax.axis("off")
    ax.set_title("A. Euler bound: one call of the interval tactic",
                 fontsize=13, pad=12, loc="left")

    fs.box(ax, 0.05, 1.9, 2.3, 1.05,
           "$I$ contains $\\sqrt{2}$\nendpoints in $2^{-64}\\mathbb{Z}$",
           fontsize=12, edgecolor=fs.BLUE)
    fs.box(ax, 3.05, 1.9, 2.3, 1.05,
           "$T$ contains $\\tanh(\\sqrt{2})$\nTaylor degree 16",
           fontsize=12, edgecolor=fs.BLUE)
    fs.box(ax, 6.05, 1.9, 2.9, 1.05,
           "$Q = (256/257)\\,T/I$\npositive interval division",
           fontsize=12, edgecolor=fs.GREEN)
    fs.arrow(ax, (2.35, 2.43), (3.05, 2.43), linewidth=1.3)
    fs.arrow(ax, (5.35, 2.43), (6.05, 2.43), linewidth=1.3)

    # The divisor is the same enclosure of sqrt(2), which must exclude zero.
    ax.plot([1.2, 1.2, 7.5], [1.9, 1.42, 1.42], color=fs.MUTED, linewidth=1.1)
    fs.arrow(ax, (7.5, 1.42), (7.5, 1.9), color=fs.MUTED, linewidth=1.1)
    ax.text(4.2, 1.23, "divide by $I$, whose lower endpoint is positive",
            ha="center", va="top", fontsize=11, color=fs.MUTED)
    ax.text(4.5, 0.58, "Final endpoint comparison, a Boolean check run by the kernel",
            ha="center", va="center", fontsize=11.5)
    ax.text(4.5, 0.13,
            rf"${decimal(euler)} < Q_{{\rm lo}}"
            r"\ \leq\ \frac{256}{257}\frac{\tanh(\sqrt{2})}{\sqrt{2}}"
            r"\ \leq\ Q_{\rm hi} < 1$",
            ha="center", va="center", fontsize=13, color=fs.GREEN)


def main() -> None:
    mp.mp.dps = 80
    rows = certificate_rows()
    if any(slack <= 0 for _, _, slack, _ in rows):
        raise ValueError("a public endpoint is not strict at the plotting precision")

    fs.setup()
    fig = fs.plt.figure(figsize=(fs.WIDTH, 9.2), constrained_layout=True)
    grid = fig.add_gridspec(2, 1, height_ratios=[0.82, 1.4], hspace=0.12)
    top = fig.add_subplot(grid[0])
    bottom = fig.add_subplot(grid[1])
    draw_proof(top, rows[0][1])

    positions = list(range(len(rows)))[::-1]
    values = [float(slack) for _, _, slack, _ in rows]
    bottom.barh(positions, values, color=[color for _, _, _, color in rows], height=0.6)
    bottom.set_xscale("log")
    bottom.set_yticks(positions)
    bottom.set_yticklabels(
        [f"{label}\n{decimal(endpoint)}" for label, endpoint, _, _ in rows], fontsize=11.5)
    for y, value in zip(positions, values):
        bottom.text(value * 1.25, y, f"{value:.2e}", va="center", fontsize=11)
    bottom.set_xlim(1e-15, 1e-10)
    bottom.set_xticks([1e-15, 1e-14, 1e-13, 1e-12, 1e-11, 1e-10])
    bottom.tick_params(axis="x", labelsize=11)
    bottom.set_xlabel("numerical slack at each proved endpoint", fontsize=12, labelpad=8)
    bottom.set_title("B. Current bounds: seven endpoints in six certificates",
                     fontsize=13, pad=14, loc="left")
    fig.supxlabel("Bars use 80-digit numerical evaluation; the Lean proofs use exact rationals.",
                  fontsize=10.5)
    path = fs.save(fig, "ch33-certificates.png")
    print(path)
    for label, endpoint, slack, _ in rows:
        print(f"{label}: endpoint={decimal(endpoint)}, slack={mp.nstr(slack, 10)}")


if __name__ == "__main__":
    main()
