# generator of the residual program module (generic in N, M, the beta literal and the data rows)
import os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, *(['..'] * 7))
BOUNDS = os.environ.get('RESIDUAL_BOUNDS', os.path.join(HERE, 'bounds'))
FACT = [
 # idx name data beta theta
 (0, "U0", "rad", "Sin", "radialId"), (1, "dbU0", "rad", "DCos", "radialId"),
 (2, "dbbU0", "rad", "DDSin", "radialId"), (3, "dtU0", "rad", "Sin", "radialDθ"),
 (4, "qU0", "rad", "Q", "radialId"), (5, "dtqU0", "rad", "Q", "radialDθ"),
 (6, "RDD", "rad", "Q", "radialQ"), (7, "dtRDD", "rad", "Q", "radialDθQ"),
 (8, "U1", "pol", "Sin", "polarId"), (9, "dbU1", "pol", "DCos", "polarId"),
 (10, "dbbU1", "pol", "DDSin", "polarId"), (11, "dtU1", "pol", "Sin", "polarDθ"),
 (12, "PDD", "pol", "Q", "polarQ"), (13, "dtPDD", "pol", "Q", "polarDθQ"),
 (14, "dttPDD", "pol", "Q", "polarDθDθQ"),
 (15, "U2", "sw", "Sin", "swirlId"), (16, "dbU2", "sw", "DCos", "swirlId"),
 (17, "dbbU2", "sw", "DDSin", "swirlId"), (18, "dtU2", "sw", "Sin", "swirlDθ"),
 (19, "SD", "sw", "Sin", "swirlQ"), (20, "SDD", "sw", "Q", "swirlQ"),
 (21, "dtSDD", "sw", "Q", "swirlDθQ"), (22, "dttSDD", "sw", "Q", "swirlDθDθQ"),
 (23, "P", "pr", "Cos", "pressureId"), (24, "dbP", "pr", "DSinNeg", "pressureId"),
 (25, "dtP", "pr", "Cos", "pressureDθ"),
]
# theta family: K kind, cp, cn, G kind, g
TH = {
 "radialId": ("conv", "1", "0", "Cos", "2 * k"), "radialDθ": ("conv", "0", "2 * k", "Sin", "2 * k"),
 "polarId": ("conv", "2 * k", "0", "Sin", "2 * k"), "polarDθ": ("conv", "4 * k ^ 2", "0", "Cos", "2 * k"),
 "radialQ": ("qcn", "0", "1", "Cos", "2 * k + 1"), "radialDθQ": ("qcn", "2 * k + 1", "0", "Sin", "2 * k + 1"),
 "polarQ": ("qcn", "1", "0", "Cos", "2 * k + 1"), "polarDθQ": ("qcn", "0", "2 * k + 1", "Sin", "2 * k + 1"),
 "polarDθDθQ": ("qcn", "0", "(2 * k + 1) ^ 2", "Cos", "2 * k + 1"),
 "swirlId": ("id", "1", "0", "Sin", "2 * k + 1"), "swirlDθ": ("id", "2 * k + 1", "0", "Cos", "2 * k + 1"),
 "swirlQ": ("swq", "1", "0", "Cos", "2 * k"), "swirlDθQ": ("swq", "0", "2 * k", "Sin", "2 * k"),
 "swirlDθDθQ": ("swq", "0", "4 * k ^ 2", "Cos", "2 * k"),
 "pressureId": ("id", "1", "0", "Cos", "2 * k"), "pressureDθ": ("id", "0", "2 * k", "Sin", "2 * k"),
}
KK = {"conv": ("840", "151", "thetaConvRow", "600"), "qcn": ("856", "150", "quotientConversionRow150", "600"),
      "swq": ("240", "150", "thetaSwirlRow", "0"), "id": ("240", "150", "thetaIdentityRow", "0")}
ROWS = {"rad": ("radRow", "M"), "pol": ("polRow", "(M + 1)"), "sw": ("swRow", "M"), "pr": ("prRow", "M")}

import textwrap


def _doc(text):
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    return textwrap.fill('/-- ' + '`'.join(parts) + '\u00a0-/', 100,
                         break_long_words=False, break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def spec_def(t):
    idx, name, data, beta, th = t
    kk, cp, cn, Gk, g = TH[th]
    w2, q2, krow, e = KK[kk]
    drow, Mp = ROWS[data]
    fcp = "fun _ ↦ " + cp if "k" not in cp else "fun k ↦ " + cp
    fcn = "fun _ ↦ " + cn if "k" not in cn else "fun k ↦ " + cn
    return (f"⟨{Mp.strip("()")}, betaCoef{beta} N M lit j, {drow}, {w2}, {q2}, {krow}, {e},\n"
            f"      {fcp}, {fcn}, fun k ↦ storedTheta{Gk}Row ({g})⟩")

def row_def(t):
    idx, name, data, beta, th = t
    kk, cp, cn, Gk, g = TH[th]
    w2, q2, krow, e = KK[kk]
    drow, Mp = ROWS[data]
    fcp = "fun _ ↦ " + cp if "k" not in cp else "fun k ↦ " + cp
    fcn = "fun _ ↦ " + cn if "k" not in cn else "fun k ↦ " + cn
    return (f"factorRow 224 150 {Mp} (betaBias M) (betaCoef{beta} N M lit j) {drow} {w2} {q2}\n"
            f"      {krow} {e} 352 613 (2 ^ 272) ({fcp}) ({fcn})\n"
            f"      (fun k ↦ slot (352 * 613) ({g}) theta{Gk}Literal)")

DEFS = """/-- The parameters of the packed evaluation (`factorRow`) of one factor: the number of data
rows, the `β` coefficients, the data rows, the width, count and rows of the conversion stage, its
shift, the two integer factors of the third stage and its node rows. -/
structure FactorSpec where
  /-- The number of data rows. -/
  rows : ℕ
  /-- The `β` coefficients of the data rows, biased by `betaBias`. -/
  coef : ℕ → ℕ
  /-- The data rows. -/
  data : ℕ → ℕ
  /-- The slot width of the conversion stage. -/
  width : ℕ
  /-- The number of slots of the conversion rows. -/
  count : ℕ
  /-- The conversion rows. -/
  conv : ℕ → ℕ
  /-- The shift after the conversion stage. -/
  shift : ℕ
  /-- The first integer factor of the third stage: node row `k` is weighted by `cp k - cn k`. -/
  cp : ℕ → ℕ
  /-- The second integer factor of the third stage, subtracted from `cp`. -/
  cn : ℕ → ℕ
  /-- The node rows of the third stage. -/
  node : ℕ → ℕ

/-- The parameters of the factor `t` (in the order of the node formula) at the `β` row `j`. -/
def residualFactorSpec (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) :
    FactorSpec :=
  match t with
{cases}
  | _ => ⟨0, fun _ ↦ 0, fun _ ↦ 0, 0, 0, fun _ ↦ 0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The packed values at the 613 nodes in `θ` of the factor `t` at the `β` row `j`. The
parameters are selected first and `factorRow` is applied outside the selection, so that each
factor's equation below is a check of the parameters only. -/
def residualFactorRow (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : ℕ :=
  factorRow 224 150 (residualFactorSpec N M lit radRow polRow swRow prRow j t).rows (betaBias M)
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).coef
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).data
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).width
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).count
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).conv
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).shift 352 613 (2 ^ 272)
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).cp
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).cn
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).node
"""

FACTOR_CONTRACTS = {0: 'Factor 0 selects radial sine coefficients, the 151-term radial conversion and even cosine '
    'nodes; the resulting row contains 613 θ-node slots of width 352.',
 1: 'Factor 1 selects radial first β-derivative coefficients, the 151-term radial conversion '
    'and even cosine nodes; the resulting row contains 613 θ-node slots of width 352.',
 2: 'Factor 2 selects radial second β-derivative coefficients, the 151-term radial conversion '
    'and even cosine nodes; the resulting row contains 613 θ-node slots of width 352.',
 3: 'Factor 3 selects radial sine coefficients and negative `2k` angular weights at even sine '
    'nodes; the resulting row contains 613 θ-node slots of width 352.',
 4: 'Factor 4 selects radial quotient β coefficients, the 151-term radial conversion and even '
    'cosine nodes; the resulting row contains 613 θ-node slots of width 352.',
 5: 'Factor 5 selects radial quotient β coefficients and negative `2k` angular weights at even '
    'sine nodes; the resulting row contains 613 θ-node slots of width 352.',
 6: 'Factor 6 selects radial quotient β coefficients and negative quotient-conversion weights '
    'at odd cosine nodes; the resulting row contains 613 θ-node slots of width 352.',
 7: 'Factor 7 selects radial quotient β coefficients and positive `2k+1` quotient-conversion '
    'weights at odd sine nodes; the resulting row contains 613 θ-node slots of width 352.',
 8: 'Factor 8 selects the extra-row polar sine coefficients and `2k` angular weights at even '
    'sine nodes; the resulting row contains 613 θ-node slots of width 352.',
 9: 'Factor 9 selects the extra-row polar first β derivative and `2k` angular weights at even '
    'sine nodes; the resulting row contains 613 θ-node slots of width 352.',
 10: 'Factor 10 selects the extra-row polar second β derivative and `2k` angular weights at '
     'even sine nodes; the resulting row contains 613 θ-node slots of width 352.',
 11: 'Factor 11 selects the extra-row polar sine coefficients and `4k²` angular weights at '
     'even cosine nodes; the resulting row contains 613 θ-node slots of width 352.',
 12: 'Factor 12 selects the extra-row polar quotient β coefficients and positive '
     'quotient-conversion weights at odd cosine nodes; the resulting row contains 613 θ-node '
     'slots of width 352.',
 13: 'Factor 13 selects the extra-row polar quotient β coefficients and negative `2k+1` '
     'quotient-conversion weights at odd sine nodes; the resulting row contains 613 θ-node '
     'slots of width 352.',
 14: 'Factor 14 selects the extra-row polar quotient β coefficients and negative `(2k+1)²` '
     'quotient-conversion weights at odd cosine nodes; the resulting row contains 613 θ-node '
     'slots of width 352.',
 15: 'Factor 15 selects swirl sine coefficients and identity conversion at odd sine nodes; the '
     'resulting row contains 613 θ-node slots of width 352.',
 16: 'Factor 16 selects swirl first β-derivative coefficients and identity conversion at odd '
     'sine nodes; the resulting row contains 613 θ-node slots of width 352.',
 17: 'Factor 17 selects swirl second β-derivative coefficients and identity conversion at odd '
     'sine nodes; the resulting row contains 613 θ-node slots of width 352.',
 18: 'Factor 18 selects swirl sine coefficients and `2k+1` derivative weights at odd cosine '
     'nodes; the resulting row contains 613 θ-node slots of width 352.',
 19: 'Factor 19 selects swirl sine coefficients and the sine-quotient conversion at even '
     'cosine nodes; the resulting row contains 613 θ-node slots of width 352.',
 20: 'Factor 20 selects swirl quotient β coefficients and the sine-quotient conversion at even '
     'cosine nodes; the resulting row contains 613 θ-node slots of width 352.',
 21: 'Factor 21 selects swirl quotient β coefficients and negative `2k` quotient weights at '
     'even sine nodes; the resulting row contains 613 θ-node slots of width 352.',
 22: 'Factor 22 selects swirl quotient β coefficients and negative `4k²` quotient weights at '
     'even cosine nodes; the resulting row contains 613 θ-node slots of width 352.',
 23: 'Factor 23 selects pressure cosine coefficients and identity conversion at even cosine '
     'nodes; the resulting row contains 613 θ-node slots of width 352.',
 24: 'Factor 24 selects pressure β-derivative coefficients and identity conversion at even '
     'cosine nodes; the resulting row contains 613 θ-node slots of width 352.',
 25: 'Factor 25 selects pressure cosine coefficients and negative `2k` derivative weights at '
     'even sine nodes; the resulting row contains 613 θ-node slots of width 352.'}


if __name__ == "__main__":
    import sys
    cases = "\n".join(f"  | {t[0]} => {spec_def(t)}" for t in FACT)
    out = DEFS.replace("{cases}", cases)
    for t in FACT:
        out += f"""
{_doc(FACTOR_CONTRACTS[t[0]])}theorem residualFactorRow_{t[0]} (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j {t[0]} =
      {row_def(t)} := by
  simp only [residualFactorRow, residualFactorSpec, storedTheta{TH[t[4]][3]}Row_eq]
"""
    print(out)
