# generator of Profile/ResidualFactorTables.lean
import sys
import os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, *(['..'] * 7))
BOUNDS = os.environ.get('RESIDUAL_BOUNDS', os.path.join(HERE, 'bounds'))
sys.path.insert(0, HERE)
from residual_tables import FACT
from residual_program import APPROX

ARR = {"rad": "aR", "pol": "bP", "sw": "aS", "pr": "aP"}
# exact forms in exactNodeVars, with the velocity table names
EXACT = {
 0: "(B.velocityTrig 0).eval β θ", 1: "(B.velocityTrig 0).dβ.eval β θ",
 2: "(B.velocityTrig 0).dβ.dβ.eval β θ", 3: "(B.velocityTrig 0).dθ.eval β θ",
 4: "(divSinβ (B.velocityTrig 0)).eval β θ", 5: "(divSinβ (B.velocityTrig 0)).dθ.eval β θ",
 6: "(radialDθDivSinβθ B.velocityTrig).eval β θ", 7: "(radialDθDivSinβθ B.velocityTrig).dθ.eval β θ",
 8: "(B.velocityTrig 1).eval β θ", 9: "(B.velocityTrig 1).dβ.eval β θ",
 10: "(B.velocityTrig 1).dβ.dβ.eval β θ", 11: "(B.velocityTrig 1).dθ.eval β θ",
 12: "(polarDivSinβθ B.velocityTrig).eval β θ", 13: "(polarDivSinβθ B.velocityTrig).dθ.eval β θ",
 14: "(polarDivSinβθ B.velocityTrig).dθ.dθ.eval β θ",
 15: "(B.velocityTrig 2).eval β θ", 16: "(B.velocityTrig 2).dβ.eval β θ",
 17: "(B.velocityTrig 2).dβ.dβ.eval β θ", 18: "(B.velocityTrig 2).dθ.eval β θ",
 19: "(swirlDivSinθ B.velocityTrig).eval β θ", 20: "(swirlDivSinβθ B.velocityTrig).eval β θ",
 21: "(swirlDivSinβθ B.velocityTrig).dθ.eval β θ", 22: "(swirlDivSinβθ B.velocityTrig).dθ.dθ.eval β θ",
 23: "B.pressureTrig.eval β θ", 24: "B.pressureTrig.dβ.eval β θ", 25: "B.pressureTrig.dθ.eval β θ",
}

def simps(t):
    e, tb = EXACT[t], tab(t, ARR)
    out = [d for d in ("radialDθDivSinβθ", "polarDivSinβθ", "swirlDivSinθ", "swirlDivSinβθ") if d in e]
    out.append({"rad": "h0", "pol": "h1", "sw": "h2", "pr": "hp"}[FACT[t][2]])
    if ".dβ" in tb: out.append("← map_dβ")
    if ".dθ" in tb: out.append("← map_dθ")
    if "divSinβ" in tb: out.append("← map_divSinβ")
    if "divSinθ" in tb: out.append("← map_divSinθ")
    return ", ".join(out)

def addsimps(t):
    tb = tab(t, ARR)
    out = ["polarTable_add"]
    if ".dβ" in tb: out.append("dβ_add")
    if ".dθ" in tb: out.append("dθ_add")
    if "divSinβ" in tb: out.append("divSinβ_add")
    if "divSinθ" in tb: out.append("divSinθ_add")
    out += ["eval_add", "add_sub_cancel_left"]
    return ", ".join(out)

def tab(t, arrs):
    data = FACT[t][2]
    return APPROX[t][1].format(a=arrs[data])

def gen():
    o = []
    o.append("""/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualProgram
public import NavierStokes.Nonuniqueness.Profile.ResidualAssembly
public import NavierStokes.Nonuniqueness.Profile.CandidateTrig

/-!
# The factor tables of the residual as one family

The 26 factor tables of the node formula, for rational coefficient arrays of the radial, polar,
swirl and pressure components, form one family indexed by the factor (`residualFactorTable`),
each with its own degrees. The whole family has the properties that the program and the
candidate need: the packed factor rows are within `2 ^ -156` of the tables with the stored
modes (`abs_approxEval_residualFactorTable_sub_le`); the factor values of a candidate with
these arrays are the evaluations of the tables, with the overwritten polar array
(`exactNodeVars_eq_residualFactorTable`); and changing the arrays changes each factor by at most
the `ℓ¹` norm of the factor table of the changes (`abs_eval_residualFactorTable_add_sub_le`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig

variable {M : ℕ}

theorem CompactifiedTrig.polarTable_add {L : ℕ} {R : Type} [Field R]
    (a b : Fin (M + 1) → Fin L → R) : polarTable (a + b) = polarTable a + polarTable b := by
  simp only [polarTable, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

theorem CompactifiedTrig.radialTable_add {L : ℕ} {R : Type} [Field R]
    (a b : Fin M → Fin L → R) : radialTable (a + b) = radialTable a + radialTable b := by
  simp only [radialTable, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

theorem CompactifiedTrig.swirlTable_add {L : ℕ} {R : Type} [Field R]
    (a b : Fin M → Fin L → R) : swirlTable (a + b) = swirlTable a + swirlTable b := by
  simp only [swirlTable, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

theorem CompactifiedTrig.pressureTable_add {L : ℕ} {R : Type} [Field R]
    (a b : Fin M → Fin L → R) : pressureTable (a + b) = pressureTable a + pressureTable b := by
  simp only [pressureTable, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

/-- The 26 factor tables of rational arrays in the order of the node formula, with their
degrees: radial `aR`, polar `bP`, swirl `aS` and pressure `aP`. -/
noncomputable def residualFactorTable (aR : Fin M → Fin 150 → ℚ) (bP : Fin (M + 1) → Fin 150 → ℚ)
    (aS aP : Fin M → Fin 150 → ℚ) (t : ℕ) : Σ Mβ Mθ : ℕ, TrigPoly2 Mβ Mθ ℚ :=
  match t with""")
    arrs = {"rad": "aR", "pol": "bP", "sw": "aS", "pr": "aP"}
    for t in range(26):
        o.append(f"  | {t} => ⟨_, _, {tab(t, arrs)}⟩")
    o.append("  | _ => ⟨0, 0, 0⟩\n")
    # (b)
    o.append("""set_option exponentiation.threshold 1024 in
/-- Every packed factor row is within `2 ^ -156` of its table with the stored modes. -/
theorem abs_approxEval_residualFactorTable_sub_le {N lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (hpol : PackedRows (M + 1) polRow) (hsw : PackedRows M swRow)
    (hpr : PackedRows M prRow) (j : ℕ) {n : ℕ} (hn : n < 613) {t : ℕ} (ht : t < 26) :
    |(residualFactorTable (rowArray M radRow) (rowArray (M + 1) polRow) (rowArray M swRow)
        (rowArray M prRow) t).2.2.approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j t) : ℝ) /
        2 ^ 244| ≤ 1 / 2 ^ 156 := by
  interval_cases t""")
    H = {"rad": "hrad", "pol": "hpol", "sw": "hsw", "pr": "hpr"}
    for t in range(26):
        beta = FACT[t][3]
        hm = "hM " if beta == "Q" else ""
        o.append(f"  · exact abs_approxEval_sub_residualFactorRow_{t} {hm}hRb {H[FACT[t][2]]} j hn")
    o.append("")
    # (c)
    o.append("""/-- The factor values of a candidate with rational arrays are the evaluations of the factor
tables, with the overwritten polar array. -/
theorem exactNodeVars_eq_residualFactorTable (B : CandidateCoefficients M 150)
    {aR aS aP : Fin M → Fin 150 → ℚ} (hR : B.radial = fun m l ↦ (aR m l : ℝ))
    (hS : B.swirl = fun m l ↦ (aS m l : ℝ)) (hP : B.pressure = fun m l ↦ (aP m l : ℝ))
    (β θ : ℝ) {t : ℕ} (ht : t < 26) :
    exactNodeVars B β θ (t + 4) =
      (residualFactorTable aR (polarOverwrite aR) aS aP t).2.2.eval β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 : B.velocityTrig 0 = (radialTable aR).map (algebraMap ℚ ℝ) := by
    rw [map_radialTable]
    simp only [eq_ratCast, CandidateCoefficients.velocityTrig, CandidateCoefficients.radialTrig,
      hR, Matrix.cons_val_zero]
  have h1 : B.velocityTrig 1 = (polarTable (polarOverwrite aR)).map (algebraMap ℚ ℝ) := by
    rw [map_polarTable]
    simp only [map_polarOverwrite]
    simp only [eq_ratCast, CandidateCoefficients.velocityTrig, CandidateCoefficients.polarTrig,
      CandidateCoefficients.overwrittenPolar_eq, hR, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h2 : B.velocityTrig 2 = (swirlTable aS).map (algebraMap ℚ ℝ) := by
    rw [map_swirlTable]
    simp only [eq_ratCast, CandidateCoefficients.velocityTrig, CandidateCoefficients.swirlTrig,
      hS, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hp : B.pressureTrig = (pressureTable aP).map (algebraMap ℚ ℝ) := by
    rw [map_pressureTable]
    simp only [eq_ratCast, CandidateCoefficients.pressureTrig, hP]
  interval_cases t""")
    arrsx = {"rad": "aR", "pol": "(polarOverwrite aR)", "sw": "aS", "pr": "aP"}
    for t in range(26):
        o.append(f"""  · change {EXACT[t]} =
      {tab(t, arrsx)}.eval β θ
    simp only [{simps(t)}]
    exact eval_map _ hf _ _ _""")
    o.append("")
    # (d)
    o.append("""/-- Changing the arrays by `ΔR`, `ΔP`, `ΔS` and `ΔA` changes each factor by at most the `ℓ¹`
norm of the factor table of the changes. -/
theorem abs_eval_residualFactorTable_add_sub_le (aR ΔR : Fin M → Fin 150 → ℚ)
    (bP ΔP : Fin (M + 1) → Fin 150 → ℚ) (aS ΔS aP ΔA : Fin M → Fin 150 → ℚ) (β θ : ℝ) {t : ℕ}
    (ht : t < 26) :
    |(residualFactorTable (aR + ΔR) (bP + ΔP) (aS + ΔS) (aP + ΔA) t).2.2.eval β θ -
        (residualFactorTable aR bP aS aP t).2.2.eval β θ| ≤
      (residualFactorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm := by
  interval_cases t""")
    ADD = {"rad": "radialTable_add", "pol": "polarTable_add", "sw": "swirlTable_add",
           "pr": "pressureTable_add"}
    for t in range(26):
        data = FACT[t][2]
        tb = tab(t, ARR)
        lst = [ADD[data]]
        if ".dβ" in tb: lst.append("dβ_add")
        if ".dθ" in tb: lst.append("dθ_add")
        if "divSinβ" in tb: lst.append("divSinβ_add")
        if "divSinθ" in tb: lst.append("divSinθ_add")
        lst += ["eval_add", "add_sub_cancel_left"]
        sumarrs = {"rad": "(aR + ΔR)", "pol": "(bP + ΔP)", "sw": "(aS + ΔS)", "pr": "(aP + ΔA)"}
        darrs = {"rad": "ΔR", "pol": "ΔP", "sw": "ΔS", "pr": "ΔA"}
        o.append(f"""  · change |{tab(t, sumarrs)}.eval β θ -
        {tab(t, ARR)}.eval β θ| ≤
      {tab(t, darrs)}.l1Norm
    simp only [{", ".join(lst)}]
    exact abs_eval_le_l1Norm _ _ _""")
    o.append("\nend NavierStokes.SpectralProfile\n")
    return "\n".join(o)

if __name__ == "__main__":
    open(sys.argv[1], "w").write(gen())
