/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialParts
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Assembly
import PDE.Analysis.MeasureTheory.Measurability

/-!
# Auxiliary bounds for the charges of a mode

A charge of a mode is `σ |curl ∇u|² + c_s |∇u|² + c_v |u|²`, and the charge stage needs its sign, a
crude bound and its integrability. The bound is
`Breakdown.CertCell.Assembly.Internal.ChargeAux.splitCharge_le`: for `σ, c_s, c_v ≥ 0` the charge of
a vector `U` of twelve entries is at most `(27 σ + c_s + c_v) ∑ |U_j|²`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsChargeCore` uses
`Breakdown.CertCell.Assembly.Internal.ChargeAux.chargeY_integrable`, which follows from this bound.

## Motivation

The charge stage compares, mode by mode, sums of charges of the form
`σ |curl ∇u|² + c_s |∇u|² + c_v |u|²` with the entry charges of the cell and integrates them
over the cell. This module holds the elementary facts that these steps need: signs, a crude
bound, continuity and integrability. It serves the cell layer (question `unforced`), in the
charge stage of the potential stage.

## The idea

A mode at a point is a vector `U` of twelve complex numbers, nine for the gradient and three
for the velocity. The square of the curl is at most 27 times the square of the gradient
(each component of the curl is a sum of entries with coefficients of absolute value at most
one). So a charge with nonnegative coefficients is nonnegative and at most
`(27 σ + c_s + c_v) |U|²`, and it is continuous in `U`. If the entries of a field `Y` of such
vectors are measurable and `r |Y|²` is integrable, then `r` times the charge of `Y` is
integrable. The coefficients of the group charges are nonnegative by the conditions of the
potential stage.

## Main results

* **general lemma** `Breakdown.CertCell.Assembly.Internal.ChargeAux.splitCharge_le`: for
  `σ, c_s, c_v ≥ 0`, `splitCharge σ c_s c_v` of the velocity and gradient parts of `U` is at
  most `(27 σ + c_s + c_v) ∑ |U_j|²`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ChargeAux.chargeY_integrable`: for a
  measure on which `r ≥ 0` almost everywhere, measurable entries of `Y` and `r |Y|²`
  integrable, `r splitCharge(Y)` is integrable.
* **all** `Breakdown.CertCell.Assembly.groupCoeffs` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Assembly`),
  `Breakdown.CertCell.Assembly.Internal.ChargeAux.high_nonneg`: under `PotentialConditions` the
  three coefficients of the charge of a group and the constants `highStrain`, `highGrad` are
  nonnegative.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ChargeAux.longFactor_pos`: if
  `longBalance > 0`, then `longFactor` is positive at every label.

There are 6 further lemmas: `splitCharge_nonneg`, `kappa_nonneg`, `cnormSq_nonneg'`,
`alternatingSymbol_abs_le`, `profile_aemeasurable` and `splitCharge_continuous`.

## Relations

The module uses the definitions of `NavierStokes.Unforced.CertCell.AssemblyPotentialParts`
and `Breakdown.CertCell.Assembly.splitCharge`. Its lemmas are used by
`NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsChargePartsCore` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsChargeCore`.

The module uses the shared lemma `Breakdown.CertCell.Assembly.gradOf_velOf_cnormSq` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Assembly`.

The module uses the shared lemmas `Breakdown.curl_cnormSq_le` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

## What stays open

Nothing: the lemmas are proved as stated. The signs of the coefficients come from
`PotentialConditions`, which is a hypothesis.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

namespace ChargeAux

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

variable {k : ℕ} {C : Type} {nE nM : ℕ}

/-- For `σc, cs, cv ≥ 0`, `splitCharge σc cs cv (velOf U) (gradOf U) ≤ (27 * σc + cs + cv) * ∑ j, ‖U
j‖ ^ 2`. -/
theorem splitCharge_le (σc cs cv : ℝ) (hσ : 0 ≤ σc) (hs : 0 ≤ cs) (hv : 0 ≤ cv) (U : Fin 12 → ℂ) :
    splitCharge σc cs cv (velOf U) (gradOf U) ≤ (27 * σc + cs + cv) * ∑ j, ‖U j‖ ^ 2 := by
  unfold splitCharge
  have e := gradOf_velOf_cnormSq U
  have hg := cnorm_nonneg (gradOf U)
  have hv' := cnorm_nonneg (velOf U)
  have hc := curl_cnormSq_le (gradOf U)
  have h1 : σc * cnormSq (curlOfGrad (gradOf U)) ≤ 27 * σc * ∑ j, ‖U j‖ ^ 2 := by
    rw [← e]
    nlinarith
  have h2 : cs * cnormSq (gradOf U) ≤ cs * ∑ j, ‖U j‖ ^ 2 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left (by linarith) hs
  have h3 : cv * cnormSq (velOf U) ≤ cv * ∑ j, ‖U j‖ ^ 2 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left (by linarith) hv
  linarith

/-- If `r ∑ⱼ |Y p j|²` is integrable for a measure `μ` on the `(r, z)` plane, so is
`r * splitCharge σc cs cv (velOf (Y p)) (gradOf (Y p))`. Here `σc, cs, cv ≥ 0`, the entries of `Y`
are measurable, and `r ≥ 0` almost everywhere for `μ`. -/
theorem chargeY_integrable (μ : Measure (ℝ × ℝ)) (Y : ℝ × ℝ → Fin 12 → ℂ) (σc cs cv : ℝ) (hσ : 0 ≤ σc)
    (hs : 0 ≤ cs) (hv : 0 ≤ cv) (hY : ∀ j, AEStronglyMeasurable (fun p => Y p j) μ)
    (hI : Integrable (fun p => p.1 * ∑ j, ‖Y p j‖ ^ 2) μ) (hpos : ∀ᵐ p ∂μ, 0 ≤ p.1) :
    Integrable (fun p => p.1 * splitCharge σc cs cv (velOf (Y p)) (gradOf (Y p))) μ := by
  refine Integrable.mono' (hI.const_mul (27 * σc + cs + cv)) ?_ ?_
  · exact (continuous_fst.aemeasurable.mul ((splitCharge_continuous σc cs cv).measurable.comp_aemeasurable
      (aemeasurable_pi_of_forall_aestronglyMeasurable μ Y hY))).aestronglyMeasurable
  · filter_upwards [hpos] with p hp
    have h0 := splitCharge_nonneg hσ hs hv (velOf (Y p)) (gradOf (Y p))
    have h1 := splitCharge_le σc cs cv hσ hs hv (Y p)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp h0)]
    calc p.1 * splitCharge σc cs cv (velOf (Y p)) (gradOf (Y p))
        ≤ p.1 * ((27 * σc + cs + cv) * ∑ j, ‖Y p j‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hp
      _ = _ := by ring

theorem high_nonneg (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R) {states : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop} (hP : PotentialConditions D R A P states) (K : Fin D.mesh.count) :
    0 ≤ (P.potential K).highStrain ∧ 0 ≤ (P.potential K).highGrad := by
  obtain ⟨-, -, -, -, -, -, h1, h2⟩ := (hP.cell_conditions.model_split K).errors_nonneg
  exact ⟨le_trans h1 (hP.high_ge K).1, le_trans h2 (hP.high_ge K).2⟩

/-- If `longBalance > 0`, then `longFactor` is positive at every label. -/
theorem longFactor_pos {V : Type} (P : PotentialData V) (h : 0 < P.longBalance) (ι : ℤ × ℤ) :
    0 < longFactor P ι := by
  unfold longFactor
  split_ifs
  · exact h
  · positivity

end ChargeAux

end Internal

end Assembly

end CertCell

end Breakdown
