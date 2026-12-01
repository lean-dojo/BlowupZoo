/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.PatchModeWeak
import PDE.Analysis.MeasureTheory.IntervalIntegral
import PDE.Analysis.Topology.Continuity

/-!
# A quadratic form in the traces on a patch is bounded by the velocity on the patch

On a patch `[ρ₁, ρ₂] × [0, h]` of the half plane, a quadratic form in the traces on `z = 0` of the
axial velocity mode is at most the square of a weighted `L²` norm of the velocity mode on the patch.
`Breakdown.CertCell.Bridge.patchCredit` derives this, `PatchCreditHolds`, from the bound for one
test function, `PatchTraceBoundHolds`, and the algebraic statement
`Coupling.InverseFormCreditHolds`. The step from one test function to finitely many uses that the
trace is linear in the test function. `NavierStokes.Unforced.CertCell.CellLayerPartProofs` uses the
theorem.

## Motivation

A patch is a rectangle `[ρ₁, ρ₂] × [0, h]` of the half plane that sits on the plane `z = 0`.
For each patch the cell layer uses one inequality: a quadratic form in the traces of the
axial velocity mode on `z = 0`, tested with finitely many functions, is at most the weighted
`L²` norm of the velocity mode on the patch. This module derives that matrix inequality from
the bound for one test function. It serves the coupling entries of the cell layer
(question `unforced`).

## The idea

`patchTrace ξ v G ρ₁ ρ₂ h φ` is the integral over `[ρ₁, ρ₂]` of the trace on `z = 0` of the
axial component of the mode `ξ` of `v`, times `φ(r, 0) r`. For a Lipschitz `φ` that vanishes
on the two sides and on the top of the patch, the trace bound says
`|patchTrace φ|² ≤ A · ∫ patchGradSq ξ₂ φ / b · r`, with `A` the integral over the patch of
`b |mode|² r` and `b` a weight between two positive constants. The trace is linear in `φ`.
For test functions `φ₁, ..., φ_N` and a positive definite matrix `Gp` that dominates the
second factor on their span, this gives `|c* t|² ≤ A · c* Gp c` for the vector `t` of traces
and all `c`. An abstract lemma on positive definite forms then gives `t* Gp⁻¹ t ≤ A`.

## Main results

* **all** `Breakdown.CertCell.Bridge.patchCredit`: the proposition `PatchCreditHolds` follows
  from `Coupling.InverseFormCreditHolds` and `PatchTraceBoundHolds`. For a perturbation whose
  symmetries contain the flip, a patch with `0 < ρ₁ < ρ₂`, `h > 0`, a measurable weight `b`
  between positive bounds, Lipschitz test functions that vanish on `r = ρ₁`, `r = ρ₂` and
  `z = h`, and a positive definite `Gp` that dominates `∫ patchGradSq / b · r` on their span,
  the form of `Gp⁻¹` at the vector of patch traces is at most the integral over the patch of
  `b · |modeVel (flipLabel ξ) v|² · r`.
* **all** `Breakdown.CertCell.Bridge.Internal.PatchCreditLinks.upperTrace_integrableOn`: for a
  perturbation, the trace `r ↦ upperTrace (planeVel ξ v 2 r) (planeVelHeight ξ G 2 r) h` is
  integrable on `[ρ₁, ρ₂]` when `0 < ρ₁ ≤ ρ₂` and `h > 0`.

## Relations

The statement and `patchTrace` are defined in
`NavierStokes.Unforced.CertCell.BridgeStatements`, and
`Breakdown.CertCell.Coupling.InverseFormCreditHolds` in
`NavierStokes.Unforced.CertCell.CouplingStatements`. The trace bound is proved in
`NavierStokes.Unforced.CertCell.PatchTraceBound`, and the module imports
`NavierStokes.Unforced.CertCell.PatchModeWeak`.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` uses the end theorem.

The module uses the shared lemmas `PDE.Analysis.exists_lipschitzWith_sum_conj_mul_ofReal` of
`PDE.Analysis.Topology.Continuity`, and `PDE.Analysis.intervalIntegrable_mul_lipschitzWith_mul_id`
of `PDE.Analysis.MeasureTheory.IntervalIntegral`.

## What stays open

The theorem is an implication from the trace bound and an algebraic statement, both proved
in other modules. The matrix `Gp` and its domination property are hypotheses on data; the
conditions on a patch entry supply them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal ComplexOrder
open MeasureTheory Set Filter Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace Internal.PatchCreditLinks

/-- For a perturbation, the trace `r ↦ upperTrace (planeVel ξ v 2 r) (planeVelHeight ξ G 2 r) h` is
integrable on `[ρ₁, ρ₂]` when `0 < ρ₁ ≤ ρ₂` and `h > 0`. -/
theorem upperTrace_integrableOn {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (ξ : ℤ × ℤ) {ρ₁ ρ₂ h : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hh : 0 < h) :
    IntegrableOn (fun r => upperTrace (planeVel ξ v 2 r) (planeVelHeight ξ G 2 r) h) (Icc ρ₁ ρ₂) := by
  set k : ℝ × ℝ → ℂ := fun p => planeVelHeight ξ G 2 p.1 p.2 * ((1 - p.2 / h : ℝ) : ℂ) -
    planeVel ξ v 2 p.1 p.2 / (h : ℂ) with hk
  set R := ρ₂ + h + 1 with hR
  have hS : MeasurableSet (Icc ρ₁ ρ₂ ×ˢ Icc (0 : ℝ) h) := measurableSet_Icc.prod measurableSet_Icc
  have hbox : Icc ρ₁ ρ₂ ×ˢ Icc (0 : ℝ) h ⊆ Icc ρ₁ R ×ˢ Icc (-R) R := fun p hp =>
    ⟨⟨hp.1.1, by linarith [hp.1.2, hR]⟩, by linarith [hp.2.1, hp.2.2, hR, hρ₁, hρ, hh],
      by linarith [hp.2.1, hp.2.2, hR, hρ₁, hρ, hh]⟩
  have hfin : IsFiniteMeasure (volume.restrict (Icc ρ₁ R ×ˢ Icc (-R) R)) :=
    isFiniteMeasure_restrict.2 (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have iH : IntegrableOn (fun p : ℝ × ℝ => planeVelHeight ξ G 2 p.1 p.2) (Icc ρ₁ ρ₂ ×ˢ Icc (0 : ℝ) h) :=
    IntegrableOn.mono_set ((planeHeight_memLp hv ξ (R := R) hρ₁).integrable (by norm_num)) hbox
  have iU : IntegrableOn (fun p : ℝ × ℝ => planeVel ξ v 2 p.1 p.2) (Icc ρ₁ ρ₂ ×ˢ Icc (0 : ℝ) h) :=
    IntegrableOn.mono_set ((planeVel_memLp hv ξ 2 (R := R) hρ₁).integrable (by norm_num)) hbox
  have ik : IntegrableOn k (Icc ρ₁ ρ₂ ×ˢ Icc (0 : ℝ) h) := by
    refine Integrable.sub ?_ (iU.div_const _)
    refine iH.mul_bdd (c := 1) (Complex.continuous_ofReal.comp (by fun_prop :
      Continuous fun p : ℝ × ℝ => 1 - p.2 / h)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun p hp => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have e1 : p.2 / h ≤ 1 := (div_le_one hh).2 hp.2.2
    have e2 : 0 ≤ p.2 / h := div_nonneg hp.2.1 hh.le
    constructor <;> linarith
  have ik' : Integrable k ((volume.restrict (Icc ρ₁ ρ₂)).prod (volume.restrict (Icc (0 : ℝ) h))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ik
  refine (ik'.integral_prod_left.neg).congr (Eventually.of_forall fun r => ?_)
  simp only [Pi.neg_apply, upperTrace, hk]
  rw [intervalIntegral.integral_of_le hh.le, ← integral_Icc_eq_integral_Ioc]

end Internal.PatchCreditLinks

open Internal.PatchCreditLinks in
/-- The proposition `PatchCreditHolds` follows from `Coupling.InverseFormCreditHolds` and
`PatchTraceBoundHolds`. For a perturbation whose symmetries contain the flip, a patch with
`0 < ρ₁ < ρ₂`, `h > 0`, a measurable weight `b` between positive bounds, Lipschitz test functions
that vanish on `r = ρ₁`, `r = ρ₂` and `z = h`, and a positive definite `Gp` that dominates
`∫ patchGradSq / b · r` on their span, the form of `Gp⁻¹` at the vector of patch traces is at most
the integral over the patch of `b · |modeVel (flipLabel ξ) v|² · r`. -/
theorem patchCredit (hG : Coupling.InverseFormCreditHolds) (hT : PatchTraceBoundHolds) :
    PatchCreditHolds := by
  intro Γ P v G H g hv hflip ξ ρ₁ ρ₂ h b N φ K Gp hρ₁ hρ hh hbm hb0 hb1 hφ hside htop hGp hE
  set u : ℝ → ℂ := fun r => upperTrace (planeVel ξ v 2 r) (planeVelHeight ξ G 2 r) h with hu
  have hui : IntegrableOn u (Icc ρ₁ ρ₂) := upperTrace_integrableOn hv ξ hρ₁ hρ.le hh
  set A : ℝ := ∫ p in patch ρ₁ ρ₂ h, b p * cnormSq (modeVel (flipLabel ξ) v 0 (planePoint p)) * p.1 with hA
  obtain ⟨b₀, hb₀, hbb₀⟩ := hb0
  have hS : MeasurableSet (patch ρ₁ ρ₂ h) := measurableSet_Icc.prod measurableSet_Icc
  have hA0 : 0 ≤ A := by
    refine setIntegral_nonneg hS fun p hp => ?_
    have hbp : 0 < b p := lt_of_lt_of_le hb₀ (hbb₀ p)
    have hr : 0 ≤ p.1 := by linarith [hp.1.1]
    have hc : 0 ≤ cnormSq (modeVel (flipLabel ξ) v 0 (planePoint p)) := by
      unfold cnormSq
      positivity
    exact mul_nonneg (mul_nonneg hbp.le hc) hr
  refine hG Gp _ A hGp hA0 fun c => ?_
  set ψ : ℝ × ℝ → ℂ := fun p => ∑ i, (starRingEnd ℂ) (c i) * (φ i p : ℂ) with hψ
  have hlin : star c ⬝ᵥ (fun i => patchTrace ξ v G ρ₁ ρ₂ h (fun p => (φ i p : ℂ))) =
      patchTrace ξ v G ρ₁ ρ₂ h ψ := by
    have e : ∀ r : ℝ, u r * ψ (r, 0) * (r : ℂ) =
        ∑ i, (starRingEnd ℂ) (c i) * (u r * (φ i (r, 0) : ℂ) * (r : ℂ)) := by
      intro r
      rw [hψ, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have e2 : patchTrace ξ v G ρ₁ ρ₂ h ψ = ∫ r in ρ₁..ρ₂, u r * ψ (r, 0) * (r : ℂ) := rfl
    rw [e2]
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (intervalIntegrable_mul_lipschitzWith_mul_id hρ.le hui (hφ i)).const_mul _]
    simp only [dotProduct, Pi.star_apply, intervalIntegral.integral_const_mul]
    rfl
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_sum_conj_mul_ofReal φ hφ c Finset.univ
  have hside' : ∀ z, ψ (ρ₁, z) = 0 ∧ ψ (ρ₂, z) = 0 := fun z => by
    simp [hψ, (hside _ z).1, (hside _ z).2]
  have htop' : ∀ r, ψ (r, h) = 0 := fun r => by
    simp [hψ, htop _ r]
  have hb : ‖patchTrace ξ v G ρ₁ ρ₂ h ψ‖ ^ 2 ≤
      A * ∫ p in patch ρ₁ ρ₂ h, patchGradSq ξ.2 ψ p / b p * p.1 :=
    hT Γ P v G H g hv hflip ξ ρ₁ ρ₂ h b ψ K' hρ₁ hρ hh hbm ⟨b₀, hb₀, hbb₀⟩ hb1 hK' hside' htop'
  rw [hlin]
  exact hb.trans (mul_le_mul_of_nonneg_left (hE c) hA0)

end Bridge

end CertCell

end Breakdown
