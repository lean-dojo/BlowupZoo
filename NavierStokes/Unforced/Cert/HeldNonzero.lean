/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.ReadingEnergy
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.Lintegral
public import PDE.Analysis.Scalar.Inequalities

/-!
# The profile plus the perturbation is not zero, first form of a certificate

A weak profile must not vanish almost everywhere, but the fixed point argument gives the profile of
a certificate plus a small perturbation `v`. `Breakdown.Cert.heldNonzeroHolds_of` proves
`HeldNonzeroHolds` from `ReadingEnergyHolds`: for a certificate `d`, `p` in its box and a reading
`(v, G, H)` of a held solution at `p`, the field `d.profile p + v` is not almost everywhere zero.
The proof plays the clause `nontrivial` of the certificate against the size bound of a held
solution. `NavierStokes.Unforced.Cert.Main` uses the theorem and
`NavierStokes.Unforced.Cert.ExtendedHeldNonzero` the three lemmas.

## Motivation

A weak profile must not vanish almost everywhere. The fixed point argument produces the field
`W = W^a + v`, the approximate profile plus a small perturbation. Could the perturbation cancel
the profile? This module excludes it for the first form of a certificate. It serves the fixed
point argument that leads from a certificate to a weak profile (question `unforced`); the
chains certificate and cell reach it.

## The idea

Suppose `W^a + v = 0` almost everywhere. A continuously differentiable field has its
derivative as a weak gradient, and weak gradients of functions that agree almost everywhere
agree almost everywhere, so `∇W^a = -G` and `∫ |∇W^a|² = ∫ |G|²` over a period. The weight is
at least `w_*`, so `w_* ∫ |G|²` is at most the weighted energy of `v`, which is at most
`(2ε)²` by the size bound of a held solution. The clause `nontrivial` of the certificate says
`4ε²/w_* < ∫ |∇W^a|²`. This is a contradiction.

## Main results

* **all** `Breakdown.Cert.heldNonzeroHolds_of`: the proposition `HeldNonzeroHolds`. For every
  certificate `d` of the first form, every `p` in `d.box`, every held solution `(f, κ)` at `p`
  and every reading `(v, G, H)` of `freeInv (d.period p) f`, the field `d.profile p + v` is
  not zero almost everywhere on `ℝ × ℝ³`. Hypothesis: `ReadingEnergyHolds`.
* **general lemma** `Breakdown.Cert.Internal.HeldNonzero.periodLIntegral_matSq_eq`: if `W(σ)` is
  `C¹` for every `σ`, `(v, G, H)` is a reading and `W + v = 0` almost everywhere, then
  `∫ |∇W|² = ∫ |G|²` over a period.
* **general lemma** `Breakdown.Cert.Internal.HeldNonzero.weighted_lower`: for an admissible weight
  with lower bound `w₀`, `w₀ ∫ |G|² ≤ ∫ (|tr H|² + w |G|²)` over a period.
* **general lemma** `Breakdown.Cert.Internal.HeldNonzero.weighted_ne_top`: for a reading with
  `∫ |G|²` finite over a period, `∫ (|tr H|² + w |G|²)` is finite.

## Relations

The identity between the weighted energy of a reading and `energyW` is part of
`Breakdown.Cert.ReadingEnergyHolds`, proved in `NavierStokes.Unforced.Cert.ReadingEnergy`.
`Breakdown.certificate_orbit_proved` passes the theorem to the assembly, where
`Breakdown.Cert.sigmaProfileOfHeldHolds_of` consumes it.
`Breakdown.Cert.extendedHeldNonzeroHolds_of` reuses four of the lemmas for the extended form.

The module uses the shared lemma `Breakdown.Cert.Internal.isWeakGradient_of_contDiff` of
`NavierStokes.Unforced.Space.Calculus`.

The module uses the shared lemmas `PDE.Analysis.false_of_mul_le_of_lt_mul` of
`PDE.Analysis.Scalar.Inequalities`.

## What stays open

The inequality `nontrivial` is a clause of `Breakdown.IsCertificate`; it is a hypothesis on
the data. The statement says that the field is not zero; it gives no lower bound for it.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter Set

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.HeldNonzero

/-- If `W(σ)` is `C¹` for every `σ`, `(v, G, H)` is a reading and `W + v = 0` almost everywhere,
then `∫ |∇W|² = ∫ |G|²` over a period. -/
theorem periodLIntegral_matSq_eq {W : ℝ → Space → Space} (hW : ∀ σ, ContDiff ℝ 1 (W σ))
    {u : XX} {v : VelField} {G : GradField} {H : SecondField} (hr : IsReadingOf u v G H)
    (hz : ∀ᵐ z : ℝ × Space, W z.1 z.2 + v z.1 z.2 = 0) :
    periodLIntegral (fun σ y => matSq (fderiv ℝ (W σ) y)) =
      periodLIntegral (fun σ y => matSq (G σ y)) := by
  have hs : ∀ᵐ σ : ℝ, ∀ᵐ y : Space, W σ y + v σ y = 0 :=
    Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space)) hz
  have hσ : ∀ᵐ σ : ℝ, ∫⁻ y, ENNReal.ofReal (matSq (fderiv ℝ (W σ) y)) =
      ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) := by
    filter_upwards [hs, hr.weak_gradient] with σ h0 hg
    have hv : v σ =ᵐ[volume] fun y => -W σ y := by
      filter_upwards [h0] with y hy
      rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
      exact hy
    have hcol := fun i => col_ae hg
      (isWeakGradient_of_contDiff (hW σ).neg) hv i
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.2 hcol] with y hy
    simp only [matSq, hy, fderiv_fun_neg, neg_apply, norm_neg]
  unfold periodLIntegral
  exact lintegral_congr_ae (ae_restrict_of_ae hσ)

/-- For an admissible weight with lower bound `w₀`, `w₀ ∫ |G|² ≤ ∫ (|tr H|² + w |G|²)` over a
period. -/
theorem weighted_lower {w : Space → ℝ} {w₀ : ℝ} (hw : IsAdmissibleWeight w w₀)
    (G : GradField) (H : SecondField) :
    ENNReal.ofReal w₀ * periodLIntegral (fun σ y => matSq (G σ y)) ≤
      periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) := by
  obtain ⟨hw0, -, hlow, -⟩ := hw
  unfold periodLIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun σ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have hf : 0 ≤ matSq (G σ y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← ENNReal.ofReal_mul hw0.le]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_of_le (sq_nonneg _)
    (mul_le_mul_of_nonneg_right (hlow y) hf))

/-- For an admissible weight `w` and a reading `(v, G, H)` with `∫ |G|²` finite over a period,
`∫ (|tr H|² + w |G|²)` over a period is finite. -/
theorem weighted_ne_top {w : Space → ℝ} {w₀ : ℝ} (hw : IsAdmissibleWeight w w₀)
    {u : XX} {v : VelField} {G : GradField} {H : SecondField} (hr : IsReadingOf u v G H)
    (hB : periodLIntegral (fun σ y => matSq (G σ y)) ≠ ⊤) :
    periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) ≠ ⊤ := by
  obtain ⟨C, -, hC⟩ := Internal.ReadingEnergy.weight_bound hw
  have hslice : ∀ᵐ σ : ℝ,
      ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) ≤
        ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) +
          ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) := by
    filter_upwards [hr.trace_eq] with σ h3
    have ht := Internal.ReadingEnergy.trace_integral (Hs := H σ)
      (secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) h3
    have hti := ht.1
    have hte := ht.2
    have hm : AEMeasurable (fun y => ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2)) volume :=
      hti.aemeasurable.ennreal_ofReal
    have hnn : 0 ≤ᵐ[volume] fun y => ‖secondDerivTrace (H σ y)‖ ^ 2 := ae_of_all _ fun y => sq_nonneg _
    have hT : ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2) =
        ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hti hnn).symm.trans (congrArg ENNReal.ofReal hte)
    have hC0 : 0 ≤ C := (hC 0).1.trans (hC 0).2
    calc ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y))
        ≤ ∫⁻ y, (ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2) +
            ENNReal.ofReal C * ENNReal.ofReal (matSq (G σ y))) := by
          refine lintegral_mono fun y => ?_
          have hf : 0 ≤ matSq (G σ y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [← ENNReal.ofReal_mul hC0]
          refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
          exact (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_right (hC y).2 hf)
      _ = (∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2)) +
            ∫⁻ y, ENNReal.ofReal C * ENNReal.ofReal (matSq (G σ y)) := lintegral_add_left' hm _
      _ = ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) +
            ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) :=
        congrArg₂ (· + ·) hT (lintegral_const_mul' (ENNReal.ofReal C)
          (fun y => ENNReal.ofReal (matSq (G σ y))) ENNReal.ofReal_ne_top)
  have hGm : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (matSq (G z.1 z.2))) volume :=
    (continuous_entrySq.comp_aestronglyMeasurable
      hr.measurable_gradient).aemeasurable.ennreal_ofReal
  rw [Measure.volume_eq_prod] at hGm
  have hb : AEMeasurable (fun σ : ℝ => ∫⁻ y, ENNReal.ofReal (matSq (G σ y)))
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    hGm.lintegral_prod_right'.restrict
  have ha : ∫⁻ σ in Icc (0 : ℝ) 1,
      ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) ≠ ⊤ := by
    rw [lintegral_Icc_coe_addCircle (fun t => ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2)),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_secondSq u)
        (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hle : periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) ≤
      ∫⁻ σ in Icc (0 : ℝ) 1,
        (ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) +
          ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (matSq (G σ y))) :=
    lintegral_mono_ae (ae_restrict_of_ae hslice)
  have hsplit : ∫⁻ σ in Icc (0 : ℝ) 1,
        (ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) +
          ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (matSq (G σ y))) =
      (∫⁻ σ in Icc (0 : ℝ) 1,
        ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2)) +
        ENNReal.ofReal C * ∫⁻ σ in Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) :=
    (lintegral_add_right' (fun σ : ℝ =>
        ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2))
      (hb.const_mul (ENNReal.ofReal C))).trans
      (congrArg _ (lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top))
  refine ne_top_of_le_ne_top ?_ (hle.trans_eq hsplit)
  exact ENNReal.add_ne_top.2 ⟨ha, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB⟩

end Internal.HeldNonzero

open Internal.HeldNonzero

theorem heldNonzeroHolds_of (h : ReadingEnergyHolds) : HeldNonzeroHolds := by
  intro k d hd p hp f κ hs v G H hr hz
  have hw : IsAdmissibleWeight d.weightFn d.weight :=
    ⟨hd.weight_pos, hd.weightFn_measurable, hd.weightFn_lower, d.weightMax, hd.weightFn_upper⟩
  obtain ⟨he, -, -⟩ := h _ _ hw _ v G H hr
  have hW : ∀ σ, ContDiff ℝ 1 (d.profile p σ) := fun σ =>
    (hd.profile_smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).of_le
      (by norm_num)
  have h5 := hd.nontrivial p hp
  rw [periodLIntegral_matSq_eq hW hr hz] at h5
  have hq : 0 ≤ 4 * d.sizeBound ^ 2 / d.weight := by
    have := hd.weight_pos
    positivity
  have hBt : periodLIntegral (fun σ y => matSq (G σ y)) ≠ ⊤ := by
    intro hB
    rw [hB, ENNReal.toReal_top] at h5
    linarith
  have hAt := weighted_ne_top hw hr hBt
  have hlow := ENNReal.toReal_mono hAt (weighted_lower hw G H)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.weight_pos.le] at hlow
  unfold weightedEnergy at he
  have hκ : 0 ≤ ∑ i, κ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : energyW d.weightFn (freeInv (d.period p) f) + ∑ i, κ i ^ 2 ≤ (2 * d.sizeBound) ^ 2 :=
    (Real.sqrt_le_iff.1 (show Real.sqrt (energyW d.weightFn (freeInv (d.period p) f) + ∑ i, κ i ^ 2)
      ≤ 2 * d.sizeBound from hs.size)).2
  rw [div_lt_iff₀ hd.weight_pos] at h5
  exact false_of_mul_le_of_lt_mul hlow he h2 hκ h5

end Breakdown.Cert
