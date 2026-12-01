/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.Weak.ConstOfWeakDeriv
import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The trace formula from above does not depend on the height of the strip

A function with an integrable weak derivative is almost everywhere a constant plus the primitive of
the derivative, so the trace formula from above gives the same value for every height of the strip.
`Breakdown.CertCell.Bridge.traceHeight` proves `TraceHeightHolds`: if `0 < h ≤ h'` and
`HasWeakDerivOn f fz (-(2 * h')) (2 * h')`, then `upperTrace f fz h = upperTrace f fz h'`.
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` use it.

## Motivation

The cell layer reads the value of a mode on the plane `z = 0` from an integral over a strip of
height `h` above the plane. Cells have different heights, so the value must not depend on `h`.
This module proves this for a function with a weak derivative. It serves the bridge between
the fields of a perturbation and the cell data in the cell layer (question `unforced`).

## The idea

Let `f` have the weak derivative `fz` on `(-2h', 2h')`, both integrable. Then `f` is almost
everywhere equal to `c + ∫ fz` from `-2h'` to the point, for a constant `c`. This is a lemma
of the folder `Weak` on real functions with an integrable weak derivative, applied to the
real and the imaginary part. For a function `F(z) = F₀ + ∫₀ᶻ g` the theorem of Fubini gives
`∫₀ʰ ∫₀ᶻ g = ∫₀ʰ g(s)(h - s) ds`, and so `upperTrace F g h = F₀` for every `h > 0`. Hence
`upperTrace f fz k` is the value at zero of the continuous representative of `f`, for every
`0 < k ≤ h'`.

## Main results

* **general lemma** `Breakdown.CertCell.Bridge.traceHeight`: the proposition `TraceHeightHolds`. If
  `0 < h ≤ h'` and `HasWeakDerivOn f fz (-(2h')) (2h')`, then
  `upperTrace f fz h = upperTrace f fz h'`.

The module has 5 private lemmas: the weak identity for a real linear functional of `f`, the
representative by a primitive, and the formula for the upper trace of a primitive.

## Relations

The proposition, `Breakdown.CertCell.Bridge.upperTrace` and
`Breakdown.CertCell.Bridge.HasWeakDerivOn` are defined in
`NavierStokes.Unforced.CertCell.BridgeStatements`. The proof uses
`Breakdown.WeakProfile.constOfWeakDeriv_holds` of
`NavierStokes.Unforced.Weak.ConstOfWeakDeriv`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CertCell.CellLayerPartProofs`.

## What stays open

Nothing: the lemma is proved for every pair `(f, fz)` with a weak derivative on the interval.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

private theorem weak_identity_component (L : ℂ →L[ℝ] ℝ) {f fz : ℝ → ℂ} {l r : ℝ}
    (hW : HasWeakDerivOn f fz l r) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hts : tsupport θ ⊆ Ioo l r) :
    ∫ t, deriv θ t * L (f t) = ∫ t, θ t * -(L (fz t)) := by
  have hdc : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  obtain ⟨C1, hC1⟩ := hdc.bounded_above_of_compact_support hc.deriv
  obtain ⟨C2, hC2⟩ := hθ.continuous.bounded_above_of_compact_support hc
  have i1 : Integrable (fun z => f z * ((deriv θ z : ℝ) : ℂ)) (volume.restrict (Ioo l r)) :=
    hW.1.mul_bdd (Complex.continuous_ofReal.comp hdc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using hC1 x)
  have i2 : Integrable (fun z => fz z * ((θ z : ℝ) : ℂ)) (volume.restrict (Ioo l r)) :=
    hW.2.1.mul_bdd (Complex.continuous_ofReal.comp hθ.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using hC2 x)
  have key := congrArg L (hW.2.2 θ hθ hc hts)
  rw [← L.integral_comp_comm i1, L.map_neg, ← L.integral_comp_comm i2] at key
  have e1 : ∀ z s, L (f z * ((s : ℝ) : ℂ)) = s * L (f z) := fun z s => by
    rw [mul_comm, ← Complex.real_smul, L.map_smul, smul_eq_mul]
  have e2 : ∀ z s, L (fz z * ((s : ℝ) : ℂ)) = s * L (fz z) := fun z s => by
    rw [mul_comm, ← Complex.real_smul, L.map_smul, smul_eq_mul]
  simp_rw [e1, e2] at key
  have z1 : ∀ x, x ∉ Ioo l r → θ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hts h))
  have z2 : ∀ x, x ∉ Ioo l r → deriv θ x = 0 := fun x hx =>
    Function.notMem_support.1 (fun h => hx (hts (support_deriv_subset h)))
  have a1 : ∫ t, deriv θ t * L (f t) = ∫ t in Ioo l r, deriv θ t * L (f t) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [z2 x hx, zero_mul]).symm
  have a2 : ∫ t, θ t * -(L (fz t)) = ∫ t in Ioo l r, θ t * -(L (fz t)) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [z1 x hx, zero_mul]).symm
  rw [a1, a2, key, ← integral_neg]
  congr 1
  funext t
  ring

private theorem weak_primitive_representative {f fz : ℝ → ℂ} {l r : ℝ} (hlr : l < r)
    (hW : HasWeakDerivOn f fz l r) :
    ∃ c : ℂ, ∀ᵐ t ∂(volume.restrict (Ioo l r)), f t = c + ∫ τ in l..t, fz τ := by
  obtain ⟨c1, h1⟩ := WeakProfile.constOfWeakDeriv_holds (fun t => Complex.reCLM (f t))
    (fun t => -(Complex.reCLM (fz t))) l r hlr (Complex.reCLM.integrable_comp hW.1)
    (Complex.reCLM.integrable_comp hW.2.1).neg (weak_identity_component Complex.reCLM hW)
  obtain ⟨c2, h2⟩ := WeakProfile.constOfWeakDeriv_holds (fun t => Complex.imCLM (f t))
    (fun t => -(Complex.imCLM (fz t))) l r hlr (Complex.imCLM.integrable_comp hW.1)
    (Complex.imCLM.integrable_comp hW.2.1).neg (weak_identity_component Complex.imCLM hW)
  refine ⟨⟨c1, c2⟩, ?_⟩
  filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioo] with t hr hi ht
  have hii : IntervalIntegrable fz volume l t :=
    intervalIntegrable_of_integrableOn_Ioo hW.2.1 le_rfl ht.1.le ht.2
  have er := Complex.reCLM.intervalIntegral_comp_comm hii
  have ei := Complex.imCLM.intervalIntegral_comp_comm hii
  rw [intervalIntegral.integral_neg] at hr hi
  apply Complex.ext
  · simp only [Complex.reCLM_apply] at hr er
    rw [Complex.add_re, ← er, hr, sub_neg_eq_add]
  · simp only [Complex.imCLM_apply] at hi ei
    rw [Complex.add_im, ← ei, hi, sub_neg_eq_add]

/-- The proposition `TraceHeightHolds`. If `0 < h ≤ h'` and `HasWeakDerivOn f fz (-(2h')) (2h')`,
then `upperTrace f fz h = upperTrace f fz h'`. -/
theorem traceHeight : TraceHeightHolds := by
  intro f fz h h' hh hhh' hW
  have hh' : 0 < h' := lt_of_lt_of_le hh hhh'
  have hlr : -(2 * h') < 2 * h' := by linarith
  obtain ⟨c, hc⟩ := weak_primitive_representative hlr hW
  have hval : ∀ k, 0 < k → k ≤ h' →
      upperTrace f fz k = c + ∫ τ in (-(2 * h'))..0, fz τ := by
    intro k hk hkh
    have hgk : IntegrableOn fz (Ioc 0 k) :=
      hW.2.1.mono_set fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [← neg_integral_mul_sub_primitive_div_eq hk (c + ∫ τ in (-(2 * h'))..0, fz τ) hgk, upperTrace]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have hc' := (ae_restrict_iff' measurableSet_Ioo).1 hc
    filter_upwards [hc'] with z hz hzk
    rw [uIoc_of_le hk.le] at hzk
    have hzi : z ∈ Ioo (-(2 * h')) (2 * h') := ⟨by linarith [hzk.1], by linarith [hzk.2]⟩
    rw [hz hzi, add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Ioo hW.2.1 le_rfl (by linarith) (by linarith))
      (intervalIntegrable_of_integrableOn_Ioo hW.2.1 (by linarith) hzk.1.le (by linarith [hzk.2]))]
  rw [hval h hh hhh', hval h' hh' le_rfl]

end Bridge

end CertCell

end Breakdown
