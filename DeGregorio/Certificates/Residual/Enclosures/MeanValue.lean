/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Continuum.Interval.Rational.Arithmetic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Propagating a point enclosure through an open-cell derivative bound

An enclosure of `f` at one point `m` of a cell and an enclosure of `f'` inside the cell give an
enclosure of `f` on the whole cell, by the mean value theorem. `meanValueCellInterval_sound` is this
statement for rational intervals: if `f m ∈ R` and `f' ∈ D` on the open cell `X`, then
`f x ∈ R + D (X - m)` for every `x` of `X`, where `f` need only be continuous at the two ends.
`DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityCells` applies it, and
`DeGregorio.Stability.Refined.Canonical.DensityRightJets` uses the secant form
`exists_meanValueCell_slope`.
-/

@[expose] public section

open Set CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual

/-- A point enclosure propagated by a uniform derivative enclosure. -/
def meanValueCellInterval (R D X : RationalInterval) (m : ℚ) : RationalInterval :=
  R.add (D.mul (X.sub (const m)))

/-- Every secant from the anchor has a slope in the certified derivative range.
The anchor and evaluation point may be endpoints of the cell. -/
theorem exists_meanValueCell_slope {D X : RationalInterval} {m : ℝ}
    {f f' : ℝ → ℝ} (hm : X.MemReal m)
    (hf : ContinuousOn f (Icc (X.lo : ℝ) X.hi))
    (hd : ∀ x ∈ Ioo (X.lo : ℝ) X.hi, HasDerivAt f (f' x) x)
    (hD : ∀ x ∈ Ioo (X.lo : ℝ) X.hi, D.MemReal (f' x))
    {x : ℝ} (hx : X.MemReal x) :
    ∃ d, D.MemReal d ∧ f x = f m + d * (x - m) := by
  have hsec {a b : ℝ} (ha : X.MemReal a) (hb : X.MemReal b) (hab : a < b) :
      ∃ d, D.MemReal d ∧ f b - f a = d * (b - a) := by
    have hsub : Icc a b ⊆ Icc (X.lo : ℝ) X.hi :=
      fun _ hy ↦ ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩
    have hsub' : Ioo a b ⊆ Ioo (X.lo : ℝ) X.hi :=
      fun _ hy ↦ ⟨ha.1.trans_lt hy.1, hy.2.trans_le hb.2⟩
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f f' hab
      (hf.mono hsub) (fun y hy ↦ hd y (hsub' hy))
    exact ⟨f' c, hD c (hsub' hc), ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp heq).symm⟩
  rcases lt_trichotomy m x with h | h | h
  · obtain ⟨d, hd, heq⟩ := hsec hm hx h
    exact ⟨d, hd, by linear_combination heq⟩
  · refine ⟨D.lo, ⟨le_rfl, by exact_mod_cast D.hle⟩, ?_⟩
    simp [← h]
  · obtain ⟨d, hd, heq⟩ := hsec hx hm h
    refine ⟨d, hd, ?_⟩
    linear_combination -heq

/-- Endpoint continuity suffices: the derivative is only needed inside the cell. -/
theorem meanValueCellInterval_sound {R D X : RationalInterval} {m : ℚ}
    {f f' : ℝ → ℝ} (hm : X.MemReal m) (hr : R.MemReal (f m))
    (hf : ContinuousOn f (Icc (X.lo : ℝ) X.hi))
    (hd : ∀ x ∈ Ioo (X.lo : ℝ) X.hi, HasDerivAt f (f' x) x)
    (hD : ∀ x ∈ Ioo (X.lo : ℝ) X.hi, D.MemReal (f' x))
    {x : ℝ} (hx : X.MemReal x) :
    (meanValueCellInterval R D X m).MemReal (f x) := by
  obtain ⟨d, hdm, heq⟩ := exists_meanValueCell_slope hm hf hd hD hx
  rw [heq]
  exact add_sound hr (mul_sound hdm (sub_sound hx (memReal_const m)))

end DeGregorio.Certificates.Residual
