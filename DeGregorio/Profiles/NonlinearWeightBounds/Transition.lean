/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.Spatial
public meta import DeGregorio.Profiles.NonlinearWeightBounds.Spatial
public import DeGregorio.Profiles.NonlinearWeightBounds.TransitionChecks
public import CAS.Numerics.Tactic
import CAS.ExactTactic
import DeGregorio.Stability.Nonlocal.ProfileDomain

/-!
# The vorticity logarithmic bound on the whole support

Between four and six the cutoff changes, so the logarithmic bound keeps its derivative.
An interval criterion on the affine cutoff margins, `TransitionPanelCheck`, transfers to
every real point of a panel that passes it, and it holds on every panel between four and
six. With the outer-region estimates this gives the vorticity logarithmic bound four on
the whole open support, including spline knots and cutoff joins.

Differentiating the weighted energy brings in the logarithmic derivatives `φ'/φ` and `ψ'/ψ`.
Their bounds need the cancellation against the distance to a singular endpoint, which bounding
numerator and denominator separately would lose. The cutoff is constant on `(0, 4]` and
`[6, 10)`, so `NonlinearWeightBounds.Spatial` treats the origin, where the natural spline row
cancels the quadratic coefficient, and the right end, where monotonicity gives a sharper
signed bound than four. The integer Bernstein controls
of `NonlinearWeightBounds.Profile` carry the panel inequalities, the `Checks` modules run them
over ranges of panels, and the transition checks run on balls of the exact intervals.
`NonlinearWeightBounds.Derivative` bounds the derivative weight and certifies that its
logarithmic constant cannot be lowered to two. The bounds feed
`Stability.Bootstrap.SpatialMargins`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 10.2, the factors `x φ_x / (2φ)` and `(x - L) φ_x / (2φ)` in the
  bounds (10.12) and (10.13) of the coefficient `T` of (10.11).
-/

/-!
## Interval replay of the cutoff margins

After the positive kernel denominator is cleared, both sides of the desired
logarithmic bound are affine in the cutoff and its derivative. The replay checks
the four corners of their rectangle, for each of the two inequalities.
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open GlobalReplay CAS.Continuum

/-- A polynomial enclosure for one side of the logarithmic bound at a cutoff corner.
`left` selects the distance to the origin. `origin` selects the origin profile factor.
The derivative parameter is `c = 10 χ'`; `upper` selects the upper logarithmic bound. -/
def transitionMarginRange (X P Q R : RationalInterval) (c : ℤ)
    (left origin upper : Bool) : RationalInterval :=
  let C := RationalInterval.const
  let N := ((C (100000 * 800 ^ 4)).sub ((C (500 * 800 ^ 2)).mul (X.powNat 2))).add
    ((C 3).mul (X.powNat 4))
  let NX := ((C (-1000 * 800 ^ 2)).mul X).add ((C 12).mul (X.powNat 3))
  let V := (C (8000 ^ 2)).sub (X.powNat 2)
  let K := (X.mul V).mul N
  let NK := (((X.mul V).mul NX).sub (((C 3).mul V).mul N)).add
    (((C 2).mul (X.powNat 2)).mul N)
  let d := if left then X else (C 8000).sub X
  let H₀ := ((C 15).mul P).sub (((C 3).mul X).mul Q)
  let H₁ := ((C 15).mul P).sub (((C 5).mul (X.sub (C 8000))).mul Q)
  let D₀ := ((C 12).mul Q).sub (((C 3).mul X).mul R)
  let D₁ := ((C 10).mul Q).sub (((C 5).mul (X.sub (C 8000))).mul R)
  let H := if origin then H₀ else H₁
  let HD := if origin then D₀ else D₁
  let HP := ((C c).mul (H₀.sub H₁)).add ((C 8000).mul HD)
  let num := ((((C 8000).mul d).mul NK).mul H).sub ((d.mul K).mul HP)
  (if upper then num else num.neg).sub (((C 32000).mul K).mul H)

/-- The four cutoff corners and both logarithmic inequalities on a transition panel. -/
def TransitionPanelCheck (i : ℕ) : Prop :=
  ∀ origin upper derivative : Bool,
    0 ≤ (transitionMarginRange (integerHull i (i + 1))
      (transitionValueRange i) (transitionFirstRange i) (transitionSecondRange i)
      (if derivative then (if i < 3360 then -5 else -8) else 0)
      (i < 4000) origin upper).lo

instance (i : ℕ) : Decidable (TransitionPanelCheck i) := by
  unfold TransitionPanelCheck
  infer_instance

/-- The cleared real polynomial corresponding to a cutoff corner.
Its nonnegativity is one of the two logarithmic-weight inequalities. -/
def transitionMargin (X P Q R c : ℝ) (left origin upper : Bool) : ℝ :=
  let N := 100000 * 800 ^ 4 - 500 * 800 ^ 2 * X ^ 2 + 3 * X ^ 4
  let NX := -1000 * 800 ^ 2 * X + 12 * X ^ 3
  let V := 8000 ^ 2 - X ^ 2
  let K := X * V * N
  let NK := X * V * NX - 3 * V * N + 2 * X ^ 2 * N
  let d := if left then X else 8000 - X
  let H₀ := 15 * P - 3 * X * Q
  let H₁ := 15 * P - 5 * (X - 8000) * Q
  let D₀ := 12 * Q - 3 * X * R
  let D₁ := 10 * Q - 5 * (X - 8000) * R
  let H := if origin then H₀ else H₁
  let HD := if origin then D₀ else D₁
  let HP := c * (H₀ - H₁) + 8000 * HD
  let num := 8000 * d * NK * H - d * K * HP
  (if upper then num else -num) - 32000 * K * H

private theorem memReal_ite {I J : RationalInterval} {x y : ℝ}
    (hx : I.MemReal x) (hy : J.MemReal y) (b : Bool) :
    (if b then I else J).MemReal (if b then x else y) := by
  cases b
  · exact hy
  · exact hx

/-- The interval computation encloses the cleared real polynomial. -/
private theorem transitionMarginRange_sound {IX IP IQ IR : RationalInterval} {X P Q R : ℝ}
    (hX : IX.MemReal X) (hP : IP.MemReal P) (hQ : IQ.MemReal Q) (hR : IR.MemReal R)
    (c : ℤ) (left origin upper : Bool) :
    (transitionMarginRange IX IP IQ IR c left origin upper).MemReal
      (transitionMargin X P Q R c left origin upper) := by
  have hN := RationalInterval.add_sound
    (RationalInterval.sub_sound (RationalInterval.memReal_const (100000 * 800 ^ 4))
      (RationalInterval.mul_sound (RationalInterval.memReal_const (500 * 800 ^ 2))
        (RationalInterval.powNat_sound hX 2)))
    (RationalInterval.mul_sound (RationalInterval.memReal_const 3)
      (RationalInterval.powNat_sound hX 4))
  have hNX := RationalInterval.add_sound
    (RationalInterval.mul_sound (RationalInterval.memReal_const (-1000 * 800 ^ 2)) hX)
    (RationalInterval.mul_sound (RationalInterval.memReal_const 12)
      (RationalInterval.powNat_sound hX 3))
  have hV := RationalInterval.sub_sound (RationalInterval.memReal_const (8000 ^ 2))
    (RationalInterval.powNat_sound hX 2)
  have hK := RationalInterval.mul_sound (RationalInterval.mul_sound hX hV) hN
  have hNK := RationalInterval.add_sound
    (RationalInterval.sub_sound
      (RationalInterval.mul_sound (RationalInterval.mul_sound hX hV) hNX)
      (RationalInterval.mul_sound
        (RationalInterval.mul_sound (RationalInterval.memReal_const 3) hV) hN))
    (RationalInterval.mul_sound
      (RationalInterval.mul_sound (RationalInterval.memReal_const 2)
        (RationalInterval.powNat_sound hX 2)) hN)
  have hd := memReal_ite hX
    (RationalInterval.sub_sound (RationalInterval.memReal_const 8000) hX) left
  have hH₀ := RationalInterval.sub_sound
    (RationalInterval.mul_sound (RationalInterval.memReal_const 15) hP)
    (RationalInterval.mul_sound
      (RationalInterval.mul_sound (RationalInterval.memReal_const 3) hX) hQ)
  have hH₁ := RationalInterval.sub_sound
    (RationalInterval.mul_sound (RationalInterval.memReal_const 15) hP)
    (RationalInterval.mul_sound
      (RationalInterval.mul_sound (RationalInterval.memReal_const 5)
        (RationalInterval.sub_sound hX (RationalInterval.memReal_const 8000))) hQ)
  have hD₀ := RationalInterval.sub_sound
    (RationalInterval.mul_sound (RationalInterval.memReal_const 12) hQ)
    (RationalInterval.mul_sound
      (RationalInterval.mul_sound (RationalInterval.memReal_const 3) hX) hR)
  have hD₁ := RationalInterval.sub_sound
    (RationalInterval.mul_sound (RationalInterval.memReal_const 10) hQ)
    (RationalInterval.mul_sound
      (RationalInterval.mul_sound (RationalInterval.memReal_const 5)
        (RationalInterval.sub_sound hX (RationalInterval.memReal_const 8000))) hR)
  have hH := memReal_ite hH₀ hH₁ origin
  have hD := memReal_ite hD₀ hD₁ origin
  have hHP := RationalInterval.add_sound
    (RationalInterval.mul_sound (RationalInterval.memReal_const (c : ℚ))
      (RationalInterval.sub_sound hH₀ hH₁))
    (RationalInterval.mul_sound (RationalInterval.memReal_const 8000) hD)
  have hnum := RationalInterval.sub_sound
    (RationalInterval.mul_sound
      (RationalInterval.mul_sound
        (RationalInterval.mul_sound (RationalInterval.memReal_const 8000) hd) hNK) hH)
    (RationalInterval.mul_sound (RationalInterval.mul_sound hd hK) hHP)
  have hbase := RationalInterval.mul_sound
    (RationalInterval.mul_sound (RationalInterval.memReal_const 32000) hK) hH
  cases upper
  · simpa only [transitionMarginRange, transitionMargin, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_neg, Rat.cast_intCast, Bool.false_eq_true, ite_false] using
      RationalInterval.sub_sound (RationalInterval.neg_sound hnum) hbase
  · simpa only [transitionMarginRange, transitionMargin, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_neg, Rat.cast_intCast, ite_true] using
      RationalInterval.sub_sound hnum hbase

end DeGregorio.Profiles.NonlinearWeightBounds
end

/-!
## Interpolating the checked cutoff corners

The cleared logarithmic margin is affine in the cutoff derivative. Its endpoint
checks therefore extend to the entire certified derivative interval. The cutoff
itself gives a convex combination of the two profile-factor margins.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open Set CAS.Continuum

/-- The corner margin is affine in the scaled cutoff derivative. -/
private theorem transitionMargin_affine (X P Q R c t : ℝ) (left origin upper : Bool) :
    transitionMargin X P Q R (t * c) left origin upper =
      t * transitionMargin X P Q R c left origin upper +
        (1 - t) * transitionMargin X P Q R 0 left origin upper := by
  unfold transitionMargin
  cases left <;> cases origin <;> cases upper <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;> cas

/-- Two endpoint margins enclose the whole allowed derivative interval. -/
private theorem transitionMargin_nonneg_of_endpoints (X P Q R c₀ c : ℝ) (left origin upper : Bool)
    (hc₀ : c₀ < 0) (hc : c ∈ Icc c₀ 0)
    (hlo : 0 ≤ transitionMargin X P Q R c₀ left origin upper)
    (hhi : 0 ≤ transitionMargin X P Q R 0 left origin upper) :
    0 ≤ transitionMargin X P Q R c left origin upper := by
  have ht₀ : 0 ≤ c / c₀ := div_nonneg_of_nonpos hc.2 hc₀.le
  have ht₁ : c / c₀ ≤ 1 := (div_le_iff_of_neg hc₀).mpr (by simpa using hc.1)
  have h := add_nonneg (mul_nonneg ht₀ hlo) (mul_nonneg (sub_nonneg.mpr ht₁) hhi)
  rwa [← transitionMargin_affine, div_mul_cancel₀ _ hc₀.ne] at h

/-- A checked panel controls each profile-factor margin for every allowed cutoff derivative. -/
private theorem transitionMargin_nonneg_of_check (i : ℕ) (hcheck : TransitionPanelCheck i)
    {X P Q R c : ℝ}
    (hX : (integerHull i (i + 1)).MemReal X)
    (hP : (transitionValueRange i).MemReal P)
    (hQ : (transitionFirstRange i).MemReal Q)
    (hR : (transitionSecondRange i).MemReal R)
    (hc : c ∈ Icc (if i < 3360 then -5 else -8) 0) (origin upper : Bool) :
    0 ≤ transitionMargin X P Q R c (i < 4000) origin upper := by
  have hz := transitionMarginRange_sound hX hP hQ hR 0 (i < 4000) origin upper
  have he := transitionMarginRange_sound hX hP hQ hR
    (if i < 3360 then -5 else -8) (i < 4000) origin upper
  have hzero : 0 ≤ transitionMargin X P Q R 0 (i < 4000) origin upper := by
    have hcast : (0 : ℝ) ≤ (transitionMarginRange (integerHull i (i + 1))
        (transitionValueRange i) (transitionFirstRange i) (transitionSecondRange i)
        0 (i < 4000) origin upper).lo := by
      exact_mod_cast hcheck origin upper false
    simpa only [Int.cast_zero] using hcast.trans hz.1
  have hend : 0 ≤ transitionMargin X P Q R (if i < 3360 then -5 else -8)
      (i < 4000) origin upper := by
    have hcast : (0 : ℝ) ≤ (transitionMarginRange (integerHull i (i + 1))
        (transitionValueRange i) (transitionFirstRange i) (transitionSecondRange i)
        (if i < 3360 then -5 else -8) (i < 4000) origin upper).lo := by
      exact_mod_cast hcheck origin upper true
    simpa only [Int.cast_ite, Int.cast_neg, Int.cast_ofNat] using hcast.trans he.1
  exact transitionMargin_nonneg_of_endpoints X P Q R _ c (i < 4000) origin upper
    (by split <;> norm_num) hc hend hzero

/-- Both profile-factor bounds extend to every cutoff value between zero and one. -/
private theorem transitionMargin_blend_nonneg (X P Q R c χ : ℝ) (left upper : Bool)
    (hχ : χ ∈ Icc 0 1)
    (h₀ : 0 ≤ transitionMargin X P Q R c left true upper)
    (h₁ : 0 ≤ transitionMargin X P Q R c left false upper) :
    0 ≤ χ * transitionMargin X P Q R c left true upper +
      (1 - χ) * transitionMargin X P Q R c left false upper :=
  add_nonneg (mul_nonneg hχ.1 h₀) (mul_nonneg (sub_nonneg.mpr hχ.2) h₁)

end DeGregorio.Profiles.NonlinearWeightBounds
end
end

/-!
## Clearing the canonical logarithmic denominator

The replay uses integer-scaled profile jets. The identities here remove those
positive scales and recover the rational logarithmic derivative.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open Set

/-- One logarithmic inequality after clearing the canonical negative denominator. -/
def physicalMargin (x h hX : ℝ) (left upper : Bool) : ℝ :=
  let n := Comparison.kernelNumerator x
  let nX := -x + 3 * x ^ 3 / 250
  let v := 100 - x ^ 2
  let k := x * v * n
  let nk := x * v * nX - 3 * v * n + 2 * x ^ 2 * n
  let d := if left then x else 10 - x
  let num := d * nk * h - d * k * hX
  (if upper then num else -num) - 4 * k * h

/-- The integer-coordinate replay differs from the physical margin by a positive constant.
The two displayed profile identities are algebraic substitution premises. -/
private theorem transitionMargin_blend_eq (x w p q χ χX D h hX : ℝ) (left upper : Bool)
    (hh : h = χ * (w - x * p / 5) + (1 - χ) * (w - (x - 10) * p / 3))
    (hhX : hX = χX * ((w - x * p / 5) - (w - (x - 10) * p / 3)) +
      χ * (4 * p / 5 - x * q / 5) + (1 - χ) * (2 * p / 3 - (x - 10) * q / 3)) :
    χ * transitionMargin (800 * x) (2400 * D * w) (3 * D * p) (3 * D / 800 * q)
        (10 * χX) left true upper +
      (1 - χ) * transitionMargin (800 * x) (2400 * D * w) (3 * D * p)
        (3 * D / 800 * q) (10 * χX) left false upper =
      (8000 * 1000 * 800 ^ 7 * 36000 * D) * physicalMargin x h hX left upper := by
  subst h
  subst hX
  unfold transitionMargin physicalMargin Comparison.kernelNumerator
  cases left <;> cases upper <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;> cas

/-- Factoring the cleared margin recovers the logarithmic quotient. -/
private theorem physicalMargin_eq_logarithm (x h hX : ℝ) (left upper : Bool)
    (hx : x ∈ Ioo 0 10) (hh : h ≠ 0) :
    physicalMargin x h hX left upper =
      (x * (100 - x ^ 2) * Comparison.kernelNumerator x * h) *
        ((if upper then (1 : ℝ) else -1) * (if left then x else 10 - x) *
          ((-x + 3 * x ^ 3 / 250) / Comparison.kernelNumerator x - 3 / x +
            2 * x / (100 - x ^ 2) - hX / h) - 4) := by
  have hx0 := hx.1.ne'
  have hV : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hN : Comparison.kernelNumerator x ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (Comparison.kernelNumerator_lowerBound x))
  unfold physicalMargin
  cases left <;> cases upper <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;> cas

/-- The two cleared inequalities imply logarithmic bound four
when the profile factor is negative. -/
private theorem abs_logarithm_le_four_of_physicalMargins (x h hX : ℝ) (left : Bool)
    (hx : x ∈ Ioo 0 10) (hh : h < 0)
    (hlo : 0 ≤ physicalMargin x h hX left false)
    (hhi : 0 ≤ physicalMargin x h hX left true) :
    |(if left then x else 10 - x) *
      ((-x + 3 * x ^ 3 / 250) / Comparison.kernelNumerator x - 3 / x +
        2 * x / (100 - x ^ 2) - hX / h)| ≤ 4 := by
  have hk : x * (100 - x ^ 2) * Comparison.kernelNumerator x * h < 0 := by
    apply mul_neg_of_pos_of_neg _ hh
    exact mul_pos (mul_pos hx.1 (by nlinarith [hx.1, hx.2]))
      (lt_of_lt_of_le (by norm_num) (Comparison.kernelNumerator_lowerBound x))
  rw [physicalMargin_eq_logarithm _ _ _ _ _ hx hh.ne] at hlo hhi
  have hlo' := nonpos_of_mul_nonneg_right hlo hk
  have hhi' := nonpos_of_mul_nonneg_right hhi hk
  simp only [Bool.false_eq_true, ite_false, ite_true, one_mul,
    neg_mul] at hlo' hhi'
  rw [abs_le]
  constructor <;> linarith

end DeGregorio.Profiles.NonlinearWeightBounds
end
end

/-!
## The canonical logarithmic bound on a checked transition panel

The slope residual, cutoff estimates, and canonical weight identities discharge
all analytic premises of the finite corner replay.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open Set GlobalReplay CAS.Splines _root_.DeGregorio.LinearStability

local notation "f" => interpolatedProfile exactSlopes
local notation "H" => profileCombination 10 originCutoff rightCutoff f (deriv f)
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f (deriv f)

private theorem combination_value_identity (w p χ x : ℝ) :
    χ * (w - (1 / 5 : ℝ) * x * p) +
        (1 - χ) * (w - (1 / 3 : ℝ) * (x - 10) * p) =
      χ * (w - x * p / 5) + (1 - χ) * (w - (x - 10) * p / 3) := by cas

private theorem profileCombination_eq_factors (x : ℝ) :
    H x = originCutoff x * (f x - x * deriv f x / 5) +
      (1 - originCutoff x) * (f x - (x - 10) * deriv f x / 3) := by
  unfold profileCombination originProfileFactor rightProfileFactor rightCutoff
  exact combination_value_identity _ _ _ _

private theorem cutoff_derivative_mem_panel (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo 4 6)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    10 * deriv originCutoff x ∈ Icc (if i.val < 3360 then -5 else -8) 0 := by
  refine ⟨?_, by linarith [deriv_originCutoff_nonpos x]⟩
  split_ifs with hi
  · have hright := hpanel.2
    change x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 at hright
    have hival : ((i.val + 1 : ℕ) : ℝ) ≤ 3360 := by exact_mod_cast hi
    have hnear : x ≤ 21 / 5 := by linarith
    linarith [(abs_le.mp (abs_deriv_originCutoff_le_half hx hnear)).1]
  · linarith [(abs_le.mp (abs_deriv_originCutoff_le_four_fifths hx)).1]

private theorem panel_distance_eq_min (i : Fin 8000) {x : ℝ}
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (if i.val < 4000 then x else 10 - x) = min x (10 - x) := by
  split_ifs with hi
  · have hright := hpanel.2
    change x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 at hright
    have hival : ((i.val + 1 : ℕ) : ℝ) ≤ 4000 := by exact_mod_cast hi
    exact (min_eq_left (by linarith)).symm
  · have hleft := hpanel.1
    change (i.val : ℝ) / 800 ≤ x at hleft
    have hival : (4000 : ℝ) ≤ i.val := by exact_mod_cast (Nat.le_of_not_gt hi)
    exact (min_eq_right (by linarith)).symm

/-- Every successful transition-panel replay proves bound four for the canonical weight. -/
private theorem abs_logDeriv_energyWeight_le_four_of_panel (i : Fin 8000)
    (hcheck : TransitionPanelCheck i.val) {x : ℝ} (hx : x ∈ Ioo 4 6)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |min x (10 - x) * deriv φ x / φ x| ≤ 4 := by
  have hx10 : x ∈ Ioo 0 10 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hX, hP, hQ, hR⟩ := transitionRanges_mem_actual i hx10 hpanel
  have hc := cutoff_derivative_mem_panel i hx hpanel
  have hmargin (upper : Bool) : 0 ≤ physicalMargin x (H x) (deriv H x) (i.val < 4000)
      upper := by
    have h₀ := transitionMargin_nonneg_of_check i.val hcheck hX hP hQ hR hc true upper
    have h₁ := transitionMargin_nonneg_of_check i.val hcheck hX hP hQ hR hc false upper
    have hblend := transitionMargin_blend_nonneg (800 * x) (2400 * denominator * f x)
      (3 * denominator * deriv f x) (3 * denominator / 800 * deriv (deriv f) x)
      (10 * deriv originCutoff x) (originCutoff x) (i.val < 4000) upper
      ⟨originCutoff_nonneg x, originCutoff_le_one x⟩ h₀ h₁
    rw [transitionMargin_blend_eq x (f x) (deriv f x) (deriv (deriv f) x)
      (originCutoff x) (deriv originCutoff x) denominator (H x) (deriv H x)
      (i.val < 4000) upper (profileCombination_eq_factors x)
      (deriv_profileCombination_eq hx10)] at hblend
    exact nonneg_of_mul_nonneg_right hblend (by norm_num [denominator])
  have h := abs_logarithm_le_four_of_physicalMargins x (H x) (deriv H x) (i.val < 4000)
    hx10 (profileCombination_exactSlopes_neg hx10) (hmargin false) (hmargin true)
  rw [← logDeriv_energyWeight_eq hx10] at h
  simpa only [decide_eq_true_eq, panel_distance_eq_min i hpanel, ← mul_div_assoc] using h

end DeGregorio.Profiles.NonlinearWeightBounds
end
end

/-!
## Finite certificate replay of the transition panels

The ball mirror `transitionMarginBalls` encloses the corner margins, so a ball check of a panel
gives all eight corner inequalities. The checks pass on all 1600 closed panels between 4 and 6
(`TransitionChecks`).
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Numerics IntervalBalls CAS.Continuum

/-- The ball mirror encloses the corner margin. -/
private theorem transitionMarginBalls_encloses {P : ℕ} {SX SF SQ SR : IntervalBalls}
    {X F Q R : RationalInterval} (hX : SX.Encloses P X) (hF : SF.Encloses P F)
    (hQ : SQ.Encloses P Q) (hR : SR.Encloses P R) (c : ℤ) (left origin upper : Bool) :
    (transitionMarginBalls P SX SF SQ SR c left origin upper).Encloses P
      (transitionMarginRange X F Q R c left origin upper) := by
  have hX₂ := powNat_encloses hX 2
  have hN := add_encloses (sub_encloses (const_encloses (100000 * 800 ^ 4))
    (constMul_encloses hX₂ (500 * 800 ^ 2))) (constMul_encloses (powNat_encloses hX 4) 3)
  have hNX := add_encloses (constMul_encloses hX (-1000 * 800 ^ 2))
    (constMul_encloses (powNat_encloses hX 3) 12)
  have hV := sub_encloses (const_encloses (8000 ^ 2)) hX₂
  have hXV := mul_encloses hX hV
  have hK := mul_encloses hXV hN
  have hNK := add_encloses (sub_encloses (mul_encloses hXV hNX)
    (mul_encloses (constMul_encloses hV 3) hN)) (mul_encloses (constMul_encloses hX₂ 2) hN)
  have h8 := sub_encloses hX (const_encloses 8000)
  have hH₀ := sub_encloses (constMul_encloses hF 15) (mul_encloses (constMul_encloses hX 3) hQ)
  have hH₁ := sub_encloses (constMul_encloses hF 15) (mul_encloses (constMul_encloses h8 5) hQ)
  have hD₀ := sub_encloses (constMul_encloses hQ 12) (mul_encloses (constMul_encloses hX 3) hR)
  have hD₁ := sub_encloses (constMul_encloses hQ 10) (mul_encloses (constMul_encloses h8 5) hR)
  have hd := cond_encloses (b := left) hX (sub_encloses (const_encloses 8000) hX)
  have hH := cond_encloses (b := origin) hH₀ hH₁
  have hHD := cond_encloses (b := origin) hD₀ hD₁
  have hHP := add_encloses (constMul_encloses (sub_encloses hH₀ hH₁) (c : ℚ))
    (constMul_encloses hHD 8000)
  have hnum := sub_encloses (mul_encloses (mul_encloses (constMul_encloses hd 8000) hNK) hH)
    (mul_encloses (mul_encloses hd hK) hHP)
  exact sub_encloses (cond_encloses (b := upper) hnum (neg_encloses hnum))
    (mul_encloses (constMul_encloses hK 32000) hH)

/-- A panel passing the ball check passes all eight corner inequalities. -/
private theorem transitionPanelCheck_of_ballCheck {i : ℕ} (hi : i < 8000)
    (h : transitionPanelBallCheck i = true) : TransitionPanelCheck i := by
  have hX : (integerHullBalls (GridBall.ofNat 64 i) (GridBall.ofNat 64 (i + 1))).Encloses 64
      (integerHull i (i + 1)) :=
    integerHullBalls_encloses (by simpa using GridBall.ofNat_encloses 64 i)
      (by simpa using GridBall.ofNat_encloses 64 (i + 1))
  intro origin upper derivative
  have hc : transitionCornerBallCheck i origin upper derivative = true := by
    simp only [transitionPanelBallCheck, Bool.and_eq_true] at h
    cases origin <;> cases upper <;> cases derivative <;> simp only [h]
  exact GridBall.nonneg_of_nonnegCertain (transitionMarginBalls_encloses hX
    (transitionValueBalls_encloses 64 hi) (transitionFirstBalls_encloses 64 hi)
    (transitionSecondBalls_encloses 64 hi) _ _ origin upper).1 hc

private theorem transition_panels_checked :
    ∀ j : Fin 1600, TransitionPanelCheck (3200 + j.val) := by
  intro j
  have hj := j.isLt
  apply transitionPanelCheck_of_ballCheck (by omega)
  rcases (by omega : j.val < 400 ∨ (400 ≤ j.val ∧ j.val < 800) ∨
      (800 ≤ j.val ∧ j.val < 1200) ∨ 1200 ≤ j.val) with h | h | h | h
  · exact natAll_range_spec transition_panel_balls_0 (by omega) (by omega)
  · exact natAll_range_spec transition_panel_balls_1 (by omega) (by omega)
  · exact natAll_range_spec transition_panel_balls_2 (by omega) (by omega)
  · exact natAll_range_spec transition_panel_balls_3 (by omega) (by omega)

/-- Every transition panel has all eight certified cutoff-corner inequalities. -/
private theorem all_transition_panels (i : ℕ) (hlo : 3200 ≤ i) (hhi : i < 4800) :
    TransitionPanelCheck i := by
  simpa only [Fin.val_mk, Nat.add_sub_cancel' hlo] using
    transition_panels_checked ⟨i - 3200, by omega⟩

end DeGregorio.Profiles.NonlinearWeightBounds
end

/-!
## The canonical vorticity logarithmic constant is four

The outer-region differential controls and transition-region interval replay
cover the whole open support. All spline knots and cutoff joins are included.
The existing origin asymptotic shows that the resulting constant cannot be reduced.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles

open Set CAS.Splines NonlinearWeightBounds _root_.DeGregorio.LinearStability

local notation "f" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f (deriv f)

private theorem exists_transition_panel {x : ℝ} (hx : x ∈ Ioo (4 : ℝ) 6) :
    ∃ i : Fin 8000, 3200 ≤ i.val ∧ i.val < 4800 ∧
      x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) from
      ⟨by rw [referenceMesh_endpoints.1]; linarith [hx.1],
        by rw [referenceMesh_endpoints.2]; linarith [hx.2]⟩)
  have hleft : (i.val : ℝ) / 800 ≤ x := hi.1
  have hright : x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 := hi.2
  have hlo : (3200 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by linarith [hx.1]
  have hhi : (i.val : ℝ) < 4800 := by linarith [hx.2]
  have hlo' : 3200 < i.val + 1 := by exact_mod_cast hlo
  exact ⟨i, by omega, by exact_mod_cast hhi, hi⟩

/-- The exact canonical vorticity weight has logarithmic bound four on its whole open support. -/
theorem abs_scaled_logDeriv_energyWeight_exactSlopes_le_four {x : ℝ} (hx : x ∈ Ioo 0 10) :
    |min x (10 - x) * deriv φ x / φ x| ≤ 4 := by
  by_cases hleft : x ≤ 4
  · rw [min_eq_left (by linarith)]
    exact abs_logDeriv_energyWeight_origin_le_four ⟨hx.1, hleft⟩
  by_cases hright : 6 ≤ x
  · rw [min_eq_right (by linarith)]
    exact abs_logDeriv_energyWeight_right_le_four ⟨hright, hx.2⟩
  have hmiddle : x ∈ Ioo 4 6 := ⟨lt_of_not_ge hleft, lt_of_not_ge hright⟩
  obtain ⟨i, hlo, hhi, hpanel⟩ := exists_transition_panel hmiddle
  exact abs_logDeriv_energyWeight_le_four_of_panel i
    (all_transition_panels i.val hlo hhi) hmiddle hpanel

/-- The canonical vorticity-weight certificate with the exact constant `B = 4`. -/
theorem logBound_energyWeight_exactSlopes_four {x : ℝ} (hx : x ∈ Ioo 0 10) :
    min x (10 - x) * |deriv φ x| ≤ 4 * φ x := by
  have hφ : 0 < φ x := Stability.EvolvedSpatial.energyWeight_pos hx
  have hd : 0 ≤ min x (10 - x) := le_min hx.1.le (sub_pos.mpr hx.2).le
  have h := abs_scaled_logDeriv_energyWeight_exactSlopes_le_four hx
  rw [abs_div, abs_mul, abs_of_nonneg hd, abs_of_pos hφ] at h
  exact (div_le_iff₀ hφ).mp h

end DeGregorio.Profiles
end
end
