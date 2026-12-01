/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialModeData
public import NavierStokes.Nonuniqueness.Ball.RootEnclosures
public import PDE.Fluid.Stokes.Ball.RootSignsScaled

/-!
# Refined roots of the ball modes

The root enclosures of `NavierStokes.Nonuniqueness.Ball.RootEnclosures` have width `33 / 2 ^ 40` and
hold one root each. Inside the enclosure of a position, a sign change of its boundary function at
`(a - 1) / 2 ^ 64` and `(a + 1) / 2 ^ 64` puts the exact root within `2 ^ -64` of `a / 2 ^ 64`
(`abs_exactRoot_sub_lt_of_refinedRootCheck`). `refinedRootCheck md p` decides this for the numerator
`a` of a mode of the radial tables, with the signs of `rootPointSignsAt` at the scale `2 ^ 64`, and
asks the numerator `0` for the position of `e_z`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open PDE.Fluid.Stokes.Ball PDE.Analysis.SpecialFunctions

/-- The precision of the sign evaluation at `n / 2 ^ 64`. -/
def refinedRootBits (n : ℕ) : ℕ := 4 * (n >>> 64) / 3 + 96

/-- The number of series terms of the sign evaluation at `n / 2 ^ 64`. -/
def refinedRootTerms (n : ℕ) : ℕ := 5 * (n >>> 64) / 4 + 48

/-- The sign of the boundary function of family `k` and degree `l` at `n / 2 ^ 64`, or `0` when
the evaluation does not decide it. -/
def refinedRootSign (k : ModeKind) (l n : ℕ) : ℤ :=
  match k with
  | .meridional => (rootPointSignsAt 64 (refinedRootBits n) (refinedRootTerms n) l n).2.2.1
  | .azimuthal => (rootPointSignsAt 64 (refinedRootBits n) (refinedRootTerms n) l n).2.2.2

/-- A nonzero certified refined-root sign has the same strict sign as the boundary function at the
dyadic point `n / 2^64`. -/
theorem refinedRootSign_sound (k : ModeKind) (l n : ℕ) (h : refinedRootSign k l n ≠ 0) :
    0 < (refinedRootSign k l n : ℝ) * boundaryFunction k l (n / 2 ^ 64) := by
  have hs := rootPointSignsAt_sound 64 (refinedRootBits n) (refinedRootTerms n) l n
  cases k
  · exact hs.2.2.1 h
  · exact hs.2.2.2 h

/-- The refinement check of a mode `md` of the radial tables at the position `p`: the family and
degree of `p`, the numerator `0` for `e_z`, and otherwise a positive numerator `a` with
`((a - 1) / 2 ^ 64, (a + 1) / 2 ^ 64)` inside the enclosure of `p` and decided opposite signs of
the boundary function at its ends. -/
def refinedRootCheck (md : RadialMode) (p : ModePosition) : Bool :=
  decide (md.kind = p.kind) && Nat.beq md.degree p.degree &&
    if p = zeroModePosition then Nat.beq md.numerator 0 else
      Nat.blt 1 md.numerator &&
        Nat.blt ((positionEnclosure p).1 * 2 ^ 24) (md.numerator - 1) &&
        Nat.blt (md.numerator + 1) ((positionEnclosure p).2 * 2 ^ 24) &&
        !(refinedRootSign p.kind p.degree (md.numerator - 1) == 0) &&
        refinedRootSign p.kind p.degree (md.numerator + 1) ==
          -refinedRootSign p.kind p.degree (md.numerator - 1)

/-- The boundary function is continuous for every mode kind and angular degree. -/
theorem continuous_boundaryFunction (k : ModeKind) (l : ℕ) :
    Continuous (boundaryFunction k l) := by
  have h₀ := (differentiable_reducedSphericalBesselJ l).continuous
  have h₁ := (differentiable_reducedSphericalBesselJ (l + 1)).continuous
  cases k
  · exact ((continuous_const.sub (continuous_pow 2)).mul h₀).add
      (((continuous_pow 2).sub continuous_const).mul h₁)
  · exact (continuous_const.mul h₀).sub ((continuous_pow 2).mul h₁)

/-- A passing check on a position other than `e_z` puts its exact root within `2 ^ -64` of the
refined root, and the numerator is positive. -/
theorem abs_exactRoot_sub_lt_of_refinedRootCheck {md : RadialMode} {p : ModePosition}
    (hp : p.column < rootCount p.kind p.degree) (hz : p ≠ zeroModePosition)
    (h : refinedRootCheck md p = true) :
    |exactRoot p - md.root radialRootExponent| < 1 / 2 ^ 64 ∧ md.numerator ≠ 0 := by
  unfold refinedRootCheck at h
  simp only [hz, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, Nat.blt_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨-, -⟩, ⟨⟨⟨⟨h1, hlo⟩, hhi⟩, hs⟩, ht⟩⟩ := h
  set a := md.numerator
  set f := boundaryFunction p.kind p.degree
  set x : ℝ := ((a - 1 : ℕ) : ℝ) / 2 ^ 64
  set y : ℝ := ((a + 1 : ℕ) : ℝ) / 2 ^ 64
  have hxa : x = ((a : ℝ) - 1) / 2 ^ 64 := by
    simp only [x]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hya : y = ((a : ℝ) + 1) / 2 ^ 64 := by simp only [y]; push_cast; ring
  have hxy : x < y := by rw [hxa, hya]; gcongr; linarith
  obtain ⟨hmem, -, huniq⟩ := exactRoot_spec hp hz
  have hlo' : positionLo p < x := by
    unfold positionLo
    have h' : ((positionEnclosure p).1 : ℝ) * 2 ^ 24 < (a : ℝ) - 1 := by
      have : (((positionEnclosure p).1 * 2 ^ 24 : ℕ) : ℝ) < ((a - 1 : ℕ) : ℝ) := by
        exact_mod_cast hlo
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
    rw [hxa, div_lt_div_iff₀ (by positivity) (by positivity)]
    have e : (2 : ℝ) ^ 64 = 2 ^ 24 * 2 ^ 40 := by norm_num
    rw [e]
    nlinarith [show (0 : ℝ) < 2 ^ 40 by positivity]
  have hhi' : y < positionHi p := by
    unfold positionHi
    have h' : (a : ℝ) + 1 < ((positionEnclosure p).2 : ℝ) * 2 ^ 24 := by
      have : ((a + 1 : ℕ) : ℝ) < (((positionEnclosure p).2 * 2 ^ 24 : ℕ) : ℝ) := by
        exact_mod_cast hhi
      push_cast at this
      linarith
    rw [hya, div_lt_div_iff₀ (by positivity) (by positivity)]
    have e : (2 : ℝ) ^ 64 = 2 ^ 24 * 2 ^ 40 := by norm_num
    rw [e]
    nlinarith [show (0 : ℝ) < 2 ^ 40 by positivity]
  have hsx := refinedRootSign_sound p.kind p.degree (a - 1) hs
  have hty := refinedRootSign_sound p.kind p.degree (a + 1) (by rw [ht]; simpa using hs)
  rw [ht] at hty
  have hfx : f x ≠ 0 := fun h0 ↦ by simp [f, x, h0] at hsx
  have hprod : f x * f y < 0 := by
    have e1 : (0 : ℝ) < (refinedRootSign p.kind p.degree (a - 1) : ℝ) * f x := by
      simpa [f, x] using hsx
    have e2 : (0 : ℝ) < -(refinedRootSign p.kind p.degree (a - 1) : ℝ) * f y := by
      push_cast at hty
      simpa [f, y] using hty
    nlinarith [mul_pos e1 e2, sq_nonneg (refinedRootSign p.kind p.degree (a - 1) : ℝ)]
  have hcont : ContinuousOn f (Set.Icc x y) := (continuous_boundaryFunction _ _).continuousOn
  obtain ⟨z, hz, hfz⟩ : ∃ z ∈ Set.Ioo x y, f z = 0 := by
    have hne : f x ≠ f y := by intro he; rw [he] at hprod; nlinarith [sq_nonneg (f y)]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : (0 : ℝ) ∈ Set.Ioo (f x) (f y) := ⟨by nlinarith, by nlinarith⟩
      exact intermediate_value_Ioo hxy.le hcont h0
    · have h0 : (0 : ℝ) ∈ Set.Ioo (f y) (f x) := ⟨by nlinarith, by nlinarith⟩
      exact intermediate_value_Ioo' hxy.le hcont h0
  have hzr : z = exactRoot p := huniq z ⟨hlo'.trans hz.1, hz.2.trans hhi'⟩ hfz
  refine ⟨?_, by omega⟩
  rw [← hzr]
  unfold RadialMode.root
  rw [abs_lt]
  have hz1 := hz.1
  have hz2 := hz.2
  rw [hxa] at hz1
  rw [hya] at hz2
  constructor
  · have : ((a : ℝ) - 1) / 2 ^ 64 - (a : ℝ) / 2 ^ radialRootExponent = -(1 / 2 ^ 64) := by
      norm_num [radialRootExponent]; ring
    linarith
  · have : ((a : ℝ) + 1) / 2 ^ 64 - (a : ℝ) / 2 ^ radialRootExponent = 1 / 2 ^ 64 := by
      norm_num [radialRootExponent]; ring
    linarith

/-- A passing check on the position of `e_z` gives the numerator `0`. -/
theorem numerator_eq_zero_of_refinedRootCheck {md : RadialMode}
    (h : refinedRootCheck md zeroModePosition = true) : md.numerator = 0 := by
  unfold refinedRootCheck at h
  simp only [↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at h
  exact h.2

end NavierStokes.Nonuniqueness.Ball
