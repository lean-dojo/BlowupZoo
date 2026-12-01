/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialNodes
public import NavierStokes.Nonuniqueness.Ball.RadialBounds
import PDE.Analysis.SpecialFunctions.SphericalBessel.Bounds

/-!
# Rational bounds of the radial data of a mode from its stored root

For a radial mode with stored root `α₀ = N / 2 ^ 64` and an exact root within `δ = 2 ^ (-64)`:

* `radialAmpBound`: a rational `a` with `∑ᵢ aᵢ ≤ κ a` for the amplitudes `aᵢ` of the
  derivative bounds of the radial factors (`basisRadialAmplitude`) and the frame weight `κ`
  (`sum_basisRadialAmplitude_le`), from `|j_l| ≤ 1`;
* `radialLipschitzQ`: the rational value of `radialRootLipschitz` (`radialLipschitzQ_eq`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real PDE.Fluid.Stokes.Ball PDE.Analysis.SpecialFunctions

/-- The stored root `N / 2 ^ 64` as a rational. -/
def storedRootQ (md : RadialMode) : ℚ := md.numerator / 2 ^ 64

/-- The bound `(|α₀² - c| + δ (2 α₀ + δ)) / (α₀ - δ)` of `|α² - c| / α` for `|α - α₀| ≤ δ`. -/
def ratioBoundQ (α₀ c : ℚ) : ℚ :=
  (|α₀ ^ 2 - c| + (2 * α₀ + 1 / 2 ^ 64) / 2 ^ 64) / (α₀ - 1 / 2 ^ 64)

/-- The bound `|α₀² - c| + δ (2 α₀ + δ)` of `|α² - c|` for `|α - α₀| ≤ δ`. -/
def diffBoundQ (α₀ c : ℚ) : ℚ := |α₀ ^ 2 - c| + (2 * α₀ + 1 / 2 ^ 64) / 2 ^ 64

/-- The amplitude bound of a mode, in units of the frame weight: `(l + 1) A + 2 Y + Y (2l + 1) /
(l (l + 1))` (meridional, from `|A| ≤ |α² - (l + 2)(l - 1)| / α` and
`Y = |α² - l (l - 1)(l + 2)| / (2l + 1)`), `1` (azimuthal), `2` (the zero mode). -/
def radialAmpBound (md : RadialMode) : ℚ :=
  match md.kind with
  | .azimuthal => 1
  | .meridional =>
    if md.numerator = 0 then 2 else
      let l : ℚ := md.degree
      let a := ratioBoundQ (storedRootQ md) ((l + 2) * (l - 1))
      let y := diffBoundQ (storedRootQ md) (l * (l - 1) * (l + 2)) / (2 * l + 1)
      (l + 1) * a + 2 * y + y * (2 * l + 1) / (l * (l + 1))

/-- A root perturbation of at most `2^(-64)` changes a quadratic expression by at most the
stored-root difference bound, using a nonnegative stored centre. -/
theorem abs_sq_sub_le {α α₀ c : ℝ} (hα₀ : 0 ≤ α₀) (h : |α - α₀| ≤ 1 / 2 ^ 64) :
    |α ^ 2 - c| ≤ |α₀ ^ 2 - c| + (2 * α₀ + 1 / 2 ^ 64) / 2 ^ 64 := by
  have hd : |α ^ 2 - α₀ ^ 2| ≤ (2 * α₀ + 1 / 2 ^ 64) / 2 ^ 64 := by
    rw [show α ^ 2 - α₀ ^ 2 = (α - α₀) * (α - α₀ + 2 * α₀) by ring, abs_mul]
    have h1 : |α - α₀ + 2 * α₀| ≤ 1 / 2 ^ 64 + 2 * α₀ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * α₀)]
      linarith
    calc |α - α₀| * |α - α₀ + 2 * α₀| ≤ 1 / 2 ^ 64 * (1 / 2 ^ 64 + 2 * α₀) :=
          mul_le_mul h h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc |α ^ 2 - c| = |(α ^ 2 - α₀ ^ 2) + (α₀ ^ 2 - c)| := by ring_nf
    _ ≤ |α ^ 2 - α₀ ^ 2| + |α₀ ^ 2 - c| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Amplitudes from the stored root.** For a mode of degree `l ≥ 1` with stored root
`α₀ = N / 2 ^ 64 > 2 ^ (-64)` and a root `α` within `2 ^ (-64)`, the amplitudes of the
derivative bounds of the radial factors sum to at most the frame weight times
`radialAmpBound`. -/
theorem sum_basisRadialAmplitude_le {md : RadialMode} (hl : 1 ≤ md.degree) {α : ℝ}
    (hroot : md.numerator ≠ 0 → |α - storedRootQ md| ≤ 1 / 2 ^ 64 ∧ 1 < md.numerator)
    (hzero : md.numerator = 0 → α = 0) (j : Fin 3)
    (hj : j = if md.kind = .meridional then 0 else 2) :
    ∑ i, basisRadialAmplitude md.kind md.degree α i ≤
      radialFrameWeight md.kind α j * radialAmpBound md := by
  obtain ⟨k, l, N, K⟩ := md
  simp only at hl hroot hzero hj ⊢
  cases k with
  | azimuthal =>
    subst hj
    simp only [basisRadialAmplitude, radialFrameWeight, radialAmpBound, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  | meridional =>
    subst hj
    by_cases hN : N = 0
    · have hα := hzero hN
      subst hα
      simp [basisRadialAmplitude, radialFrameWeight, radialAmpBound, hN, Fin.sum_univ_three]
      norm_num
    obtain ⟨hα, hN1⟩ := hroot hN
    set α₀ : ℝ := ((storedRootQ ⟨.meridional, l, N, K⟩ : ℚ) : ℝ) with hα₀
    have hα₀v : α₀ = N / 2 ^ 64 := by
      rw [hα₀, storedRootQ]
      push_cast
      rfl
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN1
    have hα₀pos : 1 / 2 ^ 64 < α₀ := by
      rw [hα₀v]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hαpos : 0 < α - 0 := by
      have := (abs_le.mp hα).1
      linarith
    have hα0 : α ≠ 0 := by linarith
    have hαnn : 0 ≤ α := by linarith
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hsq : 0 < √(2 / π) := Real.sqrt_pos.mpr (by positivity)
    have hlo : α₀ - 1 / 2 ^ 64 ≤ α := by linarith [(abs_le.mp hα).1]
    have hlo0 : 0 < α₀ - 1 / 2 ^ 64 := by linarith
    -- the three pieces
    have hA : |besselBasisCoefficientA l α| ≤ √(2 / π) *
        ((|α₀ ^ 2 - (l + 2) * (l - 1)| + (2 * α₀ + 1 / 2 ^ 64) / 2 ^ 64) / (α₀ - 1 / 2 ^ 64)) := by
      unfold besselBasisCoefficientA
      rw [show -(α ^ 2 - (l + 2) * (l - 1)) * √(2 / π) * sphericalBesselJ l α / α =
        √(2 / π) * (-(α ^ 2 - ((l : ℝ) + 2) * (l - 1)) * sphericalBesselJ l α / α) by ring,
        abs_mul, abs_of_pos hsq]
      gcongr
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < α)]
      have hj := abs_sphericalBesselJ_le_one l α
      have hd := abs_sq_sub_le (c := ((l : ℝ) + 2) * (l - 1)) (by linarith) hα
      calc |α ^ 2 - ((l : ℝ) + 2) * (l - 1)| * |sphericalBesselJ l α| / α
          ≤ (|α₀ ^ 2 - (l + 2) * (l - 1)| + (2 * α₀ + 1 / 2 ^ 64) / 2 ^ 64) * 1 / α := by
            gcongr
        _ ≤ _ := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left (by positivity) hlo0 hlo
    have hY : |besselBasisCoefficientB l α * α / (2 * l + 1)| ≤ √(2 / π) *
        ((|α₀ ^ 2 - l * (l - 1) * (l + 2)| + (2 * α₀ + 1 / 2 ^ 64) / 2 ^ 64) / (2 * l + 1)) := by
      unfold besselBasisCoefficientB
      rw [show (α ^ 2 - l * (l - 1) * (l + 2)) * √(2 / π) / α * α / (2 * l + 1) =
        √(2 / π) * ((α ^ 2 - (l : ℝ) * (l - 1) * (l + 2)) / (2 * l + 1)) by field_simp,
        abs_mul, abs_of_pos hsq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * l + 1)]
      gcongr
      exact abs_sq_sub_le (by linarith) hα
    have hX : |besselBasisCoefficientB l α * α / ((2 * l + 1) * (l * (l + 1)))| * (2 * l + 1) =
        |besselBasisCoefficientB l α * α / (2 * l + 1)| * ((2 * l + 1) / (l * (l + 1))) := by
      rw [show besselBasisCoefficientB l α * α / ((2 * l + 1) * (l * (l + 1))) =
        besselBasisCoefficientB l α * α / (2 * l + 1) * (1 / (l * (l + 1))) by
          field_simp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (l * (l + 1)))]
      field_simp
    simp only [basisRadialAmplitude, radialFrameWeight, radialAmpBound, hα0, hN,
      ↓reduceIte, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
      Fin.reduceEq, add_zero]
    rw [hX, abs_mul, Nat.abs_cast]
    unfold ratioBoundQ diffBoundQ
    push_cast
    rw [← hα₀]
    have hlpos : (0 : ℝ) ≤ (2 * l + 1) / (l * (l + 1)) := by positivity
    calc (l : ℝ) * |besselBasisCoefficientA l α| + 2 * |besselBasisCoefficientB l α * α /
          (2 * l + 1)| + (|besselBasisCoefficientA l α| +
            |besselBasisCoefficientB l α * α / (2 * l + 1)| * ((2 * l + 1) / (l * (l + 1))))
        = (l + 1) * |besselBasisCoefficientA l α| +
            |besselBasisCoefficientB l α * α / (2 * l + 1)| *
              (2 + (2 * l + 1) / (l * (l + 1))) := by
          ring
      _ ≤ (l + 1) * (√(2 / π) * ((|α₀ ^ 2 - (l + 2) * (l - 1)| + (2 * α₀ + 1 / 2 ^ 64) / 2 ^ 64) /
            (α₀ - 1 / 2 ^ 64))) + (√(2 / π) * ((|α₀ ^ 2 - l * (l - 1) * (l + 2)| +
              (2 * α₀ + 1 / 2 ^ 64) / 2 ^ 64) / (2 * l + 1))) *
                (2 + (2 * l + 1) / (l * (l + 1))) := by gcongr
      _ = _ := by ring

/-- The rational value of `radialRootLipschitz` at the stored root and `δ = 2 ^ (-64)`. -/
def radialLipschitzQ (md : RadialMode) (c : ℕ) : ℚ :=
  match md.kind with
  | .azimuthal => if c = 0 then 1 else 0
  | .meridional =>
    if md.numerator = 0 then 0 else
      let l : ℚ := md.degree
      let α₀ := storedRootQ md
      let δ : ℚ := 1 / 2 ^ 64
      let A := 1 + |(l + 2) * (l - 1)| / ((α₀ - δ) * α₀) + |(α₀ ^ 2 - (l + 2) * (l - 1)) / α₀|
      let Y := (α₀ ^ 2 - l * (l - 1) * (l + 2)) / (2 * l + 1)
      if c = 0 then l * A + 2 * ((2 * α₀ + δ) / (2 * l + 1)) + 2 * |Y|
      else A + (2 * α₀ + δ) / (l * (l + 1)) + (2 * l + 1) * |Y / (l * (l + 1))|

/-- The rational Lipschitz expression is exactly the real root-sensitivity bound at the stored
64-bit root and uncertainty `2^(-64)`, including its zero-root branches. -/
theorem radialLipschitzQ_eq (md : RadialMode) (c : ℕ) :
    (radialLipschitzQ md c : ℝ) = radialRootLipschitz md (md.root 64) (1 / 2 ^ 64) c := by
  obtain ⟨k, l, N, K⟩ := md
  have hroot : (storedRootQ ⟨k, l, N, K⟩ : ℝ) = (RadialMode.root 64 ⟨k, l, N, K⟩) := by
    rw [storedRootQ, RadialMode.root]
    push_cast
    rfl
  cases k with
  | azimuthal =>
    unfold radialLipschitzQ radialRootLipschitz
    split_ifs <;> simp
  | meridional =>
    unfold radialLipschitzQ radialRootLipschitz
    simp only
    split_ifs
    · simp
    · rw [← hroot]
      simp only [radialLipschitzY, radialLipschitzA, radialCoeffY]
      push_cast
      ring
    · rw [← hroot]
      simp only [radialLipschitzX, radialLipschitzA, radialCoeffX, radialCoeffY]
      push_cast
      ring

end NavierStokes.Nonuniqueness.Ball
