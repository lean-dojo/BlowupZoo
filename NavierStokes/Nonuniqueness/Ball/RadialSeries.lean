/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.ModeIntegrals
public import PDE.Analysis.SpecialFunctions.SphericalBessel.ScaledSeries
import PDE.Analysis.SpecialFunctions.SphericalBessel.Bounds

/-!
# The radial factors of the basis functions as polynomials in `s = r / R`

With `√(2/π)` (and `√α` for the azimuthal family) taken out, the radial factors of the
basis functions on `B(0, 32)` are

* `Ỹ(s) = l Ã s^(l-1) + β_Y (j_{l-1}(α s) + j_{l+1}(α s))`,
* `X̃(s) = Ã s^(l-1) + β_X ((l + 1) j_{l-1}(α s) - l j_{l+1}(α s))`,
* `Z̃(s) = j_l(α s)`,

with `Ã = -(α² - (l+2)(l-1)) j_l(α) / α`, `β_Y = (α² - l(l-1)(l+2)) / (2l + 1)` and
`β_X = β_Y / (l (l + 1))` (`basisRadialProfile_eq`, `basisPolarProfile_eq`,
`basisAzimuthalProfile_eq`). Each is a polynomial in `s` up to the tails of the Bessel series:
`seriesCoeff m K α p` is the coefficient of `s ^ p` in the first `K` terms of `j_m(α s)`, and
`reducedRadialYCoeff`, `reducedRadialXCoeff` collect the coefficients of `Ỹ` and `X̃`, with
`j_l(α)` in `Ã` replaced by its first `K` terms. The approximation theorems
`abs_reducedRadialY_sub_sum_le`, `abs_reducedRadialX_sub_sum_le` and
`abs_sphericalBesselJ_mul_sub_seriesCoeff_le` hold uniformly on `[0, 1]`.

The coefficients are evaluated at a stored approximation `α₀` of the root; a root `α` within `δ`
of `α₀` moves the reduced factors by at most `δ` times explicit constants
(`abs_reducedRadialY_sub_le`, `abs_reducedRadialX_sub_le`, and `abs_sphericalBesselJ_mul_sub_le`
for `Z̃`), because `j_l` is bounded by one and `1`-Lipschitz.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset
open PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball

/-- The coefficient `Ã = -(α² - (l + 2)(l - 1)) j_l(α) / α` of `s ^ (l - 1)`. -/
def radialCoeffA (l : ℕ) (α : ℝ) : ℝ :=
  -(α ^ 2 - (l + 2) * (l - 1)) * sphericalBesselJ l α / α

/-- The factor `β_Y = (α² - l (l - 1)(l + 2)) / (2l + 1)` of the Bessel part of `Ỹ`. -/
def radialCoeffY (l : ℕ) (α : ℝ) : ℝ := (α ^ 2 - l * (l - 1) * (l + 2)) / (2 * l + 1)

/-- The factor `β_X = β_Y / (l (l + 1))` of the Bessel part of `X̃`. -/
def radialCoeffX (l : ℕ) (α : ℝ) : ℝ := radialCoeffY l α / (l * (l + 1))

/-- The reduced radial factor `Ỹ` of a meridional basis function. -/
def reducedRadialY (l : ℕ) (α s : ℝ) : ℝ :=
  l * radialCoeffA l α * s ^ (l - 1) +
    radialCoeffY l α * (sphericalBesselJ (l - 1) (α * s) + sphericalBesselJ (l + 1) (α * s))

/-- The reduced polar factor `X̃` of a meridional basis function. -/
def reducedRadialX (l : ℕ) (α s : ℝ) : ℝ :=
  radialCoeffA l α * s ^ (l - 1) +
    radialCoeffX l α * ((l + 1) * sphericalBesselJ (l - 1) (α * s) -
      l * sphericalBesselJ (l + 1) (α * s))

/-- For nonzero root parameter, the meridional radial profile is `√(2/π)` times the reduced radial-Y
function at normalized radius. -/
theorem basisRadialProfile_eq {R : ℝ} (l : ℕ) {α : ℝ} (hα : α ≠ 0) (r : ℝ) :
    basisRadialProfile R l α r = √(2 / π) * reducedRadialY l α (r / R) := by
  unfold basisRadialProfile reducedRadialY radialCoeffA radialCoeffY besselBasisCoefficientA
    besselBasisCoefficientB
  have h2 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- For degree at least one and nonzero root parameter, the meridional polar profile is `√(2/π)`
times the reduced radial-X function. -/
theorem basisPolarProfile_eq {R : ℝ} {l : ℕ} (hl : 1 ≤ l) {α : ℝ} (hα : α ≠ 0) (r : ℝ) :
    basisPolarProfile R l α r = √(2 / π) * reducedRadialX l α (r / R) := by
  unfold basisPolarProfile reducedRadialX radialCoeffA radialCoeffX radialCoeffY
    besselBasisCoefficientA besselBasisCoefficientB
  have h2 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The azimuthal profile is the spherical Bessel function at normalized radius with prefactor
`√(2α/π)`. -/
theorem basisAzimuthalProfile_eq (R : ℝ) (l : ℕ) (α r : ℝ) :
    basisAzimuthalProfile R l α r = √(2 * α / π) * sphericalBesselJ l (α * (r / R)) := rfl

/-! ### Polynomial coefficients -/

/-- The coefficient of `s ^ p` in the first `K` terms of the series of `j_m (α s)`. -/
def seriesCoeff (m K : ℕ) (α : ℝ) (p : ℕ) : ℝ :=
  if m ≤ p ∧ (p - m) % 2 = 0 ∧ (p - m) / 2 < K then
    sphericalBesselScaledTerm m ((p - m) / 2) α else 0

/-- The collected coefficients give back the truncated series when `m + 2K ≤ N`. -/
theorem sum_seriesCoeff_mul_pow {m K N : ℕ} (hN : m + 2 * K ≤ N) (α s : ℝ) :
    ∑ p ∈ range N, seriesCoeff m K α p * s ^ p =
      ∑ t ∈ range K, sphericalBesselScaledTerm m t α * s ^ (m + 2 * t) := by
  have hinj : Set.InjOn (fun t ↦ m + 2 * t) (range K) := fun a _ b _ h ↦ by
    simp only at h
    omega
  have hsub : (range K).image (fun t ↦ m + 2 * t) ⊆ range N := by
    intro p hp
    simp only [mem_image, mem_range] at hp ⊢
    obtain ⟨t, ht, rfl⟩ := hp
    omega
  have hzero : ∀ p ∈ range N, p ∉ (range K).image (fun t ↦ m + 2 * t) →
      seriesCoeff m K α p * s ^ p = 0 := by
    intro p _ hp
    simp only [mem_image, mem_range, not_exists, not_and] at hp
    unfold seriesCoeff
    split_ifs with h
    · exact absurd (by omega) (hp ((p - m) / 2) h.2.2)
    · exact zero_mul _
  rw [← sum_subset hsub hzero, sum_image hinj]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [mem_range] at ht
  unfold seriesCoeff
  split_ifs with h
  · congr 2
    omega
  · exact absurd ⟨by omega, by omega, by omega⟩ h

/-- The polynomial approximation of `s ↦ j_m (α s)` in collected coefficients. -/
theorem abs_sphericalBesselJ_mul_sub_seriesCoeff_le {m K N : ℕ} (hN : m + 2 * K ≤ N) {α s : ℝ}
    (hα : 0 ≤ α) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hK : α ^ 2 ≤ 2 * (K + 1) * (2 * m + 2 * K + 3)) :
    |sphericalBesselJ m (α * s) - ∑ p ∈ range N, seriesCoeff m K α p * s ^ p| ≤
      sphericalBesselTailBound m K α := by
  rw [sum_seriesCoeff_mul_pow hN]
  exact abs_sphericalBesselJ_mul_sub_sum_le hα hs₀ hs₁ hK

/-- `Ã` with `j_l (α)` replaced by its first `K` terms. -/
def radialCoeffATrunc (l K : ℕ) (α : ℝ) : ℝ :=
  -(α ^ 2 - (l + 2) * (l - 1)) * (∑ t ∈ range K, sphericalBesselScaledTerm l t α) / α

/-- Under the geometric-tail condition, truncating coefficient A incurs at most its prefactor times
the Bessel tail bound. -/
theorem abs_radialCoeffA_sub_radialCoeffATrunc_le {l K : ℕ} {α : ℝ} (hα : 0 < α)
    (hK : α ^ 2 ≤ 2 * (K + 1) * (2 * l + 2 * K + 3)) :
    |radialCoeffA l α - radialCoeffATrunc l K α| ≤
      |(α ^ 2 - (l + 2) * (l - 1)) / α| * sphericalBesselTailBound l K α := by
  have h := abs_sphericalBesselJ_mul_sub_sum_le (m := l) (K := K) (s := 1) hα.le zero_le_one
    le_rfl hK
  simp only [mul_one, one_pow] at h
  have : radialCoeffA l α - radialCoeffATrunc l K α =
      -((α ^ 2 - (l + 2) * (l - 1)) / α) *
        (sphericalBesselJ l α - ∑ t ∈ range K, sphericalBesselScaledTerm l t α) := by
    unfold radialCoeffA radialCoeffATrunc
    ring
  rw [this, abs_mul, abs_neg]
  gcongr

/-- The coefficient of `s ^ p` in the polynomial approximation of `Ỹ`. -/
def reducedRadialYCoeff (l K : ℕ) (α : ℝ) (p : ℕ) : ℝ :=
  (if p = l - 1 then l * radialCoeffATrunc l K α else 0) +
    radialCoeffY l α * (seriesCoeff (l - 1) K α p + seriesCoeff (l + 1) K α p)

/-- The coefficient of `s ^ p` in the polynomial approximation of `X̃`. -/
def reducedRadialXCoeff (l K : ℕ) (α : ℝ) (p : ℕ) : ℝ :=
  (if p = l - 1 then radialCoeffATrunc l K α else 0) +
    radialCoeffX l α * ((l + 1) * seriesCoeff (l - 1) K α p - l * seriesCoeff (l + 1) K α p)

/-- The tail bound of the polynomial approximation of `Ỹ`. -/
def reducedRadialYTail (l K : ℕ) (α : ℝ) : ℝ :=
  l * (|(α ^ 2 - (l + 2) * (l - 1)) / α| * sphericalBesselTailBound l K α) +
    |radialCoeffY l α| * (sphericalBesselTailBound (l - 1) K α +
      sphericalBesselTailBound (l + 1) K α)

/-- The tail bound of the polynomial approximation of `X̃`. -/
def reducedRadialXTail (l K : ℕ) (α : ℝ) : ℝ :=
  |(α ^ 2 - (l + 2) * (l - 1)) / α| * sphericalBesselTailBound l K α +
    |radialCoeffX l α| * ((l + 1) * sphericalBesselTailBound (l - 1) K α +
      l * sphericalBesselTailBound (l + 1) K α)

private theorem sum_ite_eq_pow {l N : ℕ} (hN : l - 1 < N) (c s : ℝ) :
    ∑ p ∈ range N, (if p = l - 1 then c else 0) * s ^ p = c * s ^ (l - 1) := by
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq' (range N) (l - 1) (fun p ↦ c * s ^ p)]
  simp [hN]

/-- On normalized radii `[0,1]`, the sufficiently long radial-Y polynomial approximation has error
bounded by `reducedRadialYTail` under the stated tail condition. -/
theorem abs_reducedRadialY_sub_sum_le {l K N : ℕ} (hl : 1 ≤ l) (hN : l + 1 + 2 * K ≤ N)
    {α s : ℝ} (hα : 0 < α) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hK : α ^ 2 ≤ 2 * (K + 1) * (2 * (l - 1 : ℕ) + 2 * K + 3)) :
    |reducedRadialY l α s - ∑ p ∈ range N, reducedRadialYCoeff l K α p * s ^ p| ≤
      reducedRadialYTail l K α := by
  have hK₁ : α ^ 2 ≤ 2 * (K + 1) * (2 * l + 2 * K + 3) := hK.trans (by
    gcongr; exact_mod_cast Nat.sub_le l 1)
  have hK₂ : α ^ 2 ≤ 2 * (K + 1) * (2 * (l + 1 : ℕ) + 2 * K + 3) := hK.trans (by
    gcongr; omega)
  have hA := abs_radialCoeffA_sub_radialCoeffATrunc_le (l := l) (K := K) hα hK₁
  have hj₁ := abs_sphericalBesselJ_mul_sub_seriesCoeff_le (m := l - 1) (K := K) (N := N)
    (by omega) hα.le hs₀ hs₁ hK
  have hj₂ := abs_sphericalBesselJ_mul_sub_seriesCoeff_le (m := l + 1) (K := K) (N := N)
    (by omega) hα.le hs₀ hs₁ hK₂
  have hsum : ∑ p ∈ range N, reducedRadialYCoeff l K α p * s ^ p =
      l * radialCoeffATrunc l K α * s ^ (l - 1) + radialCoeffY l α *
        (∑ p ∈ range N, seriesCoeff (l - 1) K α p * s ^ p +
          ∑ p ∈ range N, seriesCoeff (l + 1) K α p * s ^ p) := by
    simp only [reducedRadialYCoeff, add_mul, sum_add_distrib]
    rw [sum_ite_eq_pow (by omega), mul_add, mul_sum, mul_sum]
    congr 1
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ by ring
  rw [hsum]
  have hs1 : |s ^ (l - 1)| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hs₀ _)]; exact pow_le_one₀ hs₀ hs₁
  have hdiff : reducedRadialY l α s - (l * radialCoeffATrunc l K α * s ^ (l - 1) +
      radialCoeffY l α * (∑ p ∈ range N, seriesCoeff (l - 1) K α p * s ^ p +
        ∑ p ∈ range N, seriesCoeff (l + 1) K α p * s ^ p)) =
      l * (radialCoeffA l α - radialCoeffATrunc l K α) * s ^ (l - 1) +
        radialCoeffY l α * ((sphericalBesselJ (l - 1) (α * s) -
          ∑ p ∈ range N, seriesCoeff (l - 1) K α p * s ^ p) +
          (sphericalBesselJ (l + 1) (α * s) -
            ∑ p ∈ range N, seriesCoeff (l + 1) K α p * s ^ p)) := by
    unfold reducedRadialY
    ring
  rw [hdiff]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  calc _ ≤ |(l : ℝ) * (radialCoeffA l α - radialCoeffATrunc l K α) * s ^ (l - 1)| +
        |radialCoeffY l α * ((sphericalBesselJ (l - 1) (α * s) -
          ∑ p ∈ range N, seriesCoeff (l - 1) K α p * s ^ p) +
          (sphericalBesselJ (l + 1) (α * s) -
            ∑ p ∈ range N, seriesCoeff (l + 1) K α p * s ^ p))| := abs_add_le _ _
    _ ≤ l * (|(α ^ 2 - (l + 2) * (l - 1)) / α| * sphericalBesselTailBound l K α) * 1 +
        |radialCoeffY l α| * (sphericalBesselTailBound (l - 1) K α +
          sphericalBesselTailBound (l + 1) K α) := by
      gcongr
      · rw [abs_mul, abs_mul, abs_of_nonneg hl0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hA hl0) hs1 (abs_nonneg _)
          (mul_nonneg hl0 (mul_nonneg (abs_nonneg _) (sphericalBesselTailBound_nonneg l K hα.le)))
      · rw [abs_mul]
        gcongr
        exact (abs_add_le _ _).trans (add_le_add hj₁ hj₂)
    _ = reducedRadialYTail l K α := by unfold reducedRadialYTail; ring

/-- On normalized radii `[0,1]`, the sufficiently long radial-X polynomial approximation has error
bounded by `reducedRadialXTail` under the stated tail condition. -/
theorem abs_reducedRadialX_sub_sum_le {l K N : ℕ} (hl : 1 ≤ l) (hN : l + 1 + 2 * K ≤ N)
    {α s : ℝ} (hα : 0 < α) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hK : α ^ 2 ≤ 2 * (K + 1) * (2 * (l - 1 : ℕ) + 2 * K + 3)) :
    |reducedRadialX l α s - ∑ p ∈ range N, reducedRadialXCoeff l K α p * s ^ p| ≤
      reducedRadialXTail l K α := by
  have hK₁ : α ^ 2 ≤ 2 * (K + 1) * (2 * l + 2 * K + 3) := hK.trans (by
    gcongr; exact_mod_cast Nat.sub_le l 1)
  have hK₂ : α ^ 2 ≤ 2 * (K + 1) * (2 * (l + 1 : ℕ) + 2 * K + 3) := hK.trans (by
    gcongr; omega)
  have hA := abs_radialCoeffA_sub_radialCoeffATrunc_le (l := l) (K := K) hα hK₁
  have hj₁ := abs_sphericalBesselJ_mul_sub_seriesCoeff_le (m := l - 1) (K := K) (N := N)
    (by omega) hα.le hs₀ hs₁ hK
  have hj₂ := abs_sphericalBesselJ_mul_sub_seriesCoeff_le (m := l + 1) (K := K) (N := N)
    (by omega) hα.le hs₀ hs₁ hK₂
  have hsum : ∑ p ∈ range N, reducedRadialXCoeff l K α p * s ^ p =
      radialCoeffATrunc l K α * s ^ (l - 1) + radialCoeffX l α *
        ((l + 1) * ∑ p ∈ range N, seriesCoeff (l - 1) K α p * s ^ p -
          l * ∑ p ∈ range N, seriesCoeff (l + 1) K α p * s ^ p) := by
    have hb : ∑ p ∈ range N, radialCoeffX l α * ((l + 1) * seriesCoeff (l - 1) K α p -
        l * seriesCoeff (l + 1) K α p) * s ^ p = radialCoeffX l α *
          ((l + 1) * ∑ p ∈ range N, seriesCoeff (l - 1) K α p * s ^ p -
            l * ∑ p ∈ range N, seriesCoeff (l + 1) K α p * s ^ p) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun p _ ↦ by ring
    have hp : ∀ p, reducedRadialXCoeff l K α p * s ^ p =
        (if p = l - 1 then radialCoeffATrunc l K α else 0) * s ^ p + radialCoeffX l α *
          ((l + 1) * seriesCoeff (l - 1) K α p - l * seriesCoeff (l + 1) K α p) * s ^ p :=
      fun p ↦ by unfold reducedRadialXCoeff; ring
    rw [sum_congr rfl fun p _ ↦ hp p, sum_add_distrib, sum_ite_eq_pow (by omega), hb]
  rw [hsum]
  have hs1 : |s ^ (l - 1)| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hs₀ _)]; exact pow_le_one₀ hs₀ hs₁
  have hdiff : reducedRadialX l α s - (radialCoeffATrunc l K α * s ^ (l - 1) +
      radialCoeffX l α * ((l + 1) * ∑ p ∈ range N, seriesCoeff (l - 1) K α p * s ^ p -
        l * ∑ p ∈ range N, seriesCoeff (l + 1) K α p * s ^ p)) =
      (radialCoeffA l α - radialCoeffATrunc l K α) * s ^ (l - 1) +
        radialCoeffX l α * ((l + 1) * (sphericalBesselJ (l - 1) (α * s) -
          ∑ p ∈ range N, seriesCoeff (l - 1) K α p * s ^ p) -
          l * (sphericalBesselJ (l + 1) (α * s) -
            ∑ p ∈ range N, seriesCoeff (l + 1) K α p * s ^ p)) := by
    unfold reducedRadialX
    ring
  rw [hdiff]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hl1 : (0 : ℝ) ≤ l + 1 := by positivity
  calc _ ≤ |(radialCoeffA l α - radialCoeffATrunc l K α) * s ^ (l - 1)| +
        |radialCoeffX l α * ((l + 1) * (sphericalBesselJ (l - 1) (α * s) -
          ∑ p ∈ range N, seriesCoeff (l - 1) K α p * s ^ p) -
          l * (sphericalBesselJ (l + 1) (α * s) -
            ∑ p ∈ range N, seriesCoeff (l + 1) K α p * s ^ p))| := abs_add_le _ _
    _ ≤ (|(α ^ 2 - (l + 2) * (l - 1)) / α| * sphericalBesselTailBound l K α) * 1 +
        |radialCoeffX l α| * ((l + 1) * sphericalBesselTailBound (l - 1) K α +
          l * sphericalBesselTailBound (l + 1) K α) := by
      gcongr
      · rw [abs_mul]
        exact mul_le_mul hA hs1 (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (sphericalBesselTailBound_nonneg l K hα.le))
      · rw [abs_mul]
        gcongr
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hl1]; gcongr
        · rw [abs_mul, abs_of_nonneg hl0]; gcongr
    _ = reducedRadialXTail l K α := by unfold reducedRadialXTail; ring

/-! ### Moving the root -/

/-- The constant `1 + |c| / ((α₀ - δ) α₀) + |α₀ - c / α₀|`, `c = (l + 2)(l - 1)`, of the
perturbation of `Ã`. -/
def radialLipschitzA (l : ℕ) (α₀ δ : ℝ) : ℝ :=
  1 + |((l : ℝ) + 2) * (l - 1)| / ((α₀ - δ) * α₀) + |(α₀ ^ 2 - (l + 2) * (l - 1)) / α₀|

/-- The perturbation constant of `Ỹ`. -/
def radialLipschitzY (l : ℕ) (α₀ δ : ℝ) : ℝ :=
  l * radialLipschitzA l α₀ δ + 2 * ((2 * α₀ + δ) / (2 * l + 1)) + 2 * |radialCoeffY l α₀|

/-- The perturbation constant of `X̃`. -/
def radialLipschitzX (l : ℕ) (α₀ δ : ℝ) : ℝ :=
  radialLipschitzA l α₀ δ + (2 * α₀ + δ) / (l * (l + 1)) + (2 * l + 1) * |radialCoeffX l α₀|

/-- Inside a root interval bounded away from zero, coefficient A varies by at most the root radius
times `radialLipschitzA`. -/
theorem abs_radialCoeffA_sub_radialCoeffA_le {l : ℕ} {α α₀ δ : ℝ} (hδα : δ < α₀) (hδ : 0 ≤ δ)
    (hα : |α - α₀| ≤ δ) :
    |radialCoeffA l α - radialCoeffA l α₀| ≤ δ * radialLipschitzA l α₀ δ := by
  have hα₀ : 0 < α₀ := hδ.trans_lt hδα
  have hlo : α₀ - δ ≤ α := by linarith [(abs_le.mp hα).1]
  have hαpos : 0 < α := (sub_pos.mpr hδα).trans_le hlo
  set c : ℝ := ((l : ℝ) + 2) * (l - 1)
  have hf : ∀ x : ℝ, 0 < x → radialCoeffA l x = -((x ^ 2 - c) / x) * sphericalBesselJ l x :=
    fun x hx ↦ by unfold radialCoeffA; ring
  rw [hf α hαpos, hf α₀ hα₀]
  have hj := abs_sphericalBesselJ_le_one l α
  have hjd := abs_sphericalBesselJ_sub_le l α α₀
  have hfd : (α ^ 2 - c) / α - (α₀ ^ 2 - c) / α₀ = (α - α₀) * (1 + c / (α * α₀)) := by
    field_simp
    ring
  have hden : (α₀ - δ) * α₀ ≤ α * α₀ := by nlinarith
  have hpos : 0 < (α₀ - δ) * α₀ := mul_pos (sub_pos.mpr hδα) hα₀
  have hq : |c / (α * α₀)| ≤ |c| / ((α₀ - δ) * α₀) := by
    rw [abs_div, abs_of_pos (mul_pos hαpos hα₀)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hpos hden
  have h1 : |(α ^ 2 - c) / α - (α₀ ^ 2 - c) / α₀| ≤ δ * (1 + |c| / ((α₀ - δ) * α₀)) := by
    rw [hfd, abs_mul]
    exact mul_le_mul hα ((abs_add_le _ _).trans (by rw [abs_one]; linarith)) (abs_nonneg _) hδ
  calc |-((α ^ 2 - c) / α) * sphericalBesselJ l α - -((α₀ ^ 2 - c) / α₀) * sphericalBesselJ l α₀|
      = |((α ^ 2 - c) / α - (α₀ ^ 2 - c) / α₀) * sphericalBesselJ l α +
          (α₀ ^ 2 - c) / α₀ * (sphericalBesselJ l α - sphericalBesselJ l α₀)| := by
        rw [← abs_neg]; congr 1; ring
    _ ≤ |(α ^ 2 - c) / α - (α₀ ^ 2 - c) / α₀| * 1 + |(α₀ ^ 2 - c) / α₀| * δ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
        · exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left (hjd.trans hα) (abs_nonneg _)
    _ ≤ δ * (1 + |c| / ((α₀ - δ) * α₀)) + |(α₀ ^ 2 - c) / α₀| * δ := by linarith
    _ = δ * radialLipschitzA l α₀ δ := by unfold radialLipschitzA; ring

/-- For `s ∈ [0, 1]`, moving `α` by at most `δ` moves `j_m(α s)` by at most `δ`. -/
theorem abs_sphericalBesselJ_mul_sub_le (m : ℕ) {α α₀ δ s : ℝ} (hα : |α - α₀| ≤ δ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    |sphericalBesselJ m (α * s) - sphericalBesselJ m (α₀ * s)| ≤ δ := by
  refine (abs_sphericalBesselJ_sub_le m _ _).trans ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg hs₀]
  calc |α - α₀| * s ≤ δ * 1 := mul_le_mul hα hs₁ hs₀ ((abs_nonneg _).trans hα)
    _ = δ := mul_one δ

private theorem abs_sq_sub_sq_le {α α₀ δ : ℝ} (hδα : δ < α₀) (hδ : 0 ≤ δ)
    (hα : |α - α₀| ≤ δ) : |α ^ 2 - α₀ ^ 2| ≤ δ * (2 * α₀ + δ) := by
  have hα₀ : 0 < α₀ := hδ.trans_lt hδα
  have h := abs_le.mp hα
  rw [show α ^ 2 - α₀ ^ 2 = (α - α₀) * (α + α₀) by ring, abs_mul]
  have hs : |α + α₀| ≤ 2 * α₀ + δ := by
    rw [abs_le]; constructor <;> linarith
  exact mul_le_mul hα hs (abs_nonneg _) hδ

/-- Moving the root by at most `δ` moves `Ỹ` by at most `δ` times `radialLipschitzY`. -/
theorem abs_reducedRadialY_sub_le (l : ℕ) {α α₀ δ s : ℝ} (hδα : δ < α₀) (hδ : 0 ≤ δ)
    (hα : |α - α₀| ≤ δ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    |reducedRadialY l α s - reducedRadialY l α₀ s| ≤ δ * radialLipschitzY l α₀ δ := by
  have hA := abs_radialCoeffA_sub_radialCoeffA_le (l := l) hδα hδ hα
  have hs1 : |s ^ (l - 1)| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hs₀ _)]; exact pow_le_one₀ hs₀ hs₁
  have hj₁ := abs_sphericalBesselJ_mul_sub_le (l - 1) hα hs₀ hs₁
  have hj₂ := abs_sphericalBesselJ_mul_sub_le (l + 1) hα hs₀ hs₁
  have hb₁ := abs_sphericalBesselJ_le_one (l - 1) (α * s)
  have hb₂ := abs_sphericalBesselJ_le_one (l + 1) (α * s)
  have hY : |radialCoeffY l α - radialCoeffY l α₀| ≤ δ * ((2 * α₀ + δ) / (2 * l + 1)) := by
    have h2 : (0 : ℝ) < 2 * l + 1 := by positivity
    rw [show radialCoeffY l α - radialCoeffY l α₀ = (α ^ 2 - α₀ ^ 2) / (2 * l + 1) by
      unfold radialCoeffY; ring, abs_div, abs_of_pos h2, mul_div_assoc']
    exact div_le_div_of_nonneg_right (abs_sq_sub_sq_le hδα hδ hα) h2.le
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  calc |reducedRadialY l α s - reducedRadialY l α₀ s|
      = |l * (radialCoeffA l α - radialCoeffA l α₀) * s ^ (l - 1) +
          ((radialCoeffY l α - radialCoeffY l α₀) *
            (sphericalBesselJ (l - 1) (α * s) + sphericalBesselJ (l + 1) (α * s)) +
          radialCoeffY l α₀ * ((sphericalBesselJ (l - 1) (α * s) -
            sphericalBesselJ (l - 1) (α₀ * s)) + (sphericalBesselJ (l + 1) (α * s) -
              sphericalBesselJ (l + 1) (α₀ * s))))| := by
        unfold reducedRadialY; congr 1; ring
    _ ≤ l * (δ * radialLipschitzA l α₀ δ) * 1 +
          (δ * ((2 * α₀ + δ) / (2 * l + 1)) * 2 + |radialCoeffY l α₀| * (δ + δ)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
        · rw [abs_mul, abs_mul, abs_of_nonneg hl0]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hA hl0) hs1 (abs_nonneg _)
            (mul_nonneg hl0 ((abs_nonneg _).trans hA))
        · rw [abs_mul]
          exact mul_le_mul hY ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
            ((abs_nonneg _).trans hY)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hj₁ hj₂))
            (abs_nonneg _)
    _ = δ * radialLipschitzY l α₀ δ := by unfold radialLipschitzY; ring

/-- Moving the root by at most `δ` moves `X̃` by at most `δ` times `radialLipschitzX`. -/
theorem abs_reducedRadialX_sub_le {l : ℕ} (hl : 1 ≤ l) {α α₀ δ s : ℝ} (hδα : δ < α₀)
    (hδ : 0 ≤ δ) (hα : |α - α₀| ≤ δ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    |reducedRadialX l α s - reducedRadialX l α₀ s| ≤ δ * radialLipschitzX l α₀ δ := by
  have hA := abs_radialCoeffA_sub_radialCoeffA_le (l := l) hδα hδ hα
  have hs1 : |s ^ (l - 1)| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hs₀ _)]; exact pow_le_one₀ hs₀ hs₁
  have hj₁ := abs_sphericalBesselJ_mul_sub_le (l - 1) hα hs₀ hs₁
  have hj₂ := abs_sphericalBesselJ_mul_sub_le (l + 1) hα hs₀ hs₁
  have hb₁ := abs_sphericalBesselJ_le_one (l - 1) (α * s)
  have hb₂ := abs_sphericalBesselJ_le_one (l + 1) (α * s)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hll : (0 : ℝ) < l * (l + 1) := by positivity
  have hX : |radialCoeffX l α - radialCoeffX l α₀| ≤
      δ * ((2 * α₀ + δ) / (l * (l + 1))) / (2 * l + 1) := by
    have h2 : (0 : ℝ) < 2 * l + 1 := by positivity
    rw [show radialCoeffX l α - radialCoeffX l α₀ =
        (α ^ 2 - α₀ ^ 2) / (l * (l + 1)) / (2 * l + 1) by
      unfold radialCoeffX radialCoeffY; field_simp; ring, abs_div, abs_div, abs_of_pos h2,
      abs_of_pos hll, mul_div_assoc']
    gcongr
    exact abs_sq_sub_sq_le hδα hδ hα
  have hcomb : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |(l + 1) * a - l * b| ≤ 2 * l + 1 := by
    intro a b ha hb
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < l + 1), abs_of_pos hl0]
    nlinarith
  have h2 : (0 : ℝ) < 2 * l + 1 := by positivity
  calc |reducedRadialX l α s - reducedRadialX l α₀ s|
      = |(radialCoeffA l α - radialCoeffA l α₀) * s ^ (l - 1) +
          ((radialCoeffX l α - radialCoeffX l α₀) *
            ((l + 1) * sphericalBesselJ (l - 1) (α * s) - l * sphericalBesselJ (l + 1) (α * s)) +
          radialCoeffX l α₀ * ((l + 1) * (sphericalBesselJ (l - 1) (α * s) -
            sphericalBesselJ (l - 1) (α₀ * s)) - l * (sphericalBesselJ (l + 1) (α * s) -
              sphericalBesselJ (l + 1) (α₀ * s))))| := by
        unfold reducedRadialX; congr 1; ring
    _ ≤ δ * radialLipschitzA l α₀ δ * 1 +
          (δ * ((2 * α₀ + δ) / (l * (l + 1))) / (2 * l + 1) * (2 * l + 1) +
            |radialCoeffX l α₀| * ((2 * l + 1) * δ)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
        · rw [abs_mul]
          exact mul_le_mul hA hs1 (abs_nonneg _) ((abs_nonneg _).trans hA)
        · rw [abs_mul]
          exact mul_le_mul hX (hcomb _ _ hb₁ hb₂) (abs_nonneg _) ((abs_nonneg _).trans hX)
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < l + 1), abs_of_pos hl0]
          nlinarith [abs_nonneg (sphericalBesselJ (l - 1) (α * s) -
            sphericalBesselJ (l - 1) (α₀ * s)), abs_nonneg (sphericalBesselJ (l + 1) (α * s) -
              sphericalBesselJ (l + 1) (α₀ * s))]
    _ = δ * radialLipschitzX l α₀ δ := by
        unfold radialLipschitzX; field_simp; ring

end NavierStokes.Nonuniqueness.Ball
