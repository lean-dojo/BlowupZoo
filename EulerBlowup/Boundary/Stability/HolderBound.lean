/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ModifiedEnergy
public import EulerBlowup.Boundary.Velocity.SourceBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import BoussinesqBlowup.Boundary.Analysis.HolderGap
import Mathlib.Analysis.Calculus.MeanValue
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Analysis.Scalar.Powers.Basic

/-!
# The Hölder bound of the vorticity from the modified energy

## Motivation

The continuation criterion needs a Hölder bound of the vorticity itself, while the energy
controls a weighted Hölder seminorm of `ω₁`. Is `ω₁` `1/2`-Hölder on bounded parts of the
quadrant, with a constant proportional to the energy? (step 5 of the Euler outline, global
existence; question `bb-steps`)

## The idea

The modified energy `E_{4,m}(W₁, W)` of Chen and Hou, Part I (6.75), contains the weighted
Hölder seminorm `τ₁⁻¹ [ω₁ ψ₁]_{C^{1/2}_{g₁}}` and the axis term `τ₁⁻¹ √2 ‖ω₁ φ₄‖`,
`φ₄ = ψ₁ |x₁|^(-1/2)`, with `τ₁ = 5`. Since `g₁(h) ≥ |h|^(-1/2) / 2`, the first makes `F = ω₁ ψ₁`
a `1/2`-Hölder function on the quadrant with constant `10 E`, and the second bounds
`|F(x)| ≤ 4 E √x₁`. The inverse weight is the radial function `1/ψ₁(x) = q(|x|)`,
`q(r) = r² / (1 + r^(3/2)/2 + r^(11/6)/5)`, which is bounded by `r²` and Lipschitz on `[0, R]`. So
`ω₁ = F q(|x|)` is `1/2`-Hölder on the part of the quadrant in the disk of radius `R`, with a
constant `C(R) E`. This is the Hölder bound behind the Kato estimate of the velocity gradient in
the continuation argument.

## Main results

* `exists_abs_omega_sub_le_of_modifiedEnergy₄`: for `R > 0` there is `C ≥ 0` with
  `|ω₁(x) - ω₁(z)| ≤ C E |x - z|^{1/2}` for `x`, `z` in the quadrant inside the disk of radius
  `R`, whenever `E_{4,m}(W₁, W) ≤ E` (all states, all `ν`; `C = 10 R² + 4 √R L(R) √(2R)`).
* `inverseHolderWeight` (definition) and `holderWeight_zero_mul_inverseHolderWeight`:
  `ψ₁(x) q(|x|) = 1` away from the origin.
* `abs_inverseHolderWeight_sub_le`: `|q(r) - q(s)| ≤ L(R) |r - s|` on `[0, R]`, with
  `L(R) = inverseHolderWeightLipschitz R`.
* `abs_omega_mul_holderWeight_le` and `abs_omega_mul_holderWeight_sub_le`: `|ω₁ ψ₁| ≤ 4 E √x₁`
  and `|ω₁ψ₁(x) - ω₁ψ₁(z)| ≤ 10 E |x - z|^{1/2}` on the quadrant (all states with
  `E_{4,m}(W₁, W) ≤ E`).

## Relations

The energy and its components are in `ModifiedEnergy.lean`; the lower bound of the gap weight is
in `BoussinesqBlowup/Boundary/Analysis/HolderGap.lean`. `exists_isGlobalWallSolution`
(`Closing.lean`) uses `exists_abs_omega_sub_le_of_modifiedEnergy₄` for the Hölder bound of the
vorticity perturbation that `IsWallNormalizationSetting.eq_top_of_forall_near`
(`GlobalExistence.lean`) needs. No other module uses the results of this module.

## What stays open

Nothing in this module. The bound holds on bounded parts of the quadrant only, with a constant
that grows with `R`.
-/

@[expose] public noncomputable section

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup
open scoped ENNReal

set_option linter.missingDocs true

/-! ### The inverse of the Hölder weight -/

/-- The radial inverse `q(r) = r² / (1 + r^(3/2)/2 + r^(11/6)/5)` of the Hölder weight
`ψ₁ = |x|⁻² + |x|^(-1/2)/2 + |x|^(-1/6)/5`. -/
def inverseHolderWeight (r : ℝ) : ℝ :=
  r ^ 2 / (1 + r ^ (3 / 2 : ℝ) / 2 + r ^ (11 / 6 : ℝ) / 5)

/-- The denominator of `q` is at least `1` for `r ≥ 0`. -/
theorem one_le_inverseHolderWeight_den {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ 1 + r ^ (3 / 2 : ℝ) / 2 + r ^ (11 / 6 : ℝ) / 5 := by
  have := Real.rpow_nonneg hr (3 / 2 : ℝ)
  have := Real.rpow_nonneg hr (11 / 6 : ℝ)
  linarith

/-- `0 ≤ q(r) ≤ r²` for `r ≥ 0`. -/
theorem inverseHolderWeight_le {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ inverseHolderWeight r ∧ inverseHolderWeight r ≤ r ^ 2 := by
  have hD := one_le_inverseHolderWeight_den hr
  refine ⟨div_nonneg (sq_nonneg r) (by linarith), ?_⟩
  rw [inverseHolderWeight, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg r]

/-- **`ψ₁ q(|x|) = 1`** away from the origin. -/
theorem holderWeight_zero_mul_inverseHolderWeight {x : ℝ^2} (hx : x ≠ 0) :
    holderWeight 0 x * inverseHolderWeight ‖x‖ = 1 := by
  set r := ‖x‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 hx
  have hD := one_le_inverseHolderWeight_den hr.le
  have h1 : r ^ (-2 : ℝ) * r ^ 2 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    norm_num
  have h2 : r ^ (-(1 / 2) : ℝ) * r ^ 2 = r ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    norm_num
  have h3 : r ^ (-(1 / 6) : ℝ) * r ^ 2 = r ^ (11 / 6 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    norm_num
  have hw : holderWeight 0 x =
      r ^ (-2 : ℝ) + 1 / 2 * r ^ (-(1 / 2) : ℝ) + 1 / 5 * r ^ (-(1 / 6) : ℝ) := by
    simp only [holderWeight, Fin.sum_univ_four]
    norm_num [holderWeightCoeff, holderWeightExponent, hrdef]
  rw [hw, inverseHolderWeight, mul_div_assoc', div_eq_one_iff_eq (by linarith)]
  linear_combination h1 + 1 / 2 * h2 + 1 / 5 * h3

/-- The Lipschitz constant `L(R) = 2R + 67 R² (1 + R) / 60` of `q` on `[0, R]`. -/
def inverseHolderWeightLipschitz (R : ℝ) : ℝ :=
  2 * R + R ^ 2 * (67 / 60 * (1 + R))

/-- The derivative of `q` at `r ≥ 0`. -/
private theorem hasDerivAt_inverseHolderWeight {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt inverseHolderWeight
      ((2 * r * (1 + r ^ (3 / 2 : ℝ) / 2 + r ^ (11 / 6 : ℝ) / 5) -
          r ^ 2 * (3 / 2 * r ^ (3 / 2 - 1 : ℝ) / 2 + 11 / 6 * r ^ (11 / 6 - 1 : ℝ) / 5)) /
        (1 + r ^ (3 / 2 : ℝ) / 2 + r ^ (11 / 6 : ℝ) / 5) ^ 2) r := by
  have hD := one_le_inverseHolderWeight_den hr
  have hnum : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hpow₁ : HasDerivAt (fun r : ℝ ↦ r ^ (3 / 2 : ℝ)) (3 / 2 * r ^ (3 / 2 - 1 : ℝ)) r :=
    Real.hasDerivAt_rpow_const (Or.inr (by norm_num))
  have hpow₂ : HasDerivAt (fun r : ℝ ↦ r ^ (11 / 6 : ℝ)) (11 / 6 * r ^ (11 / 6 - 1 : ℝ)) r :=
    Real.hasDerivAt_rpow_const (Or.inr (by norm_num))
  have hden : HasDerivAt (fun r : ℝ ↦ 1 + r ^ (3 / 2 : ℝ) / 2 + r ^ (11 / 6 : ℝ) / 5)
      (3 / 2 * r ^ (3 / 2 - 1 : ℝ) / 2 + 11 / 6 * r ^ (11 / 6 - 1 : ℝ) / 5) r := by
    exact ((hpow₁.div_const 2).const_add 1).add (hpow₂.div_const 5)
  exact hnum.div hden (by linarith)

/-- **`q` is Lipschitz on `[0, R]`** with constant `L(R)`. -/
theorem abs_inverseHolderWeight_sub_le {R r s : ℝ} (hr : r ∈ Icc 0 R) (hs : s ∈ Icc 0 R) :
    |inverseHolderWeight r - inverseHolderWeight s| ≤ inverseHolderWeightLipschitz R * |r - s| := by
  have hbound : ∀ u ∈ Icc 0 R, ‖(2 * u * (1 + u ^ (3 / 2 : ℝ) / 2 + u ^ (11 / 6 : ℝ) / 5) -
      u ^ 2 * (3 / 2 * u ^ (3 / 2 - 1 : ℝ) / 2 + 11 / 6 * u ^ (11 / 6 - 1 : ℝ) / 5)) /
        (1 + u ^ (3 / 2 : ℝ) / 2 + u ^ (11 / 6 : ℝ) / 5) ^ 2‖ ≤
        inverseHolderWeightLipschitz R := by
    intro u hu
    set D := 1 + u ^ (3 / 2 : ℝ) / 2 + u ^ (11 / 6 : ℝ) / 5 with hDdef
    have hD := one_le_inverseHolderWeight_den hu.1
    have hp₁ : u ^ (3 / 2 - 1 : ℝ) ≤ 1 + u :=
      PDE.Analysis.rpow_le_one_add hu.1 (by norm_num) (by norm_num)
    have hp₂ : u ^ (11 / 6 - 1 : ℝ) ≤ 1 + u :=
      PDE.Analysis.rpow_le_one_add hu.1 (by norm_num) (by norm_num)
    have hp₁0 : 0 ≤ u ^ (3 / 2 - 1 : ℝ) := Real.rpow_nonneg hu.1 _
    have hp₂0 : 0 ≤ u ^ (11 / 6 - 1 : ℝ) := Real.rpow_nonneg hu.1 _
    set D' := 3 / 2 * u ^ (3 / 2 - 1 : ℝ) / 2 + 11 / 6 * u ^ (11 / 6 - 1 : ℝ) / 5 with hD'def
    have hD'0 : 0 ≤ D' := by positivity
    have hD'le : D' ≤ 67 / 60 * (1 + R) := by
      have h₁ : u ^ (3 / 2 - 1 : ℝ) ≤ 1 + R := hp₁.trans (by linarith [hu.2])
      have h₂ : u ^ (11 / 6 - 1 : ℝ) ≤ 1 + R := hp₂.trans (by linarith [hu.2])
      rw [hD'def]
      linarith
    have hD2 : 1 ≤ D ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < D ^ 2),
      div_le_iff₀ (by positivity)]
    have hu0 := hu.1
    have huR := hu.2
    have habs : |2 * u * D - u ^ 2 * D'| ≤ 2 * u * D + u ^ 2 * D' := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) hD'0]
    have hL0 : 0 ≤ inverseHolderWeightLipschitz R := by
      unfold inverseHolderWeightLipschitz
      have : 0 ≤ R := hu0.trans huR
      positivity
    calc |2 * u * D - u ^ 2 * D'| ≤ 2 * u * D + u ^ 2 * D' := habs
      _ ≤ (2 * R + R ^ 2 * (67 / 60 * (1 + R))) * D ^ 2 := by
        have hR0 : 0 ≤ R := hu0.trans huR
        have h1 : 2 * u * D ≤ 2 * R * D ^ 2 := by
          have e1 : u * D ≤ R * D := mul_le_mul_of_nonneg_right huR (by linarith)
          have e2 : R * D ≤ R * D ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hR0
          linarith
        have h2 : u ^ 2 * D' ≤ R ^ 2 * (67 / 60 * (1 + R)) * D ^ 2 := by
          have hu2 : u ^ 2 ≤ R ^ 2 := by nlinarith
          have : u ^ 2 * D' ≤ R ^ 2 * (67 / 60 * (1 + R)) :=
            mul_le_mul hu2 hD'le hD'0 (sq_nonneg R)
          have hq : 0 ≤ R ^ 2 * (67 / 60 * (1 + R)) := by
            have : 0 ≤ R := hu0.trans huR
            positivity
          nlinarith
        linarith
      _ = inverseHolderWeightLipschitz R * D ^ 2 := rfl
  have h := (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := inverseHolderWeight)
    (fun u hu ↦ (hasDerivAt_inverseHolderWeight (And.left hu)).hasDerivWithinAt)
    hbound hs hr
  simpa [Real.norm_eq_abs] using h

/-! ### The bounds from the energy -/

variable {ν E : ℝ} {W₁ W : PerturbationState}

/-- **The axis term bounds `ω₁ ψ₁`**: if `E_{4,m}(W₁, W) ≤ E`, then `|ω₁(x) ψ₁(x)| ≤ 4 E √x₁` on
the quadrant. -/
theorem abs_omega_mul_holderWeight_le (hE : 0 ≤ E)
    (h : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) {x : ℝ^2} (hx : x ∈ quadrant) :
    |W₁.omega x * holderWeight 0 x| ≤ 4 * E * √(x 0) := by
  rw [modifiedEnergy₄_eq_max] at h
  have hle := (le_innerEnergy (ν := ν) (W₁ := W₁) (W := W) EnergyComponent.axis
    (p := x) hx).trans ((le_max_left _ _).trans h)
  rw [ENNReal.ofReal_le_ofReal_iff hE] at hle
  simp only [EnergyComponent.scale, EnergyComponent.value, axisWeight] at hle
  have hx0 : 0 < x 0 := hx.1
  have hp0 : 0 < |x 0| ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (abs_pos.2 hx0.ne') _
  have hpow : |x 0| ^ (-(1 / 2) : ℝ) * √(x 0) = 1 := by
    rw [abs_of_pos hx0, Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    norm_num
  have hcoup : ((holderCoupling : ℚ) : ℝ) = 5 := by norm_num [holderCoupling]
  rw [hcoup] at hle
  set A := |W₁.omega x * holderWeight 0 x| with hAdef
  have hA0 : 0 ≤ A := abs_nonneg _
  have hA : |W₁.omega x * (holderWeight 0 x * |x 0| ^ (-(1 / 2) : ℝ))| =
      A * |x 0| ^ (-(1 / 2) : ℝ) := by
    rw [← mul_assoc, abs_mul, abs_of_pos hp0]
  rw [hA] at hle
  have hs2 : (5 / 4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hB : A * |x 0| ^ (-(1 / 2) : ℝ) ≤ 4 * E := by
    have h0 : 0 ≤ A * |x 0| ^ (-(1 / 2) : ℝ) := mul_nonneg hA0 hp0.le
    nlinarith
  have hsq : 0 ≤ √(x 0) := Real.sqrt_nonneg _
  calc A = A * |x 0| ^ (-(1 / 2) : ℝ) * √(x 0) := by rw [mul_assoc, hpow, mul_one]
    _ ≤ 4 * E * √(x 0) := mul_le_mul_of_nonneg_right hB hsq

/-- **The Hölder part bounds `ω₁ ψ₁`**: if `E_{4,m}(W₁, W) ≤ E`, then
`|ω₁ψ₁(x) - ω₁ψ₁(z)| ≤ 10 E |x - z|^{1/2}` on the quadrant. -/
theorem abs_omega_mul_holderWeight_sub_le (hE : 0 ≤ E)
    (h : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) :
    |W₁.omega x * holderWeight 0 x - W₁.omega z * holderWeight 0 z| ≤ 10 * E * √‖x - z‖ := by
  by_cases hxz : x = z
  · subst hxz
    simp only [sub_self, abs_zero]
    positivity
  rw [modifiedEnergy₄_eq_max] at h
  have hle := (le_innerEnergy (ν := ν) (W₁ := W₁) (W := W) (EnergyComponent.holder 0)
    (p := (x, z)) ⟨hx, hz, hxz⟩).trans ((le_max_left _ _).trans h)
  rw [ENNReal.ofReal_le_ofReal_iff hE] at hle
  simp only [EnergyComponent.scale, EnergyComponent.value, PerturbationState.component_zero]
    at hle
  have hμ : ((holderScale 0 : ℚ) : ℝ) = 1 / 5 := by norm_num [holderScale]
  rw [hμ] at hle
  have hg := one_le_two_mul_holderGap_mul_sqrt 0 (sub_ne_zero.2 hxz)
  have hg0 : 0 ≤ holderGap 0 (x - z) := holderGap_nonneg 0 _
  set Δ := |W₁.omega x * holderWeight 0 x - W₁.omega z * holderWeight 0 z| with hΔ
  have hΔ0 : 0 ≤ Δ := abs_nonneg _
  rw [abs_mul, abs_of_nonneg hg0] at hle
  have hsq : 0 ≤ √‖x - z‖ := Real.sqrt_nonneg _
  have h1 : Δ ≤ Δ * (2 * (holderGap 0 (x - z) * √‖x - z‖)) := le_mul_of_one_le_right hΔ0 hg
  have h2 : Δ * holderGap 0 (x - z) ≤ 5 * E := by linarith
  calc Δ ≤ Δ * (2 * (holderGap 0 (x - z) * √‖x - z‖)) := h1
    _ = 2 * √‖x - z‖ * (Δ * holderGap 0 (x - z)) := by ring
    _ ≤ 2 * √‖x - z‖ * (5 * E) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 10 * E * √‖x - z‖ := by ring

/-- **The `1/2`-Hölder bound of the vorticity of `W₁`** on the part of the quadrant in the disk of
radius `R`: `|ω₁(x) - ω₁(z)| ≤ C(R) E |x - z|^{1/2}` whenever `E_{4,m}(W₁, W) ≤ E`. The closing of
the bootstrap needs it for the Kato bound of the velocity gradient. Proof: `ω₁ = F q(|x|)` with
`F = ω₁ ψ₁`; the difference is `(F(x) - F(z)) q(|x|) + F(z) (q(|x|) - q(|z|))`, the first term by
the Hölder seminorm of the energy and `q ≤ R²`, the second by the axis term and the Lipschitz
bound of `q`. -/
theorem exists_abs_omega_sub_le_of_modifiedEnergy₄ {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν E : ℝ) (W₁ W : PerturbationState), 0 ≤ E →
      modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E →
      ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ R → ‖z‖ ≤ R →
        |W₁.omega x - W₁.omega z| ≤ C * E * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  set L := inverseHolderWeightLipschitz R with hLdef
  have hL0 : 0 ≤ L := by
    rw [hLdef, inverseHolderWeightLipschitz]
    positivity
  refine ⟨10 * R ^ 2 + 4 * √R * L * √(2 * R), by positivity,
    fun ν E W₁ W hE h x hx z hz hxR hzR ↦ ?_⟩
  rw [← Real.sqrt_eq_rpow]
  have hx0 : x ≠ 0 := ne_zero_of_mem_quadrant hx
  have hz0 : z ≠ 0 := ne_zero_of_mem_quadrant hz
  set qx := inverseHolderWeight ‖x‖
  set qz := inverseHolderWeight ‖z‖
  set Fx := W₁.omega x * holderWeight 0 x
  set Fz := W₁.omega z * holderWeight 0 z
  -- `ω₁ = F q(|x|)` with `F = ω₁ ψ₁` and `q = 1/ψ₁`
  have hex : W₁.omega x = Fx * qx := by
    simp only [Fx, qx]
    rw [mul_assoc, holderWeight_zero_mul_inverseHolderWeight hx0, mul_one]
  have hez : W₁.omega z = Fz * qz := by
    simp only [Fz, qz]
    rw [mul_assoc, holderWeight_zero_mul_inverseHolderWeight hz0, mul_one]
  have hqx := inverseHolderWeight_le (norm_nonneg x)
  have hqxR : qx ≤ R ^ 2 := hqx.2.trans (by nlinarith [norm_nonneg x])
  -- the two factors: `F` is `1/2`-Hölder and at most `4 E √R`, `q` is at most `R²` and Lipschitz
  have hΔF := abs_omega_mul_holderWeight_sub_le hE h hx hz
  have hFz : |Fz| ≤ 4 * E * √R := (abs_omega_mul_holderWeight_le hE h hz).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (((le_abs_self _).trans (abs_apply_le_norm z 0)).trans hzR)) (by positivity))
  have hdq : |qx - qz| ≤ L * ‖x - z‖ :=
    (abs_inverseHolderWeight_sub_le ⟨norm_nonneg x, hxR⟩ ⟨norm_nonneg z, hzR⟩).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x z) hL0)
  have hxz2 : ‖x - z‖ ≤ 2 * R := (norm_sub_le x z).trans (by linarith)
  have hsq : 0 ≤ √‖x - z‖ := Real.sqrt_nonneg _
  have hlin : ‖x - z‖ ≤ √(2 * R) * √‖x - z‖ := by
    calc ‖x - z‖ = √‖x - z‖ * √‖x - z‖ := (Real.mul_self_sqrt (norm_nonneg _)).symm
      _ ≤ √(2 * R) * √‖x - z‖ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxz2) hsq
  -- the difference splits as `(F(x) - F(z)) q(|x|) + F(z) (q(|x|) - q(|z|))`
  rw [hex, hez]
  have hsplit : Fx * qx - Fz * qz = (Fx - Fz) * qx + Fz * (qx - qz) := by ring
  rw [hsplit]
  calc |(Fx - Fz) * qx + Fz * (qx - qz)| ≤ |Fx - Fz| * qx + |Fz| * |qx - qz| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hqx.1]
    _ ≤ 10 * E * √‖x - z‖ * R ^ 2 + 4 * E * √R * (L * (√(2 * R) * √‖x - z‖)) := by
        refine add_le_add (mul_le_mul hΔF hqxR hqx.1 (by positivity)) ?_
        exact mul_le_mul hFz (hdq.trans (mul_le_mul_of_nonneg_left hlin hL0)) (abs_nonneg _)
          (by positivity)
    _ = (10 * R ^ 2 + 4 * √R * L * √(2 * R)) * E * √‖x - z‖ := by ring

end Euler.BoundaryBlowup
