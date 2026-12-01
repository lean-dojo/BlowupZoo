/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.TruncatedProfile
public import EulerBlowup.Boundary.Stability.ProfileBounds
public import BoussinesqBlowup.Boundary.Blowup.SmoothData
import PDE.FDeriv.PartialDeriv.Energy
import PDE.FDeriv.Calculus
import BoussinesqBlowup.Boundary.Analysis.EnergyControl
import BoussinesqBlowup.Boundary.Stability.GrowingWeights

/-!
# Smooth data near the truncated profile

## Motivation

Theorem 5 applies to data near the truncated profile whose temperature variable has a smooth
square root, the angular momentum. Are there such data that are smooth, supported near the wall
and of modified energy below `E_*`? (step 6 of the Euler outline, question `bb-steps`)

## The idea

Part I, Section 6.5 starts the Euler bootstrap from data `ω_tot = ω + ω̄₀ ∈ C_c^∞` and
`θ_tot = χ_ν (ḡ + θ̄ + M)` with `ḡ + θ̄ + M ≥ M/10`, so that the angular momentum `√θ_tot` is
smooth. This module constructs such data.

Let `(ω₀', θ₀')` be smooth compactly supported data whose differences with the Boussinesq profile
are small jets (`Boussinesq.BoundaryBlowup.exists_odd_data`, `exists_even_data`). With the cutoff
`χ_ν = χ̃(|x|/ν)²` and `m_ν = truncationLevel P ν > 0` the data are

```text
ω₀ = χ_ν ω₀',   a₀ = χ̃(|x|/ν) √(q(m_ν + θ₀')),   θ₀ = a₀²,
```

with a smooth `q ≥ m_ν/8` equal to the identity above `m_ν/4` (`smoothFloor`). On the closed
upper half-plane `θ₀' - θ̄` is anchored on the vertical axis and has a small gradient, so
`m_ν + θ₀' ≥ m_ν/4` on the support of `χ_ν`, `θ₀ = χ_ν (m_ν + θ₀')` there, and the perturbation
of the truncated profile is `(χ_ν g, ∂(χ_ν h))` with `g = ω₀' - ω̄`, `h = θ₀' - θ̄`. The small
jets survive the cutoff: a multiplier `ψ` with `|ψ| ≤ 1` and `|x| |∇ψ| ≤ K` costs a factor
`1 + K` (`Boussinesq.BoundaryBlowup.IsSmallJet.mul_left`), and the term `h ∇χ_ν`, supported in
the annulus `ν ≤ |x| ≤ 2ν`, is a small jet because `|h(x)| ≤ 2 δ |x₀|` by the anchoring
(`Boussinesq.BoundaryBlowup.IsSmallJet.mul_anchored`). The modified energy is at most the energy
`E₄` (`modifiedEnergy_le_energy₄`), and `E₄` is controlled by the jets
(`energy₄_le_of_isSmallState`).

## Main results

* `exists_smooth_admissibleData` (**construction**): for all profiles with `P.Spec` and
  `c̄_l > 0`, all truncation cutoffs `χ̃` and all `ν ≥ 1`, there are smooth `(ω₀, θ₀)` and a
  smooth `a₀` with `θ₀ = a₀²`, with `ω₀` odd and `θ₀`, `a₀` even in `x₀`, vanishing outside the
  disk of radius `2ν`, admissible for Theorem 5 (`IsAdmissibleData ν (2ν) k α ω₀ θ₀` for every
  order `k` and every Hölder exponent `α ≤ 1`), whose support reaches the radius `ν`, and whose
  modified initial energy is below `E_*`.
* `modifiedEnergy_le_energy₄`: `E_in,m(f) ≤ E₄(f, f)` for **all** states `f` and all `ν`.
* `isSmallState_of_cutoff`: if the perturbation of the truncated profile is `(χ_ν g, ∂(χ_ν h))`
  with small jets `g`, `∂h` of bound `δ`, it is a small state of bound `(1 + K_χ + K₀ + K₁) δ`.
* `IsSmallJet.mul_left`, `IsSmallJet.mul_anchored`, `abs_le_and_norm_fderiv_le_of_anchored`:
  products of small jets with bounded multipliers and with multipliers supported in an annulus,
  and the anchoring bound `|h(x)| ≤ 2 δ |x₀|`. `IsSmallJet.mono` and `IsSmallJet.add` are the
  order and the sum.
* `truncationLevel_pos`, `two_mul_abs_temperature_le_truncationLevel`: `m_ν > 0` when
  `c̄_l ≠ 0`, and `2 |θ̄| ≤ m_ν` on the closed upper half-disk of radius `2ν`.
* `smoothFloor m` (definition): the function `q`, with `contDiff_smoothFloor`,
  `smoothFloor_of_le` and `le_smoothFloor`.

## Relations

The approximating data `exists_odd_data`, `exists_even_data` are in
`BoussinesqBlowup/Boundary/Blowup/InitialData.lean`, the extensions of the profile
(`exists_profile_extensions`) in `BoussinesqBlowup/Boundary/Blowup/SmoothData.lean`, and the
classes `IsSmallJet`, `IsSmallState` with `energy₄_le_of_isSmallState` in
`BoussinesqBlowup/Boundary/Blowup/EnergyBound.lean`. The level `truncationLevel` is defined in
`Stability/TruncatedProfile.lean`, the cutoff `truncationCutoff` in
`Stability/ProfileBounds.lean`, and `IsAdmissibleData`, `modifiedEnergy`, `truncatedProfile` in
`Interfaces/Statements.lean`.

`finiteTimeBlowup_of_certificates` (`FiniteTime.lean`) starts from these data. The Boussinesq
counterpart is `Boussinesq.BoundaryBlowup.exists_smooth_data`.

## What stays open

Nothing in this module. The hypothesis `c̄_l > 0` is the field
`CylinderCertificates.spatialRate_pos`. The accuracy `δ` of the approximation and the constants
of the multipliers are not computed.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory
open PDE PDE.Common PDE.Analysis
open scoped ContDiff Topology NNReal ENNReal

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- The jet weight is at least one. -/
theorem one_le_jetWeight {b : ℝ} (hb : 0 ≤ b) {x : ℝ^2} (hx : 0 < ‖x‖) : 1 ≤ jetWeight b x := by
  rcases le_total ‖x‖ 1 with h | h
  · have h1 : 1 ≤ ‖x‖ ^ (-3 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h (by norm_num)
    have h2 : 0 ≤ ‖x‖ ^ b := Real.rpow_nonneg hx.le _
    unfold jetWeight
    linarith
  · have h1 : 1 ≤ ‖x‖ ^ b := Real.one_le_rpow h hb
    have h2 : 0 ≤ ‖x‖ ^ (-3 : ℝ) := Real.rpow_nonneg hx.le _
    unfold jetWeight
    linarith

/-- On an annulus `r ≤ |x| ≤ R` the jet weight is at most `r⁻³ + R^b`. -/
theorem jetWeight_le {b r R : ℝ} (hb : 0 ≤ b) (hr : 0 < r) {x : ℝ^2} (hrx : r ≤ ‖x‖)
    (hxR : ‖x‖ ≤ R) : jetWeight b x ≤ r ^ (-3 : ℝ) + R ^ b := by
  unfold jetWeight
  exact add_le_add (Real.rpow_le_rpow_of_nonpos hr hrx (by norm_num))
    (Real.rpow_le_rpow (norm_nonneg _) hxR hb)

namespace IsSmallJet

variable {b δ δ' : ℝ} {f g : ℝ^2 → ℝ}

/-- A small jet stays a small jet for a larger bound. -/
theorem mono (h : IsSmallJet b δ f) (hδ : δ ≤ δ') : IsSmallJet b δ' f :=
  ⟨h.differentiableOn, h.axis, fun x hx ↦ (h.bound x hx).trans hδ⟩

/-- The sum of two small jets is a small jet. -/
theorem add (hf : IsSmallJet b δ f) (hg : IsSmallJet b δ' g) :
    IsSmallJet b (δ + δ') (fun x ↦ f x + g x) where
  differentiableOn := hf.differentiableOn.add hg.differentiableOn
  axis x hx0 hx1 := by simp [hf.axis x hx0 hx1, hg.axis x hx0 hx1]
  bound x hx := by
    have hU : upperHalfPlane ∈ 𝓝 x := isOpen_upperHalfPlane.mem_nhds hx
    have hfd := (hf.differentiableOn x hx).differentiableAt hU
    have hgd := (hg.differentiableOn x hx).differentiableAt hU
    have hw := jetWeight_pos b (norm_pos_of_mem_upperHalfPlane hx)
    rw [show (fun x ↦ f x + g x) = f + g from rfl, fderiv_add hfd hgd]
    have h1 := hf.bound x hx
    have h2 := hg.bound x hx
    have e1 : |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    have e2 : ‖fderiv ℝ f x + fderiv ℝ g x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ :=
      norm_add_le _ _
    have e3 : ‖x‖ * ‖fderiv ℝ f x + fderiv ℝ g x‖ ≤
        ‖x‖ * ‖fderiv ℝ f x‖ + ‖x‖ * ‖fderiv ℝ g x‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left e2 (norm_nonneg _)
    calc jetWeight b x * (|f x + g x| + ‖x‖ * ‖fderiv ℝ f x + fderiv ℝ g x‖)
        ≤ jetWeight b x * ((|f x| + ‖x‖ * ‖fderiv ℝ f x‖) +
            (|g x| + ‖x‖ * ‖fderiv ℝ g x‖)) :=
          mul_le_mul_of_nonneg_left (by linarith) hw.le
      _ ≤ δ + δ' := by rw [mul_add]; linarith

/-- **A bounded multiplier**: if `|ψ| ≤ 1` and `|x| ‖∇ψ(x)‖ ≤ K` on the upper half-plane, then
`ψ f` is a small jet with the bound `(1 + K) δ`. -/
theorem mul_left {ψ : ℝ^2 → ℝ} {K : ℝ} (h : IsSmallJet b δ f) (hψ : Differentiable ℝ ψ)
    (hψ1 : ∀ x, |ψ x| ≤ 1) (hK : ∀ x ∈ upperHalfPlane, ‖x‖ * ‖fderiv ℝ ψ x‖ ≤ K) :
    IsSmallJet b ((1 + K) * δ) (fun x ↦ ψ x * f x) where
  differentiableOn := hψ.differentiableOn.mul h.differentiableOn
  axis x hx0 hx1 := by simp [h.axis x hx0 hx1]
  bound x hx := by
    have hU : upperHalfPlane ∈ 𝓝 x := isOpen_upperHalfPlane.mem_nhds hx
    have hfd := (h.differentiableOn x hx).differentiableAt hU
    have hw := jetWeight_pos b (norm_pos_of_mem_upperHalfPlane hx)
    have hδ := h.nonneg
    have hD : fderiv ℝ (fun y ↦ ψ y * f y) x = ψ x • fderiv ℝ f x + f x • fderiv ℝ ψ x := by
      rw [show (fun y ↦ ψ y * f y) = ψ * f from rfl]
      exact fderiv_mul (hψ x) hfd
    rw [hD]
    have hn : ‖ψ x • fderiv ℝ f x + f x • fderiv ℝ ψ x‖ ≤
        ‖fderiv ℝ f x‖ + |f x| * ‖fderiv ℝ ψ x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 x)
      · rw [norm_smul, Real.norm_eq_abs]
    have hv : |ψ x * f x| ≤ |f x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hψ1 x)
    have hK0 : 0 ≤ K := (mul_nonneg (norm_nonneg x) (norm_nonneg _)).trans (hK x hx)
    have hval := h.abs_le hx
    have h1 := h.bound x hx
    have hKx := hK x hx
    have e : |ψ x * f x| + ‖x‖ * ‖ψ x • fderiv ℝ f x + f x • fderiv ℝ ψ x‖ ≤
        (|f x| + ‖x‖ * ‖fderiv ℝ f x‖) + |f x| * K := by
      have : ‖x‖ * ‖ψ x • fderiv ℝ f x + f x • fderiv ℝ ψ x‖ ≤
          ‖x‖ * ‖fderiv ℝ f x‖ + |f x| * (‖x‖ * ‖fderiv ℝ ψ x‖) := by
        calc ‖x‖ * ‖ψ x • fderiv ℝ f x + f x • fderiv ℝ ψ x‖
            ≤ ‖x‖ * (‖fderiv ℝ f x‖ + |f x| * ‖fderiv ℝ ψ x‖) :=
              mul_le_mul_of_nonneg_left hn (norm_nonneg _)
          _ = _ := by ring
      have : |f x| * (‖x‖ * ‖fderiv ℝ ψ x‖) ≤ |f x| * K :=
        mul_le_mul_of_nonneg_left hKx (abs_nonneg _)
      linarith
    calc jetWeight b x * (|ψ x * f x| + ‖x‖ * ‖ψ x • fderiv ℝ f x + f x • fderiv ℝ ψ x‖)
        ≤ jetWeight b x * ((|f x| + ‖x‖ * ‖fderiv ℝ f x‖) + |f x| * K) :=
          mul_le_mul_of_nonneg_left e hw.le
      _ = jetWeight b x * (|f x| + ‖x‖ * ‖fderiv ℝ f x‖) + (|f x| * jetWeight b x) * K := by
          ring
      _ ≤ δ + δ * K := add_le_add h1 (mul_le_mul_of_nonneg_right hval hK0)
      _ = (1 + K) * δ := by ring

end IsSmallJet

/-- **The anchoring**: a differentiable `h` vanishing on the vertical axis whose two partial
derivatives are small jets with exponent `b ≥ 0` satisfies `|h(x)| ≤ 2 δ |x₀|` and
`‖∇h(x)‖ ≤ 2 δ` on the upper half-plane (`x₀` is the horizontal coordinate, the distance to the
axis). -/
theorem abs_le_and_norm_fderiv_le_of_anchored {b δ : ℝ} (hb : 0 ≤ b) {h : ℝ^2 → ℝ}
    (hh : DifferentiableOn ℝ h upperHalfPlane) (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → h x = 0)
    (h0 : IsSmallJet b δ (∂[0] h)) (h1 : IsSmallJet b δ (∂[1] h)) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) : |h x| ≤ 2 * δ * |x 0| ∧ ‖fderiv ℝ h x‖ ≤ 2 * δ := by
  have hD : ∀ p ∈ upperHalfPlane, ‖fderiv ℝ h p‖ ≤ 2 * δ := by
    intro p hp
    have hp1 := one_le_jetWeight hb (norm_pos_of_mem_upperHalfPlane hp)
    have e0 := h0.abs_le hp
    have e1 := h1.abs_le hp
    have a0 : |(∂[0] h) p| ≤ δ := by nlinarith [abs_nonneg ((∂[0] h) p)]
    have a1 : |(∂[1] h) p| ≤ δ := by nlinarith [abs_nonneg ((∂[1] h) p)]
    have hs := norm_fderiv_le_sum_norm_partialDeriv h p
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at hs
    linarith
  refine ⟨?_, hD x hx⟩
  set p₀ : ℝ^2 := WithLp.toLp 2 ![0, x 1] with hp₀
  have hp₀H : p₀ ∈ upperHalfPlane := by
    change (0 : ℝ) < p₀ 1
    simpa [hp₀] using (show (0 : ℝ) < x 1 from hx)
  have hconv : Convex ℝ (upperHalfPlane : Set (ℝ^2)) := convex_halfSpace_gt
    (f := fun y : ℝ^2 ↦ y 1) (by
      refine ⟨fun y z ↦ ?_, fun c y ↦ ?_⟩ <;> simp) 0
  have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp ↦ (hh p hp).differentiableAt (isOpen_upperHalfPlane.mem_nhds hp)) hD hp₀H hx
  have hhp₀ : h p₀ = 0 := haxis p₀ (by simp [hp₀]) hp₀H
  have hdist : ‖x - p₀‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hp₀, Real.sqrt_sq_eq_abs]
  rw [hhp₀, sub_zero, hdist] at hmvt
  simpa [Real.norm_eq_abs] using hmvt

namespace IsSmallJet

/-- **An anchored product**: for `h` as in `abs_le_and_norm_fderiv_le_of_anchored` and a
differentiable multiplier `ψ` with
`jetWeight b x (4 |x| |ψ(x)| + 2 |x|² ‖∇ψ(x)‖) ≤ K` on the upper half-plane, `ψ h` is a small jet
with the bound `K δ`. -/
theorem mul_anchored {b δ K : ℝ} (hb : 0 ≤ b) {h ψ : ℝ^2 → ℝ}
    (hh : DifferentiableOn ℝ h upperHalfPlane) (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → h x = 0)
    (h0 : IsSmallJet b δ (∂[0] h)) (h1 : IsSmallJet b δ (∂[1] h)) (hψ : Differentiable ℝ ψ)
    (hK : ∀ x ∈ upperHalfPlane,
      jetWeight b x * (4 * ‖x‖ * |ψ x| + 2 * ‖x‖ ^ 2 * ‖fderiv ℝ ψ x‖) ≤ K) :
    IsSmallJet b (K * δ) (fun x ↦ ψ x * h x) where
  differentiableOn := hψ.differentiableOn.mul hh
  axis x hx0 hx1 := by simp [haxis x hx0 hx1]
  bound x hx := by
    have hU : upperHalfPlane ∈ 𝓝 x := isOpen_upperHalfPlane.mem_nhds hx
    have hhd := (hh x hx).differentiableAt hU
    have hw := jetWeight_pos b (norm_pos_of_mem_upperHalfPlane hx)
    have hδ := h0.nonneg
    obtain ⟨hv, hd⟩ := abs_le_and_norm_fderiv_le_of_anchored hb hh haxis h0 h1 hx
    have hx0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 0
    have hv' : |h x| ≤ 2 * δ * ‖x‖ := hv.trans (mul_le_mul_of_nonneg_left hx0 (by positivity))
    have hD : fderiv ℝ (fun y ↦ ψ y * h y) x = ψ x • fderiv ℝ h x + h x • fderiv ℝ ψ x := by
      rw [show (fun y ↦ ψ y * h y) = ψ * h from rfl]
      exact fderiv_mul (hψ x) hhd
    rw [hD]
    have hn : ‖ψ x • fderiv ℝ h x + h x • fderiv ℝ ψ x‖ ≤
        |ψ x| * (2 * δ) + 2 * δ * ‖x‖ * ‖fderiv ℝ ψ x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hv' (norm_nonneg _)
    have e : |ψ x * h x| + ‖x‖ * ‖ψ x • fderiv ℝ h x + h x • fderiv ℝ ψ x‖ ≤
        δ * (4 * ‖x‖ * |ψ x| + 2 * ‖x‖ ^ 2 * ‖fderiv ℝ ψ x‖) := by
      have e1 : |ψ x * h x| ≤ |ψ x| * (2 * δ * ‖x‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hv' (abs_nonneg _)
      have e2 : ‖x‖ * ‖ψ x • fderiv ℝ h x + h x • fderiv ℝ ψ x‖ ≤
          ‖x‖ * (|ψ x| * (2 * δ) + 2 * δ * ‖x‖ * ‖fderiv ℝ ψ x‖) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      nlinarith
    calc jetWeight b x * (|ψ x * h x| + ‖x‖ * ‖ψ x • fderiv ℝ h x + h x • fderiv ℝ ψ x‖)
        ≤ jetWeight b x * (δ * (4 * ‖x‖ * |ψ x| + 2 * ‖x‖ ^ 2 * ‖fderiv ℝ ψ x‖)) :=
          mul_le_mul_of_nonneg_left e hw.le
      _ = δ * (jetWeight b x * (4 * ‖x‖ * |ψ x| + 2 * ‖x‖ ^ 2 * ‖fderiv ℝ ψ x‖)) := by ring
      _ ≤ δ * K := mul_le_mul_of_nonneg_left (hK x hx) hδ
      _ = K * δ := by ring

end IsSmallJet

end Boussinesq.BoundaryBlowup

namespace Euler.BoundaryBlowup

open Boussinesq Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-! ### The modified energy and `E₄` -/

/-- A weighted sup norm grows with the absolute value of the weight. -/
theorem weightedNorm_mono {f ρ ρ' : ℝ^2 → ℝ} (h : ∀ x ∈ quadrant, |ρ x| ≤ |ρ' x|) :
    weightedNorm f ρ ≤ weightedNorm f ρ' := by
  unfold weightedNorm supNormOn
  refine iSup₂_mono fun x hx ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _))

/-- `|φ_{3,m}| ≤ |φ₃|` on the quadrant. -/
theorem abs_modifiedDecayWeight_le {ν : ℝ} {x : ℝ^2} (hx : x ∈ quadrant) :
    |modifiedDecayWeight ν x| ≤ |decayWeight 2 x| := by
  by_cases h : ‖x‖ < ν / 2
  · rw [modifiedDecayWeight_of_lt h]
  · rw [modifiedDecayWeight_of_le (not_lt.1 h), abs_of_nonneg (farWeight_nonneg 0 x),
      abs_of_pos (decayWeight_pos 2 hx)]
    exact (farWeight_le x).1

/-- `|φ_{g,3,m}| ≤ |φ_{g,3}|` on the quadrant. -/
theorem abs_modifiedGrowWeight_le {ν : ℝ} {x : ℝ^2} (hx : x ∈ quadrant) :
    |modifiedGrowWeight ν x| ≤ |growWeight 2 x| := by
  by_cases h : ‖x‖ < ν / 2
  · rw [modifiedGrowWeight_of_lt h]
  · rw [modifiedGrowWeight_of_le (not_lt.1 h), abs_of_nonneg (farWeight_nonneg 1 x),
      abs_of_pos (growWeight_pos 2 hx)]
    exact (farWeight_le x).2

/-- **The modified energy is at most `E₄`**: its weights of `ξ` are smaller and its other terms
are terms of `E₄`. -/
theorem modifiedEnergy_le_energy₄ (ν : ℝ) (f : PerturbationState) :
    modifiedEnergy ν f ≤ energy₄ f f := by
  have hE3 : energy₃ f ≤ energy₄ f f := le_max_left _ _
  have hE2 : energy₂ f ≤ energy₄ f f := (le_max_left _ _).trans hE3
  have hE1 : energy₁ f ≤ energy₄ f f := (le_max_left _ _).trans hE2
  have hdec : ∀ i : Fin 3, weightedNorm (f.component i) (decayWeight i) ≤ energy₄ f f :=
    fun i ↦ (le_iSup (fun j : Fin 3 ↦ weightedNorm (f.component j) (decayWeight j)) i).trans
      ((le_max_left _ _).trans hE1)
  have hgrow : ∀ i : Fin 3, ENNReal.ofReal (growScale i) *
      weightedNorm (f.component i) (growWeight i) ≤ energy₄ f f :=
    fun i ↦ (le_iSup (fun j : Fin 3 ↦ ENNReal.ofReal (growScale j) *
      weightedNorm (f.component j) (growWeight j)) i).trans ((le_max_right _ _).trans hE3)
  have hhold : (⨆ i : Fin 3, ENNReal.ofReal (holderScale i) * weightedHolder i (f.component i))
      ≤ energy₄ f f := (le_max_right _ _).trans hE2
  have haxis : ENNReal.ofReal (√2 / holderCoupling) * weightedNorm f.omega axisWeight ≤
      energy₄ f f := by
    have hτ : (0 : ℝ) ≤ 1 / holderCoupling := by norm_num [holderCoupling]
    have heq : ENNReal.ofReal (√2 / holderCoupling) =
        ENNReal.ofReal (1 / holderCoupling) * ENNReal.ofReal √2 := by
      rw [← ENNReal.ofReal_mul hτ, one_div_mul_eq_div]
    rw [heq, mul_assoc]
    refine le_trans ?_ ((le_max_right _ _).trans hE1)
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
  have hscal : scalarEnergy f f ≤ energy₄ f f := le_max_right _ _
  unfold modifiedEnergy
  refine max_le (max_le (iSup_le fun i ↦ hdec _) (iSup_le fun i ↦ hgrow _))
    (max_le (max_le haxis (max_le ?_ ?_)) (max_le hhold hscal))
  · exact (weightedNorm_mono fun x hx ↦ abs_modifiedDecayWeight_le hx).trans (hdec 2)
  · exact (mul_le_mul_of_nonneg_left (weightedNorm_mono fun x hx ↦ abs_modifiedGrowWeight_le hx)
      zero_le).trans (hgrow 2)

/-! ### Auxiliary bounds -/

/-- A continuous function vanishing outside a ball is bounded. -/
theorem exists_abs_le_of_eq_zero_of_lt_norm {F : ℝ^2 → ℝ} (hF : Continuous F) {R : ℝ}
    (hR : ∀ x : ℝ^2, R < ‖x‖ → F x = 0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |F x| ≤ K := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · have := hB x (mem_closedBall_zero_iff.2 hx)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [hR x (lt_of_not_ge hx), abs_zero]
    exact le_max_right _ _

/-- A bound `|h| ≤ c |x₀|` on the open upper half-plane holds on the closed one for continuous
`h`. -/
theorem abs_le_of_closure {h : ℝ^2 → ℝ} (hh : Continuous h) {c : ℝ}
    (hc : ∀ x ∈ upperHalfPlane, |h x| ≤ c * |x 0|) {x : ℝ^2} (hx : 0 ≤ x 1) :
    |h x| ≤ c * |x 0| := by
  have hclosed : IsClosed {y : ℝ^2 | |h y| ≤ c * |y 0|} :=
    isClosed_le hh.abs (continuous_const.mul
      (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.abs)
  have hsub : closure upperHalfPlane ⊆ {y : ℝ^2 | |h y| ≤ c * |y 0|} :=
    closure_minimal (fun y hy ↦ hc y hy) hclosed
  rw [Boussinesq.closure_upperHalfPlane] at hsub
  exact hsub hx

/-! ### The truncation level -/

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν : ℝ}

/-- The closed upper half-disk of radius `2ν`. -/
private theorem isCompact_halfDisk (ν : ℝ) :
    IsCompact (closedBall (0 : ℝ^2) (2 * ν) ∩ {x : ℝ^2 | 0 ≤ x 1}) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous)

/-- `2 |θ̄(x)| ≤ m_ν` on the closed upper half-disk of radius `2ν`. -/
theorem two_mul_abs_temperature_le_truncationLevel (hP : P.Spec) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hxν : ‖x‖ ≤ 2 * ν) : 2 * |P.temperature x| ≤ truncationLevel P ν := by
  set S := closedBall (0 : ℝ^2) (2 * ν) ∩ {x : ℝ^2 | 0 ≤ x 1}
  obtain ⟨B, hB⟩ := (isCompact_halfDisk ν).exists_bound_of_continuousOn
    (hP.temperature_regular.contDiffOn.continuousOn.mono inter_subset_right)
  have hbdd : BddAbove (⋃ y, range fun (_ : y ∈ S) ↦ |P.temperature y|) := by
    refine ⟨B, fun z hz ↦ ?_⟩
    obtain ⟨y, hy⟩ := mem_iUnion.1 hz
    obtain ⟨hyS, rfl⟩ := hy
    have := hB y hyS
    rwa [Real.norm_eq_abs] at this
  have hxS : x ∈ S := ⟨mem_closedBall_zero_iff.2 hxν, hx⟩
  have := le_ciSup₂ (f := fun y (_ : y ∈ S) ↦ |P.temperature y|) hbdd x hxS
  unfold truncationLevel
  linarith

/-- **The truncation level is positive** when `c̄_l ≠ 0`: then `θ̄_xx(0) ≠ 0`, so `θ̄` does not
vanish near the origin. -/
theorem truncationLevel_pos (hP : P.Spec) (hcl : P.spatialRate ≠ 0) (hν : 0 < ν) :
    0 < truncationLevel P ν := by
  by_contra hle
  push Not at hle
  have hzero : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * ν → P.temperature x = 0 := fun x hx hxν ↦ by
    have := two_mul_abs_temperature_le_truncationLevel hP hx hxν
    have : |P.temperature x| ≤ 0 := by linarith
    exact abs_nonpos_iff.1 this
  have hU : ∀ x ∈ upperHalfPlane ∩ ball (0 : ℝ^2) (2 * ν),
      P.temperature =ᶠ[𝓝 x] fun _ ↦ 0 := by
    intro x hx
    have hopen : IsOpen (upperHalfPlane ∩ ball (0 : ℝ^2) (2 * ν)) :=
      isOpen_upperHalfPlane.inter isOpen_ball
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hzero y (le_of_lt (show (0 : ℝ) < y 1 from hy.1))
      (mem_ball_zero_iff.1 hy.2).le
  have hxx : xxDerivAtOrigin P.temperature = 0 := by
    have ht := tendsto_originLimit (hP.evenTemperature.smooth.exists_tendsto [0, 0] (by norm_num))
    have hev : (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] P.temperature)) =ᶠ[𝓝[upperHalfPlane] 0]
        fun _ ↦ 0 := by
      have hmem : upperHalfPlane ∩ ball (0 : ℝ^2) (2 * ν) ∈ 𝓝[upperHalfPlane] (0 : ℝ^2) :=
        inter_mem_nhdsWithin _ (ball_mem_nhds _ (by linarith))
      filter_upwards [hmem] with y hy
      have h1 := (hU y hy).partialDeriv 0
      have h2 : (∂[(0 : Fin 2)] (fun _ : ℝ^2 ↦ (0 : ℝ))) = fun _ ↦ 0 := by
        funext z
        exact partialDeriv_const _
      rw [h2] at h1
      have h3 := h1.partialDeriv 0
      rw [h2] at h3
      exact h3.eq_of_nhds
    have := Boussinesq.neBot_upperHalfPlane
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)
  apply hcl
  rw [FrozenProfile.spatialRate, hxx, mul_zero, zero_div]

/-! ### Multipliers -/

/-- A `C¹` function vanishing near every point of `{|x| < r} ∪ {|x| > R}`, `r > 0`, has a bound
of `jetWeight (1/2) x (4 |x| |ψ(x)| + 2 |x|² ‖∇ψ(x)‖)` on the upper half-plane. -/
theorem exists_anchored_bound {ψ : ℝ^2 → ℝ} (hψ : ContDiff ℝ 1 ψ) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hzero : ∀ x : ℝ^2, ‖x‖ < r ∨ R < ‖x‖ → ψ =ᶠ[𝓝 x] fun _ ↦ 0) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ upperHalfPlane,
      jetWeight (1 / 2) x * (4 * ‖x‖ * |ψ x| + 2 * ‖x‖ ^ 2 * ‖fderiv ℝ ψ x‖) ≤ K := by
  have hvan : ∀ x : ℝ^2, ‖x‖ < r ∨ R < ‖x‖ → ψ x = 0 ∧ fderiv ℝ ψ x = 0 := fun x hx ↦
    ⟨(hzero x hx).eq_of_nhds, by rw [(hzero x hx).fderiv_eq]; exact fderiv_const_apply _⟩
  have hG : Continuous fun x : ℝ^2 ↦ 4 * ‖x‖ * |ψ x| + 2 * ‖x‖ ^ 2 * ‖fderiv ℝ ψ x‖ :=
    ((continuous_const.mul continuous_norm).mul hψ.continuous.abs).add
      ((continuous_const.mul (continuous_norm.pow 2)).mul
        (hψ.continuous_fderiv one_ne_zero).norm)
  obtain ⟨B, hB0, hB⟩ := exists_abs_le_of_eq_zero_of_lt_norm hG (R := R) fun x hx ↦ by
    rw [(hvan x (Or.inr hx)).1, (hvan x (Or.inr hx)).2]
    simp
  have hK0 : 0 ≤ (r ^ (-3 : ℝ) + R ^ (1 / 2 : ℝ)) * B :=
    mul_nonneg (add_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (hr.le.trans hrR) _)) hB0
  refine ⟨(r ^ (-3 : ℝ) + R ^ (1 / 2 : ℝ)) * B, hK0, fun x hx ↦ ?_⟩
  have hn := norm_pos_of_mem_upperHalfPlane hx
  have hGx : 0 ≤ 4 * ‖x‖ * |ψ x| + 2 * ‖x‖ ^ 2 * ‖fderiv ℝ ψ x‖ := by positivity
  by_cases hin : r ≤ ‖x‖ ∧ ‖x‖ ≤ R
  · have hw := jetWeight_le (b := 1 / 2) (by norm_num) hr hin.1 hin.2
    have hwpos := jetWeight_pos (1 / 2) hn
    have hBx := hB x
    rw [abs_of_nonneg hGx] at hBx
    exact mul_le_mul hw hBx hGx (hwpos.le.trans hw)
  · have hout : ‖x‖ < r ∨ R < ‖x‖ := by
      by_contra hc
      push Not at hc
      exact hin hc
    rw [(hvan x hout).1, (hvan x hout).2]
    simp only [abs_zero, mul_zero, norm_zero, add_zero]
    exact hK0

/-- A smooth function vanishing near every point of `|x| > R` has a bound of `|x| ‖∇ψ(x)‖`. -/
theorem exists_norm_mul_norm_fderiv_le {ψ : ℝ^2 → ℝ} (hψ : ContDiff ℝ 1 ψ) {R : ℝ}
    (hzero : ∀ x : ℝ^2, R < ‖x‖ → ψ =ᶠ[𝓝 x] fun _ ↦ 0) :
    ∃ K, 0 ≤ K ∧ ∀ x, ‖x‖ * ‖fderiv ℝ ψ x‖ ≤ K := by
  have hG : Continuous fun x : ℝ^2 ↦ ‖x‖ * ‖fderiv ℝ ψ x‖ :=
    continuous_norm.mul (hψ.continuous_fderiv one_ne_zero).norm
  obtain ⟨K, hK0, hK⟩ := exists_abs_le_of_eq_zero_of_lt_norm hG (R := R) fun x hx ↦ by
    rw [(hzero x hx).fderiv_eq, fderiv_const_apply]
    simp
  exact ⟨K, hK0, fun x ↦ (le_abs_self _).trans (hK x)⟩

/-! ### A smooth floor -/

/-- The smooth floor `q_m(s) = τ s + (1 - τ) m/8`, `τ = smoothTransition((s - m/8)/(m/8))`: it is
`m/8` for `s ≤ m/8`, `s` for `s ≥ m/4`, and at least `m/8`. -/
def smoothFloor (m s : ℝ) : ℝ :=
  Real.smoothTransition ((s - m / 8) / (m / 8)) * s +
    (1 - Real.smoothTransition ((s - m / 8) / (m / 8))) * (m / 8)

/-- The smooth floor is smooth. -/
theorem contDiff_smoothFloor (m : ℝ) : ContDiff ℝ ∞ (smoothFloor m) := by
  have hτ : ContDiff ℝ ∞ fun s : ℝ ↦ Real.smoothTransition ((s - m / 8) / (m / 8)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact (hτ.mul contDiff_id).add ((contDiff_const.sub hτ).mul contDiff_const)

/-- The smooth floor is the identity above `m/4`. -/
theorem smoothFloor_of_le {m s : ℝ} (hm : 0 < m) (hs : m / 4 ≤ s) : smoothFloor m s = s := by
  have h1 : 1 ≤ (s - m / 8) / (m / 8) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  simp [smoothFloor, Real.smoothTransition.one_of_one_le h1]

/-- The smooth floor is at least `m/8`. -/
theorem le_smoothFloor {m : ℝ} (hm : 0 < m) (s : ℝ) : m / 8 ≤ smoothFloor m s := by
  set τ := Real.smoothTransition ((s - m / 8) / (m / 8)) with hτ
  have h0 : 0 ≤ τ := Real.smoothTransition.nonneg _
  have h1 : τ ≤ 1 := Real.smoothTransition.le_one _
  unfold smoothFloor
  rw [← hτ]
  rcases le_total s (m / 8) with hs | hs
  · have hz : (s - m / 8) / (m / 8) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [hτ, Real.smoothTransition.zero_of_nonpos hz]
    simp
  · nlinarith

/-! ### The cutoff of the truncation -/

/-- The cutoff `χ_ν` is `1` near every point of `|x| < ν`. -/
theorem truncationCutoff_eventuallyEq_one (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {x : ℝ^2}
    (hx : ‖x‖ < ν) : truncationCutoff χ ν =ᶠ[𝓝 x] fun _ ↦ 1 := by
  filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hx] with y hy
  simp [truncationCutoff, hχ.radialCutoff_eq_one hν (le_of_lt hy)]

/-- The cutoff `χ_ν` is `0` near every point of `|x| > 2ν`. -/
theorem truncationCutoff_eventuallyEq_zero (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    {x : ℝ^2} (hx : 2 * ν < ‖x‖) : truncationCutoff χ ν =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hx] with y hy
  simp [truncationCutoff, hχ.radialCutoff_eq_zero hν (le_of_lt hy)]

/-- `|χ_ν| ≤ 1`: the cutoff is the square of a function with values in `[0, 1]`. -/
theorem abs_truncationCutoff_le_one (hχ : IsTruncationCutoff χ) (x : ℝ^2) :
    |truncationCutoff χ ν x| ≤ 1 := by
  have h := hχ.mem_Icc (‖x‖ / ν)
  unfold truncationCutoff
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [h.1, h.2]

/-- The partial derivatives of the cutoff vanish near the points of `|x| < ν` and `|x| > 2ν`. -/
theorem partialDeriv_truncationCutoff_eventuallyEq_zero (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    (j : Fin 2) {x : ℝ^2} (hx : ‖x‖ < ν ∨ 2 * ν < ‖x‖) :
    (∂[j] (truncationCutoff χ ν)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hconst : ∀ a : ℝ, (∂[j] (fun _ : ℝ^2 ↦ a)) = fun _ ↦ 0 := fun a ↦ by
    funext z
    exact partialDeriv_const _
  rcases hx with hx | hx
  · have := (truncationCutoff_eventuallyEq_one hχ hν hx).partialDeriv j
    rwa [hconst] at this
  · have := (truncationCutoff_eventuallyEq_zero hχ hν hx).partialDeriv j
    rwa [hconst] at this

/-! ### Small jets through the cutoff -/

/-- The origin limit only sees a half-disk around the origin. -/
theorem originLimit_eq_of_eqOn_ball {f g : ℝ^2 → ℝ} {r : ℝ} (hr : 0 < r)
    (h : EqOn f g (upperHalfPlane ∩ ball (0 : ℝ^2) r)) : originLimit f = originLimit g := by
  have hev : f =ᶠ[𝓝[upperHalfPlane] (0 : ℝ^2)] g :=
    Filter.mem_of_superset (inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)) h
  unfold originLimit Filter.limUnder
  rw [Filter.map_congr hev]

/-- **The perturbation of the truncated profile is a small state**: if on the open upper
half-plane the vorticity perturbation is `χ_ν g` and the temperature perturbation is `χ_ν h`, for
`C⁴` functions `g`, `h` with small jets of bound `δ`, `h` vanishing on the vertical axis and the
mixed jets `g_xy(0)`, `h_xyx(0)` zero, then `(Ω, ∂Θ)` is a small state of bound
`(1 + K_χ + K₀ + K₁) δ`, with the constants of the multipliers `χ_ν`, `∂ₓχ_ν`, `∂ᵧχ_ν`. -/
theorem isSmallState_of_cutoff (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {Kc K₀ K₁ δ : ℝ}
    (hKc : ∀ x, ‖x‖ * ‖fderiv ℝ (truncationCutoff χ ν) x‖ ≤ Kc)
    (hK₀ : ∀ x ∈ upperHalfPlane, jetWeight (1 / 2) x * (4 * ‖x‖ *
      |(∂[(0 : Fin 2)] (truncationCutoff χ ν)) x| + 2 * ‖x‖ ^ 2 *
        ‖fderiv ℝ (∂[(0 : Fin 2)] (truncationCutoff χ ν)) x‖) ≤ K₀)
    (hK₁ : ∀ x ∈ upperHalfPlane, jetWeight (1 / 2) x * (4 * ‖x‖ *
      |(∂[(1 : Fin 2)] (truncationCutoff χ ν)) x| + 2 * ‖x‖ ^ 2 *
        ‖fderiv ℝ (∂[(1 : Fin 2)] (truncationCutoff χ ν)) x‖) ≤ K₁)
    (hK₀0 : 0 ≤ K₀) (hK₁0 : 0 ≤ K₁)
    {g h : ℝ^2 → ℝ} (hg : ContDiff ℝ 4 g) (hh : ContDiff ℝ 4 h)
    (hgj : IsSmallJet (1 / 4) δ g) (hh0 : IsSmallJet (1 / 2) δ (∂[(0 : Fin 2)] h))
    (hh1 : IsSmallJet (1 / 2) δ (∂[(1 : Fin 2)] h)) (haxis : ∀ x : ℝ^2, x 0 = 0 → h x = 0)
    (hgm : (∂[(0 : Fin 2)] (fun y ↦ (∂[(1 : Fin 2)] g) y)) 0 = 0)
    (hhm : (∂[(0 : Fin 2)] (fun y ↦ (∂[(1 : Fin 2)] (fun w ↦ (∂[(0 : Fin 2)] h) w)) y)) 0 = 0)
    {Ω Θ : ℝ^2 → ℝ} (hΩ : EqOn Ω (fun x ↦ truncationCutoff χ ν x * g x) upperHalfPlane)
    (hΘ : EqOn Θ (fun x ↦ truncationCutoff χ ν x * h x) upperHalfPlane) :
    IsSmallState ((1 + Kc + K₀ + K₁) * δ) (PerturbationState.ofScalars Ω Θ) := by
  set c := truncationCutoff χ ν with hcdef
  have hcs : ContDiff ℝ ∞ c := hχ.contDiff_truncation hν
  have hcd : Differentiable ℝ c := hcs.differentiable (by simp)
  have hψd : ∀ j : Fin 2, Differentiable ℝ (∂[j] c) := fun j ↦
    ((hcs.partialDeriv j : ContDiff ℝ ∞ (∂[j] c))).differentiable (by simp)
  have hδ : 0 ≤ δ := hgj.nonneg
  have hKc0 : 0 ≤ Kc := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hKc 0)
  have hc1 := abs_truncationCutoff_le_one (ν := ν) hχ
  have hhd : DifferentiableOn ℝ h upperHalfPlane :=
    (hh.differentiable (by norm_num)).differentiableOn
  have haxis' : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → h x = 0 := fun x hx _ ↦ haxis x hx
  have hU : IsOpen (upperHalfPlane : Set (ℝ^2)) := isOpen_upperHalfPlane
  -- the temperature components on the open upper half-plane
  have hcomp : ∀ j : Fin 2, ∀ x ∈ upperHalfPlane, (∂[j] Θ) x =
      (∂[j] c) x * h x + c x * (∂[j] h) x := by
    intro j x hx
    have hev : Θ =ᶠ[𝓝 x] fun y ↦ c y * h y :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hΘ
    rw [(hev.partialDeriv j).eq_of_nhds]
    exact partialDeriv_mul (hcd x) ((hh.differentiable (by norm_num)) x)
  have hjet : ∀ j : Fin 2, IsSmallJet (1 / 2) δ (∂[j] h) → (∀ x ∈ upperHalfPlane,
      jetWeight (1 / 2) x * (4 * ‖x‖ * |(∂[j] c) x| + 2 * ‖x‖ ^ 2 * ‖fderiv ℝ (∂[j] c) x‖) ≤
        max K₀ K₁) →
      IsSmallJet (1 / 2) (max K₀ K₁ * δ + (1 + Kc) * δ)
        (fun x ↦ (∂[j] c) x * h x + c x * (∂[j] h) x) := fun j hj hK ↦
    (IsSmallJet.mul_anchored (by norm_num) hhd haxis' hh0 hh1 (hψd j) hK).add
      (hj.mul_left hcd hc1 fun x _ ↦ hKc x)
  have hKt : max K₀ K₁ * δ + (1 + Kc) * δ ≤ (1 + Kc + K₀ + K₁) * δ := by
    have : max K₀ K₁ ≤ K₀ + K₁ := max_le (by linarith) (by linarith)
    nlinarith
  have hball : IsOpen (upperHalfPlane ∩ ball (0 : ℝ^2) ν) := hU.inter isOpen_ball
  have hcone : ∀ y ∈ upperHalfPlane ∩ ball (0 : ℝ^2) ν, c =ᶠ[𝓝 y] fun _ ↦ 1 := fun y hy ↦
    truncationCutoff_eventuallyEq_one hχ hν (mem_ball_zero_iff.1 hy.2)
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · change IsSmallJet (1 / 4) ((1 + Kc + K₀ + K₁) * δ) Ω
      refine ((hgj.mul_left hcd hc1 fun x _ ↦ hKc x).mono ?_).congr fun x hx ↦ (hΩ hx).symm
      nlinarith
    · change IsSmallJet (1 / 2) ((1 + Kc + K₀ + K₁) * δ) (PerturbationState.ofScalars Ω Θ).eta
      refine ((hjet 0 hh0 fun x hx ↦ (hK₀ x hx).trans (le_max_left _ _)).mono hKt).congr
        fun x hx ↦ ?_
      rw [PerturbationState.ofScalars_eta_eqOn Ω Θ hx, hcomp 0 x hx]
    · change IsSmallJet (1 / 2) ((1 + Kc + K₀ + K₁) * δ) (PerturbationState.ofScalars Ω Θ).xi
      refine ((hjet 1 hh1 fun x hx ↦ (hK₁ x hx).trans (le_max_right _ _)).mono hKt).congr
        fun x hx ↦ ?_
      rw [PerturbationState.ofScalars_xi_eqOn Ω Θ hx, hcomp 1 x hx]
  · -- `η_xy(0) = 0`
    have heq : EqOn (PerturbationState.ofScalars Ω Θ).eta (∂[(0 : Fin 2)] h)
        (upperHalfPlane ∩ ball (0 : ℝ^2) ν) := fun y hy ↦ by
      rw [PerturbationState.ofScalars_eta_eqOn Ω Θ hy.1]
      have hev : Θ =ᶠ[𝓝 y] h := by
        filter_upwards [hU.mem_nhds hy.1, hcone y hy] with z hz hz1
        rw [hΘ hz]
        simp [hz1]
      exact (hev.partialDeriv 0).eq_of_nhds
    have h2 := PDE.eqOn_partialDeriv hball (PDE.eqOn_partialDeriv hball heq 1) 0
    change originLimit (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (PerturbationState.ofScalars Ω Θ).eta)) = 0
    rw [originLimit_eq_of_eqOn_ball hν h2]
    have hcont : Continuous (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] h))) :=
      (((hh.partialDeriv 0 : ContDiff ℝ 3 _).partialDeriv 1 : ContDiff ℝ 2 _).partialDeriv 0 :
        ContDiff ℝ 1 _).continuous
    rw [originLimit_eq_of_eqOn (fun _ _ ↦ rfl) hcont.continuousAt]
    exact hhm
  · -- `ω_xy(0) = 0`
    have heq : EqOn Ω g (upperHalfPlane ∩ ball (0 : ℝ^2) ν) := fun y hy ↦ by
      rw [hΩ hy.1]
      simp [(hcone y hy).eq_of_nhds]
    have h2 := PDE.eqOn_partialDeriv hball (PDE.eqOn_partialDeriv hball heq 1) 0
    change originLimit (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Ω)) = 0
    rw [originLimit_eq_of_eqOn_ball hν h2]
    have hcont : Continuous (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] g)) :=
      ((hg.partialDeriv 1 : ContDiff ℝ 3 _).partialDeriv 0 : ContDiff ℝ 2 _).continuous
    rw [originLimit_eq_of_eqOn (fun _ _ ↦ rfl) hcont.continuousAt]
    exact hgm

/-! ### The data -/

/-- On the vertical axis the norm is `|x₂|`. -/
private theorem norm_eq_abs_of_apply_zero {x : ℝ^2} (hx : x 0 = 0) : ‖x‖ = |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hx]
  simp [Real.sqrt_sq_eq_abs]

/-- **Smooth compactly supported data near the truncated profile** (Part I, Section 6.5). For a
profile with `P.Spec` and `c̄_l > 0`, a truncation cutoff `χ̃` and `ν ≥ 1`, there are smooth data
`(ω₀, θ₀)` and a smooth square root `a₀` of `θ₀`, with `ω₀` odd and `θ₀`, `a₀` even in `x` on
the whole plane and vanishing outside the disk of radius `2ν`, admissible for Theorem 5 with
`S₀ = 2ν` for every order and every Hölder exponent at most one, whose support reaches the radius
`ν`, and with modified initial energy `E_in,m(ω₀ - ω̄₀, θ₀ₓ - θ̄₀ₓ, θ₀ᵧ - θ̄₀ᵧ) < E_*`.

These are the data from which the blowup theorem starts: Theorem 5 is not empty. Proof: smooth
compactly supported data that approximate the profile with small jets are cut off at the radius
`ν`; the level `m_ν` and the smooth floor keep the temperature variable a square; the jets
survive the cutoff, and small jets give a small energy. -/
theorem exists_smooth_admissibleData (hP : P.Spec) (hcl : 0 < P.spatialRate)
    (hχ : IsTruncationCutoff χ) (hν : 1 ≤ ν) :
    ∃ ω₀ θ₀ a₀ : ℝ^2 → ℝ, ContDiff ℝ ∞ ω₀ ∧ ContDiff ℝ ∞ θ₀ ∧ ContDiff ℝ ∞ a₀ ∧
      (∀ x, ω₀ (coordinateReflection 0 x) = -ω₀ x) ∧
      (∀ x, θ₀ (coordinateReflection 0 x) = θ₀ x) ∧
      (∀ x, a₀ (coordinateReflection 0 x) = a₀ x) ∧
      (∀ x : ℝ^2, 2 * ν ≤ ‖x‖ → ω₀ x = 0 ∧ θ₀ x = 0 ∧ a₀ x = 0) ∧
      (∀ x : ℝ^2, θ₀ x = a₀ x ^ 2) ∧
      (∀ (k : ℕ) (α : ℝ≥0), α ≤ 1 → IsAdmissibleData ν (2 * ν) k α ω₀ θ₀) ∧
      (∀ r, 0 ≤ r → r < ν → ∃ x : ℝ^2, 0 ≤ x 1 ∧ r < ‖x‖ ∧ (ω₀ x ≠ 0 ∨ θ₀ x ≠ 0)) ∧
      modifiedEnergy ν (PerturbationState.ofScalars
          (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
          (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x)) <
        ENNReal.ofReal energyThreshold := by
  have hν0 : 0 < ν := by linarith
  set c := truncationCutoff χ ν with hcdef
  have hcs : ContDiff ℝ ∞ c := hχ.contDiff_truncation hν0
  have hψ (j : Fin 2) : ContDiff ℝ 1 (∂[j] c) :=
    (hcs.partialDeriv j : ContDiff ℝ ∞ (∂[j] c)).of_le (by simp)
  -- the constants of the multipliers
  obtain ⟨Kc, hKc0, hKc⟩ := exists_norm_mul_norm_fderiv_le (hcs.of_le (by simp)) (R := 2 * ν)
    fun x hx ↦ truncationCutoff_eventuallyEq_zero hχ hν0 hx
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_anchored_bound (hψ 0) hν0 (by linarith : ν ≤ 2 * ν)
    fun x hx ↦ partialDeriv_truncationCutoff_eventuallyEq_zero hχ hν0 0 hx
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_anchored_bound (hψ 1) hν0 (by linarith : ν ≤ 2 * ν)
    fun x hx ↦ partialDeriv_truncationCutoff_eventuallyEq_zero hχ hν0 1 hx
  set Kt := 1 + Kc + K₀ + K₁ with hKt
  have hKtpos : 0 < Kt := by linarith
  set m := truncationLevel P ν with hm_def
  have hm : 0 < m := truncationLevel_pos hP hcl.ne' hν0
  -- the profile extensions and their decay
  obtain ⟨F, Fθ, hF, hFθ, hFodd, hFθeven, hFθaxis, hFeq, hFθeq⟩ := exists_profile_extensions hP
  obtain ⟨C, hC⟩ := hP.vorticity_decay
  obtain ⟨Cθ, hCθ⟩ := hP.temperature_decay
  have hα := hP.farFieldExponent_mem
  have hdecF := decay_of_eqOn hFeq (k := 1) fun i hi ↦ hC i (by omega)
  have hdecθ := decay_of_eqOn hFθeq (k := 2) fun i hi ↦ hCθ i (by omega)
  -- the accuracy of the approximation
  have hE : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  set δ := min (energyThreshold / (2 * (|energyConstant| + 1) * Kt)) (m / (16 * ν)) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨ω₁, hω₁, -, hω₁odd, -, hω₁jet, hω₁mixed⟩ :=
    exists_odd_data hF hFodd (nonneg_of_decay hdecF) (by linarith [hα.2]) hdecF hδ
  obtain ⟨θ₁, hθ₁, -, hθ₁even, hθ₁axis, hθ₁jet₀, hθ₁jet₁, hθ₁mixed⟩ :=
    exists_even_data hFθ hFθeven hFθaxis (nonneg_of_decay hdecθ) (by linarith [hα.2])
      hdecθ hδ
  set g : ℝ^2 → ℝ := fun z ↦ ω₁ z - F z with hg
  set h : ℝ^2 → ℝ := fun z ↦ θ₁ z - Fθ z with hh
  have hg4 : ContDiff ℝ 4 g := (hω₁.of_le (by simp)).sub hF
  have hh4 : ContDiff ℝ 4 h := (hθ₁.of_le (by simp)).sub hFθ
  have hhaxis : ∀ x : ℝ^2, x 0 = 0 → h x = 0 := fun x hx ↦ by
    simp [hh, hθ₁axis x hx, hFθaxis x hx]
  have hjet₀ : IsSmallJet (1 / 2) δ (∂[(0 : Fin 2)] h) := hθ₁jet₀
  have hjet₁ : IsSmallJet (1 / 2) δ (∂[(1 : Fin 2)] h) := hθ₁jet₁
  -- the anchoring on the closed upper half-plane
  have hhb : ∀ x : ℝ^2, 0 ≤ x 1 → |h x| ≤ 2 * δ * |x 0| := fun x hx ↦
    abs_le_of_closure hh4.continuous (fun y hy ↦
      (abs_le_and_norm_fderiv_le_of_anchored (b := 1 / 2) (by norm_num)
        (hh4.differentiable (by norm_num)).differentiableOn (fun z hz _ ↦ hhaxis z hz)
        hjet₀ hjet₁ hy).1) hx
  -- `m + θ₁ ≥ m/4` on the closed upper half-disk of radius `2ν`
  have hpos : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * ν → m / 4 ≤ m + θ₁ x := by
    intro x hx hxν
    have h1 := two_mul_abs_temperature_le_truncationLevel hP hx hxν
    have h2 := hhb x hx
    have hx0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 0
    have hθx : θ₁ x = P.temperature x + h x := by
      simp only [hh, hFθeq hx]
      ring
    have hδm : δ ≤ m / (16 * ν) := min_le_right _ _
    have h3 : |h x| ≤ m / 4 := by
      have e1 : 2 * δ * |x 0| ≤ 2 * δ * (2 * ν) :=
        mul_le_mul_of_nonneg_left (hx0.trans hxν) (by positivity)
      have e2 : 2 * δ * (2 * ν) ≤ 2 * (m / (16 * ν)) * (2 * ν) := by
        have : 0 ≤ 2 * ν := by positivity
        nlinarith
      have e3 : 2 * (m / (16 * ν)) * (2 * ν) = m / 4 := by
        field_simp
        ring
      linarith
    rw [hθx]
    have := neg_abs_le (P.temperature x)
    have := neg_abs_le (h x)
    linarith
  -- the data
  set ω₀ : ℝ^2 → ℝ := fun x ↦ c x * ω₁ x with hω₀
  set a₀ : ℝ^2 → ℝ := fun x ↦ χ (‖x‖ / ν) * Real.sqrt (smoothFloor m (m + θ₁ x)) with ha₀
  set θ₀ : ℝ^2 → ℝ := fun x ↦ a₀ x ^ 2 with hθ₀
  have hq : ContDiff ℝ ∞ fun x ↦ smoothFloor m (m + θ₁ x) :=
    (contDiff_smoothFloor m).comp (contDiff_const.add hθ₁)
  have hqpos : ∀ x, 0 < smoothFloor m (m + θ₁ x) := fun x ↦
    lt_of_lt_of_le (by positivity) (le_smoothFloor hm _)
  have hω₀s : ContDiff ℝ ∞ ω₀ := hcs.mul hω₁
  have ha₀s : ContDiff ℝ ∞ a₀ :=
    (hχ.contDiff_radialCutoff hν0).mul (hq.sqrt fun x ↦ (hqpos x).ne')
  have hθ₀s : ContDiff ℝ ∞ θ₀ := ha₀s.pow 2
  -- parity
  have hcpar : ∀ x, c (coordinateReflection 0 x) = c x := fun x ↦ by
    simp [hcdef, truncationCutoff, norm_coordinateReflection]
  have hω₀odd : ∀ x, ω₀ (coordinateReflection 0 x) = -ω₀ x := fun x ↦ by
    simp only [hω₀, hcpar, hω₁odd x, mul_neg]
  have ha₀even : ∀ x, a₀ (coordinateReflection 0 x) = a₀ x := fun x ↦ by
    simp only [ha₀, norm_coordinateReflection, hθ₁even x]
  have hθ₀even : ∀ x, θ₀ (coordinateReflection 0 x) = θ₀ x := fun x ↦ by
    simp only [hθ₀, ha₀even]
  -- support
  have hsupp : ∀ x : ℝ^2, 2 * ν ≤ ‖x‖ → ω₀ x = 0 ∧ θ₀ x = 0 ∧ a₀ x = 0 := fun x hx ↦ by
    have h0 := hχ.radialCutoff_eq_zero hν0 hx
    refine ⟨?_, ?_, ?_⟩ <;> simp [hω₀, hθ₀, ha₀, hcdef, truncationCutoff, h0]
  have hcpt : ∀ f : ℝ^2 → ℝ, (∀ x : ℝ^2, 2 * ν ≤ ‖x‖ → f x = 0) → HasCompactSupport f :=
    fun f hf ↦ HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) (2 * ν)) fun x hx ↦
      hf x (le_of_lt (by simpa [mem_closedBall_zero_iff] using hx))
  have hω₀c := hcpt ω₀ fun x hx ↦ (hsupp x hx).1
  have hθ₀c := hcpt θ₀ fun x hx ↦ (hsupp x hx).2.1
  have ha₀c := hcpt a₀ fun x hx ↦ (hsupp x hx).2.2
  -- `θ₀ = χ_ν (m + θ₁)` on the closed upper half-plane
  have hθ₀eq : ∀ x : ℝ^2, 0 ≤ x 1 → θ₀ x = c x * (m + θ₁ x) := by
    intro x hx
    by_cases hxν : ‖x‖ ≤ 2 * ν
    · have hfl : smoothFloor m (m + θ₁ x) = m + θ₁ x := smoothFloor_of_le hm (hpos x hx hxν)
      have hnn : 0 ≤ m + θ₁ x := le_trans (by positivity) (hpos x hx hxν)
      simp only [hθ₀, ha₀, hcdef, truncationCutoff, mul_pow, hfl, Real.sq_sqrt hnn]
    · have h0 := hχ.radialCutoff_eq_zero hν0 (le_of_lt (not_le.1 hxν))
      simp [hθ₀, ha₀, hcdef, truncationCutoff, h0]
  -- the perturbation of the truncated profile
  have hΩ : EqOn (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x) (fun x ↦ c x * g x)
      upperHalfPlane := fun x hx ↦ by
    have hx' : 0 ≤ x 1 := le_of_lt (show (0 : ℝ) < x 1 from hx)
    simp only [hω₀, hg, truncatedProfile_fst_apply, hcdef, truncationCutoff, hFeq hx']
    ring
  have hΘ : EqOn (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x) (fun x ↦ c x * h x)
      upperHalfPlane := fun x hx ↦ by
    have hx' : 0 ≤ x 1 := le_of_lt (show (0 : ℝ) < x 1 from hx)
    simp only [hθ₀eq x hx', hh, truncatedProfile_snd_apply, hcdef, truncationCutoff,
      hFθeq hx', hm_def]
    ring
  have hstate := isSmallState_of_cutoff hχ hν0 hKc hK₀ hK₁ hK₀0 hK₁0 hg4 hh4 hω₁jet hjet₀
    hjet₁ hhaxis hω₁mixed hθ₁mixed hΩ hΘ
  -- the energy
  have henergy : modifiedEnergy ν (PerturbationState.ofScalars
      (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
      (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x)) < ENNReal.ofReal energyThreshold := by
    refine ((modifiedEnergy_le_energy₄ ν _).trans (energy₄_le_of_isSmallState hstate)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hE).2 ?_)
    have hδE : δ ≤ energyThreshold / (2 * (|energyConstant| + 1) * Kt) := min_le_left _ _
    have h1 : energyConstant * (Kt * δ) ≤ |energyConstant| * (Kt * δ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h2 : |energyConstant| * (Kt * δ) ≤
        |energyConstant| * (Kt * (energyThreshold / (2 * (|energyConstant| + 1) * Kt))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδE hKtpos.le) (abs_nonneg _)
    have h3 : |energyConstant| * (Kt * (energyThreshold / (2 * (|energyConstant| + 1) * Kt))) <
        energyThreshold := by
      have ha := abs_nonneg energyConstant
      rw [show |energyConstant| * (Kt * (energyThreshold / (2 * (|energyConstant| + 1) * Kt))) =
        |energyConstant| / (2 * (|energyConstant| + 1)) * energyThreshold by
          field_simp]
      have : |energyConstant| / (2 * (|energyConstant| + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      nlinarith
    linarith
  -- the axis condition of the data
  have haxis : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → x 1 < ν / 2 → (∂[(1 : Fin 2)] θ₀) x = 0 := by
    intro x hx0 hx1 hxν
    set v : ℝ^2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hconst : (fun t : ℝ ↦ θ₀ (x + t • v)) =ᶠ[𝓝 0]
        fun _ ↦ smoothFloor m m := by
      have hball : ∀ᶠ t : ℝ in 𝓝 0, |t| < ν / 2 := by
        have := (continuous_abs.tendsto (0 : ℝ))
        simp only [abs_zero] at this
        exact this.eventually (gt_mem_nhds (by positivity))
      filter_upwards [hball] with t ht
      have hy0 : (x + t • v) 0 = 0 := by simp [v, hx0]
      have hy1 : (x + t • v) 1 = x 1 + t := by simp [v]
      have hnorm : ‖x + t • v‖ ≤ ν := by
        rw [norm_eq_abs_of_apply_zero hy0, hy1]
        have := abs_add_le (x 1) t
        rw [abs_of_nonneg hx1] at this
        linarith
      have hc1 := hχ.radialCutoff_eq_one hν0 hnorm
      have hθ1 : θ₁ (x + t • v) = 0 := hθ₁axis _ hy0
      simp only [hθ₀, ha₀, hc1, hθ1, add_zero, one_mul]
      exact Real.sq_sqrt (lt_of_lt_of_le (by positivity) (le_smoothFloor hm m)).le
    have hd := (hθ₀s.differentiable (by simp)) x
    have hl := hd.lineDeriv_eq_fderiv (v := v)
    change fderiv ℝ θ₀ x v = 0
    rw [← hl]
    unfold lineDeriv
    rw [hconst.deriv_eq]
    exact deriv_const _ _
  -- the support reaches the radius `ν`
  have hreach : ∀ r, 0 ≤ r → r < ν →
      ∃ x : ℝ^2, 0 ≤ x 1 ∧ r < ‖x‖ ∧ (ω₀ x ≠ 0 ∨ θ₀ x ≠ 0) := by
    intro r _ hr
    set x : ℝ^2 := EuclideanSpace.single (1 : Fin 2) ν
    have hx1 : x 1 = ν := by simp [x]
    have hx0 : x 0 = 0 := by simp [x]
    have hxn : ‖x‖ = ν := by simp [x, abs_of_pos hν0]
    refine ⟨x, by rw [hx1]; exact hν0.le, by rw [hxn]; exact hr, Or.inr ?_⟩
    have hc1 : χ (‖x‖ / ν) = 1 := hχ.radialCutoff_eq_one hν0 hxn.le
    have hpos' : 0 < θ₀ x := by
      simp only [hθ₀, ha₀, hc1, one_mul]
      exact pow_pos (Real.sqrt_pos.2 (hqpos x)) 2
    exact hpos'.ne'
  refine ⟨ω₀, θ₀, a₀, hω₀s, hθ₀s, ha₀s, hω₀odd, hθ₀even, ha₀even, hsupp, fun x ↦ rfl,
    fun k α hα1 ↦ ?_, hreach, henergy⟩
  exact
    { vorticity_holder := isHolderClass_of_hasCompactSupport hω₀s hω₀c k hα1
      temperature_holder := isHolderClass_of_hasCompactSupport hθ₀s hθ₀c (k + 1) hα1
      vorticity_odd := fun x _ ↦ hω₀odd x
      temperature_even := fun x _ ↦ hθ₀even x
      support := ⟨by linarith, fun x _ hx ↦ ⟨(hsupp x hx).1, (hsupp x hx).2.1⟩⟩
      temperature_axis := haxis
      swirl := ⟨a₀, isHolderClass_of_hasCompactSupport ha₀s ha₀c (k + 1) hα1,
        fun x _ ↦ ha₀even x, fun x _ ↦ rfl⟩ }

end Euler.BoundaryBlowup
