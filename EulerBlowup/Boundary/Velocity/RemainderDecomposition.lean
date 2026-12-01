/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RemainderPowerBounds
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The velocity remainder without its Hessian part

## Motivation

Near the wall the 3D velocity is the planar velocity of the main stream `Ψ` plus a remainder
`(u_R, v_R)` (Part I (6.46), (6.49)). How small are the remainder and its gradient, and which part
of the gradient contains second derivatives of `Ψ`? The estimate of the lower order operator of
Part I, Section 6.4.4 needs both answers (step 2 of the Euler outline, the elliptic estimates;
question `bb-euler`).

## The idea

With `a = Ψ_xy(0)`, `w = r^{-1/2}` and the correction `Ψ₂ = k₂ κ`, `k₂ = -(3/4) C_l² φ_xy(0)`, the
remainder (6.46), (6.49) is

```text
u_R = -(Ψ_y - a x₀)(w - 1) + B₀,   v_R = (Ψ_x - a x₁)(w - 1) + B₁,
```

with
`B₀ = (C_l/2)(Ψ - a x₀x₁) w³ + a x₀ ((C_l/2) x₁ w³ - (w - 1)) - k₂ κ_y w + (C_l/2) k₂ κ w³` and
`B₁ = a x₁ (w - 1) + k₂ κ_x w`. The only second derivatives of `Ψ` in `∇u_R` are those of
`(Ψ_y - a x₀)` and `(Ψ_x - a x₁)` against `w - 1`; `B₀` and `B₁` are differentiable with
derivatives built from first derivatives of `Ψ`. The linear part `a x₀` of `Ψ_y` is grouped with
the term `(C_l/2) Ψ w³`, so that the cancellation factor
`g = (C_l/2) x₁ w³ - (w - 1) = (w - 1)²(w + 2)/2` of (6.48) appears: it has a factor `C_l²` where
each of its two terms has only a factor `C_l`.

Every factor has a two-scale power bound (`PDE.Analysis.IsPowerBoundOn`: the function and its
gradient are bounded near the origin like `‖x‖^p` and far from it like `‖x‖^q`) on the part
`quadrantDisc ρ = {x₀ ≥ 0, x₁ > 0, ‖x‖ < ρ}` of the upper half-plane, with `ρ ≥ 1` and
`C_l ρ ≤ 1/256`. In a product the exponents add. Where a far exponent is too large, one power of
`‖x‖` is traded for a factor `ρ`, and `C_l ρ ≤ 1/256` absorbs it. This gives the bounds of `B₀`,
`B₁` and their derivatives with one factor `C_l`.

## Main results

The scope is **all** scales `C_l > 0`, vorticities and streams with
`IsSupportedRescaledStream c S ω φ`, all `M` with `IsSource (mainSource c ω φ) M` (the main
source `Ω` has `‖Ω‖_{X₁} ≤ M`), and all radii with `1 ≤ ρ` and `C_l ρ ≤ 1/256`. The constants `K`
do not depend on them.

* `factorDomain c` (definition): the open set `{x₁ > 0, r > 0}` on which `w` is differentiable
  (`isOpen_factorDomain`, `differentiableAt_inverseFactor_of_mem`). It contains the disc
  (`quadrantDisc_subset_factorDomain`).
* `isPowerBoundOn_inverseFactor_pow`: `w`, `w²`, `w³`, `w⁵` have the exponents `(0, 0)` on the
  disc, with the constants `3`, `18`, `108`, `3888`.
* `isPowerBoundOn_partialDeriv_inverseFactor_sub_one`: `∂ₖ(w - 1)` has the exponents `(0, 0)` with
  the constant `54 C_l`.
* `isPowerBoundOn_cancellation`: `g` has the exponents `(2, 2)` with the constant `640 C_l²`, and
  `∂ₖ g = [k = 1] (3/4) C_l² x₁ w⁵` the exponents `(1, 1)` with the constant `5832 C_l²`.
* `exists_velocityRemainder_decomposition`: the decomposition above, with `B₀` and `B₁`
  differentiable on `factorDomain C_l`; on the disc `B₀` has the exponents `(3, 2)`, `B₁`
  `(2, 2)`, `∂ₖB₀` `(2, 1)` and `∂ₖB₁` `(1, 1)`, all with the constant `K C_l M`.
* `exists_isPowerBoundOn_velocityRemainder` (Remark 6.10 as two-scale bounds): on the disc `u_R`
  has the exponents `(3, 2)` and `v_R` the exponents `(2, 2)`, with the constant `K C_l M`. It is
  a corollary of the decomposition.

## Relations

The bounds of the factors are in `RemainderPowerBounds.lean`: `exists_isPowerBoundOn_mainStream`
(the main stream minus its mixed jet), `exists_isPowerBoundOn_correctionProfile` (the profile `κ`),
`isPowerBoundOn_inverseFactor_sub_one` (the factor `w - 1`) and the identity `cancellation_eq`.
The remainder `velocityRemainder` and the factor `inverseFactor` are defined in
`RescaledVelocity.lean`. The identity `a = φ_xy(0)` is part of `exists_mainStream_expansion`
(`RescaledVelocityRemainder.lean`), and `|a| ≤ 66 M` is `abs_coefficients_le`
(`HessianExpansion.lean`).

The results are used for the lower order operator `𝓛_R` of Part I (6.77) in `Stability/`:
`Stability/LowerOperatorSplit.lean` uses the decomposition, `Stability/LowerOperatorHolder.lean`
uses `exists_isPowerBoundOn_velocityRemainder` and `isPowerBoundOn_inverseFactor_pow`, and
`Stability/LowerOperatorTerms.lean` and `Stability/LowerComparison.lean` use the domain and the
disc.

## What stays open

Nothing in this module. The constants `K` are not computed. The bound of the main source in `X₁`
is a hypothesis here; `exists_isSource_mainSource` (`MainTermsNorm.lean`) proves it from the
bounds of the vorticity.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.46)-(6.49), Remark 6.10,
  Section 6.4.4.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Boussinesq.BoundaryBlowup PDE.Analysis
open scoped Topology

open PDE (partialDeriv_const_smul partialDeriv_coord partialDeriv_sub)

open PDE (partialDeriv_mul)

open PDE (partialDeriv_add)

open PDE (partialDeriv_const)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- The open set `{x₁ > 0, r > 0}` where the integrating factor is smooth. -/
def factorDomain (c : ℝ) : Set (ℝ^2) :=
  {y | 0 < y 1 ∧ 0 < radius c y}

variable {c ρ : ℝ}

/-- The domain `{x₁ > 0, r > 0}` is open: both conditions are strict inequalities between
continuous functions. -/
theorem isOpen_factorDomain (c : ℝ) : IsOpen (factorDomain c) := by
  have h1 : Continuous fun y : ℝ^2 ↦ y 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
  have h2 : Continuous fun y : ℝ^2 ↦ radius c y := continuous_const.sub (continuous_const.mul h1)
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)

/-- The disc `quadrantDisc ρ` lies in the domain when `C_l ρ ≤ 1/256`: there `r ≥ 255/256`. -/
theorem quadrantDisc_subset_factorDomain (hc : 0 < c) (hcρ : c * ρ ≤ 1 / 256) :
    quadrantDisc ρ ⊆ factorDomain c := fun x hx ↦
  ⟨hx.2.1, lt_of_lt_of_le (by norm_num) (inverseFactor_facts hc hcρ hx).1⟩

/-- The factor `w = r^{-1/2}` is differentiable at every point of the domain. -/
theorem differentiableAt_inverseFactor_of_mem {y : ℝ^2} (hy : y ∈ factorDomain c) :
    DifferentiableAt ℝ (inverseFactor c) y :=
  differentiableAt_inverseFactor hy.2

/-- `∂ₖ w = [k = 1] (C_l/2) w³` on the domain. -/
theorem partialDeriv_inverseFactor_of_mem {y : ℝ^2} (hy : y ∈ factorDomain c) (k : Fin 2) :
    (∂[k] (inverseFactor c)) y = if k = 1 then c / 2 * inverseFactor c y ^ 3 else 0 :=
  partialDeriv_inverseFactor hy.2 k

section Classes

variable (hc : 0 < c) (hρ : 1 ≤ ρ) (hcρ : c * ρ ≤ 1 / 256)
include hc hρ hcρ

private theorem c_le : c ≤ 1 / 256 := by nlinarith

/-- `w`, `w²`, `w³`, `w⁵` have the exponents `(0, 0)`. -/
theorem isPowerBoundOn_inverseFactor_pow :
    IsPowerBoundOn (quadrantDisc ρ) (inverseFactor c) 0 0 3 ∧
      IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ inverseFactor c y ^ 2) 0 0 18 ∧
      IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ inverseFactor c y ^ 3) 0 0 108 ∧
      IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ inverseFactor c y ^ 5) 0 0 3888 := by
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have hw := (isPowerBoundOn_inverseFactor hc hcρ).mono hs le_rfl le_rfl
    (by linarith [c_le hc hρ hcρ] : 2 + 8 * c ≤ 3)
  have hw2 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ inverseFactor c y ^ 2) 0 0 18 :=
    (hw.mul hw hs).of_eq (fun y ↦ by ring) (by norm_num) (by norm_num) (by norm_num)
  have hw3 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ inverseFactor c y ^ 3) 0 0 108 :=
    (hw2.mul hw hs).of_eq (fun y ↦ by ring) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hw, hw2, hw3, (hw3.mul hw2 hs).of_eq (fun y ↦ by ring) (by norm_num) (by norm_num)
    (by norm_num)⟩

/-- `∂ₖ w` and `∂ₖ (w³)` have the exponents `(0, 0)` with a factor `C_l`. -/
theorem isPowerBoundOn_partialDeriv_inverseFactor (k : Fin 2) :
    IsPowerBoundOn (quadrantDisc ρ) (∂[k] (inverseFactor c)) 0 0 (54 * c) ∧
      IsPowerBoundOn (quadrantDisc ρ) (∂[k] (fun y ↦ inverseFactor c y ^ 3)) 0 0 (5832 * c) := by
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have hU := quadrantDisc_subset_factorDomain hc hcρ
  obtain ⟨-, hw2, hw3, hw5⟩ := isPowerBoundOn_inverseFactor_pow hc hρ hcρ
  have hev : ∀ x ∈ quadrantDisc ρ, (fun y ↦ if k = 1 then c / 2 * inverseFactor c y ^ 3 else 0)
      =ᶠ[𝓝 x] ∂[k] (inverseFactor c) := fun x hx ↦ by
    filter_upwards [(isOpen_factorDomain c).mem_nhds (hU hx)] with y hy
    exact (partialDeriv_inverseFactor_of_mem hy k).symm
  have hev3 : ∀ x ∈ quadrantDisc ρ,
      (fun y ↦ if k = 1 then 3 * c / 2 * inverseFactor c y ^ 5 else 0)
      =ᶠ[𝓝 x] ∂[k] (fun y ↦ inverseFactor c y ^ 3) := fun x hx ↦ by
    filter_upwards [(isOpen_factorDomain c).mem_nhds (hU hx)] with y hy
    rw [partialDeriv_fun_pow 3 (differentiableAt_inverseFactor_of_mem hy),
      partialDeriv_inverseFactor_of_mem hy k]
    split_ifs <;> push_cast <;> ring
  by_cases hk : k = 1
  · simp only [hk, ite_true] at hev hev3
    exact ⟨((hw3.const_mul (c / 2)).of_eq (fun _ ↦ rfl) rfl rfl
      (by rw [abs_of_pos (by positivity)]; ring)).congr (hk ▸ hev),
      ((hw5.const_mul (3 * c / 2)).of_eq (fun _ ↦ rfl) rfl rfl
      (by rw [abs_of_pos (by positivity)]; ring)).congr (hk ▸ hev3)⟩
  · simp only [hk, ite_false] at hev hev3
    exact ⟨(IsPowerBoundOn.zero hs (by positivity)).congr hev,
      (IsPowerBoundOn.zero hs (by positivity)).congr hev3⟩

/-- `∂ₖ (w - 1) = ∂ₖ w` has the exponents `(0, 0)` with a factor `C_l`. -/
theorem isPowerBoundOn_partialDeriv_inverseFactor_sub_one (k : Fin 2) :
    IsPowerBoundOn (quadrantDisc ρ) (∂[k] (fun y ↦ inverseFactor c y - 1)) 0 0 (54 * c) := by
  have e : ∂[k] (fun y ↦ inverseFactor c y - 1) = ∂[k] (inverseFactor c) := funext fun y ↦ by
    change fderiv ℝ (fun y ↦ inverseFactor c y - 1) y (EuclideanSpace.single k 1) =
      fderiv ℝ (inverseFactor c) y (EuclideanSpace.single k 1)
    rw [fderiv_sub_const]
  rw [e]
  exact (isPowerBoundOn_partialDeriv_inverseFactor hc hρ hcρ k).1

/-- **The cancellation factor** `g = (C_l/2) x₁ w³ - (w - 1) = (w - 1)²(w + 2)/2` has the
exponents `(2, 2)` with a factor `C_l²`, and `∂ₖ g = [k = 1] (3/4) C_l² x₁ w⁵` the exponents
`(1, 1)`. It matters because each of the two terms of `g` has only one factor `C_l`: the second
factor `C_l` pays for the power of `‖x‖` that is traded for `ρ` in the bounds of `B₀`. Proof: the
identity (6.48) writes `g` as a product of two factors `w - 1` and a bounded factor, and the
derivative is computed on the open domain. -/
theorem isPowerBoundOn_cancellation :
    IsPowerBoundOn (quadrantDisc ρ)
        (fun y ↦ c / 2 * y 1 * inverseFactor c y ^ 3 - (inverseFactor c y - 1)) 2 2 (640 * c ^ 2) ∧
      ∀ k : Fin 2, IsPowerBoundOn (quadrantDisc ρ)
        (∂[k] (fun y ↦ c / 2 * y 1 * inverseFactor c y ^ 3 - (inverseFactor c y - 1))) 1 1
          (5832 * c ^ 2) := by
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have hU := quadrantDisc_subset_factorDomain hc hcρ
  obtain ⟨hw, -, -, hw5⟩ := isPowerBoundOn_inverseFactor_pow hc hρ hcρ
  have he := isPowerBoundOn_inverseFactor_sub_one hc hcρ
  have hw2 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ (inverseFactor c y + 2) / 2) 0 0 (5 / 2) :=
    ((hw.add (IsPowerBoundOn.const 2)).const_mul (1 / 2)).of_eq (fun y ↦ by ring) rfl rfl
      (by norm_num)
  -- `g = (w - 1)² (w + 2)/2` near every point of the disc: two factors with the exponents
  -- `(1, 1)` and the constant `8 C_l`, and one bounded factor
  refine ⟨(((he.mul he hs).mul hw2 hs).of_eq
    (f' := fun y ↦ (inverseFactor c y - 1) ^ 2 * (inverseFactor c y + 2) / 2)
    (fun y ↦ by ring) (by norm_num) (by norm_num) (by ring)).congr fun x hx ↦ ?_, fun k ↦ ?_⟩
  · filter_upwards [(isOpen_factorDomain c).mem_nhds (hU hx)] with y hy
    exact (cancellation_eq (c := c) (x := y) hy.2).symm
  -- the derivative on the domain: `∂ₖ g = [k = 1] (3/4) C_l² x₁ w⁵`, since
  -- `∂ₖ w = [k = 1] (C_l/2) w³` and the two terms `(C_l/2) w³` cancel
  · have hd : ∀ y ∈ factorDomain c,
        (∂[k] (fun y ↦ c / 2 * y 1 * inverseFactor c y ^ 3 - (inverseFactor c y - 1))) y =
          if k = 1 then 3 * c ^ 2 / 4 * (y 1 * inverseFactor c y ^ 5) else 0 := by
      intro y hy
      have hw' := differentiableAt_inverseFactor_of_mem hy
      have h1 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ c / 2 * y 1) y :=
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1).differentiableAt.const_mul _
      have h3 : DifferentiableAt ℝ (fun y ↦ inverseFactor c y ^ 3) y := hw'.pow 3
      rw [partialDeriv_sub (h1.fun_mul h3) (hw'.sub_const 1), partialDeriv_mul h1 h3,
        partialDeriv_fun_pow 3 hw', show (fun y ↦ inverseFactor c y - 1) =
          fun y ↦ inverseFactor c y + (-1) from funext fun _ ↦ by ring,
        partialDeriv_add hw' (differentiableAt_const _), partialDeriv_const,
        show (fun y : ℝ^2 ↦ c / 2 * y 1) = fun y ↦ (c / 2) • y 1 from rfl,
        partialDeriv_const_smul, partialDeriv_coord, partialDeriv_inverseFactor_of_mem hy k]
      by_cases hk : k = 1
      · subst hk; simp only [ite_true, smul_eq_mul]; push_cast; ring
      · simp [hk]
    -- the bound of the derivative: `x₁` has the exponents `(1, 1)` and `w⁵` is bounded
    have hcl : IsPowerBoundOn (quadrantDisc ρ)
        (fun y ↦ if k = 1 then 3 * c ^ 2 / 4 * (y 1 * inverseFactor c y ^ 5) else 0) 1 1
          (5832 * c ^ 2) := by
      by_cases hk : k = 1
      · simp only [hk, ite_true]
        exact (((isPowerBoundOn_coord _ 1).mul hw5 hs).const_mul (3 * c ^ 2 / 4)).of_eq
          (fun _ ↦ rfl) (by norm_num) (by norm_num) (by
            rw [abs_of_nonneg (by positivity)]; ring)
      · simp only [hk, ite_false]
        exact IsPowerBoundOn.zero hs (by positivity)
    refine hcl.congr fun x hx ↦ ?_
    filter_upwards [(isOpen_factorDomain c).mem_nhds (hU hx)] with y hy
    exact (hd y hy).symm

end Classes

/-! ### The decomposition -/

/-- The part `B₀` of the horizontal remainder. -/
private def restZero (c a k₂ : ℝ) (φ : ℝ^2 → ℝ) (y : ℝ^2) : ℝ :=
  c / 2 * ((mainStream c φ y - a * (y 0 * y 1)) * inverseFactor c y ^ 3) +
    a * (y 0 * (c / 2 * y 1 * inverseFactor c y ^ 3 - (inverseFactor c y - 1))) +
    -k₂ * ((∂[1] correctionProfile) y * inverseFactor c y) +
    c / 2 * k₂ * (correctionProfile y * inverseFactor c y ^ 3)

/-- The part `B₁` of the vertical remainder. -/
private def restOne (c a k₂ : ℝ) (y : ℝ^2) : ℝ :=
  a * (y 1 * (inverseFactor c y - 1)) + k₂ * ((∂[0] correctionProfile) y * inverseFactor c y)

/-- The factors of the remainder with their bounds, for given data. -/
private structure Factors (c M ρ CΨ Kκ a k₂ : ℝ) (φ : ℝ^2 → ℝ) : Prop where
  hc : 0 < c
  hM : 0 ≤ M
  hρ : 1 ≤ ρ
  hcρ : c * ρ ≤ 1 / 256
  hCΨ : 0 ≤ CΨ
  hKκ : 0 ≤ Kκ
  ha : |a| ≤ 66 * M
  hk : |k₂| ≤ 50 * c * M
  dΨ : Differentiable ℝ (mainStream c φ)
  Ψ0 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ mainStream c φ y - a * (y 0 * y 1)) 4 2 (CΨ * M)
  dΨ0 : ∀ k : Fin 2, IsPowerBoundOn (quadrantDisc ρ)
    (∂[k] (fun y ↦ mainStream c φ y - a * (y 0 * y 1))) 3 1 (CΨ * M)
  A0 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ (∂[1] (mainStream c φ)) y - a * y 0) 3 1 (CΨ * M)
  A1 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ (∂[0] (mainStream c φ)) y - a * y 1) 3 1 (CΨ * M)
  κ0 : IsPowerBoundOn (quadrantDisc ρ) correctionProfile 4 0 Kκ
  κ1 : ∀ k : Fin 2, IsPowerBoundOn (quadrantDisc ρ) (∂[k] correctionProfile) 3 0 Kκ
  κ2 : ∀ k l : Fin 2, IsPowerBoundOn (quadrantDisc ρ) (∂[l] (∂[k] correctionProfile)) 2 0 Kκ

private theorem exists_factors : ∃ CΨ Kκ : ℝ, 0 ≤ CΨ ∧ 0 ≤ Kκ ∧
    ∀ ⦃c S M ρ : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ →
      IsSource (mainSource c ω φ) M → 1 ≤ ρ → c * ρ ≤ 1 / 256 →
        Factors c M ρ CΨ Kκ (IncompressibleFlow.mixedCoefficient (mainSource c ω φ))
          (-(3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0)) φ := by
  obtain ⟨CΨ, hCΨ, hΨ⟩ := exists_isPowerBoundOn_mainStream
  obtain ⟨Kκ, hKκ, hκ⟩ := exists_isPowerBoundOn_correctionProfile
  obtain ⟨Ce, -, hE⟩ := exists_mainStream_expansion
  refine ⟨CΨ, Kκ, hCΨ, hKκ, fun c S M ρ ω φ hS hΩ hρ hcρ ↦ ?_⟩
  have hc := hS.scale_pos
  have hM := hΩ.nonneg
  have hc1 : c ≤ 1 / 256 := by nlinarith
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  set a := IncompressibleFlow.mixedCoefficient (mainSource c ω φ) with hadef
  have hagrow : weightedNorm (mainSource c ω φ) (growWeight 0) ≤ ENNReal.ofReal M :=
    (le_max_right _ _ |>.trans (le_max_left _ _)).trans hΩ.norm_le
  have ha66 : |a| ≤ 66 * M := (abs_coefficients_le hM hΩ.continuousOn hΩ.odd hagrow).1
  have hk₂ : |-(3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0)| ≤ 50 * c * M := by
    have hae := (hE hS hΩ).1
    rw [← hae, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / 4 * c ^ 2)]
    have h1 : |IncompressibleFlow.mixedCoefficient (mainSource c ω φ)| ≤ 66 * M := ha66
    have h2 := abs_nonneg (IncompressibleFlow.mixedCoefficient (mainSource c ω φ))
    have h3 : c ^ 2 ≤ c := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 / 4 * c ^ 2),
      mul_le_mul_of_nonneg_right h3 hM]
  obtain ⟨hΨ0, hA0, hA1⟩ := hΨ hS hΩ (quadrantDisc ρ) fun x hx ↦ hx.2.1
  obtain ⟨hκ0, hκ1, hκ2⟩ := hκ (quadrantDisc ρ) hs
  have hΨ2 : ContDiff ℝ 2 (mainStream c φ) := contDiff_mainStream hc hS.stream.contDiff
  have dΨ : Differentiable ℝ (mainStream c φ) := hΨ2.differentiable two_ne_zero
  have dxy : ∀ j : Fin 2, Differentiable ℝ (fun y : ℝ^2 ↦ y j) := fun j ↦
    (EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).differentiable
  refine ⟨hc, hM, hρ, hcρ, hCΨ, hKκ, ha66, hk₂, dΨ, hΨ0, fun k ↦ ?_, hA0, hA1, hκ0, hκ1, hκ2⟩
  have e : ∂[k] (fun y ↦ mainStream c φ y - a * (y 0 * y 1)) =
      if k = 0 then (fun y ↦ (∂[0] (mainStream c φ)) y - a * y 1)
      else (fun y ↦ (∂[1] (mainStream c φ)) y - a * y 0) := by
    funext y
    have hq : DifferentiableAt ℝ (fun y : ℝ^2 ↦ a * (y 0 * y 1)) y :=
      (((dxy 0).mul (dxy 1)).const_mul a) y
    rw [partialDeriv_sub (dΨ y) hq, show (fun y : ℝ^2 ↦ a * (y 0 * y 1)) =
      fun y ↦ a • (y 0 * y 1) from rfl, partialDeriv_const_smul,
      partialDeriv_mul (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 0).differentiableAt
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1).differentiableAt,
      partialDeriv_coord, partialDeriv_coord]
    fin_cases k <;> simp
  rw [e]
  split_ifs
  · exact hA1
  · exact hA0

section Rest

variable {c M ρ CΨ Kκ a k₂ : ℝ} {φ : ℝ^2 → ℝ}

private theorem rest_differentiableAt (h : Factors c M ρ CΨ Kκ a k₂ φ) {y : ℝ^2}
    (hy : y ∈ factorDomain c) :
    DifferentiableAt ℝ (restZero c a k₂ φ) y ∧ DifferentiableAt ℝ (restOne c a k₂) y := by
  have dw := differentiableAt_inverseFactor_of_mem hy
  have dκ : ∀ j : Fin 2, Differentiable ℝ (∂[j] correctionProfile) := fun j ↦
    ((contDiff_correctionProfile 3).partialDeriv j (k := 2)).differentiable two_ne_zero
  have dκ' : Differentiable ℝ correctionProfile :=
    (contDiff_correctionProfile 1).differentiable one_ne_zero
  have dxy : ∀ j : Fin 2, DifferentiableAt ℝ (fun y : ℝ^2 ↦ y j) y := fun j ↦
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y j).differentiableAt
  have dΨ0 : DifferentiableAt ℝ (fun y ↦ mainStream c φ y - a * (y 0 * y 1)) y :=
    (h.dΨ y).sub (((dxy 0).fun_mul (dxy 1)).const_mul a)
  have dw3 : DifferentiableAt ℝ (fun y ↦ inverseFactor c y ^ 3) y := dw.pow 3
  have dg : DifferentiableAt ℝ (fun y ↦ c / 2 * y 1 * inverseFactor c y ^ 3 -
      (inverseFactor c y - 1)) y :=
    (((dxy 1).const_mul _).fun_mul dw3).sub (dw.sub_const 1)
  exact ⟨((((dΨ0.fun_mul dw3).const_mul _).fun_add (((dxy 0).fun_mul dg).const_mul _)).fun_add
      (((dκ 1 y).fun_mul dw).const_mul _)).fun_add (((dκ' y).fun_mul dw3).const_mul _),
    (((dxy 1).fun_mul (dw.sub_const 1)).const_mul _).fun_add (((dκ 0 y).fun_mul dw).const_mul _)⟩

/-- The common consequences of `Factors` used by the class lemmas. -/
private theorem Factors.facts (h : Factors c M ρ CΨ Kκ a k₂ φ) :
    c ≤ 1 / 256 ∧ ρ * c ≤ 1 / 256 ∧ 0 ≤ c * M ∧ 1 ≤ (1 + CΨ) * (1 + Kκ) ∧
      CΨ ≤ (1 + CΨ) * (1 + Kκ) ∧ Kκ ≤ (1 + CΨ) * (1 + Kκ) := by
  have := h.hc; have := h.hM; have := h.hρ; have := h.hcρ; have := h.hCΨ; have := h.hKκ
  refine ⟨by nlinarith, by linarith, by positivity, by nlinarith, by nlinarith, by nlinarith⟩

private theorem rest_zero_isPowerBoundOn (h : Factors c M ρ CΨ Kκ a k₂ φ) :
    IsPowerBoundOn (quadrantDisc ρ) (restZero c a k₂ φ) 3 2
      (40000 * ((1 + CΨ) * (1 + Kκ)) * c * M) := by
  obtain ⟨hc1, hρc, hcM, hΛ1, hCΛ, hKΛ⟩ := h.facts
  have hc := h.hc; have hρ := h.hρ; have hcρ := h.hcρ; have hM := h.hM
  set Λ := (1 + CΨ) * (1 + Kκ) with hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have hsρ : ∀ x ∈ quadrantDisc ρ, ‖x‖ ≤ ρ := fun _ hx ↦ norm_le_of_mem_quadrantDisc hx
  obtain ⟨hw, -, hw3, -⟩ := isPowerBoundOn_inverseFactor_pow hc hρ hcρ
  obtain ⟨hg, -⟩ := isPowerBoundOn_cancellation hc hρ hcρ
  have hx0 := isPowerBoundOn_coord (quadrantDisc ρ) 0
  have h1 : IsPowerBoundOn (quadrantDisc ρ)
      (fun y ↦ c / 2 * ((mainStream c φ y - a * (y 0 * y 1)) * inverseFactor c y ^ 3)) 3 2
      (10000 * Λ * c * M) :=
    ((h.Ψ0.mul hw3 hs).const_mul (c / 2)).mono hs (by norm_num) (by norm_num) (by
      rw [abs_of_pos (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hCΛ hcM, mul_nonneg hcM hΛ0])
  have hag : |a| * (ρ * c) ≤ 66 * M * (1 / 256) := mul_le_mul h.ha hρc (by positivity)
    (by positivity)
  have h2 : IsPowerBoundOn (quadrantDisc ρ)
      (fun y ↦ a * (y 0 * (c / 2 * y 1 * inverseFactor c y ^ 3 - (inverseFactor c y - 1))))
      3 2 (10000 * Λ * c * M) :=
    ((((hx0.mul hg hs).trade hs hρ hsρ).const_mul a).of_eq (fun _ ↦ rfl) (by norm_num)
      (by norm_num) rfl).mono hs le_rfl le_rfl (by
        nlinarith [mul_le_mul_of_nonneg_left hag (by positivity : (0 : ℝ) ≤ 1280 * c),
          mul_le_mul_of_nonneg_left hΛ1 hcM])
  have hk : |k₂| * Kκ ≤ 50 * c * M * Λ := mul_le_mul h.hk hKΛ h.hKκ (by positivity)
  have h3 : IsPowerBoundOn (quadrantDisc ρ)
      (fun y ↦ -k₂ * ((∂[1] correctionProfile) y * inverseFactor c y)) 3 2
      (10000 * Λ * c * M) :=
    (((h.κ1 1).mul hw hs).const_mul (-k₂)).mono hs (by norm_num) (by norm_num) (by
      rw [abs_neg]
      calc |k₂| * (2 * Kκ * 3) = |k₂| * Kκ * 6 := by ring
        _ ≤ 50 * c * M * Λ * 6 := mul_le_mul_of_nonneg_right hk (by norm_num)
        _ ≤ 10000 * Λ * c * M := by linarith only [mul_nonneg hcM hΛ0])
  have h4 : IsPowerBoundOn (quadrantDisc ρ)
      (fun y ↦ c / 2 * k₂ * (correctionProfile y * inverseFactor c y ^ 3)) 3 2
      (10000 * Λ * c * M) :=
    ((h.κ0.mul hw3 hs).const_mul (c / 2 * k₂)).mono hs (by norm_num) (by norm_num) (by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < c / 2)]
      have hck : c / 2 * |k₂| ≤ 1 / 512 * (50 * c * M) := by
        nlinarith only [abs_nonneg k₂, h.hk, hc1, hc, hcM]
      have hck' : c / 2 * |k₂| * Kκ ≤ 1 / 512 * (50 * c * M) * Λ :=
        mul_le_mul hck hKΛ h.hKκ (by positivity)
      calc c / 2 * |k₂| * (2 * Kκ * 108) = c / 2 * |k₂| * Kκ * 216 := by ring
        _ ≤ 1 / 512 * (50 * c * M) * Λ * 216 := mul_le_mul_of_nonneg_right hck' (by norm_num)
        _ ≤ 10000 * Λ * c * M := by linarith only [mul_nonneg hcM hΛ0])
  exact (((h1.add h2).add h3).add h4).mono hs le_rfl le_rfl (by linarith only)

private theorem rest_one_isPowerBoundOn (h : Factors c M ρ CΨ Kκ a k₂ φ) :
    IsPowerBoundOn (quadrantDisc ρ) (restOne c a k₂) 2 2
      (20000 * ((1 + CΨ) * (1 + Kκ)) * c * M) := by
  obtain ⟨hc1, hρc, hcM, hΛ1, hCΛ, hKΛ⟩ := h.facts
  have hc := h.hc; have hρ := h.hρ; have hcρ := h.hcρ; have hM := h.hM
  set Λ := (1 + CΨ) * (1 + Kκ) with hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  obtain ⟨hw, -, -, -⟩ := isPowerBoundOn_inverseFactor_pow hc hρ hcρ
  have he := isPowerBoundOn_inverseFactor_sub_one hc hcρ
  have hx1 := isPowerBoundOn_coord (quadrantDisc ρ) 1
  have h1 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ a * (y 1 * (inverseFactor c y - 1))) 2 2
      (10000 * Λ * c * M) :=
    (((hx1.mul he hs).const_mul a).of_eq (fun _ ↦ rfl) (by norm_num) (by norm_num) rfl).mono
      hs le_rfl le_rfl (by
        nlinarith [mul_le_mul_of_nonneg_right h.ha (by positivity : (0 : ℝ) ≤ 16 * c),
          mul_le_mul_of_nonneg_left hΛ1 hcM, abs_nonneg a])
  have hk : |k₂| * Kκ ≤ 50 * c * M * Λ := mul_le_mul h.hk hKΛ h.hKκ (by positivity)
  have h2 : IsPowerBoundOn (quadrantDisc ρ)
      (fun y ↦ k₂ * ((∂[0] correctionProfile) y * inverseFactor c y)) 2 2 (10000 * Λ * c * M) :=
    (((h.κ1 0).mul hw hs).const_mul k₂).mono hs (by norm_num) (by norm_num) (by
      calc |k₂| * (2 * Kκ * 3) = |k₂| * Kκ * 6 := by ring
        _ ≤ 50 * c * M * Λ * 6 := mul_le_mul_of_nonneg_right hk (by norm_num)
        _ ≤ 10000 * Λ * c * M := by linarith only [mul_nonneg hcM hΛ0])
  exact (h1.add h2).mono hs le_rfl le_rfl (by linarith only)

/-- The derivatives of the coordinates have the exponents `(0, 0)`. -/
private theorem partialDeriv_coord_isPowerBoundOn (k j : Fin 2) :
    IsPowerBoundOn (quadrantDisc ρ) (∂[k] (fun y : ℝ^2 ↦ y j)) 0 0 1 := by
  have e : ∂[k] (fun y : ℝ^2 ↦ y j) = fun _ ↦ if k = j then 1 else 0 :=
    funext fun y ↦ partialDeriv_coord k j y
  rw [e]
  exact (IsPowerBoundOn.const _).mono quadrantDisc_ne_zero le_rfl le_rfl
    (by split_ifs <;> norm_num)

private theorem rest_zero_partialDeriv_isPowerBoundOn (h : Factors c M ρ CΨ Kκ a k₂ φ)
    (k : Fin 2) :
    IsPowerBoundOn (quadrantDisc ρ) (∂[k] (restZero c a k₂ φ)) 2 1
      (40000 * ((1 + CΨ) * (1 + Kκ)) * c * M) := by
  obtain ⟨hc1, hρc, hcM, hΛ1, hCΛ, hKΛ⟩ := h.facts
  have hc := h.hc; have hρ := h.hρ; have hcρ := h.hcρ; have hM := h.hM
  set Λ := (1 + CΨ) * (1 + Kκ) with hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have hU := quadrantDisc_subset_factorDomain hc hcρ
  have hUo := isOpen_factorDomain c
  have hsρ : ∀ x ∈ quadrantDisc ρ, ‖x‖ ≤ ρ := fun _ hx ↦ norm_le_of_mem_quadrantDisc hx
  obtain ⟨hw, -, hw3, -⟩ := isPowerBoundOn_inverseFactor_pow hc hρ hcρ
  obtain ⟨hg, hdg⟩ := isPowerBoundOn_cancellation hc hρ hcρ
  have hdw := (isPowerBoundOn_partialDeriv_inverseFactor hc hρ hcρ k).1
  have hdw3 := (isPowerBoundOn_partialDeriv_inverseFactor hc hρ hcρ k).2
  have hx0 := isPowerBoundOn_coord (quadrantDisc ρ) 0
  -- differentiability
  have dw : ∀ y ∈ factorDomain c, DifferentiableAt ℝ (inverseFactor c) y := fun y hy ↦
    differentiableAt_inverseFactor_of_mem hy
  have dw3 : ∀ y ∈ factorDomain c, DifferentiableAt ℝ (fun y ↦ inverseFactor c y ^ 3) y :=
    fun y hy ↦ (dw y hy).pow 3
  have dκ : ∀ j : Fin 2, Differentiable ℝ (∂[j] correctionProfile) := fun j ↦
    ((contDiff_correctionProfile 3).partialDeriv j (k := 2)).differentiable two_ne_zero
  have dκ' : Differentiable ℝ correctionProfile :=
    (contDiff_correctionProfile 1).differentiable one_ne_zero
  have dΨ0 : ∀ y, DifferentiableAt ℝ (fun y ↦ mainStream c φ y - a * (y 0 * y 1)) y := fun y ↦
    (h.dΨ y).sub (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 0).differentiableAt.fun_mul
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1).differentiableAt).const_mul a)
  have dg : ∀ y ∈ factorDomain c, DifferentiableAt ℝ (fun y ↦ c / 2 * y 1 *
      inverseFactor c y ^ 3 - (inverseFactor c y - 1)) y := fun y hy ↦
    (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1).differentiableAt.const_mul _).fun_mul (dw3 y hy)).sub
      ((dw y hy).sub_const 1)
  set P1 : ℝ^2 → ℝ := fun y ↦ c / 2 * ((mainStream c φ y - a * (y 0 * y 1)) *
    inverseFactor c y ^ 3) with hP1
  set P2 : ℝ^2 → ℝ := fun y ↦ a * (y 0 * (c / 2 * y 1 * inverseFactor c y ^ 3 -
    (inverseFactor c y - 1))) with hP2
  set P3 : ℝ^2 → ℝ := fun y ↦ -k₂ * ((∂[1] correctionProfile) y * inverseFactor c y) with hP3
  set P4 : ℝ^2 → ℝ := fun y ↦ c / 2 * k₂ * (correctionProfile y * inverseFactor c y ^ 3)
    with hP4
  have dP1 : ∀ y ∈ factorDomain c, DifferentiableAt ℝ P1 y := fun y hy ↦
    ((dΨ0 y).fun_mul (dw3 y hy)).const_mul _
  have dP2 : ∀ y ∈ factorDomain c, DifferentiableAt ℝ P2 y := fun y hy ↦
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 0).differentiableAt.fun_mul (dg y hy)).const_mul _
  have dP3 : ∀ y ∈ factorDomain c, DifferentiableAt ℝ P3 y := fun y hy ↦
    ((dκ 1 y).fun_mul (dw y hy)).const_mul _
  have dP12 : ∀ y ∈ factorDomain c, DifferentiableAt ℝ (fun y ↦ P1 y + P2 y) y :=
    fun y hy ↦ (dP1 y hy).fun_add (dP2 y hy)
  have dP123 : ∀ y ∈ factorDomain c, DifferentiableAt ℝ (fun y ↦ P1 y + P2 y + P3 y) y :=
    fun y hy ↦ (dP12 y hy).fun_add (dP3 y hy)
  have dP4 : ∀ y ∈ factorDomain c, DifferentiableAt ℝ P4 y := fun y hy ↦
    ((dκ' y).fun_mul (dw3 y hy)).const_mul _
  have hρcM : CΨ * M * (ρ * c) ≤ CΨ * M * (1 / 256) :=
    mul_le_mul_of_nonneg_left hρc (mul_nonneg h.hCΨ hM)
  have g1 : IsPowerBoundOn (quadrantDisc ρ) (∂[k] P1) 2 1 (10000 * Λ * c * M) := by
    have hh := IsPowerBoundOn.partialDeriv_mul hUo hU hs (fun y _ ↦ dΨ0 y) dw3 k (h.dΨ0 k) hw3
      (h.Ψ0.trade hs hρ hsρ) hdw3 (p := 3) (q := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    refine (hh.partialDeriv_const_mul k (c / 2)).mono hs (by norm_num) le_rfl ?_
    rw [abs_of_pos (by positivity)]
    calc c / 2 * (2 * (CΨ * M) * 108 + 2 * (ρ * (CΨ * M)) * (5832 * c)) =
          108 * (c * CΨ * M) + 5832 * c * (CΨ * M * (ρ * c)) := by ring
      _ ≤ 108 * (c * CΨ * M) + 5832 * c * (CΨ * M * (1 / 256)) := by gcongr
      _ ≤ 10000 * Λ * c * M := by
          nlinarith only [mul_le_mul_of_nonneg_left hCΛ hcM, mul_nonneg hcM hΛ0,
            mul_nonneg hcM h.hCΨ]
  have hag : |a| * (ρ * c) ≤ 66 * M * (1 / 256) := mul_le_mul h.ha hρc (by positivity)
    (by positivity)
  have g2 : IsPowerBoundOn (quadrantDisc ρ) (∂[k] P2) 2 1 (10000 * Λ * c * M) := by
    have hh := IsPowerBoundOn.partialDeriv_mul hUo hU hs
      (fun y _ ↦ (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 0).differentiableAt) dg k
      (partialDeriv_coord_isPowerBoundOn k 0)
      (hg.trade hs hρ hsρ) hx0 ((hdg k).trade hs hρ hsρ) (p := 2) (q := 1) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    refine (hh.partialDeriv_const_mul k a).mono hs le_rfl le_rfl ?_
    calc |a| * (2 * 1 * (ρ * (640 * c ^ 2)) + 2 * 1 * (ρ * (5832 * c ^ 2))) =
          12944 * c * (|a| * (ρ * c)) := by ring
      _ ≤ 12944 * c * (66 * M * (1 / 256)) :=
          mul_le_mul_of_nonneg_left hag (by positivity)
      _ ≤ 10000 * Λ * c * M := by
          nlinarith only [mul_le_mul_of_nonneg_left hΛ1 hcM, hcM]
  have hk : |k₂| * Kκ ≤ 50 * c * M * Λ := mul_le_mul h.hk hKΛ h.hKκ (by positivity)
  have g3 : IsPowerBoundOn (quadrantDisc ρ) (∂[k] P3) 2 1 (10000 * Λ * c * M) := by
    have hh := IsPowerBoundOn.partialDeriv_mul hUo hU hs (fun y _ ↦ dκ 1 y) dw k (h.κ2 1 k) hw
      (h.κ1 1) hdw (p := 2) (q := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (hh.partialDeriv_const_mul k (-k₂)).mono hs le_rfl (by norm_num) ?_
    rw [abs_neg]
    calc |k₂| * (2 * Kκ * 3 + 2 * Kκ * (54 * c)) = |k₂| * Kκ * (6 + 108 * c) := by ring
      _ ≤ 50 * c * M * Λ * 7 :=
          mul_le_mul hk (by linarith only [hc1]) (by positivity) (by positivity)
      _ ≤ 10000 * Λ * c * M := by linarith only [mul_nonneg hcM hΛ0]
  have g4 : IsPowerBoundOn (quadrantDisc ρ) (∂[k] P4) 2 1 (10000 * Λ * c * M) := by
    have hh := IsPowerBoundOn.partialDeriv_mul hUo hU hs (fun y _ ↦ dκ' y) dw3 k (h.κ1 k) hw3
      h.κ0 hdw3 (p := 3) (q := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (hh.partialDeriv_const_mul k (c / 2 * k₂)).mono hs (by norm_num) (by norm_num) ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < c / 2)]
    have hck : c / 2 * |k₂| ≤ 1 / 512 * (50 * c * M) := by
      nlinarith only [abs_nonneg k₂, h.hk, hc1, hc, hcM]
    have hck' : c / 2 * |k₂| * Kκ ≤ 1 / 512 * (50 * c * M) * Λ :=
      mul_le_mul hck hKΛ h.hKκ (by positivity)
    calc c / 2 * |k₂| * (2 * Kκ * 108 + 2 * Kκ * (5832 * c)) =
          c / 2 * |k₂| * Kκ * (216 + 11664 * c) := by ring
      _ ≤ 1 / 512 * (50 * c * M) * Λ * 262 :=
          mul_le_mul hck' (by linarith only [hc1]) (by positivity) (by positivity)
      _ ≤ 10000 * Λ * c * M := by linarith only [mul_nonneg hcM hΛ0]
  have g12 := IsPowerBoundOn.partialDeriv_add hUo hU dP1 dP2 k g1 g2
  have g123 := IsPowerBoundOn.partialDeriv_add hUo hU dP12 dP3 k g12 g3
  exact (IsPowerBoundOn.partialDeriv_add hUo hU dP123 dP4 k g123 g4).mono hs le_rfl le_rfl
    (by linarith only)

private theorem rest_one_partialDeriv_isPowerBoundOn (h : Factors c M ρ CΨ Kκ a k₂ φ)
    (k : Fin 2) :
    IsPowerBoundOn (quadrantDisc ρ) (∂[k] (restOne c a k₂)) 1 1
      (20000 * ((1 + CΨ) * (1 + Kκ)) * c * M) := by
  obtain ⟨hc1, hρc, hcM, hΛ1, hCΛ, hKΛ⟩ := h.facts
  have hc := h.hc; have hρ := h.hρ; have hcρ := h.hcρ; have hM := h.hM
  set Λ := (1 + CΨ) * (1 + Kκ) with hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have hU := quadrantDisc_subset_factorDomain hc hcρ
  have hUo := isOpen_factorDomain c
  obtain ⟨hw, -, -, -⟩ := isPowerBoundOn_inverseFactor_pow hc hρ hcρ
  have he := isPowerBoundOn_inverseFactor_sub_one hc hcρ
  have hdw := (isPowerBoundOn_partialDeriv_inverseFactor hc hρ hcρ k).1
  have hx1 := isPowerBoundOn_coord (quadrantDisc ρ) 1
  have dw : ∀ y ∈ factorDomain c, DifferentiableAt ℝ (inverseFactor c) y := fun y hy ↦
    differentiableAt_inverseFactor_of_mem hy
  have de : ∀ y ∈ factorDomain c, DifferentiableAt ℝ (fun y ↦ inverseFactor c y - 1) y :=
    fun y hy ↦ (dw y hy).sub_const 1
  have dκ : ∀ j : Fin 2, Differentiable ℝ (∂[j] correctionProfile) := fun j ↦
    ((contDiff_correctionProfile 3).partialDeriv j (k := 2)).differentiable two_ne_zero
  have hde := isPowerBoundOn_partialDeriv_inverseFactor_sub_one hc hρ hcρ k
  set Q1 : ℝ^2 → ℝ := fun y ↦ a * (y 1 * (inverseFactor c y - 1)) with hQ1
  set Q2 : ℝ^2 → ℝ := fun y ↦ k₂ * ((∂[0] correctionProfile) y * inverseFactor c y) with hQ2
  have dQ1 : ∀ y ∈ factorDomain c, DifferentiableAt ℝ Q1 y := fun y hy ↦
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1).differentiableAt.fun_mul (de y hy)).const_mul _
  have dQ2 : ∀ y ∈ factorDomain c, DifferentiableAt ℝ Q2 y := fun y hy ↦
    ((dκ 0 y).fun_mul (dw y hy)).const_mul _
  have g1 : IsPowerBoundOn (quadrantDisc ρ) (∂[k] Q1) 1 1 (10000 * Λ * c * M) := by
    have hh := IsPowerBoundOn.partialDeriv_mul hUo hU hs
      (fun y _ ↦ (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1).differentiableAt) de k
      (partialDeriv_coord_isPowerBoundOn k 1) he
      hx1 hde (p := 1) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (hh.partialDeriv_const_mul k a).mono hs le_rfl le_rfl ?_
    calc |a| * (2 * 1 * (8 * c) + 2 * 1 * (54 * c)) = 124 * c * |a| := by ring
      _ ≤ 124 * c * (66 * M) := mul_le_mul_of_nonneg_left h.ha (by positivity)
      _ ≤ 10000 * Λ * c * M := by nlinarith only [mul_le_mul_of_nonneg_left hΛ1 hcM, hcM]
  have hk : |k₂| * Kκ ≤ 50 * c * M * Λ := mul_le_mul h.hk hKΛ h.hKκ (by positivity)
  have g2 : IsPowerBoundOn (quadrantDisc ρ) (∂[k] Q2) 1 1 (10000 * Λ * c * M) := by
    have hh := IsPowerBoundOn.partialDeriv_mul hUo hU hs (fun y _ ↦ dκ 0 y) dw k (h.κ2 0 k) hw
      (h.κ1 0) hdw (p := 2) (q := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (hh.partialDeriv_const_mul k k₂).mono hs (by norm_num) (by norm_num) ?_
    calc |k₂| * (2 * Kκ * 3 + 2 * Kκ * (54 * c)) = |k₂| * Kκ * (6 + 108 * c) := by ring
      _ ≤ 50 * c * M * Λ * 7 :=
          mul_le_mul hk (by linarith only [hc1]) (by positivity) (by positivity)
      _ ≤ 10000 * Λ * c * M := by linarith only [mul_nonneg hcM hΛ0]
  exact (IsPowerBoundOn.partialDeriv_add hUo hU dQ1 dQ2 k g1 g2).mono hs le_rfl le_rfl
    (by linarith only)

end Rest

/-- **The velocity remainder without its Hessian part**, Part I (6.46), (6.49): for an `X₁` main
source with `‖Ω‖_{X₁} ≤ M`, `a = Ψ_xy(0)` (`mixedCoefficient Ω`) and `C_l ρ ≤ 1/256`, `ρ ≥ 1`,
`u_R = -(Ψ_y - a x₀)(w - 1) + B₀` and `v_R = (Ψ_x - a x₁)(w - 1) + B₁` with `B₀`, `B₁`
differentiable on `factorDomain C_l`, and on `quadrantDisc ρ` the exponents `(3, 2)` of `B₀`,
`(2, 2)` of `B₁`, `(2, 1)` of `∂ₖB₀` and `(1, 1)` of `∂ₖB₁`, with the constant `K C_l M`.

It matters because the gradient of the remainder then contains the Hessian of `Ψ` only in the
two products with `w - 1`, and everything else is bounded through first derivatives of `Ψ`.
Proof: `B₀` and `B₁` are explicit sums of products of `Ψ - a x₀x₁`, the cancellation factor, the
profile `κ` with its derivatives and powers of `w`; each product is bounded by the product rule
for two-scale power bounds, and the two identities are algebra. -/
theorem exists_velocityRemainder_decomposition : ∃ K : ℝ, 0 ≤ K ∧
    ∀ ⦃c S M ρ : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ →
      IsSource (mainSource c ω φ) M → 1 ≤ ρ → c * ρ ≤ 1 / 256 →
      ∃ B₀ B₁ : ℝ^2 → ℝ,
        (∀ x, velocityRemainder c φ x 0 = -(((∂[1] (mainStream c φ)) x -
          IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * x 0) *
            (inverseFactor c x - 1)) + B₀ x) ∧
        (∀ x, velocityRemainder c φ x 1 = ((∂[0] (mainStream c φ)) x -
          IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * x 1) *
            (inverseFactor c x - 1) + B₁ x) ∧
        (∀ y ∈ factorDomain c, DifferentiableAt ℝ B₀ y ∧ DifferentiableAt ℝ B₁ y) ∧
        IsPowerBoundOn (quadrantDisc ρ) B₀ 3 2 (K * c * M) ∧
        IsPowerBoundOn (quadrantDisc ρ) B₁ 2 2 (K * c * M) ∧
        (∀ k : Fin 2, IsPowerBoundOn (quadrantDisc ρ) (∂[k] B₀) 2 1 (K * c * M)) ∧
        ∀ k : Fin 2, IsPowerBoundOn (quadrantDisc ρ) (∂[k] B₁) 1 1 (K * c * M) := by
  obtain ⟨CΨ, Kκ, hCΨ, hKκ, hF⟩ := exists_factors
  refine ⟨40000 * ((1 + CΨ) * (1 + Kκ)), by positivity, fun c S M ρ ω φ hS hΩ hρ hcρ ↦ ?_⟩
  have h := hF hS hΩ hρ hcρ
  set a := IncompressibleFlow.mixedCoefficient (mainSource c ω φ) with hadef
  set k₂ := -(3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0) with hk₂def
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  obtain ⟨-, -, hcM, hΛ1, -, -⟩ := h.facts
  have hΛ0 : 0 ≤ (1 + CΨ) * (1 + Kκ) := by linarith
  have hsc : streamCorrection c φ = fun y ↦ k₂ * correctionProfile y := rfl
  have hdsc : ∀ j : Fin 2, ∂[j] (streamCorrection c φ) =
      fun y ↦ k₂ * (∂[j] correctionProfile) y := fun j ↦ by
    rw [hsc]; funext y
    exact partialDeriv_const_smul (f := correctionProfile) k₂
  refine ⟨restZero c a k₂ φ, restOne c a k₂, fun x ↦ ?_, fun x ↦ ?_,
    fun y hy ↦ rest_differentiableAt h hy, (rest_zero_isPowerBoundOn h).mono hs le_rfl le_rfl
      (le_of_eq (by ring)),
    (rest_one_isPowerBoundOn h).mono hs le_rfl le_rfl
      (by nlinarith only [mul_nonneg hcM hΛ0]),
    fun k ↦ (rest_zero_partialDeriv_isPowerBoundOn h k).mono hs le_rfl le_rfl
      (le_of_eq (by ring)),
    fun k ↦ (rest_one_partialDeriv_isPowerBoundOn h k).mono hs le_rfl le_rfl
      (by nlinarith only [mul_nonneg hcM hΛ0])⟩
  · rw [show velocityRemainder c φ x 0 = -(∂[1] (mainStream c φ)) x * (inverseFactor c x - 1) +
      c / 2 * mainStream c φ x * inverseFactor c x ^ 3 -
      (∂[1] (streamCorrection c φ)) x * inverseFactor c x +
      c / 2 * streamCorrection c φ x * inverseFactor c x ^ 3 from rfl, hdsc, hsc]
    simp only [restZero]
    ring
  · rw [show velocityRemainder c φ x 1 = (inverseFactor c x - 1) * (∂[0] (mainStream c φ)) x +
      (∂[0] (streamCorrection c φ)) x * inverseFactor c x from rfl, hdsc]
    simp only [restOne]
    ring

/-- **Part I, Remark 6.10, as two-scale bounds**: on `quadrantDisc ρ`, `C_l ρ ≤ 1/256`, `ρ ≥ 1`,
the velocity remainder `u_R` has the exponents `(3, 2)` and `v_R` the exponents `(2, 2)`, with
the constant `K C_l M`. So the remainder vanishes to third and second order at the origin and
carries the small factor `C_l`. Proof: the decomposition
`exists_velocityRemainder_decomposition`, with the products `(Ψ_y - a x₀)(w - 1)` and
`(Ψ_x - a x₁)(w - 1)` of exponents `(4, 2)` bounded by the product rule. -/
theorem exists_isPowerBoundOn_velocityRemainder : ∃ K : ℝ, 0 ≤ K ∧
    ∀ ⦃c S M ρ : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ →
      IsSource (mainSource c ω φ) M → 1 ≤ ρ → c * ρ ≤ 1 / 256 →
        IsPowerBoundOn (quadrantDisc ρ) (fun x ↦ velocityRemainder c φ x 0) 3 2 (K * c * M) ∧
        IsPowerBoundOn (quadrantDisc ρ) (fun x ↦ velocityRemainder c φ x 1) 2 2 (K * c * M) := by
  obtain ⟨K, hK, hD⟩ := exists_velocityRemainder_decomposition
  obtain ⟨CΨ, Kκ, hCΨ, hKκ, hF⟩ := exists_factors
  refine ⟨16 * CΨ + K, by positivity, fun c S M ρ ω φ hS hΩ hρ hcρ ↦ ?_⟩
  obtain ⟨B₀, B₁, e0, e1, -, hB₀, hB₁, -, -⟩ := hD hS hΩ hρ hcρ
  have h := hF hS hΩ hρ hcρ
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have he := isPowerBoundOn_inverseFactor_sub_one h.hc hcρ
  have hcM : 0 ≤ c * M := mul_nonneg h.hc.le h.hM
  refine ⟨((h.A0.mul he hs).neg.mono hs (by norm_num : (3 : ℝ) ≤ 3 + 1)
      (by norm_num : (1 + 1 : ℝ) ≤ 2) le_rfl).add hB₀ |>.of_eq (fun x ↦ (e0 x).symm) rfl rfl
      rfl |>.mono hs le_rfl le_rfl (le_of_eq (by ring)),
    ((h.A1.mul he hs).mono hs (by norm_num : (2 : ℝ) ≤ 3 + 1)
      (by norm_num : (1 + 1 : ℝ) ≤ 2) le_rfl).add hB₁ |>.of_eq (fun x ↦ (e1 x).symm) rfl rfl
      rfl |>.mono hs le_rfl le_rfl (le_of_eq (by ring))⟩

end Euler.BoundaryBlowup
