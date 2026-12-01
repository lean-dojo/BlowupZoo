/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.NonlinearSupBounds
public import BoussinesqBlowup.Boundary.Analysis.HolderGapRate
public import PDE.Spaces.Holder.ProductDifference
public import PDE.Analysis.Calculus.PiecewiseQuotients
import BoussinesqBlowup.Boundary.Analysis.HolderGap

/-!
# Two-point bounds of the nonlinear terms

## Motivation

How are the differences at two points of the nonlinear terms of the modified system bounded by
the energy, as the weighted Hölder seminorms of `E₄` need? This module proves the pointwise
inequalities behind the bound (D.14) of the nonlinear Hölder forcing (step 4 of the outline, the
bootstrap; question `bb-steps`).

## The idea

The weighted Hölder estimates of the nonlinear terms, Part I, Section 5.9.3, Appendix D.1 (D.14)
and Supplementary material I, Sections 8.2 and 8.5. With `J = W₁ᵢ ψᵢ`, `h = x - z` and the
Hölder couplings `μ_{h,i} = holderScale i`, the energy gives `μ_{h,i} gᵢ(h) |δJ| ≤ E` and
`|J(z)| ≤ (ψᵢ/φᵢ)(z) E`. The mechanism is the product rule for differences: `δ(f J)` is
`f(x) δJ + δf J(z)`, the first term is bounded by the Hölder part of the energy and the second
by the weighted sup norm. Every bound below is a bound of the actual difference at the two
points. Where the paper bounds a difference `δf` by the rectangular path estimate `δ_□(f, h)` or
by the endpoint values (Part I (5.41)-(5.42)), the statements here take any bound of
`|f(x) - f(z)|` as a hypothesis, so the smaller of the two estimates can be used.

The terms are treated in the order of (D.14): the transport `T_{d,N}(ψᵢ) J` of the weight, split
as `T_{d,N}(ψ) = U_x(0) (x ∂ₓψ - y ∂ᵧψ)/ψ + T(U_A, ψ) + T(U_FM, ψ)` for
`U = U_A + U_x(0)(x, -y) + U_FM` (Part I (5.112), before (5.113)); the stretching `N_{W₁}`; the
finite-rank nonlinearity `B_op(V, Ŵ₂) ψᵢ`, written as a sum of four products of a velocity
factor and a state factor; and the change of the gap rate by the perturbative velocity. For the
radial weights `|xⱼ ∂ⱼψᵢ/ψᵢ| ≤ Kᵢ xⱼ²/|x|²` with `K = (2, 5/2, 5/2)` the largest exponent
(Supplementary material I, Section 8.4.1).

A remark on the paper. Part I, Appendix D.1, after (D.15), states
`T_wg(U, ψᵢ) ≤ |T_{c_ω}| + |T_{uA}| + |T_{uR}|`. This inequality fails: for the pure strain
`U = c (x, -y)` and `x₁ = x₂`, `T_{c_ω} = 0` and `T_{uA} = T_{uR} = 0` while `T_wg(U, ψᵢ) > 0` for
the radial weights. The split `weightRate_eq_add` bounds `|T_{d,N}(ψᵢ)|` itself by the three
terms, which is what the estimates use.

## Main results

* `mul_abs_mul_sub_mul_le` (Supplementary material I (8.17)):
  `μ_j g_j |δ(f J)| ≤ (μ_j g_j/(μ_i g_i)) |f(x)| E + μ_j g_j |δf| (ψᵢ/φᵢ)(z) E` (all real numbers
  with the two hypotheses).
* `holderScale_mul_holderGap_mul_abs_sub_le`: the Hölder components of `E₄` at a pair of distinct
  points of the quadrant (all states with `E₄ ≤ E`).
* `weightRate_eq_add`: the split of `T_{d,N}(ψ)` into `T_{c_ω}`, `T_{uA}` and `T_{uR}` (all
  velocity fields with `U = V + c (x, -y) + F` at the point).
* `holderScale_mul_abs_weightTransport_sub_le`: the bound `𝒩𝒯ᵢ` of (D.14b) for `T_{d,N}(ψᵢ) J`,
  with the near-origin form of Supplementary material I (8.29) through any bound of
  `min(|J(x)|, |J(z)|)` (all real numbers with the hypotheses).
* `stretchHolderBound` (definition) and `mul_abs_stretchTerm_sub_le`: `N_{W₁,i,hol}` of (D.14c)
  (all velocity fields and states with the Hölder energies of the pair).
* `velocityFactor`, `stateFactor` (definitions) and `velocityTerm_zero_mul_eq_sum`: the products
  of (D.14d)-(D.14e) for `B_op(V, Ŵ₂) ψᵢ` with any velocity field `V`, such as `U_A` and `U_FM`
  (all points where the two weights do not vanish).
* `abs_jetCorrectedVelocityTerm_mul_sub_le`: the difference of the weighted finite-rank
  nonlinearity splits into the part with `Ũ` and the part with `U_x(0) Ŵ_{2,M}` (all velocity
  fields and states).
* `holderGapRateModulus_le_of_abs_le`: the gap-rate change by `U` is controlled by bounds of
  `|U(x) - U(z)|`, the nonlinear part of `d_{gᵢ,U}` (all increments).
* `holderWeightExponentBound` (definition) and `abs_mul_partialDeriv_holderWeight_div_le`:
  `|xⱼ ∂ⱼψᵢ/ψᵢ| ≤ Kᵢ xⱼ²/|x|²` on the open quadrant (family: the three Hölder weights).

## Relations

`strainFreePart`, `weightRate`, `jetCorrectedVelocityTerm`, `strainFlowTerm` and the two
splittings are from `Stability/NonlinearDecomposition.lean`, `stretchTerm` from
`Stability/WeightedForcing.lean`, and the components of the energy from
`Analysis/EnergyBootstrap.lean`. The product rules for differences are
`HolderSpace.abs_mul_sub_mul_le_add` and `HolderSpace.abs_mul_sub_mul_le_max_add_min` of PDEAtlas,
and the bound of the radial weights is `PDE.Analysis.abs_mul_partialDeriv_div_radialSum_le` of
PDEAtlas.

`Stability/NonlinearTables.lean` applies the bounds of the transport, of the stretching and of
the finite-rank nonlinearity to a state of the bootstrap and compares them with the tables.
`Stability/NonlinearHolderForcing.lean` uses `holderGapRateModulus_le_of_abs_le` and the bound of
the Hölder weights. For 3D Euler, `EulerBlowup/Boundary/Stability/FarXiForcing.lean` uses
`weightRate_eq_add`, `mul_abs_stretchTerm_sub_le` and `holderGapRateModulus_le_of_abs_le`.

## What stays open

The bounds of the differences `|f(x) - f(z)|` of the velocity quantities and of the factors of
the finite-rank part are hypotheses of the statements here; `Stability/NonlinearTables.lean`
takes them from the tables of the budgets. The sums of four products of (D.14e) are not bounded
in this module.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 5.9.3, (D.14), (D.15), and
  its Supplementary material I, Sections 8.2, 8.5.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE HolderSpace
open PDE (partialDerivWithin)
open scoped ENNReal

set_option linter.missingDocs true

/-! ### The local product estimate (8.17) -/

/-- **Supplementary material I (8.17)**: if `B |G₁ - G₂| ≤ E` (the Hölder energy with
`B = μ_{h,i} gᵢ(h)`) and `|G₂| ≤ R` (with `R = (ψᵢ/φᵢ)(z) E`), then for `A ≥ 0`
(`A = μ_{h,j} g_j(h)`), `A |f₁ G₁ - f₂ G₂| ≤ (A/B) |f₁| E + A |f₁ - f₂| R`. Every two-point
bound of a product of a coefficient with a component of `W₁` is an instance of it. Proof:
`f₁ G₁ - f₂ G₂ = f₁ (G₁ - G₂) + (f₁ - f₂) G₂` and the two hypotheses. -/
theorem mul_abs_mul_sub_mul_le {A B E R f₁ f₂ G₁ G₂ : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hG : B * |G₁ - G₂| ≤ E) (hR : |G₂| ≤ R) :
    A * |f₁ * G₁ - f₂ * G₂| ≤ A / B * |f₁| * E + A * |f₁ - f₂| * R := by
  have h := abs_mul_sub_mul_le_add f₁ f₂ G₁ G₂
  have h1 : A * (|f₁| * |G₁ - G₂|) ≤ A / B * |f₁| * E := by
    have : A * (|f₁| * |G₁ - G₂|) = A / B * |f₁| * (B * |G₁ - G₂|) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hG (mul_nonneg (div_nonneg hA hB.le) (abs_nonneg _))
  have h2 : A * (|f₁ - f₂| * |G₂|) ≤ A * |f₁ - f₂| * R := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hR (mul_nonneg hA (abs_nonneg _))
  calc A * |f₁ * G₁ - f₂ * G₂| ≤ A * (|f₁ - f₂| * |G₂| + |f₁| * |G₁ - G₂|) :=
        mul_le_mul_of_nonneg_left h hA
    _ ≤ _ := by rw [mul_add]; linarith

/-- The Hölder components of `E₄` at a pair of distinct points of the quadrant:
`μ_{h,i} gᵢ(x - z) |W₁ᵢ ψᵢ(x) - W₁ᵢ ψᵢ(z)| ≤ E`. -/
theorem holderScale_mul_holderGap_mul_abs_sub_le {W₁ W : PerturbationState} {E : ℝ}
    (hE0 : 0 ≤ E) (hE : energy₄ W₁ W ≤ ENNReal.ofReal E) (i : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x ≠ z) :
    holderScale i * holderGap i (x - z) *
      |W₁.component i x * holderWeight i x - W₁.component i z * holderWeight i z| ≤ E := by
  have h := EnergyComponent.scale_mul_abs_value_le hE0 hE (.holder i) (p := (x, z))
    ⟨hx, hz, hxz⟩
  have hg : 0 ≤ holderGap i (x - z) :=
    anisotropicWeight_nonneg (fun j ↦ holderGapCoeff_pos i j) _
  simp only [EnergyComponent.scale, EnergyComponent.value, abs_mul, abs_of_nonneg hg] at h
  linarith [h]

/-! ### The transport of the weight -/

/-- **The split of `T_{d,N}(ψ)`** before Part I (5.113): for `U = V + c (x, -y) + F` in the first
two components, `T_{d,N}(ψ) = c (x ∂ₓψ - y ∂ᵧψ)/ψ + T(V, ψ) + T(F, ψ)`, the parts `T_{c_ω}`,
`T_{uA}` and `T_{uR}` with `V = U_A` and `F = U_FM`. -/
theorem weightRate_eq_add {U V F : VelocityComponent → ℝ^2 → ℝ} {c : ℝ} {ψ : ℝ^2 → ℝ}
    {x : ℝ^2} (hu : U .u x = V .u x + c * x 0 + F .u x)
    (hv : U .v x = V .v x - c * x 1 + F .v x) :
    weightRate U ψ x =
      c * (x 0 * partialDerivWithin 0 ψ {y | 0 ≤ y 1} x -
          x 1 * partialDerivWithin 1 ψ {y | 0 ≤ y 1} x) / ψ x +
        weightRate V ψ x + weightRate F ψ x := by
  simp only [weightRate, transportTerm, hu, hv]
  ring

/-- **The bound `𝒩𝒯ᵢ` of Part I (D.14b)** for `T J` with `T = T_c + T_A` (`T_c = T_{c_ω}`,
`T_A = T_{uA} + T_{uR}`) at two points: if `B |J(x) - J(z)| ≤ E`, `|J(z)| ≤ R` and
`min(|J(x)|, |J(z)|) ≤ R'`, then
`B |T(x)J(x) - T(z)J(z)| ≤ (|T_A(x)| + max(|T_c(x)|, |T_c(z)|)) E + B |δT_A| R + B |δT_c| R'`.
With `R' = min(|x|, |z|)^{1/2} max_p ψᵢ(p)/(φᵢ(p)|p|^{1/2}) E` this is the near-origin estimate of
Supplementary material I (8.29), with `R' = max_p (ψᵢ/φᵢ)(p) E` the plain one. Proof: the product
rule for differences for `T_A J`, and for `T_c J` the form with the larger coefficient and the
smaller value of `J`. -/
theorem holderScale_mul_abs_weightTransport_sub_le {B E R R' Tcx Tcz Tax Taz Jx Jz : ℝ}
    (hB : 0 < B) (hJ : B * |Jx - Jz| ≤ E) (hR : |Jz| ≤ R) (hR' : min |Jx| |Jz| ≤ R') :
    B * |(Tcx + Tax) * Jx - (Tcz + Taz) * Jz| ≤
      (|Tax| + max |Tcx| |Tcz|) * E + B * |Tax - Taz| * R + B * |Tcx - Tcz| * R' := by
  have hA := mul_abs_mul_sub_mul_le (f₁ := Tax) (f₂ := Taz) hB.le hB hJ hR
  rw [div_self hB.ne', one_mul] at hA
  have hc := abs_mul_sub_mul_le_max_add_min Tcx Tcz Jx Jz
  have hc' : B * |Tcx * Jx - Tcz * Jz| ≤ max |Tcx| |Tcz| * E + B * |Tcx - Tcz| * R' := by
    calc B * |Tcx * Jx - Tcz * Jz| ≤
          B * (max |Tcx| |Tcz| * |Jx - Jz| + |Tcx - Tcz| * min |Jx| |Jz|) :=
          mul_le_mul_of_nonneg_left hc hB.le
      _ = max |Tcx| |Tcz| * (B * |Jx - Jz|) + B * |Tcx - Tcz| * min |Jx| |Jz| := by ring
      _ ≤ max |Tcx| |Tcz| * E + B * |Tcx - Tcz| * R' := by
          gcongr
  have hsplit : (Tcx + Tax) * Jx - (Tcz + Taz) * Jz =
      (Tcx * Jx - Tcz * Jz) + (Tax * Jx - Taz * Jz) := by ring
  rw [hsplit]
  calc B * |(Tcx * Jx - Tcz * Jz) + (Tax * Jx - Taz * Jz)| ≤
        B * |Tcx * Jx - Tcz * Jz| + B * |Tax * Jx - Taz * Jz| := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hB.le
    _ ≤ _ := by linarith

/-! ### The nonlinearity of the energy component -/

/-- `g₂ = g₃`: the gap weights of `η` and `ξ` coincide (Part I (C.1b)). -/
theorem holderGap_one_eq_two : holderGap 1 = holderGap 2 := by
  funext h
  simp [holderGap, holderGapCoeff]

/-- The local estimate (8.17) for a combination `a₁ G₁ + a₂ G₂` of two Hölder components:
`A |δ(a₁ G₁ + a₂ G₂)| ≤ (A/B₁) |a₁(x)| E + A |δa₁| R₁ + (A/B₂) |a₂(x)| E + A |δa₂| R₂`. -/
theorem mul_abs_add_mul_sub_le {A B₁ B₂ E R₁ R₂ a₁ a₁' a₂ a₂' G₁ G₁' G₂ G₂' : ℝ} (hA : 0 ≤ A)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (h₁ : B₁ * |G₁ - G₁'| ≤ E) (h₂ : B₂ * |G₂ - G₂'| ≤ E)
    (hR₁ : |G₁'| ≤ R₁) (hR₂ : |G₂'| ≤ R₂) :
    A * |(a₁ * G₁ + a₂ * G₂) - (a₁' * G₁' + a₂' * G₂')| ≤
      A / B₁ * |a₁| * E + A * |a₁ - a₁'| * R₁ + (A / B₂ * |a₂| * E + A * |a₂ - a₂'| * R₂) := by
  have e₁ := mul_abs_mul_sub_mul_le (f₁ := a₁) (f₂ := a₁') hA hB₁ h₁ hR₁
  have e₂ := mul_abs_mul_sub_mul_le (f₁ := a₂) (f₂ := a₂') hA hB₂ h₂ hR₂
  have hs : (a₁ * G₁ + a₂ * G₂) - (a₁' * G₁' + a₂' * G₂') =
      (a₁ * G₁ - a₁' * G₁') + (a₂ * G₂ - a₂' * G₂') := by ring
  rw [hs]
  calc A * |(a₁ * G₁ - a₁' * G₁') + (a₂ * G₂ - a₂' * G₂')| ≤
        A * |a₁ * G₁ - a₁' * G₁'| + A * |a₂ * G₂ - a₂' * G₂'| := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hA
    _ ≤ _ := add_le_add e₁ e₂

/-- The bound `N_{W₁,i,hol}` of Part I (D.14c) at a pair `(x, z)`, with `Bⱼ = μ_{h,j} gⱼ(x - z)`,
`Rⱼ` bounds of `|W₁ⱼ ψⱼ(z)|` and `U_x(0) = c`:
`(|c| E, |c - Ũ_x(x)| E + B₂ |δŨ_x| R₂ + (B₂/B₃) |Ṽ_x(x)| E + B₂ |δṼ_x| R₃,
|3c + Ũ_x(x)| E + B₃ |δŨ_x| R₃ + (B₃/B₂) |Ũ_y(x)| E + B₃ |δŨ_y| R₂)` (indices from zero in
Lean). Splitting `|c - Ũ_x(x)| ≤ |c| + |Ũ_x(x)|` gives the printed form; `B₂/B₃ = μ₁/μ₂` since
`g₂ = g₃`. -/
def stretchHolderBound (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ) (x z : ℝ^2)
    (B R : Fin 3 → ℝ) (E : ℝ) : Fin 3 → ℝ :=
  ![|c| * E,
    |c - strainFreePart U c .ux x| * E +
        B 1 * |strainFreePart U c .ux x - strainFreePart U c .ux z| * R 1 +
      (B 1 / B 2 * |strainFreePart U c .vx x| * E +
        B 1 * |strainFreePart U c .vx x - strainFreePart U c .vx z| * R 2),
    |3 * c + strainFreePart U c .ux x| * E +
        B 2 * |strainFreePart U c .ux x - strainFreePart U c .ux z| * R 2 +
      (B 2 / B 1 * |strainFreePart U c .uy x| * E +
        B 2 * |strainFreePart U c .uy x - strainFreePart U c .uy z| * R 1)]

/-- **Part I (D.14c)**: the Hölder bound of `N_{W₁,i} ψᵢ`. With `Bⱼ = μ_{h,j} gⱼ(x - z) > 0`, the
Hölder energies `Bⱼ |δ(W₁ⱼ ψⱼ)| ≤ E` and `|W₁ⱼ ψⱼ(z)| ≤ Rⱼ`,
`Bᵢ |N_{W₁,i} ψᵢ(x) - N_{W₁,i} ψᵢ(z)| ≤ stretchHolderBound U c x z B R E i`. This is the
stretching piece of the nonlinear Hölder forcing. Proof: by (5.107) each component of `N_{W₁}`
is a combination of at most two components of `W₁` with coefficients in `c` and `Ũ`
(`stretchTerm_eq_strainFreePart`); `mul_abs_add_mul_sub_le` bounds its difference, with
`ψ₂ = ψ₃`. -/
theorem mul_abs_stretchTerm_sub_le (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ)
    (W₁ : PerturbationState) {x z : ℝ^2} {B R : Fin 3 → ℝ} {E : ℝ} (hB : ∀ j, 0 < B j)
    (hJ : ∀ j, B j * |W₁.component j x * holderWeight j x - W₁.component j z * holderWeight j z| ≤
      E)
    (hR : ∀ j, |W₁.component j z * holderWeight j z| ≤ R j) (i : Fin 3) :
    B i * |(stretchTerm U c W₁).component i x * holderWeight i x -
        (stretchTerm U c W₁).component i z * holderWeight i z| ≤
      stretchHolderBound U c x z B R E i := by
  have h12 := holderWeight_one_eq_two
  fin_cases i
  · change B 0 * |c * W₁.omega x * holderWeight 0 x - c * W₁.omega z * holderWeight 0 z| ≤
      |c| * E
    have h := hJ 0
    change B 0 * |W₁.omega x * holderWeight 0 x - W₁.omega z * holderWeight 0 z| ≤ E at h
    have hs : c * W₁.omega x * holderWeight 0 x - c * W₁.omega z * holderWeight 0 z =
        c * (W₁.omega x * holderWeight 0 x - W₁.omega z * holderWeight 0 z) := by ring
    rw [hs, abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg c)
  · change B 1 * |(stretchTerm U c W₁).component 1 x * holderWeight 1 x -
        (stretchTerm U c W₁).component 1 z * holderWeight 1 z| ≤
      stretchHolderBound U c x z B R E 1
    have key := mul_abs_add_mul_sub_le (A := B 1)
      (a₁ := c - strainFreePart U c .ux x) (a₁' := c - strainFreePart U c .ux z)
      (a₂ := -strainFreePart U c .vx x) (a₂' := -strainFreePart U c .vx z)
      (hB 1).le (hB 1) (hB 2) (hJ 1) (hJ 2) (hR 1) (hR 2)
    have e : ∀ y, (stretchTerm U c W₁).component 1 y * holderWeight 1 y =
        (c - strainFreePart U c .ux y) * (W₁.component 1 y * holderWeight 1 y) +
          -strainFreePart U c .vx y * (W₁.component 2 y * holderWeight 2 y) := fun y ↦ by
      rw [stretchTerm_eq_strainFreePart]
      change (c * W₁.eta y - strainFreePart U c .ux y * W₁.eta y -
        strainFreePart U c .vx y * W₁.xi y) * holderWeight 1 y = _
      rw [← h12]
      simp only [PerturbationState.component]
      simp
      ring
    rw [e x, e z]
    refine key.trans (le_of_eq ?_)
    have a1 : |c - strainFreePart U c .ux x - (c - strainFreePart U c .ux z)| =
        |strainFreePart U c .ux x - strainFreePart U c .ux z| := by
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
    have a2 : |-strainFreePart U c .vx x - -strainFreePart U c .vx z| =
        |strainFreePart U c .vx x - strainFreePart U c .vx z| := by
      rw [neg_sub_neg, abs_sub_comm]
    rw [div_self (hB 1).ne', one_mul, a1, a2, abs_neg]
    rfl
  · change B 2 * |(stretchTerm U c W₁).component 2 x * holderWeight 2 x -
        (stretchTerm U c W₁).component 2 z * holderWeight 2 z| ≤
      stretchHolderBound U c x z B R E 2
    have key := mul_abs_add_mul_sub_le (A := B 2)
      (a₁ := 3 * c + strainFreePart U c .ux x) (a₁' := 3 * c + strainFreePart U c .ux z)
      (a₂ := -strainFreePart U c .uy x) (a₂' := -strainFreePart U c .uy z)
      (hB 2).le (hB 2) (hB 1) (hJ 2) (hJ 1) (hR 2) (hR 1)
    have e : ∀ y, (stretchTerm U c W₁).component 2 y * holderWeight 2 y =
        (3 * c + strainFreePart U c .ux y) * (W₁.component 2 y * holderWeight 2 y) +
          -strainFreePart U c .uy y * (W₁.component 1 y * holderWeight 1 y) := fun y ↦ by
      rw [stretchTerm_eq_strainFreePart]
      change (3 * c * W₁.xi y - strainFreePart U c .uy y * W₁.eta y +
        strainFreePart U c .ux y * W₁.xi y) * holderWeight 2 y = _
      rw [← h12]
      simp only [PerturbationState.component]
      simp
      ring
    rw [e x, e z]
    refine key.trans (le_of_eq ?_)
    have a1 : |3 * c + strainFreePart U c .ux x - (3 * c + strainFreePart U c .ux z)| =
        |strainFreePart U c .ux x - strainFreePart U c .ux z| := by
      rw [add_sub_add_left_eq_sub]
    have a2 : |-strainFreePart U c .uy x - -strainFreePart U c .uy z| =
        |strainFreePart U c .uy x - strainFreePart U c .uy z| := by
      rw [neg_sub_neg, abs_sub_comm]
    rw [div_self (hB 2).ne', one_mul, a1, a2, abs_neg]
    rfl

/-! ### The finite-rank nonlinearity -/

/-- The velocity factors of `B_op(V, G)ᵢ ψᵢ` (strain `0`) in Part I (D.14e) and Supplementary
material I, Section 8.5.3: `V_u ψ_u`, `V_v ψ_u` against the transport, and the gradient
quantities times `ψ_g` against the stretching (`(0, V_{u_x}, V_{u_y})ᵢ ψ_g`,
`(0, V_{v_x}, V_{u_x})ᵢ ψ_g`); the weights `ψ_u`, `ψ_g = ψ₁` are those of the Hölder bounds of
`ψ_u U_A`, `ψ₁ (∇U)_A`. -/
def velocityFactor (V : VelocityComponent → ℝ^2 → ℝ) (ψu ψg : ℝ^2 → ℝ) (i : Fin 3) :
    Fin 4 → ℝ^2 → ℝ :=
  ![fun y ↦ V .u y * ψu y, fun y ↦ V .v y * ψu y,
    fun y ↦ ![0, V .ux y, V .uy y] i * ψg y, fun y ↦ ![0, V .vx y, V .ux y] i * ψg y]

/-- The state factors matching `velocityFactor`: `-ψ ∂ₓGᵢ/ψ_u`, `-ψ ∂ᵧGᵢ/ψ_u`, `-ψ G₂/ψ_g` and
`(0, -1, 1)ᵢ ψ G₃/ψ_g`, with the derivatives within the closed upper half-plane. -/
def stateFactor (G : PerturbationState) (ψ ψu ψg : ℝ^2 → ℝ) (i : Fin 3) : Fin 4 → ℝ^2 → ℝ :=
  ![fun y ↦ -(ψ y * partialDerivWithin 0 (G.component i) {x | 0 ≤ x 1} y / ψu y),
    fun y ↦ -(ψ y * partialDerivWithin 1 (G.component i) {x | 0 ≤ x 1} y / ψu y),
    fun y ↦ -(ψ y * G.eta y / ψg y), fun y ↦ ![0, -1, 1] i * (ψ y * G.xi y / ψg y)]

/-- **The products of (D.14e)**: where `ψ_u, ψ_g ≠ 0`,
`B_op(V, G)ᵢ ψ = ∑ₘ velocityFactor V ψ_u ψ_g i m · stateFactor G ψ ψ_u ψ_g i m` (strain `0`).
In this form each term is a weighted velocity quantity, bounded by the velocity estimates, times
a factor of the finite-rank part, bounded by its tables. Proof: the definition of `B_op` in each
component, with the weights `ψ_u`, `ψ_g` multiplied and divided. -/
theorem velocityTerm_zero_mul_eq_sum (V : VelocityComponent → ℝ^2 → ℝ) (G : PerturbationState)
    (ψ ψu ψg : ℝ^2 → ℝ) (i : Fin 3) {x : ℝ^2} (hu : ψu x ≠ 0) (hg : ψg x ≠ 0) :
    (velocityTerm V 0 G).component i x * ψ x =
      ∑ m, velocityFactor V ψu ψg i m x * stateFactor G ψ ψu ψg i m x := by
  rw [Fin.sum_univ_four]
  fin_cases i <;>
  · simp only [velocityFactor, stateFactor, PerturbationState.component, velocityTerm,
      transportTerm]
    simp
    field_simp
    ring

/-- The weighted finite-rank nonlinearity `N_{Ŵ₂,i} ψ = B_op(Ũ, Ŵ₂)ᵢ ψ + U_x(0) Ŵ_{2,i,M} ψ`
(Part I (5.109), (D.14d)): its difference at two points splits into the two parts. -/
theorem abs_jetCorrectedVelocityTerm_mul_sub_le (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ)
    (W₂ : PerturbationState) (ψ : ℝ^2 → ℝ) (i : Fin 3) (x z : ℝ^2) :
    |(jetCorrectedVelocityTerm U c W₂).component i x * ψ x -
        (jetCorrectedVelocityTerm U c W₂).component i z * ψ z| ≤
      |(velocityTerm (strainFreePart U c) 0 W₂).component i x * ψ x -
          (velocityTerm (strainFreePart U c) 0 W₂).component i z * ψ z| +
        |c| * |(strainFlowTerm W₂).component i x * ψ x -
          (strainFlowTerm W₂).component i z * ψ z| := by
  have hc : ∀ y, (jetCorrectedVelocityTerm U c W₂).component i y * ψ y =
      (velocityTerm (strainFreePart U c) 0 W₂).component i y * ψ y +
        c * ((strainFlowTerm W₂).component i y * ψ y) := fun y ↦ by
    rw [jetCorrectedVelocityTerm_eq_add_strainFlowTerm, PerturbationState.add_component,
      PerturbationState.smul_component]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hc x, hc z, ← abs_mul]
  calc _ = |((velocityTerm (strainFreePart U c) 0 W₂).component i x * ψ x -
          (velocityTerm (strainFreePart U c) 0 W₂).component i z * ψ z) +
        c * ((strainFlowTerm W₂).component i x * ψ x -
          (strainFlowTerm W₂).component i z * ψ z)| := by ring_nf
    _ ≤ _ := abs_add_le _ _

/-! ### The gap rate of the nonlinear velocity -/

/-- The modulus of the gap rate is monotone in the increment: if `|e₀| ≤ ε₀` and `|e₁| ≤ ε₁` then
`holderGapRateModulus i h e ≤ holderGapRateModulus i h ε`. With `e = U(x) - U(z)` this bounds
the nonlinear part of the two-point damping `d_{gᵢ,U}` by bounds of the differences of the
nonlinear velocity. Proof: the modulus is increasing in `|e₀|` and `|e₁|`. -/
theorem holderGapRateModulus_le_of_abs_le (i : Fin 3) (h : ℝ^2) {e ε : ℝ^2}
    (h0 : |e 0| ≤ ε 0) (h1 : |e 1| ≤ ε 1) :
    holderGapRateModulus i h e ≤ holderGapRateModulus i h ε := by
  have hq₁ := holderGapCoeff_pos i 0
  have hq₂ := holderGapCoeff_pos i 1
  have hq₃ := holderGapCoeff_pos i 2
  have hε0 : |e 0| ≤ |ε 0| := h0.trans (le_abs_self _)
  have hε1 : |e 1| ≤ |ε 1| := h1.trans (le_abs_self _)
  simp only [holderGapRateModulus]
  gcongr

/-! ### The logarithmic derivatives of the Hölder weights -/

/-- The largest absolute exponent of the Hölder weight `ψᵢ`: `2` for `ψ₁` and `5/2` for
`ψ₂ = ψ₃`. -/
def holderWeightExponentBound : Fin 3 → ℝ :=
  ![2, 5 / 2, 5 / 2]

/-- **The logarithmic derivatives of `ψᵢ`** (Supplementary material I (8.14) and Section 8.4.1): on
the open quadrant, `|xⱼ ∂ⱼψᵢ/ψᵢ| ≤ Kᵢ xⱼ²/|x|²`. It bounds the transport of the Hölder weights
by a velocity. Proof: `ψᵢ` is a sum of powers of `|x|` with nonnegative coefficients and
exponents of absolute value at most `Kᵢ` (`abs_mul_partialDeriv_div_radialSum_le` of PDEAtlas). -/
theorem abs_mul_partialDeriv_holderWeight_div_le (i : Fin 3) (j : Fin 2) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    |x j * (∂[j] (holderWeight i)) x / holderWeight i x| ≤
      holderWeightExponentBound i * (x j ^ 2 / ‖x‖ ^ 2) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h, quadrant] at hx
  have hρ := holderWeight_pos i hx0
  have hψ : holderWeight i = fun y : ℝ^2 ↦
      ∑ k : Fin 4, (holderWeightCoeff i k : ℝ) * ‖y‖ ^ (holderWeightExponent i k : ℝ) := rfl
  rw [hψ] at hρ ⊢
  refine PDE.Analysis.abs_mul_partialDeriv_div_radialSum_le _ _ j hx0 (fun k ↦ ?_) (fun k ↦ ?_)
    hρ
  · fin_cases i <;> fin_cases k <;> norm_num [holderWeightCoeff]
  · fin_cases i <;> fin_cases k <;> norm_num [holderWeightExponent, holderWeightExponentBound]

end Boussinesq.BoundaryBlowup
