/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.Generator
public import NavierStokes.Nonuniqueness.Exact.Leray.Smoothing
public import PDE.Fluid.NavierStokes.Nonuniqueness.CorrectionRegularity
public import PDE.Fluid.Incompressible.LerayProjection.RealOrder
public import PDE.Fluid.NavierStokes.Nonlinearity.ConvectionRealOrder
public import PDE.Fluid.NavierStokes.Nonlinearity.TransportRealOrder
public import PDE.Spaces.Sobolev.Fractional.Integer.ComplexFields
public import PDE.Spaces.Sobolev.Fractional.WholeSpace.Lebesgue

/-!
# Section 2.2 at real Sobolev orders: (2.28), `B`, `P_s` and `H³ ⊂ L^q`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes equation*, arXiv:2509.25116v3, Section 2.2: the display (2.28)
(p. 17), "Write `L_Ũ = L₀ + B`" (p. 17), "we define `P_s = I - ∑_j P_{λ_j}`" (p. 18), (2.31)
(p. 18), and on p. 20 "The smoothing estimates and (2.30) bootstrap the correction to all spatial
Sobolev orders on each positive-time interval" and "`U^cor ∈ H³ ⊂ L^q`".

## Motivation

The paper prints (2.28) at the orders `(3, 2)`:

`‖L_far f(·, s)‖_{H²} ≲ (e^{s/2}/R)^{1-3/p} ‖f‖_{H³}`, `‖N(f, g)‖_{H²} ≲ ‖f‖_{H³} ‖g‖_{H³}`,
`‖F(·, s)‖_{H²} ≲ (e^{s/2}/R)^{1-3/p}`.

On the paper's route the bootstrap of p. 20 gains less than one order at each step: the forcing
is one order below the correction by (2.28), and the kernel `(τ - s)^{-1}` of a gain of two
orders is not integrable. So that route passes through orders that are not integers, and uses
the three bounds, the operator `B`, the projection `P_s` and (2.31) with `P_s` in front there.
Do they hold there, with the same power of `R`? (PDEAtlas proves the regularity of its
correction at every integer order by another route,
`NavierStokes.Nonuniqueness.exists_correctionLift`.)

## The idea

All the operators are first-order or zero-order operators that PDEAtlas has at every integer
order, compatible when derivatives are forgotten. Such a ladder is bounded between the real
orders in between, with a constant linear in the norms at the two neighbouring integer orders
(`besselEnergy_le_of_lift_pair`). So the power `(e^{s/2}/R)^{1/4}` of `L_far` passes to real
orders. The quadratic term is treated with its first factor frozen. `P_s` is the identity minus
finitely many projections that map `L²` into every `H^σ`, and the energy of a sum is at most
twice the sum of the energies.

## Main results

For **all** unstable profiles `D` of PDEAtlas.

* `sobolevEnergy_eq_besselEnergy` (all real `σ`, all complex fields in `L²`): the `H^σ` norm of a
  complex field, defined through its real and imaginary parts, is the Bessel norm of its complex
  components.
* `sobolevEnergy_add_le`, `sobolevEnergy_sub_le` (all real `σ`, all complex fields in `L²`): the
  energy of a sum or a difference is at most twice the sum of the energies.
* `exists_sobolevEnergy_stableProjection_le` (all real `σ ≥ 0`): **`P_s` is bounded on `H^σ`**.
* `exists_sobolevEnergy_stableFlow_le` (all `δ > 0`, all real `0 ≤ σ₁ ≤ σ₂`, all `τ > 0`, all
  complex fields in `L²`): (2.31) with the projection,
  `‖e^{τA_s} P_s f‖²_{H^{σ₂}} ≤ C τ^{-(σ₂-σ₁)} e^{2δτ} ‖f‖²_{H^{σ₁}}`.
* `exists_fieldEnergy_firstOrder_le`, `exists_sobolevEnergy_perturbation_le` (all real
  `σ ≥ 0`): **`B` maps `H^{σ+1}` to `H^σ`**.
* `mem_domain_perturbation_iff` (all complex fields in `L²`): the domain of `B` is `H¹`.
* `exists_besselEnergy_cutoffCoefficient_le` (all real `σ ≥ 0`, all `R > 0`, all `τ`, every integer
  order `r`, all `f ∈ H^{r+1}`):
  `‖L_far(τ) f‖_{H^σ} ≤ C (e^{τ/2}/R)^{1/4} ‖f‖_{H^{σ+1}}`, with `C` independent of `R` and `τ`.
* `exists_besselEnergy_nonlinear_le` (all real `σ ≥ 2`, all `f`, `g` in `H³`):
  `‖N(f, g)‖_{H^σ} ≲ ‖f‖_{H^{σ+1}} ‖g‖_{H^{σ+1}}` for `N(f, g) = -Π(f·∇g)`.
* `exists_besselEnergy_cutoffForcing_le` (all real `σ`, all `R ≥ 1`, all `τ ≤ 0`, every integer
  order `r`): `‖F(τ)‖_{H^σ} ≤ C (e^{τ/2}/R)^{1/4}`, with `C` independent of `R` and `τ`.
* `eLpNorm_le_fieldEnergy` (all real `σ > 3/2`, all `2 ≤ q ≤ ∞`, all real fields in `L²`):
  `‖f_i‖_q ≤ C ‖f‖_{H^σ}`; this is `H³ ⊂ L^q` at `σ = 3`.

## Relations

Uses the staged theorems `SobolevSpace.Fractional.besselEnergy_le_of_ladder`,
`NavierStokes.SobolevConvection.besselEnergy_leraySobolev_transport_le`,
`NavierStokes.SobolevConvection.exists_besselEnergy_convection_le`,
`IncompressibleFlow.exists_besselEnergy_leraySobolev_le` and
`SobolevSpace.Fractional.eLpNorm_le_of_two_le`, the integer ladders `cutoffCoefficient` and
`cutoffForcing` of PDEAtlas, and `exists_sobolevNorm_stable_le`'s energy form
`exists_sobolevEnergy_stable_le`. The existing proof of level 8 uses the orders `(3, 2)` only. Used
by the Banach spaces and bounded operators of `Exact.Leray.SobolevSpace`
(`isEnergySpace_toComplexL2`, `stableProjectionH`, `stableFlowH`, `perturbationH`).

## What stays open

* The bootstrap of p. 20 on the paper's route, at real orders. The statements here and the
  Duhamel estimates of `Exact.Leray.DuhamelGain` (`exists_sobolevNorm_duhamel_le_mul`) are its
  estimates. Not written: the mild form of the correction with `linearizedSemigroup D` in complex
  `L²`, and (2.28) applied to its forcing. PDEAtlas has the conclusion for its family at integer
  orders, by another route: `NavierStokes.Nonuniqueness.forwardMild_of_mixed` (the mild form, in
  real `H³`) and `NavierStokes.Nonuniqueness.exists_correctionLift` (the correction in every
  `H^m`).
* The second bound of (2.28) for `0 ≤ σ < 2`: PDEAtlas has the convection from the order two on.

## Readings

* `L_far(τ)` and `F(τ)` are PDEAtlas's `cutoffCoefficient D R r τ` and `cutoffForcing D R r τ` at
  any integer order `r`, with PDEAtlas's explicit cutoff; the paper's are `r = 2`, and `p = 4`,
  so `1 - 3/p = 1/4`.
* `N(f, g)` is `-Π(f·∇g)` as printed, with PDEAtlas's `convection` and `leraySobolev`. The
  bilinear term of PDEAtlas's fixed point is the convection before the projection, whose bound is
  `NavierStokes.SobolevConvection.exists_besselEnergy_convection_le`.
* The third bound is stated for `R ≥ 1` and `τ ≤ 0`, the range of the fixed point; the paper
  prints no range. PDEAtlas's bound of the quadratic term of `F` needs it. The first bound holds
  for all `R > 0` and all `τ`.
* `B` is `firstOrder D` on real `H¹` fields and `perturbation D` on complex fields.
* The norms are the Bessel norms of real order of reading 59, squared, with values in `[0, ∞]`;
  for complex fields they are the Bessel norms of the complex components
  (`sobolevEnergy_eq_besselEnergy`). The fields are in PDEAtlas's graph spaces and nothing is
  assumed finite: if a field is not in `H^{σ+1}` the right side is infinite, except for `N` when
  the other field is zero, where both sides are zero.
-/

@[expose] public noncomputable section

open MeasureTheory
open PDE.Analysis PDE.Analysis.Complexification PDE.Analysis.Evolution
open NavierStokes.Selfsimilar NavierStokes.SobolevConvection IncompressibleFlow
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.Exact

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-! ### The energies of sums -/

/-- The energy of a sum of real fields is at most twice the sum of the energies. -/
theorem fieldEnergy_add_le (σ : ℝ) (f g : L2) :
    fieldEnergy σ (f + g) ≤ 2 * (fieldEnergy σ f + fieldEnergy σ g) := by
  rw [fieldEnergy, map_add, vectorBaseL2_add]
  exact besselEnergy_add_le σ _ _

/-- The energy of a difference of real fields is at most twice the sum of the energies. -/
theorem fieldEnergy_sub_le (σ : ℝ) (f g : L2) :
    fieldEnergy σ (f - g) ≤ 2 * (fieldEnergy σ f + fieldEnergy σ g) := by
  rw [fieldEnergy, map_sub, vectorBaseL2_sub]
  exact besselEnergy_sub_le σ _ _

/-- The energy does not see the sign. -/
theorem fieldEnergy_neg (σ : ℝ) (f : L2) : fieldEnergy σ (-f) = fieldEnergy σ f := by
  rw [fieldEnergy, map_neg, vectorBaseL2_neg, besselEnergy_neg]
  rfl

/-- The zero field has energy zero. -/
theorem fieldEnergy_apply_zero (σ : ℝ) : fieldEnergy σ (0 : L2) = 0 := by
  rw [fieldEnergy, map_zero, vectorBaseL2_zero, besselEnergy_fun_zero]

/-- **The energy of a sum of complex fields** is at most twice the sum of the energies:
`‖z + w‖²_{H^σ} ≤ 2 (‖z‖²_{H^σ} + ‖w‖²_{H^σ})`, with infinite values allowed. -/
theorem sobolevEnergy_add_le (σ : ℝ) (z w : Complexification L2) :
    sobolevEnergy σ (z + w) ≤ 2 * (sobolevEnergy σ z + sobolevEnergy σ w) := by
  rw [sobolevEnergy, sobolevEnergy, sobolevEnergy, re_add, im_add]
  calc fieldEnergy σ (z.re + w.re) + fieldEnergy σ (z.im + w.im)
      ≤ 2 * (fieldEnergy σ z.re + fieldEnergy σ w.re) +
          2 * (fieldEnergy σ z.im + fieldEnergy σ w.im) :=
        add_le_add (fieldEnergy_add_le σ _ _) (fieldEnergy_add_le σ _ _)
    _ = _ := by ring

/-- **The energy of a difference of complex fields** is at most twice the sum of the
energies. -/
theorem sobolevEnergy_sub_le (σ : ℝ) (z w : Complexification L2) :
    sobolevEnergy σ (z - w) ≤ 2 * (sobolevEnergy σ z + sobolevEnergy σ w) := by
  rw [sobolevEnergy, sobolevEnergy, sobolevEnergy, re_sub, im_sub]
  calc fieldEnergy σ (z.re - w.re) + fieldEnergy σ (z.im - w.im)
      ≤ 2 * (fieldEnergy σ z.re + fieldEnergy σ w.re) +
          2 * (fieldEnergy σ z.im + fieldEnergy σ w.im) :=
        add_le_add (fieldEnergy_sub_le σ _ _) (fieldEnergy_sub_le σ _ _)
    _ = _ := by ring

/-- **A real field, as a complex field, has the same energy.** -/
theorem sobolevEnergy_ofReal (σ : ℝ) (f : L2) :
    sobolevEnergy σ (Complexification.ofReal f) = fieldEnergy σ f := by
  rw [sobolevEnergy, re_ofReal, im_ofReal, fieldEnergy_apply_zero, add_zero]

/-- The zero field has energy zero. -/
theorem sobolevEnergy_apply_zero (σ : ℝ) : sobolevEnergy σ (0 : Complexification L2) = 0 := by
  rw [sobolevEnergy, re_zero, im_zero, fieldEnergy_apply_zero, add_zero]

/-! ### The energy of a complex field is its Bessel energy -/

/-- The energy of a real field is the Bessel energy of its complexified components. -/
theorem fieldEnergy_eq_besselEnergy (σ : ℝ) (f : L2) :
    fieldEnergy σ f = besselEnergy σ (complexifyFamily 3 3 f) := by
  rw [fieldEnergy]
  congr 1
  funext i
  change baseL2 (lpToZeroOrder (f i)) = complexifyL2CLM 3 (f i)
  rw [← complexifyL2CLM_base]
  rfl

/-- **The `H^σ` norm of a complex field is the Bessel norm of its complex components**: for a
complex field `z = f + i g` in `L²`, with real fields `f`, `g`, and every real `σ`,

`‖z‖²_{H^σ} = ∑ⱼ ∫ (1 + |ξ|²)^σ |(fⱼ + i gⱼ)^(ξ)|² dξ`.

The left side is defined as the sum of the energies of `f` and `g`; the two agree because the
transform of a real function is Hermitian and the weight is even
(`besselEnergy_complexFamily`). The components `fⱼ + i gⱼ` are `complexFamily 3 3 z`. -/
theorem sobolevEnergy_eq_besselEnergy (σ : ℝ) (z : Complexification L2) :
    sobolevEnergy σ z = besselEnergy σ (complexFamily 3 3 z) := by
  rw [sobolevEnergy, fieldEnergy_eq_besselEnergy, fieldEnergy_eq_besselEnergy,
    besselEnergy_complexFamily]

variable (D : Nonuniqueness.UnstableProfile)

/-! ### `P_s` on `H^σ` -/

variable {D} in
/-- **`P_{λ_j}` maps `L²` into `H^σ`**, boundedly, for every eigenvalue `λ_j` with positive real
part and every real `σ ≥ 0`. This is the smoothing estimate for `A_j` at time zero. -/
theorem exists_sobolevEnergy_unstableProjection_le {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ≥0, ∀ f : Complexification L2,
      sobolevEnergy σ (unstableProjection D μ f) ≤ C * sobolevEnergy 0 f := by
  obtain ⟨C, h⟩ := exists_sobolevEnergy_unstableFlow_le hμ one_pos hσ
  refine ⟨C.toNNReal, fun f ↦ ?_⟩
  have h0 := h 0 f
  rw [unstableFlow_zero] at h0
  simp only [mul_zero, abs_zero, add_zero, Real.exp_zero, mul_one] at h0
  exact h0

/-- The sum of the projections `P_{λ_j}` maps `L²` into `H^σ`, boundedly. -/
theorem exists_sobolevEnergy_sum_unstableProjection_le {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ≥0, ∀ f : Complexification L2,
      sobolevEnergy σ (∑ μ ∈ unstableEigenvalues D, unstableProjection D μ f) ≤
        C * sobolevEnergy 0 f := by
  have key : ∀ s : Finset ℂ, s ⊆ unstableEigenvalues D → ∃ C : ℝ≥0,
      ∀ f : Complexification L2, sobolevEnergy σ (∑ μ ∈ s, unstableProjection D μ f) ≤
        C * sobolevEnergy 0 f := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact fun _ ↦ ⟨0, fun f ↦ by rw [Finset.sum_empty, sobolevEnergy_apply_zero]; exact zero_le⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨C₁, h₁⟩ :=
        exists_sobolevEnergy_unstableProjection_le (hs (Finset.mem_insert_self a s)) hσ
      obtain ⟨C₂, h₂⟩ := ih ((Finset.subset_insert a s).trans hs)
      refine ⟨2 * (C₁ + C₂), fun f ↦ ?_⟩
      rw [Finset.sum_insert ha]
      refine (sobolevEnergy_add_le σ _ _).trans ?_
      calc 2 * (sobolevEnergy σ (unstableProjection D a f) +
            sobolevEnergy σ (∑ μ ∈ s, unstableProjection D μ f))
          ≤ 2 * (C₁ * sobolevEnergy 0 f + C₂ * sobolevEnergy 0 f) :=
            mul_le_mul' le_rfl (add_le_add (h₁ f) (h₂ f))
        _ = _ := by
            push_cast
            ring
  exact key _ subset_rfl

/-- **`P_s` is bounded on `H^σ`** for every real `σ ≥ 0` (p. 18, "we define
`P_s = I - ∑_j P_{λ_j}`"; the fixed point map (2.30) applies `P_s` to a forcing in `H²`). There
is `C` with `‖P_s f‖²_{H^σ} ≤ C ‖f‖²_{H^σ}` for every complex field `f ∈ L²`.

Each `P_{λ_j}` maps `L²` into `H^σ`, and the energy of a difference is at most twice the sum of
the energies. -/
theorem exists_sobolevEnergy_stableProjection_le {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ≥0, ∀ f : Complexification L2,
      sobolevEnergy σ (stableProjection D f) ≤ C * sobolevEnergy σ f := by
  obtain ⟨C, h⟩ := exists_sobolevEnergy_sum_unstableProjection_le D hσ
  refine ⟨2 * (1 + C), fun f ↦ ?_⟩
  have hf : stableProjection D f =
      f - ∑ μ ∈ unstableEigenvalues D, unstableProjection D μ f := by
    rw [stableProjection_eq]
    simp
  rw [hf]
  refine (sobolevEnergy_sub_le σ _ _).trans ?_
  calc 2 * (sobolevEnergy σ f +
        sobolevEnergy σ (∑ μ ∈ unstableEigenvalues D, unstableProjection D μ f))
      ≤ 2 * (sobolevEnergy σ f + C * sobolevEnergy σ f) :=
        mul_le_mul' le_rfl (add_le_add le_rfl
          ((h f).trans (mul_le_mul' le_rfl (sobolevEnergy_mono hσ f))))
    _ = _ := by
        push_cast
        ring

/-- **(2.31) with the projection in front** (pp. 18-19: this is the kernel
`e^{(τ-s)A_s} P_s` of (2.30), which (2.32) estimates "by (2.30), (2.31), and (2.28)"). For every
`δ > 0` and all real `0 ≤ σ₁ ≤ σ₂` there is `C > 0` such that, for all `τ > 0` and all complex
fields `f ∈ L²`,

`‖e^{τA_s} P_s f‖²_{H^{σ₂}} ≤ C τ^{-(σ₂-σ₁)} e^{2δτ} ‖f‖²_{H^{σ₁}}`. -/
theorem exists_sobolevEnergy_stableFlow_le {δ σ₁ σ₂ : ℝ} (hδ : 0 < δ) (h₁ : 0 ≤ σ₁)
    (h₁₂ : σ₁ ≤ σ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ≥0, 0 < τ → ∀ f : Complexification L2,
      sobolevEnergy σ₂ (linearizedSemigroup D τ (stableProjection D f)) ≤
        ENNReal.ofReal (C * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * τ)) *
          sobolevEnergy σ₁ f := by
  obtain ⟨C, hC, h⟩ := exists_sobolevEnergy_stable_le D hδ h₁ h₁₂
  obtain ⟨Cp, hp⟩ := exists_sobolevEnergy_stableProjection_le D h₁
  refine ⟨C * (Cp + 1), by positivity, fun τ hτ f ↦ ?_⟩
  have hτ' : (0 : ℝ) < τ := hτ
  have hidem : stableProjection D (stableProjection D f) = stableProjection D f :=
    congrArg (fun T ↦ T f) (isIdempotentElem_stableProjection D)
  refine (h τ hτ (stableProjection D f) hidem).trans ?_
  have hpow : 0 ≤ (τ : ℝ) ^ (-(σ₂ - σ₁)) := Real.rpow_nonneg hτ'.le _
  calc ENNReal.ofReal (C * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * τ)) *
        sobolevEnergy σ₁ (stableProjection D f)
      ≤ ENNReal.ofReal (C * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * τ)) *
          (ENNReal.ofReal ((Cp : ℝ) + 1) * sobolevEnergy σ₁ f) := by
        refine mul_le_mul' le_rfl ((hp f).trans (mul_le_mul' ?_ le_rfl))
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-! ### `B` from `H^{σ+1}` to `H^σ` -/

/-- **The energy of the `L²` field of a real vector field of order `k`**: the field in `L²`
obtained by forgetting the derivatives has the Bessel energy of the base coordinates. This is how
the energies of PDEAtlas's graph-space fields enter the statements for fields in `L²`. -/
theorem fieldEnergy_symm_vectorLowerOrderCLM (σ : ℝ) {k : ℕ} (v : VectorH 3 k) :
    fieldEnergy σ ((vectorLpEquivZeroOrder 3).symm (vectorLowerOrderCLM (Nat.zero_le k) v)) =
      besselEnergy σ (vectorBaseL2 v) := by
  rw [fieldEnergy, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (besselEnergy σ) (vectorBaseL2_vectorLowerOrderCLM (Nat.zero_le k) v)

/-- The energy of the `L²` field of an `H¹` field. -/
theorem fieldEnergy_h1Inclusion (σ : ℝ) (v : VectorH 3 1) :
    fieldEnergy σ (h1Inclusion v) = besselEnergy σ (vectorBaseL2 v) :=
  fieldEnergy_symm_vectorLowerOrderCLM σ v

/-- The energy of `B v` for a real `H¹` field `v`. -/
theorem fieldEnergy_firstOrder (σ : ℝ) (v : VectorH 3 1) :
    fieldEnergy σ (firstOrder D v) = besselEnergy σ (vectorBaseL2 (leraySobolev 3 0
      (BoundedTransport.transport D.transportCoefficients D.stretchingCoefficients v))) := by
  have h : firstOrder D v = -((vectorLpEquivZeroOrder 3).symm (leraySobolev 3 0
      (BoundedTransport.transport D.transportCoefficients D.stretchingCoefficients v))) := rfl
  rw [h, fieldEnergy_neg, fieldEnergy, LinearIsometryEquiv.apply_symm_apply]

/-- **`B` maps `H^{σ+1}` to `H^σ`, on real fields** (p. 17, "Write `L_Ũ = L₀ + B`"). For every
real `σ ≥ 0` there is `C` such that, for every real `H¹` field `v`,
`‖B v‖²_{H^σ} ≤ C ‖v‖²_{H^{σ+1}}`, where `B v = -Π(Ũ·∇v + v·∇Ũ)`.

The coefficients `Ũ` and `∇Ũ` are bounded with all their derivatives, and the linearized
convection with such coefficients is bounded between real orders. -/
theorem exists_fieldEnergy_firstOrder_le {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ≥0, ∀ v : VectorH 3 1,
      fieldEnergy σ (firstOrder D v) ≤ C * fieldEnergy (σ + 1) (h1Inclusion v) := by
  have hk := D.profileCoefficientBounds (⌊σ⌋₊ + 1)
  refine ⟨((transportOrderConst 3 ⌊σ⌋₊ * transportCoefficientBound (⌊σ⌋₊ + 1)
    (fun i ↦ hk.transportField i) (fun j i ↦ hk.stretchingField j i)) ^ 2).toNNReal,
    fun v ↦ ?_⟩
  have h := besselEnergy_leraySobolev_transport_le ⌊σ⌋₊ (fun i ↦ hk.transportField i)
    (fun j i ↦ hk.stretchingField j i) (Nat.floor_le hσ) (Nat.lt_floor_add_one σ).le v
  simp only [ProfileCoefficientBounds.wkpBaseCoordinateCLM_transportField,
    ProfileCoefficientBounds.wkpBaseCoordinateCLM_stretchingField] at h
  rw [fieldEnergy_firstOrder, fieldEnergy_h1Inclusion]
  exact h

/-- **`B` is bounded from `H^{σ+1}` to `H^σ` on its domain** (p. 17, "Write `L_Ũ = L₀ + B`").
For every real `σ ≥ 0` there is `C` such that `‖B z‖²_{H^σ} ≤ C ‖z‖²_{H^{σ+1}}` for every complex
field `z` in the domain of `B`: for every pair `(z, w)` in the graph of `B`,
`‖w‖²_{H^σ} ≤ C ‖z‖²_{H^{σ+1}}`. The domain is `H¹` (`mem_domain_perturbation_iff`), so it
contains `H^{σ+1}`. -/
theorem exists_sobolevEnergy_perturbation_le {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ≥0, ∀ z w : Complexification L2, (z, w) ∈ (perturbation D).graph →
      sobolevEnergy σ w ≤ C * sobolevEnergy (σ + 1) z := by
  obtain ⟨C, h⟩ := exists_fieldEnergy_firstOrder_le D hσ
  refine ⟨C, fun z w hzw ↦ ?_⟩
  obtain ⟨⟨v₁, hv₁, hw₁⟩, ⟨v₂, hv₂, hw₂⟩⟩ := (mem_graph_perturbation_iff D).1 hzw
  rw [sobolevEnergy, sobolevEnergy, ← hw₁, ← hw₂, ← hv₁, ← hv₂, mul_add]
  exact add_le_add (h v₁) (h v₂)

/-- A real field in `L²` of finite energy of order one is the `L²` field of an `H¹` field. -/
theorem exists_h1Inclusion_eq {f : L2} (hf : fieldEnergy 1 f < ⊤) :
    ∃ v : VectorH 3 1, h1Inclusion v = f := by
  rw [fieldEnergy, ← Nat.cast_one] at hf
  obtain ⟨u, hu, -⟩ := exists_vectorH_of_besselEnergy_lt_top (k := 1) _ hf
  refine ⟨u, ?_⟩
  rw [h1Inclusion_apply]
  exact (LinearIsometryEquiv.symm_apply_eq _).2 hu

/-- **The domain of `B` is `H¹`**: a complex field in `L²` is in the domain of `B` exactly when
its energy of order one is finite. -/
theorem mem_domain_perturbation_iff {z : Complexification L2} :
    z ∈ (perturbation D).domain ↔ sobolevEnergy 1 z < ⊤ := by
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := LinearPMap.mem_domain_iff.1 hz
    obtain ⟨⟨v₁, hv₁, -⟩, ⟨v₂, hv₂, -⟩⟩ := (mem_graph_perturbation_iff D).1 hw
    have h1 := besselEnergy_vectorBaseL2_le v₁
    have h2 := besselEnergy_vectorBaseL2_le v₂
    rw [Nat.cast_one] at h1 h2
    rw [sobolevEnergy, ← hv₁, ← hv₂, fieldEnergy_h1Inclusion, fieldEnergy_h1Inclusion]
    exact ENNReal.add_lt_top.2
      ⟨h1.trans_lt ENNReal.ofReal_lt_top, h2.trans_lt ENNReal.ofReal_lt_top⟩
  · intro hz
    obtain ⟨v₁, hv₁⟩ := exists_h1Inclusion_eq (lt_of_le_of_lt le_self_add hz)
    obtain ⟨v₂, hv₂⟩ := exists_h1Inclusion_eq (lt_of_le_of_lt le_add_self hz)
    rw [LinearPMap.mem_domain_iff]
    exact ⟨Complexification.mk (firstOrder D v₁) (firstOrder D v₂),
      (mem_graph_perturbation_iff D).2 ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩⟩

/-! ### (2.28) at real orders -/

/-- **The first bound of (2.28), at real orders** (p. 17):
`‖L_far f(·, s)‖_{H²} ≲ (e^{s/2}/R)^{1-3/p} ‖f‖_{H³}`, here with `(σ, σ + 1)` in place of
`(2, 3)` for every real `σ ≥ 0`. There is `C ≥ 0`, independent of `R` and `τ`, such that for all
`R > 0`, all `τ`, every integer order `r` and all `f ∈ H^{r+1}` (the paper has `r = 2`),

`‖L_far(τ) f‖²_{H^σ} ≤ (C (e^{τ/2}/R)^{1/4})² ‖f‖²_{H^{σ+1}}`.

PDEAtlas has `L_far(τ)` at every integer order, with this power of `R`; a ladder of first-order
operators is bounded between the real orders in between, with a constant linear in the norms. -/
theorem exists_besselEnergy_cutoffCoefficient_le {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ (τ : ℝ) (r : ℕ) (f : VectorH 3 (r + 1)),
      besselEnergy σ (vectorBaseL2 (cutoffCoefficient D R r τ f)) ≤
        ENNReal.ofReal ((C * (Real.exp (τ / 2) / R) ^ (1 / 4 : ℝ)) ^ 2) *
          besselEnergy (σ + 1) (vectorBaseL2 f) := by
  have hc₀ := cutoffCoefficientConstant_nonneg D ⌊σ⌋₊
  have hc₁ := cutoffCoefficientConstant_nonneg D (⌊σ⌋₊ + 1)
  have ho := orderConst_pos 3 (⌊σ⌋₊ + 1) ⌊σ⌋₊
  refine ⟨orderConst 3 (⌊σ⌋₊ + 1) ⌊σ⌋₊ * (cutoffCoefficientConstant D ⌊σ⌋₊ +
    cutoffCoefficientConstant D (⌊σ⌋₊ + 1) + 1), by positivity, fun R hR τ r f ↦ ?_⟩
  have hρ : 0 < (Real.exp (τ / 2) / R) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) hR) _
  have h := besselEnergy_le_of_ladder (G := fun k ↦ cutoffCoefficient D R k τ)
    (fun k w ↦ vectorLower_cutoffCoefficient D R k τ w)
    (K := (cutoffCoefficientConstant D ⌊σ⌋₊ + cutoffCoefficientConstant D (⌊σ⌋₊ + 1) + 1) *
      (Real.exp (τ / 2) / R) ^ (1 / 4 : ℝ)) (by positivity)
    ((norm_cutoffCoefficient_le_rpow D ⌊σ⌋₊ hR τ).trans
      (mul_le_mul_of_nonneg_right (by linarith) hρ.le))
    ((norm_cutoffCoefficient_le_rpow D (⌊σ⌋₊ + 1) hR τ).trans
      (mul_le_mul_of_nonneg_right (by linarith) hρ.le))
    (Nat.floor_le hσ) (Nat.lt_floor_add_one σ).le f
  rwa [← mul_assoc] at h

/-- **The second bound of (2.28), at real orders** (p. 17): "`N(f, g) := -Π(f·∇g)`" and
`‖N(f, g)‖_{H²} ≲ ‖f‖_{H³} ‖g‖_{H³}`, here with `(σ, σ + 1)` in place of `(2, 3)` for every real
`σ ≥ 2`. There is `C` such that, for all `f`, `g` in `H³`,

`‖N(f, g)‖²_{H^σ} ≤ C ‖f‖²_{H^{σ+1}} ‖g‖²_{H^{σ+1}}`.

The bound before the projection is `exists_besselEnergy_convection_le` of PDEAtlas's staged
files, and the Leray projection is bounded on every `H^σ`. -/
theorem exists_besselEnergy_nonlinear_le {σ : ℝ} (hσ : 2 ≤ σ) :
    ∃ C : ℝ≥0, ∀ f g : VectorH 3 3,
      besselEnergy σ (vectorBaseL2 (-leraySobolev 3 2 (convection f g))) ≤
        C * (besselEnergy (σ + 1) (vectorBaseL2 f) * besselEnergy (σ + 1) (vectorBaseL2 g)) := by
  obtain ⟨C₁, h₁⟩ := exists_besselEnergy_convection_le hσ
  obtain ⟨C₂, h₂⟩ := exists_besselEnergy_leraySobolev_le 3 (zero_le_two.trans hσ)
  refine ⟨C₂ * C₁, fun f g ↦ ?_⟩
  have hbase : vectorBaseL2 (leraySobolev 3 2 (convection f g)) =
      vectorBaseL2 (leraySobolev 3 0 (vectorLowerOrderCLM (Nat.zero_le 2) (convection f g))) := by
    rw [← vectorLowerOrderCLM_leraySobolev (Nat.zero_le 2), vectorBaseL2_vectorLowerOrderCLM]
  rw [vectorBaseL2_neg, besselEnergy_neg, hbase, ENNReal.coe_mul, mul_assoc]
  refine (h₂ _).trans (mul_le_mul' le_rfl ?_)
  rw [vectorBaseL2_vectorLowerOrderCLM]
  exact h₁ f g

/-- **The third bound of (2.28), at real orders** (p. 17):
`‖F(·, s)‖_{H²} ≲ (e^{s/2}/R)^{1-3/p}`, here in `H^σ` for every real `σ`. There is `C ≥ 0`,
independent of `R` and `τ`, such that for all `R ≥ 1`, all `τ ≤ 0` and every integer order `r` of
PDEAtlas's `F(τ)` (the paper has `r = 2`; the field in `L²` is the same for every `r`),

`‖F(τ)‖²_{H^σ} ≤ (C (e^{τ/2}/R)^{1/4})²`.

PDEAtlas has `F(τ)` in every `H^k`, with this power of `R`. -/
theorem exists_besselEnergy_cutoffForcing_le (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ τ : ℝ, τ ≤ 0 → ∀ r : ℕ,
      besselEnergy σ (vectorBaseL2 (cutoffForcing D R r τ)) ≤
        ENNReal.ofReal ((C * (Real.exp (τ / 2) / R) ^ (1 / 4 : ℝ)) ^ 2) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈σ⌉₊ + 2 := ⟨_, rfl⟩
  have hσk : σ ≤ k := by
    rw [hk]
    push_cast
    linarith [Nat.le_ceil σ]
  have hc := cutoffForcingConstant_nonneg D k
  refine ⟨(2 : ℝ) ^ (k - 1) * (1 + ((3 : ℕ) : ℝ) ^ (k - 1)) * (((3 : ℕ) : ℝ) + 1) *
    cutoffForcingConstant D k, by positivity, fun R hR τ hτ r ↦ ?_⟩
  have h := besselEnergy_le_of_vectorLower (F := fun k ↦ cutoffForcing D R k τ)
    (fun k ↦ vectorLower_cutoffForcing D R k τ) r (k := k) hσk
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc (2 : ℝ) ^ (k - 1) * (1 + ((3 : ℕ) : ℝ) ^ (k - 1)) * (((3 : ℕ) : ℝ) + 1) *
        ‖cutoffForcing D R k τ‖
      ≤ (2 : ℝ) ^ (k - 1) * (1 + ((3 : ℕ) : ℝ) ^ (k - 1)) * (((3 : ℕ) : ℝ) + 1) *
          (cutoffForcingConstant D k * (Real.exp (τ / 2) / R) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (norm_cutoffForcing_le_rpow D k hR hτ) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-! ### `H^σ ⊂ L^q` -/

/-- **`H^σ ⊂ L^q` for `σ > 3/2`** (p. 20, "`U^cor ∈ H³ ⊂ L^q`", `q ⩾ 2`). For every real
`σ > 3/2`, every `2 ≤ q ≤ ∞`, every real field `f ∈ L²` and every component `i`,

`‖f_i‖_q ≤ (1 + √c) ‖f‖_{H^σ}`, `c = ∫ (1 + |ξ|²)^{-σ} dξ`.

If `f` is not in `H^σ` the right side is infinite. -/
theorem eLpNorm_le_fieldEnergy {σ : ℝ} (hσ : (3 : ℝ) < 2 * σ) (f : L2) (i : Fin 3) {q : ℝ≥0∞}
    (hq : 2 ≤ q) :
    eLpNorm (f i : ℝ^3 → ℝ) q (volume : Measure (ℝ^3)) ≤
      (1 + wienerConst 3 σ ^ (1 / 2 : ℝ)) * fieldEnergy σ f ^ (1 / 2 : ℝ) := by
  have hnorm : eLpNorm (f i : ℝ^3 → ℝ) q (volume : Measure (ℝ^3)) =
      eLpNorm (complexifyL2CLM 3 (f i)) q volume := by
    have hm : AEStronglyMeasurable (f i : ℝ^3 → ℝ) (volume : Measure (ℝ^3)) := by
      simpa only [domainMeasure, Measure.restrict_univ] using Lp.aestronglyMeasurable (f i)
    refine eLpNorm_congr_norm_ae hm (Lp.aestronglyMeasurable _) ?_
    filter_upwards [complexifyL2CLM_ae (f i)] with x hx
    rw [hx, Complex.norm_real]
  rw [hnorm]
  refine (eLpNorm_le_of_two_le (by exact_mod_cast hσ) (complexifyL2CLM 3 (f i)) hq).trans ?_
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
    (besselEnergy_complexifyL2CLM_le_fieldEnergy σ f i) (by norm_num))

end NavierStokes.Nonuniqueness.Exact
