/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.RealOrders
public import NavierStokes.Nonuniqueness.Exact.Leray.RieszDichotomy
public import PDE.Analysis.Evolution.Semigroup.Duhamel.AncientSmoothing
public import PDE.Spaces.Sobolev.Fractional.WholeSpace.FiniteEnergy

/-!
# The spaces `H^σ` of Section 2.2 as Banach spaces, with the kernels of (2.30) as operators

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes equation*, arXiv:2509.25116v3, Section 2.2, pp. 18-20: "Let `X`
consist of continuous `H³_σ`-valued functions on `(-∞, 0]`", the fixed point map (2.30) with the
kernel `e^{(τ-s)A_s} P_s`, the smoothing estimate (2.31), and "bootstrap the correction to all
spatial Sobolev orders".

## Motivation

The estimates of Section 2.2 at real orders are inequalities between the energies of complex
fields in `L²` (`Exact.Leray.RealOrders`). The integrals of (2.30) are Bochner integrals with
values in `H^σ`, and they need a Banach space and bounded operators. Which Banach space is the
`H^σ` of (2.31), and are `P_s` and `e^{τA_s} P_s` bounded operators on it, continuous in `τ`?

## The idea

The space is the Hilbert sum of three copies of the Bessel potential space `H^σ(ℝ³)`. An
element has complex components in `L²`, and these are the components of exactly one complex
field `f + i g` in `L²`: this is the map `toComplexL2`. Its energy is the square of the norm, and
every field of finite energy arises. So every energy estimate of `Exact.Leray.RealOrders` is a
bounded operator, with the square root of its constant (`PDE.Analysis.IsEnergySpace.exists_clm`).
Continuity in `τ` of `e^{τA_s} P_s f` in `H^{σ₂}` comes from the continuity in `L²`: for
`τ > c > 0` the operator is `e^{cL_Ũ}`, bounded from `L²` to `H^{σ₂}`, after
`e^{(τ-c)L_Ũ} P_s`.

## Main results

For **all** unstable profiles `D` of PDEAtlas and all real orders `σ ≥ 0`.

* `SobolevField σ` (definition): the complex Hilbert space `H^σ(ℝ³; ℂ³)`.
* `toComplexL2`, `isEnergySpace_toComplexL2`, `norm_toComplexL2_le`: the field in `L²` of an
  element; `H^σ` is the space of finite energy `sobolevEnergy σ`.
* `stableProjectionH`, `toComplexL2_stableProjectionH`: **`P_s` as a bounded operator on
  `H^σ`**, over `P_s` on `L²`.
* `stableFlowH`, `toComplexL2_stableFlowH`: `e^{τA_s} P_s` as a bounded operator from
  `H^{σ₁}` to `H^{σ₂}`, `σ₁ ≤ σ₂`, `τ > 0`.
* `exists_norm_stableFlowH_le` (every `δ > 0`): **(2.31) as an operator bound**,
  `‖e^{τA_s} P_s‖_{H^{σ₁} → H^{σ₂}} ≤ C τ^{-(σ₂-σ₁)/2} e^{δτ}`.
* `continuousOn_stableFlowH_apply`: `τ ↦ e^{τA_s} P_s f` is continuous on `τ > 0` with values
  in `H^{σ₂}`.
* `unstableFlowH`, `toComplexL2_unstableFlowH`, `exists_norm_unstableFlowH_le`,
  `continuous_unstableFlowH_apply` (all eigenvalues `λ_j` with positive real part, all real
  `τ`): `e^{τA_j} P_{λ_j}` as a bounded operator from `L²` to `H^σ`, with
  `‖e^{τA_j} P_{λ_j}‖_{L² → H^σ} ≤ C e^{Re(λ_j)τ + δ|τ|}`, continuous in `τ`.
* `perturbationH`, `mem_graph_perturbationH`: **`B` as a bounded operator from `H^{σ+1}` to
  `H^σ`**, over the partial operator `B` on `L²`.
* `exists_norm_ancientDuhamel_stableFlowH_le` (all `0 < δ < δ₁`, all real
  `0 ≤ σ₁ ≤ σ₂ < σ₁ + 2`, all forcings with values in `H^{σ₁}` of size `D₀ e^{δ₁s}`): the stable
  part of (2.30) as a Bochner integral in `H^{σ₂}`, of size `C D₀ e^{δ₁t}`.

## Relations

Uses `SobolevSpace.Fractional.isEnergySpace_toL2`, the equivalence
`SobolevSpace.Fractional.complexFamilyEquiv` of the two models of complex vector `L²`,
`sobolevEnergy_eq_besselEnergy`, and the energy estimates
`exists_sobolevEnergy_stableProjection_le`, `exists_sobolevEnergy_stableFlow_le`,
`exists_sobolevEnergy_unstableFlow_le` and `exists_sobolevEnergy_perturbation_le`. The kernel
`stableFlowH` satisfies the hypothesis of PDEAtlas's `PDE.Analysis.Evolution.norm_ancientDuhamel_le`
(`exists_norm_ancientDuhamel_stableFlowH_le`).

## What stays open

* `L_far` and `N` as operators between these spaces: their energy estimates are in
  `Exact.Leray.RealOrders`, for real fields in PDEAtlas's graph spaces.

## Readings

* `H^σ` is all of `H^σ(ℝ³; ℂ³)`, not the divergence-free subspace: `L²_σ` is an invariant
  subspace of the realization (reading 19).
* The norm is the Bessel norm with the Fourier kernel `e^{-2πi x·ξ}` (reading 59).
-/

@[expose] public noncomputable section

open MeasureTheory
open PDE.Analysis PDE.Analysis.Complexification PDE.Analysis.Evolution
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open scoped NNReal ENNReal Sobolev BesselPotentialSpace

namespace NavierStokes.Nonuniqueness.Exact

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

variable {σ σ₁ σ₂ : ℝ}

/-! ### The space -/

/-- **The Sobolev space `H^σ(ℝ³; ℂ³)` of real order**, a complex Hilbert space: three components
in the Bessel potential space `H^σ(ℝ³)`. -/
abbrev SobolevField (σ : ℝ) : Type := HsFamily (Fin 3) 3 σ

/-- **The complex field in `L²` of an element of `H^σ`**, `σ ≥ 0`: the pair of real fields whose
complex components are the `L²` representatives of the components. -/
def toComplexL2 (hσ : 0 ≤ σ) : SobolevField σ →ₗ[ℂ] Complexification L2 :=
  (complexFamilyEquiv 3 3).symm.toLinearMap ∘ₗ toL2 (Fin 3) 3 hσ

/-- The complex components of the field of `u` are the representatives of the components of
`u`. -/
theorem complexFamily_toComplexL2 (hσ : 0 ≤ σ) (u : SobolevField σ) :
    complexFamily 3 3 (toComplexL2 hσ u) = toL2 (Fin 3) 3 hσ u :=
  (complexFamilyEquiv 3 3).apply_symm_apply _

/-- **`H^σ(ℝ³; ℂ³)` is the space of complex fields of finite energy of order `σ`**: the field of
`u` has energy `‖u‖²`, and every complex field in `L²` of finite energy is the field of an
element. -/
theorem isEnergySpace_toComplexL2 (hσ : 0 ≤ σ) :
    IsEnergySpace (sobolevEnergy σ) (toComplexL2 hσ) :=
  (isEnergySpace_toL2 hσ).comp_equiv (complexFamilyEquiv 3 3).symm fun f ↦ by
    rw [sobolevEnergy_eq_besselEnergy]
    exact congrArg (besselEnergy σ) ((complexFamilyEquiv 3 3).apply_symm_apply f)

/-- The energy of the field of `u` is `‖u‖²`. -/
theorem sobolevEnergy_toComplexL2 (hσ : 0 ≤ σ) (u : SobolevField σ) :
    sobolevEnergy σ (toComplexL2 hσ u) = ENNReal.ofReal (‖u‖ ^ 2) :=
  (isEnergySpace_toComplexL2 hσ).energy_apply u

/-- **The inclusion of `H^σ` into `L²` is a contraction**: `‖f‖_{L²} ≤ ‖f‖_{H^σ}`. -/
theorem norm_toComplexL2_le (hσ : 0 ≤ σ) (u : SobolevField σ) : ‖toComplexL2 hσ u‖ ≤ ‖u‖ := by
  have h := (sobolevEnergy_mono hσ (toComplexL2 hσ u)).trans_eq (sobolevEnergy_toComplexL2 hσ u)
  rw [sobolevEnergy_zero, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h
  exact le_of_sq_le_sq h (norm_nonneg u)

variable (D : Nonuniqueness.UnstableProfile)

/-! ### `P_s` as an operator on `H^σ` -/

/-- A complex-linear operator on `L²` with an energy estimate, as a linear map on `H^σ` with
values in `L²`. -/
private def compToComplexL2 (hσ : 0 ≤ σ) (T : Complexification L2 → Complexification L2)
    (hadd : ∀ z w, T (z + w) = T z + T w) (hsmul : ∀ (c : ℂ) z, T (c • z) = c • T z) :
    SobolevField σ →ₗ[ℂ] Complexification L2 where
  toFun u := T (toComplexL2 hσ u)
  map_add' u v := by rw [map_add, hadd]
  map_smul' c u := by rw [map_smul, hsmul, RingHom.id_apply]

/-- **`P_s` is a bounded operator on `H^σ`**: there is a bounded operator on `H^σ(ℝ³; ℂ³)` over
`P_s` on `L²`. -/
theorem exists_stableProjectionH (hσ : 0 ≤ σ) :
    ∃ G : SobolevField σ →L[ℂ] SobolevField σ,
      ∀ u, toComplexL2 hσ (G u) = stableProjection D (toComplexL2 hσ u) := by
  obtain ⟨C, h⟩ := exists_sobolevEnergy_stableProjection_le D hσ
  obtain ⟨G, hG, -⟩ := (isEnergySpace_toComplexL2 hσ).exists_clm
    (compToComplexL2 hσ (fun z ↦ stableProjection D z) (fun z w ↦ map_add _ z w)
      (fun c z ↦ map_smul _ c z)) (C := C)
    (fun u ↦ (h _).trans_eq (by rw [sobolevEnergy_toComplexL2]))
  exact ⟨G, hG⟩

/-- **The projection `P_s` on `H^σ(ℝ³; ℂ³)`** (p. 18), for `σ ≥ 0`. -/
def stableProjectionH (hσ : 0 ≤ σ) : SobolevField σ →L[ℂ] SobolevField σ :=
  Classical.choose (exists_stableProjectionH D hσ)

/-- The projection on `H^σ` lies over `P_s` on `L²`. -/
theorem toComplexL2_stableProjectionH (hσ : 0 ≤ σ) (u : SobolevField σ) :
    toComplexL2 hσ (stableProjectionH D hσ u) = stableProjection D (toComplexL2 hσ u) :=
  Classical.choose_spec (exists_stableProjectionH D hσ) u

/-- `P_s` is a projection on `H^σ`. -/
theorem isIdempotentElem_stableProjectionH (hσ : 0 ≤ σ) :
    IsIdempotentElem (stableProjectionH D hσ) :=
  (isEnergySpace_toComplexL2 hσ).clm_ext fun u ↦ by
    change toComplexL2 hσ (stableProjectionH D hσ (stableProjectionH D hσ u)) = _
    rw [toComplexL2_stableProjectionH, toComplexL2_stableProjectionH]
    exact congrArg (fun T ↦ T (toComplexL2 hσ u)) (isIdempotentElem_stableProjection D)

/-! ### `e^{τA_s} P_s` as an operator from `H^{σ₁}` to `H^{σ₂}` -/

/-- For every `τ > 0` there is a bounded operator from `H^{σ₁}` to `H^{σ₂}` over
`e^{τL_Ũ} P_s` on `L²`. -/
theorem exists_stableFlowH (h₁ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ G : SobolevField σ₁ →L[ℂ] SobolevField σ₂, ∀ u,
      toComplexL2 (h₁.trans h₁₂) (G u) =
        linearizedSemigroup D τ (stableProjection D (toComplexL2 h₁ u)) := by
  obtain ⟨C, -, h⟩ := exists_sobolevEnergy_stableFlow_le D one_pos h₁ h₁₂
  obtain ⟨G, hG, -⟩ := (isEnergySpace_toComplexL2 (h₁.trans h₁₂)).exists_clm
    (compToComplexL2 h₁ (fun z ↦ (isComplexLinear_linearizedSemigroup D).clm τ
      (stableProjection D z)) (fun z w ↦ by rw [map_add, map_add])
      (fun c z ↦ by rw [map_smul, map_smul]))
    (C := (C * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * 1 * τ)).toNNReal)
    (fun u ↦ (h τ hτ _).trans_eq (by rw [sobolevEnergy_toComplexL2]; rfl))
  exact ⟨G, hG⟩

/-- **The kernel `e^{τA_s} P_s` of (2.30) as a bounded operator from `H^{σ₁}` to `H^{σ₂}`**, for
`0 ≤ σ₁ ≤ σ₂` and `τ > 0`. At `τ = 0` it is defined to be zero. That is a junk value: for
`σ₁ < σ₂` there is no bounded operator there, and for `σ₁ = σ₂` the kernel at `τ = 0` is
`stableProjectionH`, not zero. Every statement about it is for `τ > 0`. -/
def stableFlowH (h₁ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂) (τ : ℝ≥0) : SobolevField σ₁ →L[ℂ] SobolevField σ₂ :=
  if hτ : 0 < τ then Classical.choose (exists_stableFlowH D h₁ h₁₂ hτ) else 0

/-- For `τ > 0` the kernel lies over `e^{τL_Ũ} P_s` on `L²`. -/
theorem toComplexL2_stableFlowH (h₁ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂) {τ : ℝ≥0} (hτ : 0 < τ)
    (u : SobolevField σ₁) :
    toComplexL2 (h₁.trans h₁₂) (stableFlowH D h₁ h₁₂ τ u) =
      linearizedSemigroup D τ (stableProjection D (toComplexL2 h₁ u)) := by
  have h : stableFlowH D h₁ h₁₂ τ = Classical.choose (exists_stableFlowH D h₁ h₁₂ hτ) := by
    simp only [stableFlowH, hτ, ↓reduceDIte]
  rw [h]
  exact Classical.choose_spec (exists_stableFlowH D h₁ h₁₂ hτ) u

/-- **(2.31) as an operator bound** (p. 18): "for any `δ > 0`, `σ₂ ⩾ σ₁ ⩾ 0`, there exists a
constant depending on `δ`, `σ₂`, `σ₁` only, such that for any `f_s ∈ X_s ∩ H^{σ₁}` and `τ > 0`,
`‖e^{τA_s} f_s‖_{H^{σ₂}} ≲ τ^{-(σ₂-σ₁)/2} e^{δτ} ‖f_s‖_{H^{σ₁}}`". Here with the projection in
front, as the kernel of (2.30): for all `τ > 0`,

`‖e^{τA_s} P_s‖_{H^{σ₁} → H^{σ₂}} ≤ C τ^{-(σ₂-σ₁)/2} e^{δτ}`.

The constant depends on the profile as well. -/
theorem exists_norm_stableFlowH_le {δ : ℝ} (hδ : 0 < δ) (h₁ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂) :
    ∃ C : ℝ, ∀ τ : ℝ≥0, 0 < τ →
      ‖stableFlowH D h₁ h₁₂ τ‖ ≤ C * (τ : ℝ) ^ (-((σ₂ - σ₁) / 2)) * Real.exp (δ * τ) := by
  obtain ⟨C, hC, h⟩ := exists_sobolevEnergy_stableFlow_le D hδ h₁ h₁₂
  refine ⟨C ^ (1 / 2 : ℝ), fun τ hτ ↦ ?_⟩
  have hτ' : (0 : ℝ) < τ := hτ
  have hA : (C ^ (1 / 2 : ℝ)) ^ 2 = C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]
    norm_num
  have hB : ((τ : ℝ) ^ (-((σ₂ - σ₁) / 2))) ^ 2 = (τ : ℝ) ^ (-(σ₂ - σ₁)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ'.le]
    congr 1
    push_cast
    ring
  have hE : Real.exp (δ * τ) ^ 2 = Real.exp (2 * δ * τ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hreal : (C ^ (1 / 2 : ℝ) * (τ : ℝ) ^ (-((σ₂ - σ₁) / 2)) * Real.exp (δ * τ)) ^ 2 =
      C * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * τ) := by
    rw [mul_pow, mul_pow, hA, hB, hE]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine (isEnergySpace_toComplexL2 (h₁.trans h₁₂)).norm_le_of_energy_le (by positivity) ?_
  rw [toComplexL2_stableFlowH D h₁ h₁₂ hτ, mul_pow, hreal,
    ENNReal.ofReal_mul (by positivity), ← sobolevEnergy_toComplexL2 h₁ u]
  exact h τ hτ _

/-- **The kernel is continuous in `τ`**: for every `f ∈ H^{σ₁}`, the map `τ ↦ e^{τA_s} P_s f` is
continuous on `τ > 0` with values in `H^{σ₂}`. This is what makes the integrands of (2.30)
measurable in `H^{σ₂}`. -/
theorem continuousOn_stableFlowH_apply (h₁ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂) (u : SobolevField σ₁) :
    ContinuousOn (fun τ : ℝ≥0 ↦ stableFlowH D h₁ h₁₂ τ u) (Set.Ioi 0) := by
  intro τ₀ hτ₀
  have hτ₀' : (0 : ℝ≥0) < τ₀ := hτ₀
  refine ContinuousAt.continuousWithinAt ?_
  -- a time `c` between `0` and `τ₀`, and the lift of `e^{cL_Ũ}` from `L²` to `H^{σ₂}`
  set c : ℝ≥0 := τ₀ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcτ : c < τ₀ := NNReal.half_lt_self hτ₀'.ne'
  obtain ⟨C, ω, -, -, hS⟩ :=
    exists_sobolevEnergy_linearizedSemigroup_le D (le_refl (0 : ℝ)) (h₁.trans h₁₂)
  obtain ⟨K, hK, -⟩ := (isEnergySpace_toComplexL2 (h₁.trans h₁₂)).exists_clm
    (F := Complexification L2)
    ((isComplexLinear_linearizedSemigroup D).clm c).toLinearMap
    (C := (C * (c : ℝ) ^ (-(σ₂ - 0)) * Real.exp (ω * c)).toNNReal)
    (fun z ↦ (hS c hc0 z).trans_eq (by rw [sobolevEnergy_zero]; rfl))
  -- for `τ > c` the kernel is the lift after the evolution for the time `τ - c`
  have hfac : ∀ τ : ℝ≥0, c < τ → stableFlowH D h₁ h₁₂ τ u =
      K (linearizedSemigroup D (τ - c) (stableProjection D (toComplexL2 h₁ u))) := by
    intro τ hτ
    refine (isEnergySpace_toComplexL2 (h₁.trans h₁₂)).injective ?_
    rw [toComplexL2_stableFlowH D h₁ h₁₂ (hc0.trans hτ), hK]
    change _ = linearizedSemigroup D c _
    rw [← StronglyContinuousSemigroup.map_add_apply, add_tsub_cancel_of_le hτ.le]
  have hcont : Continuous fun τ : ℝ≥0 ↦
      K (linearizedSemigroup D (τ - c) (stableProjection D (toComplexL2 h₁ u))) :=
    K.continuous.comp (((linearizedSemigroup D).continuous_orbit _).comp
      (continuous_id.sub continuous_const))
  refine hcont.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds hcτ] with τ hτ
  exact (hfac τ hτ).symm

/-! ### `e^{τA_j} P_{λ_j}` as an operator from `L²` to `H^σ` -/

variable {D}

/-- For `τ ≥ a` the flow on `X_j` is the linearized evolution for the time `τ - a` after the
flow at the time `a`. -/
theorem unstableFlow_eq_linearizedSemigroup {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) {a τ : ℝ}
    (haτ : a ≤ τ) (z : Complexification L2) :
    unstableFlow D μ τ z = linearizedSemigroup D (τ - a).toNNReal (unstableFlow D μ a z) := by
  have h1 : unstableFlow D μ τ = unstableFlow D μ (τ - a) * unstableFlow D μ a := by
    rw [← unstableFlow_add hμ, sub_add_cancel]
  have h2 : unstableFlow D μ (τ - a) =
      (isComplexLinear_linearizedSemigroup D).clm (τ - a).toNNReal * unstableProjection D μ := by
    rw [clm_mul_unstableProjection hμ, Real.coe_toNNReal _ (sub_nonneg.2 haτ)]
  rw [h1, h2, mul_assoc, unstableProjection_mul_unstableFlow hμ]
  rfl

/-- **The flow on `X_j` is continuous in `τ`**, for all real `τ`, with values in `L²`. -/
theorem continuous_unstableFlow_apply {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D)
    (z : Complexification L2) : Continuous fun τ : ℝ ↦ unstableFlow D μ τ z := by
  refine continuous_iff_continuousAt.2 fun τ₀ ↦ ?_
  have hcont : Continuous fun τ : ℝ ↦
      linearizedSemigroup D (τ - (τ₀ - 1)).toNNReal (unstableFlow D μ (τ₀ - 1) z) :=
    ((linearizedSemigroup D).continuous_orbit _).comp
      (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
  refine hcont.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds (sub_one_lt τ₀)] with τ hτ
  exact (unstableFlow_eq_linearizedSemigroup hμ (le_of_lt hτ) z).symm

/-- For every real `τ` there is a bounded operator from `L²` to `H^σ` over `e^{τA_j} P_{λ_j}`. -/
theorem exists_unstableFlowH {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) (hσ : 0 ≤ σ) (τ : ℝ) :
    ∃ G : Complexification L2 →L[ℂ] SobolevField σ,
      ∀ z, toComplexL2 hσ (G z) = unstableFlow D μ τ z := by
  obtain ⟨C, h⟩ := exists_sobolevEnergy_unstableFlow_le hμ one_pos hσ
  obtain ⟨G, hG, -⟩ := (isEnergySpace_toComplexL2 hσ).exists_clm (F := Complexification L2)
    (unstableFlow D μ τ).toLinearMap (C := (C * Real.exp (2 * (μ.re * τ + 1 * |τ|))).toNNReal)
    (fun z ↦ (h τ z).trans_eq (by rw [sobolevEnergy_zero]; rfl))
  exact ⟨G, hG⟩

variable (D) in
/-- **The kernel `e^{τA_j} P_{λ_j}` of (2.30) as a bounded operator from `L²` to `H^σ`**, for
every real `τ` and every eigenvalue `λ_j` with positive real part (p. 18, "Similarly, we have a
smoothing estimate for `A_j`"); it is zero for other `μ`. -/
def unstableFlowH (μ : ℂ) (hσ : 0 ≤ σ) (τ : ℝ) : Complexification L2 →L[ℂ] SobolevField σ :=
  if hμ : μ ∈ unstableEigenvalues D then Classical.choose (exists_unstableFlowH hμ hσ τ) else 0

/-- The kernel lies over `e^{τA_j} P_{λ_j}` on `L²`. -/
theorem toComplexL2_unstableFlowH {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) (hσ : 0 ≤ σ) (τ : ℝ)
    (z : Complexification L2) :
    toComplexL2 hσ (unstableFlowH D μ hσ τ z) = unstableFlow D μ τ z := by
  have h : unstableFlowH D μ hσ τ = Classical.choose (exists_unstableFlowH hμ hσ τ) := by
    simp only [unstableFlowH, hμ, ↓reduceDIte]
  rw [h]
  exact Classical.choose_spec (exists_unstableFlowH hμ hσ τ) z

/-- **The smoothing estimate for `A_j` as an operator bound** (p. 18): for every eigenvalue `λ_j`
with positive real part, every `δ > 0` and every real `σ ≥ 0` there is `C` with

`‖e^{τA_j} P_{λ_j}‖_{L² → H^σ} ≤ C e^{Re(λ_j)τ + δ|τ|}` for all real `τ`. -/
theorem exists_norm_unstableFlowH_le {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) {δ : ℝ}
    (hδ : 0 < δ) (hσ : 0 ≤ σ) :
    ∃ C : ℝ, ∀ τ : ℝ, ‖unstableFlowH D μ hσ τ‖ ≤ C * Real.exp (μ.re * τ + δ * |τ|) := by
  obtain ⟨C, h⟩ := exists_sobolevEnergy_unstableFlow_le hμ hδ hσ
  refine ⟨√|C|, fun τ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  refine (isEnergySpace_toComplexL2 hσ).norm_le_of_energy_le (by positivity) ?_
  rw [toComplexL2_unstableFlowH hμ]
  refine (h τ z).trans ?_
  rw [sobolevEnergy_zero, ← ENNReal.ofReal_mul' (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : Real.exp (2 * (μ.re * τ + δ * |τ|)) = Real.exp (μ.re * τ + δ * |τ|) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg C)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)) (sq_nonneg _)

/-- **The kernel is continuous in `τ`**: for every `f ∈ L²`, the map `τ ↦ e^{τA_j} P_{λ_j} f` is
continuous on the real line with values in `H^σ`. -/
theorem continuous_unstableFlowH_apply {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) (hσ : 0 ≤ σ)
    (z : Complexification L2) : Continuous fun τ : ℝ ↦ unstableFlowH D μ hσ τ z := by
  -- the lift of `e^{L_Ũ}` from `L²` to `H^σ`
  obtain ⟨C, ω, -, -, hS⟩ :=
    exists_sobolevEnergy_linearizedSemigroup_le D (le_refl (0 : ℝ)) hσ
  obtain ⟨K, hK, -⟩ := (isEnergySpace_toComplexL2 hσ).exists_clm (F := Complexification L2)
    ((isComplexLinear_linearizedSemigroup D).clm 1).toLinearMap
    (C := (C * ((1 : ℝ≥0) : ℝ) ^ (-(σ - 0)) * Real.exp (ω * (1 : ℝ≥0))).toNNReal)
    (fun z ↦ (hS 1 one_pos z).trans_eq (by rw [sobolevEnergy_zero]; rfl))
  have hfac : ∀ τ : ℝ, unstableFlowH D μ hσ τ z = K (unstableFlow D μ (τ - 1) z) := by
    intro τ
    refine (isEnergySpace_toComplexL2 hσ).injective ?_
    rw [toComplexL2_unstableFlowH hμ, hK,
      unstableFlow_eq_linearizedSemigroup hμ (sub_one_lt τ).le z, sub_sub_cancel,
      Real.toNNReal_one]
    rfl
  simp only [hfac]
  exact K.continuous.comp ((continuous_unstableFlow_apply hμ z).comp
    (continuous_id.sub continuous_const))

/-! ### `B` as an operator from `H^{σ+1}` to `H^σ` -/

variable (D)

/-- The field of an element of `H^{σ+1}` is in the domain of `B`. -/
theorem toComplexL2_mem_domain_perturbation (hσ : 0 ≤ σ) (u : SobolevField (σ + 1)) :
    toComplexL2 (add_nonneg hσ zero_le_one) u ∈ (perturbation D).domain :=
  (mem_domain_perturbation_iff D).2 ((sobolevEnergy_mono (le_add_of_nonneg_left hσ) _).trans_lt
    ((isEnergySpace_toComplexL2 (add_nonneg hσ zero_le_one)).energy_apply_lt_top u))

/-- **`B` is a bounded operator from `H^{σ+1}` to `H^σ`**: for every real `σ ≥ 0` there is a
bounded operator `G` from `H^{σ+1}(ℝ³; ℂ³)` to `H^σ(ℝ³; ℂ³)` such that the field of `G u` is `B`
applied to the field of `u`. -/
theorem exists_perturbationH (hσ : 0 ≤ σ) :
    ∃ G : SobolevField (σ + 1) →L[ℂ] SobolevField σ, ∀ u,
      (toComplexL2 (add_nonneg hσ zero_le_one) u, toComplexL2 hσ (G u)) ∈
        (perturbation D).graph := by
  obtain ⟨C, h⟩ := exists_sobolevEnergy_perturbation_le D hσ
  obtain ⟨G, hG, -⟩ := (isEnergySpace_toComplexL2 hσ).exists_clm
    ((perturbation D).toFun ∘ₗ LinearMap.codRestrict (perturbation D).domain
      (toComplexL2 (add_nonneg hσ zero_le_one)) (toComplexL2_mem_domain_perturbation D hσ))
    (C := C) (fun u ↦ (h _ _ ((perturbation D).mem_graph _)).trans_eq (by
      rw [← sobolevEnergy_toComplexL2 (add_nonneg hσ zero_le_one) u]
      rfl))
  refine ⟨G, fun u ↦ ?_⟩
  rw [hG]
  exact (perturbation D).mem_graph ⟨_, toComplexL2_mem_domain_perturbation D hσ u⟩

/-- **The operator `B` of `L_Ũ = L₀ + B` from `H^{σ+1}(ℝ³; ℂ³)` to `H^σ(ℝ³; ℂ³)`** (p. 17), for
`σ ≥ 0`: `B f = -Π(Ũ·∇f + f·∇Ũ)`. -/
def perturbationH (hσ : 0 ≤ σ) : SobolevField (σ + 1) →L[ℂ] SobolevField σ :=
  Classical.choose (exists_perturbationH D hσ)

/-- The operator from `H^{σ+1}` to `H^σ` lies over `B` on `L²`: the field of `u` is in the
domain of `B`, and `B` maps it to the field of the image of `u`. -/
theorem mem_graph_perturbationH (hσ : 0 ≤ σ) (u : SobolevField (σ + 1)) :
    (toComplexL2 (add_nonneg hσ zero_le_one) u, toComplexL2 hσ (perturbationH D hσ u)) ∈
      (perturbation D).graph :=
  Classical.choose_spec (exists_perturbationH D hσ) u

/-! ### The stable part of (2.30) as an ancient Duhamel integral -/

/-- **The stable part of the Duhamel map (2.30) between the Banach spaces `H^σ`** (pp. 18-19,
(2.32)). Let `0 < δ < δ₁` and `0 ≤ σ₁ ≤ σ₂ < σ₁ + 2`. There is `C ≥ 0` such that, for every
forcing `f` with values in `H^{σ₁}` with `‖f(s)‖_{H^{σ₁}} ≤ D₀ e^{δ₁s}` for `s ≤ t`, the integral
over the past with the kernel `e^{rA_s} P_s`, PDEAtlas's `ancientDuhamel`, satisfies

`‖∫_0^∞ e^{rA_s} P_s f(t - r) dr‖_{H^{σ₂}} ≤ C D₀ e^{δ₁t} Γ(1 - β) / (δ₁ - δ)^{1-β}`,
`β = (σ₂ - σ₁)/2`.

This is PDEAtlas's `norm_ancientDuhamel_le` for the kernel `stableFlowH`, with (2.31) as the
bound of the kernel. The integral is the Bochner integral in `H^{σ₂}`; if the integrand is not
integrable there, the integral is zero and the statement says nothing. -/
theorem exists_norm_ancientDuhamel_stableFlowH_le {δ δ₁ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < δ₁)
    (h₁ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂) (h₂ : σ₂ < σ₁ + 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → SobolevField σ₁) (t D₀ : ℝ),
      (∀ s, s ≤ t → ‖f s‖ ≤ D₀ * Real.exp (δ₁ * s)) →
      ‖ancientDuhamel (fun r ↦ (stableFlowH D h₁ h₁₂ r.toNNReal).restrictScalars ℝ) f t‖ ≤
        C * D₀ * Real.exp (δ₁ * t) * smoothingMass ((σ₂ - σ₁) / 2) (δ₁ - δ) := by
  obtain ⟨C, hC⟩ := exists_norm_stableFlowH_le D hδ h₁ h₁₂
  refine ⟨|C|, abs_nonneg C, fun f t D₀ hf ↦ ?_⟩
  refine norm_ancientDuhamel_le (by linarith) hδ₁ (abs_nonneg C) (fun r hr ↦ ?_) hf
  rw [ContinuousLinearMap.norm_restrictScalars]
  have h := hC r.toNNReal (Real.toNNReal_pos.2 hr)
  rw [Real.coe_toNNReal _ hr.le] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hr.le _)) (Real.exp_pos _).le)

end NavierStokes.Nonuniqueness.Exact
