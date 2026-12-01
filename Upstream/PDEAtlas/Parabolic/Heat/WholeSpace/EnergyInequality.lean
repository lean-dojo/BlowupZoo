/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Lp.Functions
public import PDE.Parabolic.Heat.WholeSpace.GaussianFlowL2
public import PDE.Parabolic.Heat.WholeSpace.GaussianFlowTrace
public import PDE.Parabolic.Heat.WholeSpace.SelfsimilarResolvent
public import PDE.Parabolic.Heat.WholeSpace.SobolevGenerator
public import PDE.Spaces.Sobolev.Calculus.Differentiation.Representative
public import PDE.Spaces.Sobolev.Evolution.WholeSpaceL2Triple
public import PDE.Spaces.Sobolev.GraphSpace.Operators.ZeroOrder

/-!
# The energy inequality of the heat equation on the whole space

## Motivation

How much of the gradient of the heat flow `e^{tΔ} f` of a square-integrable datum is square
integrable in time? Hou, Wang and Yang (arXiv:2509.25116v3, p. 20) use
`∫₀¹ ‖∇e^{tΔ} u_loc‖₂² dt ≤ ½ ‖u_loc‖₂²` to place their solutions in `L²_t H¹_x`.

## The idea

The energy identity. For `U ∈ H²` the orbit `t ↦ e^{tΔ} U` is differentiable in `L²` with
derivative `Δ e^{tΔ} U` (the Laplacian generates the heat semigroup), so

`d/dt ‖e^{tΔ} U‖₂² = 2 ⟨Δ e^{tΔ} U, e^{tΔ} U⟩ = -2 ‖∇e^{tΔ} U‖₂²`

by integration by parts between an `H²` and an `H¹` function. A datum in `L²` only is in `H²`
after any positive time (the heat flow gains derivatives), so the identity holds at every
`t > 0` for every `L²` datum. The weak gradient of `e^{tΔ} f` is the classical gradient of the
smooth function `gaussianFlow t f`. The fundamental theorem of calculus on `[s, T]` and the
contraction `‖e^{sΔ} f‖₂ ≤ ‖f‖₂` give `∫_s^T ‖∇e^{tΔ} f‖₂² dt ≤ ½ ‖f‖₂²`, and `s ↓ 0` gives the
inequality on `(0, T)`. A vector field is treated by components.

## Main results

* `PDE.Analysis.sq_eLpNorm_two_eq_sum` (**all** measurable maps into `ℝᵐ`): the square of the
  `L²` norm is the sum of the squares of the `L²` norms of the components.
* `lowerOrderCLM_heatSobolev`, `norm_heatSobolev_zero_le`, `exists_lowerOrderCLM_eq_heatSobolev`
  (**all** orders, times and data): the heat semigroup commutes with forgetting derivatives, is
  a contraction on `L²`, and maps `L²` into `H²` at positive times.
* `hasDerivAt_norm_sq_heatSobolev` (**all** `U ∈ H²(ℝⁿ)`, `t > 0`): the energy identity
  `d/dt ‖e^{tΔ} U‖₂² = -2 ‖∇e^{tΔ} U‖₂²`.
* `exists_energy_gaussianFlow` (**all** `f ∈ L²(ℝⁿ)`): the same identity with the classical
  partial derivatives of `gaussianFlow t f`, which are square integrable.
* `lintegral_sq_eLpNorm_partialDeriv_gaussianFlow_le` (**all** `f ∈ L²(ℝⁿ; ℝᵐ)`, all `T`):
  `∫₀ᵀ ∑ᵢ ‖∂ᵢ e^{tΔ} f‖₂² dt ≤ ½ ‖f‖₂²`.

## Relations

Uses PDEAtlas's `hasGeneratorAt_heatSobolevSemigroup`, `heatSobolev_higherOrderLaplacianCLM`,
`weakLaplacianCLM_lowerOrder_univ` (integration by parts), `heatGainSobolev`,
`baseRepresentative_heatSobolev`, `wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn` and
`gaussianFlow_component`. Used by
`NavierStokes.Nonuniqueness.Exact.lintegral_sq_eLpNorm_partialDeriv_gaussianFlow_localizedDatum_le`.

## What stays open

The identity is used as an inequality: the equality
`∫₀ᵀ ‖∇e^{tΔ} f‖₂² dt = ½ (‖f‖₂² - ‖e^{TΔ} f‖₂²)` is not stated.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Fractional PDE.Analysis.Evolution
open scoped NNReal ENNReal Sobolev Laplacian

namespace PDE.Analysis

/-- The square of the norm of a vector of `ℝᵐ` is the sum of the squares of its components, in
`[0, ∞]`. -/
theorem enorm_sq_eq_sum {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ₑ ^ 2 = ∑ j, ‖v j‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- **The `L²` norm of a vector field by components**:
`‖g‖₂² = ∑ⱼ ‖gⱼ‖₂²` for a measurable map `g` into `ℝᵐ`. -/
theorem sq_eLpNorm_two_eq_sum {γ : Type*} [MeasurableSpace γ] {μ : Measure γ} {m : ℕ}
    {g : γ → EuclideanSpace ℝ (Fin m)} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ 2 = ∑ j, eLpNorm (fun x ↦ g x j) 2 μ ^ 2 := by
  have hj : ∀ j, AEStronglyMeasurable (fun x ↦ g x j) μ := fun j ↦
    (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hg
  rw [sq_eLpNorm_two g μ hg]
  simp only [enorm_sq_eq_sum]
  rw [lintegral_finsetSum' _ fun j _ ↦ (hj j).eNorm.pow_const 2]
  exact Finset.sum_congr rfl fun j _ ↦ (sq_eLpNorm_two _ μ (hj j)).symm

end PDE.Analysis

namespace HeatEquation.WholeSpace

variable {n : ℕ}

/-- The heat semigroup commutes with forgetting derivatives. -/
theorem lowerOrderCLM_heatSobolev {k m : ℕ} (hkm : k ≤ m) (t : ℝ≥0) (U : W^{m,2}(ℝ^n)) :
    lowerOrderCLM hkm (heatSobolev n m t U) = heatSobolev n k t (lowerOrderCLM hkm U) := by
  apply baseL2_injective
  rw [baseL2_lowerOrderCLM, baseL2_heatSobolev, baseL2_heatSobolev, baseL2_lowerOrderCLM]

/-- The heat semigroup is a contraction on `L²`. -/
theorem norm_heatSobolev_zero_le (t : ℝ≥0) (u : W^{0,2}(ℝ^n)) : ‖heatSobolev n 0 t u‖ ≤ ‖u‖ := by
  rw [norm_eq_norm_baseL2_of_order_zero, norm_eq_norm_baseL2_of_order_zero, baseL2_heatSobolev]
  exact norm_heatL2_le t _

/-- **The heat flow maps `L²` into `H²` at positive times**: `e^{sΔ} u` is the `L²` part of an
`H²` function, by two gains of one derivative over half the time each. -/
theorem exists_lowerOrderCLM_eq_heatSobolev {s : ℝ≥0} (hs : 0 < s) (u : W^{0,2}(ℝ^n)) :
    ∃ U : W^{2,2}(ℝ^n), lowerOrderCLM (Nat.zero_le 2) U = heatSobolev n 0 s u := by
  have hh : 0 < ((s / 2 : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (by positivity)
  refine ⟨heatGainSobolev n 1 ((s / 2 : ℝ≥0) : ℝ) hh
    (heatGainSobolev n 0 ((s / 2 : ℝ≥0) : ℝ) hh u), ?_⟩
  apply baseL2_injective
  rw [baseL2_lowerOrderCLM, baseL2_heatGainSobolev, baseL2_heatGainSobolev, ← heatL2_add,
    add_halves, baseL2_heatSobolev]

/-- **The energy identity of the heat equation for `H²` data.** For `U ∈ H²(ℝⁿ)` and `t > 0`,

`d/dt ‖e^{tΔ} U‖₂² = -2 ∑ᵢ ‖∂ᵢ e^{tΔ} U‖₂²`.

The orbit is differentiable in `L²` with derivative `Δ e^{tΔ} U`, and
`⟨Δ W, W⟩ = -∑ᵢ ‖∂ᵢ W‖₂²` for `W ∈ H²`. -/
theorem hasDerivAt_norm_sq_heatSobolev (U : W^{2,2}(ℝ^n)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ ‖heatSobolev n 0 r.toNNReal (lowerOrderCLM (Nat.zero_le 2) U)‖ ^ 2)
      (-2 * ∑ i : Fin n, ‖wkpCoordinateCLM (singleDerivIndex n i)
        (lowerOrderCLM one_le_two (heatSobolev n 2 t.toNNReal U))‖ ^ 2) t := by
  set W := heatSobolev n 2 t.toNNReal U with hW
  have hn : ∀ v : W^{0,2}(ℝ^n), ‖v‖ = ‖wkpBaseCoordinateCLM v‖ := fun v ↦
    ((lpEquivZeroOrder (n := n) (p := 2) (Ω := univ)).symm.norm_map v).symm
  have hd := (hasGeneratorAt_heatSobolevSemigroup (k := 0) U).hasDerivAt_realOrbit ht
  have hb := (wkpBaseCoordinateCLM :
    W^{0,2}(ℝ^n) →L[ℝ] DerivLp n 2 univ).hasFDerivAt.comp_hasDerivAt t hd
  -- integration by parts between `W ∈ H²` and itself
  have hIBP : inner ℝ (Δ W) (wkpBaseCoordinateCLM W) =
      -∑ i : Fin n, ‖wkpCoordinateCLM (singleDerivIndex n i) (lowerOrderCLM one_le_two W)‖ ^ 2 := by
    have h := congrArg (fun L : StrongDual ℝ (W^{1,2}(ℝ^n)) ↦ L (lowerOrderCLM one_le_two W))
      (weakLaplacianCLM_lowerOrder_univ W)
    simp only [weakLaplacianCLM_apply, GelfandTriple.pivotToDual_apply,
      real_inner_self_eq_norm_sq] at h
    rw [← wkpBaseCoordinateCLM_lowerOrderCLM one_le_two W]
    exact h.symm
  have h₁ : (heatSobolevSemigroup n 0).realOrbit (lowerOrderCLM (Nat.zero_le 2) U) t =
      lowerOrderCLM (Nat.zero_le 2) W := by
    rw [hW, lowerOrderCLM_heatSobolev]
    rfl
  have h₂ : wkpBaseCoordinateCLM ((heatSobolevSemigroup n 0).realOrbit
      (higherOrderLaplacianCLM (le_refl 2) U) t) = Δ W := by
    have h := heatSobolev_higherOrderLaplacianCLM (k := 0) t.toNNReal U
    have h' := higherOrderLaplacianCLM_base (r := 0) (le_refl 2) W
    rw [lowerOrderCLM_refl_apply] at h'
    rw [← h']
    exact congrArg _ h
  refine (hb.norm_sq.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  · change 2 * inner ℝ (wkpBaseCoordinateCLM ((heatSobolevSemigroup n 0).realOrbit
      (lowerOrderCLM (Nat.zero_le 2) U) t)) (wkpBaseCoordinateCLM
        ((heatSobolevSemigroup n 0).realOrbit (higherOrderLaplacianCLM (le_refl 2) U) t)) = _
    rw [h₁, h₂, wkpBaseCoordinateCLM_lowerOrderCLM, real_inner_comm, hIBP]
    ring
  · change ‖heatSobolev n 0 r.toNNReal (lowerOrderCLM (Nat.zero_le 2) U)‖ ^ 2 =
      ‖wkpBaseCoordinateCLM (heatSobolev n 0 r.toNNReal (lowerOrderCLM (Nat.zero_le 2) U))‖ ^ 2
    rw [hn]

/-- **The energy identity of the heat equation for `L²` data.** For `u ∈ L²(ℝⁿ)` and `t > 0`
there is `W ∈ H²` with `L²` part `e^{tΔ} u` and

`d/dt ‖e^{tΔ} u‖₂² = -2 ∑ᵢ ‖∂ᵢ W‖₂²`.

After the time `t/2` the datum is in `H²`, and the identity for `H²` data applies from there. -/
theorem exists_hasDerivAt_norm_sq_heatSobolev (u : W^{0,2}(ℝ^n)) {t : ℝ} (ht : 0 < t) :
    ∃ W : W^{2,2}(ℝ^n), lowerOrderCLM (Nat.zero_le 2) W = heatSobolev n 0 t.toNNReal u ∧
      HasDerivAt (fun r : ℝ ↦ ‖heatSobolev n 0 r.toNNReal u‖ ^ 2)
        (-2 * ∑ i : Fin n,
          ‖wkpCoordinateCLM (singleDerivIndex n i) (lowerOrderCLM one_le_two W)‖ ^ 2) t := by
  have hh : 0 < t / 2 := by positivity
  obtain ⟨U, hU⟩ := exists_lowerOrderCLM_eq_heatSobolev (Real.toNNReal_pos.mpr hh) u
  have hadd : ∀ r : ℝ, t / 2 ≤ r → (r - t / 2).toNNReal + (t / 2).toNNReal = r.toNNReal :=
    fun r hr ↦ by rw [← Real.toNNReal_add (sub_nonneg.mpr hr) hh.le, sub_add_cancel]
  refine ⟨heatSobolev n 2 (t / 2).toNNReal U, ?_, ?_⟩
  · rw [lowerOrderCLM_heatSobolev, hU, ← heatSobolev_add, ← Real.toNNReal_add hh.le hh.le,
      add_halves]
  · have hd : HasDerivAt
        (fun r : ℝ ↦ ‖heatSobolev n 0 r.toNNReal (lowerOrderCLM (Nat.zero_le 2) U)‖ ^ 2)
        (-2 * ∑ i : Fin n, ‖wkpCoordinateCLM (singleDerivIndex n i)
          (lowerOrderCLM one_le_two (heatSobolev n 2 (t / 2).toNNReal U))‖ ^ 2) (t - t / 2) := by
      rw [show t - t / 2 = t / 2 by ring]
      exact hasDerivAt_norm_sq_heatSobolev U hh
    refine (hd.comp_sub_const t (t / 2)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by linarith : t / 2 < t)] with r hr
    rw [hU, ← heatSobolev_add, hadd r (le_of_lt hr)]

/-- **The energy of the heat flow of a square-integrable function, in classical terms.** For
`f ∈ L²(ℝⁿ)` there is a continuous function `E` with `0 ≤ E ≤ ‖f‖₂²` (it is
`t ↦ ‖e^{tΔ} f‖₂²`) such that at every `t > 0` the partial derivatives of the smooth function
`gaussianFlow t f` are square integrable and

`E'(t) = -2 ∑ᵢ ‖∂ᵢ (gaussianFlow t f)‖₂²`. -/
theorem exists_energy_gaussianFlow {f : ℝ^n → ℝ} (hf : MemLp f 2 volume) :
    ∃ E : ℝ → ℝ, Continuous E ∧ (∀ r, 0 ≤ E r) ∧
      (∀ r, E r ≤ (eLpNorm f 2 volume).toReal ^ 2) ∧
      ∀ t, 0 < t → (∀ i : Fin n, MemLp (PDE.partialDeriv i (gaussianFlow t f)) 2 volume) ∧
        HasDerivAt E (-2 * ∑ i : Fin n,
          (eLpNorm (PDE.partialDeriv i (gaussianFlow t f)) 2 volume).toReal ^ 2) t := by
  have hm : MemLp f 2 (domainMeasure n univ) := by simpa [domainMeasure] using hf
  set u : W^{0,2}(ℝ^n) := lpToZeroOrder (hm.toLp f) with hu
  have hbase : baseRepresentative u =ᵐ[volume] f := by
    have h := hm.coeFn_toLp
    simp only [domainMeasure, Measure.restrict_univ] at h
    have hrep : baseRepresentative u = ⇑(hm.toLp f) := by
      change ⇑(wkpBaseCoordinateCLM (lpToZeroOrder (hm.toLp f))) = _
      rw [wkpBaseCoordinateCLM_lpToZeroOrder]
    rw [hrep]
    exact h
  have hnorm : ‖u‖ = (eLpNorm f 2 volume).toReal := by
    rw [hu, norm_lpToZeroOrder, Lp.norm_toLp]
    simp only [domainMeasure, Measure.restrict_univ]
  refine ⟨fun r ↦ ‖heatSobolev n 0 r.toNNReal u‖ ^ 2,
    (((continuous_heatSobolev u).comp continuous_real_toNNReal).norm).pow 2,
    fun r ↦ sq_nonneg _, fun r ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← hnorm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_heatSobolev_zero_le _ u) 2
  · obtain ⟨W, hW, hd⟩ := exists_hasDerivAt_norm_sq_heatSobolev u ht
    have hWbase : baseRepresentative (lowerOrderCLM one_le_two W) =ᵐ[volume]
        gaussianFlow t f := by
      rw [baseRepresentative_lowerOrderCLM, ← baseRepresentative_lowerOrderCLM (Nat.zero_le 2) W,
        hW, ← gaussianFlow_congr_ae ht hbase]
      have h := baseRepresentative_heatSobolev t.toNNReal u
      rwa [Real.coe_toNNReal t ht.le] at h
    have hlink : ∀ i : Fin n,
        ⇑(wkpCoordinateCLM (singleDerivIndex n i) (lowerOrderCLM one_le_two W)) =ᵐ[volume]
          PDE.partialDeriv i (gaussianFlow t f) := fun i ↦ by
      have h := wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn isOpen_univ
        (lowerOrderCLM one_le_two W)
        ((contDiff_gaussianFlow ht one_le_two hf).of_le (by simp)).contDiffOn
        (by simpa only [domainMeasure, Measure.restrict_univ] using hWbase) i
      simpa only [domainMeasure, Measure.restrict_univ] using h
    have hmem : ∀ i : Fin n, MemLp (PDE.partialDeriv i (gaussianFlow t f)) 2 volume := fun i ↦ by
      have h := Lp.memLp (wkpCoordinateCLM (singleDerivIndex n i) (lowerOrderCLM one_le_two W))
      simp only [domainMeasure, Measure.restrict_univ] at h
      exact h.ae_eq (hlink i)
    refine ⟨hmem, hd.congr_deriv ?_⟩
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Lp.norm_def]
    simp only [domainMeasure, Measure.restrict_univ]
    rw [eLpNorm_congr_ae (hlink i)]

/-- **The energy inequality of the heat equation on `ℝⁿ`.** For a square-integrable vector
field `f : ℝⁿ → ℝᵐ` and every `T`,

`∫₀ᵀ ∑ᵢ ‖∂ᵢ e^{tΔ} f‖₂² dt ≤ ½ ‖f‖₂²`.

The sum over `i` of `‖∂ᵢ g‖₂²` is the square of the `L²` norm of the gradient of `g`, with the
Hilbert–Schmidt norm of the matrix. This is the inequality
`∫₀¹ ‖∇e^{tΔ} u_loc‖₂² dt ≤ ½ ‖u_loc‖₂²` of Hou, Wang and Yang, p. 20, for every datum.

Proof: the energy identity `d/dt ‖e^{tΔ} fⱼ‖₂² = -2 ∑ᵢ ‖∂ᵢ e^{tΔ} fⱼ‖₂²` for each component,
integrated over `[s, T]`, with `‖e^{sΔ} fⱼ‖₂ ≤ ‖fⱼ‖₂`, and then `s ↓ 0`. -/
theorem lintegral_sq_eLpNorm_partialDeriv_gaussianFlow_le {m : ℕ} {f : ℝ^n → ℝ^m}
    (hf : MemLp f 2 volume) (T : ℝ) :
    ∫⁻ t in Ioo 0 T, ∑ i : Fin n, eLpNorm (PDE.partialDeriv i (gaussianFlow t f)) 2 volume ^ 2 ≤
      2⁻¹ * eLpNorm f 2 volume ^ 2 := by
  have hfj : ∀ j : Fin m, MemLp (fun x ↦ f x j) 2 volume := fun j ↦ by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hf
    exact h
  choose E hEc hE0 hEle hEd using fun j ↦ exists_energy_gaussianFlow (hfj j)
  set G : ℝ → ℝ := fun t ↦ ∑ j : Fin m, ∑ i : Fin n,
    (eLpNorm (PDE.partialDeriv i (gaussianFlow t fun x ↦ f x j)) 2 volume).toReal ^ 2 with hG
  have hG0 : ∀ t, 0 ≤ G t := fun t ↦
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  -- the dissipation of the vector field is the sum over its components
  have hpt : ∀ t, 0 < t →
      ∑ i : Fin n, eLpNorm (PDE.partialDeriv i (gaussianFlow t f)) 2 volume ^ 2 =
        ENNReal.ofReal (G t) := fun t ht ↦ by
    have hsm := contDiff_gaussianFlow ht one_le_two hf
    have hdiff : Differentiable ℝ (gaussianFlow t f) := hsm.differentiable (by simp)
    have hcont : ∀ i : Fin n, Continuous (PDE.partialDeriv i (gaussianFlow t f)) := fun i ↦
      (hsm.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcomp : ∀ (i : Fin n) (j : Fin m),
        (fun x ↦ PDE.partialDeriv i (gaussianFlow t f) x j) =
          PDE.partialDeriv i (gaussianFlow t fun y ↦ f y j) := fun i j ↦ by
      funext x
      have hflow : (gaussianFlow t fun y ↦ f y j) =
          fun x ↦ EuclideanSpace.proj j (gaussianFlow t f x) :=
        funext fun x ↦ (gaussianFlow_component t one_le_two hf x j).symm
      have hd : HasFDerivAt (fun x ↦ EuclideanSpace.proj j (gaussianFlow t f x))
          ((EuclideanSpace.proj j).comp (fderiv ℝ (gaussianFlow t f) x)) x := by
        have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x (hdiff x).hasFDerivAt
        exact h
      rw [hflow]
      simp only [PDE.partialDeriv, hd.fderiv]
      rfl
    calc ∑ i : Fin n, eLpNorm (PDE.partialDeriv i (gaussianFlow t f)) 2 volume ^ 2
        = ∑ i : Fin n, ∑ j : Fin m, ENNReal.ofReal
            ((eLpNorm (PDE.partialDeriv i (gaussianFlow t fun x ↦ f x j)) 2 volume).toReal ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [PDE.Analysis.sq_eLpNorm_two_eq_sum (hcont i).aestronglyMeasurable]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hcomp i j, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal ((hEd j t ht).1 i).eLpNorm_ne_top]
      _ = ∑ j : Fin m, ∑ i : Fin n, ENNReal.ofReal
            ((eLpNorm (PDE.partialDeriv i (gaussianFlow t fun x ↦ f x j)) 2 volume).toReal ^ 2) :=
          Finset.sum_comm
      _ = ENNReal.ofReal (G t) := by
          simp only [hG]
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _]
          exact Finset.sum_congr rfl fun j _ ↦
            (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _).symm
  -- the fundamental theorem of calculus on `[s, T]`
  have hsT : ∀ s, 0 < s → s ≤ T →
      ∫⁻ t in Ioc s T, ENNReal.ofReal (G t) ≤ 2⁻¹ * eLpNorm f 2 volume ^ 2 := fun s hs hsT ↦ by
    have hderiv : ∀ t ∈ Ioo s T, HasDerivAt (fun r ↦ -∑ j : Fin m, E j r) (2 * G t) t :=
      fun t ht ↦ by
        have h := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
          (hEd j t (hs.trans ht.1)).2).neg
        refine h.congr_deriv ?_
        rw [hG, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcont : ContinuousOn (fun r ↦ -∑ j : Fin m, E j r) (Icc s T) :=
      (continuous_finsetSum _ fun j _ ↦ hEc j).neg.continuousOn
    have hint : IntegrableOn (fun t ↦ 2 * G t) (Ioc s T) :=
      intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv
        fun t _ ↦ mul_nonneg zero_le_two (hG0 t)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsT hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mpr hint)
    rw [intervalIntegral.integral_of_le hsT] at hFTC
    have hle : ∫ t in Ioc s T, 2 * G t ≤
        ∑ j : Fin m, (eLpNorm (fun x ↦ f x j) 2 volume).toReal ^ 2 := by
      rw [hFTC]
      have h₁ : ∑ j : Fin m, E j s ≤ ∑ j : Fin m, (eLpNorm (fun x ↦ f x j) 2 volume).toReal ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hEle j s
      have h₂ : 0 ≤ ∑ j : Fin m, E j T := Finset.sum_nonneg fun j _ ↦ hE0 j T
      linarith
    have hdata : ENNReal.ofReal (∑ j : Fin m, (eLpNorm (fun x ↦ f x j) 2 volume).toReal ^ 2) =
        eLpNorm f 2 volume ^ 2 := by
      rw [PDE.Analysis.sq_eLpNorm_two_eq_sum hf.aestronglyMeasurable,
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfj j).eLpNorm_ne_top]
    rw [← ENNReal.mul_le_iff_le_inv two_ne_zero ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← hdata]
    calc ∫⁻ t in Ioc s T, 2 * ENNReal.ofReal (G t)
        = ∫⁻ t in Ioc s T, ENNReal.ofReal (2 * G t) := by
          refine lintegral_congr fun t ↦ ?_
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (∫ t in Ioc s T, 2 * G t) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun t ↦ mul_nonneg zero_le_two (hG0 t))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hle
  -- exhaust `(0, T)` by the intervals `(T/(k+2), T]`
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty (not_lt.mpr hT), Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  · have hsub : Ioo 0 T ⊆ ⋃ k : ℕ, Ioc (T / (k + 2)) T := fun t ht ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (T / t)
      refine mem_iUnion.mpr ⟨k, ?_, ht.2.le⟩
      have h := (div_lt_iff₀ ht.1).mp hk
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [ht.1]
    have hdir : Directed (· ⊆ ·) fun k : ℕ ↦ Ioc (T / (k + 2)) T :=
      directed_of_isDirected_le fun k l hkl ↦ Ioc_subset_Ioc_left
        (div_le_div_of_nonneg_left hT.le (by positivity) (by gcongr))
    calc ∫⁻ t in Ioo 0 T, ∑ i : Fin n,
          eLpNorm (PDE.partialDeriv i (gaussianFlow t f)) 2 volume ^ 2
        ≤ ∫⁻ t in ⋃ k : ℕ, Ioc (T / (k + 2)) T, ∑ i : Fin n,
          eLpNorm (PDE.partialDeriv i (gaussianFlow t f)) 2 volume ^ 2 := lintegral_mono_set hsub
      _ = ⨆ k : ℕ, ∫⁻ t in Ioc (T / (k + 2)) T, ∑ i : Fin n,
          eLpNorm (PDE.partialDeriv i (gaussianFlow t f)) 2 volume ^ 2 :=
          setLIntegral_iUnion_of_directed _ hdir
      _ ≤ 2⁻¹ * eLpNorm f 2 volume ^ 2 := iSup_le fun k ↦ by
          have hk : 0 < T / (k + 2) := by positivity
          rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hpt t (hk.trans ht.1)]
          exact hsT _ hk (div_le_self hT.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))

end HeatEquation.WholeSpace
