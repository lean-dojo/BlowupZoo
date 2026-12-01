/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PDE.Analysis.TrilinearForm
public import Upstream.PDEAtlas.Analysis.Evolution.Time.WeakDerivative.InitialValue

/-!
# Weak solutions of an abstract quadratic evolution equation

## Motivation

The uniqueness theorem of Prodi and Serrin (the condition (1.3) of Hou, Wang and Yang,
arXiv:2509.25116v3, p. 2) is a statement about the Navier–Stokes equations, but its proof uses
only a few structural facts. Which ones? We write the equation as

`∂ₜ (ι u) + A u + B(u, u) = 0`, `u(0) = u₀`,

for a path `u` in an energy space `E`, with a pivot map `ι : E → H` into a Hilbert space (the
mass), a bilinear form `a` for `A` (the dissipation), a trilinear form `b` for `B` (the
convection) and a constraint subspace `K` (the divergence-free fields). What does a weak
solution in the sense of Definition 1 of the paper know about itself?

## The idea

A weak solution is tested in time against smooth functions `θ` that vanish near `T`, and in
space against the vectors of a set `𝒟`. The definition puts no condition on `𝒟`; the theorems
assume that its span is dense in `K`. For one test vector `ψ` the scalar function
`t ↦ ⟨ι u(t), ι ψ⟩` satisfies a weak equation with an initial value, which we integrate
(`ae_eq_sub_intervalIntegral_of_forall_test`). When `E` is second countable, a countable dense
set of test vectors gives one null set of times for all of `K`:

`⟨ι u(t), ι ψ⟩ = ⟨u₀, ι ψ⟩ + ∫₀ᵗ g(s)(ψ) ds`, `g(s) = -(A u(s) + B(u(s), u(s)))`,

for every `ψ ∈ K` and almost every `t`. So `ι u(t)` tends to `u₀` weakly on `ι K` as `t → 0`.
With the energy inequality, and a datum in the closure of `ι K`, the convergence is strong.

## Main results

* `IsWeakSolution` and `HasEnergyInequality`: the definitions.
* `IsWeakSolution.ae_inner_eq` (**all** weak solutions, for a second countable space `E` and a
  test set whose span is dense in `K`): the integrated equation on `K`, with one null set of
  times.
* `IsWeakSolution.exists_ae_norm_sub_le` (**all** weak solutions with the energy inequality and
  a datum in the closure of `ι K`, under the same hypotheses and for a nonnegative form `a`):
  `ι u(t) → u₀` in norm as `t → 0`, along almost every `t`.

## Relations

Uses the staged `ae_eq_sub_intervalIntegral_of_forall_test`. PDEAtlas's
`HasIntegratedDualDerivativeOn` is the integrated equation for a derivative given in advance;
here the derivative is the quadratic expression `quadraticDual a b (u s)`, and it is only
integrable in time. PDEAtlas's theorems on quadratic equations carry a bound of the trilinear
form as the hypothesis `ContinuousTrilinearForm.IsBoundedBy`; here no such hypothesis is
needed, because every continuous trilinear form has one
(`ContinuousTrilinearForm.exists_isBoundedBy`). Used by `IsWeakSolution.exists_cross_identity`
and `ae_eq_of_isWeakSolution`.

## What stays open

Existence of weak solutions is not addressed. The definition has no forcing term.
-/

@[expose] public section

open MeasureTheory Set Filter PDE.Analysis
open scoped ContDiff Topology

set_option linter.missingDocs true

namespace PDE.Analysis.ContinuousTrilinearForm

/-- A form that is skew in its last two arguments when the first lies in a submodule `S`
vanishes at `(u, v, v)` for `u ∈ S`. This is PDEAtlas's `IsSkewInLastTwo.diagonal_eq_zero` on a
submodule. -/
theorem IsSkewInLastTwoOn.diagonal_eq_zero {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : ContinuousTrilinearForm E V V} {S : Submodule ℝ E} (hB : B.IsSkewInLastTwoOn S) {u : E}
    (hu : u ∈ S) (v : V) : B u v v = 0 := by
  have h := hB u hu v v
  linarith

-- The operator norm of a three-fold nested continuous linear map is found only with a deeper
-- search for pending instances than the default one.
set_option maxSynthPendingDepth 3 in
/-- **Every continuous trilinear form is bounded.** There is `C ≥ 0` with
`|B u v w| ≤ C ‖u‖ ‖v‖ ‖w‖` for all `u`, `v`, `w`: the operator norm of `B` as a map into the
continuous bilinear forms. So the hypothesis `IsBoundedBy` of a theorem can always be met. -/
theorem exists_isBoundedBy {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : ContinuousTrilinearForm E F G) : ∃ C : ℝ, 0 ≤ C ∧ B.IsBoundedBy C :=
  ⟨‖B‖, norm_nonneg B, fun u v w ↦ (norm_apply_le_last_two B u v w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v))
      (norm_nonneg w))⟩

end PDE.Analysis.ContinuousTrilinearForm

namespace PDE.Analysis.Evolution.WeakStrong

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The functional `ψ ↦ -(a(e, ψ) + b(e, e, ψ))`: the time derivative that the equation
`∂ₜ (ι u) + A u + B(u, u) = 0` prescribes at the state `e`. -/
def quadraticDual (a : E →L[ℝ] E →L[ℝ] ℝ) (b : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (e : E) :
    StrongDual ℝ E :=
  -(a e + b e e)

variable {ι : E →L[ℝ] H} {a : E →L[ℝ] E →L[ℝ] ℝ} {b : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
  {K : Submodule ℝ E} {𝒟 : Set E} {T : ℝ} {u₀ : H} {u : ℝ → E}

/-- The prescribed derivative at the state `e`, applied to `ψ`, is `-(a(e, ψ) + b(e, e, ψ))`. -/
@[simp]
theorem quadraticDual_apply (e ψ : E) : quadraticDual a b e ψ = -(a e ψ + b e e ψ) := rfl

/-- The prescribed derivative at the state `0` is `0`. -/
@[simp]
theorem quadraticDual_zero : quadraticDual a b 0 = 0 := by
  ext ψ
  simp

/-- The prescribed derivative depends continuously on the state. -/
theorem continuous_quadraticDual : Continuous (quadraticDual a b) :=
  (a.continuous.add (b.continuous.clm_apply continuous_id)).neg

/-- The prescribed derivative grows at most quadratically: there is `C ≥ 0` with
`‖-(A e + B(e, e))‖ ≤ C (1 + ‖e‖²)` for every state `e`. -/
theorem exists_norm_quadraticDual_le (a : E →L[ℝ] E →L[ℝ] ℝ)
    (b : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : E, ‖quadraticDual a b e‖ ≤ C * (1 + ‖e‖ ^ 2) := by
  obtain ⟨κ, -, hκ⟩ := ContinuousTrilinearForm.exists_isBoundedBy b
  refine ⟨‖a‖ + max κ 0, by positivity, fun e ↦ ?_⟩
  have h1 : ‖e‖ ≤ 1 + ‖e‖ ^ 2 := by nlinarith [sq_nonneg (‖e‖ - 1), norm_nonneg e]
  have h2 : ‖b e e‖ ≤ max κ 0 * ‖e‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ (hκ e e ψ).trans ?_
    have h0 : 0 ≤ ‖e‖ * ‖e‖ * ‖ψ‖ := by positivity
    calc κ * ‖e‖ * ‖e‖ * ‖ψ‖ = κ * (‖e‖ * ‖e‖ * ‖ψ‖) := by ring
      _ ≤ max κ 0 * (‖e‖ * ‖e‖ * ‖ψ‖) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ = max κ 0 * ‖e‖ ^ 2 * ‖ψ‖ := by ring
  have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
  rw [quadraticDual, norm_neg]
  calc ‖a e + b e e‖ ≤ ‖a e‖ + ‖b e e‖ := norm_add_le _ _
    _ ≤ ‖a‖ * ‖e‖ + max κ 0 * ‖e‖ ^ 2 := add_le_add (a.le_opNorm e) h2
    _ ≤ (‖a‖ + max κ 0) * (1 + ‖e‖ ^ 2) := by
      nlinarith [le_max_right κ 0, sq_nonneg ‖e‖]

/-- **A weak solution** of `∂ₜ (ι u) + A u + B(u, u) = 0` on `(0, T)` with the initial value
`u₀`, in the energy class. The path `u` in `E` is measurable, with values in the constraint
subspace `K` at almost every time. The path `ι u` is bounded in `H`, and `u` is square
integrable in `E`. For every test vector `ψ ∈ 𝒟` and every smooth `θ` with compact support in
`(-∞, T)`

`-∫₀ᵀ θ' ⟨ι u, ι ψ⟩ + ∫₀ᵀ θ (a(u, ψ) + b(u, u, ψ)) = θ(0) ⟨u₀, ι ψ⟩`.

The test set `𝒟` is arbitrary here. The theorems about weak solutions assume that its span is
dense in `K`; without that the weak form says little. For the Navier–Stokes equations this is
property 1 of Definition 1 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 2) for the test
fields `θ(t) ψ(x)`. -/
structure IsWeakSolution (ι : E →L[ℝ] H) (a : E →L[ℝ] E →L[ℝ] ℝ)
    (b : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (K : Submodule ℝ E) (𝒟 : Set E) (T : ℝ) (u₀ : H)
    (u : ℝ → E) : Prop where
  /-- The path is measurable on `(0, T)`. -/
  aestronglyMeasurable : AEStronglyMeasurable u (volume.restrict (Ioo 0 T))
  /-- The path stays in the constraint subspace. -/
  mem : ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t ∈ K
  /-- `ι u ∈ L^∞(0, T; H)`. -/
  bound : ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖ι (u t)‖ ≤ M
  /-- `u ∈ L²(0, T; E)`. -/
  integrable_sq : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioo 0 T)
  /-- The weak form, tested with `θ(t) ψ`. -/
  weakForm : ∀ ψ ∈ 𝒟, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Iio T →
    -(∫ t in Ioo 0 T, deriv θ t * inner ℝ (ι (u t)) (ι ψ)) +
      (∫ t in Ioo 0 T, θ t * (a (u t) ψ + b (u t) (u t) ψ)) = θ 0 * inner ℝ u₀ (ι ψ)

/-- **The energy inequality** `½ ‖ι u(t)‖² + ∫₀ᵗ a(u, u) ≤ ½ ‖u₀‖²` for almost every
`t ∈ (0, T)`. The integral is Bochner's, which is `0` when `a(u, u)` is not integrable on
`(0, t)`; for a weak solution it is integrable (`IsWeakSolution.integrableOn_apply_self`). -/
def HasEnergyInequality (ι : E →L[ℝ] H) (a : E →L[ℝ] E →L[ℝ] ℝ) (T : ℝ) (u₀ : H)
    (u : ℝ → E) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    2⁻¹ * ‖ι (u t)‖ ^ 2 + ∫ s in (0 : ℝ)..t, a (u s) (u s) ≤ 2⁻¹ * ‖u₀‖ ^ 2

/-- A path that agrees with a weak solution at almost every time of `(0, T)` is a weak
solution. -/
theorem IsWeakSolution.congr_ae {u' : ℝ → E} (h : IsWeakSolution ι a b K 𝒟 T u₀ u)
    (hu : u' =ᵐ[volume.restrict (Ioo 0 T)] u) : IsWeakSolution ι a b K 𝒟 T u₀ u' where
  aestronglyMeasurable := h.aestronglyMeasurable.congr hu.symm
  mem := by
    filter_upwards [h.mem, hu] with t ht htu
    rwa [htu]
  bound := by
    obtain ⟨M, hM⟩ := h.bound
    refine ⟨M, ?_⟩
    filter_upwards [hM, hu] with t ht htu
    rwa [htu]
  integrable_sq := h.integrable_sq.congr (hu.mono fun t ht ↦ by simp only [ht])
  weakForm ψ hψ θ hθ hc hT := by
    have e₁ : ∫ t in Ioo 0 T, deriv θ t * inner ℝ (ι (u' t)) (ι ψ) =
        ∫ t in Ioo 0 T, deriv θ t * inner ℝ (ι (u t)) (ι ψ) :=
      integral_congr_ae (hu.mono fun t ht ↦ by simp only [ht])
    have e₂ : ∫ t in Ioo 0 T, θ t * (a (u' t) ψ + b (u' t) (u' t) ψ) =
        ∫ t in Ioo 0 T, θ t * (a (u t) ψ + b (u t) (u t) ψ) :=
      integral_congr_ae (hu.mono fun t ht ↦ by simp only [ht])
    rw [e₁, e₂]
    exact h.weakForm ψ hψ θ hθ hc hT

/-- The energy inequality passes to a path that agrees at almost every time of `(0, T)`. -/
theorem HasEnergyInequality.congr_ae {u' : ℝ → E} (h : HasEnergyInequality ι a T u₀ u)
    (hu : u' =ᵐ[volume.restrict (Ioo 0 T)] u) : HasEnergyInequality ι a T u₀ u' := by
  have hu' : ∀ᵐ s ∂volume, s ∈ Ioo 0 T → u' s = u s := (ae_restrict_iff' measurableSet_Ioo).mp hu
  filter_upwards [h, hu, ae_restrict_mem measurableSet_Ioo] with t ht htu htm
  have hint : ∫ s in (0 : ℝ)..t, a (u' s) (u' s) = ∫ s in (0 : ℝ)..t, a (u s) (u s) := by
    refine intervalIntegral.integral_congr_ae (hu'.mono fun s hs hsm ↦ ?_)
    rw [uIoc_of_le htm.1.le] at hsm
    rw [hs ⟨hsm.1, hsm.2.trans_lt htm.2⟩]
  rw [htu, hint]
  exact ht

/-- A weak solution is square integrable in time with values in `E`. -/
theorem IsWeakSolution.memLp_two (h : IsWeakSolution ι a b K 𝒟 T u₀ u) :
    MemLp u 2 (volume.restrict (Ioo 0 T)) :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr h.integrable_sq

/-- The dissipation `a(u, u)` of a weak solution is integrable on `(0, T)`. -/
theorem IsWeakSolution.integrableOn_apply_self (h : IsWeakSolution ι a b K 𝒟 T u₀ u) :
    IntegrableOn (fun s ↦ a (u s) (u s)) (Ioo 0 T) :=
  memLp_one_iff_integrable.1 (a.memLp_of_bilin 1 h.memLp_two h.memLp_two)

/-- The prescribed derivative of a weak solution is integrable in time, with values in the
dual of `E`. -/
theorem IsWeakSolution.integrableOn_quadraticDual (h : IsWeakSolution ι a b K 𝒟 T u₀ u) :
    IntegrableOn (fun s ↦ quadraticDual a b (u s)) (Ioo 0 T) := by
  obtain ⟨C, -, hC⟩ := exists_norm_quadraticDual_le a b
  have hbound : IntegrableOn (fun s ↦ C * (1 + ‖u s‖ ^ 2)) (Ioo 0 T) :=
    ((integrableOn_const (by simp)).add h.integrable_sq).const_mul _
  exact hbound.mono' (continuous_quadraticDual.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ hC (u s))

/-- **The integrated equation for one test vector.** Let `u` be a weak solution. For `ψ ∈ 𝒟`
and almost every `t ∈ (0, T)`,
`⟨ι u(t), ι ψ⟩ = ⟨u₀, ι ψ⟩ + ∫₀ᵗ g(s)(ψ) ds` with `g(s) = -(A u(s) + B(u(s), u(s)))`. -/
theorem IsWeakSolution.ae_inner_eq_of_mem (h : IsWeakSolution ι a b K 𝒟 T u₀ u) {ψ : E}
    (hψ : ψ ∈ 𝒟) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), inner ℝ (ι (u t)) (ι ψ) =
      inner ℝ u₀ (ι ψ) + ∫ s in (0 : ℝ)..t, quadraticDual a b (u s) ψ := by
  obtain ⟨M, hM⟩ := h.bound
  have hf : IntegrableOn (fun t ↦ inner ℝ (ι (u t)) (ι ψ)) (Ioo 0 T) := by
    have hm : AEStronglyMeasurable (fun t ↦ inner ℝ (ι (u t)) (ι ψ))
        (volume.restrict (Ioo 0 T)) :=
      ((continuous_id.inner continuous_const).comp ι.continuous).comp_aestronglyMeasurable
        h.aestronglyMeasurable
    refine (integrableOn_const (C := M * ‖ι ψ‖) (by simp)).mono' hm ?_
    filter_upwards [hM] with t ht
    exact (norm_inner_le_norm _ _).trans (by gcongr)
  have hγ : IntegrableOn (fun t ↦ a (u t) ψ + b (u t) (u t) ψ) (Ioo 0 T) := by
    refine (((h.integrableOn_quadraticDual).apply_continuousLinearMap ψ).neg).congr
      (Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.neg_apply, quadraticDual_apply, neg_neg]
  filter_upwards [ae_eq_sub_intervalIntegral_of_forall_test hf hγ (h.weakForm ψ hψ)] with t ht
  rw [ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  simp only [quadraticDual_apply]

/-- **The integrated equation on the constraint subspace.** Let `u` be a weak solution, let
`E` be second countable, and let the span of the test set `𝒟` be dense in `K`. For almost
every `t ∈ (0, T)`, and every `ψ ∈ K`,

`⟨ι u(t), ι ψ⟩ = ⟨u₀, ι ψ⟩ + ∫₀ᵗ g(s)(ψ) ds`, `g(s) = -(A u(s) + B(u(s), u(s)))`.

The null set of times does not depend on `ψ`: a countable dense subset of `𝒟` gives it, and
both sides are continuous linear functionals of `ψ`. -/
theorem IsWeakSolution.ae_inner_eq [SecondCountableTopology E]
    (h : IsWeakSolution ι a b K 𝒟 T u₀ u)
    (hdense : (K : Set E) ⊆ closure (Submodule.span ℝ 𝒟 : Set E)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ ψ ∈ K, inner ℝ (ι (u t)) (ι ψ) =
      inner ℝ u₀ (ι ψ) + ∫ s in (0 : ℝ)..t, quadraticDual a b (u s) ψ := by
  obtain ⟨𝒟₀, h𝒟₀sub, h𝒟₀c, h𝒟₀d⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace 𝒟).exists_countable_dense_subset
  have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ ψ ∈ 𝒟₀, inner ℝ (ι (u t)) (ι ψ) =
      inner ℝ u₀ (ι ψ) + ∫ s in (0 : ℝ)..t, quadraticDual a b (u s) ψ :=
    (ae_ball_iff h𝒟₀c).mpr fun ψ hψ ↦ h.ae_inner_eq_of_mem (h𝒟₀sub hψ)
  filter_upwards [hall, ae_restrict_mem measurableSet_Ioo] with t ht htm ψ hψ
  have hgi : IntervalIntegrable (fun s ↦ quadraticDual a b (u s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htm.1.le).mpr
      ((h.integrableOn_quadraticDual).mono_set fun s hs ↦ ⟨hs.1, hs.2.trans_lt htm.2⟩)
  -- the difference of the two sides, as a functional of the test vector
  set L : StrongDual ℝ E := (innerSL ℝ (ι (u t))).comp ι - (innerSL ℝ u₀).comp ι -
    ∫ s in (0 : ℝ)..t, quadraticDual a b (u s) with hL
  have hLapp : ∀ φ : E, L φ = inner ℝ (ι (u t)) (ι φ) - inner ℝ u₀ (ι φ) -
      ∫ s in (0 : ℝ)..t, quadraticDual a b (u s) φ := fun φ ↦ by
    rw [hL, sub_apply, sub_apply, ContinuousLinearMap.intervalIntegral_apply hgi]
    rfl
  have h0 : 𝒟₀ ⊆ (LinearMap.ker (L : E →ₗ[ℝ] ℝ) : Set E) := fun φ hφ ↦ by
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hLapp, ht φ hφ]
    ring
  have h1 : 𝒟 ⊆ (LinearMap.ker (L : E →ₗ[ℝ] ℝ) : Set E) :=
    h𝒟₀d.trans (closure_minimal h0 L.isClosed_ker)
  have h2 : ψ ∈ LinearMap.ker (L : E →ₗ[ℝ] ℝ) :=
    closure_minimal (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h1)) L.isClosed_ker
      (hdense hψ)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hLapp] at h2
  linarith

/-- **A weak solution takes its datum strongly.** Let `u` be a weak solution with the energy
inequality, let the form `a` be nonnegative on the diagonal, let `E` be second countable and
the span of the test set `𝒟` dense in `K`, and let the datum `u₀` lie in the closure of
`ι K`. Then for every `ε > 0` there is `δ > 0` with `‖ι u(t) - u₀‖ ≤ ε` for
almost every `t ∈ (0, δ)`.

Proof: on `ι K` the integrated equation gives weak convergence, with the rate `∫₀ᵗ ‖g‖`. The
energy inequality gives `‖ι u(t)‖ ≤ ‖u₀‖`. So
`‖ι u(t) - u₀‖² ≤ 2 ⟨u₀ - ι u(t), u₀⟩`, and `u₀` is close to some `ι ψ`. -/
theorem IsWeakSolution.exists_ae_norm_sub_le [SecondCountableTopology E]
    (h : IsWeakSolution ι a b K 𝒟 T u₀ u)
    (hdense : (K : Set E) ⊆ closure (Submodule.span ℝ 𝒟 : Set E)) (ha : ∀ x, 0 ≤ a x x)
    (hE : HasEnergyInequality ι a T u₀ u) (hu₀ : u₀ ∈ closure (ι '' (K : Set E))) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T), t < δ → ‖ι (u t) - u₀‖ ≤ ε := by
  -- a vector of `K` whose mass is close to the datum
  have hη : 0 < ε ^ 2 / (8 * (‖u₀‖ + 1)) := by positivity
  obtain ⟨_, ⟨ψ, hψK, rfl⟩, hψ⟩ := Metric.mem_closure_iff.mp hu₀ _ hη
  -- the primitive of the norm of the prescribed derivative is small near `0`
  have hgn : Integrable ((Ioo 0 T).indicator fun s ↦ ‖quadraticDual a b (u s)‖) volume :=
    IntegrableOn.integrable_indicator (h.integrableOn_quadraticDual).norm measurableSet_Ioo
  have hcont := hgn.continuous_primitive 0
  have hG0 : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      (Ioo 0 T).indicator (fun s ↦ ‖quadraticDual a b (u s)‖) s) (𝓝 0) (𝓝 0) := by
    have h0 := hcont.tendsto 0
    rwa [intervalIntegral.integral_same] at h0
  have hθ : 0 < ε ^ 2 / (4 * (‖ψ‖ + 1)) := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hG0.eventually (gt_mem_nhds hθ))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h.ae_inner_eq hdense, hE, ae_restrict_mem measurableSet_Ioo]
    with t ht htE htm htδ
  have hgi : IntervalIntegrable (fun s ↦ quadraticDual a b (u s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htm.1.le).mpr
      ((h.integrableOn_quadraticDual).mono_set fun s hs ↦ ⟨hs.1, hs.2.trans_lt htm.2⟩)
  -- the weak rate
  have hrate : |inner ℝ (ι (u t) - u₀) (ι ψ)| ≤ ε ^ 2 / (4 * (‖ψ‖ + 1)) * ‖ψ‖ := by
    rw [inner_sub_left, ht ψ hψK, add_sub_cancel_left,
      ← ContinuousLinearMap.intervalIntegral_apply hgi, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (intervalIntegral.norm_integral_le_integral_norm htm.1.le).trans ?_
    have hsame : ∫ s in (0 : ℝ)..t, ‖quadraticDual a b (u s)‖ = ∫ s in (0 : ℝ)..t,
        (Ioo 0 T).indicator (fun s ↦ ‖quadraticDual a b (u s)‖) s := by
      rw [intervalIntegral.integral_of_le htm.1.le, intervalIntegral.integral_of_le htm.1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hsm : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt htm.2⟩
      exact (indicator_of_mem hsm fun s ↦ ‖quadraticDual a b (u s)‖).symm
    rw [hsame]
    have hlt := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos htm.1]; exact htδ)
    exact hlt.le
  -- the energy inequality without its dissipation
  have hnorm : ‖ι (u t)‖ ≤ ‖u₀‖ := by
    have hdiss : 0 ≤ ∫ s in (0 : ℝ)..t, a (u s) (u s) :=
      intervalIntegral.integral_nonneg htm.1.le fun s _ ↦ ha (u s)
    have hsq : ‖ι (u t)‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  -- the square of the distance
  have hsq : ‖ι (u t) - u₀‖ ^ 2 ≤ ε ^ 2 := by
    have hexp := norm_sub_sq_real (ι (u t)) u₀
    have hsplit : inner ℝ (ι (u t) - u₀) u₀ =
        inner ℝ (ι (u t) - u₀) (u₀ - ι ψ) + inner ℝ (ι (u t) - u₀) (ι ψ) := by
      rw [← inner_add_right, sub_add_cancel]
    have hself : inner ℝ (ι (u t) - u₀) u₀ = inner ℝ (ι (u t)) u₀ - ‖u₀‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hcs : |inner ℝ (ι (u t) - u₀) (u₀ - ι ψ)| ≤
        2 * ‖u₀‖ * (ε ^ 2 / (8 * (‖u₀‖ + 1))) := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · exact (norm_sub_le _ _).trans (by linarith)
      · rw [← dist_eq_norm]
        exact hψ.le
    have hsq2 : ‖ι (u t)‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by gcongr
    have e1 : 2 * ‖u₀‖ * (ε ^ 2 / (8 * (‖u₀‖ + 1))) ≤ ε ^ 2 / 4 := by
      rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← mul_assoc]
      have : ‖u₀‖ * (‖u₀‖ + 1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        linarith
      nlinarith [sq_nonneg ε, norm_nonneg u₀]
    have e2 : ε ^ 2 / (4 * (‖ψ‖ + 1)) * ‖ψ‖ ≤ ε ^ 2 / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ε, norm_nonneg ψ]
    have h3 := abs_le.mp hcs
    have h4 := abs_le.mp hrate
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp hsq

end PDE.Analysis.Evolution.WeakStrong
