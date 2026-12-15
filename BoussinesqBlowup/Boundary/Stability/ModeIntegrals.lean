/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.NearField
public import BoussinesqBlowup.Boundary.FiniteRank.Bounds
public import BoussinesqBlowup.Boundary.Stability.NonlinearJets
public import BoussinesqBlowup.Boundary.Stability.NonlinearDecomposition
public import BoussinesqBlowup.Boundary.Interfaces.NonlinearTables
public import BoussinesqBlowup.Boundary.FiniteRank.KernelJets
import Upstream.PDEAtlas.Analysis.MeasureTheory.Integral.WeightedPair
import PDE.Analysis.Calculus.HalfSpaceGluing

/-!
# Linear quantities of the finite-rank part and the time integrals of the modes

## Motivation

How is a quantity that depends linearly on the finite-rank part `Ŵ₂` or on its stream function,
such as its velocity at a point or its strain flow, bounded by time integrals over the modes?
This module proves the bound for every such quantity (step 4 of the outline, the bootstrap: the
bound keeps the finite-rank inputs of the nonlinear terms within their tables; question
`bb-steps`).

## The idea

For a separated representation `F̂_m(τ) = ∑_k φ_{mk}(τ) G_{mk}`, `Ψ̂_m(τ) = ∑_k φ_{mk}(τ) Ψ_{mk}`
of the approximate space-time solutions, the finite-rank part and its stream are the fixed
combinations `Ŵ₂(t) = ∑_{m,k} C_{mk}(t) G_{mk}` and `Ψ̂₂(t) = ∑_{m,k} C_{mk}(t) Ψ_{mk}` with
`C_{mk}(t) = ∫₀ᵗ a_m(r) φ_{mk}(t - r) dr`. Any quantity `Q` that commutes with finite combinations
of functions `C²` on the closed upper half-plane (`IsLinearOnC2`), such as a velocity quantity of a
stream at a point, its difference at two points, or a component of the strain flow `Ŵ_{2,M}`,
therefore satisfies the bound (5.90) of Chen and Hou, Part I:
`|Q(Ŵ₂(t))| ≤ ∑_m C_m ∫₀^∞ |Q(F̂_m(τ))| dτ` when `|a_m| ≤ C_m` on `[0, t]`.

The mechanism is the one of (5.90). The quantity `Q` passes through the finite sums, so
`Q(Ŵ₂(t)) = ∑_m ∫₀ᵗ a_m(r) Q(F̂_m(t - r)) dr`, and each of these scalar Duhamel integrals is at
most the bound `C_m` of the coefficient times the integral of `|Q(F̂_m)|` over all times. The
right side does not depend on the solution, so it can be compared with a table of the modes.
Linearity is asked on `C²` functions only, because the velocity quantities and the strain flow
are built from derivatives within the closed upper half-plane and from jets at the origin, and
these are additive on such functions.

## Main results

* `FiniteRankData.HasSeparatedModes.strainPairCost_ne_top`: the two one-point bounds make the
  physical pair cost finite, even for zero coefficient caps (all separated modes).

* `IsLinearOnC2 Q`: the quantity `Q` commutes with finite combinations of functions `C²` on the
  closed upper half-plane (construction). `IsLinearOnC2.sub`, `IsLinearOnC2.mul_const`:
  differences and constant multiples of such quantities are of this kind (all such quantities).
* `isLinearOnC2_strainFreeVelocity`, `isLinearOnC2_strainFlowScalar`: the velocity quantities of a
  stream and the strain flow of Part I (5.110b) at a point are of this kind (all velocity
  quantities, components and points).
* `strainFlowTerm_component_eq`: the components of the strain flow of a state are the strain-flow
  scalars of its components (all states and points).
* `FiniteRankData.SeparatedSolution.ofReal_abs_combination_le`: the bound (5.90) for a linear
  quantity of a combination of the spatial fields (all separated representations, all quantities
  linear on `C²` functions, all fields `C²` on the closed upper half-plane, all coefficient
  functions continuous and bounded on `[0, t]`).
* `FiniteRankData.SeparatedSolution.sum_streamDuhamel_eq`,
  `FiniteRankData.SeparatedSolution.solutionStream_eq'`: the streams as combinations of the spatial
  streams (all separated representations). The same for the states is
  `FiniteRankData.SeparatedSolution.solution_component_eq` of `FiniteRank/KernelJets.lean`.

## Relations

The separated representation is `FiniteRankData.SeparatedSolution`
(`Interfaces/SeparatedModes.lean`), the coefficients `C_{mk}` are
`FiniteRankData.SeparatedSolution.remainderCoeff` (`FiniteRank/NearField.lean`), and the stream
of the finite-rank part is `finiteRankStream` (`FiniteRank/Operator.lean`). The scalar step is
`ofReal_abs_integral_mul_le` of `FiniteRank/Bounds.lean`; the bound here is the argument of the
derivative bounds of that module for a general linear quantity instead of a derivative at a
point. The linearity of the velocity quantities is `strainFreeVelocity_sum_smul`
(`Interfaces/Velocity.lean`). The strain flow is `strainFlowTerm`
(`Stability/NonlinearDecomposition.lean`) and `strainFlowScalar`
(`Interfaces/NonlinearTables.lean`); its jets at the origin are derivatives within the closed
upper half-plane by `mixedDerivAtOrigin_eq_partialDerivWithin` and
`xxDerivAtOrigin_eq_partialDerivWithin` (`Stability/NonlinearJets.lean`).

The results are used in `Certificates.nonlinearTableState_of_coefficients`
(`Stability/SplitNonlinearBounds.lean`). It applies `ofReal_abs_combination_le` to the velocity
quantities of `Ψ̂₂` at a point, to their differences at two points, to the strain flow of `Ŵ₂`
and to its weighted difference at two points, and compares the right sides with the tables of
`NonlinearTableCertificates`.

## What stays open

The time integrals `∫₀^∞ |Q(F̂_m(τ))| dτ` are not computed.
Only the one-point strain bound `strainFlow_ge` remains an independent time-integral table.
The velocity observations and the strain increment use their physical costs. Finiteness
does not verify the combined numerical margin.
The bounds `|a_m| ≤ C_m` of the
coefficients are hypotheses here, and so is the regularity of the spatial fields; for the modes
it comes from `FiniteRankData.Spec.separated`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (4.19), (5.90), (5.110) and its
  Supplementary material I, Sections 8.1.2 and 8.5.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set
open PDE (partialDerivWithin)

set_option linter.missingDocs true

/-- `Q` commutes with finite combinations of functions `C²` on the closed upper half-plane:
`Q(∑ᵢ cᵢ fᵢ) = ∑ᵢ cᵢ Q(fᵢ)`. -/
def IsLinearOnC2 (Q : (ℝ^2 → ℝ) → ℝ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (c : ι → ℝ) (f : ι → ℝ^2 → ℝ),
    (∀ i ∈ s, ContDiffOn ℝ 2 (f i) {x | 0 ≤ x 1}) →
      Q (fun x ↦ ∑ i ∈ s, c i * f i x) = ∑ i ∈ s, c i * Q (f i)

namespace IsLinearOnC2

variable {Q Q' : (ℝ^2 → ℝ) → ℝ}

/-- The difference of two linear quantities is linear. -/
theorem sub (h : IsLinearOnC2 Q) (h' : IsLinearOnC2 Q') : IsLinearOnC2 fun f ↦ Q f - Q' f :=
  fun ι s c f hf ↦ by
    dsimp only
    rw [h ι s c f hf, h' ι s c f hf, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A linear quantity times a constant is linear. -/
theorem mul_const (h : IsLinearOnC2 Q) (a : ℝ) : IsLinearOnC2 fun f ↦ Q f * a :=
  fun ι s c f hf ↦ by
    dsimp only
    rw [h ι s c f hf, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

end IsLinearOnC2

private theorem fun_sum_eq_sum_smul {ι : Type} (s : Finset ι) (c : ι → ℝ) (f : ι → ℝ^2 → ℝ) :
    (fun x ↦ ∑ i ∈ s, c i * f i x) = ∑ i ∈ s, c i • f i := by
  funext x
  simp [Finset.sum_apply]

/-- **The velocity quantities of a stream at a point are linear** on streams `C²` on the closed
upper half-plane. So the bound (5.90) applies to the velocity of the stream `Ψ̂₂` of the
finite-rank part at a point and, with `IsLinearOnC2.sub`, to its difference at two points.
Proof: `strainFreeVelocity_sum_smul`. -/
theorem isLinearOnC2_strainFreeVelocity (g : VelocityComponent) (x : ℝ^2) :
    IsLinearOnC2 fun ψ ↦ strainFreeVelocity ψ g x := fun ι s c f hf ↦ by
  rw [fun_sum_eq_sum_smul]
  exact strainFreeVelocity_sum_smul s c f hf g x

/-- The components of the strain flow are the strain-flow scalars of the components. This reduces
the strain flow of a state to a quantity of one scalar function, to which
`isLinearOnC2_strainFlowScalar` applies. Proof: the formula `strainFlowTerm_component` and the
definition of the jets at the origin. -/
theorem strainFlowTerm_component_eq (G : PerturbationState) (j : Fin 3) (x : ℝ^2) :
    (strainFlowTerm G).component j x = strainFlowScalar j (G.component j) x := by
  have h : G.originJet j = originJetScalar j (G.component j) := by
    fin_cases j <;>
      simp [PerturbationState.originJet, originJetScalar, PerturbationState.component]
  rw [strainFlowTerm_component, strainFlowScalar, h]

private theorem closedUpperHalfPlane_isClosed : IsClosed {y : ℝ^2 | 0 ≤ y 1} :=
  isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous

/-- A partial derivative within the closed upper half-plane commutes with combinations of
`C¹` functions. -/
private theorem partialDerivWithin_fun_sum {ι : Type} (s : Finset ι) (c : ι → ℝ)
    (f : ι → ℝ^2 → ℝ) (hf : ∀ i ∈ s, ContDiffOn ℝ 1 (f i) {x | 0 ≤ x 1}) (l : Fin 2) :
    partialDerivWithin l (fun x ↦ ∑ i ∈ s, c i * f i x) {y | 0 ≤ y 1} =
      fun x ↦ ∑ i ∈ s, c i * partialDerivWithin l (f i) {y | 0 ≤ y 1} x := by
  funext x
  rw [fun_sum_eq_sum_smul, PDE.partialDerivWithin_sum_smul s c f l closedUpperHalfPlane_isClosed
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1)
    (fun i hi ↦ (hf i hi).differentiableOn one_ne_zero) x]
  rfl

/-- The second derivatives within the closed upper half-plane commute with combinations of `C²`
functions. -/
private theorem partialDerivWithin_partialDerivWithin_fun_sum {ι : Type} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ℝ^2 → ℝ) (hf : ∀ i ∈ s, ContDiffOn ℝ 2 (f i) {x | 0 ≤ x 1})
    (l l' : Fin 2) (x : ℝ^2) :
    partialDerivWithin l' (partialDerivWithin l (fun x ↦ ∑ i ∈ s, c i * f i x) {y | 0 ≤ y 1})
        {y | 0 ≤ y 1} x =
      ∑ i ∈ s, c i *
        partialDerivWithin l' (partialDerivWithin l (f i) {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x := by
  have hU := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  rw [partialDerivWithin_fun_sum s c f (fun i hi ↦ (hf i hi).of_le (by norm_num)) l]
  rw [partialDerivWithin_fun_sum s c _ (fun i hi ↦ (hf i hi).partialDerivWithin (m := 1) l hU
    (by norm_num)) l']

private theorem contDiffOn_fun_sum {ι : Type} (s : Finset ι) (c : ι → ℝ) (f : ι → ℝ^2 → ℝ)
    (hf : ∀ i ∈ s, ContDiffOn ℝ 2 (f i) {x | 0 ≤ x 1}) :
    ContDiffOn ℝ 2 (fun x ↦ ∑ i ∈ s, c i * f i x) {x | 0 ≤ x 1} :=
  ContDiffOn.sum fun i hi ↦ contDiffOn_const.mul (hf i hi)

/-- **The strain flow at a point is linear** on functions `C²` on the closed upper
half-plane. So the bound (5.90) applies to the strain flow `Ŵ_{2,M}` of the finite-rank part.
Proof: the first derivatives within the closed upper half-plane are additive on `C¹` functions,
and for a `C²` function the jet at the origin is a second derivative within the closed upper
half-plane, which is additive too. -/
theorem isLinearOnC2_strainFlowScalar (j : Fin 3) (x : ℝ^2) :
    IsLinearOnC2 fun f ↦ strainFlowScalar j f x := fun ι s c f hf ↦ by
  have hF := contDiffOn_fun_sum s c f hf
  have hd : ∀ l : Fin 2, partialDerivWithin l (fun x ↦ ∑ i ∈ s, c i * f i x) {y | 0 ≤ y 1} x =
      ∑ i ∈ s, c i * partialDerivWithin l (f i) {y | 0 ≤ y 1} x := fun l ↦ by
    rw [partialDerivWithin_fun_sum s c f (fun i hi ↦ (hf i hi).of_le (by norm_num)) l]
  have hjet : originJetScalar j (fun x ↦ ∑ i ∈ s, c i * f i x) =
      ∑ i ∈ s, c i * originJetScalar j (f i) := by
    fin_cases j
    · change mixedDerivAtOrigin _ = ∑ i ∈ s, c i * mixedDerivAtOrigin (f i)
      rw [mixedDerivAtOrigin_eq_partialDerivWithin hF,
        partialDerivWithin_partialDerivWithin_fun_sum s c f hf 1 0]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [mixedDerivAtOrigin_eq_partialDerivWithin (hf i hi)]
    · change mixedDerivAtOrigin _ = ∑ i ∈ s, c i * mixedDerivAtOrigin (f i)
      rw [mixedDerivAtOrigin_eq_partialDerivWithin hF,
        partialDerivWithin_partialDerivWithin_fun_sum s c f hf 1 0]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [mixedDerivAtOrigin_eq_partialDerivWithin (hf i hi)]
    · change xxDerivAtOrigin _ = ∑ i ∈ s, c i * xxDerivAtOrigin (f i)
      rw [xxDerivAtOrigin_eq_partialDerivWithin hF,
        partialDerivWithin_partialDerivWithin_fun_sum s c f hf 0 0]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [xxDerivAtOrigin_eq_partialDerivWithin (hf i hi)]
  simp only [strainFlowScalar, hd, hjet, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonnegative relaxation scales the price of precisely the same signed increments. -/
theorem FiniteRankData.strainPairCost_mul (D : FiniteRankData) (cap : D.Mode → ENNReal)
    (factor : ENNReal) (j : Fin 3) (x z : ℝ^2) :
    D.strainPairCost (fun mode ↦ factor * cap mode) j x z =
      factor * D.strainPairCost cap j x z := by
  simp only [strainPairCost, Finset.mul_sum, mul_assoc]

/-- A linear observation of a separated mode is measurable in time on the full open ray;
neither global integrability nor continuity across the stopping time is required. -/
theorem FiniteRankData.HasSeparatedModes.aemeasurable_observation {D : FiniteRankData}
    (sep : D.HasSeparatedModes) {Q : (ℝ^2 → ℝ) → ℝ} (linear : IsLinearOnC2 Q)
    (mode : D.Mode) (j : Fin 3) :
    AEMeasurable (fun time ↦ Q ((D.solution mode time).component j))
      (volume.restrict (Ioi 0)) := by
  obtain ⟨repr, regular, -, -, -⟩ := sep.exists_separated
  have eval (time : ℝ) : Q ((D.solution mode time).component j) =
      ∑ k, repr.coeff mode k time * Q ((repr.field mode k).component j) := by
    rw [repr.solution_component_eq]
    exact linear _ Finset.univ _ _ fun k _ ↦
      ((regular mode k j).of_le (by norm_num)).contDiffOn
  simp_rw [eval]
  refine Finset.univ.aemeasurable_fun_sum fun k _ ↦ AEMeasurable.mul_const ?_ _
  exact aemeasurable_Ioi_of_forall_Ioc fun bound _ ↦
    (repr.aestronglyMeasurable_coeff mode k bound).aemeasurable.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

/-- Finite one-point costs imply a finite two-point price without sacrificing the cancellation
in the price itself. A zero cap does not require the corresponding integral to be finite. -/
theorem FiniteRankData.HasSeparatedModes.strainPairCost_ne_top {D : FiniteRankData}
    (sep : D.HasSeparatedModes) (cap : D.Mode → ENNReal) (j : Fin 3) (x z : ℝ^2)
    (height : ℝ^2 → ℝ) (bound : ∀ y ∈ ({x, z} : Set (ℝ^2)),
      ∑ mode, cap mode * ∫⁻ time in Ioi 0, ENNReal.ofReal
        |strainFlowScalar j ((D.solution mode time).component j) y| ≤ ENNReal.ofReal (height y)) :
    D.strainPairCost cap j x z ≠ ⊤ := by
  have estimate := MeasureTheory.sum_lintegral_abs_weighted_sub_le
    (μ := volume.restrict (Ioi 0)) Finset.univ cap
    (fun mode time ↦ strainFlowScalar j ((D.solution mode time).component j) x)
    (fun mode time ↦ strainFlowScalar j ((D.solution mode time).component j) z)
    (holderWeight j x) (holderWeight j z)
    (fun mode _ ↦ sep.aemeasurable_observation (isLinearOnC2_strainFlowScalar j x) mode j)
  apply ne_top_of_le_ne_top _ estimate
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bound x (by simp))) ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bound z (by simp)))
      ENNReal.ofReal_ne_top⟩

namespace FiniteRankData.SeparatedSolution

variable {P : FrozenProfile} {D : FiniteRankData} (R : D.SeparatedSolution)
  {W₁ W : ℝ → PerturbationState}

/-- **Part I (5.90) for a linear quantity of a combination of the spatial fields.** If `Q` is
linear on `C²` functions, the fields `f_{mk}` are `C²` on the closed upper half-plane, and the
coefficient functions `a_m` are continuous on `[0, t]` with `|a_m| ≤ C_m` there, then
`|Q(∑_{m,k} C_{mk}(t) f_{mk})| ≤ ∑_m C_m ∫₀^∞ |Q(∑_k φ_{mk}(τ) f_{mk})| dτ`. The right side
depends on the coefficient functions only through their bounds, so it can be compared with a
table of the modes (`Certificates.nonlinearTableState_of_coefficients`). Proof: by linearity the
left side is `|∑_m ∫₀ᵗ a_m(r) Q(∑_k φ_{mk}(t - r) f_{mk}) dr|`; then the triangle inequality over
the modes and the scalar bound `ofReal_abs_integral_mul_le` for each mode. -/
theorem ofReal_abs_combination_le {Q : (ℝ^2 → ℝ) → ℝ} (hQ : IsLinearOnC2 Q)
    (f : ∀ m, Fin (R.size m) → ℝ^2 → ℝ) (hf : ∀ m k, ContDiffOn ℝ 2 (f m k) {x | 0 ≤ x 1})
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {C : D.Mode → ℝ}
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    ENNReal.ofReal |Q (fun x ↦ ∑ m, ∑ k, R.remainderCoeff a m k t * f m k x)| ≤
      ∑ m, ENNReal.ofReal (C m) *
        ∫⁻ τ in Ioi 0, ENNReal.ofReal |Q (fun x ↦ ∑ k, R.coeff m k τ * f m k x)| := by
  have hG : ∀ m τ, Q (fun x ↦ ∑ k, R.coeff m k τ * f m k x) = ∑ k, R.coeff m k τ * Q (f m k) :=
    fun m τ ↦ hQ _ Finset.univ _ _ fun k _ ↦ hf m k
  have hint : ∀ m k, IntervalIntegrable (fun r ↦ a m r * R.coeff m k (t - r)) volume 0 t :=
    fun m k ↦ intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
      (R.bounded_coeff m k t) (hc m)
  have hflat : (fun x ↦ ∑ m, ∑ k, R.remainderCoeff a m k t * f m k x) =
      fun x ↦ ∑ p ∈ (Finset.univ : Finset D.Mode).sigma
          (fun m ↦ (Finset.univ : Finset (Fin (R.size m)))),
        R.remainderCoeff a p.1 p.2 t * f p.1 p.2 x := by
    funext x
    rw [Finset.sum_sigma]
  have hQsum : Q (fun x ↦ ∑ m, ∑ k, R.remainderCoeff a m k t * f m k x) =
      ∑ m, ∫ r in 0..t, a m r * Q (fun x ↦ ∑ k, R.coeff m k (t - r) * f m k x) := by
    rw [hflat, hQ _ _ _ _ fun p _ ↦ hf p.1 p.2, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [hG, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [remainderCoeff, ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun r _ ↦ by ring
    · simpa only [mul_assoc] using (hint m k).mul_const (Q (f m k))
  rw [hQsum]
  refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ abs_nonneg _]
  exact Finset.sum_le_sum fun m _ ↦ ofReal_abs_integral_mul_le (a := a m)
    (G := fun τ ↦ Q fun x ↦ ∑ k, R.coeff m k τ * f m k x) ht (hC m)

/-- Expand a Duhamel stream with an arbitrary family of spatial factors, allowing exact and
numerical streams to use the same scalar integrals. -/
theorem sum_streamDuhamel_of_repr {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (spatial : ∀ m, Fin (R.size m) → ℝ^2 → ℝ)
    (timeStream : D.Mode → ℝ → ℝ^2 → ℝ)
    (repr : ∀ m τ, timeStream m τ = ∑ k, R.coeff m k τ • spatial m k)
    (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    ∑ m, streamDuhamel (a m) (timeStream m) t =
      ∑ m, ∑ k, R.remainderCoeff a m k t • spatial m k := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show timeStream m = _ from funext (repr m)]
  exact streamDuhamel_sum_smul _ _ _ _ fun k _ ↦ intervalIntegrable_mul_kernel ht
    (R.aestronglyMeasurable_coeff m k t) (R.bounded_coeff m k t) (hc m)

/-- **The Duhamel stream as a combination of the spatial streams**: for coefficient functions
continuous on `[0, t]`, `∑_m ∫₀ᵗ a_m(s) Ψ̂_m(t - s) ds = ∑_{m,k} C_{mk}(t) Ψ_{mk}`. This is the
form of the stream `Ψ̂₂` to which `ofReal_abs_combination_le` applies. Proof: the time integral
of each mode is a finite sum of scalar integrals (`streamDuhamel_sum_smul`), which exist because
the time coefficients are bounded and measurable and `a_m` is continuous. -/
theorem sum_streamDuhamel_eq {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    ∑ m, streamDuhamel (a m) (D.solutionStream m) t =
      fun x ↦ ∑ m, ∑ k, R.remainderCoeff a m k t * R.stream m k x := by
  rw [R.sum_streamDuhamel_of_repr _ _ R.solutionStream_eq ht hc]
  funext x
  simp [Finset.sum_apply, remainderCoeff]

/-- The stream of a mode at time `τ` as a combination of the spatial streams. -/
theorem solutionStream_eq' (m : D.Mode) (τ : ℝ) :
    D.solutionStream m τ = fun x ↦ ∑ k, R.coeff m k τ * R.stream m k x := by
  rw [R.solutionStream_eq m τ]
  funext x
  simp [Finset.sum_apply]

end FiniteRankData.SeparatedSolution

end Boussinesq.BoundaryBlowup
