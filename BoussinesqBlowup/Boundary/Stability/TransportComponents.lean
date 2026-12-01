/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.SplitEvolution
public import BoussinesqBlowup.Boundary.Stability.SplitHistory
public import BoussinesqBlowup.Boundary.Stability.WeightedCharacteristics
import PDE.Analysis.Calculus.Radial.PowerSum
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The transported components of `E₄` along their characteristics

## Motivation

Ten of the sixteen components of the energy are weighted values of `W₁` at a point or at a pair
of points. Do they solve transport equations along characteristics with the dampings and
forcings of the bootstrap? This module proves it along every split of an admissible history
(step 3 of the outline, the energy; question `bb-steps`).

## The idea

The ten components of `E₄` with a transport term, the seven weighted norms `W₁ᵢ φᵢ`, `ω₁ φ₄`,
`W₁ᵢ φ_{g,i}` and the three Hölder seminorms of `W₁ᵢ ψᵢ`, solve their equations along the
characteristics of `c̄_l x + ū^N + U` on `[ε, T₀]` for every `ε ∈ (0, T₀]`, for every split of an
admissible history. The ingredients: the transport is a tangent Lipschitz field
(`IsAdmissibleHistory.exists_isTangentLipschitzField`), `W₁` is jointly continuous and jointly
differentiable with right time derivatives (`SplitHistory.IsSplit.continuousOn_remainder`,
`SplitHistory.IsSplit.differentiableWithinAt_remainder`), and `W₁` satisfies the modified system
with right time derivatives (`SplitHistory.IsSplit.hasDerivWithinAt_remainder`). The
characteristic forms `FrozenProfile.solvesAlongPaths_weighted` and
`FrozenProfile.solvesAlongPaths_holder_table` are stated from time zero; they are applied to the
histories shifted by `ε`, because the modified system is proved at positive times only.

## Main results

* `differentiableAt_decayWeight`, `differentiableAt_growWeight`, `differentiableAt_axisWeight`:
  the weights of the sup norms are differentiable on the quadrant (family: the seven weights).
* `SplitHistory.IsSplit.solvesAlongPaths_weighted`: a one-point component `W₁ᵢ ρ` with a weight
  `ρ` differentiable and nonzero on the quadrant (all splits of admissible histories, with
  `P.Spec` and the bundle; all such weights).
* `SplitHistory.IsSplit.solvesAlongPaths_holder`: a Hölder component (the same scope).
* `SplitHistory.IsSplit.solvesAlongPaths_transport`: the ten components with the dampings
  `FrozenProfile.componentDamping` and the forcings `SplitHistory.componentForcing` (the same
  scope).

## Relations

The characteristic forms are `FrozenProfile.solvesAlongPaths_weighted`
(`Stability/WeightedCharacteristics.lean`) and `FrozenProfile.solvesAlongPaths_holder_table`
(`Stability/HolderEstimate.lean`). The transport field is from `Stability/SolutionTransport.lean`,
the regularity and the equation of `W₁` from `Stability/SplitEvolution.lean`, and the weighted
equation from `Stability/WeightedForcing.lean`. `solvesAlongPaths_transport` is the two
component theorems for the ten cases.

`SplitHistory.IsSplit.solvesAlongPaths` (`Stability/ComponentCharacteristics.lean`) uses
`solvesAlongPaths_transport` for the ten transported components. For 3D Euler,
`EulerBlowup/Boundary/Stability/OnePointComponents.lean` uses the differentiability of the
weights.

## What stays open

Nothing in this module beyond its hypotheses (`P.Spec`, the bundle, an admissible history and a
split). The equations are on `[ε, T₀]` for `ε > 0`; nothing is said at `t = 0`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.103)-(5.106), Lemma 2.4 and
  Lemma A.2.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open PDE (advectiveDerivative)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}

/-! ### The weights -/

/-- `|x₁|^(-1/2)` is differentiable off the axis. -/
private theorem differentiableAt_abs_rpow {x : ℝ^2} (hx : x 0 ≠ 0) :
    DifferentiableAt ℝ (fun y : ℝ^2 ↦ |y 0| ^ (-(1 / 2) : ℝ)) x :=
  ((EuclideanSpace.proj (0 : Fin 2)).differentiableAt.abs hx).rpow_const
    (Or.inl (abs_pos.2 hx).ne')

/-- The decaying weights are differentiable on the quadrant. -/
theorem differentiableAt_decayWeight (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    DifferentiableAt ℝ (decayWeight i) x := by
  have hn : x ≠ 0 := ne_zero_of_mem_quadrant hx
  exact ((differentiableAt_abs_rpow hx.1.ne').mul
    (PDE.Analysis.Radial.hasFDerivAt_sum_mul_norm_rpow Finset.univ _ _ hn).differentiableAt).add
    (PDE.Analysis.Radial.hasFDerivAt_sum_mul_norm_rpow Finset.univ _ _ hn).differentiableAt

/-- The growing weights are differentiable on the quadrant. -/
theorem differentiableAt_growWeight (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    DifferentiableAt ℝ (growWeight i) x :=
  (differentiableAt_decayWeight i hx).add
    (PDE.Analysis.Radial.hasFDerivAt_sum_mul_norm_rpow Finset.univ _ _
      (ne_zero_of_mem_quadrant hx)).differentiableAt

/-- The axis weight is differentiable on the quadrant. -/
theorem differentiableAt_axisWeight {x : ℝ^2} (hx : x ∈ quadrant) :
    DifferentiableAt ℝ axisWeight x :=
  (differentiableAt_holderWeight 0 (ne_zero_of_mem_quadrant hx)).mul
    (differentiableAt_abs_rpow hx.1.ne')

/-! ### The components along the characteristics -/

namespace SplitHistory.IsSplit

variable {S : SplitHistory P D}

/-- The shift `(x, τ) ↦ (x, τ + c)` maps `ℝ²₊₊ × [t, ∞)` into `ℝ² × [t + c, ∞)`. -/
private theorem mapsTo_shift (c t : ℝ) :
    MapsTo (fun q : ℝ^2 × ℝ ↦ (q.1, q.2 + c)) (quadrant ×ˢ Ici t) (univ ×ˢ Ici (t + c)) :=
  fun q hq ↦ ⟨mem_univ _, by
    have h2 : t ≤ q.2 := hq.2
    simp only [mem_Ici]
    linarith⟩

/-- The shift `(x, τ) ↦ (x, τ + c)` is differentiable. -/
private theorem differentiable_shift (c : ℝ) :
    Differentiable ℝ (fun q : ℝ^2 × ℝ ↦ (q.1, q.2 + c)) :=
  differentiable_fst.prodMk (differentiable_snd.add_const c)

/-- The components of `W₁(t)` are differentiable on the quadrant for `t ∈ [0, T₀]`. -/
private theorem differentiableAt_remainder_component (hS : S.IsSplit) (hP : P.Spec)
    (C : Certificates P D B) (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ)
    (hT₀ : S.horizon ∈ lifeSpan T) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ quadrant) : DifferentiableAt ℝ ((S.remainder t).component i) x :=
  ((hS.isSplitState hP C h hT₀ ht).differentiable₁ x hx i).differentiableAt
    (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx.2)

/-- **A weighted one-point component along the characteristics.** For a weight `ρ`
differentiable and nonzero on the quadrant, `W₁ᵢ ρ` solves
`∂_t f + (c̄_l x + ū^N + U)·∇f = d^num_{i,L}(ρ) f + Fᵢ(ρ)` along the characteristics in the open
quadrant on `[ε, T₀]`, for every `ε ∈ (0, T₀]`. Proof: `FrozenProfile.solvesAlongPaths_weighted`
for the history shifted by `ε`, with the tangent Lipschitz field, the joint regularity of `W₁`
and the weighted modified equation from the modified system. -/
theorem solvesAlongPaths_weighted (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {ε : ℝ} (hε : 0 < ε) (hεT : ε ≤ S.horizon) {ρ : ℝ^2 → ℝ}
    (hρ : ∀ x ∈ quadrant, DifferentiableAt ℝ ρ x) (hρ0 : ∀ x ∈ quadrant, ρ x ≠ 0) (i : Fin 3) :
    SolvesAlongPaths quadrant (fun p _ ↦ -P.dampingCoefficient i ρ p)
      (fun p t ↦ P.weightedForcing D.approx (S.remainder t) (S.perturbation t)
        (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) ρ i p)
      (fun p t ↦ (S.remainder t).component i p * ρ p) ε S.horizon := by
  obtain ⟨K, hK⟩ := h.exists_isTangentLipschitzField hP hT₀ (hε.trans_le hεT) hε.le le_rfl
  have hv := hK.comp_add_const ε
  rw [sub_self] at hv
  refine SolvesAlongPaths.of_comp_add_const (s := ε) ?_
  rw [sub_self]
  set F : ℝ^2 × ℝ → ℝ := fun q ↦ (S.remainder (q.2 + ε)).component i q.1 * ρ q.1 with hF
  have hdiff : ∀ t ∈ Ico 0 (S.horizon - ε), ∀ p ∈ quadrant,
      DifferentiableWithinAt ℝ F (quadrant ×ˢ Ici t) (p, t) := by
    intro t ht p hp
    have h1 := hS.differentiableWithinAt_remainder hP C h hT₀ (by linarith [ht.1] : 0 < t + ε)
      (by linarith [ht.2]) (show p ∈ upperHalfPlane from hp.2) i
    have h2 := h1.comp (p, t) ((differentiable_shift ε) (p, t)).differentiableWithinAt
      (mapsTo_shift ε t)
    exact h2.mul ((hρ p hp).comp (p, t) differentiableAt_fst).differentiableWithinAt
  refine P.solvesAlongPaths_weighted D.approx (W₁ := fun τ ↦ S.remainder (τ + ε))
    (W := fun τ ↦ S.perturbation (τ + ε)) (W₂ := fun τ ↦ S.finiteRankPart (τ + ε))
    (R := fun τ ↦ S.residual (τ + ε)) (ψ₁ := fun τ ↦ S.remainderStream (τ + ε))
    (ψ := fun τ ↦ S.stream (τ + ε)) (f' := fun p t ↦ fderivWithin ℝ F (quadrant ×ˢ Ici t) (p, t))
    hv ?_ (fun t ht p hp ↦ (hdiff t ht p hp).hasFDerivWithinAt) ?_
  · -- continuity
    have hc := hS.continuousOn_remainder hP C h hT₀ i
    refine (hc.comp (differentiable_shift ε).continuous.continuousOn fun q hq ↦
      ⟨(And.left hq).2, by linarith [hq.2.1], by linarith [hq.2.2]⟩).mul ?_
    exact fun q hq ↦
      ((hρ q.1 hq.1).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  · -- the right derivative of the weighted modified equation
    intro t ht p hp
    have htε : t + ε ∈ Icc 0 S.horizon := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd := hS.hasDerivWithinAt_remainder hP C h hT₀ (by linarith [ht.1] : 0 < t + ε)
      (by linarith [ht.2]) (show p ∈ upperHalfPlane from hp.2) i
    have hw := P.hasDerivWithinAt_mul_weight D.approx (show p ∈ upperHalfPlane from hp.2) hd
      (hS.differentiableAt_remainder_component hP C h hT₀ htε i hp) (hρ p hp) (hρ0 p hp)
    have hshift : HasDerivWithinAt (fun τ : ℝ ↦ τ + ε) 1 (Ici t) t :=
      ((hasDerivAt_id' t).add_const ε).hasDerivWithinAt
    have h' := hw.scomp t hshift fun τ (hτ : t ≤ τ) ↦ (show t + ε ≤ τ + ε by linarith)
    simpa only [Function.comp_def, one_smul] using h'

/-- **The two-point equation in differential form.** If `(x, τ) ↦ W₁ⱼ(τ, x)` has the derivative
`L` within `ℝ²₊₊ × [t, ∞)` at `(p, t)` and its time slice at `p` has the right derivative
`-(c̄_l x + ū^N)·∇W₁ⱼ + d^N_j W₁ⱼ + G` of the modified system, then
`L(c̄_l p + ū^N(p) + U(p), 1) = d^N_j W₁ⱼ + (G + U·∇W₁ⱼ)`. -/
private theorem holderDerivative_apply {W₁ : ℝ → PerturbationState} {ψ : ℝ^2 → ℝ} {G : ℝ}
    {j : Fin 3} {p : ℝ^2} {t : ℝ} {L : ℝ^2 × ℝ →L[ℝ] ℝ} (hp : p ∈ quadrant)
    (hf : HasFDerivWithinAt (fun q : ℝ^2 × ℝ ↦ (W₁ q.2).component j q.1) L
      (quadrant ×ˢ Ici t) (p, t))
    (ht : HasDerivWithinAt (fun τ ↦ (W₁ τ).component j p)
      (-PDE.advectiveDerivativeWithin P.numericalTransport ((W₁ t).component j) {y | 0 ≤ y 1} p +
        P.numericalRate j p * (W₁ t).component j p + G) (Ici t) t) :
    L (P.numericalTransport p + P.modifiedVelocityField ψ p, 1) =
      P.numericalRate j p * (W₁ t).component j p +
        (G + transportTerm (P.modifiedVelocity ψ .u) (P.modifiedVelocity ψ .v)
          ((W₁ t).component j) p) := by
  have hq : IsOpen quadrant := isOpen_quadrant
  -- the time slice
  have hτ : HasDerivWithinAt (fun τ ↦ (W₁ τ).component j p) (L (0, 1)) (Ici t) t := by
    have hg : HasDerivWithinAt (fun τ : ℝ ↦ (p, τ)) ((0 : ℝ^2), (1 : ℝ)) (Ici t) t :=
      ((hasDerivAt_const t p).prodMk (hasDerivAt_id t)).hasDerivWithinAt
    exact hf.comp_hasDerivWithinAt t hg fun τ hτ ↦ ⟨hp, hτ⟩
  have h01 := (uniqueDiffWithinAt_Ici t).eq_deriv _ hτ ht
  -- the space slice
  have hx : HasFDerivAt (fun y ↦ (W₁ t).component j y)
      (L.comp ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0)) p := by
    have hg : HasFDerivAt (fun y : ℝ^2 ↦ (y, t)) ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
    have hmaps : MapsTo (fun y : ℝ^2 ↦ (y, t)) quadrant (quadrant ×ˢ Ici t) :=
      fun y hy ↦ ⟨hy, mem_Ici.2 le_rfl⟩
    exact (hf.comp p hg.hasFDerivWithinAt hmaps).hasFDerivAt (hq.mem_nhds hp)
  have hv0 : ∀ v : ℝ^2, L (v, 0) = fderiv ℝ ((W₁ t).component j) p v := fun v ↦ by
    rw [hx.fderiv]
    simp
  have hadv : PDE.advectiveDerivativeWithin P.numericalTransport ((W₁ t).component j)
      {y | 0 ≤ y 1} p = fderiv ℝ ((W₁ t).component j) p (P.numericalTransport p) := by
    rw [PDE.advectiveDerivativeWithin, hx.differentiableAt.fderivWithin
      (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1 p (le_of_lt hp.2))]
  have htr : transportTerm (P.modifiedVelocity ψ .u) (P.modifiedVelocity ψ .v)
      ((W₁ t).component j) p = fderiv ℝ ((W₁ t).component j) p (P.modifiedVelocityField ψ p) := by
    rw [← P.advectiveDerivative_modifiedVelocityField_eq (show p ∈ upperHalfPlane from hp.2)]
    rfl
  have hsplit : ((P.numericalTransport p + P.modifiedVelocityField ψ p, (1 : ℝ)) : ℝ^2 × ℝ) =
      (P.numericalTransport p, 0) + (P.modifiedVelocityField ψ p, 0) + (0, 1) := by
    ext <;> simp
  rw [hsplit, map_add, map_add, hv0, hv0, h01, hadv, htr]
  ring

/-- **A Hölder component along the two-point characteristics.** The component
`(W₁ⱼ ψⱼ(x) - W₁ⱼ ψⱼ(z)) gⱼ(x - z)` solves its equation of Lemma 2.4 on the pairs of distinct points
of the open quadrant over `[ε, T₀]`, for every `ε ∈ (0, T₀]`, with the damping and forcing of the
bootstrap. Proof: `FrozenProfile.solvesAlongPaths_holder_table` for the history shifted by `ε`,
with the equation of `W₁ⱼ` along the field in the differential form `holderDerivative_apply`. -/
theorem solvesAlongPaths_holder (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {ε : ℝ} (hε : 0 < ε) (hεT : ε ≤ S.horizon) (j : Fin 3) :
    SolvesAlongPaths (EnergyComponent.holder j).domain (P.componentDamping D B (.holder j))
      (S.componentForcing B (.holder j))
      (fun p t ↦ (EnergyComponent.holder j).value (S.remainder t) (S.perturbation t) p)
      ε S.horizon := by
  obtain ⟨K, hK⟩ := h.exists_isTangentLipschitzField hP hT₀ (hε.trans_le hεT) hε.le le_rfl
  have hv := hK.comp_add_const ε
  rw [sub_self] at hv
  refine SolvesAlongPaths.of_comp_add_const (s := ε) ?_
  rw [sub_self]
  set F : ℝ^2 × ℝ → ℝ := fun q ↦ (S.remainder (q.2 + ε)).component j q.1 with hF
  have hdiff : ∀ t ∈ Ico 0 (S.horizon - ε), ∀ p ∈ quadrant,
      DifferentiableWithinAt ℝ F (quadrant ×ˢ Ici t) (p, t) := by
    intro t ht p hp
    have h1 := hS.differentiableWithinAt_remainder hP C h hT₀ (by linarith [ht.1] : 0 < t + ε)
      (by linarith [ht.2]) (show p ∈ upperHalfPlane from hp.2) j
    exact h1.comp (p, t) ((differentiable_shift ε) (p, t)).differentiableWithinAt
      (mapsTo_shift ε t)
  have hderiv : ∀ t ∈ Ico 0 (S.horizon - ε), ∀ p ∈ quadrant, HasDerivWithinAt
      (fun τ ↦ (S.remainder (τ + ε)).component j p)
      (-PDE.advectiveDerivativeWithin P.numericalTransport ((S.remainder (t + ε)).component j)
          {y | 0 ≤ y 1} p + P.numericalRate j p * (S.remainder (t + ε)).component j p +
        P.modifiedForcing D.approx (S.remainder (t + ε)) (S.perturbation (t + ε))
          (S.finiteRankPart (t + ε)) (S.residual (t + ε)) (S.remainderStream (t + ε))
          (S.stream (t + ε)) j p) (Ici t) t := by
    intro t ht p hp
    have hd := hS.hasDerivWithinAt_remainder hP C h hT₀ (by linarith [ht.1] : 0 < t + ε)
      (by linarith [ht.2]) (show p ∈ upperHalfPlane from hp.2) j
    have hshift : HasDerivWithinAt (fun τ : ℝ ↦ τ + ε) 1 (Ici t) t :=
      ((hasDerivAt_id' t).add_const ε).hasDerivWithinAt
    have h' := hd.scomp t hshift fun τ (hτ : t ≤ τ) ↦ (show t + ε ≤ τ + ε by linarith)
    simpa only [Function.comp_def, one_smul] using h'
  exact P.solvesAlongPaths_holder_table B.stability D.approx
    (W₁ := fun τ ↦ S.remainder (τ + ε)) (W := fun τ ↦ S.perturbation (τ + ε))
    (ψ₁ := fun τ ↦ S.remainderStream (τ + ε)) (U := fun τ ↦ S.velocity (τ + ε))
    (R := fun x τ ↦ S.holderForcing j x (τ + ε))
    (f' := fun p t ↦ fderivWithin ℝ F (quadrant ×ˢ Ici t) (p, t)) hv
    ((hS.continuousOn_remainder hP C h hT₀ j).comp (differentiable_shift ε).continuous.continuousOn
      fun q hq ↦ ⟨hq.1.2, by linarith [hq.2.1], by linarith [hq.2.2]⟩)
    (fun t ht p hp ↦ (hdiff t ht p hp).hasFDerivWithinAt)
    fun t ht p hp ↦ holderDerivative_apply (W₁ := fun τ ↦ S.remainder (τ + ε)) (t := t) hp
      (hdiff t ht p hp).hasFDerivWithinAt (hderiv t ht p hp)

/-- **The ten transported components of `E₄` along their characteristics**: every component
other than the six scalars solves its equation on `[ε, T₀]`, `ε ∈ (0, T₀]`, with the damping
`FrozenProfile.componentDamping` and the forcing `SplitHistory.componentForcing` of the
bootstrap. These are ten of the sixteen equations of Lemma A.2. Proof: by cases, from
`solvesAlongPaths_weighted` for the decaying, axis and growing weights and
`solvesAlongPaths_holder` for the Hölder components. -/
theorem solvesAlongPaths_transport (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {ε : ℝ} (hε : 0 < ε) (hεT : ε ≤ S.horizon) (c : EnergyComponent)
    (hc : ∀ l, c ≠ .scalar l) :
    SolvesAlongPaths c.domain (P.componentDamping D B c) (S.componentForcing B c)
      (fun p t ↦ c.value (S.remainder t) (S.perturbation t) p) ε S.horizon := by
  cases c with
  | decay i =>
    exact hS.solvesAlongPaths_weighted hP C h hT₀ hε hεT
      (fun x hx ↦ differentiableAt_decayWeight i hx) (fun x hx ↦ (decayWeight_pos i hx).ne') i
  | axis =>
    exact hS.solvesAlongPaths_weighted hP C h hT₀ hε hεT
      (fun x hx ↦ differentiableAt_axisWeight hx) (fun x hx ↦ (axisWeight_pos hx).ne') 0
  | grow i =>
    exact hS.solvesAlongPaths_weighted hP C h hT₀ hε hεT
      (fun x hx ↦ differentiableAt_growWeight i hx) (fun x hx ↦ (growWeight_pos i hx).ne') i
  | holder i => exact hS.solvesAlongPaths_holder hP C h hT₀ hε hεT i
  | scalar l => exact absurd rfl (hc l)

end SplitHistory.IsSplit

end Boussinesq.BoundaryBlowup
