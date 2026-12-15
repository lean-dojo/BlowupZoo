/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.StateEvolution
public import BoussinesqBlowup.Boundary.Stability.ModifiedSystem
import BoussinesqBlowup.Boundary.Stream.DecayingStream
import BoussinesqBlowup.Boundary.FiniteRank.Regularity
import PDE.Analysis.Evolution.FiniteRankResponse.Discontinuous

/-!
# The energy component along a split: regularity in space and time and the modified system

## Motivation

Is the part `W₁` of the perturbation regular enough in space and time to be followed along
characteristics, and which equation does it solve there? This module proves the regularity of
`W₁` along a split of an admissible history and the modified system (5.104) with right time
derivatives (step 3 of the outline, the energy; question `bb-steps`).

## The idea

Along an admissible history split as `W = W₁ + Ŵ₂` on `[0, T₀]`, the energy component `W₁` is,
on the open upper half-plane, the total state minus the profile minus the finite combination
`Ŵ₂(t) = ∑_{m,k} C_{mk}(t) G_{mk}` of the separated representation, whose coefficients
`C_{mk}(t) = ∫₀ᵗ a_m(r) φ_{mk}(t - r) dr` have right derivatives at every time, the stopping
times included. This gives the regularity that the characteristic forms of the components of
`E₄` use, and the modified system (5.104) with right time derivatives at every `t ∈ (0, T₀)`.

The equation is the difference of two equations: the perturbation system for `W` and the equation
(4.21b) of `Ŵ₂`, both with right time derivatives. The algebra of
`Stability/ModifiedSystem.lean` turns the difference of their right sides into the modified
system. Two of its hypotheses are proved here and in `Stability/PoissonError.lean`: the strain
of the stream `ψ - Ψ̂₂` of `W₁` is the functional `c_ω(ω₁)`, because `ω₁ = -ω̄` far away and `ω̄`
decays, so that `ω₁` is a decaying vorticity.

## Main results

* `FiniteRankData.SeparatedSolution.differentiableWithinAt_remainderField`,
  `FiniteRankData.SeparatedSolution.continuousOn_remainderField`: `Ŵ₂` is jointly differentiable
  within `ℝ² × [t, ∞)` and jointly continuous (all separated representations with `C³` spatial
  states and time coefficients that are integrals of their derivatives with one jump).
* `SplitHistory.IsSplit.remainder_component_eq`: `W₁ = A - W̄ - Ŵ₂` on the open upper half-plane,
  with the total state `A` (all splits of admissible histories).
* `SplitHistory.IsSplit.differentiableWithinAt_remainder`,
  `SplitHistory.IsSplit.continuousOn_remainder`: the joint differentiability from the right in
  time and the joint continuity of `W₁` (all splits of admissible histories, with `P.Spec` and
  the bundle).
* `SplitHistory.IsSplit.streamStrain_remainderStream`: the strain of `ψ - Ψ̂₂` is `c_ω(ω₁)`, the
  hypothesis `hs₁` of the modified system (the same scope).
* `SplitHistory.IsSplit.hasDerivWithinAt_remainder`: **the modified system (5.104) from the
  right** at every `t ∈ (0, T₀)` and every point of the open upper half-plane (the same scope).

## Relations

The perturbation system along an admissible history is
`IsAdmissibleHistory.hasDerivAt_perturbation` (`Stability/StateEvolution.lean`), the equation of
`W - Ŵ₂` is `FiniteRankData.HasWeakEvolution.hasDerivWithinAt_sub_finiteRankPart`
(`FiniteRank/Evolution.lean`), and the algebra is
`FrozenProfile.Spec.finiteRankRemainderDeriv_eq` (`Stability/ModifiedSystem.lean`). The separated
form of `Ŵ₂` and the far-field identity `W₁ = -W̄` are from `FiniteRank/NearField.lean` and
`FiniteRank/Regularity.lean`; the facts at one time are `SplitHistory.IsSplit.isSplitState`
(`Stability/SplitState.lean`). The strain of a decaying vorticity is
`IsHalfPlaneStream.streamStrain_eq_of_decay` (`Stream/DecayingStream.lean`).

`Stability/TransportComponents.lean` uses the regularity and the equation for the ten transported
components of `E₄`, `Stability/RemainderTendency.lean` and `Stability/StrainComponents.lean` use
them for the strain scalars, and `Stability/StrainRegularity.lean` uses the strain identity. For
3D Euler, `EulerBlowup/Boundary/Stability/SplitEvolution.lean` uses the regularity of `Ŵ₂`.

## What stays open

Nothing in this module beyond its hypotheses (`P.Spec`, the bundle, an admissible history and a
split). The equation is proved at positive times below the horizon and at points of the open
upper half-plane only.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (4.19)-(4.21) and (5.104).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter MeasureTheory PDE.Analysis.Evolution
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}

/-! ### The finite-rank part in space and time -/

namespace FiniteRankData.SeparatedSolution

variable (R : D.SeparatedSolution) {a : D.Mode → ℝ → ℝ} {u : ℝ}

/-- The coefficients `C_{mk}(t) = ∫₀ᵗ a_m(r) φ_{mk}(t - r) dr` have right derivatives at every
`t ∈ [0, u)`, the stopping time included, when the time coefficients are primitives with one jump
and the coefficient functions `a_m` are continuous on `[0, u]`. -/
theorem differentiableWithinAt_remainderCoeff (hcoef : R.HasCoefficientDerivatives)
    (hT : ∀ m, 0 < D.stoppingTime m)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 u)) (m : D.Mode)
    (n : Fin (R.size m)) {t : ℝ} (ht : 0 ≤ t) (htu : t < u) :
    DifferentiableWithinAt ℝ (R.remainderCoeff a m n) (Ici t) t := by
  obtain ⟨J, hJ⟩ := hcoef.hasDerivWithJump m n
  have h := hasDerivWithinAt_integral_smul_of_hasDerivWithJump hJ (hT m) (ha m) ht htu
  simp only [smul_eq_mul] at h
  exact h.differentiableWithinAt

/-- **`Ŵ₂` is jointly differentiable from the right in time**: `(x, τ) ↦ Ŵ₂ⱼ(τ, x)` written as
`∑_{m,k} C_{mk}(τ) G_{mk,j}(x)` is differentiable within `ℝ² × [t, ∞)` at every `(x, t)` with
`t ∈ [0, u)`. -/
theorem differentiableWithinAt_remainderField (hcoef : R.HasCoefficientDerivatives)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hT : ∀ m, 0 < D.stoppingTime m)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 u)) {t : ℝ}
    (ht : 0 ≤ t) (htu : t < u) (j : Fin 3) (x : ℝ^2) :
    DifferentiableWithinAt ℝ (fun q : ℝ^2 × ℝ ↦ R.remainderField a q.2 j q.1)
      (univ ×ˢ Ici t) (x, t) := by
  simp only [remainderField]
  refine DifferentiableWithinAt.fun_sum fun m _ ↦ DifferentiableWithinAt.fun_sum fun n _ ↦ ?_
  have hsnd : DifferentiableWithinAt ℝ (Prod.snd : ℝ^2 × ℝ → ℝ) (univ ×ˢ Ici t) (x, t) :=
    differentiableWithinAt_snd
  have hC := (R.differentiableWithinAt_remainderCoeff hcoef hT ha m n ht htu).comp (x, t) hsnd
    fun q (hq : q ∈ univ ×ˢ Ici t) ↦ hq.2
  have hG : DifferentiableAt ℝ (fun q : ℝ^2 × ℝ ↦ (R.field m n).component j q.1) (x, t) :=
    (((hfield m n j).differentiable (by norm_num)) x).comp (x, t) differentiableAt_fst
  exact hC.mul hG.differentiableWithinAt

/-- `Ŵ₂` is jointly continuous on `ℝ² × [0, u]`. -/
theorem continuousOn_remainderField
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 u)) (j : Fin 3) :
    ContinuousOn (fun q : ℝ^2 × ℝ ↦ R.remainderField a q.2 j q.1) (univ ×ˢ Icc 0 u) := by
  simp only [remainderField]
  refine continuousOn_finsetSum _ fun m _ ↦ continuousOn_finsetSum _ fun n _ ↦ ?_
  exact ((R.continuousOn_remainderCoeff ha m n).comp continuousOn_snd fun q hq ↦ (And.right hq)).mul
    (((hfield m n j).continuous).comp continuous_fst).continuousOn

end FiniteRankData.SeparatedSolution

/-! ### The energy component in space and time -/

namespace SplitHistory.IsSplit

variable {S : SplitHistory P D}

/-- On the open upper half-plane `W₁ = A - W̄ - Ŵ₂` on `[0, T₀]`, with the total state `A`. -/
theorem remainder_component_eq (hS : S.IsSplit) (hP : P.Spec) (R : D.SeparatedSolution)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon) (i : Fin 3) {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    (S.remainder t).component i y = (totalState S.sol t).component i y -
      P.state.component i y - R.remainderField S.coefficient t i y :=
  finiteRankRemainder_component_eq hP R
    (fun τ hτ ↦ (h.contDiff_temperature (Icc_subset_lifeSpan hT₀ hτ)).differentiable
      (by norm_num)) hS.eq_sub hS.continuousOn_coefficient ht i hy

/-- **`W₁` is jointly differentiable from the right in time** at every point of the open upper
half-plane and every time `t ∈ (0, T₀)`: `(x, τ) ↦ W₁ᵢ(τ, x)` is differentiable within
`ℝ² × [t, ∞)` at `(x, t)`. The transport along characteristics needs this. Proof:
`W₁ = A - W̄ - Ŵ₂` near the point; the total state is differentiable, the profile is smooth in
the open half-plane, and `Ŵ₂` is differentiable from the right in time. -/
theorem differentiableWithinAt_remainder (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : 0 < t) (htT : t < S.horizon) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (i : Fin 3) :
    DifferentiableWithinAt ℝ (fun q : ℝ^2 × ℝ ↦ (S.remainder q.2).component i q.1)
      (univ ×ˢ Ici t) (x, t) := by
  obtain ⟨R, hfield, hcoef, -, -⟩ := C.separated.exists_separated
  obtain ⟨L, hL⟩ := h.exists_hasFDerivAt_totalState hT₀ ⟨ht, htT⟩ hx i
  have hA := hL.differentiableAt.differentiableWithinAt (s := univ ×ˢ Ici t)
  have hW : DifferentiableAt ℝ (fun q : ℝ^2 × ℝ ↦ P.state.component i q.1) (x, t) :=
    ((contDiffAt_state_component hP hx i).differentiableAt (by norm_num)).comp (x, t)
      differentiableAt_fst
  have hF := R.differentiableWithinAt_remainderField hcoef hfield C.spaceTime.stoppingTime_pos
    hS.continuousOn_coefficient ht.le htT i x
  refine ((hA.sub hW.differentiableWithinAt).sub hF).congr_of_eventuallyEq ?_ ?_
  · have hU : upperHalfPlane ×ˢ Iio S.horizon ∈ 𝓝 ((x, t) : ℝ^2 × ℝ) :=
      prod_mem_nhds (isOpen_upperHalfPlane.mem_nhds hx) (Iio_mem_nhds htT)
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with q hq hq'
    exact hS.remainder_component_eq hP R h hT₀ ⟨ht.le.trans hq'.2, hq.2.le⟩ i hq.1
  · exact hS.remainder_component_eq hP R h hT₀ ⟨ht.le, htT.le⟩ i hx

/-- **`W₁` is jointly continuous** on the open upper half-plane over `[0, T₀]`. Proof: the same
decomposition `W₁ = A - W̄ - Ŵ₂`, term by term. -/
theorem continuousOn_remainder (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    (i : Fin 3) :
    ContinuousOn (fun q : ℝ^2 × ℝ ↦ (S.remainder q.2).component i q.1)
      (upperHalfPlane ×ˢ Icc 0 S.horizon) := by
  obtain ⟨R, hfield, -, -, -⟩ := C.separated.exists_separated
  have hA := (h.continuousOn_totalState i).mono
    (prod_mono (subset_univ upperHalfPlane) (Icc_subset_lifeSpan hT₀))
  have hW : ContinuousOn (fun q : ℝ^2 × ℝ ↦ P.state.component i q.1)
      (upperHalfPlane ×ˢ Icc 0 S.horizon) := fun q hq ↦
    ((contDiffAt_state_component hP hq.1 i).continuousAt.comp continuous_fst.continuousAt
      ).continuousWithinAt
  have hF := (R.continuousOn_remainderField hfield hS.continuousOn_coefficient i).mono
    (prod_mono (subset_univ upperHalfPlane) subset_rfl)
  exact ((hA.sub hW).sub hF).congr fun q hq ↦
    hS.remainder_component_eq hP R h hT₀ hq.2 i hq.1

/-- **The strain of the stream of `W₁` is `c_ω(ω₁)`** at every time of the split: `ψ - Ψ̂₂` is
the half-plane stream function of `ω₁`, which is `C²` up to the boundary, odd, bounded on bounded
sets and equal to `-ω̄` outside a ball, with `|ω̄| ≲ ⟨x⟩^{ᾱ₁}`, `ᾱ₁ < -1/3`; Part I (5.67) for
decaying vorticities applies. This is the hypothesis `hs₁` of the modified system. Proof: a bound
of `ω₁` on a ball by compactness and the decay of `ω̄` outside it give the decay of `ω₁`; then
`IsHalfPlaneStream.streamStrain_eq_of_decay`. -/
theorem streamStrain_remainderStream (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    streamStrain (S.remainderStream t) = strainAtOrigin (S.remainder t).omega := by
  have hst := hS.isSplitState hP C h hT₀ ht
  obtain ⟨R, hfield, -, -, -⟩ := C.separated.exists_separated
  obtain ⟨ρ, hρ⟩ := h.exists_support hT₀
  obtain ⟨C₀, hC₀⟩ := hP.vorticity_decay
  have htL := Icc_subset_lifeSpan hT₀ ht
  have hc : ∀ m, ContinuousOn (S.coefficient m) (Icc 0 t) := fun m ↦
    (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)
  set R' := max (max ρ (2 * B.spaceTime.support)) 0
  -- `ω₁` is `C²` up to the boundary
  have hω : ContDiffOn ℝ 2 (S.remainder t).omega {x | 0 ≤ x 1} := by
    have e : (S.remainder t).omega = fun y ↦ (S.sol.vorticity y t - P.vorticity y) -
        R.remainderField S.coefficient t 0 y := by
      change (S.remainder t).component 0 = _
      rw [hS.eq_sub t ht, PerturbationState.sub_component,
        show (S.finiteRankPart t).component 0 = R.remainderField S.coefficient t 0 from
          R.duhamelSum_component_eq ht.1 hc 0]
      rfl
    rw [e]
    exact (((h.contDiff_vorticity htL).of_le (by norm_num)).contDiffOn.sub
      (hP.vorticity_regular.contDiffOn.of_le (by norm_num))).sub
      ((R.contDiff_remainderField hfield _ t 0).of_le (by norm_num)).contDiffOn
  -- a bound on the bounded part
  have hK : IsCompact ({x : ℝ^2 | 0 ≤ x 1} ∩ Metric.closedBall 0 R') :=
    (isCompact_closedBall (0 : ℝ^2) R').inter_left
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hω.continuousOn.mono inter_subset_left)
  set β := -P.farFieldExponent
  have hβ : 0 < β := by
    have := hP.farFieldExponent_mem
    simp only [mem_Ioo] at this
    linarith [this.2]
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hdecay : ∀ x ∈ upperHalfPlane, |(S.remainder t).omega x| ≤
      max C₀ (max M 0 * (1 + R') ^ β) * (1 + ‖x‖) ^ (-β) := by
    intro x hx
    have hpos : 0 < (1 + ‖x‖) ^ (-β) := Real.rpow_pos_of_pos (by positivity) _
    by_cases hxR : ‖x‖ ≤ R'
    · have h1 : |(S.remainder t).omega x| ≤ max M 0 :=
        (hM x ⟨show 0 ≤ x 1 from le_of_lt hx, mem_closedBall_zero_iff.2 hxR⟩).trans
          (le_max_left _ _)
      have h2 : (1 + R') ^ (-β) ≤ (1 + ‖x‖) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have h3 : (1 + R') ^ β * (1 + R') ^ (-β) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      calc |(S.remainder t).omega x| ≤ max M 0 * ((1 + R') ^ β * (1 + R') ^ (-β)) := by
            rw [h3, mul_one]; exact h1
        _ ≤ max M 0 * (1 + R') ^ β * (1 + ‖x‖) ^ (-β) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
    · have hfar := finiteRankRemainder_eq_neg (hρ) C.spaceTime.support.2 hS.eq_sub ht 0 hx
        ((le_max_left _ _).trans_lt (lt_of_not_ge hxR))
      change (S.remainder t).component 0 x = _ at hfar
      have hb := hC₀ 0 (by norm_num) x hx
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at hb
      change |(S.remainder t).component 0 x| ≤ _
      have he : (1 + ‖x‖) ^ (-β) = (1 + ‖x‖) ^ P.farFieldExponent := by simp only [β, neg_neg]
      rw [hfar, abs_neg, he]
      rw [he] at hpos
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  exact hst.stream.streamStrain_eq_of_decay
    (isDecayingVorticity_of_decay hω hst.odd hβ hdecay)

/-- **The modified system (5.104) from the right** along a split of an admissible history: at
every `t ∈ (0, T₀)` and every point of the open upper half-plane, the component `W₁ⱼ` has the
right time derivative `-(c̄_l x + ū^N)·∇W₁ⱼ + d^N_j W₁ⱼ + Gⱼ`, with the forcing `Gⱼ`
(`FrozenProfile.modifiedForcing`) of the split, the stopping times included. Every equation of
a component of the energy along characteristics starts from this one. Proof: the perturbation
system for `W` minus the equation (4.21b) of `Ŵ₂` from the right, and the identity
`FrozenProfile.Spec.finiteRankRemainderDeriv_eq` between the right sides. -/
theorem hasDerivWithinAt_remainder (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : 0 < t) (htT : t < S.horizon) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (j : Fin 3) :
    HasDerivWithinAt (fun τ ↦ (S.remainder τ).component j x)
      (-PDE.advectiveDerivativeWithin P.numericalTransport ((S.remainder t).component j)
          {y | 0 ≤ y 1} x + P.numericalRate j x * (S.remainder t).component j x +
        P.modifiedForcing D.approx (S.remainder t) (S.perturbation t) (S.finiteRankPart t)
          (S.residual t) (S.remainderStream t) (S.stream t) j x) (Ici t) t := by
  obtain ⟨R, hfield, -, -, hstream⟩ := C.separated.exists_separated
  have hE := C.spaceTime.hasWeakEvolution
  have htI : t ∈ Icc 0 S.horizon := ⟨ht.le, htT.le⟩
  have htL : t ∈ lifeSpan T := Icc_subset_lifeSpan hT₀ htI
  have hc : ∀ m, ContinuousOn (S.coefficient m) (Icc 0 t) := fun m ↦
    (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right htT.le)
  have heq : ∀ᶠ τ in 𝓝[≥] t, S.remainder τ = S.perturbation τ - S.finiteRankPart τ := by
    filter_upwards [inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds htT))] with τ hτ
    exact hS.eq_sub τ ⟨ht.le.trans hτ.1, (mem_Iio.1 hτ.2).le⟩
  have hW := (h.hasDerivAt_perturbation hP hT₀ ⟨ht, htT⟩ hx j).hasDerivWithinAt (s := Ici t)
  have h1 := hE.hasDerivWithinAt_sub_finiteRankPart hS.continuousOn_coefficient ht.le htT heq j
    x hW
  have hW₂ : ∀ j, Differentiable ℝ ((S.finiteRankPart t).component j) := fun j ↦ by
    rw [show (S.finiteRankPart t).component j = R.remainderField S.coefficient t j from
      R.duhamelSum_component_eq ht.le hc j]
    exact (R.contDiff_remainderField hfield _ t j).differentiable (by norm_num)
  have hψ₂ := (R.isHalfPlaneStream_finiteRankPart hstream ht.le hc).contDiffOn
  have hid := hP.finiteRankRemainderDeriv_eq R h.solution ht.le hc htL (hS.eq_sub t htI)
    ((h.contDiff_temperature htL).of_le (by norm_num)).contDiffOn hW₂ hψ₂
    (hS.streamStrain_remainderStream hP C h hT₀ htI) hP.streamStrain_poissonErrorRemainderStream
    (hP.nonlinearFunctional_perturbation_group (h.contDiff_vorticity htL)
      (h.contDiff_temperature htL)) hx j
  exact h1.congr_deriv (hid.trans (by simp only [FrozenProfile.modifiedForcing, add_assoc]; rfl))

end SplitHistory.IsSplit

end Boussinesq.BoundaryBlowup
