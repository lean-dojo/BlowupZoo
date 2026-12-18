/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.EnergyContinuity
public import EulerBlowup.Boundary.Stability.RemainderJets
public import EulerBlowup.Boundary.Stability.TemperatureAxis
public import PDE.FDeriv.PartialDeriv.WordBounds
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The continuity of `E_{4,m}` along bootstrap histories

## Motivation

Is the energy `E_{4,m}(W₁(t), W(t))` continuous in time along a solution of the rescaled Euler
system, although its weights are singular at the origin and on the axis? This module proves the
continuity on the horizon of every bootstrap history; the continuity argument of the bootstrap
needs it (step 4 of the Euler outline, question `bb-steps`).

## The idea

`EnergyContinuity.lean` reduces the continuity of `E_{4,m}` (Part I (6.75)) to a regularity in
time of `W₁` and `W`, the structure `IsModifiedEnergyRegularOn`: the time differences of `W₁`
vanish to third order at the origin and to first order on the axis, and are zero beyond a fixed
radius. This module proves that regularity along a bootstrap history of the 3D Euler split
(Part I, Sections 6.4-6.5; it is Part I, Lemma 4.7 for this split), under `P.Spec`, the
certificate bundle and a bound of the 3D strain `u_x(Ψ̄)(0)` of the profile stream on the
horizon. The energy `t ↦ E_{4,m}(W₁(t), W(t))` is then continuous on the horizon, without the
bootstrap assumption `E_{4,m} < E_*`.

On the open upper half-plane the time differences of `W₁ = W - Ŵ₂` are those of
`A(t) - Ŵ₂(t)`, `A = (ω, ∂ₓθ, ∂ᵧθ)` the total state of the solution: the truncated profile cancels.
This representative is `C³` on the whole plane. Its jets of order at most two at the origin are
written with words, the lists of the directions of the partial derivatives, and they do not
depend on `t`:

* the words killed by the parity in `x₁` vanish (`ω`, `∂ₓθ` and the first two components of the
  modes are odd, `∂ᵧθ` and the third even);
* `∂ₓ` of the first two components is the trace `ω_x(0)`, `θ_xx(0)` of the profile, and the first
  derivatives of the modes vanish at the origin;
* the second-order slots `(xy, xy, xx)` are the jets of the profile
  (`IsBootstrapHistory.jets_totalState_sub_finiteRankPart`, the evolution of the jets of `W₁`);
* the vertical derivatives of the third component vanish because `∂ᵧθ(0, y) = 0` for
  `0 ≤ y < ν/2` (`IsBootstrapHistory.partialDeriv_temperature_eq_zero_of_axis`, the inner axis
  condition carried by the outgoing flow) and the modes vanish on the axis.

The third derivatives of the representative are uniformly close for nearby times on every ball
(the spatial jets of the solution are continuous in space and time, and the coefficients of a
separated representation of the modes are continuous). So the Taylor expansion at the origin
gives the cubic bounds of the differences (`abs_le_and_norm_fderiv_le_of_jets`) and their bounds
`ε x₁ |x|²` wherever the representative vanishes at the foot `(0, x₂)`
(`abs_le_and_norm_fderiv_le_of_foot`): for `ω₁`, `η₁` on the whole axis, for `ξ₁` inside
`|x| = ν/2`. Beyond a common support radius of the solution and of the modes nothing changes in
time.

The strain bound is used for the second-order jets only. Above a threshold of the profile it
holds for every bootstrap history, because the 3D strain of the profile stream is within
`K (δ + ν^{-1/3})` of the strain `c_ω(ω̄)` of the profile
(`exists_abs_rescaledStrain_profileStream_sub_le`). This gives `exists_continuousOn_energy`.

## Main results

* `SplitHistory.IsBootstrapHistory.isModifiedEnergyRegularOn`: along a bootstrap history with
  `ν > 0` and a bound of the 3D strain of the profile stream on the horizon, `W₁` and `W` satisfy
  `IsModifiedEnergyRegularOn` on `[0, T₀]` for some radius (all profiles with `P.Spec`, all data
  and budgets with the bundle, all such histories; the radius is not computed).
* `SplitHistory.IsBootstrapHistory.continuousOn_energy`: under the same hypotheses
  `t ↦ E_{4,m}(W₁(t), W(t))` is continuous on `[0, T₀]` (the same scope).
* `exists_continuousOn_energy`: there is a threshold `ν_E ≥ 1` such that for all `ν ≥ ν_E`, all
  `δ ≤ ν_E⁻¹` and every bootstrap history the energy is continuous on the horizon (all profiles
  with `P.Spec`, all data and budgets with the bundle, all `χ` and `ν₂`, all bootstrap
  histories; `ν_E` exists, is chosen before `ν`, `δ` and the history, and is not computed).
* `SplitHistory.IsSupportedHistory.exists_support_radius`: the solution of a supported history
  vanishes on the closed upper half-plane beyond one radius at all times of the horizon (all
  supported histories).
* `iteratedPartialDeriv_eq_zero_of_parity` and
  `iteratedPartialDeriv_replicate_one_eq_zero_of_axis`: the jets at the origin that vanish by
  the parity in `x₁` or because the function vanishes on a segment of the axis (all `Cᵏ`
  functions).
* `totalState_component_reflection`, `totalState_component_eq_zero_of_lt_norm` and
  `SplitHistory.perturbation_component_sub_eq`: the parity and the support of the total state,
  and the cancellation of the truncated profile in the time differences of `W`.
* `FiniteRankData.SeparatedSolution.eventually_norm_iteratedFDeriv_remainderField_sub_le`: the
  third derivatives of the Duhamel sum of a separated representation are uniformly close for
  nearby times on every ball (all separated representations with `C³` states, all continuous
  coefficient functions).

## Relations

The criterion is `IsModifiedEnergyRegularOn.continuousOn_modifiedEnergy₄` of
`EnergyContinuity.lean`. The jets come from
`SplitHistory.IsBootstrapHistory.jets_totalState_sub_finiteRankPart` and
`SplitHistory.originJet_perturbation_eq` (`RemainderJets.lean`), the traces from
`SplitHistory.IsSupportedHistory.traces_eq` (`OriginJetEvolution.lean`), the axis condition from
`SplitHistory.IsBootstrapHistory.partialDeriv_temperature_eq_zero_of_axis`
(`TemperatureAxis.lean`) and the strain of the profile stream from
`exists_abs_rescaledStrain_profileStream_sub_le` (`Rate.lean`). The Taylor bounds
`abs_le_and_norm_fderiv_le_of_jets`, `abs_le_and_norm_fderiv_le_of_foot` and
`abs_le_of_vanishing_on_axis` are in `BoussinesqBlowup/Boundary/Analysis/EnergyContinuity.lean`;
the total state `totalState` and the separated form of the Duhamel sum are in
`BoussinesqBlowup/Boundary/FiniteRank/NearField.lean`. `PDE.norm_iteratedFDeriv_le_of_forall_word`
of PDEAtlas bounds a derivative by its words, and the two lemmas on the jets at the origin rest
on `Boussinesq.IsSmoothToBoundary.tendsto_zero_of_parity` and
`PDE.Common.iteratedPartialDeriv_replicate_eq_zero` of PDEAtlas. From the bundle this module
takes the separated representation of the modes (the field `separated` of
`FiniteRankData.Spec`) and their support, parity and vanishing on the axis
(`Certificates.spaceTime`).

The Boussinesq counterparts are `continuousOn_energy₄_of_separatedSolution`
(`BoussinesqBlowup/Boundary/FiniteRank/NearField.lean`) and
`continuousOn_energy₄_of_normalizedSolution`
(`BoussinesqBlowup/Boundary/FiniteRank/JetEvolution.lean`). There the three components of the
representative vanish on the whole axis; here the third is known to vanish only on the part
`0 ≤ y < ν/2` of the axis.

`exists_continuousOn_energy` supplies the continuity hypothesis of the bootstrap
`modifiedEnergy₄_lt_of_certificates` in `exists_modifiedEnergy₄_lt_of_certificates`
(`NonlinearStability.lean`) and the same hypothesis of `exists_isGlobalWallSolution` in
`exists_closing_of_certificates` (`Closing.lean`). `StrainScalars.lean` uses
`isModifiedEnergyRegularOn` for the continuity of the six scalars
(`SplitHistory.IsBootstrapHistory.hasScalarEvolution`) and `exists_support_radius` for the bound
of the time derivative of `W₁` (`SplitHistory.IsSupportedHistory.exists_abs_remainderDeriv_le`).
No other module uses the remaining results.

## What stays open

`P.Spec` and the bundle `Certificates P D B` are hypotheses. The threshold `ν_E` and the radius
of `IsModifiedEnergyRegularOn` are not computed. The statements are qualitative: no modulus of
continuity of the energy is proved.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Lemma 4.7, (6.75) and Section 6.5.
-/

@[expose] public noncomputable section

open EuclideanSpace (abs_apply_le_norm)
namespace Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution

open Set Filter Metric
open scoped Topology

/-! ### The separated modes -/

/-- **The third derivatives of the Duhamel sum of a separated representation are uniformly close
for nearby times** on every ball, for coefficient functions continuous on `[0, t₀]`: the sum is a
fixed finite combination of `C³` states with continuous coefficients. In
`SplitHistory.IsBootstrapHistory.isModifiedEnergyRegularOn` this is the part of `Ŵ₂` in the third
derivatives of the time differences of `W₁`. -/
theorem eventually_norm_iteratedFDeriv_remainderField_sub_le {D : FiniteRankData}
    (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) {a : D.Mode → ℝ → ℝ} {t₀ : ℝ}
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t₀)) (r : ℝ) {t : ℝ} (ht : t ∈ Icc 0 t₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Icc 0 t₀] t, ∀ i, ∀ z ∈ closedBall (0 : ℝ^2) r,
      ‖iteratedFDeriv ℝ 3 (R.remainderField a s i) z -
        iteratedFDeriv ℝ 3 (R.remainderField a t i) z‖ ≤ ε := by
  -- the third derivatives of the spatial states are bounded on the ball
  have hB : ∀ m (k : Fin (R.size m)) j, ∃ B, ∀ z ∈ closedBall (0 : ℝ^2) r,
      ‖iteratedFDeriv ℝ 3 ((R.field m k).component j) z‖ ≤ B := fun m k j ↦
    (isCompact_closedBall 0 r).exists_bound_of_continuousOn
      ((hfield m k j).continuous_iteratedFDeriv le_rfl).continuousOn
  choose B hB using hB
  set Btot := ∑ m, ∑ k, ∑ j, |B m k j|
  have hBtot : 0 ≤ Btot := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  set ε' := ε / (Btot + 1)
  have hε' : 0 < ε' := by positivity
  -- the time coefficients of the sum are continuous, so they change by at most `ε'` near `t`
  have hCev : ∀ᶠ s in 𝓝[Icc 0 t₀] t, ∀ m k,
      |R.remainderCoeff a m k s - R.remainderCoeff a m k t| ≤ ε' := by
    refine Filter.eventually_all.2 fun m ↦ Filter.eventually_all.2 fun k ↦ ?_
    filter_upwards [((R.continuousOn_remainderCoeff ha m k) t ht).tendsto
      (closedBall_mem_nhds _ hε')] with s hs
    rw [mem_preimage, mem_closedBall, Real.dist_eq] at hs
    exact hs
  -- the difference is a combination of the third derivatives of the states with small coefficients
  filter_upwards [hCev] with s hCs i z hz
  rw [R.iteratedFDeriv_remainderField hfield _ _ _ le_rfl,
    R.iteratedFDeriv_remainderField hfield _ _ _ le_rfl, ← Finset.sum_sub_distrib]
  calc ‖∑ m, ((∑ k, R.remainderCoeff a m k s •
          iteratedFDeriv ℝ 3 ((R.field m k).component i) z) -
        ∑ k, R.remainderCoeff a m k t • iteratedFDeriv ℝ 3 ((R.field m k).component i) z)‖
      ≤ ∑ m, ∑ k, ε' * |B m k i| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hCs m k) ((hB m k i z hz).trans (le_abs_self _)) (norm_nonneg _)
          hε'.le
    _ ≤ ε' * Btot := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ hε'.le
        exact Finset.single_le_sum (f := fun j ↦ |B m k j|) (fun j _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common PDE.Analysis
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

/-! ### Jets at the origin from parity and from a segment of the axis -/

/-- A word of a `Cᵏ` function with reflection parity `ε` in `x₁` on the open upper half-plane
vanishes at the origin when `ε (-1)^{#x₁} = -1`, where `#x₁` is the number of derivatives in `x₁`
of the word. It gives the jets of the representative of `W₁` that vanish by symmetry. -/
theorem iteratedPartialDeriv_eq_zero_of_parity {f : ℝ^2 → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    {ε : ℝ} (hpar : IsReflectionEigenfunctionOn upperHalfPlane 0 ε f) (w : List (Fin 2))
    (hw : w.length ≤ k) (hε : ε * (-1) ^ w.count 0 = -1) :
    iteratedPartialDeriv w f 0 = 0 := by
  have := Boussinesq.neBot_upperHalfPlane
  exact tendsto_nhds_unique (Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hf w hw)
    ((IsSmoothToBoundary.of_contDiffOn hf.contDiffOn).tendsto_zero_of_parity w hw hpar hε)

/-- **The vertical jets of a function vanishing on a segment of the axis**: a `Cᵏ` function
vanishing on `{0} × (0, r)` has `∂ᵧᵏ f(0) = 0`. It gives the vertical jets of the third component
of the representative of `W₁`, which is known to vanish only on the part `0 ≤ y < ν/2` of the
axis. Proof: the vertical derivatives vanish on the open segment, and at the origin by
continuity. -/
theorem iteratedPartialDeriv_replicate_one_eq_zero_of_axis {f : ℝ^2 → ℝ} {k : ℕ}
    (hf : ContDiff ℝ k f) {r : ℝ} (hr : 0 < r)
    (hax : ∀ y ∈ Ioo 0 r, f (EuclideanSpace.single 1 y) = 0) :
    iteratedPartialDeriv (List.replicate k (1 : Fin 2)) f 0 = 0 := by
  have hU : IsOpen {x : ℝ^2 | 0 < x 1 ∧ x 1 < r} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).and
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hfoot : ∀ x : ℝ^2, x 0 = 0 → x = EuclideanSpace.single 1 (x 1) := fun x hx0 ↦ by
    ext i
    fin_cases i <;> simp [hx0]
  -- the vertical jets vanish on the open segment
  have key := iteratedPartialDeriv_replicate_eq_zero (i := 0) (j := 1) (by decide) hU
    hf.contDiffOn fun x hx hx0 ↦ by rw [hfoot x hx0]; exact hax _ hx
  -- and at its end by continuity
  have hc : Continuous fun y : ℝ ↦
      iteratedPartialDeriv (List.replicate k (1 : Fin 2)) f (EuclideanSpace.single 1 y) :=
    (contDiff_iteratedPartialDeriv_of_le hf (List.replicate k 1) (by simp)).continuous.comp
      ((continuous_id.smul continuous_const).congr fun y ↦ (single_one_eq_smul y).symm)
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 r) := by
    rw [closure_Ioo hr.ne]
    exact ⟨le_rfl, hr.le⟩
  have h : iteratedPartialDeriv (List.replicate k (1 : Fin 2)) f
      (EuclideanSpace.single 1 0) = 0 :=
    closure_minimal (fun y hy ↦ key _ ⟨by simpa using hy.1, by simpa using hy.2⟩ (by simp))
      (isClosed_eq hc continuous_const) h0
  rwa [single_one_eq_smul, zero_smul] at h

/-! ### The total state -/

/-- **The parity of the total state**: `ω` and `∂ₓθ` are odd and `∂ᵧθ` even in `x₁` on the open
upper half-plane, for `ω` odd and `θ` even and differentiable. -/
theorem totalState_component_reflection {sol : VorticityStreamFields} {t : ℝ}
    (hω : IsTangentiallyOdd fun y ↦ sol.vorticity y t)
    (hθe : IsTangentiallyEven fun y ↦ sol.temperature y t)
    (hθ : Differentiable ℝ fun y ↦ sol.temperature y t) (i : Fin 3) :
    IsReflectionEigenfunctionOn upperHalfPlane 0 (componentParity i)
      ((totalState sol t).component i) := by
  have hpar : IsReflectionEigenfunctionOn upperHalfPlane 0 1 fun y ↦ sol.temperature y t :=
    fun x hx ↦ by rw [hθe x (le_of_lt hx), one_mul]
  have hσ : ∀ x ∈ upperHalfPlane, coordinateReflection (0 : Fin 2) x ∈ upperHalfPlane :=
    fun _ hx ↦ coordinateReflection_mem_upperHalfPlane hx
  fin_cases i
  · intro x hx
    change sol.vorticity (coordinateReflection 0 x) t = -1 * sol.vorticity x t
    have h := hω x (le_of_lt hx)
    simp only at h
    rw [h]
    ring
  · simpa [componentParity] using
      hpar.partialDeriv_same isOpen_upperHalfPlane hσ hθ.differentiableOn
  · simpa [componentParity] using
      hpar.partialDeriv_of_ne isOpen_upperHalfPlane hσ hθ.differentiableOn (j := 1) (by decide)

/-- **The total state vanishes beyond a support radius** of the solution, on the open upper
half-plane. -/
theorem totalState_component_eq_zero_of_lt_norm {sol : VorticityStreamFields} {t ρ : ℝ}
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → ρ ≤ ‖x‖ → sol.temperature x t = 0 ∧ sol.vorticity x t = 0)
    (i : Fin 3) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (hxρ : ρ < ‖x‖) :
    (totalState sol t).component i x = 0 := by
  have hU : IsOpen {y : ℝ^2 | 0 < y 1 ∧ ρ < ‖y‖} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).and
      (isOpen_lt continuous_const continuous_norm)
  have hev : (fun y ↦ sol.temperature y t) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hU.mem_nhds ⟨hx, hxρ⟩] with y hy
    exact (hsupp y hy.1.le hy.2.le).1
  have hc : ∀ k : Fin 2, (∂[k] fun _ : ℝ^2 ↦ (0 : ℝ)) x = 0 := fun k ↦ by
    simp [PDE.partialDeriv]
  fin_cases i
  · exact (hsupp x (le_of_lt hx) hxρ.le).2
  · change (∂[(0 : Fin 2)] fun y ↦ sol.temperature y t) x = 0
    rw [(hev.partialDeriv 0).eq_of_nhds]
    exact hc 0
  · change (∂[(1 : Fin 2)] fun y ↦ sol.temperature y t) x = 0
    rw [(hev.partialDeriv 1).eq_of_nhds]
    exact hc 1

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}
  {B : Budgets D}

/-- **The time differences of the perturbation are those of the total state** on the open upper
half-plane: the truncated profile cancels. -/
theorem perturbation_component_sub_eq (hP : P.Spec) (hχ : IsTruncationCutoff χ) {s t : ℝ}
    (hθs : Differentiable ℝ fun y ↦ S.sol.temperature y s)
    (hθt : Differentiable ℝ fun y ↦ S.sol.temperature y t) (i : Fin 3) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) :
    (S.perturbation P χ ν s).component i y - (S.perturbation P χ ν t).component i y =
      (totalState S.sol s).component i y - (totalState S.sol t).component i y := by
  have hp : DifferentiableAt ℝ (truncatedProfile P χ ν).2 y :=
    (((contDiffOn_truncatedProfile hP hχ).2).contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).differentiableAt (by norm_num)
  fin_cases i
  · change (S.sol.vorticity y s - (truncatedProfile P χ ν).1 y) -
      (S.sol.vorticity y t - (truncatedProfile P χ ν).1 y) =
        S.sol.vorticity y s - S.sol.vorticity y t
    ring
  · change (PerturbationState.ofScalars _ _).eta y - (PerturbationState.ofScalars _ _).eta y =
      (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y s) y -
        (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) y
    rw [PerturbationState.ofScalars_eta_eqOn _ _ hy, PerturbationState.ofScalars_eta_eqOn _ _ hy,
      partialDeriv_sub (f := fun y ↦ S.sol.temperature y s) (g := (truncatedProfile P χ ν).2)
        (hθs y) hp,
      partialDeriv_sub (f := fun y ↦ S.sol.temperature y t) (g := (truncatedProfile P χ ν).2)
        (hθt y) hp]
    ring
  · change (PerturbationState.ofScalars _ _).xi y - (PerturbationState.ofScalars _ _).xi y =
      (∂[(1 : Fin 2)] fun y ↦ S.sol.temperature y s) y -
        (∂[(1 : Fin 2)] fun y ↦ S.sol.temperature y t) y
    rw [PerturbationState.ofScalars_xi_eqOn _ _ hy, PerturbationState.ofScalars_xi_eqOn _ _ hy,
      partialDeriv_sub (f := fun y ↦ S.sol.temperature y s) (g := (truncatedProfile P χ ν).2)
        (hθs y) hp,
      partialDeriv_sub (f := fun y ↦ S.sol.temperature y t) (g := (truncatedProfile P χ ν).2)
        (hθt y) hp]
    ring

/-- **A common support radius on the horizon** of a supported history: by Assumption 1' the
solution vanishes on the closed upper half-plane beyond `1 / C_l(t)`, and `C_l` has a positive
minimum on `[0, T₀]`. With the support of the modes it gives the radius beyond which `W₁` and `W`
do not change in time. -/
theorem IsSupportedHistory.exists_support_radius (h : S.IsSupportedHistory P D χ ν ν₂ δ) :
    ∃ ρ, 0 < ρ ∧ ∀ t ∈ Icc 0 S.horizon, ∀ x : ℝ^2, 0 ≤ x 1 → ρ ≤ ‖x‖ →
      S.sol.temperature x t = 0 ∧ S.sol.vorticity x t = 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hsub := Icc_subset_lifeSpan hT
  have hcont : ContinuousOn S.scale (Icc 0 S.horizon) := fun t ht ↦
    (hA.solution.scale_hasDerivAt t (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h.horizon_nonneg) hcont
  have hc₁ := hA.solution.scale_pos t₁ (hsub ht₁)
  refine ⟨1 / S.scale t₁, by positivity, fun t ht x hx hxr ↦ ?_⟩
  refine hA.solution.eq_zero_of_scale_mul_lt (hsub ht) (ρ := 1) ?_ hx ?_
  · have h1 : min δ (min ν₂ (1 / 4 ^ 6)) ≤ 1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
    exact (h.support t ht).trans_le h1
  · exact (one_div_le_one_div_of_le hc₁ (hmin ht)).trans hxr



namespace IsBootstrapHistory

/-- The time differences of a `C³` family `F s i` with the parities of the components, and with
the traces `T₀` of `∂ₓ` (`i ≠ 2`), the jets `J₀` and the vanishing of `∂ᵧᵐ F s 2` (`m ≤ 2`) at
the origin independent of time, vanish to second order at the origin. -/
private theorem iteratedFDeriv_sub_eq_zero_of_jets {I : Set ℝ} {F : ℝ → Fin 3 → ℝ^2 → ℝ}
    {T₀ J₀ : Fin 3 → ℝ} (hFc : ∀ s ∈ I, ∀ i, ContDiff ℝ 3 (F s i))
    (hFpar : ∀ s ∈ I, ∀ i,
      IsReflectionEigenfunctionOn upperHalfPlane 0 (componentParity i) (F s i))
    (T0 : ∀ s ∈ I, ∀ i : Fin 3, i ≠ 2 → iteratedPartialDeriv [0] (F s i) 0 = T₀ i)
    (J : ∀ s ∈ I, ∀ i, iteratedPartialDeriv (jetWord i) (F s i) 0 = J₀ i)
    (Ax : ∀ s ∈ I, ∀ m ≤ 2, iteratedPartialDeriv (List.replicate m (1 : Fin 2)) (F s 2) 0 = 0) :
    ∀ s ∈ I, ∀ t ∈ I, ∀ i, ∀ j < 3, iteratedFDeriv ℝ j (fun y ↦ F s i y - F t i y) 0 = 0 := by
  have P0 : ∀ s ∈ I, ∀ i (w : List (Fin 2)), w.length ≤ 2 →
      componentParity i * (-1) ^ w.count 0 = -1 → iteratedPartialDeriv w (F s i) 0 = 0 :=
    fun s hs i w hw hε ↦
      iteratedPartialDeriv_eq_zero_of_parity (k := 3) (hFc s hs i) (hFpar s hs i) w (by omega) hε
  have Sw : ∀ s ∈ I, ∀ i,
      iteratedPartialDeriv [1, 0] (F s i) 0 = iteratedPartialDeriv [0, 1] (F s i) 0 :=
    fun s hs i ↦ partialDeriv_partialDeriv_comm 1 0 ((hFc s hs i).of_le (by norm_num)) 0
  -- so every word of length at most two has the same value at the origin at all times
  have hword : ∀ s ∈ I, ∀ t ∈ I, ∀ i (w : List (Fin 2)),
      w.length ≤ 2 → iteratedPartialDeriv w (F s i) 0 = iteratedPartialDeriv w (F t i) 0 := by
    intro s hs t ht i w hw
    have par : componentParity i * (-1) ^ w.count 0 = -1 →
        iteratedPartialDeriv w (F s i) 0 = iteratedPartialDeriv w (F t i) 0 :=
      fun hε ↦ (P0 s hs i w hw hε).trans (P0 t ht i w hw hε).symm
    rcases w with _ | ⟨a, _ | ⟨c, _ | ⟨e, w⟩⟩⟩
    · fin_cases i
      · exact par (by norm_num [componentParity])
      · exact par (by norm_num [componentParity])
      · exact (Ax s hs 0 (by norm_num)).trans (Ax t ht 0 (by norm_num)).symm
    · fin_cases i <;> fin_cases a
      · exact (T0 s hs 0 (by decide)).trans (T0 t ht 0 (by decide)).symm
      · exact par (by norm_num [componentParity])
      · exact (T0 s hs 1 (by decide)).trans (T0 t ht 1 (by decide)).symm
      · exact par (by norm_num [componentParity])
      · exact par (by norm_num [componentParity])
      · exact (Ax s hs 1 (by norm_num)).trans (Ax t ht 1 (by norm_num)).symm
    · fin_cases i <;> fin_cases a <;> fin_cases c
      · exact par (by norm_num [componentParity])
      · exact (J s hs 0).trans (J t ht 0).symm
      · exact (Sw s hs 0).trans ((J s hs 0).trans ((J t ht 0).symm.trans (Sw t ht 0).symm))
      · exact par (by norm_num [componentParity])
      · exact par (by norm_num [componentParity])
      · exact (J s hs 1).trans (J t ht 1).symm
      · exact (Sw s hs 1).trans ((J s hs 1).trans ((J t ht 1).symm.trans (Sw t ht 1).symm))
      · exact par (by norm_num [componentParity])
      · exact (J s hs 2).trans (J t ht 2).symm
      · exact par (by norm_num [componentParity])
      · exact par (by norm_num [componentParity])
      · exact (Ax s hs 2 (by norm_num)).trans (Ax t ht 2 (by norm_num)).symm
    · simp at hw
  intro s hs t ht i j hj
  have hgC : ContDiff ℝ 3 (fun y ↦ F s i y - F t i y) := (hFc s hs i).sub (hFc t ht i)
  have hle := norm_iteratedFDeriv_le_of_forall_word j (x := (0 : ℝ^2)) (η := 0)
    ((hgC.of_le (by exact_mod_cast (by omega : j ≤ 3))).contDiffAt) fun w hw ↦ by
      have hw3 : w.length ≤ 3 := by omega
      have e : iteratedPartialDeriv w (fun y ↦ F s i y - F t i y) 0 =
          iteratedPartialDeriv w (F s i) 0 - iteratedPartialDeriv w (F t i) 0 :=
        congrFun (iteratedPartialDeriv_sub_of_contDiff w (f := F s i) (g := F t i)
          ((hFc s hs i).of_le (by exact_mod_cast hw3))
          ((hFc t ht i).of_le (by exact_mod_cast hw3))) 0
      rw [e, hword s hs t ht i w (by omega), sub_self, norm_zero]
  exact norm_le_zero_iff.1 (hle.trans (by simp))

/-- The bounds `sub_le` and `sub_le_of_axis` of `IsModifiedEnergyRegularOn` for states `W₁`
whose time differences on the open upper half-plane are those of a `C³` representative `F`
vanishing beyond `r` and on the axis (`ξ₁` inside `ν/2`), whose differences vanish to second order
at the origin and have third derivatives uniformly small on `B(0, r)` for nearby times. -/
private theorem sub_le_of_representative {ν r : ℝ} {I : Set ℝ} {W₁ : ℝ → PerturbationState}
    {F : ℝ → Fin 3 → ℝ^2 → ℝ} (hFc : ∀ s ∈ I, ∀ i, ContDiff ℝ 3 (F s i))
    (hD : ∀ s ∈ I, ∀ t ∈ I, ∀ i, ∀ y ∈ upperHalfPlane,
      (W₁ s).component i y - (W₁ t).component i y = F s i y - F t i y)
    (hFfar : ∀ s ∈ I, ∀ i, ∀ y ∈ upperHalfPlane, r < ‖y‖ → F s i y = 0)
    (hFaxis : ∀ s ∈ I, ∀ i, ∀ y : ℝ, 0 ≤ y → (i = 2 → y < ν / 2) →
      F s i (EuclideanSpace.single 1 y) = 0)
    (h0 : ∀ s ∈ I, ∀ t ∈ I, ∀ i, ∀ j < 3, iteratedFDeriv ℝ j (fun y ↦ F s i y - F t i y) 0 = 0)
    (hthird : ∀ t ∈ I, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ i, ∀ z ∈ closedBall (0 : ℝ^2) r,
      ‖iteratedFDeriv ℝ 3 (fun y ↦ F s i y - F t i y) z‖ ≤ ε) :
    (∀ t ∈ I, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ i, ∀ x ∈ quadrant,
      |(W₁ s).component i x - (W₁ t).component i x| ≤ ε * ‖x‖ ^ 3 ∧
        ‖fderiv ℝ (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) x‖ ≤ ε * ‖x‖ ^ 2) ∧
    ∀ t ∈ I, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ i, ∀ x ∈ quadrant, (i = 2 → ‖x‖ < ν / 2) →
      |(W₁ s).component i x - (W₁ t).component i x| ≤ ε * (x 0 * ‖x‖ ^ 2) := by
  -- the near-field bounds of the differences
  have hnear : ∀ t ∈ I, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t,
      s ∈ I ∧ ∀ i, ∀ x ∈ quadrant, ‖x‖ ≤ r →
        (|F s i x - F t i x| ≤ ε * ‖x‖ ^ 3 ∧
          ‖fderiv ℝ (fun y ↦ F s i y - F t i y) x‖ ≤ ε * ‖x‖ ^ 2) ∧
        ((i = 2 → ‖x‖ < ν / 2) → |F s i x - F t i x| ≤ ε * (x 0 * ‖x‖ ^ 2)) := by
    intro t ht ε hε
    filter_upwards [self_mem_nhdsWithin, hthird t ht ε hε] with s hsI hs
    refine ⟨hsI, fun i x hx hxr ↦ ?_⟩
    have hgC : ContDiff ℝ 3 (fun y ↦ F s i y - F t i y) := (hFc s hsI i).sub (hFc t ht i)
    have hδ : ∀ z : ℝ^2, 0 ≤ z 0 → 0 ≤ z 1 → ‖z‖ ≤ r →
        ‖iteratedFDeriv ℝ 3 (fun y ↦ F s i y - F t i y) z‖ ≤ ε :=
      fun z _ _ hzr ↦ hs i z (mem_closedBall_zero_iff.2 hzr)
    refine ⟨abs_le_and_norm_fderiv_le_of_jets hgC (h0 s hsI t ht i) hδ hx.1.le hx.2.le hxr,
      fun hi ↦ ?_⟩
    have hx1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
    have hfoot : F s i (EuclideanSpace.single 1 (x 1)) -
        F t i (EuclideanSpace.single 1 (x 1)) = 0 := by
      rw [hFaxis s hsI i (x 1) hx.2.le (fun h2 ↦ hx1.trans_lt (hi h2)),
        hFaxis t ht i (x 1) hx.2.le (fun h2 ↦ hx1.trans_lt (hi h2)), sub_zero]
    exact (abs_le_and_norm_fderiv_le_of_foot hgC (h0 s hsI t ht i) hδ hx hxr hfoot).1
  -- beyond the radius the differences vanish near the point
  have hfar : ∀ s ∈ I, ∀ t ∈ I, ∀ i, ∀ x ∈ quadrant, r < ‖x‖ →
      (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) =ᶠ[𝓝 x]
        fun _ ↦ 0 := by
    intro s hs t ht i x hx hxr
    have hU : IsOpen {y : ℝ^2 | 0 < y 1 ∧ r < ‖y‖} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).and
        (isOpen_lt continuous_const continuous_norm)
    filter_upwards [hU.mem_nhds ⟨hx.2, hxr⟩] with y hy
    rw [hD s hs t ht i y hy.1, hFfar s hs i y hy.1 hy.2, hFfar t ht i y hy.1 hy.2, sub_zero]
  refine ⟨fun t ht ε hε ↦ ?_, fun t ht ε hε ↦ ?_⟩
  · filter_upwards [hnear t ht ε hε] with s hs i x hx
    obtain ⟨hsI, hs⟩ := hs
    by_cases hxr : ‖x‖ ≤ r
    · have hev : (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) =ᶠ[𝓝 x]
          fun y ↦ F s i y - F t i y := by
        filter_upwards [isOpen_upperHalfPlane.mem_nhds hx.2] with y hy using hD s hsI t ht i y hy
      rw [hD s hsI t ht i x hx.2, hev.fderiv_eq]
      exact (hs i x hx hxr).1
    · push Not at hxr
      have hev := hfar s hsI t ht i x hx hxr
      rw [hD s hsI t ht i x hx.2, hFfar s hsI i x hx.2 hxr, hFfar t ht i x hx.2 hxr, sub_zero,
        abs_zero, hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv, norm_zero]
      exact ⟨by positivity, by positivity⟩
  · filter_upwards [hnear t ht ε hε] with s hs i x hx hi
    obtain ⟨hsI, hs⟩ := hs
    by_cases hxr : ‖x‖ ≤ r
    · rw [hD s hsI t ht i x hx.2]
      exact (hs i x hx hxr).2 hi
    · push Not at hxr
      rw [hD s hsI t ht i x hx.2, hFfar s hsI i x hx.2 hxr, hFfar t ht i x hx.2 hxr, sub_zero,
        abs_zero]
      have := hx.1
      positivity

/-- The jets `θ_xxy(0) = η_xy(0)` and `ω_xy(0)` of `W` are continuous on the horizon of a
bootstrap history. -/
private theorem continuousOn_mixedDerivAtOrigin_perturbation
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec) (hν : 0 < ν) :
    ContinuousOn (fun t ↦ mixedDerivAtOrigin (S.perturbation P χ ν t).eta) (Icc 0 S.horizon) ∧
      ContinuousOn (fun t ↦ mixedDerivAtOrigin (S.perturbation P χ ν t).omega)
        (Icc 0 S.horizon) := by
  obtain ⟨_, kk, _, _, _, T, hA, hT⟩ := h.admissible
  have hχ := hA.cutoff
  have hsub := Icc_subset_lifeSpan hT
  have hk := hA.order
  have hω : ∀ s ∈ Icc 0 S.horizon, ContDiff ℝ 3 (fun y ↦ S.sol.vorticity y s) := fun s hs ↦
    ((hA.slices s (hsub hs)).1.1).of_le (by exact_mod_cast (by omega))
  have hθ : ∀ s ∈ Icc 0 S.horizon, ContDiff ℝ 4 (fun y ↦ S.sol.temperature y s) := fun s hs ↦
    ((hA.slices s (hsub hs)).2.1).of_le (by exact_mod_cast (by omega))
  constructor
  · -- the jet `η_xy(0)` of `W`
    have hYc : ContinuousOn (fun s ↦ (∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
        (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y s))) 0) (Icc 0 S.horizon) :=
      IsSmoothFamilyOn.continuousOn_iteratedPartialDeriv_apply [0, 1, 0]
        ((hA.isSmoothFamilyOn_temperature.mono_set hsub).mono (by norm_num)) 0
    refine (hYc.sub (continuousOn_const (c := mixedDerivAtOrigin P.state.eta))).congr
      fun s hs ↦ ?_
    exact (originJet_perturbation_eq hP hχ hν ((hω s hs).of_le (by norm_num))
      ((hθ s hs).of_le (by norm_num))).2.1
  · -- the jet `ω_xy(0)` of `W`
    have hXc : ContinuousOn (fun s ↦ (∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
        fun y ↦ S.sol.vorticity y s)) 0) (Icc 0 S.horizon) :=
      IsSmoothFamilyOn.continuousOn_iteratedPartialDeriv_apply [0, 1]
        ((hA.isSmoothFamilyOn_vorticity.mono_set hsub).mono (by norm_num)) 0
    refine (hXc.sub (continuousOn_const (c := mixedDerivAtOrigin P.vorticity))).congr
      fun s hs ↦ ?_
    exact (originJet_perturbation_eq hP hχ hν ((hω s hs).of_le (by norm_num))
      ((hθ s hs).of_le (by norm_num))).1

/-- **The regularity behind the continuity of `E_{4,m}` along a bootstrap history**, Part I,
Lemma 4.7 for the 3D Euler split: under `P.Spec`, the certificate bundle and a bound of the 3D
strain `u_x(Ψ̄)(0)` of the profile stream on the horizon, `W₁` and `W` satisfy
`IsModifiedEnergyRegularOn` on `[0, T₀]` for some radius. This is the regularity that makes the
energy continuous in time (`continuousOn_energy`); `StrainScalars.lean` uses it for the six
scalars of the energy. Proof: on the open upper half-plane the time differences of `W₁` are those
of the `C³` representative `A - Ŵ₂`. Its jets of order at most two at the origin do not depend on
time, its third derivatives are uniformly close for nearby times on balls, and it vanishes beyond
the supports of the solution and of the modes. The Taylor expansion at the origin then bounds the
differences by `ε |x|³`, and by `ε x₁ |x|²` where the representative vanishes on the axis. -/
theorem isModifiedEnergyRegularOn (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec)
    (C : Certificates P D B) (hν : 0 < ν)
    (hd : ∃ K, ∀ t ∈ Icc 0 S.horizon, |rescaledStrain (S.scale t) (S.profileStream t)| ≤ K) :
    ∃ R, IsModifiedEnergyRegularOn ν S.remainder (S.perturbation P χ ν) (Icc 0 S.horizon) R := by
  obtain ⟨_, kk, _, _, _, T, hA, hT⟩ := h.admissible
  have hχ := hA.cutoff
  have hsub := Icc_subset_lifeSpan hT
  have hk := hA.order
  -- a separated representation of the modes and a support radius of the solution
  obtain ⟨Rs, hfield, -, -, -⟩ := C.separated.exists_separated
  obtain ⟨ρ, -, hsupp⟩ := h.toIsSupportedHistory.exists_support_radius
  set b := S.coefficient P D χ ν with hbdef
  have hb : ∀ m, ContinuousOn (b m) (Icc 0 S.horizon) := h.split.continuousOn_coefficient
  have hω : ∀ s ∈ Icc 0 S.horizon, ContDiff ℝ 3 (fun y ↦ S.sol.vorticity y s) := fun s hs ↦
    ((hA.slices s (hsub hs)).1.1).of_le (by exact_mod_cast (by omega))
  have hθ : ∀ s ∈ Icc 0 S.horizon, ContDiff ℝ 4 (fun y ↦ S.sol.temperature y s) := fun s hs ↦
    ((hA.slices s (hsub hs)).2.1).of_le (by exact_mod_cast (by omega))
  have hθd : ∀ s ∈ Icc 0 S.horizon, Differentiable ℝ (fun y ↦ S.sol.temperature y s) :=
    fun s hs ↦ (hθ s hs).differentiable (by norm_num)
  -- the modes
  set G : ℝ → Fin 3 → ℝ^2 → ℝ := fun s i ↦ (S.finiteRankPart P D χ ν s).component i with hGdef
  have hGc : ∀ s ∈ Icc 0 S.horizon, ∀ i, ContDiff ℝ 3 (G s i) := fun s hs i ↦
    C.contDiff_duhamelSum_component hs.1 (h.split.continuousOn_coefficient_Icc hs) i
  have hGR : ∀ s ∈ Icc 0 S.horizon, ∀ i, G s i = Rs.remainderField b s i := fun s hs i ↦
    Rs.duhamelSum_component_eq hs.1 (h.split.continuousOn_coefficient_Icc hs) i
  set L := 2 * max B.spaceTime.support 0 + 1 with hL
  have hGfar : ∀ s ∈ Icc 0 S.horizon, ∀ i, ∀ x : ℝ^2, 0 ≤ x 1 → L < ‖x‖ → G s i x = 0 :=
    fun s hs i x hx hxL ↦ C.duhamelSum_component_eq_zero_of_lt_norm hs.1 i hx hxL
  have hGaxis : ∀ s ∈ Icc 0 S.horizon, ∀ i, ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → G s i x = 0 :=
    fun s hs i x hx0 hx1 ↦ FiniteRankData.duhamelSum_component_eq_zero_of_forall hs.1 i
      fun m τ hτ ↦ C.spaceTime.solution_component_eq_zero_of_axis m i hτ hx0 hx1
  -- the representative `A - Ŵ₂` of `W₁` plus the truncated profile
  set F : ℝ → Fin 3 → ℝ^2 → ℝ := fun s i y ↦ (totalState S.sol s).component i y - G s i y
    with hFdef
  have hAc : ∀ s ∈ Icc 0 S.horizon, ∀ i, ContDiff ℝ 3 ((totalState S.sol s).component i) :=
    fun s hs i ↦ contDiff_totalState_component (hω s hs) (hθ s hs) i
  have hFc : ∀ s ∈ Icc 0 S.horizon, ∀ i, ContDiff ℝ 3 (F s i) := fun s hs i ↦
    (hAc s hs i).sub (hGc s hs i)
  -- on the open upper half-plane the time differences of `W₁` are those of the representative
  have hD : ∀ s ∈ Icc 0 S.horizon, ∀ t ∈ Icc 0 S.horizon, ∀ i, ∀ y ∈ upperHalfPlane,
      (S.remainder s).component i y - (S.remainder t).component i y = F s i y - F t i y := by
    intro s hs t ht i y hy
    have e := perturbation_component_sub_eq (S := S) (ν := ν) hP hχ (hθd s hs) (hθd t ht) i hy
    rw [h.split.eq_sub s hs, h.split.eq_sub t ht, PerturbationState.sub_component,
      PerturbationState.sub_component]
    simp only [Pi.sub_apply, hFdef, hGdef]
    linarith
  -- the representative vanishes beyond the supports of the solution and of the modes
  set r := max ρ L with hr
  have hFfar : ∀ s ∈ Icc 0 S.horizon, ∀ i, ∀ y ∈ upperHalfPlane, r < ‖y‖ → F s i y = 0 := by
    intro s hs i y hy hyr
    simp only [hFdef]
    rw [totalState_component_eq_zero_of_lt_norm (hsupp s hs) i hy
      ((le_max_left _ _).trans_lt hyr),
      hGfar s hs i y (le_of_lt hy) ((le_max_right _ _).trans_lt hyr), sub_zero]
  -- it vanishes on the axis: `ω` and `∂ₓθ` by the symmetry, `∂ᵧθ` below `ν/2` by the outgoing flow
  have hFaxis : ∀ s ∈ Icc 0 S.horizon, ∀ i, ∀ y : ℝ, 0 ≤ y → (i = 2 → y < ν / 2) →
      F s i (EuclideanSpace.single 1 y) = 0 := by
    intro s hs i y hy hiy
    have h0 : (EuclideanSpace.single (1 : Fin 2) y) 0 = 0 := by simp
    have h1 : 0 ≤ (EuclideanSpace.single (1 : Fin 2) y) 1 := by simpa using hy
    simp only [hFdef]
    rw [hGaxis s hs i _ h0 h1, sub_zero]
    obtain ⟨hodd, heven⟩ := hA.symmetric s (hsub hs)
    fin_cases i
    · exact hodd.apply_eq_zero h0 h1
    · exact heven.partialDeriv_zero_eq_zero h0 h1 (hθd s hs _)
    · exact h.partialDeriv_temperature_eq_zero_of_axis hs h0 h1 (by simpa using hiy (by decide))
  -- its components are odd, odd and even in `x₁`
  have hFpar : ∀ s ∈ Icc 0 S.horizon, ∀ i,
      IsReflectionEigenfunctionOn upperHalfPlane 0 (componentParity i) (F s i) := by
    intro s hs i x hx
    obtain ⟨hodd, heven⟩ := hA.symmetric s (hsub hs)
    have hA' := totalState_component_reflection hodd heven (hθd s hs) i x hx
    have hG' : G s i (coordinateReflection 0 x) = componentParity i * G s i x :=
      FiniteRankData.duhamelSum_component_reflection C.spaceTime hs.1 i (le_of_lt hx)
    simp only [hFdef]
    rw [hA', hG']
    ring
  have T0 : ∀ s ∈ Icc 0 S.horizon, ∀ i : Fin 3, i ≠ 2 → iteratedPartialDeriv [0] (F s i) 0 =
      ![xDerivAtOrigin P.vorticity, xxDerivAtOrigin P.temperature, 0] i := by
    intro s hs i hi
    obtain ⟨tr1, tr2⟩ := h.toIsSupportedHistory.traces_eq hP hν hs
    have hG0 : (∂[(0 : Fin 2)] (G s i)) 0 = 0 := by
      rw [hGR s hs i]
      exact Rs.partialDeriv_remainderField_eq_zero C.spaceTime hs.1
        (h.split.continuousOn_coefficient_Icc hs) i 0
    have e : iteratedPartialDeriv [0] (F s i) 0 =
        (∂[(0 : Fin 2)] ((totalState S.sol s).component i)) 0 - (∂[(0 : Fin 2)] (G s i)) 0 :=
      partialDeriv_sub (((hAc s hs i).differentiable (by norm_num)) 0)
        (((hGc s hs i).differentiable (by norm_num)) 0)
    rw [e, hG0, sub_zero]
    fin_cases i
    · exact tr1
    · exact tr2
    · exact absurd rfl hi
  have J : ∀ s ∈ Icc 0 S.horizon, ∀ i,
      iteratedPartialDeriv (jetWord i) (F s i) 0 = P.state.originJet i :=
    fun s hs i ↦ h.jets_totalState_sub_finiteRankPart hP C hν hd s hs i
  have Ax : ∀ s ∈ Icc 0 S.horizon, ∀ m ≤ 2,
      iteratedPartialDeriv (List.replicate m (1 : Fin 2)) (F s 2) 0 = 0 := fun s hs m hm ↦
    iteratedPartialDeriv_replicate_one_eq_zero_of_axis
      ((hFc s hs 2).of_le (by exact_mod_cast (by omega : m ≤ 3))) (half_pos hν)
      fun y hy ↦ hFaxis s hs 2 y hy.1.le fun _ ↦ hy.2
  have h0 := iteratedFDeriv_sub_eq_zero_of_jets hFc hFpar T0 J Ax
  -- the third derivatives of the representative are close for nearby times
  have hthird : ∀ t ∈ Icc 0 S.horizon, ∀ ε > 0, ∀ᶠ s in 𝓝[Icc 0 S.horizon] t, ∀ i,
      ∀ z ∈ closedBall (0 : ℝ^2) r,
        ‖iteratedFDeriv ℝ 3 (fun y ↦ F s i y - F t i y) z‖ ≤ ε := by
    intro t ht ε hε
    have hjω := (hA.jets.vorticity 3 le_rfl).mono (prod_mono subset_rfl hsub)
    have hjθ := (hA.jets.temperature 4 le_rfl).mono (prod_mono subset_rfl hsub)
    filter_upwards [self_mem_nhdsWithin,
      eventually_norm_sub_le_of_continuousOn hjω r ht (half_pos hε),
      eventually_norm_sub_le_of_continuousOn hjθ r ht (half_pos hε),
      Rs.eventually_norm_iteratedFDeriv_remainderField_sub_le hfield hb r ht (half_pos hε)]
      with s hsI hωs hθs hGs i z hz
    have e1 : iteratedFDeriv ℝ 3 (fun y ↦ F s i y - F t i y) z =
        iteratedFDeriv ℝ 3 (F s i) z - iteratedFDeriv ℝ 3 (F t i) z :=
      fun_iteratedFDeriv_sub_apply (hFc s hsI i).contDiffAt (hFc t ht i).contDiffAt
    have e2 : ∀ τ ∈ Icc 0 S.horizon, iteratedFDeriv ℝ 3 (F τ i) z =
        iteratedFDeriv ℝ 3 ((totalState S.sol τ).component i) z -
          iteratedFDeriv ℝ 3 (Rs.remainderField b τ i) z := fun τ hτ ↦ by
      rw [← hGR τ hτ i]
      exact fun_iteratedFDeriv_sub_apply (hAc τ hτ i).contDiffAt (hGc τ hτ i).contDiffAt
    have hAz := (norm_iteratedFDeriv_totalState_sub_le (hθ s hsI) (hθ t ht) i z).trans
      (max_le (hωs z hz) (hθs z hz))
    have hGz := hGs i z hz
    rw [e1, e2 s hsI, e2 t ht]
    calc ‖(iteratedFDeriv ℝ 3 ((totalState S.sol s).component i) z -
            iteratedFDeriv ℝ 3 (Rs.remainderField b s i) z) -
          (iteratedFDeriv ℝ 3 ((totalState S.sol t).component i) z -
            iteratedFDeriv ℝ 3 (Rs.remainderField b t i) z)‖
        = ‖(iteratedFDeriv ℝ 3 ((totalState S.sol s).component i) z -
            iteratedFDeriv ℝ 3 ((totalState S.sol t).component i) z) -
          (iteratedFDeriv ℝ 3 (Rs.remainderField b s i) z -
            iteratedFDeriv ℝ 3 (Rs.remainderField b t i) z)‖ := by
          congr 1
          abel
      _ ≤ ε / 2 + ε / 2 := (norm_sub_le _ _).trans (add_le_add hAz hGz)
      _ = ε := by ring
  obtain ⟨hsub_le, hsub_le_axis⟩ := sub_le_of_representative hFc hD hFfar hFaxis h0 hthird
  obtain ⟨hjη, hjω⟩ := continuousOn_mixedDerivAtOrigin_perturbation h hP hν
  refine ⟨r + 1, ⟨?_, ?_, ?_, hsub_le, hsub_le_axis, ?_, hjη, hjω⟩⟩
  · -- the components of `W₁(t)` are differentiable on the quadrant
    intro t ht i x hx
    have hW := (SplitHistory.isSmoothToBoundary_perturbation (ν := ν) hP hχ S
      ((hω t ht).of_le (by norm_num)) ((hθ t ht).of_le (by norm_num)) i).contDiffOn
    have hWd : DifferentiableAt ℝ ((S.perturbation P χ ν t).component i) x :=
      (hW.contDiffAt (isOpen_upperHalfPlane.mem_nhds hx.2)).differentiableAt (by norm_num)
    rw [h.split.eq_sub t ht, PerturbationState.sub_component]
    exact (hWd.sub ((hGc t ht i).differentiable (by norm_num) x)).differentiableWithinAt
  · -- the vorticity of `W(t)` is continuous on the quadrant
    intro t ht
    exact (SplitHistory.isSmoothToBoundary_perturbation (ν := ν) hP hχ S
      ((hω t ht).of_le (by norm_num)) ((hθ t ht).of_le (by norm_num)) 0).contDiffOn.continuousOn
      |>.mono fun x hx ↦ hx.2
  · -- beyond the radius the states do not change
    intro s hs t ht x hx hxR
    have hxr : r < ‖x‖ := by linarith
    refine ⟨fun i ↦ ?_, ?_⟩
    · have e := hD s hs t ht i x hx.2
      rw [hFfar s hs i x hx.2 hxr, hFfar t ht i x hx.2 hxr, sub_zero] at e
      exact sub_eq_zero.1 e
    · have e := perturbation_component_sub_eq (S := S) (ν := ν) hP hχ (hθd s hs) (hθd t ht) 0
        hx.2
      rw [totalState_component_eq_zero_of_lt_norm (hsupp s hs) 0 hx.2
          ((le_max_left _ _).trans_lt hxr),
        totalState_component_eq_zero_of_lt_norm (hsupp t ht) 0 hx.2
          ((le_max_left _ _).trans_lt hxr), sub_zero] at e
      exact sub_eq_zero.1 e
  · -- the vorticity of `W`
    intro t ht ε hε
    have hjω1 := (hA.jets.vorticity 1 (by norm_num)).mono (prod_mono subset_rfl hsub)
    filter_upwards [self_mem_nhdsWithin, eventually_norm_sub_le_of_continuousOn hjω1 r ht hε]
      with s hsI hs x hx
    have e : (S.perturbation P χ ν s).omega x - (S.perturbation P χ ν t).omega x =
        S.sol.vorticity x s - S.sol.vorticity x t :=
      perturbation_component_sub_eq (S := S) (ν := ν) hP hχ (hθd s hsI) (hθd t ht) 0 hx.2
    rw [e]
    by_cases hxr : ‖x‖ ≤ r
    · have hg : Differentiable ℝ fun y ↦ S.sol.vorticity y s - S.sol.vorticity y t :=
        ((hω s hsI).sub (hω t ht)).differentiable (by norm_num)
      have hax : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 →
          S.sol.vorticity y s - S.sol.vorticity y t = 0 := fun y hy0 hy1 ↦ by
        rw [(hA.symmetric s (hsub hsI)).1.apply_eq_zero hy0 hy1,
          (hA.symmetric t (hsub ht)).1.apply_eq_zero hy0 hy1, sub_zero]
      refine abs_le_of_vanishing_on_axis hg hax (R := r) (fun z _ _ hzr ↦ ?_) hx hxr
      have hz : ‖iteratedFDeriv ℝ 1 (fun y ↦ S.sol.vorticity y s) z -
          iteratedFDeriv ℝ 1 (fun y ↦ S.sol.vorticity y t) z‖ ≤ ε :=
        hs z (mem_closedBall_zero_iff.2 hzr)
      rw [← fun_iteratedFDeriv_sub_apply ((hω s hsI).of_le (by norm_num)).contDiffAt
        ((hω t ht).of_le (by norm_num)).contDiffAt, norm_iteratedFDeriv_one] at hz
      exact hz
    · push Not at hxr
      rw [(hsupp s hsI x hx.2.le ((le_max_left _ _).trans hxr.le)).2,
        (hsupp t ht x hx.2.le ((le_max_left _ _).trans hxr.le)).2, sub_zero, abs_zero]
      exact mul_nonneg hε.le hx.1.le

/-- **Continuity of `E_{4,m}` along a bootstrap history**, given a bound of the 3D strain
`u_x(Ψ̄)(0)` of the profile stream on the horizon: `t ↦ E_{4,m}(W₁(t), W(t))` is continuous on
`[0, T₀]`, without the bootstrap assumption. `exists_continuousOn_energy` removes the hypothesis
on the strain. Proof: `isModifiedEnergyRegularOn` and
`IsModifiedEnergyRegularOn.continuousOn_modifiedEnergy₄`. -/
theorem continuousOn_energy (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec)
    (C : Certificates P D B) (hν : 0 < ν)
    (hd : ∃ K, ∀ t ∈ Icc 0 S.horizon, |rescaledStrain (S.scale t) (S.profileStream t)| ≤ K) :
    ContinuousOn (S.energy P χ ν) (Icc 0 S.horizon) := by
  obtain ⟨R, hR⟩ := h.isModifiedEnergyRegularOn hP C hν hd
  exact hR.continuousOn_modifiedEnergy₄

end IsBootstrapHistory

end SplitHistory

/-- **`E_{4,m}` is continuous on the horizon of every bootstrap history above a threshold**, the
continuity input of the bootstrap of Part I, Section 6.5: there is `ν_E ≥ 1` such that for all
`ν ≥ ν_E`, `δ ≤ ν_E⁻¹` and every bootstrap history, `t ↦ E_{4,m}(W₁(t), W(t))` is continuous on
`[0, T₀]`. The threshold bounds the strain of the profile stream on the horizon
(`exists_abs_rescaledStrain_profileStream_sub_le`); a cutoff that is not a truncation cutoff has no
admissible history. The improvement `exists_modifiedEnergy₄_lt_of_certificates` and the closing
`exists_closing_of_certificates` use this continuity. Proof: for `ν ≥ 1` and `δ` below the
threshold of the strain comparison, `|u_x(Ψ̄)(0)| ≤ |c_ω(ω̄)| + K (δ + ν^{-1/3})` on the horizon,
and `SplitHistory.IsBootstrapHistory.continuousOn_energy` applies. -/
theorem exists_continuousOn_energy {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hP : P.Spec) (C : Certificates P D B) (χ : ℝ → ℝ) (ν₂ : ℝ) :
    ∃ νE, 1 ≤ νE ∧ ∀ ν, νE ≤ ν → ∀ δ, δ ≤ νE⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → ContinuousOn (S.energy P χ ν) (Icc 0 S.horizon) := by
  by_cases hχ : IsTruncationCutoff χ
  · obtain ⟨K, νP, -, hνP, hstr⟩ := exists_abs_rescaledStrain_profileStream_sub_le (D := D) hP hχ
    refine ⟨max 1 νP⁻¹, le_max_left _ _, fun ν hν δ hδ S hS ↦ ?_⟩
    have hν1 : 1 ≤ ν := (le_max_left _ _).trans hν
    have hδP : δ ≤ νP := hδ.trans (by
      have := inv_anti₀ (inv_pos.2 hνP) (le_max_right 1 νP⁻¹)
      rwa [inv_inv] at this)
    refine hS.continuousOn_energy hP C (by linarith)
      ⟨|strainAtOrigin P.vorticity| + K * (δ + ν ^ (-(1 / 3 : ℝ))), fun t ht ↦ ?_⟩
    have h1 := hstr hS.toIsSupportedHistory hν1 hδP t ht
    have h2 := abs_sub_abs_le_abs_sub (rescaledStrain (S.scale t) (S.profileStream t))
      (strainAtOrigin P.vorticity)
    linarith
  · refine ⟨1, le_rfl, fun ν _ δ _ S hS ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, -⟩ := hS.admissible
    exact absurd hA.cutoff hχ

end Euler.BoundaryBlowup
