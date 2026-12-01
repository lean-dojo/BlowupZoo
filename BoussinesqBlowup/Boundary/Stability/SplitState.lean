/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.SplitHistory
public import BoussinesqBlowup.Boundary.FiniteRank.JetEvolution
public import BoussinesqBlowup.Boundary.Stability.JetDefect
public import BoussinesqBlowup.Boundary.Analysis.InitialData
import PDE.Analysis.Calculus.HolderInterpolation
import PDE.FDeriv.Calculus
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets
import PDE.Fluid.Incompressible.HalfPlane.VelocityBoundary

/-!
# The split state along a split history

## Motivation

The estimates of the forcing at one time use a list of facts about the split `W = W₁ + Ŵ₂`. Do
these facts hold at every time of a split of an admissible history? This module proves them
(step 3 of the outline, the energy; the facts are used throughout step 4; question `bb-steps`).

## The idea

The pointwise estimates of the forcing of the modified system use the facts collected in
`IsSplitState` about the split `W = W₁ + Ŵ₂` at one time: the parity and the half-plane stream of
`ω₁`, the strain of the stream of `W`, the differentiability of `W₁` and `Ŵ₂`, the vanishing of
the near-origin defect `κ` of (5.103) and of the second-order jet of `W₁` at the origin (Part I,
Lemma 4.7 and Section 5.8). This module proves them along a split of an admissible history, from
the separated representation of the modes in the bundle.

Three mechanisms are used. Half-plane stream functions are linear in the vorticity and see the
vorticity on the open upper half-plane only, so the stream of `W₁ = W - Ŵ₂` is the stream of `W`
minus the Duhamel sum of the streams of the modes. The second-order jet of `W₁` vanishes at the
origin by the jet evolution of `FiniteRank/JetEvolution.lean`, which gives `D²W(0) = D²Ŵ₂(0)`
and, with `Stability/JetDefect.lean`, `κ = 0`. And the finite initial energy forces the traces
`ω_x(0)`, `θ_xx(0)` of the solution to be those of the profile, so that `c_l(t) = c̄_l`.

## Main results

* `energy₄_congr`, `strainAtOrigin_congr`: `E₄` and `c_ω` depend only on the values on the open
  upper half-plane and on the quadrant (all states).
* `IsAdmissibleHistory.contDiff_vorticity`, `IsAdmissibleHistory.contDiff_temperature`,
  `IsAdmissibleHistory.symmetric`, `IsAdmissibleHistory.exists_support`: the slices of an
  admissible history are `C³` and `C⁴`, have the symmetry (Sym) and a common bounded support on
  every horizon (all admissible histories).
* `IsAdmissibleHistory.traces_eq_profile`, `IsAdmissibleHistory.spatialRate_eq`: the traces are
  those of the profile and `c_l(t) = c̄_l` on the life span (all admissible histories, with
  `P.Spec`).
* `IsHalfPlaneStream.add`, `IsHalfPlaneStream.const_smul`, `IsHalfPlaneStream.sub`,
  `IsHalfPlaneStream.sum`: half-plane stream functions are linear in the vorticity, and
  `IsHalfPlaneStream.congr_vorticity`: they see the vorticity on the open upper half-plane only
  (all stream pairs).
* `FiniteRankData.SeparatedSolution.isHalfPlaneStream_duhamelSum`,
  `FiniteRankData.SeparatedSolution.isHalfPlaneStream_finiteRankPart`: the stream `Ψ̂₂` of the
  finite-rank part is the half-plane stream function of `ω̂₂` when the spatial states of the
  representation are stream pairs (all separated representations, all coefficients continuous
  on `[0, t]`).
* `SplitHistory.IsSplit.isSplitState`: the split state at every time of the horizon (all splits
  of admissible histories, with `P.Spec` and the bundle).

## Relations

`IsSplitState` is defined in `Stability/WeightedForcing.lean`, `IsHalfPlaneStream` in
`Interfaces/Velocity.lean`, and admissible histories and splits in `Stability/SplitHistory.lean`.
The vanishing jet of `W₁` is `tendsto_iteratedFDeriv_finiteRankRemainder`
(`FiniteRank/JetEvolution.lean`), and the vanishing of the defect is from
`Stability/JetDefect.lean`. The initial energy is treated in `Analysis/InitialData.lean`.

The facts on admissible histories and on stream pairs are used by most modules of `Stability/`
and by modules of `EulerBlowup/Boundary/Stability/`. `SplitHistory.IsSplit.isSplitState` is used
by `Stability/FiniteRankStability.lean`, `Stability/SplitNonlinearBounds.lean`,
`Stability/SplitEvolution.lean` and the modules on the strain scalars.

## What stays open

Nothing in this module beyond its hypotheses (`P.Spec`, the bundle, an admissible history and a
split).

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Lemma 4.7, (4.19)-(4.21),
  Section 5.8.
-/

@[expose] public noncomputable section

open PDE (laplacian_add laplacian_const laplacian_const_smul)

open IncompressibleFlow (uniqueDiffOn_closedUpper)
namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter Asymptotics PDE.Common
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-! ### `E₄` depends only on the open upper half-plane -/

/-- The strain functional depends only on the values on the quadrant. -/
theorem strainAtOrigin_congr {f g : ℝ^2 → ℝ} (h : EqOn f g quadrant) :
    strainAtOrigin f = strainAtOrigin g := by
  unfold strainAtOrigin
  rw [setIntegral_congr_fun isOpen_quadrant.measurableSet fun y hy ↦ by rw [h hy]]

/-- **`E₄` depends only on the values of the states on the open upper half-plane.** -/
theorem energy₄_congr {W₁ W₁' W W' : PerturbationState}
    (h₁ : ∀ i, EqOn (W₁.component i) (W₁'.component i) upperHalfPlane)
    (h : ∀ i, EqOn (W.component i) (W'.component i) upperHalfPlane) :
    energy₄ W₁ W = energy₄ W₁' W' := by
  have hq : quadrant ⊆ upperHalfPlane := fun x hx ↦ hx.2
  have hq₁ : ∀ i, EqOn (W₁.component i) (W₁'.component i) quadrant := fun i ↦ (h₁ i).mono hq
  have hE₁ := energy₁_congr hq₁
  have hn : ∀ (i : Fin 3) (ρ : ℝ^2 → ℝ),
      weightedNorm (W₁.component i) ρ = weightedNorm (W₁'.component i) ρ := fun i ρ ↦
    supNormOn_congr fun x hx ↦ by simp only [hq₁ i hx]
  have hh : ∀ i, weightedHolder i (W₁.component i) = weightedHolder i (W₁'.component i) :=
    fun i ↦ HolderSpace.weightedSeminorm_congr fun x hx ↦ by simp only [hq₁ i hx]
  have hs : ∀ k, scalarFunctional W₁ W k = scalarFunctional W₁' W' k := by
    intro k
    fin_cases k
    · exact strainAtOrigin_congr fun x hx ↦ by simp only [show W₁.omega x = W₁'.omega x from
        hq₁ 0 hx]
    · exact strainAtOrigin_congr fun x hx ↦ by simp only [show W₁.eta x = W₁'.eta x from
        hq₁ 1 hx]
    · exact strainAtOrigin_congr ((h 0).mono hq)
    · exact strainAtOrigin_congr ((h₁ 1).mono hq)
    · exact mixedDerivAtOrigin_congr (h 1)
    · exact mixedDerivAtOrigin_congr (h 0)
  unfold energy₄ energy₃ energy₂ scalarEnergy
  rw [hE₁]
  simp only [hn, hh, hs]

/-! ### Admissible histories -/

section History

variable {P : FrozenProfile} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞}
  {sol : VorticityStreamFields} {cl cω cθ : ℝ → ℝ}

namespace IsAdmissibleHistory

variable (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ)
include h

/-- The vorticity slices are `C³`. -/
theorem contDiff_vorticity {t : ℝ} (ht : t ∈ lifeSpan T) :
    ContDiff ℝ 3 fun y ↦ sol.vorticity y t :=
  (h.admissible t ht).contDiff_vorticity (by have := h.order; omega)

/-- The temperature slices are `C⁴`. -/
theorem contDiff_temperature {t : ℝ} (ht : t ∈ lifeSpan T) :
    ContDiff ℝ 4 fun y ↦ sol.temperature y t :=
  (h.admissible t ht).contDiff_temperature (by have := h.order; omega)

/-- The slices have the symmetry (Sym). -/
theorem symmetric {t : ℝ} (ht : t ∈ lifeSpan T) :
    IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t) :=
  (h.admissible t ht).symmetric

/-- The spatial jets are continuous on every horizon. -/
theorem jets_Icc {t₀ : ℝ} (ht₀ : t₀ ∈ lifeSpan T) : HasContinuousSpatialJetsOn sol (Icc 0 t₀) :=
  ⟨fun j hj ↦ (h.jets.vorticity j hj).mono (prod_mono subset_rfl (Icc_subset_lifeSpan ht₀)),
    fun j hj ↦ (h.jets.temperature j hj).mono (prod_mono subset_rfl (Icc_subset_lifeSpan ht₀))⟩

/-- The supports are bounded on every horizon. -/
theorem exists_support {t₀ : ℝ} (ht₀ : t₀ ∈ lifeSpan T) :
    ∃ ρ : ℝ, ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0 :=
  h.solution.support 0 t₀ (Icc_subset_lifeSpan ht₀)

/-- At time zero the perturbation is the initial perturbation on the closed upper half-plane. -/
theorem perturbation_zero_eqOn (i : Fin 3) :
    EqOn ((perturbation P sol 0).component i) ((initialPerturbation P ω₀ θ₀).component i)
      {x | 0 ≤ x 1} := by
  have hω : EqOn (fun x ↦ sol.vorticity x 0 - P.vorticity x) (fun x ↦ ω₀ x - P.vorticity x)
      {x | 0 ≤ x 1} := fun x hx ↦ by simp only [(h.initial x hx).1]
  have hθ : EqOn (fun x ↦ sol.temperature x 0 - P.temperature x)
      (fun x ↦ θ₀ x - P.temperature x) {x | 0 ≤ x 1} := fun x hx ↦ by
    simp only [(h.initial x hx).2]
  fin_cases i
  · exact hω
  · exact fun x hx ↦ PDE.partialDerivWithin_congr 0 hθ hx
  · exact fun x hx ↦ PDE.partialDerivWithin_congr 1 hθ hx

/-- At time zero `E₄(W(0), W(0)) = E_in < E_*`. -/
theorem energy₄_zero_lt :
    energy₄ (perturbation P sol 0) (perturbation P sol 0) < ENNReal.ofReal energyThreshold := by
  have hq : upperHalfPlane ⊆ {x : ℝ^2 | 0 ≤ x 1} := fun x (hx : 0 < x 1) ↦ hx.le
  rw [energy₄_congr (fun i ↦ (h.perturbation_zero_eqOn i).mono hq)
    (fun i ↦ (h.perturbation_zero_eqOn i).mono hq)]
  exact h.energy_lt

/-- At time zero `E₁(W(0)) < ∞`. -/
theorem energy₁_zero_lt_top : energy₁ (perturbation P sol 0) < ⊤ := by
  refine lt_of_le_of_lt ?_ (h.energy₄_zero_lt.trans ENNReal.ofReal_lt_top)
  calc energy₁ (perturbation P sol 0) ≤ energy₂ (perturbation P sol 0) := le_max_left _ _
    _ ≤ energy₃ (perturbation P sol 0) := le_max_left _ _
    _ ≤ energy₄ (perturbation P sol 0) (perturbation P sol 0) := le_max_left _ _

/-- **The traces are those of the profile**: `ω_x(t, 0) = ω̄_x(0)` and `θ_xx(t, 0) = θ̄_xx(0)` at
every time of the life span, since the traces are constant and the finite initial energy forces
the jets of the initial perturbation to vanish. -/
theorem traces_eq_profile (hP : P.Spec) {t : ℝ} (ht : t ∈ lifeSpan T) :
    vorticityXAtOrigin sol t = xDerivAtOrigin P.vorticity ∧
      temperatureXXAtOrigin sol t = xxDerivAtOrigin P.temperature := by
  have h0 : (0 : ℝ) ∈ lifeSpan T := HalfPlane.zero_mem_lifeSpan h.lifeSpan_pos
  have hJ0 := fun i ↦ tendsto_jets_perturbation_zero hP (h.contDiff_vorticity h0)
    (h.contDiff_temperature h0) h.energy₁_zero_lt_top i
  have := Boussinesq.neBot_upperHalfPlane
  have htr0 : vorticityXAtOrigin sol 0 = xDerivAtOrigin P.vorticity ∧
      temperatureXXAtOrigin sol 0 = xxDerivAtOrigin P.temperature := by
    constructor
    · have h' := tendsto_nhds_unique (hP.tendsto_perturbation (h.contDiff_vorticity h0)
        (h.contDiff_temperature h0) 0 [0] (by norm_num)) ((hJ0 0).2.1 0)
      exact sub_eq_zero.1 h'
    · have h' := tendsto_nhds_unique (hP.tendsto_perturbation (h.contDiff_vorticity h0)
        (h.contDiff_temperature h0) 1 [0] (by norm_num)) ((hJ0 1).2.1 0)
      have h'' : temperatureXXAtOrigin sol 0 - originLimit (∂[0] P.state.eta) = 0 := h'
      rw [originLimit_congr (PDE.eqOn_partialDeriv isOpen_upperHalfPlane P.state_eta_eqOn 0)]
        at h''
      exact sub_eq_zero.1 h''
  rw [(h.traces t ht).1, (h.traces t ht).2, ← (h.traces 0 h0).1, ← (h.traces 0 h0).2]
  exact htr0

/-- **The dilation rate is the profile rate**, `c_l(t) = c̄_l`, on the life span. -/
theorem spatialRate_eq (hP : P.Spec) {t : ℝ} (ht : t ∈ lifeSpan T) : cl t = P.spatialRate := by
  rw [(h.solution.normalization t ht).spatial_rate_eq, (h.traces_eq_profile hP ht).1,
    (h.traces_eq_profile hP ht).2, FrozenProfile.spatialRate]

end IsAdmissibleHistory

end History

/-! ### Half-plane stream functions are linear -/

namespace IsHalfPlaneStream

variable {ω ω' ψ ψ' : ℝ^2 → ℝ}

/-- The zero stream function of the zero vorticity. -/
theorem zero : IsHalfPlaneStream 0 0 where
  contDiffOn := contDiffOn_const
  poisson x _ := by
    change -PDE.laplacian (fun _ : ℝ^2 ↦ (0 : ℝ)) x = 0
    rw [laplacian_const, neg_zero]
  boundary _ := rfl
  odd x _ := by simp
  growth := isLittleO_zero _ _

/-- The sum of two stream pairs is a stream pair. -/
theorem add (h : IsHalfPlaneStream ω ψ) (h' : IsHalfPlaneStream ω' ψ') :
    IsHalfPlaneStream (ω + ω') (ψ + ψ') where
  contDiffOn := h.contDiffOn.add h'.contDiffOn
  poisson x hx := by
    have hU := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
    change -PDE.laplacian (fun y ↦ ψ y + ψ' y) x = ω x + ω' x
    rw [laplacian_add _ _ _ (h.contDiffOn.contDiffAt hU) (h'.contDiffOn.contDiffAt hU),
      ← h.poisson x hx, ← h'.poisson x hx]
    ring
  boundary x₁ := by simp [h.boundary x₁, h'.boundary x₁]
  odd x hx := by simp [h.odd x hx, h'.odd x hx]; ring
  growth := h.growth.add h'.growth

/-- A constant multiple of a stream pair is a stream pair. -/
theorem const_smul (c : ℝ) (h : IsHalfPlaneStream ω ψ) :
    IsHalfPlaneStream (c • ω) (c • ψ) where
  contDiffOn := contDiffOn_const.smul h.contDiffOn
  poisson x hx := by
    change -PDE.laplacian (fun y ↦ c * ψ y) x = c * ω x
    rw [laplacian_const_smul, ← h.poisson x hx]
    ring
  boundary x₁ := by simp [h.boundary x₁]
  odd x hx := by simp [h.odd x hx]
  growth := h.growth.const_smul_left c

/-- The difference of two stream pairs is a stream pair. -/
theorem sub (h : IsHalfPlaneStream ω ψ) (h' : IsHalfPlaneStream ω' ψ') :
    IsHalfPlaneStream (ω - ω') (ψ - ψ') := by
  have := h.add (h'.const_smul (-1))
  simpa [sub_eq_add_neg] using this

/-- The half-plane stream function depends only on the vorticity on the open upper half-plane. -/
theorem congr_vorticity (hψ : IsHalfPlaneStream ω ψ) (h : ∀ x ∈ upperHalfPlane, ω' x = ω x) :
    IsHalfPlaneStream ω' ψ where
  contDiffOn := hψ.contDiffOn
  poisson x hx := by rw [h x hx]; exact hψ.poisson x hx
  boundary := hψ.boundary
  odd := hψ.odd
  growth := hψ.growth

/-- A finite sum of stream pairs is a stream pair. -/
theorem sum {ι : Type*} (s : Finset ι) {ω ψ : ι → ℝ^2 → ℝ}
    (h : ∀ i ∈ s, IsHalfPlaneStream (ω i) (ψ i)) :
    IsHalfPlaneStream (∑ i ∈ s, ω i) (∑ i ∈ s, ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end IsHalfPlaneStream

/-! ### The stream of the finite-rank part -/

namespace FiniteRankData.SeparatedSolution

variable {P : FrozenProfile} {D : FiniteRankData} {W₁ W : ℝ → PerturbationState}

/-- **The stream of a Duhamel sum of the modes**: if the spatial states of a separated
representation are stream pairs, `∑_m ∫₀ᵗ a_m(s) Ψ̂_m(t - s) ds` is the half-plane stream function
of the vorticity of `∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` for coefficients `a` continuous on `[0, t]`. -/
theorem isHalfPlaneStream_duhamelSum (R : D.SeparatedSolution)
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k)) {a : D.Mode → ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    IsHalfPlaneStream (D.duhamelSum a t).omega
      (∑ m, streamDuhamel (a m) (D.solutionStream m) t) := by
  have hω : (D.duhamelSum a t).omega = ∑ m, ∑ k,
      R.remainderCoeff a m k t • (R.field m k).omega := by
    have h : (D.duhamelSum a t).component 0 = _ := R.duhamelSum_component_eq ht hc 0
    funext x
    change (D.duhamelSum a t).component 0 x = _
    rw [h]
    simp [remainderField, Finset.sum_apply]
  have hψ : ∑ m, streamDuhamel (a m) (D.solutionStream m) t = ∑ m, ∑ k,
      R.remainderCoeff a m k t • R.stream m k := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show D.solutionStream m = fun τ ↦ ∑ k, R.coeff m k τ • R.stream m k from
      funext (R.solutionStream_eq m)]
    exact streamDuhamel_sum_smul _ _ _ _ fun k _ ↦ intervalIntegrable_mul_kernel ht
      (R.aestronglyMeasurable_coeff m k t) (R.bounded_coeff m k t) (hc m)
  rw [hω, hψ]
  exact IsHalfPlaneStream.sum _ fun m _ ↦ IsHalfPlaneStream.sum _ fun k _ ↦
    (hs m k).const_smul _

/-- **The stream of the finite-rank part**: if the spatial states of a separated representation
are stream pairs, `Ψ̂₂(t)` is the half-plane stream function of `ω̂₂(t)` for coefficients
continuous on `[0, t]`. -/
theorem isHalfPlaneStream_finiteRankPart (R : D.SeparatedSolution)
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k)) {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (W s) m) (Icc 0 t)) :
    IsHalfPlaneStream (finiteRankPart P D W₁ W t).omega (finiteRankStream P D W₁ W t) :=
  R.isHalfPlaneStream_duhamelSum hs ht hc

end FiniteRankData.SeparatedSolution

/-! ### The split state -/

section State

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}

/-- A function smooth to the boundary of order one is differentiable at the points of the open
upper half-plane. -/
private theorem differentiableAt_of_isSmoothToBoundary {f : ℝ^2 → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : Boussinesq.IsSmoothToBoundary n f) {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    DifferentiableAt ℝ f x := by
  obtain ⟨F, hF, hEq⟩ := hf
  have hU := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hFx : DifferentiableAt ℝ F x :=
    ((hF.contDiffAt hU).differentiableAt (by simp; omega))
  exact hFx.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) hEq)

/-- **The split state along a split** (Part I, Lemma 4.7 and Section 5.8): at every time of the
horizon, `W = W₁ + Ŵ₂`, `ω₁` is odd in `x₁` with the half-plane stream `ψ - Ψ̂₂`, the strain of
`ψ` is `c_ω(ω)`, `W₁` and `Ŵ₂` are differentiable on the quadrant, and `κ = 0` and
`D²W(0) = D²Ŵ₂(0)` because the second-order jet of `W₁` vanishes at the origin
(`tendsto_iteratedFDeriv_finiteRankRemainder`). Every estimate of the forcing along a split
starts from these facts. Proof: the split identity, the linearity of half-plane stream
functions, the regularity of the slices and of the spatial states, and the vanishing jet of
`W₁` with the lemmas of `Stability/JetDefect.lean` for `κ`. -/
theorem SplitHistory.IsSplit.isSplitState {S : SplitHistory P D} (hS : S.IsSplit)
    (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    IsSplitState P D.approx (S.remainder t) (S.perturbation t) (S.finiteRankPart t)
      (S.remainderStream t) (S.stream t) := by
  obtain ⟨R, hfield, hcoef, hstrain, hstream⟩ := C.separated.exists_separated
  have htL := Icc_subset_lifeSpan hT₀ ht
  have hc : ∀ m, ContinuousOn (S.coefficient m) (Icc 0 t) := fun m ↦
    (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)
  have hsplit := hS.eq_sub t ht
  have hadd : S.perturbation t = S.remainder t + S.finiteRankPart t := by
    rw [hsplit, sub_add_cancel]
  have hcomp : ∀ j, (S.remainder t).component j =
      (S.perturbation t).component j - (S.finiteRankPart t).component j := fun j ↦ by
    rw [hsplit, PerturbationState.sub_component]
  have hrep : ∀ j, (S.finiteRankPart t).component j =
      R.remainderField S.coefficient t j := R.duhamelSum_component_eq ht.1 hc
  have hW₂ : ∀ j, ContDiff ℝ 3 ((S.finiteRankPart t).component j) := fun j ↦ by
    rw [hrep j]; exact R.contDiff_remainderField hfield _ t j
  have hWsm : ∀ j, Boussinesq.IsSmoothToBoundary 3 ((S.perturbation t).component j) :=
    hP.isSmoothToBoundary_perturbation (h.contDiff_vorticity htL) (h.contDiff_temperature htL)
  obtain ⟨ρ, hρ⟩ := h.exists_support hT₀
  -- the stream of the perturbation has the strain `c_ω(ω)`
  have hstrainψ : streamStrain (S.stream t) = strainAtOrigin (S.perturbation t).omega :=
    hP.streamStrain_perturbationStream (h.contDiff_vorticity htL)
      (h.symmetric htL).vorticity_odd (fun x hx hxρ ↦ (hρ t ht x hx hxρ).1)
      (h.solution.stream t htL) (h.solution.regularity.streamFunction_spatial_contDiff htL)
  -- the jets of `W₁` of order at most two vanish at the origin (Part I, Lemma 4.7)
  have hjet := tendsto_iteratedFDeriv_finiteRankRemainder hP R hfield hcoef hstrain C.spaceTime
    C.approximation.range_vanishes h.solution hT₀
    (fun s hs ↦ h.contDiff_vorticity (Icc_subset_lifeSpan hT₀ hs))
    (fun s hs ↦ h.contDiff_temperature (Icc_subset_lifeSpan hT₀ hs)) (h.jets_Icc hT₀)
    (fun s hs ↦ h.origin s (Icc_subset_lifeSpan hT₀ (Ioo_subset_Icc_self hs)) hs.1)
    (fun s hs ↦ h.symmetric (Icc_subset_lifeSpan hT₀ hs)) hρ h.energy₁_zero_lt_top hS.eq_sub
    hS.continuousOn_coefficient t ht
  have h₁ : ∀ i, Tendsto (iteratedFDeriv ℝ 2 ((S.remainder t).component i))
      (𝓝[upperHalfPlane] 0) (𝓝 0) := fun i ↦ hjet i 2 (by norm_num)
  have hc₁ : ∀ i, ContDiffOn ℝ 2 ((S.remainder t).component i) upperHalfPlane := fun i ↦ by
    rw [hcomp i]
    exact ((hWsm i).contDiffOn.sub (hW₂ i).contDiffOn).of_le
      (by norm_num)
  -- `Ŵ₂` vanishes to second order at the origin, as the modes do
  have h₂ : ∀ j, VanishesToOrder 2 ((S.finiteRankPart t).component j) := by
    intro j
    have h0 : (S.finiteRankPart t).component j 0 = 0 := by
      change (Boussinesq.BoundaryBlowup.finiteRankPart P D S.remainder S.perturbation t).component j
        0 = 0
      simp only [Boussinesq.BoundaryBlowup.finiteRankPart, FiniteRankData.duhamelSum,
        PerturbationState.sum_component, Finset.sum_apply, duhamel_component]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hz : EqOn (fun s ↦ D.coefficient P (S.remainder s) (S.perturbation s) m *
          (D.solution m (t - s)).component j 0) (fun _ ↦ 0) (uIcc 0 t) := fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        have hτ : 0 ≤ t - s := by linarith [hs.2]
        simp only
        rw [((C.spaceTime.vanishes m (t - s) j hτ).eq_zero_of_two
          (((C.spaceTime.regular m (t - s) j hτ).1.differentiable (by norm_num)) 0)).1,
          mul_zero]
      rw [intervalIntegral.integral_congr hz]
      simp
    have hd : fderivWithin ℝ ((S.finiteRankPart t).component j) {x | 0 ≤ x 1} 0 = 0 := by
      have hdiff := ((hW₂ j).differentiable (by norm_num)) 0
      rw [hdiff.hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_closedUpper 0 (by simp)), ← fderivWithin_univ]
      refine PDE.fderivWithin_eq_zero_of_partialDerivWithin fun a ↦ ?_
      rw [PDE.partialDerivWithin_univ, hrep j]
      exact R.partialDeriv_remainderField_eq_zero C.spaceTime ht.1 hc j a
    have hO := PDE.isBigO_sq_of_contDiffOn PDE.Analysis.convex_closedUpperHalfPlane
      uniqueDiffOn_closedUpper (by simp) ((hW₂ j).contDiffOn.of_le (by norm_num)) h0 hd
    simpa [VanishesToOrder] using hO
  have hW₂sm : ∀ j, Boussinesq.IsSmoothToBoundary 3 ((S.finiteRankPart t).component j) :=
    fun j ↦ Boussinesq.IsSmoothToBoundary.of_contDiff (hW₂ j)
  -- hence `D²W(0) = D²Ŵ₂(0)`
  have hJ : (S.perturbation t).originJet = (S.finiteRankPart t).originJet := by
    rw [hadd]
    exact PerturbationState.originJet_add_eq_of_tendsto hc₁ h₁ fun i ↦
      (hW₂sm i).mono (by norm_num)
  refine ⟨hadd, fun x hx ↦ ?_, ?_, hstrainψ, fun x hx j ↦ ?_, fun x hx j ↦ ?_, fun i ↦ ?_, hJ⟩
  · -- oddness of `ω₁` on the closed upper half-plane
    have h1 := (h.symmetric htL).vorticity_odd x hx
    have h2 := hP.symmetric.vorticity_odd x hx
    have h3 := FiniteRankData.duhamelSum_component_reflection C.spaceTime
      (a := fun m s ↦ D.coefficient P (S.remainder s) (S.perturbation s) m) ht.1 0 hx
    have e := congrFun (hcomp 0)
    simp only [PerturbationState.component_zero, Pi.sub_apply] at e h3
    rw [e, e]
    change (S.sol.vorticity _ t - P.vorticity _) - _ = -((S.sol.vorticity x t - P.vorticity x) - _)
    rw [show S.sol.vorticity (coordinateReflection 0 x) t = -S.sol.vorticity x t from h1, h2]
    change _ - (S.finiteRankPart t).omega (coordinateReflection 0 x) = _
    rw [show (S.finiteRankPart t).omega (coordinateReflection 0 x) =
      componentParity 0 * (S.finiteRankPart t).omega x from h3]
    simp only [componentParity, Matrix.cons_val_zero]
    ring
  · -- the half-plane stream of `ω₁`
    have hω : (S.remainder t).omega = ((fun y ↦ S.sol.vorticity y t) - P.vorticity) -
        (S.finiteRankPart t).omega := by
      rw [show (S.remainder t).omega = (S.remainder t).component 0 from rfl, hcomp 0]
      rfl
    have hψ : S.remainderStream t = ((fun y ↦ S.sol.streamFunction y t) - P.streamFunction) -
        finiteRankStream P D S.remainder S.perturbation t := rfl
    rw [hω, hψ]
    exact ((h.solution.stream t htL).sub hP.stream).sub
      (R.isHalfPlaneStream_finiteRankPart hstream ht.1 hc)
  · rw [hcomp j]
    exact ((differentiableAt_of_isSmoothToBoundary (by norm_num) (hWsm j) hx.2).sub
      (((hW₂ j).differentiable (by norm_num)) x)).differentiableWithinAt
  · exact (((hW₂ j).differentiable (by norm_num)) x).differentiableWithinAt
  -- the near-origin defect `κ` vanishes
  · rw [hadd]
    have hs : streamStrain (S.stream t) =
        strainAtOrigin (S.remainder t + S.finiteRankPart t).omega := by rw [← hadd]; exact hstrainψ
    exact congrFun (hP.jetDefect_eq_zero_of_split D.approx hs hc₁ h₁ hW₂sm h₂ C.approximation) i

end State

end Boussinesq.BoundaryBlowup
