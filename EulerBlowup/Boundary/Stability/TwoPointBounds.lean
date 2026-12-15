/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.HolderComponents
public import EulerBlowup.Boundary.Stability.ForcingComparison
public import BoussinesqBlowup.Boundary.Stability.NonlinearHolderForcing

/-!
# The bounds of the two-point forcings of the inner estimate

## Motivation

Three components of the energy `E_{4,m}` are Hölder seminorms, and their forcings are
differences at two points. The Boussinesq inequality (D.16) bounds such a forcing for a
Boussinesq solution. Is the two-point forcing of the Euler split within the same budget, up to
an error `O(δ + ν^{-γ})`, on every pair of points? (step 4 of the Euler outline, Part I
(D.12)-(D.16), Sections 6.4.8 and 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

The Hölder components of `E_{4,m}` solve their two-point equations with the Boussinesq
dampings and the Euler forcing `twoPointForcing`
(`SplitHistory.IsBootstrapHistory.solvesAlongPaths_holder`). This module reduces the bound
`SplitHistory.IsTwoPointBound` of that forcing, on every pair of the open quadrant, to the
Boussinesq estimate (D.16) of Chen and Hou at the Euler state and to three comparisons of
Euler and Boussinesq quantities.

The Boussinesq two-point forcing at the Euler state, `planarForcing`, has the same component
`W₁`, the same base point and the same bad-term stream `ψ₁` (a half-plane stream of `ω₁`), the
planar velocity `U^B = u_2D(ω + ε̄)` of a half-plane stream `ψ` of `ω` in place of
`U^E = v_ζ - b_N`, and the Boussinesq right side
`R^B = B_mod + N_{W₁} + N_{Ŵ₂} + F̄_loc - R_loc` (`planarTendency`, the right side of the
modified system (5.104) at the Euler state, without derivatives of `W₁`) in place of
`R^E = T^E - d^N W₁`. Since the linear forcing depends only on `W₁` and `ψ₁`,
`holderScale_mul_abs_holderForcing_le_add` gives

`μ_{h,j} |F^E| ≤ μ_{h,j} |F^B| + μ_{h,j} |δ(T_{ΔU} J) gⱼ| + κ(h, δ(ΔU)) E_* + μ_{h,j} gⱼ |δ(ΔR ψⱼ)|`

with `ΔU = U^E - U^B`, `ΔR = R^E - R^B`, `J = W₁ⱼ ψⱼ` and the gap modulus `κ`. The Boussinesq
profile is a numerical approximation: its residual stays in `R^B` through `F̄_loc` and the
planar Poisson error through `U^B`, so the comparisons concern only Euler minus Boussinesq
terms.

The pairs are of two kinds.

* Both points beyond `2 S(t)`: `twoPointForcing` vanishes
  (`SplitHistory.IsSupportedHistory.twoPointForcing_eq_zero`) and the Boussinesq budget is
  nonnegative (`Certificates.holderBudget_nonneg`).
* A point within `2 S(t)`: the comparison above. The Boussinesq estimate at the Euler state
  follows from the generalized Boussinesq lemma
  (`FrozenProfile.holderScale_mul_abs_holderForcing_le`) and the domination of the nonlinear
  pieces by the tables (`NonlinearHolderBudget.Dominates`) wherever the modified energy
  controls the pair (`isHolderPairControlled_of_modifiedEnergy₄`): for the vorticity component
  at every pair, since its forcing involves only `ω₁` and `η₁`, and for all components at pairs
  inside `|x| < ν/2`, where `φ_{3,m} = φ₃`. For the components `η₁`, `ξ₁` at pairs reaching
  `|x| ≥ ν/2` the weight of `ξ₁` changes and Part I, Section 6.4.8 bounds the difference of the
  estimates by `ν^{-γ}` (the term `2 |U_x(0)| E_{4,m}` of the origin strain stays in the
  budget, where the Boussinesq table has `3 |U_x(0)| E_*`).

## Main results

* `TwoPointDiscrepancies.discrepancies` (family): transport, tendency and gap estimates for
  a pair meeting the doubled support, without either aggregate planar two-point estimate.

* `TwoPointComparisons.isTwoPointBound`: the two-point bounds on all pairs. From `P.Spec`, the
  bundle `Certificates P D B` and `TwoPointComparisons` with the constant `K`: for every
  `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, bootstrap history, Hölder component and bad-term stream, the Euler
  two-point forcing is within the Boussinesq budget up to `twoPointConstant K (δ + ν^{-γ})`
  (all profiles, data and budgets with these hypotheses; cutoffs `ζ` equal to `1` on the ball
  of radius `1/1024` and `0` beyond `1/512`; the far field `w = c̄_l x`).
* `TwoPointComparisons` (definition): the nine inputs, with constants chosen before `ν`, `δ`,
  the history and the time. Every field is proved elsewhere: `velocity`, `gapRate`,
  `gapRateMixed` (`VelocityDifference.lean`), `transport` (`WeightTransport.lean`), `planarTail`
  (`PlanarTail.lean`), `planar` (`PlanarTables.lean`) and `far` (`FarXiForcing.lean`) from
  `P.Spec` and the bundle; `tendency` (`ComparisonForcingHolder.lean`) from
  `InnerComparisons`; `tendencyPoint` (`TwoPointTendency.lean`) from `InnerComparisons` and
  `OnePointComparisons`.
* `twoPointConstant` (definition): the constant `(3 + 4 E_* + 2 Σ_k G_k) K` of the bound.
* `SplitHistory.planarTendency`, `SplitHistory.planarForcing` (definitions): `R^B` and `F^B`.
* `holderScale_mul_weightedHolder_le_modifiedEnergy₄`,
  `abs_component_mul_decayWeight_le_of_modifiedEnergy₄`,
  `isHolderPairControlled_of_modifiedEnergy₄`: the controls of the Boussinesq estimate by
  `E_{4,m}` (all states).
* `SplitHistory.IsSupportedHistory.holderVelocity_sub_eq_velocityDifference`: on the active
  disc `U^E - U^B` is the velocity difference `Δv` of the one-point comparisons.
* `SplitHistory.IsComparisonPoint.holderTendency_sub_planarTendency`: `R^E - R^B` is the
  comparison forcing of the one-point comparisons.
* `SplitHistory.holderScale_mul_abs_twoPointForcing_le`: the comparison at one pair.
* `SplitHistory.IsSupportedHistory.holderScale_mul_abs_transport_le_of_exterior`,
  `SplitHistory.IsSupportedHistory.holderScale_mul_holderGap_mul_abs_tendency_le_of_exterior`:
  the transport and the tendency differences on a pair with a point beyond `2 S(t)`.
* `SplitHistory.IsSupportedHistory.exists_isHalfPlaneStream`: the half-plane streams of `ω₁`
  and `ω`, and the parity of `ω₁`.
* `SplitHistory.IsSupportedHistory.scale_mul_activeRadius_lt`,
  `SplitHistory.IsSupportedHistory.isComparisonPoint_of_le_activeRadius`,
  `SplitHistory.IsComparisonPoint.transportField_sub_eq`,
  `SplitHistory.IsInnerPremise.energy_le`: the scale and the comparison points on the active
  disc, the transport field against the Boussinesq transport, and `E_{4,m} ≤ E_*` at a time of
  the inner premise.

## Relations

The two-point equations and `SplitHistory.IsTwoPointBound` are in `HolderComponents.lean`, the
comparison points, `SplitHistory.comparisonForcing` and `SplitHistory.velocityDifference` in
`ForcingComparison.lean`. The Boussinesq estimates are
`holderScale_mul_abs_holderForcing_le_add` and
`FrozenProfile.holderScale_mul_abs_holderForcing_le`
(`BoussinesqBlowup/Boundary/Stability/HolderEstimate.lean`).

`exists_twoPointComparisons` (`InnerInputs.lean`) proves `TwoPointComparisons` for
`γ ≤ farPairExponent`, and `exists_bootstrapEstimates` passes
`TwoPointComparisons.isTwoPointBound` to `innerEstimate_of_forcingBounds`
(`InnerBootstrap.lean`). `PlanarTables.lean`, `FarXiForcing.lean`, `PlanarTail.lean`,
`ComparisonForcingHolder.lean`, `VelocityDifference.lean` and `WeightTransport.lean` use the
definitions and the controls of this module to prove the fields.

## What stays open

Nothing in this module beyond its hypotheses. `TwoPointComparisons` is a hypothesis of
`TwoPointComparisons.isTwoPointBound`; it is proved in `InnerInputs.lean`. The constants `K`
and `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.104), (D.12)-(D.16),
  Sections 6.4.8 and 6.4.9.
-/

@[expose] public noncomputable section

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open scoped NNReal ENNReal

set_option linter.missingDocs true

/-! ### The controls of the Boussinesq estimate by the modified energy -/

/-- The Hölder seminorms of `E_{4,m}`: `μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ} ≤ E_{4,m}(W₁, W)`. -/
theorem holderScale_mul_weightedHolder_le_modifiedEnergy₄ (ν : ℝ) (W₁ W : PerturbationState)
    (j : Fin 3) :
    ENNReal.ofReal (holderScale j) * weightedHolder j (W₁.component j) ≤
      modifiedEnergy₄ ν W₁ W :=
  (le_iSup (fun i : Fin 3 ↦ ENNReal.ofReal (holderScale i) *
    weightedHolder i (W₁.component i)) j).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- **The weighted sup bounds of `E_{4,m}` with the Boussinesq decaying weights**: if
`E_{4,m}(W₁, W) ≤ E`, then `|W₁ₖ φₖ|(y) ≤ E` at every point of the quadrant for `ω₁` and `η₁`,
and for `ξ₁` at the points with `|y| < ν/2`, where `φ_{3,m} = φ₃`. -/
theorem abs_component_mul_decayWeight_le_of_modifiedEnergy₄ {ν E : ℝ}
    {W₁ W : PerturbationState} (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E)
    {y : ℝ^2} (hy : y ∈ quadrant) (k : Fin 3) (hk : k = 2 → ‖y‖ < ν / 2) :
    |W₁.component k y * decayWeight k y| ≤ E := by
  have key : ∀ i : Fin 2, weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
      (decayWeight (Fin.castLE (by norm_num) i)) ≤ modifiedEnergy₄ ν W₁ W := fun i ↦
    (le_iSup (fun i : Fin 2 ↦ weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
      (decayWeight (Fin.castLE (by norm_num) i))) i).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hpt : ∀ {f ρ : ℝ^2 → ℝ}, weightedNorm f ρ ≤ modifiedEnergy₄ ν W₁ W →
      |f y * ρ y| ≤ E := fun {f ρ} h ↦ by
    have h' := (enorm_le_weightedNorm (f := f) (ρ := ρ) hy).trans (h.trans hE)
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hE0] at h'
  fin_cases k
  · exact hpt (key 0)
  · exact hpt (key 1)
  · have hξ : weightedNorm W₁.xi (modifiedDecayWeight ν) ≤ modifiedEnergy₄ ν W₁ W :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    have h := hpt hξ
    rwa [modifiedDecayWeight_of_lt (hk rfl)] at h

/-- **The modified energy controls the Boussinesq Hölder estimate** of the `j`-th component at
the pair `(x, z)` (`IsHolderPairControlled`) when `E_{4,m}(W₁, W) ≤ E`, for the vorticity
component at every pair (its forcing involves `ω₁` and `η₁` only) and for every component at the
pairs inside `|x| < ν/2`. -/
theorem isHolderPairControlled_of_modifiedEnergy₄ {ν E : ℝ} {W₁ W : PerturbationState}
    (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) {j : Fin 3} {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hj : j = 0 ∨ ‖x‖ < ν / 2 ∧ ‖z‖ < ν / 2) :
    IsHolderPairControlled W₁ E j x z where
  vorticity := ((le_max_left _ _).trans (le_max_left _ _)).trans
    ((energy₃_vorticity_le_modifiedEnergy₄ ν W₁ W).trans hE)
  holder k := (holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν W₁ W k).trans hE
  sup k hk y hy := by
    have hy' : y ∈ quadrant := by
      rcases hy with rfl | rfl
      exacts [hx, hz]
    refine abs_component_mul_decayWeight_le_of_modifiedEnergy₄ hE0 hE hy' k fun hk2 ↦ ?_
    rcases hj with rfl | ⟨hxν, hzν⟩
    · rcases hk with rfl | rfl
      · exact absurd hk2 (by decide)
      · exact absurd hk2 (by simp [couplingIndex])
    · rcases hy with rfl | rfl
      exacts [hxν, hzν]

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
  (χ : ℝ → ℝ) (ν : ℝ)

/-- **The Boussinesq right side at the Euler state**, `R^B = B_mod + N_{W₁} + N_{Ŵ₂} + F̄_loc -
R_loc`: the forcing of the modified system (5.104) with the planar velocity `U^B = u_2D(ω + ε̄)`
of a half-plane stream `ψ` of `ω` and the bad term of a half-plane stream `ψ₁` of `ω₁`, for the
Euler `W₁`, `Ŵ₂` and the residual operator of the Euler coefficients. It has no derivative of
`W₁`: the transport of `W₁` is in the two-point equation. -/
def planarTendency (ψ₁ ψ : ℝ^2 → ℝ) (j : Fin 3) (y : ℝ^2) (t : ℝ) : ℝ :=
  (P.modifiedBadTerm D.approx (S.remainder t) ψ₁).component j y +
    (stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (S.remainder t)).component j y +
    (jetCorrectedVelocityTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ)
      (S.finiteRankPart P D χ ν t)).component j y +
    (P.localResidual D.approx).component j y -
    (P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
      (S.finiteRankPart P D χ ν t)).component j y

/-- **The Boussinesq two-point forcing at the Euler state**: the forcing of (D.16) with the base
point of the tables, the Euler `W₁`, the bad-term stream `ψ₁`, the planar velocity `U^B` of `ψ` and
the Boussinesq right side `planarTendency`. -/
def planarForcing (ψ₁ ψ : ℝ^2 → ℝ) (j : Fin 3) (q : ℝ^2 × ℝ^2) (t : ℝ) : ℝ :=
  P.holderForcing D.approx j (B.stability.holderBase j q.1 q.2) (P.modifiedVelocityField ψ)
    (S.remainder t) ψ₁ (fun y ↦ S.planarTendency P D χ ν ψ₁ ψ j y t) q.1 q.2

/-- The transport of the Hölder weight by a velocity depends only on its value at the point. -/
theorem _root_.Boussinesq.BoundaryBlowup.holderWeightTransport_congr (j : Fin 3)
    {U U' : ℝ^2 → ℝ^2} {x : ℝ^2} (h : U x = U' x) :
    holderWeightTransport j U x = holderWeightTransport j U' x := by
  simp only [holderWeightTransport, h]

variable {S P D B χ ν}

/-- **The half-plane streams of the Euler state**: at a time of `[0, T₀]` of a supported history
with `E_{4,m} ≤ E_*`, `ω₁` is odd in `x₁`, the quadrant potential of its even extension is a
half-plane stream of `ω₁` (its weighted source norm is bounded, `remainder_omega_mem_weighted`),
and adding the half-plane stream `ψ₂` of `ω - ω₁` of the split gives one of `ω`. -/
theorem IsSupportedHistory.exists_isHalfPlaneStream {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B)
    (hν0 : 0 < ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hE : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold) :
    IsTangentiallyOdd (S.remainder t).omega ∧
      (∃ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁) ∧
      ∃ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ := by
  obtain ⟨hcont, hodd, -, -, -, hw, -⟩ := h.remainder_omega_mem_weighted hP C hν0 ht hE
  set F := PDE.Analysis.evenReflection (S.remainder t).omega with hFdef
  have hFe : ∀ y : ℝ^2, 0 ≤ y 1 → F y = (S.remainder t).omega y := fun y hy ↦
    PDE.Analysis.evenReflection_of_nonneg hy
  have hFc : ContinuousOn F {y | 0 ≤ y 1} := hcont.congr fun y hy ↦ hFe y hy
  have hFo : ∀ y : ℝ^2, 0 ≤ y 1 →
      F (PDE.Common.coordinateReflection 0 y) = -F y := fun y hy ↦ by
    have hy' : 0 ≤ (PDE.Common.coordinateReflection (0 : Fin 2) y) 1 := by
      rw [PDE.Common.coordinateReflection_apply_of_ne 0 1 (by decide) y]
      exact hy
    rw [hFe _ hy', hFe y hy]
    exact hodd y hy
  have hM : (0 : ℝ) ≤ 28 * (energyThreshold * (1 + (EnergyComponent.grow 0).scale⁻¹ +
      (EnergyComponent.holder 0).scale⁻¹)) + 5 / 3 * energyThreshold := by
    have h1 := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have h2 := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
    positivity
  have hψ₁ : IsHalfPlaneStream (S.remainder t).omega (GreenFunction.quadrantPotential F) :=
    (isHalfPlaneStream_quadrantPotential_of_mul hM hFc hFo hw).congr_vorticity
      fun x hx ↦ by
        rw [upperHalfPlane_eq_setOf] at hx
        exact (hFe x (le_of_lt hx)).symm
  refine ⟨hodd, ⟨_, hψ₁⟩, _, (hψ₁.add (h.split.modeStream t ht)).congr_vorticity fun x _ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.sub_apply, PerturbationState.sub_omega]
  ring

/-- The energy at a time of the inner premise is at most `E_*`. -/
theorem IsInnerPremise.energy_le {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hp : S.IsInnerPremise P B χ ν t) :
    modifiedEnergy₄ ν (S.remainder t) (S.perturbation P χ ν t) ≤
      ENNReal.ofReal energyThreshold :=
  ((le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.1, le_rfl⟩).trans
    hp.1.le)

/-- **The scale on the active disc**: on the horizon of a supported history with `4 L < ν`, the
active radius `2 S(t) + 2 L + 1` is at most `3 (1 + S(t))`, so `C_l(t)` times it is below
`3/4096`. -/
theorem IsSupportedHistory.scale_mul_activeRadius_lt {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hνL : 4 * B.spaceTime.support < ν) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) :
    0 < S.scale t ∧ S.scale t * S.activeRadius B t < 3 / 4096 := by
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := h.admissible
  have hc := hA.solution.scale_pos t (Icc_subset_lifeSpan hT₀ ht)
  have hsmall : S.scale t * (1 + S.support t) < 1 / 4 ^ 6 :=
    (h.support t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hνS : ν ≤ S.support t := h.support_ge.trans (S.support_zero_le t)
  have hL : max B.spaceTime.support 0 ≤ S.support t / 4 := max_le (by linarith) (by linarith)
  have hRup : S.activeRadius B t ≤ 3 * (1 + S.support t) := by
    simp only [SplitHistory.activeRadius]
    linarith
  refine ⟨hc, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hRup hc.le
  norm_num at hsmall
  nlinarith

/-- **The comparison points of the active disc**: at a time of `[0, T₀]` with finite `E_{4,m}`,
every point of the open quadrant within the active radius is a comparison point for every
half-plane stream `ψ` of `ω`. -/
theorem IsSupportedHistory.isComparisonPoint_of_le_activeRadius {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B) (hν0 : 0 < ν)
    (hνL : 4 * B.spaceTime.support < ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hE : S.energy P χ ν t ≠ ⊤) {ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {y : ℝ^2} (hy : y ∈ quadrant)
    (hyR : ‖y‖ ≤ S.activeRadius B t) : S.IsComparisonPoint P D χ ν ψ t y := by
  obtain ⟨hc, hcR⟩ := h.scale_mul_activeRadius_lt hνL ht
  refine h.isComparisonPoint hP C hν0 ht hE hψ hy.2 (ne_of_lt ?_)
  have h1 : y 1 ≤ ‖y‖ := (le_abs_self _).trans
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1)
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans hyR) hc.le]

/-- **The transport field against the Boussinesq transport** at a comparison point:
`(c_l x + u_tot) - (c̄_l x + ū^N) - u_2D(ω + ε̄) = Δv`, the velocity difference. -/
theorem IsComparisonPoint.transportField_sub_eq (hP : P.Spec) {ψ : ℝ^2 → ℝ} {t : ℝ} {x : ℝ^2}
    (h : S.IsComparisonPoint P D χ ν ψ t x) :
    transportField S.sol S.scale S.cl t x - P.numericalTransport x - P.modifiedVelocityField ψ x =
      S.velocityDifference P ψ t x := by
  obtain ⟨h0, h1⟩ := h.transportField_apply hP
  ext l
  fin_cases l
  · simp only [Fin.zero_eta, PiLp.sub_apply, h0, FrozenProfile.modifiedVelocityField]
    simp
    ring
  · simp only [Fin.mk_one, PiLp.sub_apply, h1, FrozenProfile.modifiedVelocityField]
    simp
    ring

/-- **The two-point velocity difference on the active disc**: for a cutoff `ζ` equal to `1` on
the ball of radius `1/1024`, at the points of the open quadrant within the active radius, at a
time with finite `E_{4,m}`, `U^E - U^B = holderVelocity - u_2D(ω + ε̄)` is the velocity
difference `Δv` of the one-point comparisons, for every far field `w`. -/
theorem IsSupportedHistory.holderVelocity_sub_eq_velocityDifference {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B) (hν0 : 0 < ν)
    (hνL : 4 * B.spaceTime.support < ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hE : S.energy P χ ν t ≠ ⊤) {ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {ζ : ℝ^2 → ℝ} {r : ℝ}
    (hζ : PDE.Analysis.IsBallCutoff ζ (1 / 1024) r) (w : ℝ^2 → ℝ^2) {y : ℝ^2}
    (hy : y ∈ quadrant) (hyR : ‖y‖ ≤ S.activeRadius B t) :
    S.holderVelocity P ζ w t y - P.modifiedVelocityField ψ y = S.velocityDifference P ψ t y := by
  obtain ⟨hc, hcR⟩ := h.scale_mul_activeRadius_lt hνL ht
  have hy' : ‖S.scale t • y‖ ≤ 1 / 1024 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    nlinarith [mul_le_mul_of_nonneg_left hyR hc.le]
  rw [SplitHistory.holderVelocity, cutoffField_eq (hζ.eq_one _ hy'),
    ← (h.isComparisonPoint_of_le_activeRadius hP C hν0 hνL ht hE hψ hy hyR).transportField_sub_eq
      hP]

/-- The modified bad term depends on the stream of `ω₁` only on the closed upper half-plane. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.modifiedBadTerm_component_congr
    (P : FrozenProfile) (A : VelocityApproximation) (W₁ : PerturbationState) {ψ₁ ψ₁' : ℝ^2 → ℝ}
    (h : EqOn ψ₁ ψ₁' {y | 0 ≤ y 1}) {x : ℝ^2} (hx : 0 ≤ x 1) (j : Fin 3) :
    (P.modifiedBadTerm A W₁ ψ₁).component j x = (P.modifiedBadTerm A W₁ ψ₁').component j x := by
  have hv : ∀ k, strainFreeVelocity ψ₁ k x = strainFreeVelocity ψ₁' k x := fun k ↦
    strainFreeVelocity_congr h k hx
  fin_cases j <;>
    simp [FrozenProfile.modifiedBadTerm, FrozenProfile.modifiedRemainder,
      VelocityApproximation.remainder, velocityTerm, transportTerm, hv,
      PerturbationState.component]

/-- **The Euler right side against the Boussinesq right side** at a comparison point, Part I,
Sections 6.4.4-6.4.9: for every half-plane stream `ψ₁` of `ω₁`,
`R^E_j - R^B_j = Comp_j`, the component of the comparison forcing of the one-point estimates. The
modified system (5.104) writes the Boussinesq right side of `T^E` as the Boussinesq transport
and damping of `W₁` plus `B_mod + Ñ(W) + F̄_loc - R_loc` (the near-origin defect vanishes), and
`Ñ(W₁ + Ŵ₂) = -U·∇W₁ + N_{W₁} + N_{Ŵ₂}` since the jets of `W` are those of `Ŵ₂`; the transport
`U·∇W₁` of `T^E` cancels, and the bad term depends on the stream of `ω₁` only on the closed upper
half-plane. -/
theorem IsComparisonPoint.holderTendency_sub_planarTendency (hP : P.Spec) {ψ : ℝ^2 → ℝ}
    {t : ℝ} {x : ℝ^2} (h : S.IsComparisonPoint P D χ ν ψ t x) {ψ₁ : ℝ^2 → ℝ}
    (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁) (j : Fin 3) :
    S.holderTendency P D χ ν j x t - S.planarTendency P D χ ν ψ₁ ψ j x t =
      (S.comparisonForcing P D χ ν ψ t).component j x := by
  have hx0 : 0 ≤ x 1 := le_of_lt h.mem
  -- the Euler right side: Boussinesq right side, transport of `W₁` and comparison forcing
  have hT := h.remainderTendency_component hP j
  -- the modified system (5.104) at the Euler state
  have hms := hP.modifiedSystem_eq D.approx (S.remainder t) (S.finiteRankPart P D χ ν t)
    (residualOperator P D (S.coefficient P D χ ν) t) (fun y ↦ ψ y - S.modeStream t y) ψ
    h.remainderStrain hP.streamStrain_poissonErrorRemainderStream h.mem h.differentiable₁
    h.differentiable₂ j
  -- the near-origin defect vanishes, and the jets of `W` are those of `Ŵ₂`
  have hκ : P.jetDefect D.approx (S.remainder t + S.finiteRankPart P D χ ν t)
      (S.finiteRankPart P D χ ν t) ψ j = 0 := by
    rw [← h.split]; exact congrFun h.jetDefect j
  have hjet : (S.remainder t + S.finiteRankPart P D χ ν t).originJet j =
      (S.finiteRankPart P D χ ν t).originJet j := by
    rw [← h.split]; exact congrFun h.originJet j
  -- the bad term reads the stream of `ω₁` only on the closed upper half-plane
  have hbad := P.modifiedBadTerm_component_congr D.approx (S.remainder t)
    (hψ₁.eqOn h.remainderStream) hx0 j
  -- `B_op(U, ·)` is additive in the state, which splits `Ñ(W₁ + Ŵ₂)`
  have hvt := velocityTerm_add_right (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (S.remainder t)
    (S.finiteRankPart P D χ ν t) hx0 (fun i ↦ (h.differentiable₁ i).differentiableWithinAt)
    (fun i ↦ (h.differentiable₂ i).differentiableWithinAt) j
  have hv₁ := velocityTerm_component (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (S.remainder t) j x
  have hN : (P.modifiedNonlinearTerm (S.remainder t + S.finiteRankPart P D χ ν t) ψ).component j x =
      (velocityTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ)
          (S.remainder t + S.finiteRankPart P D χ ν t)).component j x -
        P.modifiedStrain ψ * (S.remainder t + S.finiteRankPart P D χ ν t).originJet j *
          (nonlinearRange j).component j x := by
    rw [FrozenProfile.modifiedNonlinearTerm, PerturbationState.sub_component, Pi.sub_apply,
      sum_smul_nonlinearRange_component
        (fun k ↦ P.modifiedStrain ψ * (S.remainder t + S.finiteRankPart P D χ ν t).originJet k)]
  have hJ : (jetCorrectedVelocityTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ)
        (S.finiteRankPart P D χ ν t)).component j x =
      (velocityTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ)
          (S.finiteRankPart P D χ ν t)).component j x -
        P.modifiedStrain ψ * (S.finiteRankPart P D χ ν t).originJet j *
          (nonlinearRange j).component j x := by
    rw [jetCorrectedVelocityTerm, PerturbationState.sub_component, Pi.sub_apply,
      sum_smul_nonlinearRange_component
        (fun k ↦ P.modifiedStrain ψ * (S.finiteRankPart P D χ ν t).originJet k)]
  have hG : (P.modifiedBadTerm D.approx (S.remainder t) (fun y ↦ ψ y - S.modeStream t y) +
        P.modifiedNonlinearTerm (S.remainder t + S.finiteRankPart P D χ ν t) ψ +
        P.localResidual D.approx -
        P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
          (S.finiteRankPart P D χ ν t)).component j x =
      (P.modifiedBadTerm D.approx (S.remainder t) (fun y ↦ ψ y - S.modeStream t y)).component j x +
        (P.modifiedNonlinearTerm (S.remainder t + S.finiteRankPart P D χ ν t) ψ).component j x +
        (P.localResidual D.approx).component j x -
        (P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
          (S.finiteRankPart P D χ ν t)).component j x := by
    simp only [PerturbationState.add_component, PerturbationState.sub_component, Pi.add_apply,
      Pi.sub_apply]
  rw [hG, hκ, zero_mul, add_zero, hN, hvt, hjet] at hms
  rw [holderTendency, planarTendency, hT, hms, hJ, hv₁, hbad]
  ring

/-- **The comparison of the Euler and the Boussinesq two-point forcings** at a pair of the open
quadrant at a time of the inner premise: for any bad-term stream `ψ₀` of the Euler forcing and
half-plane streams `ψ₁`, `ψ`, bounds `N₁` of the transport of the weight by `ΔU = U^E - U^B` and
`N₃` of the Hölder difference of `(R^E - R^B) ψⱼ` give
`μ_{h,j} |F^E| ≤ μ_{h,j} |F^B| + N₁ + κ(h, δ(ΔU)) E_* + N₃`. -/
theorem holderScale_mul_abs_twoPointForcing_le {ζ : ℝ^2 → ℝ} {w : ℝ^2 → ℝ^2}
    {ψ₀ : ℝ → ℝ^2 → ℝ} {ψ₁ ψ : ℝ^2 → ℝ} {j : Fin 3} {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hp : S.IsInnerPremise P B χ ν t) {q : ℝ^2 × ℝ^2} (hq : q ∈ (EnergyComponent.holder j).domain)
    {N₁ N₃ : ℝ}
    (h₁ : (holderScale j : ℝ) *
      |(holderWeightTransport j (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.1 *
            ((S.remainder t).component j q.1 * holderWeight j q.1) -
          holderWeightTransport j (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.2 *
            ((S.remainder t).component j q.2 * holderWeight j q.2)) *
        holderGap j (q.1 - q.2)| ≤ N₁)
    (h₃ : (holderScale j : ℝ) * holderGap j (q.1 - q.2) *
      |(S.holderTendency P D χ ν j q.1 t - S.planarTendency P D χ ν ψ₁ ψ j q.1 t) *
          holderWeight j q.1 -
        (S.holderTendency P D χ ν j q.2 t - S.planarTendency P D χ ν ψ₁ ψ j q.2 t) *
          holderWeight j q.2| ≤ N₃) :
    (holderScale j : ℝ) * |S.twoPointForcing P D B χ ν ζ w ψ₀ j q t| ≤
      (holderScale j : ℝ) * |S.planarForcing P D B χ ν ψ₁ ψ j q t| + N₁ +
        holderGapRateModulus j (q.1 - q.2)
            ((S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.1 -
              (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.2) *
          energyThreshold + N₃ := by
  rw [twoPointForcing_congr_stream (S := S) ζ w ψ₀ (fun _ ↦ ψ₁) j q t]
  exact P.holderScale_mul_abs_holderForcing_le_add (by norm_num [energyThreshold])
    ((holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν _ _ j).trans (hp.energy_le ht))
    hq.1 hq.2.1 h₁ h₃

/-- **The transport term on a pair with a point beyond `2 S(t)`** reduces to the other point: if
`|Uₗ(x)| ≤ ε xₗ` at `x`, then `μ_{h,j} |δ(T_U J) gⱼ| ≤ Kⱼ ε E_*`. The component `J = W₁ⱼ ψⱼ`
vanishes at `z`, so `δ(T_U J) gⱼ = T_U(x) J(x) gⱼ`, and `μ_{h,j} |J(x)| gⱼ ≤ E_*` by the Hölder
seminorm of `E_{4,m}`. -/
theorem IsSupportedHistory.holderScale_mul_abs_transport_le_of_exterior {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) (hp : S.IsInnerPremise P B χ ν t) (j : Fin 3)
    {U : ℝ^2 → ℝ^2} {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hzS : 2 * S.support t < ‖z‖) {ε : ℝ} (h0 : |U x 0| ≤ ε * x 0) (h1 : |U x 1| ≤ ε * x 1) :
    (holderScale j : ℝ) *
      |(holderWeightTransport j U x * ((S.remainder t).component j x * holderWeight j x) -
          holderWeightTransport j U z * ((S.remainder t).component j z * holderWeight j z)) *
        holderGap j (x - z)| ≤ holderWeightExponentBound j * ε * energyThreshold := by
  have hz0 := h.remainder_eq_zero hb hν hν0 ht hz.2 hzS j
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hμ : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hg := holderGap_nonneg j (x - z)
  have hT := abs_holderWeightTransport_le j hx h0 h1
  have hJ := holderScale_mul_abs_sub_le hE0 j
    ((holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν _ _ j).trans (hp.energy_le ht)) hx hz
  rw [hz0, zero_mul, sub_zero] at hJ
  rw [hz0, zero_mul, mul_zero, sub_zero, abs_mul, abs_mul, abs_of_nonneg hg]
  calc (holderScale j : ℝ) * (|holderWeightTransport j U x| *
        |(S.remainder t).component j x * holderWeight j x| * holderGap j (x - z))
      = |holderWeightTransport j U x| * ((holderScale j : ℝ) *
          (|(S.remainder t).component j x * holderWeight j x| * holderGap j (x - z))) := by ring
    _ ≤ holderWeightExponentBound j * ε * energyThreshold :=
        mul_le_mul hT hJ (mul_nonneg hμ (mul_nonneg (abs_nonneg _) hg)) ((abs_nonneg _).trans hT)

/-- **The tendency term on a pair with a point beyond `2 S(t)`** at distance at least `1`: the
Euler forcing `R^E` vanishes at `z`, so `δ((R^E - R^B) ψⱼ) gⱼ` is bounded by the one-point sizes
of `(R^E - R^B) ψⱼ` at `x` and of `R^B ψⱼ` at `z`, with `gⱼ ≤ Gⱼ = gⱼ(0, 1)` at distance `≥ 1`. -/
theorem IsSupportedHistory.holderScale_mul_holderGap_mul_abs_tendency_le_of_exterior {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) (ψ₁ ψ : ℝ^2 → ℝ) (j : Fin 3) {x z : ℝ^2}
    (hz : z ∈ quadrant) (hzS : 2 * S.support t < ‖z‖) (hxz : 1 ≤ ‖x - z‖) {A A' : ℝ}
    (hA : (holderScale j : ℝ) *
      |(S.holderTendency P D χ ν j x t - S.planarTendency P D χ ν ψ₁ ψ j x t) * holderWeight j x| ≤
        A)
    (hA' : (holderScale j : ℝ) * |S.planarTendency P D χ ν ψ₁ ψ j z t * holderWeight j z| ≤ A') :
    (holderScale j : ℝ) * holderGap j (x - z) *
      |(S.holderTendency P D χ ν j x t - S.planarTendency P D χ ν ψ₁ ψ j x t) *
          holderWeight j x -
        (S.holderTendency P D χ ν j z t - S.planarTendency P D χ ν ψ₁ ψ j z t) *
          holderWeight j z| ≤ holderGapBound j * (A + A') := by
  have hR : S.holderTendency P D χ ν j z t = 0 := by
    rw [holderTendency, h.remainderTendency_eq_zero hb hν hν0 ht hz.2 hzS j,
      h.remainder_eq_zero hb hν hν0 ht hz.2 hzS j]
    ring
  have hμ : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hg := holderGap_nonneg j (x - z)
  have hgG : holderGap j (x - z) ≤ holderGapBound j := by
    have h1 : 1 ≤ √‖x - z‖ := Real.one_le_sqrt.mpr hxz
    have h2 := holderGap_mul_sqrt_norm_le j (x - z)
    nlinarith
  rw [hR]
  set X := (S.holderTendency P D χ ν j x t - S.planarTendency P D χ ν ψ₁ ψ j x t) *
    holderWeight j x
  set Y := S.planarTendency P D χ ν ψ₁ ψ j z t * holderWeight j z
  have hXY : |X - (0 - S.planarTendency P D χ ν ψ₁ ψ j z t) * holderWeight j z| ≤ |X| + |Y| := by
    rw [show X - (0 - S.planarTendency P D χ ν ψ₁ ψ j z t) * holderWeight j z = X + Y by
      simp only [Y]; ring]
    exact abs_add_le _ _
  have hAA : 0 ≤ A + A' := add_nonneg ((mul_nonneg hμ (abs_nonneg _)).trans hA)
    ((mul_nonneg hμ (abs_nonneg _)).trans hA')
  calc (holderScale j : ℝ) * holderGap j (x - z) *
        |X - (0 - S.planarTendency P D χ ν ψ₁ ψ j z t) * holderWeight j z|
      = holderGap j (x - z) * ((holderScale j : ℝ) *
          |X - (0 - S.planarTendency P D χ ν ψ₁ ψ j z t) * holderWeight j z|) := by ring
    _ ≤ holderGap j (x - z) * ((holderScale j : ℝ) * (|X| + |Y|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXY hμ) hg
    _ = holderGap j (x - z) * ((holderScale j : ℝ) * |X| + (holderScale j : ℝ) * |Y|) := by
        ring
    _ ≤ holderGap j (x - z) * (A + A') := mul_le_mul_of_nonneg_left (add_le_add hA hA') hg
    _ ≤ holderGapBound j * (A + A') := mul_le_mul_of_nonneg_right hgG hAA

end SplitHistory

/-- Cylinder comparison inputs shared by the signed and absolute two-point estimates.
The mixed-pair tendency needs the exterior one-point tail, but neither absolute planar
two-point forcing row is a field. -/
structure TwoPointDiscrepancies (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
    (χ : ℝ → ℝ) (ν₂ : ℝ) (ζ : ℝ^2 → ℝ) (w : ℝ^2 → ℝ^2) (K ν₁ γ : ℝ) : Prop where
  /-- The change of the gap rate by the velocity difference on the pairs of the active disc. -/
  gapRate : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
      ∀ q ∈ (EnergyComponent.holder j).domain,
        (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
        ‖q.1‖ ≤ S.activeRadius B t → ‖q.2‖ ≤ S.activeRadius B t →
        holderGapRateModulus j (q.1 - q.2)
            (S.velocityDifference P ψ t q.1 - S.velocityDifference P ψ t q.2) ≤
          K * (δ + ν ^ (-γ))
  /-- The change of the gap rate by `U^E - U^B` on the pairs leaving the active disc, where the
  cut-off field of the characteristics and its far field `w` enter: for a cutoff equal to `1` on
  the ball of radius `1/1024` and `0` beyond `r ≤ 1/512`, and the far field `w = c̄_l x` on the
  open quadrant. -/
  gapRateMixed : ∀ r, PDE.Analysis.IsBallCutoff ζ (1 / 1024) r → r ≤ 1 / 512 →
    (∀ y ∈ quadrant, w y = P.spatialRate • y) →
    ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
      ∀ q ∈ (EnergyComponent.holder j).domain,
        (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
        (S.activeRadius B t < ‖q.1‖ ∨ S.activeRadius B t < ‖q.2‖) →
        holderGapRateModulus j (q.1 - q.2)
            ((S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.1 -
              (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.2) ≤ K * (δ + ν ^ (-γ))
  /-- The transport of the weight by the velocity difference on the pairs of the active disc. -/
  transport : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
      ∀ q ∈ (EnergyComponent.holder j).domain,
        (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
        ‖q.1‖ ≤ S.activeRadius B t → ‖q.2‖ ≤ S.activeRadius B t →
        (holderScale j : ℝ) *
          |(holderWeightTransport j (S.velocityDifference P ψ t) q.1 *
                ((S.remainder t).component j q.1 * holderWeight j q.1) -
              holderWeightTransport j (S.velocityDifference P ψ t) q.2 *
                ((S.remainder t).component j q.2 * holderWeight j q.2)) *
            holderGap j (q.1 - q.2)| ≤ K * (δ + ν ^ (-γ))
  /-- The Hölder difference of the comparison forcing on the pairs of the active disc. -/
  tendency : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
      ∀ q ∈ (EnergyComponent.holder j).domain,
        (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
        ‖q.1‖ ≤ S.activeRadius B t → ‖q.2‖ ≤ S.activeRadius B t →
        (holderScale j : ℝ) * holderGap j (q.1 - q.2) *
          |(S.comparisonForcing P D χ ν ψ t).component j q.1 * holderWeight j q.1 -
            (S.comparisonForcing P D χ ν ψ t).component j q.2 * holderWeight j q.2| ≤
          K * (δ + ν ^ (-γ))
  /-- The one-point comparison of the transport fields within `2 S(t)`. -/
  velocity : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
      ∀ y ∈ quadrant, ‖y‖ ≤ 2 * S.support t →
        |S.velocityDifference P ψ t y 0| ≤ K * (δ + ν ^ (-γ)) * y 0 ∧
          |S.velocityDifference P ψ t y 1| ≤ K * (δ + ν ^ (-γ)) * y 1
  /-- The one-point bound of the comparison forcing within `2 S(t)`. -/
  tendencyPoint : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
      ∀ y ∈ quadrant, ‖y‖ ≤ 2 * S.support t →
        (holderScale j : ℝ) *
          |(S.comparisonForcing P D χ ν ψ t).component j y * holderWeight j y| ≤
          K * (δ + ν ^ (-γ))
  /-- The Boussinesq right side beyond the active disc. -/
  planarTail : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ₁ ψ,
      IsHalfPlaneStream (S.remainder t).omega ψ₁ →
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
      ∀ y ∈ quadrant, S.activeRadius B t < ‖y‖ →
        (holderScale j : ℝ) * |S.planarTendency P D χ ν ψ₁ ψ j y t * holderWeight j y| ≤
          K * (δ + ν ^ (-γ))

/-- **The inputs of the two-point bounds**, with the constant `K` and the thresholds `ν₁`, `γ`
chosen before `ν`: for every `ν ≥ ν₁`, every `δ ≤ ν₁⁻¹`, every bootstrap history `S` and every
time `t` of the premise of `BootstrapEstimates.inner` (`SplitHistory.IsBootstrapTime`), with
`σ = δ + ν^{-γ}` and any half-plane streams `ψ₁` of `ω₁` and `ψ` of `ω` (they exist,
`SplitHistory.IsSupportedHistory.exists_isHalfPlaneStream`), on the pairs with a point within
`2 S(t)`:

* `planar`: on the pairs controlled by the modified energy (the vorticity component at every pair,
  every component inside `|x| < ν/2`) the Boussinesq forcing at the Euler state is within the
  Boussinesq budget up to `K σ`. The Euler coefficients obey the bounds of the modes only up to
  `O(δ)`, so the nonlinear tables dominate the pieces of the Boussinesq nonlinear forcing at the
  Euler state (`NonlinearHolderBudget.Dominates`) only after a relaxation by a factor `1 + O(δ)`
  (`SplitHistory.IsBootstrapTime.holderScale_mul_abs_planarForcing_le_relax`), and the
  relaxation is paid by the error `K σ`;
* `far`: for `η₁` and `ξ₁` on the pairs reaching `|x| ≥ ν/2`, the Boussinesq forcing at the Euler
  state is within the Boussinesq budget up to `K σ`, Part I, Section 6.4.8;
* on the pairs inside the active disc `|x|, |z| ≤ 2 S(t) + 2 L + 1` (`SplitHistory.activeRadius`),
  where `U^E - U^B` is the velocity difference `Δv` of the one-point comparisons
  (`SplitHistory.IsSupportedHistory.holderVelocity_sub_eq_velocityDifference`) and `R^E - R^B` is
  the comparison forcing (`SplitHistory.IsComparisonPoint.holderTendency_sub_planarTendency`):
  `gapRate`, `transport` and `tendency`, the change of the gap rate by `Δv`, the transport of the
  weight by `Δv` and the Hölder difference of `Comp_j ψⱼ`, at most `K σ`, Part I, Section 6.4.9;
* for the other pairs, whose second point lies beyond the active disc: `gapRateMixed`, the change
  of the gap rate by `U^E - U^B`, for a cutoff `ζ` vanishing beyond `1/512` and the far field
  `w = c̄_l x` of the cut-off characteristics (for a dilation `λ x` with `λ ≠ c̄_l` the modulus
  tends to `|λ - c̄_l|/2` on distant pairs, so some restriction on `w` is needed); `velocity`, the
  one-point comparison `|Δvₗ(y)| ≤ K σ yₗ` at `|y| ≤ 2 S(t)`; `tendencyPoint`, the one-point bound
  `μ_{h,j} |Comp_j ψⱼ| ≤ K σ` at `|y| ≤ 2 S(t)`; and `planarTail`, the Boussinesq right side
  beyond the active disc, `μ_{h,j} |R^B ψⱼ| ≤ K σ` (there `R^E = 0`). The transport and the
  tendency differences of these pairs are then bounded
  (`SplitHistory.IsSupportedHistory.holderScale_mul_abs_transport_le_of_exterior`,
  `SplitHistory.IsSupportedHistory.holderScale_mul_holderGap_mul_abs_tendency_le_of_exterior`). -/
structure TwoPointComparisons (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
    (χ : ℝ → ℝ) (ν₂ : ℝ) (ζ : ℝ^2 → ℝ) (w : ℝ^2 → ℝ^2) (K ν₁ γ : ℝ) : Prop where
  /-- The cylinder discrepancy estimates on the same split history. -/
  toTwoPointDiscrepancies : TwoPointDiscrepancies P D B χ ν₂ ζ w K ν₁ γ
  /-- The Boussinesq estimate (D.16) at the Euler state up to `K σ` on the pairs controlled by the
  modified energy: the vorticity component at every pair, every component inside `|x| < ν/2`. -/
  planar : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ₁ ψ,
      IsHalfPlaneStream (S.remainder t).omega ψ₁ →
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
      ∀ q ∈ (EnergyComponent.holder j).domain,
        (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
        (j = 0 ∨ ‖q.1‖ < ν / 2 ∧ ‖q.2‖ < ν / 2) →
        (holderScale j : ℝ) * |S.planarForcing P D B χ ν ψ₁ ψ j q t| ≤
          B.stability.holderBudget j q.1 q.2 + K * (δ + ν ^ (-γ))
  /-- The Boussinesq estimate at the Euler state for `η₁`, `ξ₁` on the pairs reaching
  `|x| ≥ ν/2`. -/
  far : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ₁ ψ,
      IsHalfPlaneStream (S.remainder t).omega ψ₁ →
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j, j ≠ 0 →
      ∀ q ∈ (EnergyComponent.holder j).domain,
        (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
        ν / 2 ≤ max ‖q.1‖ ‖q.2‖ →
        (holderScale j : ℝ) * |S.planarForcing P D B χ ν ψ₁ ψ j q t| ≤
          B.stability.holderBudget j q.1 q.2 + K * (δ + ν ^ (-γ))

/-- The constant of the two-point bounds from the constant `K` of the inputs. -/
def twoPointConstant (K : ℝ) : ℝ :=
  (3 + 4 * energyThreshold + 2 * ∑ k, holderGapBound k) * K

/-- The transport, tendency and gap-rate discrepancies on a cylinder pair meeting the doubled
support. Compare both endpoints on the active disc; on a mixed pair use the one-point estimates
and the exterior gap bound. This uses the exterior tendency tail, but neither aggregate row
(`planar` or `far`). -/
theorem TwoPointDiscrepancies.discrepancies {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {χ : ℝ → ℝ} {ν₂ : ℝ} {ζ : ℝ^2 → ℝ} {w : ℝ^2 → ℝ^2} {K ν₁ γ : ℝ}
    (hP : P.Spec) (C : Certificates P D B) (hT : TwoPointDiscrepancies P D B χ ν₂ ζ w K ν₁ γ)
    (hK : 0 ≤ K) (hν₁ : 0 < ν₁) (hν₁L : 4 * B.spaceTime.support < ν₁) {r : ℝ}
    (hζ : PDE.Analysis.IsBallCutoff ζ (1 / 1024) r) (hr : r ≤ 1 / 512)
    (hw : ∀ y ∈ quadrant, w y = P.spatialRate • y)
    {ν δ t : ℝ} (hν : ν₁ ≤ ν) (hδ : δ ≤ ν₁⁻¹) {S : SplitHistory}
    (hbt : S.IsBootstrapTime P D χ ν B ν₂ δ t) {ψ₁ ψ : ℝ^2 → ℝ}
    (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {j : Fin 3} {q : ℝ^2 × ℝ^2}
    (hq : q ∈ (EnergyComponent.holder j).domain)
    (hS : ‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) :
    let σ := δ + ν ^ (-γ)
    ((holderScale j : ℝ) *
          |(holderWeightTransport j (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.1 *
                ((S.remainder t).component j q.1 * holderWeight j q.1) -
              holderWeightTransport j (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ)
                  q.2 * ((S.remainder t).component j q.2 * holderWeight j q.2)) *
            holderGap j (q.1 - q.2)| ≤ K * σ + 5 / 2 * (K * σ) * energyThreshold ∧
        (holderScale j : ℝ) * holderGap j (q.1 - q.2) *
          |(S.holderTendency P D χ ν j q.1 t - S.planarTendency P D χ ν ψ₁ ψ j q.1 t) *
              holderWeight j q.1 -
            (S.holderTendency P D χ ν j q.2 t - S.planarTendency P D χ ν ψ₁ ψ j q.2 t) *
              holderWeight j q.2| ≤ K * σ + holderGapBound j * (K * σ + K * σ)) ∧
      holderGapRateModulus j (q.1 - q.2)
        ((S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.1 -
          (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.2) ≤ K * σ := by
  let hs := hbt.history.toIsSupportedHistory
  have ht := hbt.mem
  have hp : S.IsInnerPremise P B χ ν t := ⟨hbt.energy_lt, hbt.nonlinear_lt⟩
  have hν0 : 0 < ν := hν₁.trans_le hν
  have hνL : 4 * B.spaceTime.support < ν := hν₁L.trans_le hν
  set σ := δ + ν ^ (-γ) with hσdef
  have hσ : 0 ≤ σ := add_nonneg hs.delta_pos.le (Real.rpow_nonneg hν0.le _)
  have hKσ : 0 ≤ K * σ := mul_nonneg hK hσ
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hG : ∀ k, 0 ≤ holderGapBound k := fun k ↦ holderGap_nonneg k _
  have hKj : holderWeightExponentBound j ≤ 5 / 2 := by
    fin_cases j <;> norm_num [holderWeightExponentBound]
  have hEf : S.energy P χ ν t ≠ ⊤ := ((hp.energy_le ht).trans_lt ENNReal.ofReal_lt_top).ne
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hRact : 2 * S.support t + 1 ≤ S.activeRadius B t := by
    have := le_max_right B.spaceTime.support 0
    simp only [SplitHistory.activeRadius]
    linarith
  -- the velocity and the right side on the active disc
  have hcore : ∀ y ∈ quadrant, ‖y‖ ≤ S.activeRadius B t →
      (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) y =
        S.velocityDifference P ψ t y := fun y hy hyR ↦
    hs.holderVelocity_sub_eq_velocityDifference hP C hν0 hνL ht hEf hψ hζ w hy hyR
  have hcomp : ∀ y ∈ quadrant, ‖y‖ ≤ S.activeRadius B t →
      S.holderTendency P D χ ν j y t - S.planarTendency P D χ ν ψ₁ ψ j y t =
        (S.comparisonForcing P D χ ν ψ t).component j y := fun y hy hyR ↦
    (hs.isComparisonPoint_of_le_activeRadius hP C hν0 hνL ht hEf hψ hy
      hyR).holderTendency_sub_planarTendency hP hψ₁ j
  -- the mixed pairs
  have hmixed : ∀ {a c : ℝ^2}, a ∈ quadrant → c ∈ quadrant → ‖a‖ ≤ 2 * S.support t →
      S.activeRadius B t < ‖c‖ →
      (holderScale j : ℝ) *
          |(holderWeightTransport j (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) a *
                ((S.remainder t).component j a * holderWeight j a) -
              holderWeightTransport j (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ)
                  c * ((S.remainder t).component j c * holderWeight j c)) *
            holderGap j (a - c)| ≤ 5 / 2 * (K * σ) * energyThreshold ∧
        (holderScale j : ℝ) * holderGap j (a - c) *
          |(S.holderTendency P D χ ν j a t - S.planarTendency P D χ ν ψ₁ ψ j a t) *
              holderWeight j a -
            (S.holderTendency P D χ ν j c t - S.planarTendency P D χ ν ψ₁ ψ j c t) *
              holderWeight j c| ≤ holderGapBound j * (K * σ + K * σ) := by
    intro a c ha hc' haS hcR
    have hcS : 2 * S.support t < ‖c‖ := by linarith
    have hac : 1 ≤ ‖a - c‖ := by
      have h1 := norm_sub_norm_le c a
      rw [norm_sub_rev] at h1
      linarith
    have haR : ‖a‖ ≤ S.activeRadius B t := haS.trans (by linarith)
    have hvel := hT.velocity ν hν δ hδ S t hbt ψ hψ a ha haS
    have he := hcore a ha haR
    refine ⟨?_, ?_⟩
    · have h0 : |(S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) a 0| ≤
          K * σ * a 0 := by rw [he]; exact hvel.1
      have h1 : |(S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) a 1| ≤
          K * σ * a 1 := by rw [he]; exact hvel.2
      refine (hs.holderScale_mul_abs_transport_le_of_exterior C.spaceTime hνL hν0 ht hp j ha
        hc' hcS h0 h1).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKj hKσ) hE0
    · have hpt := hT.tendencyPoint ν hν δ hδ S t hbt ψ hψ j a ha haS
      rw [← hcomp a ha haR] at hpt
      exact hs.holderScale_mul_holderGap_mul_abs_tendency_le_of_exterior C.spaceTime hνL hν0
        ht ψ₁ ψ j hc' hcS hac hpt
        (hT.planarTail ν hν δ hδ S t hbt ψ₁ ψ hψ₁ hψ j c hc' hcR)
  -- the transport and the tendency bounds on the pair
  have hN : (holderScale j : ℝ) *
        |(holderWeightTransport j (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.1 *
              ((S.remainder t).component j q.1 * holderWeight j q.1) -
            holderWeightTransport j (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ)
                q.2 * ((S.remainder t).component j q.2 * holderWeight j q.2)) *
          holderGap j (q.1 - q.2)| ≤ K * σ + 5 / 2 * (K * σ) * energyThreshold ∧
      (holderScale j : ℝ) * holderGap j (q.1 - q.2) *
        |(S.holderTendency P D χ ν j q.1 t - S.planarTendency P D χ ν ψ₁ ψ j q.1 t) *
            holderWeight j q.1 -
          (S.holderTendency P D χ ν j q.2 t - S.planarTendency P D χ ν ψ₁ ψ j q.2 t) *
            holderWeight j q.2| ≤ K * σ + holderGapBound j * (K * σ + K * σ) := by
    have h5 : 0 ≤ 5 / 2 * (K * σ) * energyThreshold :=
      mul_nonneg (mul_nonneg (by norm_num) hKσ) hE0
    have h6 : 0 ≤ holderGapBound j * (K * σ + K * σ) := mul_nonneg (hG j) (add_nonneg hKσ hKσ)
    by_cases hact : ‖q.1‖ ≤ S.activeRadius B t ∧ ‖q.2‖ ≤ S.activeRadius B t
    · rw [holderWeightTransport_congr j (hcore q.1 hq.1 hact.1),
        holderWeightTransport_congr j (hcore q.2 hq.2.1 hact.2), hcomp q.1 hq.1 hact.1,
        hcomp q.2 hq.2.1 hact.2]
      exact ⟨(hT.transport ν hν δ hδ S t hbt ψ hψ j q hq hS hact.1 hact.2).trans
          (le_add_of_nonneg_right h5),
        (hT.tendency ν hν δ hδ S t hbt ψ hψ j q hq hS hact.1 hact.2).trans
          (le_add_of_nonneg_right h6)⟩
    · by_cases h1 : ‖q.1‖ ≤ 2 * S.support t
      · have h2 : S.activeRadius B t < ‖q.2‖ := by
          by_contra h2
          exact hact ⟨by linarith, not_lt.1 h2⟩
        obtain ⟨m1, m2⟩ := hmixed hq.1 hq.2.1 h1 h2
        exact ⟨m1.trans (le_add_of_nonneg_left hKσ), m2.trans (le_add_of_nonneg_left hKσ)⟩
      · have h1' : ‖q.2‖ ≤ 2 * S.support t := hS.resolve_left h1
        have h2 : S.activeRadius B t < ‖q.1‖ := by
          by_contra h2
          exact hact ⟨not_lt.1 h2, by linarith⟩
        obtain ⟨m1, m2⟩ := hmixed hq.2.1 hq.1 h1' h2
        rw [holderGap_sub_comm] at m1 m2
        rw [← abs_neg, ← neg_mul, neg_sub] at m1
        rw [abs_sub_comm] at m2
        exact ⟨m1.trans (le_add_of_nonneg_left hKσ), m2.trans (le_add_of_nonneg_left hKσ)⟩
  have hgap' : holderGapRateModulus j (q.1 - q.2)
      ((S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.1 -
        (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.2) ≤ K * σ := by
    by_cases hact : ‖q.1‖ ≤ S.activeRadius B t ∧ ‖q.2‖ ≤ S.activeRadius B t
    · rw [hcore q.1 hq.1 hact.1, hcore q.2 hq.2.1 hact.2]
      exact hT.gapRate ν hν δ hδ S t hbt ψ hψ j q hq hS hact.1 hact.2
    · rw [not_and_or, not_le, not_le] at hact
      exact hT.gapRateMixed r hζ hr hw ν hν δ hδ S t hbt ψ hψ j q hq hS hact
  exact ⟨hN, hgap'⟩

/-- **The two-point bounds of the inner estimate** on all pairs, from the bundle and the
inputs `TwoPointComparisons`: for every bootstrap history and every Hölder component, the Euler
two-point forcing (with any bad-term stream) is within the Boussinesq budget up to
`twoPointConstant K (δ + ν^{-γ})`. On the pairs beyond `2 S(t)` the forcing vanishes and the budget
is nonnegative; on the other pairs the forcing is the Boussinesq forcing at the Euler state plus the
three differences, `U^E - U^B` is the velocity difference and `R^E - R^B` the comparison forcing on
the active disc, and on the pairs leaving the active disc the transport and tendency differences
reduce to one-point quantities. This is the hypothesis `hholder` of
`innerEstimate_of_forcingBounds` for `γ = γ₀`, a cutoff `ζ` equal to `1` on the ball of radius
`1/1024` and `0` beyond `1/512`, and the far field `w = c̄_l x`. -/
theorem TwoPointComparisons.isTwoPointBound {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {χ : ℝ → ℝ} {ν₂ : ℝ} {ζ : ℝ^2 → ℝ} {w : ℝ^2 → ℝ^2} {K ν₁ γ : ℝ}
    (hP : P.Spec) (C : Certificates P D B) (hT : TwoPointComparisons P D B χ ν₂ ζ w K ν₁ γ)
    (hK : 0 ≤ K) (hν₁ : 0 < ν₁) (hν₁L : 4 * B.spaceTime.support < ν₁) {r : ℝ}
    (hζ : PDE.Analysis.IsBallCutoff ζ (1 / 1024) r) (hr : r ≤ 1 / 512)
    (hw : ∀ y ∈ quadrant, w y = P.spatialRate • y) (ψ₀ : ℝ → ℝ^2 → ℝ) :
    ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory), S.IsBootstrapHistory P D χ ν ν₂ δ →
      ∀ j, S.IsTwoPointBound P D B χ ν ζ w ψ₀ j (twoPointConstant K * (δ + ν ^ (-γ))) := by
  intro ν hν δ hδ S h j t ht hp q hq
  have hs := h.toIsSupportedHistory
  have hν0 : 0 < ν := hν₁.trans_le hν
  have hνL : 4 * B.spaceTime.support < ν := hν₁L.trans_le hν
  set σ := δ + ν ^ (-γ) with hσdef
  have hσ : 0 ≤ σ := add_nonneg hs.delta_pos.le (Real.rpow_nonneg hν0.le _)
  have hKσ : 0 ≤ K * σ := mul_nonneg hK hσ
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hG : ∀ k, 0 ≤ holderGapBound k := fun k ↦ holderGap_nonneg k _
  have hGj : holderGapBound j ≤ ∑ k, holderGapBound k :=
    Finset.single_le_sum (fun k _ ↦ hG k) (Finset.mem_univ j)
  have hbt : S.IsBootstrapTime P D χ ν B ν₂ δ t := ⟨h, ht, hp.1, hp.2⟩
  by_cases hS : ‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t
  · obtain ⟨-, ⟨ψ₁, hψ₁⟩, ⟨ψ, hψ⟩⟩ :=
      hs.exists_isHalfPlaneStream hP C hν0 ht (hp.energy_le ht)
    obtain ⟨hN, hgap'⟩ :=
      hT.toTwoPointDiscrepancies.discrepancies hP C hK hν₁ hν₁L hζ hr hw hν hδ hbt hψ₁ hψ hq hS
    have hcmp := S.holderScale_mul_abs_twoPointForcing_le (ζ := ζ) (w := w) (ψ₀ := ψ₀) ht hp hq
      hN.1 hN.2
    have hgap := mul_le_mul_of_nonneg_right hgap' hE0
    have hplanar : (holderScale j : ℝ) * |S.planarForcing P D B χ ν ψ₁ ψ j q t| ≤
        B.stability.holderBudget j q.1 q.2 + K * σ := by
      by_cases hj : j = 0 ∨ ‖q.1‖ < ν / 2 ∧ ‖q.2‖ < ν / 2
      · exact hT.planar ν hν δ hδ S t hbt ψ₁ ψ hψ₁ hψ j q hq hS hj
      · have hj0 : j ≠ 0 := fun h0 ↦ hj (Or.inl h0)
        have hmax : ν / 2 ≤ max ‖q.1‖ ‖q.2‖ := by
          by_contra hlt
          rw [not_le, max_lt_iff] at hlt
          exact hj (Or.inr hlt)
        exact hT.far ν hν δ hδ S t hbt ψ₁ ψ hψ₁ hψ j hj0 q hq hS hmax
    have hfin : B.stability.holderBudget j q.1 q.2 + K * σ + (K * σ + 5 / 2 * (K * σ) *
        energyThreshold) + K * σ * energyThreshold + (K * σ + holderGapBound j * (K * σ + K * σ))
          ≤ B.stability.holderBudget j q.1 q.2 + twoPointConstant K * σ := by
      have h7 : holderGapBound j * (K * σ) ≤ (∑ k, holderGapBound k) * (K * σ) :=
        mul_le_mul_of_nonneg_right hGj hKσ
      have h8 : 0 ≤ K * σ * energyThreshold := mul_nonneg hKσ hE0
      simp only [twoPointConstant]
      nlinarith
    linarith
  · rw [not_or, not_le, not_le] at hS
    rw [hs.twoPointForcing_eq_zero C.spaceTime hνL hν0 ζ w ψ₀ j ht hq hS.1 hS.2, abs_zero,
      mul_zero]
    have := C.holderBudget_nonneg j hq.1 hq.2.1 hq.2.2
    have : 0 ≤ twoPointConstant K * σ := by
      simp only [twoPointConstant]
      have : 0 ≤ ∑ k, holderGapBound k := Finset.sum_nonneg fun k _ ↦ hG k
      exact mul_nonneg (mul_nonneg (by linarith) hK) hσ
    linarith

section

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν₂ : ℝ}
  {ζ : ℝ^2 → ℝ} {w : ℝ^2 → ℝ^2} {K ν₁ γ : ℝ} (self : TwoPointComparisons P D B χ ν₂ ζ w K ν₁ γ)

@[inherit_doc TwoPointDiscrepancies.gapRate]
abbrev TwoPointComparisons.gapRate :=
  self.toTwoPointDiscrepancies.gapRate

@[inherit_doc TwoPointDiscrepancies.gapRateMixed]
abbrev TwoPointComparisons.gapRateMixed :=
  self.toTwoPointDiscrepancies.gapRateMixed

@[inherit_doc TwoPointDiscrepancies.transport]
abbrev TwoPointComparisons.transport :=
  self.toTwoPointDiscrepancies.transport

@[inherit_doc TwoPointDiscrepancies.tendency]
abbrev TwoPointComparisons.tendency :=
  self.toTwoPointDiscrepancies.tendency

@[inherit_doc TwoPointDiscrepancies.velocity]
abbrev TwoPointComparisons.velocity :=
  self.toTwoPointDiscrepancies.velocity

@[inherit_doc TwoPointDiscrepancies.tendencyPoint]
abbrev TwoPointComparisons.tendencyPoint :=
  self.toTwoPointDiscrepancies.tendencyPoint

@[inherit_doc TwoPointDiscrepancies.planarTail]
abbrev TwoPointComparisons.planarTail :=
  self.toTwoPointDiscrepancies.planarTail

end

end Euler.BoundaryBlowup
