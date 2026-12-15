module

public import EulerBlowup.Boundary.Stability.SignedGap.Formal.Uniform
public import EulerBlowup.Boundary.Stability.Bootstrap
public import EulerBlowup.Boundary.Stability.NonlinearStability

/-!
# Signed energy improvement on the cylinder

## Motivation
Can the Euler energy improve without taking the absolute value of the change of gap rate?

## The idea
Use the actual paired characteristic field for the three Hölder components. Keep the other
thirteen equations and the outer inflow comparison, and use the smaller positive margin.

## Main results
* `IsBootstrapHistory.energy_lt_of_signedHolderRows` (family): strict energy and mode bounds.

* `exists_energy_modes_rate_of_signed_rows` (family): the common energy, modes and rate conclusion.

## Relations
Combines `solvesAlongPaths_holder` with `modifiedEnergy₄_lt_of_signed_rows`.

## What stays open
The other thirteen estimates are supplied from the existing certificates; the joint planar
margin and the finite-radius checks are not verified here.
-/

@[expose] public noncomputable section

open Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow Set
namespace Euler.BoundaryBlowup.SplitHistory
open PDE.Analysis PDE.Hyperbolic.Transport

/-- The actual signed two-point equations and the thirteen other component estimates close
the cylinder energy and the two scalar mode bounds. No unsigned two-point forcing estimate
is used in the selection of the characteristic equations. -/
theorem IsBootstrapHistory.energy_lt_of_signedHolderRows {S : SplitHistory} {P : FrozenProfile}
    {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν ν₂ δ M ε e Jm κ K : ℝ}
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) {ζ : ℝ^2 → ℝ}
    (hζ : IsBallCutoff ζ (1 / 1024) (1 / 512)) (hM : 0 ≤ M) (hε : 0 < ε)
    (he : e + e * energyThreshold < B.stabilityMargin)
    (hrow : ∀ t, S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ j, ∀ q ∈ (EnergyComponent.holder j).domain,
      (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
      P.SignedHolderRow D.approx j (B.stability.holderBase j q.1 q.2)
        (S.holderVelocity P ζ (fun y ↦ P.spatialRate • y) t) (S.remainder t) 0
        (fun y ↦ S.holderTendency P D χ ν j y t) q.1 q.2 energyThreshold M ε)
    (hother : ∀ c, (∀ j, c ≠ .holder j) → ∃ a F, S.IsComponentEstimate P B χ ν c a F e)
    {b G : Fin 2 → ℝ^2 → ℝ → ℝ}
    (houter : ∀ s, 0 < s → s ≤ S.horizon → ∀ j, SolvesAlongInflowPaths (outerDomain ν)
      (inflowSet ν) (b j) (G j) (fun x t ↦ (S.remainder t).xi x * farWeight j x) s S.horizon)
    (hE : ContinuousOn (S.energy P χ ν) (Icc 0 S.horizon))
    (hξ : ∀ t ∈ Icc 0 S.horizon, ∀ x ∈ inflowSet ν, ContinuousAt (S.remainder t).xi x)
    (hfar : ∀ t, S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ j, ∀ x ∈ outerDomain ν,
      κ ≤ b j x t ∧ outerScale j * |G j x t| ≤ K)
    (hmode : ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
      (∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < B.scalar.nonlinearModeBound k) →
      ∀ k, |S.nonlinearCoefficient P χ ν k t -
        P.nonlinearFunctional (S.perturbation P χ ν t) k.castSucc| ≤ Jm)
    (hJm : Jm < P.nonlinearModeGap B.scalar) (hκ : 0 < κ) (hK : K < κ * energyThreshold) :
    ∀ t ∈ Icc 0 S.horizon, S.energy P χ ν t < ENNReal.ofReal energyThreshold ∧
      ∀ k, |S.nonlinearCoefficient P χ ν k t| < B.scalar.nonlinearModeBound k := by
  let w := fun y : ℝ^2 ↦ P.spatialRate • y
  let L := max M (P.budgetBound D B + e)
  let η := min ε (B.stabilityMargin - e - e * energyThreshold)
  obtain ⟨_, _, _, _, _, _, hA, hT⟩ := h.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  have rows (c : EnergyComponent) : ∃ a F g : c.Point → ℝ → ℝ,
      (∀ s, 0 < s → s ≤ S.horizon → SolvesAlongPaths (innerDomain ν c) a F
        (fun p t ↦ c.value (S.remainder t) (S.perturbation P χ ν t) p) s S.horizon) ∧
      ∀ t, S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ p ∈ innerDomain ν c,
        (c.value (S.remainder t) (S.perturbation P χ ν t) p ≠ 0 ∨ F p t ≠ 0) →
        let cost := c.scale * |F p t - g p t * c.value (S.remainder t) (S.perturbation P χ ν t) p|
        cost ≤ L ∧ cost ≤ (a p t - g p t) * energyThreshold - η := by
    by_cases hh : ∃ j, c = .holder j
    · obtain ⟨j, rfl⟩ := hh
      refine ⟨_, S.twoPointForcing P D B χ ν ζ w 0 j,
        fun q t ↦ P.holderGapCorrection j (S.holderVelocity P ζ w t) q.1 q.2,
        fun s hs _ ↦ h.solvesAlongPaths_holder hP C hν hν0 hA hT hv hζ (by norm_num)
          (by norm_num) (lipschitzWith_smul P.spatialRate) (fun x _ hx ↦ by simp [hx])
          (fun x hx ↦ by simp [hx]) 0 j hs, ?_⟩
      intro t ht q hq ha
      have hs := h.toIsSupportedHistory.activeHolder_meets_support C.spaceTime hν hν0 ζ w 0 j
        ht.mem hq ha
      obtain ⟨h₁, h₂⟩ := hrow t ht j q hq hs
      exact ⟨h₁.trans (le_max_left ..), h₂.trans (sub_le_sub_left (min_le_left ..) _)⟩
    · obtain ⟨a, F, ho⟩ := hother c fun j hj ↦ hh ⟨j, hj⟩
      refine ⟨a, F, fun _ _ ↦ 0, ho.solves, ?_⟩
      intro t ht p hp _
      have hprem : S.IsInnerPremise P B χ ν t := ⟨ht.energy_lt, ht.nonlinear_lt⟩
      have ha := ho.damping t ht.mem hprem p hp
      have hf := ho.forcing t ht.mem hprem p hp
      obtain ⟨hB, hm⟩ := C.componentBudget_le hP c (innerDomain_subset ν c hp) t
      simp only [zero_mul, sub_zero]
      refine ⟨hf.trans ((add_le_add_left hB e).trans (le_max_right ..)), ?_⟩
      have hη : η ≤ B.stabilityMargin - e - e * energyThreshold := min_le_right ..
      linarith [mul_le_mul_of_nonneg_right ha energyThreshold_nonneg]
  choose a F g hpath hrows using rows
  apply modifiedEnergy₄_lt_of_signed_rows (a := a) (F := F) (correction := g) (M := L) (ε₀ := η)
    C.scalar.nonlinearModeBound_pos (fun s hs hsT c ↦ hpath c s hs hsT) houter hE
    (fun k ↦ h.split.continuousOn_coefficient (.inr k)) _ hξ
    (fun t ht hr hs c ↦ hrows c t ⟨h, ht, hr, hs⟩) (fun t ht hr hs ↦ hfar t ⟨h, ht, hr, hs⟩)
    hmode (lt_min hε (by linarith)) (hM.trans (le_max_left ..)) hJm hκ hK
  change S.energy P χ ν 0 < _
  rw [h.split.energy_zero h.horizon_nonneg]
  exact hA.energy_lt

/-- The three signed physical equations and the thirteen remaining estimates give one inner
comparison at a common threshold. The planar row must have a uniform positive margin. -/
theorem exists_signedInnerComparison {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ} {ν₂ γ ε : ℝ}
    (hγ : 0 < γ) (hγl : γ ≤ 1 / 32) (hε : 0 < ε)
    (hrow : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
      (B.nonlinearHolder P).correctedCost j x z (B.stability.linearHolder j x z) ≤
        (-P.holderDampingCoefficient j (if B.stability.basePoint j x z then x else z) x z -
          P.signedGapLoss j x z ((B.nonlinearHolder P).velocityIncrement x z)) * energyThreshold
            - ε) :
    ∃ K n, 1 ≤ n ∧ InnerBootstrapComparison P D B χ ν₂ K n γ := by
  obtain ⟨ζ, hζ, -⟩ := exists_isBallCutoff (E := ℝ^2) (by norm_num : (0 : ℝ) < 1 / 1024)
    (by norm_num : (1 : ℝ) / 1024 < 1 / 512)
  obtain ⟨N, M, hN, hM, hrows⟩ := exists_uniform_signedHolderRow (χ := χ) (ν₂ := ν₂) hP C hγ
    hγl hζ le_rfl (w := fun y ↦ P.spatialRate • y) (fun _ _ ↦ rfl) hε hrow
  obtain ⟨K, n, hK, hn, hL, hother⟩ := exists_nonHolderComponentEstimates (χ := χ) (ν₂ := ν₂)
    hP C hγ hγl (Klo := 0) (nlo := N) le_rfl
  refine ⟨K, n, hN.trans hn, ?_⟩
  intro ν hν δ hδ S hS hJ Jm κ A b G houter hE hξ hfar hmode hJm hκ hA
  obtain ⟨hl, hr⟩ := le_and_le_inv_of_le (one_pos.trans_le hN) hn hν hδ
  have hp := one_pos.trans_le (hN.trans hl)
  have he := mul_nonneg hK (add_nonneg hS.toIsSupportedHistory.delta_pos.le
    (Real.rpow_nonneg hp.le (-γ)))
  have heJ : K * (δ + ν ^ (-γ)) ≤ perturbationBound K γ δ ν := by
    unfold perturbationBound
    exact le_mul_of_one_le_right he (by norm_num [energyThreshold])
  apply hS.energy_lt_of_signedHolderRows hP C (hL.trans_le hν) hp hζ hM (half_pos hε)
    ((add_le_add heJ (mul_le_mul_of_nonneg_right heJ energyThreshold_nonneg)).trans_lt hJ)
    (fun t ht j q hq hs ↦ hrows hl hr ht j q hq hs 0) (hother ν hν δ hδ S hS)
    houter hE hξ (fun t ht ↦ hfar t ht.mem ht.energy_lt ht.nonlinear_lt) hmode hJm hκ hA

/-- A uniform signed planar row suffices for strict cylinder energy, both mode bounds and
the rate on every admissible history beyond one common threshold. The remaining certificate
inputs and the finite-radius numerical checks have not been eliminated. -/
theorem exists_energy_modes_rate_of_signed_rows {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D}
    (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ} {ν₂ γ ε : ℝ}
    (hγ : 0 < γ) (hγl : γ ≤ 1 / 32) (hε : 0 < ε)
    (hrow : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
      (B.nonlinearHolder P).correctedCost j x z (B.stability.linearHolder j x z) ≤
        (-P.holderDampingCoefficient j (if B.stability.basePoint j x z then x else z) x z -
          P.signedGapLoss j x z ((B.nonlinearHolder P).velocityIncrement x z)) * energyThreshold
            - ε) :
    ∃ C₂ N d : ℝ, 1 ≤ N ∧ 0 < d ∧ d ≤ N⁻¹ ∧ ∀ ν, N ≤ ν → ∀ δ, 0 < δ → δ ≤ d →
      ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ t ∈ Icc 0 S.horizon,
        S.energy P χ ν t < ENNReal.ofReal energyThreshold ∧
          (∀ k, |S.nonlinearCoefficient P χ ν k t| < B.scalar.nonlinearModeBound k) ∧
          |S.cω t - P.vorticityRate| ≤ scalarScale 2 * (S.energy P χ ν t).toReal +
            C₂ * (δ + ν ^ (-γ)) := by
  obtain ⟨K, n, hn, hI⟩ := exists_signedInnerComparison (χ := χ) (ν₂ := ν₂) hP C hγ hγl hε hrow
  obtain ⟨C₂, _, _, N, d, hnN, hd, hdN, _, _, _, _, fin⟩ :=
    exists_modifiedEnergy₄_lt_of_innerComparison C hP hn hγ (hγl.trans (by norm_num)) hI
  exact ⟨C₂, N, d, hn.trans hnN, hd, hdN, fun ν hv δ hδ hd' ↦ (fin ν hv δ hδ hd').2⟩

end Euler.BoundaryBlowup.SplitHistory
