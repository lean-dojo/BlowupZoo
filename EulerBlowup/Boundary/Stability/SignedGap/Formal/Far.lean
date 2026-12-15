module

public import EulerBlowup.Boundary.Stability.SignedGap.Formal.Forcing
public import EulerBlowup.Boundary.Stability.FarXiForcing

/-!
# Signed Euler forcing at inner and outer pairs

## Motivation
Does the missing outer temperature bound prevent a signed forcing estimate?

## The idea
The far temperature correction affects transport and stretching, not the signed gap loss.
Add their joint price to the far linear tail and the two cylinder forcing discrepancies.

## Main results
* `SplitHistory.exists_signedHolderRow_of_active_margin` (family): all three signed rows on
  ordered pairs meeting the doubled support, with explicit radius and relaxation losses.

## Relations
Combines `IsBootstrapTime.exists_farPairDominates` and `TwoPointDiscrepancies.discrepancies`.

## What stays open
A common positive margin in the full cylinder bootstrap and the printed numerical comparison.
-/

@[expose] public noncomputable section

open Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow

namespace Euler.BoundaryBlowup.SplitHistory

/-- At all ordered pairs meeting the support, the signed cylinder equation uses the same
planar cost. The far linear error and the far transport and stretch errors are additive;
the clipped loss is charged only to the damping. The linear error constant is uniform. -/
theorem exists_signedHolderRow_of_active_margin {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (hP : P.Spec) (C : Certificates P D B) :
    ∃ KL : ℝ, 0 ≤ KL ∧ ∀ {S : SplitHistory} {χ : ℝ → ℝ} {ν ν₂ δ t r : ℝ},
      S.IsBootstrapTime P D χ ν B ν₂ δ t → 8 ≤ ν → 1 ≤ r → r ≤ 2 →
      (∀ m, ∀ s ∈ Set.Icc 0 t, |S.coefficient P D χ ν m s| ≤
        r * (B.spaceTime.coefficient m * energyThreshold)) →
      ∀ {ψ₁ ψ : ℝ^2 → ℝ}, IsHalfPlaneStream (S.remainder t).omega ψ₁ →
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ {A V : ℝ},
      (∀ k, ∀ y ∈ quadrant, B.forcing.strainFreeGradient k y ≤ A) → 0 ≤ V →
      (∀ (k : Fin 3) (x z : ℝ^2), x ∈ quadrant → z ∈ quadrant → 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
        holderWeight 0 z * |P.modifiedVelocity ψ (gradientComponent k) x -
          P.modifiedVelocity ψ (gradientComponent k) z| ≤ V * ‖x - z‖ ^ (1 / 2 : ℝ)) →
      ∀ {j : Fin 3} {q : ℝ^2 × ℝ^2}, q ∈ (EnergyComponent.holder j).domain → q.1 0 ≤ q.2 0 →
      ∀ {ζ : ℝ^2 → ℝ} {w : ℝ^2 → ℝ^2} {K ν₁ γ ρ : ℝ},
      TwoPointDiscrepancies P D B χ ν₂ ζ w K ν₁ γ → 0 ≤ K → 0 < ν₁ →
      4 * B.spaceTime.support < ν₁ → ν₁ ≤ ν → δ ≤ ν₁⁻¹ →
      PDE.Analysis.IsBallCutoff ζ (1 / 1024) ρ → ρ ≤ 1 / 512 →
      (∀ y ∈ quadrant, w y = P.spatialRate • y) →
      (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) → ∀ {U ε : ℝ}, 0 ≤ ε →
      let damp := -P.holderDampingCoefficient j
        (if B.stability.holderBase j q.1 q.2 then q.1 else q.2) q.1 q.2
      damp ≤ U → (B.nonlinearHolder P).correctedCost j q.1 q.2 (B.stability.linearHolder j q.1
        q.2) ≤
        (damp - P.signedGapLoss j q.1 q.2 ((B.nonlinearHolder P).velocityIncrement q.1 q.2)) *
          energyThreshold - ε →
      let Δ := K * (δ + ν ^ (-γ))
      let J := KL * energyThreshold * ν ^ (-(1 / 6) : ℝ) +
        farForcingConstant P A V * (ν / 2) ^ (-farPairExponent) +
        (Δ + 5 / 2 * Δ * energyThreshold) + (Δ + holderGapBound j * (Δ + Δ))
      P.SignedHolderRow D.approx j (B.stability.holderBase j q.1 q.2) (S.holderVelocity P ζ w t)
        (S.remainder t) ψ₁ (fun y ↦ S.holderTendency P D χ ν j y t) q.1 q.2 energyThreshold
        (r ^ 2 * (U * energyThreshold) + J)
        (r ^ 2 * ε - (r ^ 2 - 1) * (U * energyThreshold) - J - Δ * energyThreshold) := by
  obtain ⟨KL, hKL, hlin⟩ := exists_holderScale_mul_abs_linearHolderForcing_le_far hP
  refine ⟨KL, hKL, ?_⟩
  intro S χ ν ν₂ δ t r ht hν hr hr2 hb ψ₁ ψ hψ₁ hψ A V hA hV hUH j q hq hord ζ w K ν₁ γ ρ hT
    hK hν₁ hL hνT hδ hζ hρ hw hS U ε hε damp hU hrow Δ J
  obtain ⟨hx, hz, hn⟩ := hq
  obtain ⟨eT, eS, htail, hd⟩ := ht.exists_farPairDominates hP C hν hr hr2 hb hψ hA hV hUH
    j hx hz hord hn
  obtain ⟨⟨h₁, h₃⟩, hΔ⟩ := hT.discrepancies hP C hK hν₁ hL hζ hρ hw hνT hδ ht hψ₁ hψ
    (j := j) (q := q) ⟨hx, hz, hn⟩ hS
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  obtain ⟨hodd, -, -⟩ := ht.history.toIsSupportedHistory.exists_isHalfPlaneStream hP C
    (hν₁.trans_le hνT) ht.mem hE
  let base := B.stability.basePoint j q.1 q.2
  have hbase : B.stability.holderBase j q.1 q.2 = base := ite_eq_left hord
  have hlin' : (holderScale j : ℝ) * |P.linearHolderForcing D.approx j base (S.remainder t) ψ₁
      q.1 q.2| ≤ B.stability.linearHolder j q.1 q.2 +
        KL * energyThreshold * ν ^ (-(1 / 6) : ℝ) := by
    have htable := C.holderLinear.linear_le j q.1 hx q.2 hz hord hn
    by_cases hfar : ν / 2 ≤ max ‖q.1‖ ‖q.2‖
    · exact (hlin C.velocity C.holderLinear.gamma_le hν energyThreshold_nonneg hE hodd hψ₁ j base
        hx hz hn hfar).trans (add_le_add htable le_rfl)
    · have hc := isHolderPairControlled_of_modifiedEnergy₄ energyThreshold_nonneg hE hx hz
          (Or.inr (max_lt_iff.mp (lt_of_not_ge hfar)) : j = 0 ∨ _)
      exact ((P.holderScale_mul_abs_linearHolderForcing_le C.velocity C.holderLinear.gamma_le hodd
        hψ₁ energyThreshold_nonneg hc base hx hz hn).trans htable).trans
          (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hKL energyThreshold_nonneg)
            (Real.rpow_nonneg (hν₁.trans_le hνT).le _)))
  rw [← hbase] at hlin'
  have hf := signedTwoPointForcing_le_of_dominates (ψ₀ := fun _ ↦ ψ₁) (B := B) hd h₁ h₃
  have cost : (holderScale j : ℝ) * |P.signedHolderForcing D.approx j
      (B.stability.holderBase j q.1 q.2) (S.holderVelocity P ζ w t) (S.remainder t) ψ₁
      (fun y ↦ S.holderTendency P D χ ν j y t) q.1 q.2| ≤ ((B.nonlinearHolder P).relax
        r).correctedCost
        j q.1 q.2 (B.stability.linearHolder j q.1 q.2) + J := by
    apply hf.trans
    dsimp only [NonlinearHolderBudget.correctedCost, J, Δ]
    linarith only [hlin', htail]
  obtain ⟨hlin0, hfirst, hi⟩ := C.signedRelaxationSigns j hx hz hord hn
    (zero_lt_one.trans_le hr) ((abs_nonneg _).trans hd.velocityIncrement.1)
    ((abs_nonneg _).trans hd.velocityIncrement.2)
  have hbnd := (B.nonlinearHolder P).signedRow_relax_of_damping_le P j q.1 q.2 (J := J) (Δ := Δ)
    hr energyThreshold_nonneg hε hlin0 hfirst hi hU hrow
  have hg := P.holderGapCorrection_le_signedGapLoss j (P.modifiedVelocityField ψ) q.1 q.2
    (((B.nonlinearHolder P).relax r).velocityIncrement q.1 q.2) (by
      intro k; fin_cases k
      · exact hd.velocityIncrement.1
      · exact hd.velocityIncrement.2)
  have he := ((le_abs_self _).trans (P.abs_holderGapCorrection_sub_le j (S.holderVelocity P ζ w t)
    (P.modifiedVelocityField ψ) q.1 q.2)).trans hΔ
  refine ⟨cost.trans hbnd.1, cost.trans (hbnd.2.trans ?_)⟩
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (sub_le_sub_left (by linarith only [hg, he]) _)
    energyThreshold_nonneg) _

end Euler.BoundaryBlowup.SplitHistory
