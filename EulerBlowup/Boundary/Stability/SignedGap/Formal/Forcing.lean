module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Forcing
public import BoussinesqBlowup.Boundary.Stability.ExteriorPairFloor
public import EulerBlowup.Boundary.Stability.FarXiLinear
public import EulerBlowup.Boundary.Stability.TwoPointBounds
public import EulerBlowup.Boundary.Stability.PlanarTables

/-!
# Signed forcing of an Euler pair

## Motivation
Which cylinder errors must be paid after the change of gap rate is retained in the damping?

## The idea
Compare the actual Euler tendency with the planar tendency at the same Euler state. Their
corrected forcings differ only in transport of the weight and in the two tendencies.

## Main results
* `SplitHistory.signedTwoPointForcing_le_of_dominates` (all): five dominating planar rows plus the
  cylinder weight and tendency errors, with no absolute gap charge.
* `SplitHistory.IsBootstrapTime.signedHolderRow_of_table` (controlled pairs): the actual
  bootstrap row from the relaxed tables and three cylinder discrepancy estimates.

* `SplitHistory.IsBootstrapTime.signedHolderRow_of_comparisons` (family): the signed row for
  a controlled pair meeting the doubled support, with explicit cylinder prices.

* `IsSupportedHistory.signedHolderRow_iff_of_exterior` (family): zero forcing on exterior pairs.
* `IsSupportedHistory.activeHolder_meets_support` (family): only pairs meeting the doubled
  support can require an inner signed row.

* `FrozenProfile.Spec.exists_abs_holderDampingCoefficient_le` (all): uniform damping on the
  quadrant.
* `IsBootstrapTime.signedHolderRow_of_planar_margin` (family): one selected-base planar margin
  suffices for the controlled cylinder forcing and damping estimates.

## Relations
Uses `FrozenProfile.signedHolderForcing_le_comparison` and `SplitHistory.planarTendency`.

## What stays open
The joint damping margin with the signed loss on active pairs.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- The signed relaxation uses the sign of the linear price, of all first-order costs
together, and of the two unscaled velocity prices. The latter follow by positive scaling. -/
theorem Certificates.signedRelaxationSigns {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (C : Certificates P D B) (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hxz : x 0 ≤ z 0) (hne : x ≠ z) {r : ℝ} (hr : 0 < r)
    (h₀ : 0 ≤ r * (B.nonlinearHolder P).velocityIncrement x z 0)
    (h₁ : 0 ≤ r * (B.nonlinearHolder P).velocityIncrement x z 1) :
    0 ≤ B.stability.linearHolder j x z ∧ 0 ≤ (B.nonlinearHolder P).transport j x z +
      (B.nonlinearHolder P).stretch j x z + B.holderResidualPair j x z ∧
      ∀ k, 0 ≤ (B.nonlinearHolder P).velocityIncrement x z k := by
  refine ⟨C.linearHolder_nonneg j hx hz hxz hne, ?_, ?_⟩
  · exact add_nonneg (add_nonneg ((C.transportEnvelope_nonneg j hx hz hxz hne).trans
      (C.nonlinearTables.holderTransport_ge j _ hx _ hz hxz hne))
      ((C.stretchEnvelope_nonneg j hx hz hxz hne).trans
        (C.nonlinearTables.holderStretch_ge j _ hx _ hz hxz hne)))
      ((C.holderResidualEdge j _ hx _ hz hxz hne).nonneg C.coefficient_nonneg)
  · intro k
    fin_cases k
    · exact nonneg_of_mul_nonneg_right h₀ hr
    · exact nonneg_of_mul_nonneg_right h₁ hr

end Boussinesq.BoundaryBlowup

namespace Euler.BoundaryBlowup.SplitHistory

open Boussinesq Boussinesq.BoundaryBlowup

/-- The actual Euler forcing less the gap correction times the weighted increment. Compare
with the planar forcing at the same state; keep the linear row and charge the four nonlinear
terms to any budget that dominates the physical quantities at this pair. -/
theorem signedTwoPointForcing_le_of_dominates {S : SplitHistory} {P : FrozenProfile}
    {D : FiniteRankData} {B : Budgets D} {bh : NonlinearHolderBudget} {χ : ℝ → ℝ} {ν : ℝ}
    {ζ : ℝ^2 → ℝ} {w : ℝ^2 → ℝ^2}
    {ψ₀ : ℝ → ℝ^2 → ℝ} {ψ₁ ψ : ℝ^2 → ℝ} {j : Fin 3} {t : ℝ} {q : ℝ^2 × ℝ^2}
    {N₁ N₃ : ℝ}
    (hd : bh.Dominates (P.modifiedVelocity ψ) (P.modifiedStrain ψ)
      (S.remainder t) (S.finiteRankPart P D χ ν t) ((P.localResidual D.approx).component j)
      ((P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
        (S.finiteRankPart P D χ ν t)).component j) j q.1 q.2)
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
    (holderScale j : ℝ) * |S.twoPointForcing P D B χ ν ζ w ψ₀ j q t -
      P.holderGapCorrection j (S.holderVelocity P ζ w t) q.1 q.2 *
        (((S.remainder t).component j q.1 * holderWeight j q.1 -
          (S.remainder t).component j q.2 * holderWeight j q.2) * holderGap j (q.1 - q.2))| ≤
      (holderScale j : ℝ) * |P.linearHolderForcing D.approx j (B.stability.holderBase j q.1 q.2)
        (S.remainder t) ψ₁ q.1 q.2| + bh.transport j q.1 q.2 +
        bh.stretch j q.1 q.2 + bh.finiteRank j q.1 q.2 +
        bh.residualPair j q.1 q.2 + N₁ + N₃ := by
  rw [twoPointForcing_congr_stream (S := S) ζ w ψ₀ (fun _ ↦ ψ₁) j q t]
  let base := B.stability.holderBase j q.1 q.2
  have hp := P.signedHolderForcing_le_of_dominates D.approx j base (S.remainder t)
    (S.finiteRankPart P D χ ν t) ψ₁ (R := fun y ↦ S.planarTendency P D χ ν ψ₁ ψ j y t)
    hd (fun y _ ↦ by unfold planarTendency; ring)
  have hc := P.signedHolderForcing_le_comparison D.approx j base (S.remainder t) ψ₁
    (U := S.holderVelocity P ζ w t) (V := P.modifiedVelocityField ψ)
    (R := fun y ↦ S.holderTendency P D χ ν j y t)
    (S := fun y ↦ S.planarTendency P D χ ν ψ₁ ψ j y t) q.1 q.2 h₁ h₃
  exact hc.trans (add_le_add (add_le_add hp le_rfl) le_rfl)

/-- For the actual Euler split, transfer joint numerical rows on an ordered, controlled pair.
The relaxed costs use the same coefficient history; the discrepancy in gap rate is charged only
on the damping side. No bound for the third component outside the inner disk is inferred. -/
theorem IsBootstrapTime.signedHolderRow_of_table {S : SplitHistory} {P : FrozenProfile}
    {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν ν₂ δ t r : ℝ}
    (hP : P.Spec) (C : Certificates P D B) (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t)
    (hν : 0 < ν) (hr : 1 ≤ r) (hb : ∀ m, ∀ s ∈ Set.Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ r * (B.spaceTime.coefficient m * energyThreshold))
    {ψ₁ ψ : ℝ^2 → ℝ} (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {j : Fin 3} {q : ℝ^2 × ℝ^2}
    (hq : q ∈ (EnergyComponent.holder j).domain) (hj : j = 0 ∨ ‖q.1‖ < ν / 2 ∧ ‖q.2‖ < ν / 2)
    (hord : q.1 0 ≤ q.2 0) {ζ : ℝ^2 → ℝ} {w : ℝ^2 → ℝ^2} {N₁ N₃ Δ M ε : ℝ}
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
          holderWeight j q.2| ≤ N₃)
    (hΔ : holderGapRateModulus j (q.1 - q.2)
      ((S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.1 -
       (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.2) ≤ Δ)
    (hcap : ((B.nonlinearHolder P).relax r).correctedCost j q.1 q.2
      (B.stability.linearHolder j q.1 q.2) + N₁ + N₃ ≤ M)
    (hmargin : ((B.nonlinearHolder P).relax r).correctedCost j q.1 q.2
      (B.stability.linearHolder j q.1 q.2) + N₁ + N₃ ≤ (-P.holderDampingCoefficient j
        (if B.stability.holderBase j q.1 q.2 then q.1 else q.2) q.1 q.2 -
        (P.signedGapLoss j q.1 q.2 (((B.nonlinearHolder P).relax r).velocityIncrement q.1 q.2) +
          Δ)) *
          energyThreshold - ε) :
    P.SignedHolderRow D.approx j (B.stability.holderBase j q.1 q.2) (S.holderVelocity P ζ w t)
      (S.remainder t) ψ₁ (fun y ↦ S.holderTendency P D χ ν j y t) q.1 q.2 energyThreshold M ε := by
  have hd := ht.holderPairDominates_relax hP C hν hr hb hψ hq hj q (by simp) hord
  obtain ⟨hx, hz, hne⟩ := hq
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  obtain ⟨hodd, -, -⟩ := ht.history.toIsSupportedHistory.exists_isHalfPlaneStream hP C hν ht.mem hE
  have hc := isHolderPairControlled_of_modifiedEnergy₄ energyThreshold_pos.le hE hx hz hj
  have hl := (P.holderScale_mul_abs_linearHolderForcing_le C.velocity C.holderLinear.gamma_le
    hodd hψ₁ energyThreshold_pos.le hc (B.stability.basePoint j q.1 q.2) hx hz hne).trans
      (C.holderLinear.linear_le j q.1 hx q.2 hz hord hne)
  have hbse : B.stability.holderBase j q.1 q.2 = B.stability.basePoint j q.1 q.2 := ite_eq_left hord
  rw [← hbse] at hl
  have hf := signedTwoPointForcing_le_of_dominates (ψ₀ := fun _ ↦ ψ₁) (B := B) hd h₁ h₃
  have hcost : (holderScale j : ℝ) * |P.signedHolderForcing D.approx j
      (B.stability.holderBase j q.1 q.2) (S.holderVelocity P ζ w t) (S.remainder t) ψ₁
      (fun y ↦ S.holderTendency P D χ ν j y t) q.1 q.2| ≤ ((B.nonlinearHolder P).relax
        r).correctedCost
        j q.1 q.2 (B.stability.linearHolder j q.1 q.2) + N₁ + N₃ := by
    apply hf.trans
    dsimp only [NonlinearHolderBudget.correctedCost, NonlinearHolderBudget.relax]
    gcongr
  have hg := P.holderGapCorrection_le_signedGapLoss j (P.modifiedVelocityField ψ) q.1 q.2
    (((B.nonlinearHolder P).relax r).velocityIncrement q.1 q.2) (by
      intro k; fin_cases k
      · exact hd.velocityIncrement.1
      · exact hd.velocityIncrement.2)
  have he := ((le_abs_self _).trans (P.abs_holderGapCorrection_sub_le j (S.holderVelocity P ζ w t)
    (P.modifiedVelocityField ψ) q.1 q.2)).trans hΔ
  refine ⟨hcost.trans hcap, hcost.trans (hmargin.trans ?_)⟩
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (sub_le_sub_left (by linarith only [hg, he]) _)
    energyThreshold_pos.le) _

section CylinderRows

variable {S : SplitHistory} {P : FrozenProfile}
    {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν ν₂ δ t r : ℝ}
    (hP : P.Spec) (C : Certificates P D B) (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t)
    (hr : 1 ≤ r) (hb : ∀ m, ∀ s ∈ Set.Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ r * (B.spaceTime.coefficient m * energyThreshold))
    {ψ₁ ψ : ℝ^2 → ℝ} (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {j : Fin 3} {q : ℝ^2 × ℝ^2}
    (hq : q ∈ (EnergyComponent.holder j).domain) (hj : j = 0 ∨ ‖q.1‖ < ν / 2 ∧ ‖q.2‖ < ν / 2)
    (hord : q.1 0 ≤ q.2 0) {ζ : ℝ^2 → ℝ} {w : ℝ^2 → ℝ^2} {K ν₁ γ ρ : ℝ}
    (hT : TwoPointDiscrepancies P D B χ ν₂ ζ w K ν₁ γ) (hK : 0 ≤ K)
    (hν₁ : 0 < ν₁) (hL : 4 * B.spaceTime.support < ν₁) (hνT : ν₁ ≤ ν) (hδ : δ ≤ ν₁⁻¹)
    (hζ : PDE.Analysis.IsBallCutoff ζ (1 / 1024) ρ) (hρ : ρ ≤ 1 / 512)
    (hw : ∀ y ∈ quadrant, w y = P.spatialRate • y)
    (hS : ‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t)

include hP C hr hb hψ₁ hψ hq hj hord hT hK hν₁ hL hνT hδ hζ hρ hw hS ht

/-- On ordered controlled pairs meeting the doubled support, the three cylinder discrepancies
follow from `TwoPointDiscrepancies`. Only the relaxed planar cost cap and the joint signed
margin, including these explicit prices, remain to be checked at the selected base. -/
theorem IsBootstrapTime.signedHolderRow_of_comparisons {M ε : ℝ} :
    let Δ := K * (δ + ν ^ (-γ))
    let N₁ := Δ + 5 / 2 * Δ * energyThreshold
    let N₃ := Δ + holderGapBound j * (Δ + Δ)
    (((B.nonlinearHolder P).relax r).correctedCost j q.1 q.2
      (B.stability.linearHolder j q.1 q.2) + N₁ + N₃ ≤ M) →
    (((B.nonlinearHolder P).relax r).correctedCost j q.1 q.2
      (B.stability.linearHolder j q.1 q.2) + N₁ + N₃ ≤ (-P.holderDampingCoefficient j
        (if B.stability.holderBase j q.1 q.2 then q.1 else q.2) q.1 q.2 -
        (P.signedGapLoss j q.1 q.2 (((B.nonlinearHolder P).relax r).velocityIncrement q.1 q.2) +
          Δ)) *
          energyThreshold - ε) →
    P.SignedHolderRow D.approx j (B.stability.holderBase j q.1 q.2) (S.holderVelocity P ζ w t)
      (S.remainder t) ψ₁ (fun y ↦ S.holderTendency P D χ ν j y t) q.1 q.2 energyThreshold M ε := by
  intro Δ N₁ N₃ hcap hmargin
  obtain ⟨⟨h₁, h₃⟩, hΔ⟩ := hT.discrepancies hP C hK hν₁ hL hζ hρ hw hνT hδ ht hψ₁ hψ hq hS
  exact ht.signedHolderRow_of_table hP C (hν₁.trans_le hνT) hr hb hψ₁ hψ hq hj hord
    h₁ h₃ hΔ hcap hmargin

/-- A signed margin on the unrelaxed planar entries at the chosen base suffices for the
controlled cylinder row. Only an upper bound for its positive damping is used for relaxation;
the displayed remaining margin must still be positive to improve the bootstrap. -/
theorem IsBootstrapTime.signedHolderRow_of_planar_margin {U ε : ℝ} (hε : 0 ≤ ε)
    (hU : -P.holderDampingCoefficient j (if B.stability.holderBase j q.1 q.2 then q.1 else q.2)
      q.1 q.2 ≤ U)
    (hrow : (B.nonlinearHolder P).correctedCost j q.1 q.2 (B.stability.linearHolder j q.1 q.2) ≤
      (-P.holderDampingCoefficient j (if B.stability.holderBase j q.1 q.2 then q.1 else q.2)
        q.1 q.2 - P.signedGapLoss j q.1 q.2 ((B.nonlinearHolder P).velocityIncrement q.1 q.2)) *
          energyThreshold - ε) :
    let Δ := K * (δ + ν ^ (-γ))
    let J := (Δ + 5 / 2 * Δ * energyThreshold) + (Δ + holderGapBound j * (Δ + Δ))
    P.SignedHolderRow D.approx j (B.stability.holderBase j q.1 q.2) (S.holderVelocity P ζ w t)
      (S.remainder t) ψ₁ (fun y ↦ S.holderTendency P D χ ν j y t) q.1 q.2 energyThreshold
      (r ^ 2 * (U * energyThreshold) + J)
      (r ^ 2 * ε - (r ^ 2 - 1) * (U * energyThreshold) - J - Δ * energyThreshold) := by
  intro Δ J
  have hd := ht.holderPairDominates_relax hP C (hν₁.trans_le hνT) hr hb hψ hq hj q (by simp) hord
  obtain ⟨hx, hz, hne⟩ := hq
  obtain ⟨hlin0, hfirst, hi⟩ := C.signedRelaxationSigns j hx hz hord hne
    (zero_lt_one.trans_le hr) ((abs_nonneg _).trans hd.velocityIncrement.1)
    ((abs_nonneg _).trans hd.velocityIncrement.2)
  have hbnd := (B.nonlinearHolder P).signedRow_relax_of_damping_le P j q.1 q.2 (J := J) (Δ := Δ)
    hr energyThreshold_nonneg hε hlin0 hfirst hi hU hrow
  apply ht.signedHolderRow_of_comparisons hP C hr hb hψ₁ hψ ⟨hx, hz, hne⟩ hj hord hT hK hν₁ hL
    hνT hδ hζ hρ hw hS
  · simpa only [J, add_assoc] using hbnd.1
  · simpa only [J, add_assoc] using hbnd.2

end CylinderRows

/-- An active Hölder component of the inner comparison must meet the doubled support:
outside, both endpoint values vanish and the exact two-point forcing is zero. -/
theorem IsSupportedHistory.activeHolder_meets_support {S : SplitHistory} {P : FrozenProfile}
    {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν)
    (ζ : ℝ^2 → ℝ) (w : ℝ^2 → ℝ^2) (ψ₁ : ℝ → ℝ^2 → ℝ) (j : Fin 3) (ht : t ∈ Set.Icc 0 S.horizon)
    {q : ℝ^2 × ℝ^2} (hq : q ∈ (EnergyComponent.holder j).domain) {W : PerturbationState}
    (ha : (EnergyComponent.holder j).value (S.remainder t) W q ≠ 0 ∨
      S.twoPointForcing P D B χ ν ζ w ψ₁ j q t ≠ 0) :
    ‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t := by
  by_contra! hout
  have hF := h.twoPointForcing_eq_zero (B := B) hb hν hν0 ζ w ψ₁ j ht hq hout.1 hout.2
  have hx := h.remainder_eq_zero hb hν hν0 ht hq.1.2 hout.1 j
  have hz := h.remainder_eq_zero hb hν hν0 ht hq.2.1.2 hout.2 j
  simp [EnergyComponent.value, hx, hz, hF] at ha

/-- When both endpoints lie beyond the doubled support, the signed cost is zero. Only the
sign of the cap and the corrected damping allowance remain in this pointwise row. -/
theorem IsSupportedHistory.signedHolderRow_iff_of_exterior {S : SplitHistory} {P : FrozenProfile}
    {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν)
    (ζ : ℝ^2 → ℝ) (w : ℝ^2 → ℝ^2) (ψ : ℝ^2 → ℝ) (j : Fin 3) (ht : t ∈ Set.Icc 0 S.horizon)
    {q : ℝ^2 × ℝ^2} (hq : q ∈ (EnergyComponent.holder j).domain)
    (hx : 2 * S.support t < ‖q.1‖) (hz : 2 * S.support t < ‖q.2‖) (E M ε : ℝ) :
    let base := B.stability.holderBase j q.1 q.2
    let U := S.holderVelocity P ζ w t
    P.SignedHolderRow D.approx j base U (S.remainder t) ψ (fun y ↦ S.holderTendency P D χ ν j y t)
      q.1 q.2 E M ε ↔ 0 ≤ M ∧ ε ≤ (-P.holderDampingCoefficient j (if base then q.1 else q.2)
        q.1 q.2 - P.holderGapCorrection j U q.1 q.2) * E := by
  intro base U
  have hF := h.twoPointForcing_eq_zero (B := B) hb hν hν0 ζ w (fun _ ↦ ψ) j ht hq hx hz
  change P.holderForcing D.approx j base U (S.remainder t) ψ _ q.1 q.2 = 0 at hF
  have h₁ := h.remainder_eq_zero hb hν hν0 ht hq.1.2 hx j
  have h₂ := h.remainder_eq_zero hb hν hν0 ht hq.2.1.2 hz j
  simp only [FrozenProfile.SignedHolderRow, FrozenProfile.signedHolderForcing, hF, h₁, h₂,
    zero_mul, sub_zero, mul_zero, abs_zero, sub_nonneg]

end Euler.BoundaryBlowup.SplitHistory
