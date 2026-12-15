module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Forcing
public import BoussinesqBlowup.Boundary.Stability.FiniteRankStability

/-!
# The signed table row on the planar split

## Motivation
Does the signed loss of (D.16) bound the change in damping for the actual history?

## The idea
Use the same ordered pair in the linear table and the four nonlinear forcing rows. The
separate velocity row bounds the two velocity increments and hence the signed loss, not its
absolute value. Transfer the joint numerical margin at the table's base to the split.

## Main results
* `SplitHistory.IsSplit.signedHolderRow_of_table` (all admissible splits): transfer of the
  ordered forcing cap and damping margin to the actual bootstrap history.
* `SplitHistory.IsSplit.energy_lt_of_recentered_physical_rows` (all): the rate may depend on
  the unordered pair and its physical base. Zero shift restores the ordered physical row.
* `SplitHistory.IsSplit.energy_lt_of_signed_table` (all admissible splits): the energy stays
  strictly below its threshold throughout the planar horizon.

## Relations
Uses `SplitHistory.IsSplit.holderDominates` and `FrozenProfile.signedHolderForcing_le_of_dominates`;
`FrozenProfile.signedHolderRow_of_ordered` recovers the unordered row.

## What stays open
This transfer does not verify the joint bounds or the exterior cylinder rows.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set IncompressibleFlow PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal

/-- On an ordered pair, a cap and a damping margin on the numerical rows transfer to the
actual planar split. Both use the same table base; the nonlinear estimate never charges the
absolute change of gap rate. -/
theorem SplitHistory.IsSplit.signedHolderRow_of_table {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {S : SplitHistory P D} (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold)
    (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hord : x 0 ≤ z 0)
    (hne : x ≠ z) {M ε : ℝ}
    (hcap : (B.nonlinearHolder P).correctedCost j x z (B.stability.linearHolder j x z) ≤ M)
    (hmargin : (B.nonlinearHolder P).correctedCost j x z (B.stability.linearHolder j x z) ≤
      (-P.holderDampingCoefficient j (if B.stability.basePoint j x z then x else z) x z -
        P.signedGapLoss j x z ((B.nonlinearHolder P).velocityIncrement x z)) * energyThreshold -
          ε) :
    P.SignedHolderRow D.approx j (B.stability.basePoint j x z) (S.velocity t) (S.remainder t)
      (S.remainderStream t) (fun y ↦ S.holderForcing j y t) x z energyThreshold M ε := by
  have hs := hS.isSplitState hP C h hT₀ ht
  have hd := hS.holderDominates hP C h hT₀ ht hmax j hx hz hord hne
  have hE := SplitHistory.energy_le_of_runningMax_lt (S := S) ⟨ht.1, le_rfl⟩ hmax
  have hE₂ : energy₂ (S.remainder t) ≤ ENNReal.ofReal energyThreshold :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hE
  let base := B.stability.basePoint j x z
  have hc := IsHolderPairControlled.of_energy₂ energyThreshold_pos.le hE₂ j hx hz
  have hl := (P.holderScale_mul_abs_linearHolderForcing_le C.velocity C.holderLinear.gamma_le
    hs.odd hs.stream energyThreshold_pos.le hc base hx hz hne).trans
      (C.holderLinear.linear_le j x hx z hz hord hne)
  have hf := P.signedHolderForcing_le_of_dominates D.approx j base (S.remainder t)
    (S.finiteRankPart t) (S.remainderStream t) (R := fun y ↦ S.holderForcing j y t) hd (by
      rintro y (rfl | rfl)
      · exact S.holderForcing_sub_modifiedBadTerm hs hx j
      · exact S.holderForcing_sub_modifiedBadTerm hs hz j)
  have hcost : (holderScale j : ℝ) * |P.signedHolderForcing D.approx j base (S.velocity t)
      (S.remainder t) (S.remainderStream t) (fun y ↦ S.holderForcing j y t) x z| ≤
      (B.nonlinearHolder P).correctedCost j x z (B.stability.linearHolder j x z) := by
    apply hf.trans
    unfold NonlinearHolderBudget.correctedCost
    gcongr
  have hg := P.holderGapCorrection_le_signedGapLoss j (S.velocity t) x z
    ((B.nonlinearHolder P).velocityIncrement x z) (by
      intro k; fin_cases k
      · exact hd.velocityIncrement.1
      · exact hd.velocityIncrement.2)
  refine ⟨hcost.trans hcap, hcost.trans (hmargin.trans ?_)⟩
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hg _)
    energyThreshold_pos.le) _

/-- Choose the principal rate for each pair before bounding its forcing. No separate
linear and nonlinear Hölder budgets are needed. Reverse the ordered pair when needed and insert the
corrected row directly into the component comparison. Other components keep their old bounds. -/
theorem SplitHistory.IsSplit.energy_lt_of_recentered_physical_rows
    {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {S : SplitHistory P D} (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT : S.horizon ∈ lifeSpan T)
    (shift : Fin 3 → Sym2 (ℝ^2) → ℝ^2 → ℝ → ℝ)
    {M ε : ℝ} (hε : 0 < ε) (hrow : ∀ t ∈ Icc 0 S.horizon,
      runningMax S.energy t < ENNReal.ofReal energyThreshold →
      ∀ j x, x ∈ quadrant → ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
      let base := B.stability.basePoint j x z
      P.RecenteredHolderRow D.approx j base (S.velocity t) (S.remainder t)
        (S.remainderStream t) (fun y ↦ S.holderForcing j y t) x z
        (shift j s(x, z) (if base then x else z) t) energyThreshold M ε) :
    ∀ t ∈ Icc 0 S.horizon, S.energy t < ENNReal.ofReal energyThreshold := by
  let g : (c : EnergyComponent) → c.Point → ℝ → ℝ
    | .holder j => fun q t ↦ P.holderGapCorrection j (S.velocity t) q.1 q.2 -
        shift j s(q.1, q.2) (if B.stability.holderBase j q.1 q.2 then q.1 else q.2) t
    | .decay _ | .axis | .grow _ | .scalar _ => fun _ _ ↦ 0
  refine energy₄_lt_of_signed_rows (g := g) (M := max M (P.budgetBound D B))
    (ε₀ := min ε (B.rate * energyThreshold))
    (fun _ hε' hT' c ↦ hS.solvesAlongPaths hP C h hT hε' hT' c)
    (hS.continuousOn_energy hP C h hT) ?_
    (lt_min hε (mul_pos C.scalar.rate_pos energyThreshold_pos))
    ((le_max_right _ _ : 0 ≤ P.budgetBound D B).trans (le_max_right ..)) (hS.energy_zero_lt hT.1 h)
  intro t ht hmax c p hp _
  by_cases hh : ∃ j, c = .holder j
  · obtain ⟨j, rfl⟩ := hh
    have hs := P.recenteredHolderRow_of_ordered D.approx B.stability j (S.velocity t)
      (S.remainder t) (S.remainderStream t) (fun y ↦ S.holderForcing j y t) p.1 p.2
      (fun y ↦ shift j s(p.1, p.2) y t) energyThreshold M ε (by
        rintro q (rfl | rfl) hord
        · obtain ⟨hx, hz, hn⟩ := hp
          exact hrow t ht hmax j _ hx _ hz hord hn
        · obtain ⟨hx, hz, hn⟩ := hp
          rw [Sym2.eq_swap (a := p.1) (b := p.2)]
          exact hrow t ht hmax j _ hz _ hx hord hn.symm)
    obtain ⟨h₁, h₂⟩ := hs
    exact ⟨h₁.trans (le_max_left ..), h₂.trans (sub_le_sub_left (min_le_left ..) _)⟩
  · have hg : g c p t = 0 := by cases c <;> first | rfl | exact (hh ⟨_, rfl⟩).elim
    simp only [hg, zero_mul, sub_zero]
    obtain ⟨h₁, h₂, h₃⟩ := hP.component_budget_of_onePointState C (U := S.velocity)
      (RH := S.holderForcing) (fun _ ↦ Filter.EventuallyEq.rfl) (fun _ ↦ rfl)
      (fun _ hs hm ↦ hS.onePointControl hP C h hT hs hm) ht hmax c
      (fun j hj ↦ hh ⟨j, hj⟩) p hp
    exact ⟨h₁.trans (h₂.trans (le_max_right ..)),
      h₁.trans (h₃.trans (sub_le_sub_left (min_le_right ..) _))⟩

/-- A joint row on the actual bootstrap history suffices, without a split into separate
linear and nonlinear Hölder budgets. Reverse the ordered pair when needed and insert the
corrected row directly into the component comparison. Other components keep their old bounds. -/
theorem SplitHistory.IsSplit.energy_lt_of_ordered_physical_rows
    {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {S : SplitHistory P D} (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT : S.horizon ∈ lifeSpan T)
    {M ε : ℝ} (hε : 0 < ε) (hrow : ∀ t ∈ Icc 0 S.horizon,
      runningMax S.energy t < ENNReal.ofReal energyThreshold →
      ∀ j x, x ∈ quadrant → ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
      P.SignedHolderRow D.approx j (B.stability.basePoint j x z) (S.velocity t) (S.remainder t)
        (S.remainderStream t) (fun y ↦ S.holderForcing j y t) x z energyThreshold M ε) :
    ∀ t ∈ Icc 0 S.horizon, S.energy t < ENNReal.ofReal energyThreshold := by
  apply hS.energy_lt_of_recentered_physical_rows hP C h hT (fun _ _ _ _ ↦ 0) (M := M) hε
  intro t ht hmax j x hx z hz hord hn
  exact (P.recenteredHolderRow_zero ..).2 (hrow t ht hmax j x hx z hz hord hn)

/-- For an actual admissible split, one cap and one positive signed margin on the ordered
table rows close the entire planar bootstrap. The thirteen one-point and scalar rows keep
their own forcing; the three other equations retain the gap correction in their damping. -/
theorem SplitHistory.IsSplit.energy_lt_of_signed_table {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {S : SplitHistory P D} (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT : S.horizon ∈ lifeSpan T)
    {M ε : ℝ} (hε : 0 < ε) (hrow : ∀ j x, x ∈ quadrant → ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
      let cost := (B.nonlinearHolder P).correctedCost j x z (B.stability.linearHolder j x z)
      cost ≤ M ∧ cost ≤ (-P.holderDampingCoefficient j
        (if B.stability.basePoint j x z then x else z) x z -
        P.signedGapLoss j x z ((B.nonlinearHolder P).velocityIncrement x z)) * energyThreshold -
          ε) :
    ∀ t ∈ Icc 0 S.horizon, S.energy t < ENNReal.ofReal energyThreshold := by
  refine hS.energy_lt_of_ordered_physical_rows hP C h hT (M := M) hε ?_
  intro t ht htmax j x hx z hz hord hn
  obtain ⟨hc, hm⟩ := hrow j x hx z hz hord hn
  exact hS.signedHolderRow_of_table hP C h hT ht htmax j hx hz hord hn hc hm

end Boussinesq.BoundaryBlowup
