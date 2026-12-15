module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Comparison
public import BoussinesqBlowup.Boundary.Stability.NonlinearHolderForcing
public import BoussinesqBlowup.Boundary.Stability.RelaxedTables
public import BoussinesqBlowup.Boundary.Stability.SplitHistory

/-!
# Forcing left after the signed gap correction

## Motivation
Which forcing costs remain when a favorable velocity increment stays in the damping?

## The idea
Subtract the exact gap correction before comparing forcings. A separate one-sided comparison
controls the loss of damping when the cylinder relaxes the velocity table.

## Main results
* `FrozenProfile.signedHolderForcing_le_of_assembledEdge` (all): one assembled residual cost.
* `FrozenProfile.signedHolderForcing_le_of_dominates` (all): the five forcing costs.
* `FrozenProfile.recenteredHolderRow_iff_product` (all): one product at the principal rate.
* `FrozenProfile.signedHolderRow_of_ordered` (all): the joint row at the table’s physical base.
* `SplitHistory.signedHolderRow_iff_component` (all): the actual planar energy row.
* `FrozenProfile.signedHolderForcing_le_comparison` (all): comparison between velocities.
* `holderGapRate_add_sub_le_signed_relax` (all): the signed loss under relaxation.
* `NonlinearHolderBudget.signedRow_relax` (all): the change in both the cap and the margin.

* `NonlinearHolderBudget.signedRow_relax_of_damping_le` (all): one margin gives both relaxed rows.
* `eventually_signedRow_cap_margin` (all): uniformity over finitely many components.

## Relations
Supplies the forcing side and the rate side of `FrozenProfile.holder_abs_le_max_of_signed_row`.

## What stays open
Combining the local and exterior rows into the joint strict bootstrap margin.
-/

@[expose] public noncomputable section

open Set
namespace Boussinesq.BoundaryBlowup

namespace FrozenProfile

/-- The forcing left when the actual gap-rate change is kept in the damping. -/
def signedHolderForcing (P : FrozenProfile) (A : VelocityApproximation) (j : Fin 3)
    (base : Bool) (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ) (x z : ℝ^2) : ℝ :=
  P.holderForcing A j base U W ψ R x z - P.holderGapCorrection j U x z *
    ((W.component j x * holderWeight j x - W.component j z * holderWeight j z) *
      holderGap j (x - z))

/-- A joint (D.16) row at a specified base: the corrected forcing is uniformly bounded
and lies strictly inside the corrected damping budget when the margin is positive. -/
def SignedHolderRow (P : FrozenProfile) (A : VelocityApproximation) (j : Fin 3) (base : Bool)
    (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ) (x z : ℝ^2) (E M ε : ℝ) : Prop :=
  let cost := (holderScale j : ℝ) * |P.signedHolderForcing A j base U W ψ R x z|
  let damp := -P.holderDampingCoefficient j (if base then x else z) x z
  cost ≤ M ∧ cost ≤ (damp - P.holderGapCorrection j U x z) * E - ε

/-- Move a signed amount from the coefficient of the pair observable to its forcing. The
two inequalities are the uniform forcing cap and the positive margin at this splitting. -/
def RecenteredHolderRow (P : FrozenProfile) (A : VelocityApproximation) (j : Fin 3) (base : Bool)
    (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ) (x z : ℝ^2)
    (shift E M ε : ℝ) : Prop :=
  let corr := P.holderGapCorrection j U x z - shift
  let val := (W.component j x * holderWeight j x - W.component j z * holderWeight j z) *
    holderGap j (x - z)
  let cost := (holderScale j : ℝ) * |P.holderForcing A j base U W ψ R x z - corr * val|
  cost ≤ M ∧ cost ≤ (-P.holderDampingCoefficient j (if base then x else z) x z - corr) * E - ε

/-- A zero change of splitting is the signed gap row. -/
theorem recenteredHolderRow_zero (P : FrozenProfile) (A : VelocityApproximation) (j : Fin 3)
    (base : Bool) (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ) (x z : ℝ^2)
    (E M ε : ℝ) : P.RecenteredHolderRow A j base U W ψ R x z 0 E M ε ↔
      P.SignedHolderRow A j base U W ψ R x z E M ε := by
  simp only [RecenteredHolderRow, SignedHolderRow, signedHolderForcing, sub_zero]

/-- Exchange the ordered observations without changing the physical base or its shift. -/
theorem recenteredHolderRow_of_ordered (P : FrozenProfile) (A : VelocityApproximation)
    (b : StabilityTables) (j : Fin 3) (U : ℝ^2 → ℝ^2) (W : PerturbationState)
    (ψ R : ℝ^2 → ℝ) (x z : ℝ^2) (shift : ℝ^2 → ℝ) (E M ε : ℝ)
    (h : ∀ q ∈ ({(x, z), (z, x)} : Set (ℝ^2 × ℝ^2)), q.1 0 ≤ q.2 0 →
      let base := b.basePoint j q.1 q.2
      P.RecenteredHolderRow A j base U W ψ R q.1 q.2 (shift (if base then q.1 else q.2)) E M ε) :
    let base := b.holderBase j x z
    P.RecenteredHolderRow A j base U W ψ R x z (shift (if base then x else z)) E M ε := by
  dsimp only
  unfold StabilityTables.holderBase
  by_cases hord : x 0 ≤ z 0
  · simp only [hord, ↓reduceIte]
    exact h (x,z) (by simp) hord
  · simp only [hord, ↓reduceIte]
    let base := b.basePoint j z x
    have hs := h (z,x) (by simp) (not_le.mp hord).le
    have hp : (if !base then x else z) = (if base then z else x) := by cases base <;> rfl
    change P.RecenteredHolderRow A j base U W ψ R z x (shift (if base then z else x)) E M ε at hs
    change P.RecenteredHolderRow A j (!base) U W ψ R x z (shift (if !base then x else z)) E M ε
    unfold RecenteredHolderRow at hs ⊢
    rw [hp]
    rw [holderForcing_swap, holderDampingCoefficient_comm, holderGapCorrection_comm,
      holderGap_sub_comm] at hs
    have flip (force rate left right gap : ℝ) :
        |-force - rate * ((right - left) * gap)| = |force - rate * ((left - right) * gap)| := by
      rw [show -force - rate * ((right - left) * gap) = -(force - rate * ((left - right) * gap)) by
        ring, abs_neg]
    simpa only [flip] using hs

/-- When the same principal coefficient is retained at both endpoints, the residual is one
weighted product difference. This equivalence precedes taking any numerical supremum. -/
theorem recenteredHolderRow_iff_product (P : FrozenProfile) (A : VelocityApproximation)
    (j : Fin 3) (base : Bool) (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ)
    (x z : ℝ^2) (principal E M ε : ℝ) :
    let weight := holderWeight j
    let state := fun y ↦ W.component j y * weight y
    let damp := P.dampingCoefficient j weight
    let physical := fun y ↦ (damp y - principal + holderWeightTransport j U y) * state y +
      R y * weight y
    let cost := (holderScale j : ℝ) * |(physical x - physical z) * holderGap j (x-z)|
    let movement := holderGapRate j (x-z)
      (P.numericalTransport x + U x - (P.numericalTransport z + U z))
    P.RecenteredHolderRow A j base U W ψ R x z (damp (if base then x else z) - principal) E M ε ↔
      cost ≤ M ∧ cost ≤ -(principal + movement) * E - ε := by
  intro weight state damp physical cost movement
  have net : -P.holderDampingCoefficient j (if base then x else z) x z -
      (P.holderGapCorrection j U x z - (damp (if base then x else z) - principal)) =
      -(principal + movement) := by
    unfold holderDampingCoefficient holderGapCorrection; dsimp [damp, weight, movement]; ring
  unfold RecenteredHolderRow
  dsimp only
  rw [net]
  have forcing : P.holderForcing A j base U W ψ R x z - (P.holderGapCorrection j U x z -
      (damp (if base then x else z) - principal)) * ((state x - state z) * holderGap j (x-z)) =
      (physical x - physical z) * holderGap j (x-z) := by
    unfold holderForcing linearHolderForcing holderNonlinearForcing
    cases base <;> dsimp [physical, state, damp, weight] <;> ring
  rw [forcing]

/-- Passing from the ordered table rows to a joint row on the full pair domain preserves
both margins. If the first coordinates tie, use the given order rather than changing the base. -/
theorem signedHolderRow_of_ordered (P : FrozenProfile) (A : VelocityApproximation)
    (b : StabilityTables) (j : Fin 3) (U : ℝ^2 → ℝ^2) (W : PerturbationState)
    (ψ R : ℝ^2 → ℝ) (x z : ℝ^2) (E M ε : ℝ)
    (h : ∀ q ∈ ({(x, z), (z, x)} : Set (ℝ^2 × ℝ^2)), q.1 0 ≤ q.2 0 →
      P.SignedHolderRow A j (b.basePoint j q.1 q.2) U W ψ R q.1 q.2 E M ε) :
    P.SignedHolderRow A j (b.holderBase j x z) U W ψ R x z E M ε := by
  apply (P.recenteredHolderRow_zero ..).1
  exact P.recenteredHolderRow_of_ordered A b j U W ψ R x z (fun _ ↦ 0) E M ε
    (fun q hq hord ↦ (P.recenteredHolderRow_zero ..).2 (h q hq hord))

/-- Compare the remaining forcings at the same pair, for instance in the cylinder and plane.
The change of the gap rate cancels rather than being bounded in absolute value. -/
theorem signedHolderForcing_le_comparison (P : FrozenProfile) (A : VelocityApproximation)
    (j : Fin 3) (base : Bool) (W : PerturbationState) (ψ : ℝ^2 → ℝ)
    {U V : ℝ^2 → ℝ^2} {R S : ℝ^2 → ℝ} (x z : ℝ^2) {N₁ N₃ : ℝ}
    (h₁ : (holderScale j : ℝ) *
      |(holderWeightTransport j (U - V) x * (W.component j x * holderWeight j x) -
        holderWeightTransport j (U - V) z * (W.component j z * holderWeight j z)) *
        holderGap j (x - z)| ≤ N₁)
    (h₃ : (holderScale j : ℝ) * holderGap j (x - z) *
      |(R x - S x) * holderWeight j x - (R z - S z) * holderWeight j z| ≤ N₃) :
    (holderScale j : ℝ) * |P.signedHolderForcing A j base U W ψ R x z| ≤
      (holderScale j : ℝ) * |P.signedHolderForcing A j base V W ψ S x z| + N₁ + N₃ := by
  have hμ := holderScale_nonneg j
  let T := (holderWeightTransport j (U - V) x * (W.component j x * holderWeight j x) -
    holderWeightTransport j (U - V) z * (W.component j z * holderWeight j z)) * holderGap j (x - z)
  let Q := (R x - S x) * holderWeight j x - (R z - S z) * holderWeight j z
  have he : P.signedHolderForcing A j base U W ψ R x z =
      P.signedHolderForcing A j base V W ψ S x z + T + Q * holderGap j (x - z) := by
    unfold signedHolderForcing T Q
    linear_combination P.holderForcing_sub_holderForcing A j base U V W ψ R S x z
  rw [he]
  let L := P.signedHolderForcing A j base V W ψ S x z
  have htri : |L + T + Q * holderGap j (x - z)| ≤ |L| + |T| + |Q * holderGap j (x - z)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have ht := mul_le_mul_of_nonneg_left htri hμ
  rw [abs_mul Q _, abs_of_nonneg (holderGap_nonneg j _)] at ht
  change (holderScale j : ℝ) * |L + T + Q * holderGap j (x - z)| ≤ _ * |L| + N₁ + N₃
  change (holderScale j : ℝ) * |T| ≤ N₁ at h₁
  change (holderScale j : ℝ) * holderGap j (x - z) * |Q| ≤ N₃ at h₃
  linarith only [ht, h₁, h₃]

/-- The corrected forcing needs only the increment of the assembled residual. In particular
the profile and residual operator need not have separate budgets on either leg of a rectangle. -/
theorem signedHolderForcing_le_of_assembledEdge (P : FrozenProfile) (A : VelocityApproximation)
    (j : Fin 3) (base : Bool) (W₁ W₂ : PerturbationState) (ψ : ℝ^2 → ℝ)
    {U : VelocityComponent → ℝ^2 → ℝ} {c : ℝ} {R Q : ℝ^2 → ℝ} {x z : ℝ^2}
    (hR : ∀ y ∈ ({x, z} : Set (ℝ^2)), R y - (P.modifiedBadTerm A W₁ ψ).component j y =
      (stretchTerm U c W₁).component j y + (jetCorrectedVelocityTerm U c W₂).component j y + Q y) :
    let edge := fun f : ℝ^2 → ℝ ↦ f x * holderWeight j x - f z * holderWeight j z
    let gap := holderGap j (x - z)
    let μ := (holderScale j : ℝ)
    let T := edge (fun y ↦ holderWeightTransport j (velocityField U) y * W₁.component j y) * gap
    let S := (stretchTerm U c W₁).component j
    let J := (jetCorrectedVelocityTerm U c W₂).component j
    μ * |P.signedHolderForcing A j base (velocityField U) W₁ ψ R x z| ≤
      μ * |P.linearHolderForcing A j base W₁ ψ x z| + μ * |T| + μ * gap * |edge S| +
        μ * gap * |edge J| + μ * gap * |edge Q| := by
  intro edge gap μ T S J
  let L := P.linearHolderForcing A j base W₁ ψ x z
  have he : P.signedHolderForcing A j base (velocityField U) W₁ ψ R x z =
      L + T + (edge S + edge J + edge Q) * gap := by
    unfold signedHolderForcing holderForcing holderNonlinearForcing
    dsimp only
    rw [hR x (by simp), hR z (by simp)]
    dsimp [L, T, edge, gap, S, J]; ring
  rw [he]
  have hμ : 0 ≤ μ := holderScale_nonneg j
  have hg : 0 ≤ gap := holderGap_nonneg ..
  have hedge := (abs_add_le (edge S + edge J) (edge Q)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  have htri := (abs_add_le (L + T) ((edge S + edge J + edge Q) * gap)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul (edge S + edge J + edge Q) gap, abs_of_nonneg hg] at htri
  change μ * _ ≤ μ * |L| + _ + _ + _ + _
  linarith only [mul_le_mul_of_nonneg_left htri hμ,
    mul_le_mul_of_nonneg_left hedge (mul_nonneg hμ hg)]


/-- Four table entries pay the five forcing pieces without an absolute gap-rate charge. Apply this
to `Dominates` for either the planar table or the cylinder's relaxed table. -/
theorem signedHolderForcing_le_of_dominates (P : FrozenProfile) (A : VelocityApproximation)
    (j : Fin 3) (base : Bool) (W₁ W₂ : PerturbationState) (ψ : ℝ^2 → ℝ)
    {U : VelocityComponent → ℝ^2 → ℝ} {c : ℝ} {R F G : ℝ^2 → ℝ} {x z : ℝ^2}
    {bh : NonlinearHolderBudget} (hd : bh.Dominates U c W₁ W₂ F G j x z)
    (hR : ∀ y ∈ ({x, z} : Set (ℝ^2)), R y - (P.modifiedBadTerm A W₁ ψ).component j y =
      (stretchTerm U c W₁).component j y + (jetCorrectedVelocityTerm U c W₂).component j y +
        F y - G y) :
    (holderScale j : ℝ) * |P.signedHolderForcing A j base (velocityField U) W₁ ψ R x z| ≤
      (holderScale j : ℝ) * |P.linearHolderForcing A j base W₁ ψ x z| +
        bh.transport j x z + bh.stretch j x z + bh.finiteRank j x z +
        bh.residualPair j x z := by
  let edge := fun f : ℝ^2 → ℝ ↦ f x * holderWeight j x - f z * holderWeight j z
  let Q := fun y ↦ F y - G y
  have hQ : edge Q = edge F - edge G := by dsimp [edge, Q]; ring
  have hμg := mul_nonneg (holderScale_nonneg j) (holderGap_nonneg j (x - z))
  have h := P.signedHolderForcing_le_of_assembledEdge A j base W₁ W₂ ψ (Q := Q)
    (U := U) (c := c) (x := x) (z := z) (fun y hy ↦ (hR y hy).trans (by dsimp [Q]; ring))
  dsimp only at h
  apply h.trans
  have hT := hd.transport
  simp only [← mul_assoc] at hT
  have he : (holderScale j : ℝ) * holderGap j (x - z) * |edge Q| ≤
      bh.residualPair j x z := by
    rw [hQ]
    exact (mul_le_mul_of_nonneg_left (abs_sub _ _) hμg).trans
      ((mul_add ..).le.trans hd.residualPair)
  exact (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hT) hd.stretch) hd.finiteRank)
    he).trans_eq (by ring)


end FrozenProfile

/-- For the actual planar split, the ordered-table row at the chosen base is exactly the
    corrected energy-component row, with the same velocity, tendency, scale and margin. -/
theorem SplitHistory.signedHolderRow_iff_component {P : FrozenProfile} {D : FiniteRankData}
    (S : SplitHistory P D) (B : Budgets D) (j : Fin 3) (q : ℝ^2 × ℝ^2) (t E M ε : ℝ) :
    P.SignedHolderRow D.approx j (B.stability.holderBase j q.1 q.2) (S.velocity t) (S.remainder t)
      (S.remainderStream t) (fun y ↦ S.holderForcing j y t) q.1 q.2 E M ε ↔
    let c := EnergyComponent.holder j
    let g := P.holderGapCorrection j (S.velocity t) q.1 q.2
    let cost := c.scale * |S.componentForcing B c q t -
      g * c.value (S.remainder t) (S.perturbation t) q|
    cost ≤ M ∧ cost ≤ (P.componentDamping D B c q t - g) * E - ε := Iff.rfl

/-- The forcing left at an ordered pair after the whole gap correction has been removed. -/
def NonlinearHolderBudget.correctedCost (bh : NonlinearHolderBudget) (j : Fin 3) (x z : ℝ^2)
    (linear : ℝ) : ℝ :=
  linear + bh.transport j x z + bh.stretch j x z + bh.finiteRank j x z +
    bh.residualPair j x z

/-- Upper bound on the change in gap rate. On a tied coordinate the numerical transverse
increment caps the possible loss; a favorable change need not be small in absolute value. -/
def FrozenProfile.signedGapLoss (P : FrozenProfile) (j : Fin 3) (x z b : ℝ^2) : ℝ :=
  holderGapRateModulus j (x - z) (WithLp.toLp 2 fun k ↦ if (x - z) k = 0 then
    min |(P.numericalTransport x - P.numericalTransport z) k| (b k) else b k)

/-- A componentwise budget for the actual velocity increments bounds the signed damping loss. -/
theorem FrozenProfile.holderGapCorrection_le_signedGapLoss (P : FrozenProfile) (j : Fin 3)
    (U : ℝ^2 → ℝ^2) (x z b : ℝ^2) (hb : ∀ k, |(U x - U z) k| ≤ b k) :
    P.holderGapCorrection j U x z ≤ P.signedGapLoss j x z b := by
  unfold FrozenProfile.holderGapCorrection
  rw [show P.numericalTransport x + U x - (P.numericalTransport z + U z) =
    (P.numericalTransport x - P.numericalTransport z) + (U x - U z) by abel]
  exact holderGapRate_add_sub_le_signed j _ _ _ _ hb

/-- Relax the clipped envelope itself, not merely a rate attained by one velocity increment. -/
theorem holderGapRateModulus_clipped_relax (j : Fin 3) (h d b err : ℝ^2)
    {q : ℝ} (hq : 1 ≤ q) (hb : ∀ k, 0 ≤ b k) (herr : ∀ k, 0 ≤ err k) :
    holderGapRateModulus j h (WithLp.toLp 2 fun k ↦ if h k = 0 then
      min |d k| (q * b k + err k) else q * b k + err k) ≤
      q * holderGapRateModulus j h (WithLp.toLp 2 fun k ↦
        if h k = 0 then min |d k| (b k) else b k) + holderGapRateModulus j h err := by
  have hq0 := zero_le_one.trans hq
  let loss : ℝ^2 := WithLp.toLp 2 fun k ↦ if h k = 0 then min |d k| (b k) else b k
  have hl (k) : 0 ≤ loss k := by dsimp [loss]; split <;> positivity [hb k]
  let total : ℝ^2 := WithLp.toLp 2 fun k ↦ q * b k + err k
  let clipped : ℝ^2 := WithLp.toLp 2 fun k ↦ if h k = 0 then min |d k| (total k) else total k
  have hc (k) : |clipped k| ≤ (q • loss + err) k := by
    have ht : 0 ≤ total k := add_nonneg (mul_nonneg hq0 (hb k)) (herr k)
    change |if h k = 0 then min |d k| (total k) else total k| ≤
      q * (if h k = 0 then min |d k| (b k) else b k) + err k
    split_ifs
    · rw [abs_of_nonneg (le_min (abs_nonneg _) ht), mul_min_of_nonneg _ _ hq0, ← min_add_add_right]
      have hd : |d k| ≤ q * |d k| := le_mul_of_one_le_left (abs_nonneg _) hq
      exact le_min ((min_le_left ..).trans (hd.trans (le_add_of_nonneg_right (herr k))))
        (min_le_right ..)
    · exact (abs_of_nonneg ht).le
  refine (holderGapRateModulus_le_of_abs_le j h (e := clipped) (hc 0) (hc 1)).trans ?_
  change _ ≤ q * holderGapRateModulus j h loss + _
  simp only [holderGapRateModulus, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    abs_of_nonneg (add_nonneg (mul_nonneg hq0 (hl _)) (herr _)), abs_of_nonneg (hl _),
    abs_of_nonneg (herr _)]
  exact le_of_eq (by ring)

/-- Relaxing the planar velocity increments by `q ≥ 1` and adding a cylinder discrepancy
costs at most `q` times the signed planar loss plus the discrepancy's ordinary modulus. -/
theorem holderGapRate_add_sub_le_signed_relax (j : Fin 3) (h d e b err : ℝ^2)
    {q : ℝ} (hq : 1 ≤ q) (hb : ∀ k, 0 ≤ b k) (herr : ∀ k, 0 ≤ err k)
    (he : ∀ k, |e k| ≤ q * b k + err k) :
    FrozenProfile.holderGapRate j h (d + e) - FrozenProfile.holderGapRate j h d ≤
      q * holderGapRateModulus j h (WithLp.toLp 2 fun k ↦
        if h k = 0 then min |d k| (b k) else b k) + holderGapRateModulus j h err := by
  exact (holderGapRate_add_sub_le_signed j h d e (WithLp.toLp 2 fun k ↦ q * b k + err k) he).trans
    (holderGapRateModulus_clipped_relax j h d b err hq hb herr)

/-- Growth of the clipped envelope itself, independently of an increment attaining it. -/
theorem FrozenProfile.signedGapLoss_smul_le (P : FrozenProfile) (j : Fin 3) (x z b : ℝ^2)
    {r : ℝ} (hr : 1 ≤ r) (hb : ∀ k, 0 ≤ b k) :
    P.signedGapLoss j x z (r • b) ≤ r * P.signedGapLoss j x z b := by
  have hzero : holderGapRateModulus j (x - z) 0 = 0 := by
    simp [holderGapRateModulus, PiLp.zero_apply]
  simpa only [signedGapLoss, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hzero, add_zero] using
    holderGapRateModulus_clipped_relax j (x - z) (P.numericalTransport x - P.numericalTransport z)
      b 0 hr hb (fun _ ↦ le_rfl)

/-- A single signed planar margin pays the coefficient relaxation and all three cylinder
discrepancies. The constant rows and the clipped gap cost are not charged quadratically. -/
theorem NonlinearHolderBudget.signedRow_relax (bh : NonlinearHolderBudget) (P : FrozenProfile)
    (j : Fin 3) (x z : ℝ^2) {r E H D M ε J Δ : ℝ} (hr : 1 ≤ r) (hE : 0 ≤ E)
    (hb : ∀ k, 0 ≤ bh.velocityIncrement x z k) (hcap : bh.correctedCost j x z H ≤ M)
    (hmargin : bh.correctedCost j x z H ≤
      (D - P.signedGapLoss j x z (bh.velocityIncrement x z)) * E - ε) :
    let A := (r - 1) * (bh.transport j x z + bh.stretch j x z + bh.residualPair j x z) +
      (r ^ 2 - 1) * bh.finiteRank j x z
    let loss := P.signedGapLoss j x z (bh.velocityIncrement x z)
    let cost := (bh.relax r).correctedCost j x z H + J
    cost ≤ M + A + J ∧ cost ≤
      (D - (P.signedGapLoss j x z ((bh.relax r).velocityIncrement x z) + Δ)) * E -
      (ε - A - J - ((r - 1) * loss + Δ) * E) := by
  intro A loss cost
  have hid : (bh.relax r).correctedCost j x z H = bh.correctedCost j x z H + A := by
    dsimp [correctedCost, relax, A]; ring
  have hg := mul_le_mul_of_nonneg_right (P.signedGapLoss_smul_le j x z _ hr hb) hE
  dsimp only [cost]
  rw [hid]
  refine ⟨by linarith only [hcap], ?_⟩
  change _ ≤ (D - (P.signedGapLoss j x z (r • bh.velocityIncrement x z) + Δ)) * E -
    (ε - A - J - ((r - 1) * P.signedGapLoss j x z (bh.velocityIncrement x z) + Δ) * E)
  linarith only [hmargin, hg]

/-- A uniform upper bound on the numerical damping converts a single signed margin into both
a forcing cap and a relaxed margin, with no separate cap on finite rank or clipped loss. -/
theorem NonlinearHolderBudget.signedRow_relax_of_damping_le (bh : NonlinearHolderBudget)
    (P : FrozenProfile) (j : Fin 3) (x z : ℝ^2) {r E H D U ε J Δ : ℝ} (hr : 1 ≤ r)
    (hE : 0 ≤ E) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (hT : 0 ≤ bh.transport j x z + bh.stretch j x z + bh.residualPair j x z)
    (hb : ∀ k, 0 ≤ bh.velocityIncrement x z k) (hU : D ≤ U)
    (hmargin : bh.correctedCost j x z H ≤
      (D - P.signedGapLoss j x z (bh.velocityIncrement x z)) * E - ε) :
    let cost := (bh.relax r).correctedCost j x z H + J
    cost ≤ r ^ 2 * (U * E) + J ∧ cost ≤
      (D - (P.signedGapLoss j x z ((bh.relax r).velocityIncrement x z) + Δ)) * E -
      (r ^ 2 * ε - (r ^ 2 - 1) * (U * E) - J - Δ * E) := by
  intro cost
  let L := P.signedGapLoss j x z (bh.velocityIncrement x z)
  let T := bh.transport j x z + bh.stretch j x z + bh.residualPair j x z
  let V := bh.finiteRank j x z
  have hL : 0 ≤ L := holderGapRateModulus_nonneg ..
  have hLE := mul_nonneg hL hE
  have hr₀ := zero_le_one.trans hr
  have hr₂ : 0 ≤ r ^ 2 - r := by nlinarith only [mul_nonneg hr₀ (sub_nonneg.mpr hr)]
  have hr₁ : 0 ≤ r ^ 2 - 1 := by linarith only [hr₂, hr]
  have hrel : P.signedGapLoss j x z ((bh.relax r).velocityIncrement x z) * E ≤ r * L * E :=
    mul_le_mul_of_nonneg_right (P.signedGapLoss_smul_le j x z _ hr hb) hE
  have hrow : H + T + V + L * E ≤ D * E - ε := by
    dsimp only [NonlinearHolderBudget.correctedCost] at hmargin
    dsimp only [T, V, L]; linarith only [hmargin]
  have hcost : cost = H + r * T + r ^ 2 * V + J := by
    dsimp [cost, T, V, correctedCost, relax]; ring
  have htotal : H + r * T + r ^ 2 * V + r * L * E ≤ r ^ 2 * (D * E - ε) := by
    nlinarith only [mul_le_mul_of_nonneg_left hrow (sq_nonneg r), mul_nonneg hr₁ hH,
      mul_nonneg hr₂ hT, mul_nonneg hr₂ hLE]
  have hd := mul_le_mul_of_nonneg_right hU hE
  rw [hcost]
  constructor
  · nlinarith only [htotal, mul_nonneg hr₀ hLE, mul_nonneg (sq_nonneg r) hε,
      mul_le_mul_of_nonneg_left hd (sq_nonneg r)]
  · nlinarith only [htotal, hrel, mul_le_mul_of_nonneg_left hd hr₁]

open Filter Topology in
/-- Uniform positive slack survives small discrepancies when there are finitely many rows. -/
theorem eventually_signedRow_cap_margin {α ι : Type*} [Finite ι] {l : Filter α}
    {r Δ : α → ℝ} {J : ι → α → ℝ} (hr : Tendsto r l (𝓝 1))
    (hΔ : Tendsto Δ l (𝓝 0)) (hJ : ∀ j, Tendsto (J j) l (𝓝 0))
    {U E ε M η : ℝ} (hM : U * E < M) (hη : η < ε) :
    ∀ᶠ u in l, ∀ j, r u ^ 2 * (U * E) + J j u < M ∧
      η < r u ^ 2 * ε - (r u ^ 2 - 1) * (U * E) - J j u - Δ u * E := by
  apply eventually_all.2
  intro j
  have hcap : Tendsto (fun u ↦ r u ^ 2 * (U * E) + J j u) l (𝓝 (U * E)) := by
    simpa using ((hr.pow 2).mul_const (U * E)).add (hJ j)
  have hslack : Tendsto (fun u ↦ r u ^ 2 * ε - (r u ^ 2 - 1) * (U * E) - J j u - Δ u * E)
      l (𝓝 ε) := by
    simpa using ((((hr.pow 2).mul_const ε).sub (((hr.pow 2).sub_const 1).mul_const (U * E))).sub
      (hJ j)).sub (hΔ.mul_const E)
  exact (hcap.eventually_lt_const hM).and (hslack.eventually_const_lt hη)

end Boussinesq.BoundaryBlowup
