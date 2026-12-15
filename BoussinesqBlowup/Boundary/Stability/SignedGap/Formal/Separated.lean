module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Forcing
public import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance
import BoussinesqBlowup.Boundary.Stability.BudgetNonneg
public import Upstream.PDEAtlas.Analysis.Approximation.DisplacementChart

/-!
# Damping of a separated pair on a common direction bin

## Motivation
How do the angular tests bound the full numerical and perturbative transport in (D.16)?

## The idea
Normalize by the longest displacement coordinate. Bound its norm at the upper bin corner
and both logarithmic derivatives at the lower one, then add the two velocity charges.

## Main results
* `separatedGapPrice_le_of_chart` (all): two lists of adjacent bins bound the common price.
* `FrozenProfile.signedHolderRow_of_separated_caps` (all): the physical signed row follows
  from the base damping, the full velocity charge and the nondamping forcing at that pair.

## Relations
Uses `holderGapRate_le_of_joint_velocity`; feeds
`SplitHistory.IsSplit.energy_lt_of_ordered_physical_rows`.

## What stays open
Cell enclosures, the exact coefficient comparisons and the remaining forcing are inputs.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Real PDE.Analysis

/-- The displacement norm cancels the inverse homogeneity of the logarithmic rate. -/
theorem holderGapRateModulus_mul_norm_smul (j : Fin 3) (u L : ℝ^2) {s : ℝ} (hs : 0 < s) :
    holderGapRateModulus j (s • u) L * ‖s • u‖ = holderGapRateModulus j u L * ‖u‖ := by
  have root (x y q : ℝ) : √(s * x + q * (s * y)) = √s * √(x + q * y) := by
    rw [← Real.sqrt_mul hs.le]; congr 1; ring
  have denom (a b q : ℝ) : √s * a + q * (√s * b) = √s * (a + q * b) := by ring
  simp only [holderGapRateModulus, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs, root,
    denom, norm_smul, Real.norm_eq_abs, div_eq_mul_inv, mul_inv_rev]
  rw [show s * ‖u‖ = (√s * √s) * ‖u‖ by rw [Real.mul_self_sqrt hs.le]]
  field_simp [(Real.sqrt_pos.2 hs).ne']

/-- In a bin the reciprocal factors decrease and the positive denominator increases. -/
theorem holderGapRateModulus_antitone_on_bin (j : Fin 3) (u lower L : ℝ^2)
    (hA : 0 < |lower 0| + (holderGapCoeff j 0 : ℝ) * |lower 1|)
    (hB : 0 < |lower 1| + (holderGapCoeff j 1 : ℝ) * |lower 0|)
    (hl : ∀ k, |lower k| ≤ |u k|) :
    holderGapRateModulus j u L ≤ holderGapRateModulus j lower L := by
  have hq0 := (holderGapCoeff_pos j 0).le
  have hq1 := (holderGapCoeff_pos j 1).le
  have hq2 := (holderGapCoeff_pos j 2).le
  have ha := Real.sqrt_le_sqrt (add_le_add (hl 0) (mul_le_mul_of_nonneg_left (hl 1) hq0))
  have hb := Real.sqrt_le_sqrt (add_le_add (hl 1) (mul_le_mul_of_nonneg_left (hl 0) hq1))
  have hap := Real.sqrt_pos.2 hA
  have hbp := Real.sqrt_pos.2 hB
  have frac {a b c : ℝ} (hab : a ≤ b) (ha : 0 < a) (hc : 0 ≤ c) : c / (2*b) ≤ c / (2*a) :=
    div_le_div_of_nonneg_left hc (by positivity) (by linarith)
  unfold holderGapRateModulus
  dsimp only
  apply div_le_div₀ _ _ (by positivity) (add_le_add ha (mul_le_mul_of_nonneg_left hb hq2))
  · positivity
  · exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add (frac ha hap zero_le_one)
      (frac hb hbp (mul_nonneg hq2 hq1))) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (add_le_add (frac ha hap hq0) (frac hb hbp hq2)) (abs_nonneg _))

/-- A cover by signed, rescaled boxes bounds the supremum by a single cost per box. -/
theorem separatedGapPrice_le_of_bins {ι : Type*} (j : Fin 3) (L : ℝ^2) (lo hi : ι → ℝ^2)
    (positive : ∀ i, lo i ≠ 0)
    (cover : ∀ h : ℝ^2, h ≠ 0 → ∃ (i : ι) (s : ℝ) (u : ℝ^2), 0 < s ∧ h = s • u ∧
      (∀ k, |lo i k| ≤ |u k|) ∧ (∀ k, |u k| ≤ |hi i k|))
    {bound : ℝ} (cost : ∀ i, holderGapRateModulus j (lo i) L * ‖hi i‖ ≤ bound) :
    separatedGapPrice j L ≤ bound := by
  have : Nonempty {h : ℝ^2 // h ≠ 0} := by
    exact ⟨⟨!₂[1, 0], by intro h; have := congrArg (· 0) h; norm_num at this⟩⟩
  apply ciSup_le
  rintro ⟨h, hh⟩
  obtain ⟨i, s, u, hs, rfl, hl, hu⟩ := cover h hh
  change holderGapRateModulus j (s • u) L * ‖s • u‖ ≤ bound
  rw [holderGapRateModulus_mul_norm_smul j u L hs]
  have hn : ‖u‖ ≤ ‖hi i‖ := by
    calc ‖u‖ = √(∑ k, |u k| ^ 2) := by simp [EuclideanSpace.norm_eq, Real.norm_eq_abs]
         _ ≤ √(∑ k, |hi i k| ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦
           pow_le_pow_left₀ (abs_nonneg _) (hu k) 2)
         _ = ‖hi i‖ := by simp [EuclideanSpace.norm_eq, Real.norm_eq_abs]
  exact (mul_le_mul (holderGapRateModulus_antitone_on_bin j u (lo i) L
    (holderGap_radicands_pos j (positive i)).1 (holderGap_radicands_pos j (positive i)).2 hl) hn
    (norm_nonneg _) (holderGapRateModulus_nonneg ..)).trans (cost i)

/-- A bound on each of the two chart lists, formed from one set of knots, bounds the full
direction price. The lower corner is never zero, including in the first bin. -/
theorem separatedGapPrice_le_of_chart {n : ℕ} (j : Fin 3) (L : ℝ^2) {knots : Fin (n + 2) → ℝ}
    (hm : Monotone knots) (hfirst : knots 0 = 0) (hlast : knots (Fin.last (n + 1)) = 1)
    {bound : ℝ} (cost : ∀ (chart : Bool) (i : Fin (n + 1)),
      holderGapRateModulus j (directionCorner chart (knots i.castSucc)) L *
      ‖directionCorner chart (knots i.succ)‖ ≤ bound) : separatedGapPrice j L ≤ bound := by
  apply separatedGapPrice_le_of_bins (ι := Bool × Fin (n + 1)) j L
    (fun idx ↦ directionCorner idx.1 (knots idx.2.castSucc))
    (fun idx ↦ directionCorner idx.1 (knots idx.2.succ))
  · rintro ⟨chart, i⟩ heq
    cases chart with
    | false => have := congrArg (· 1) heq; simp [directionCorner] at this
    | true => have := congrArg (· 0) heq; simp [directionCorner] at this
  · exact fun _ hh ↦ exists_direction_bin hm hfirst hlast hh
  · exact fun idx ↦ cost idx.1 idx.2

/-- A base damping price and the full velocity price on a separated pair imply the physical
signed (D.16) row from the observed forcing and signed margin. There is no extra perturbation
gap charge. -/
theorem FrozenProfile.signedHolderRow_of_separated_caps (P : FrozenProfile)
    (A : VelocityApproximation)
    (j : Fin 3) (base : Bool) (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ)
    {x z L : ℝ^2} (hxz : x ≠ z) {E rate forcing gap margin : ℝ} (hE : 0 ≤ E)
    (vel : ∀ k, |(P.numericalVelocity x + U x - (P.numericalVelocity z + U z)) k| ≤ L k * ‖x - z‖)
    (hgap : separatedGapPrice j L ≤ gap)
    (hd : P.dampingCoefficient j (holderWeight j) (if base then x else z) ≤ rate)
    (hc : (holderScale j : ℝ) * |P.signedHolderForcing A j base U W ψ R x z| ≤ forcing * E)
    (hm : margin ≤ -(rate - P.spatialRate / 2 + gap) - forcing) :
    P.SignedHolderRow A j base U W ψ R x z E (forcing * E) (margin * E) := by
  have hr := holderGapRate_le_of_joint_velocity j (sub_ne_zero.mpr hxz) P.spatialRate vel
  have movement : P.numericalTransport x + U x - (P.numericalTransport z + U z) =
      P.spatialRate • (x-z) + (P.numericalVelocity x + U x - (P.numericalVelocity z + U z)) := by
    simp only [numericalTransport, smul_sub]; abel
  refine ⟨hc, hc.trans ?_⟩
  rw [← sub_mul]
  apply mul_le_mul_of_nonneg_right _ hE
  unfold holderDampingCoefficient holderGapCorrection
  rw [movement]
  linarith only [hr, hgap, hd, hm]

end Boussinesq.BoundaryBlowup
