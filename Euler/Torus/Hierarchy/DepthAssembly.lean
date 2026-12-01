/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyDepthAssembly.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.LevelBounds
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Sums over the levels, and the remainder at the depth

The bounds of the single levels are summed here over the whole expansion.
`TorusEuler.hierarchySeminorm_velocity_sums` says that if every level `1 ≤ p ≤ P` satisfies
`TorusEuler.HierarchyLevelBound` with the constant `C`, then the oscillatory part
`∑_{p ≤ P} (V_p + C_p)` is at most `2 P C loss² freq^{-5/4}` and the sum of the means at most
`P C loss⁶ freq^{-5/2}`. `TorusEuler.hierarchySeminorm_remainder_le` bounds the remainder `R_P` by a
multiple of `freq^{-5/4 - 2P/3}`, from bounds for its terms, if `loss · freq^{-1/12} ≤ 1`.
`Euler.Torus.Hierarchy.PhysicalVelocityBounds` and `Euler.Torus.Hierarchy.DepthTail` use them.

## Motivation

What do the bounds of the single levels give for the whole expansion? Theorem 5.6 of the paper
(Section 5.5) ends with two statements about sums: the bounds (5.37) for the oscillatory part
`W_osc` and for the sum of the means, and the bound (5.38) for the remainder `R_P`. This module
proves the summation and the bound of the depth remainder for the measured finite hierarchy, with
abstract operators and seminorms. The sums give the size of the velocity that a step of the
construction of Theorem 1.1 adds (Lemma 5.8) and the error of the gradient at the origin
(Lemma 5.9). The remainder is the part of the residual that the depth of the expansion makes
small.

## The idea

A seminorm of a finite sum is at most the sum of the seminorms. For `W_osc` each of the `P`
levels contributes at most the bound of level one, `freq^{-5/4}`. Without the leading wave `V_1`
each term is at most the bound of level two, `freq^{-23/12}`: the divergence correction of level
one has the smaller exponent `-9/4`. Each mean is at most the bound of level two,
`freq^{-5/2}`.

For the remainder, every term has an exponent of `freq` that is below the exponent
`-5/4 - 2P/3` of level `P + 1` by at least `1/12`. This spare power absorbs the loss in each term,
by the condition `loss · freq^{-1/12} ≤ 1`. So the bound for the remainder contains the number of
its terms and no power of the parent bound.

## Main results

* **lemma** `TorusEuler.hierarchySeminorm_velocity_sums`: for all operators, profiles and
  seminorms, `P ≥ 1`, `freq ≥ 1` and `loss ≥ 1`: if every level `1 ≤ p ≤ P` satisfies
  `TorusEuler.HierarchyLevelBound` at the order `n` with the constant `C`, then, with `W n` the
  weighted and `U n` the unweighted seminorm of the table,
  `W n (∑_{p ≤ P} (V_p + C_p)) ≤ 2 P C loss² freq^{-5/4}`,
  `W n (∑_{p ≤ P} (V_p + C_p) - V_1) ≤ 2 P C loss² freq^{-23/12}` and
  `U n (∑_{2 ≤ p ≤ P} B_p) ≤ P C loss⁶ freq^{-5/2}`.
* **lemma** `TorusEuler.hierarchySeminorm_remainder_le`: for all operators, profiles and every
  seminorm `N`, with `freq ≥ 1` and `loss · freq^{-1/12} ≤ 1`: if the linear term of level `P + 1`
  and each product of the remainder are at most `C · loss` times `freq` to the exponent of its
  kind, then `N (R_P) ≤ C (1 + n₀ + 2 n₁) freq^{-5/4 - 2P/3}`, where `n₀` and `n₁` are the numbers
  of pairs of label and of phase advections above the depth.
* **lemma** `TorusEuler.hierarchySeminorm_sum_le`: a seminorm of a finite sum is at most the sum
  of the seminorms of its terms.

## Relations

The bounds of the levels are `TorusEuler.HierarchyLevelBound`, for the table
`TorusEuler.HierarchyMeasuredLevels.ofProfiles` (`Euler.Torus.Hierarchy.LevelBounds`).
`hierarchySeminorm_remainder_le` is `TorusEuler.norm_hierarchy_tail_model`
(`Euler.Torus.Hierarchy.Exponents`) for a seminorm and for the remainder
`TorusEuler.HierarchyOperators.remainder`. `hierarchySeminorm_velocity_sums` is used in
`Euler.Torus.Hierarchy.PhysicalVelocityBounds` for the norms of Appendix D (theorem
`velocityProfileSums_of_actualLevels` there), `hierarchySeminorm_remainder_le` in
`Euler.Torus.Hierarchy.DepthTail`, and `hierarchySeminorm_sum_le` in
`Euler.Torus.Terminal.HierarchyTime`.

## What stays open

The bounds of the levels are hypotheses; they are the conclusion of the induction in
`Euler.Torus.Hierarchy.LevelBounds`. The bounds for the single terms of the remainder are
hypotheses as well; `Euler.Torus.Hierarchy.DepthTail` derives them from the bounds of the levels
and from the product inequalities.
-/

@[expose] public section

namespace TorusEuler

section ProfileSums

variable {E Q : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Q] [Module ℝ Q]

/-- A seminorm of a finite sum is at most the sum of the seminorms of its terms.

Statement: for a seminorm `N` on a real vector space, a finite set `s` and a family `f`,
`N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i)`. The sums over the levels and over the pairs of the
expansion are bounded with it. The proof is the triangle inequality for the seminormed group that
`N` defines. -/
theorem hierarchySeminorm_sum_le {ι : Type*} (N : Seminorm ℝ E)
    (s : Finset ι) (f : ι → E) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  exact norm_sum_le s f

/-- The same bound for the exact remainder in a finite-order profile seminorm.

Statement: let `N` be a seminorm on the velocity profiles, `freq ≥ 1`, `loss, C ≥ 0` and
`loss · freq^{-1/12} ≤ 1`. Suppose that `N` of the linear term `(∂ₜ + M)C_P + d𝗽_P` is at most
`C loss freq^{-9/4 - 2(P-1)/3}`, that each label advection `(Z_i·d)Z_j` of the remainder is at most
`C loss` times `freq` to the sum of the oscillatory exponents of `i` and `j`, and that each phase
advection by a correction or by a mean is at most `C loss freq^{3/2}` times `freq` to the sum of
the exponents of its two factors. Then
`N (R_P) ≤ C (1 + n₀ + 2 n₁) freq^{-5/4 - 2P/3}`, with `n₀` and `n₁` the numbers of pairs of the two
kinds. This is the form of (5.38) in which `Euler.Torus.Hierarchy.DepthTail` proves the bound for
the remainder. It is `norm_hierarchy_tail_model` with the seminorm `N` as the norm. -/
theorem hierarchySeminorm_remainder_le (A : HierarchyOperators E Q)
    (u : HierarchyProfiles E Q) (P : ℕ) (N : Seminorm ℝ E)
    {freq loss C : ℝ} (hf : 1 ≤ freq) (hL : 0 ≤ loss) (hC : 0 ≤ C)
    (hsmall : loss * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (hlinear : N (A.material (u.C P) + A.labelGrad (u.p P)) ≤
      C * (loss * freq ^ hierarchyCompletionExponent P))
    (hslow : ∀ ij ∈ hierarchyTailPairs P 0, N (A.labelProduct u ij) ≤
      C * (loss * freq ^ (hierarchyOscExponent ij.1 + hierarchyOscExponent ij.2)))
    (hfastCompletion : ∀ ij ∈ hierarchyTailPairs P 1, N (A.completionPhaseProduct u ij) ≤ C *
      (loss * freq ^ (3 / 2 + hierarchyCompletionExponent (ij.1 - 1) + hierarchyOscExponent ij.2)))
    (hfastMean : ∀ ij ∈ hierarchyTailPairs P 1, N (A.meanPhaseProduct u ij) ≤ C *
      (loss * freq ^ (3 / 2 + hierarchyInductiveMeanExponent ij.1 + hierarchyOscExponent ij.2))) :
    N (A.remainder u P) ≤ C *
      (1 + ((hierarchyTailPairs P 0).card : ℝ) + 2 * ((hierarchyTailPairs P 1).card : ℝ)) *
        freq ^ hierarchyOscExponent (P + 1) := by
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  exact norm_hierarchy_tail_model P (A.material (u.C P) + A.labelGrad (u.p P))
    (A.labelProduct u) (A.completionPhaseProduct u) (A.meanPhaseProduct u)
    hf hL hC hsmall hlinear hslow hfastCompletion hfastMean

set_option maxHeartbeats 1000000 in
/-- The finite hierarchy bounds give the total oscillation, the corrections
beyond the primary velocity, and the total mean at their respective rates.

Statement: let `P ≥ 1`, `freq ≥ 1`, `loss ≥ 1`, `C ≥ 0`, and let every level `1 ≤ p ≤ P` of the
table of the profiles `u`, measured with the unweighted seminorms `v m` and the weighted seminorms
`w m`, satisfy `HierarchyLevelBound` at the order `n` with the constant `C`. Then
`w n (∑_{p ≤ P} (V_p + C_p)) ≤ 2 P C loss² freq^{-5/4}`,
`w n (∑_{p ≤ P} (V_p + C_p) - V_1) ≤ 2 P C loss² freq^{-23/12}` and
`v n (∑_{2 ≤ p ≤ P} B_p) ≤ P C loss⁶ freq^{-5/2}`.

The first and the third bound are (5.37) of Theorem 5.6. The second is the bound for
`W_osc - V_1` that the proof of Lemma 5.9 uses for the gradient at the origin. The proof is the
triangle inequality over the levels, with each level bounded by the largest of its kind. -/
theorem hierarchySeminorm_velocity_sums (A : HierarchyOperators E Q) (u : HierarchyProfiles E Q)
    {P : ℕ} (hP : 1 ≤ P) (n : ℕ) (v w : ℕ → Seminorm ℝ E) (q : ℕ → Q → ℝ)
    (hq : ∀ m p, 0 ≤ q m p) (completionSwitch residual : E) {freq loss C : ℝ}
    (hf : 1 ≤ freq) (hL : 1 ≤ loss) (hC : 0 ≤ C)
    (hlevels : ∀ p ∈ Finset.Icc 1 P,
      HierarchyLevelBound (HierarchyMeasuredLevels.ofProfiles A u P completionSwitch residual freq
        (zero_le_one.trans hf) (fun m => v m) (fun m => w m) q
        (fun m => apply_nonneg (v m)) (fun m => apply_nonneg (w m)) hq) freq loss C n p) :
    let B := ((Finset.Icc 1 P).card : ℝ)
    let osc := ∑ p ∈ Finset.Icc 1 P, (u.V p + u.C p)
    w n osc ≤ 2 * B * C * loss ^ 2 * freq ^ (-5 / 4 : ℝ) ∧
    w n (osc - u.V 1) ≤ 2 * B * C * loss ^ 2 * freq ^ (-23 / 12 : ℝ) ∧
    v n (∑ p ∈ Finset.Icc 2 P, u.B p) ≤ B * C * loss ^ 6 * freq ^ (-5 / 2 : ℝ) := by
  classical
  intro B osc
  let S := Finset.Icc 1 P
  have hL₀ : 0 ≤ loss := zero_le_one.trans hL
  have hL₂ : loss ≤ loss ^ 2 := by nlinarith [mul_nonneg hL₀ (sub_nonneg.mpr hL)]
  -- the bounds of one level for `V_p` and `C_p`, with the loss raised to `loss²`
  have hV (p : ℕ) (hp : p ∈ S) : w n (u.V p) ≤ C * loss ^ 2 * freq ^ hierarchyOscExponent p := by
    have h := (hlevels p hp).osc
    change w n (u.V p) + freq * q n (u.p p) ≤ _ at h
    exact (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hf) (hq n (u.p p)))).trans
      (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL₂ hC) (by positivity)))
  have hC' (p : ℕ) (hp : p ∈ S) : w n (u.C p) ≤ C * loss ^ 2 * freq ^ hierarchyCompletionExponent p :=
    (hlevels p hp).completion
  have hpow {e e' : ℝ} (h : e ≤ e') : C * loss ^ 2 * freq ^ e ≤ C * loss ^ 2 * freq ^ e' :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hf h) (by positivity)
  -- every level is at most level one; every correction and every level `p ≥ 2` is at most
  -- level two
  have hV₁ (p : ℕ) (hp : p ∈ S) : w n (u.V p) ≤ C * loss ^ 2 * freq ^ (-5 / 4 : ℝ) := by
    have h := hierarchyOscExponent_antitone (Finset.mem_Icc.mp hp).1
    exact (hV p hp).trans (hpow (h.trans_eq (by norm_num [hierarchyOscExponent])))
  have hC₁ (p : ℕ) (hp : p ∈ S) : w n (u.C p) ≤ C * loss ^ 2 * freq ^ (-23 / 12 : ℝ) := by
    have h := hierarchyOscExponent_antitone (Finset.mem_Icc.mp hp).1
    norm_num [hierarchyOscExponent] at h
    exact (hC' p hp).trans (hpow (by unfold hierarchyCompletionExponent hierarchyOscExponent; linarith))
  have hC₀ (p : ℕ) (hp : p ∈ S) : w n (u.C p) ≤ C * loss ^ 2 * freq ^ (-5 / 4 : ℝ) :=
    (hC₁ p hp).trans (hpow (by norm_num))
  have h2 (p : ℕ) (hp : p ∈ S) (hp2 : 2 ≤ p) : w n (u.V p) ≤ C * loss ^ 2 * freq ^ (-23 / 12 : ℝ) := by
    have h := hierarchyOscExponent_antitone hp2
    exact (hV p hp).trans (hpow (h.trans_eq (by norm_num [hierarchyOscExponent])))
  have hosc : osc = ∑ p ∈ S, (u.V p + u.C p) := rfl
  refine ⟨?_, ?_, ?_⟩
  -- the oscillatory part
  · rw [hosc]
    calc
      _ ≤ ∑ p ∈ S, w n (u.V p + u.C p) := hierarchySeminorm_sum_le (w n) S _
      _ ≤ ∑ _p ∈ S, (2 * (C * loss ^ 2 * freq ^ (-5 / 4 : ℝ))) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [two_mul]
        exact (map_add_le_add (w n) _ _).trans (add_le_add (hV₁ p hp) (hC₀ p hp))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; change _ = 2 * (S.card : ℝ) * _ * _ * _; ring
  -- the oscillatory part without the leading wave
  · have hone : 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, hP⟩
    have hdiff : osc - u.V 1 = ∑ p ∈ S, ((if p = 1 then 0 else u.V p) + u.C p) := by
      rw [hosc, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [← Finset.sum_erase_add S u.V hone]
      have hs : (∑ p ∈ S, if p = 1 then 0 else u.V p) = ∑ p ∈ S.erase 1, u.V p := by
        rw [← Finset.sum_erase_add S (fun p => if p = 1 then 0 else u.V p) hone]
        simp only [ite_true, add_zero]
        exact Finset.sum_congr rfl (fun p hp => ite_eq_right (Finset.mem_erase.mp hp).1)
      rw [hs]
      abel
    rw [hdiff]
    calc
      _ ≤ ∑ p ∈ S, w n ((if p = 1 then 0 else u.V p) + u.C p) := hierarchySeminorm_sum_le (w n) S _
      _ ≤ ∑ _p ∈ S, (2 * (C * loss ^ 2 * freq ^ (-23 / 12 : ℝ))) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [two_mul]
        refine (map_add_le_add (w n) _ _).trans (add_le_add ?_ (hC₁ p hp))
        by_cases hep : p = 1
        · rw [ite_eq_left hep, map_zero]
          positivity
        · rw [ite_eq_right hep]
          exact h2 p hp (by have := (Finset.mem_Icc.mp hp).1; omega)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; change _ = 2 * (S.card : ℝ) * _ * _ * _; ring
  -- the sum of the means
  · have hsub : Finset.Icc 2 P ⊆ S := fun p hp =>
      Finset.mem_Icc.mpr ⟨(by omega : 1 ≤ 2).trans (Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2⟩
    calc
      _ ≤ ∑ p ∈ Finset.Icc 2 P, v n (u.B p) := hierarchySeminorm_sum_le (v n) _ _
      _ ≤ ∑ _p ∈ Finset.Icc 2 P, (C * loss ^ 6 * freq ^ (-5 / 2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have h := (hlevels p (hsub hp)).meanStrong
        refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hf ?_) (by positivity))
        unfold hierarchyMeanExponent
        have hc : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        linarith
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hn : ((Finset.Icc 2 P).card : ℝ) ≤ B := by
          change ((Finset.Icc 2 P).card : ℝ) ≤ (S.card : ℝ)
          exact_mod_cast Finset.card_le_card hsub
        exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)

end ProfileSums

end TorusEuler
