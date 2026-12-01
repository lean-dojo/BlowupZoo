/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyPhysicalSourceTerms.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ConcreteRecurrence
public import Euler.Torus.Hierarchy.SlowInteractionEstimates

/-!
# The bounds for the single terms of the sources, in the form of the recurrence

Each term of the sources of a level, a label advection or a phase advection, is bounded by the norms
of its factors at lower levels.
`TorusEuler.HierarchyTwistedProfile.actualMeasuredLevels_sourceTermBounds` collects the bounds into
the record `TorusEuler.HierarchySourceTermBounds`, with the constants `K L` for label advections and
`K L freq^(3/2)` for phase advections. It assumes caps for the scaled coframe `ℓ⁻¹ G` and the scaled
wave vector `h⁻¹ κ`, oscillations and corrections that vanish before `t₀`, `γ ≤ 1`, and four facts
that it passes on unchanged. `Euler.Torus.Hierarchy.SelectedRecurrence` uses the theorem.

## Motivation

The induction over the levels in Theorem 5.6 of the paper (Section 5.5) bounds the two sources of
level `p` term by term: the label advections `(Z_i·d)Z_j`, the advections of the phase
`(C_{i-1}·κ) ∂ₛY_j` and `(B_i·κ) ∂ₛY_j`, the three sums of the mean source, the linear term and
the residual of the parent. Which bound does each term have for the operators of an actual
parent? This module collects the advection estimates (5.39) of the paper for these operators
into the one record that the recurrence between the norms of the levels takes. The bounds of
the levels that follow from the recurrence make the residual of each new approximate solution
in the proof of Theorem 1.1 small.

## The idea

A label advection `(Z·d)Z'` is a product of `Z`, of a row of the inverse coframe and of one label
derivative of `Z'`. In the weighted norms a label derivative costs `ℓ⁻¹`, so the product costs
the norm of the rows of `ℓ⁻¹ (DₐX)⁻¹`, which is a fixed power of the parent bound. An advection
of the phase `(Z·κ) ∂ₛY` costs the norm of `h⁻¹ κ`, which is of size `λ^(3/2)` times such a power.
The weight `1/γ` can be put on either factor of a product, and a profile that vanishes before
the activation time has its norm on the whole slab bounded by its weighted norm, because
`γ ≤ 1`. So every product is bounded by the norms of its factors at the levels below, the
oscillatory factors in `‖·‖_[n],γ` and the means in `‖·‖_[n]`. Subtracting the phase average at
most doubles a norm. The two caps `K L` and `K L λ^(3/2)` of the hypotheses absorb the constants
of the product rule and the norms of the two coefficients.

## Main results

* **lemma** `TorusEuler.HierarchyTwistedProfile.actualMeasuredLevels_sourceTermBounds`: let `G`,
  `M`, `κ` be coefficient profiles with `G` independent of the phase, and `u` a table of
  profiles whose oscillations `V_p` and corrections `C_p` vanish before `t₀`. Let `γ` be
  continuous and positive with `γ ≤ 1` on `[t₀, T]`. Assume that for every order `n < H` the rows
  of `ℓ⁻¹ G` have `‖·‖_[n]` at most `rowCap n` with `2 · 3 Q²(n) rowCap n ≤ K L`, and that
  `2 Q²(n) ‖h⁻¹ κ‖_[n] ≤ K L λ^(3/2)`, where `Q(n)` is the constant of the product rule. Assume
  also the facts that this module does not prove: every `B_i` equals its phase average, the
  averaged source `⟨H_p⟩` is the sum of the three kinds of slow terms, the linear term has
  average zero, `‖R_U ∘ X‖_[n] ≤ K λ^(-5/2)`, and the linear term has the bound (5.32). Then the
  record `HierarchySourceTermBounds` holds for the table `actualMeasuredLevels` of the norms: all
  six product bounds, with the constants `K L` for the label advections and `K L λ^(3/2)` for the
  advections of the phase.

## Relations

The products are estimated in `Euler.Torus.Hierarchy.SlowInteractionEstimates`
(`actualMeasuredLevels_meanForcing_slow_terms` and
`amplitudeSeminorm_centered_labelProduct_le_succ`) and in
`Euler.Torus.Hierarchy.TwistedFastSourceBounds`
(`amplitudeSeminorm_centered_phaseAdv_le_of_inactive` and `amplitudeSeminorm_phaseAdv_le`). The
record `TorusEuler.HierarchySourceTermBounds` is defined in
`Euler.Torus.Hierarchy.ConcreteRecurrence`, where
`TorusEuler.FiniteHierarchySolvers.construct_normRecurrence_from_terms` turns it into the
recurrence `TorusEuler.HierarchyNormRecurrence` of `Euler.Torus.Hierarchy.LevelBounds`. The one
use of the theorem of this module is in
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedNormRecurrence`
(`Euler.Torus.Hierarchy.SelectedRecurrence`), for the profiles of the expansion over a parent.

## What stays open

The two exact identities for the sources, the bound for the residual of the parent and the bound
for the linear term are hypotheses that are passed on unchanged into the record. They are proved
in `Euler.Torus.Hierarchy.SelectedSourceIdentities`, in
`Euler.Torus.Hierarchy.ParentResidualNorm` and in `Euler.Torus.Hierarchy.SelectedLinearEstimates`.
The caps for the rows of the coframe and for the wave vector are hypotheses too; they follow from
Proposition 5.1 (`Euler.Torus.Hierarchy.StageCoefficientCaps`). The module does not solve the
recurrence: that is the induction of `Euler.Torus.Hierarchy.LevelBounds`.
-/

@[expose] public section

open Set

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}
local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "Q²(" n ")" => hierarchyQuadraticConstant (Fin 4) n ^ (2 : ℕ)

set_option maxHeartbeats 3000000 in
/-- The actual slow and fast source estimates populate the ordered
recurrence with the common budget. The linear relay and parent residual
have their own bounds, and the exact averaged and centered identities
are kept as equations of the selected sources.

Statement: let `G`, `M`, `κ` be coefficient profiles with `G` independent of the phase, `u` a
table of profiles whose `V_p` and `C_p` vanish before `t₀`, and `γ` continuous and positive with
`γ ≤ 1` on `[t₀, T]`. Suppose that for every `n` with `n + 1 ≤ H` the rows of `ℓ⁻¹ G` have norm
`‖·‖_[n]` at most `rowCap n`, that `2 * (3 * Q²(n) * rowCap n) ≤ K * L`, and that `2 * Q²(n)`
times `‖h⁻¹ κ‖_[n]` is at most `K * L * freq ^ (3/2)`. Suppose also that every `B_i` equals its
phase average, that the averaged source of each level `2 ≤ p ≤ P` is the sum over `i + j = p` of
`⟨(Y_i·d)Y_j⟩ + ⟨(d·V_i)Y_j⟩ + (B_i·d)B_j`, that the linear term of each level has average zero
and satisfies the bound (5.32) of the paper, and that the residual has
`‖residual‖_[n] ≤ K * freq ^ (-5/2)`. Then `HierarchySourceTermBounds` holds for the table
`actualMeasuredLevels` of the norms of `u`.

The record is the input of `FiniteHierarchySolvers.construct_normRecurrence_from_terms`, the
recurrence that the induction of Theorem 5.6 solves; `selectedNormRecurrence` supplies the
hypotheses. The five passed-on facts are returned unchanged. The three bounds for the mean
source come from `actualMeasuredLevels_meanForcing_slow_terms`, the bound for the centered label
advection from `amplitudeSeminorm_centered_labelProduct_le_succ`, and the two bounds for the
advections of the phase from `amplitudeSeminorm_centered_phaseAdv_le_of_inactive` and
`amplitudeSeminorm_phaseAdv_le`. -/
theorem actualMeasuredLevels_sourceTermBounds (hT : 0 < T) (G M : MP) (κ : VP)
    (u : HierarchyProfiles VP SP) (P H : ℕ) (completionSwitch residual : VP)
    {freq L K : ℝ} (hf : 0 ≤ freq) (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (hh : h ≠ 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hγpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hGphase : HierarchyPeriodicProfile.PhaseIndependent G.val.val)
    (hVzero : ∀ p, ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, (u.V p).val.val.val (t,x) = 0)
    (hCzero : ∀ p, ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, (u.C p).val.val.val (t,x) = 0)
    (rowCap : ℕ → ℝ)
    (hrow : ∀ n, n + 1 ≤ H → ∀ i : Fin 3,
      unweightedSeminorm False ℓ h n hT (scaledCoframeRowProfile ℓ G i) ≤ rowCap n)
    (hRowCap : ∀ n, n + 1 ≤ H → 2 * (3 * Q²(n) * rowCap n) ≤ K * L)
    (hFastCap : ∀ n, n + 1 ≤ H →
      (2 * Q²(n)) * unweightedSeminorm False ℓ h n hT (scaledPhaseCoefficientProfile h κ) ≤
        K * L * freq ^ (3 / 2 : ℝ)) :
    let A := twistedHierarchyOperators hT G M κ
    let U : ℕ → Seminorm ℝ VP := fun n => unweightedSeminorm False ℓ h n hT
    let W : ℕ → Seminorm ℝ VP := fun n => amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hγpos
    let s := actualMeasuredLevels A u P completionSwitch residual freq hf ℓ h hT ht₀ htT γ hγ hγpos
    let divProduct := fun i j => slowLabelDivergenceProduct hT G (u.V i) (u.Y j)
    (∀ i, A.average (u.B i) = u.B i) →
    (∀ p ∈ Finset.Icc 2 P, A.average (A.sourceBeforeMean u P completionSwitch p) =
      ∑ ij ∈ hierarchyLevelPairs P 0 p,
        (A.average (A.labelAdv (u.Y ij.1) (u.Y ij.2)) + A.average (divProduct ij.1 ij.2) +
          A.labelAdv (u.B ij.1) (u.B ij.2))) →
    (∀ p ∈ Finset.Icc 2 P, A.average (A.relayAtLevel u completionSwitch p) = 0) →
    (∀ n, n + 1 ≤ H → U n residual ≤ K * freq ^ hierarchyMeanExponent 2) →
    (∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P,
      W n (A.relayAtLevel u completionSwitch p) ≤ K * L *
        (freq ^ (-1 : ℝ) * (s.osc (n+1) (p-1) + s.oscSource (n+1) (p-1)))) →
    HierarchySourceTermBounds A u completionSwitch residual divProduct U W s freq L K P H := by
  intro A U W s divProduct hB hExact hCentered hResidual hRelay
  -- `Y_i = V_i + C_{i-1}` vanishes before the activation time
  have hYzero (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (hl : t < t₀) (x : Vec3 × ℝ) :
      (u.Y i).val.val.val (t,x) = 0 := by
    change (u.V i).val.val.val (t,x) + (u.C (i-1)).val.val.val (t,x) = 0
    rw [hVzero i t ht hl x, hCzero (i-1) t ht hl x, add_zero]
  have hSlow (n : ℕ) (hn : n + 1 ≤ H) : 3 * Q²(n) * rowCap n ≤ K * L := by
    have hcap := hRowCap n hn
    have hn' := (apply_nonneg (unweightedSeminorm False ℓ h n hT) (scaledCoframeRowProfile ℓ G 0)).trans
      (hrow n hn 0)
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans hcap
  -- the three slow terms of the mean source, for every pair of levels
  have hMeanTerms (n : ℕ) (hn : n+1 ≤ H) (i j : ℕ) :=
    actualMeasuredLevels_meanForcing_slow_terms ht₀ htT γ hγ hγpos hT G M κ ℓ h hℓ n (hrow n hn) u P
      completionSwitch residual freq hf i j hγle hYzero (hVzero i)
  have hYnonneg (n i : ℕ) : 0 ≤ s.Y n i := (s.nonneg n i).2.2.2.2.2.1
  have hZnonneg (n i : ℕ) : 0 ≤ s.Z n i := (s.nonneg n i).2.2.2.2.2.2
  have hOscNonneg (n i : ℕ) : 0 ≤ s.osc n i := (s.nonneg n i).2.2.1
  have hMeanNonneg (n i : ℕ) : 0 ≤ s.mean n i := (s.nonneg n i).2.2.2.1
  have hCompletionNonneg (n i : ℕ) : 0 ≤ s.completion n i := (s.nonneg n i).2.2.2.2.1
  -- the fields of the record: three mean terms, the centered label advection, and the two
  -- advections of the phase (by a correction and by a mean)
  refine ⟨hExact,hCentered,?_,?_,?_,hResidual,hRelay,?_,?_,?_⟩
  · intro n hn p hp ij hij
    exact (hMeanTerms n hn ij.1 ij.2).1.trans
      (mul_le_mul_of_nonneg_right (hSlow n hn) (mul_nonneg (hYnonneg _ _) (hYnonneg _ _)))
  · intro n hn p hp ij hij
    exact (hMeanTerms n hn ij.1 ij.2).2.1.trans
      (mul_le_mul_of_nonneg_right (hSlow n hn) (mul_nonneg (hOscNonneg _ _) (hYnonneg _ _)))
  · intro n hn p hp ij hij
    exact (hMeanTerms n hn ij.1 ij.2).2.2.trans
      (mul_le_mul_of_nonneg_right (hSlow n hn) (mul_nonneg (hMeanNonneg _ _) (hMeanNonneg _ _)))
  · rintro n hn p hp ⟨i,j⟩ hij
    have hs := amplitudeSeminorm_centered_labelProduct_le_succ ht₀ htT γ hγ hγpos hT G M κ ℓ h hℓ
      n (hrow n hn) u i j hγle (hYzero j)
      (average_labelAdv_independent_independent hT G M κ _ _ hGphase (hB i) (hB j))
    change W n (A.labelProduct u (i,j) - A.average (A.labelProduct u (i,j))) ≤ _ at hs
    exact hs.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hRowCap n hn)
      (hZnonneg (n+1) i)) (hZnonneg (n+1) j)).trans_eq (by ring))
  · rintro n hn p hp ⟨i,j⟩ hij
    have hs := amplitudeSeminorm_centered_phaseAdv_le_of_inactive ℓ h hh n hT G M κ (u.C (i-1))
      (u.Y j) ht₀ htT γ hγ hγpos hγle (hCzero (i-1))
    refine hs.trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hFastCap n hn)
      (hCompletionNonneg n (i-1))) (hYnonneg (n+1) j)).trans_eq (by ring)
  · rintro n hn p hp ⟨i,j⟩ hij
    have hs := amplitudeSeminorm_phaseAdv_le ℓ h hh n hT G M κ (u.B i) (u.Y j) ht₀ htT γ hγ hγpos
    refine hs.trans ?_
    have hcost : Q²(n) * unweightedSeminorm False ℓ h n hT (scaledPhaseCoefficientProfile h κ) ≤
        K * L * freq ^ (3 / 2 : ℝ) := by
      refine (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
      simpa only [mul_assoc] using hFastCap n hn
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost
      (hMeanNonneg n i)) (hYnonneg (n+1) j)).trans_eq (by ring)

end

end TorusEuler.HierarchyTwistedProfile
