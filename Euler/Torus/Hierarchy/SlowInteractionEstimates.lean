/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchySlowInteractionEstimates.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.TwistedFastSourceBounds
public import Euler.Torus.Hierarchy.TwistedSlowSourceBounds

/-!
# The label advections of the sources, in the two norms of the expansion

The label advections `(z·d)g` in the sources of the expansion are bounded by the norms of their two
factors, with the weight `γ` on either or neither. The basic form is
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_labelAdv_le`: if `L` bounds the norms
`‖·‖_[n]` of the three rows of `ℓ⁻¹ G`, then `‖(z·d)g‖_[n] ≤ 3 Q(n)² L ‖z‖_[n] ‖g‖_[n+1]` over
`[0, T]`. Here `Q(n)` is the constant of the product rule. `Euler.Torus.Hierarchy.SelectedDepthTail`
uses it for the remainder of the expansion, and `Euler.Torus.Hierarchy.PhysicalSourceTerms` uses the
forms for the mean source and the transverse source.

## Motivation

The sources of the expansion contain the label advections `(Z_i·d)Z_j` and, after the
integration by parts (5.42), the products `(d·V_i)Y_j`. The first line of (5.39) of the paper
(Section 5.5) bounds such products by the norms of their two factors, with the weight on
either factor or on neither. The means are measured in the norm `‖·‖_[n]` over the whole time
slab `[0, T]`, and the oscillations in the weighted norm `‖·‖_[n],γ` over `[t₀, T]`. Which norm does
each factor of each product of the sources take? This module proves the forms that the
recurrence between the norms of the levels uses: for the three terms of the mean source, and
for the label advections of the transverse source. The bounds of the levels that follow
control each new approximate solution in the proof of Theorem 1.1.

## The idea

The estimate for general time weights is proved in `Euler.Torus.Hierarchy.TwistedSlowSourceBounds`.
A label derivative costs one order and the norm of the rows of `ℓ⁻¹ (DₐX)⁻¹`. With a bound `L` for
these rows the constant is `3 Q(n)² L`, where `Q(n)` is the constant of the product rule. Taking
the weights `1` or `1/γ` on the two factors gives the estimate with no weight and the two
estimates with the weight on one factor. A profile that vanishes before `t₀` has its norm over
`[0, T]` bounded by its weighted norm over `[t₀, T]`, because `γ ≤ 1`.

In the transverse source the phase average is subtracted from `(Z_i·d)Z_j`, where `Z = Y + B`.
This removes the product `(B_i·d)B_j` of two means, which does not depend on the phase. Each of
the three products that are left has an oscillatory factor, and that factor takes the weight.
The phase average does not increase a norm, so subtracting it costs a factor two.

In the mean source the three terms `⟨(Y_i·d)Y_j⟩`, `⟨(d·V_i)Y_j⟩` and `(B_i·d)B_j` are measured
over the whole slab with no weight. Their oscillatory factors vanish before `t₀`, so the norms
of these factors are at most the weighted entries of the table of norms.

## Main results

Here `L` bounds the norms `‖·‖_[n]` of the three rows of `ℓ⁻¹ G`, and `ℓ ≠ 0`.

* **lemma** `TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_labelAdv_le`: for all twisted
  profiles `G`, `z`, `g`, `‖(z·d)g‖_[n] ≤ 3 Q(n)² L ‖z‖_[n] ‖g‖_[n+1]`, with all norms over
  `[0, T]`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_slowLabelDivergenceProduct_le`:
  `‖(d·V)Y‖_[n] ≤ 3 Q(n)² L ‖V‖_[n+1] ‖Y‖_[n]` over `[0, T]`, with or without the Hölder quotient.
* **lemma** `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_labelAdv_left_le` and
  `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_labelAdv_right_le`: for every continuous
  positive weight `γ` on `[t₀, T]`, `‖(z·d)g‖_[n],γ` is at most `3 Q(n)² L ‖z‖_[n],γ ‖g‖_[n+1]` and
  at most `3 Q(n)² L ‖z‖_[n] ‖g‖_[n+1],γ`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_centered_labelProduct_le`: for
  every table of profiles, if `γ ≤ 1`, `Y_j` vanishes before `t₀` and `(B_i·d)B_j` equals its phase
  average, then `F = (Z_i·d)Z_j` has `‖F - ⟨F⟩‖_[n],γ` at most `6 Q(n)² L` times
  `(‖Y_i‖_[n],γ + ‖B_i‖_[n]) (‖Y_j‖_[n+1],γ + ‖B_j‖_[n+1])`. The variant
  `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_centered_labelProduct_le_succ` has both
  factors at the order `n + 1`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.actualMeasuredLevels_meanForcing_slow_terms`: if
  `γ ≤ 1` and every `Y_p` and `V_i` vanish before `t₀`, then the norms `‖·‖_[n]` over `[0, T]` of
  `⟨(Y_i·d)Y_j⟩`, `⟨(d·V_i)Y_j⟩` and `(B_i·d)B_j` are at most `3 Q(n)² L` times the products of the
  entries of order `n + 1` of the table of norms for `Y_i` and `Y_j`, for `V_i` and `Y_j`, and for
  `B_i` and `B_j`.

## Relations

The estimates with general time weights are
`TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_labelAdv_le` and
`TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_slowLabelDivergenceProduct_le`
(`Euler.Torus.Hierarchy.TwistedSlowSourceBounds`). That the phase average does not increase a
norm is `TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_average_le` and
`TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_average_le`
(`Euler.Torus.Hierarchy.TwistedFastSourceBounds`). The comparison of the two norms is
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_le_amplitudeSeminorm_of_inactive`
(`Euler.Torus.Hierarchy.ActualNorms`), and the formula for the centered product is
`TorusEuler.HierarchyOperators.centered_labelProduct_eq` (`Euler.Torus.Hierarchy.SourceAssembly`).

`Euler.Torus.Hierarchy.PhysicalSourceTerms` uses the last two results for the recurrence
between the norms of the levels, and `Euler.Torus.Hierarchy.SelectedDepthTail` uses the first
for the remainder of the expansion.

## What stays open

The bound `L` for the rows is a hypothesis. For a parent it is `ℓ⁻¹` times a fixed power of the
parent bound `D` (`Euler.Torus.Hierarchy.TwistedSlowSourceBounds`,
`Euler.Torus.Hierarchy.StageCoefficientCaps`). That the oscillatory profiles vanish before `t₀` is
a hypothesis; it is the support statement of Proposition 5.4
(`Euler.Torus.Hierarchy.PhysicalSupport`). Only label advections are treated. The advections of
the phase, the second line of (5.39), are in `Euler.Torus.Hierarchy.TwistedFastSourceBounds`.
-/

@[expose] public section

open Set

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "[" ℓ "," h "," n "," hT "]ᵁ" => unweightedSeminorm False ℓ h n hT
local notation "slowCost(" n "," L ")" => (3 * hierarchyQuadraticConstant (Fin 4) n ^ 2 * L)

private theorem slowCost_nonneg (holder : Prop) (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    (G : MP) {L : ℝ} (hG : ∀ i : Fin 3,
      unweightedSeminorm holder ℓ h n hT (scaledCoframeRowProfile ℓ G i) ≤ L) :
    0 ≤ slowCost(n, L) := by
  have hL := (apply_nonneg _ _).trans (hG 0)
  positivity

/-- The unweighted slow advection bound applies across the full parent slab. Let `ℓ ≠ 0` and
let `L` bound the norms `‖·‖_[n]` over `[0, T]` of the three rows of `ℓ⁻¹ G`. Then for all twisted
profiles `z` and `g`, `‖(z·d)g‖_[n] ≤ 3 * Q(n) ^ 2 * L * ‖z‖_[n] * ‖g‖_[n+1]`, where `Q(n)` is
`hierarchyQuadraticConstant (Fin 4) n` and all norms are over `[0, T]` with no weight. This is
the first line of (5.39) of the paper with the weight on neither factor; the bound for the
remainder of the expansion uses it for the products of two levels. It is
`boundedWeightSeminorm_labelAdv_le` with both time weights equal to one. -/
theorem unweightedSeminorm_labelAdv_le (hT : 0 < T) (G M : MP) (κ z g : VP)
    (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) {L : ℝ}
    (hG : ∀ i : Fin 3, [ℓ,h,n,hT]ᵁ (scaledCoframeRowProfile ℓ G i) ≤ L) :
    [ℓ,h,n,hT]ᵁ ((twistedHierarchyOperators hT G M κ).labelAdv z g) ≤
      slowCost(n, L) * [ℓ,h,n,hT]ᵁ z * [ℓ,h,n+1,hT]ᵁ g := by
  have hraw := boundedWeightSeminorm_labelAdv_le hT G M κ z g ℓ h hℓ n hG
    (Subset.rfl : Icc 0 T ⊆ Icc 0 T) (fun _ => 1) (fun _ => 1)
    (R := 1) (Q := 1) (by simp) (by simp)
  dsimp only at hraw
  simp only [unweightedSeminorm, boundedWeightSeminorm_apply] at hraw ⊢
  simpa only [mul_one] using hraw

/-- The unweighted divergence product has one extra derivative on the
factor in the label divergence. Let `ℓ ≠ 0` and let `L` bound the norms of order `n` of the rows
of `ℓ⁻¹ G`. Then the norm of order `n` over `[0, T]` of `(d·V) Y`, the label divergence of `V` times
`Y`, is at most `3 * Q(n) ^ 2 * L` times the norm of order `n + 1` of `V` and the norm of order
`n` of `Y`, where `Q(n)` is `hierarchyQuadraticConstant (Fin 4) n`. The parameter `holder` selects
the norms with or without the Hölder quotient. This is the second term of the first line of
(5.39) of the paper, with no weight; the products `(d·V_i)Y_j` are what the integration by parts
(5.42) leaves in the mean source. It is `boundedWeightSeminorm_slowLabelDivergenceProduct_le`
with all time weights equal to one. -/
theorem unweightedSeminorm_slowLabelDivergenceProduct_le (holder : Prop) (hT : 0 < T)
    (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) (G : MP) (V Y : VP) {L : ℝ}
    (hG : ∀ i : Fin 3, unweightedSeminorm holder ℓ h n hT (scaledCoframeRowProfile ℓ G i) ≤ L) :
    unweightedSeminorm holder ℓ h n hT (slowLabelDivergenceProduct hT G V Y) ≤
      slowCost(n, L) * unweightedSeminorm holder ℓ h (n + 1) hT V *
        unweightedSeminorm holder ℓ h n hT Y :=
  boundedWeightSeminorm_slowLabelDivergenceProduct_le (Subset.rfl : Icc 0 T ⊆ Icc 0 T)
    holder hT ℓ h hℓ n G V Y hG (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (CV := 1) (CY := 1) (CP := 1) (by simp) (by simp) (by simp) (by simp)

section Active

variable {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
  (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)

local notation "[" ℓ "," h "," n "," hT "]ᵂ" => amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos

private theorem restrictedUnweighted_le (holder : Prop) (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    (f : VP) :
    boundedWeightSeminorm holder ℓ h n hT (Icc_subset_Icc_left ht₀) (fun _ => 1) (B := 1)
      (by simp) f ≤ unweightedSeminorm holder ℓ h n hT f :=
  boundedWeightSeminorm_mono_time holder ℓ h n hT (Icc_subset_Icc_left ht₀)
    (Subset.rfl : Icc 0 T ⊆ Icc 0 T) (fun _ => 1) (C := 1) (by simp) f

/-- Put the reciprocal amplitude on the advecting factor and measure the
unweighted differentiated factor on the full slab. Let `γ` be continuous and positive on
`[t₀, T]`, `ℓ ≠ 0`, and let `L` bound the norms `‖·‖_[n]` of the rows of `ℓ⁻¹ G`. Then
`‖(z·d)g‖_[n],γ ≤ 3 * Q(n) ^ 2 * L * ‖z‖_[n],γ * ‖g‖_[n+1]`: the advecting factor `z` carries the
weight `1/γ` on `[t₀, T]`, and `g` is measured over `[0, T]` with no weight. This is (5.39) of the
paper with the weight on the first factor; it is used when the second factor is a mean. The
proof applies `boundedWeightSeminorm_labelAdv_le` with the weights `1/γ` and `1` on `[t₀, T]` and
enlarges the time interval in the norm of `g`. -/
theorem amplitudeSeminorm_labelAdv_left_le (hT : 0 < T) (G M : MP) (κ z g : VP)
    (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) {L : ℝ}
    (hG : ∀ i : Fin 3, [ℓ,h,n,hT]ᵁ (scaledCoframeRowProfile ℓ G i) ≤ L) :
    [ℓ,h,n,hT]ᵂ ((twistedHierarchyOperators hT G M κ).labelAdv z g) ≤
      slowCost(n, L) * [ℓ,h,n,hT]ᵂ z * [ℓ,h,n+1,hT]ᵁ g := by
  have hτ := (inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos).choose_spec
  have hraw := boundedWeightSeminorm_labelAdv_le hT G M κ z g ℓ h hℓ n hG
    (Icc_subset_Icc_left ht₀) (fun t => (γ t)⁻¹) (fun _ => 1) (Q := 1) hτ (by simp)
  have hbound : [ℓ,h,n,hT]ᵂ ((twistedHierarchyOperators hT G M κ).labelAdv z g) ≤
      slowCost(n, L) * [ℓ,h,n,hT]ᵂ z *
        boundedWeightSeminorm False ℓ h (n + 1) hT (Icc_subset_Icc_left ht₀)
          (fun _ => 1) (B := 1) (by simp) g := by
    dsimp only at hraw
    simp only [amplitudeSeminorm_apply, boundedWeightSeminorm_apply] at hraw ⊢
    simpa only [mul_one] using hraw
  exact hbound.trans (mul_le_mul_of_nonneg_left (restrictedUnweighted_le ht₀ False ℓ h (n + 1) hT g)
    (mul_nonneg (slowCost_nonneg False ℓ h n hT G hG) (apply_nonneg _ _)))

/-- Put the reciprocal amplitude on the differentiated factor and measure
its advector without the amplitude weight over the full slab. Under the hypotheses of
`amplitudeSeminorm_labelAdv_left_le`,
`‖(z·d)g‖_[n],γ ≤ 3 * Q(n) ^ 2 * L * ‖z‖_[n] * ‖g‖_[n+1],γ`: the differentiated factor `g` carries
the weight, and the advecting factor `z` is measured over `[0, T]` with no weight. This is (5.39)
of the paper with the weight on the second factor; it is used when the advecting factor is a
mean. The proof is that of `amplitudeSeminorm_labelAdv_left_le` with the two weights
exchanged. -/
theorem amplitudeSeminorm_labelAdv_right_le (hT : 0 < T) (G M : MP) (κ z g : VP)
    (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) {L : ℝ}
    (hG : ∀ i : Fin 3, [ℓ,h,n,hT]ᵁ (scaledCoframeRowProfile ℓ G i) ≤ L) :
    [ℓ,h,n,hT]ᵂ ((twistedHierarchyOperators hT G M κ).labelAdv z g) ≤
      slowCost(n, L) * [ℓ,h,n,hT]ᵁ z * [ℓ,h,n+1,hT]ᵂ g := by
  have hτ := (inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos).choose_spec
  have hraw := boundedWeightSeminorm_labelAdv_le hT G M κ z g ℓ h hℓ n hG
    (Icc_subset_Icc_left ht₀) (fun _ => 1) (fun t => (γ t)⁻¹) (R := 1) (by simp) hτ
  have hbound : [ℓ,h,n,hT]ᵂ ((twistedHierarchyOperators hT G M κ).labelAdv z g) ≤
      slowCost(n, L) *
        boundedWeightSeminorm False ℓ h n hT (Icc_subset_Icc_left ht₀) (fun _ => 1) (B := 1)
          (by simp) z * [ℓ,h,n+1,hT]ᵂ g := by
    dsimp only at hraw
    simp only [amplitudeSeminorm_apply, boundedWeightSeminorm_apply] at hraw ⊢
    simpa only [one_mul] using hraw
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (restrictedUnweighted_le ht₀ False ℓ h n hT z)
      (slowCost_nonneg False ℓ h n hT G hG)) (apply_nonneg _ _))

/-- Subtracting the phase average removes the mean–mean term. The resulting
weighted source has the two mixed terms and the oscillation–oscillation term.

Statement: let `γ` be continuous and positive with `γ ≤ 1` on `[t₀, T]`, `ℓ ≠ 0`, and let `L` bound
the norms `‖·‖_[n]` of the rows of `ℓ⁻¹ G`. For a table of profiles `u` and levels `i`, `j`, suppose
that `Y_j` vanishes before `t₀` and that `(B_i·d)B_j` equals its phase average. Then
`F = (Z_i·d)Z_j` has `‖F - ⟨F⟩‖_[n],γ` at most `2 * (3 * Q(n) ^ 2 * L)` times
`(‖Y_i‖_[n],γ + ‖B_i‖_[n]) * (‖Y_j‖_[n+1],γ + ‖B_j‖_[n+1])`, where `Q(n)` is
`hierarchyQuadraticConstant (Fin 4) n`.

This is the bound for the label advections in the transverse source in the proof of
Theorem 5.6 of the paper: subtracting the phase mean of `(Z_i·d)Z_j` removes `(B_i·d)B_j`, and
every other product has a factor `Y_i` or `Y_j`, which takes the weight. The proof writes the
centered product with `HierarchyOperators.centered_labelProduct_eq`, bounds the three products
with `amplitudeSeminorm_labelAdv_left_le` and `amplitudeSeminorm_labelAdv_right_le`, and uses that
the phase average does not increase the weighted norm (`amplitudeSeminorm_average_le`). -/
theorem amplitudeSeminorm_centered_labelProduct_le (hT : 0 < T) (G M : MP) (κ : VP)
    (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) {L : ℝ}
    (hG : ∀ i : Fin 3, [ℓ,h,n,hT]ᵁ (scaledCoframeRowProfile ℓ G i) ≤ L)
    (u : HierarchyProfiles VP SP) (i j : ℕ)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hzero : ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, (u.Y j).val.val.val (t, x) = 0)
    (hmean : let A := twistedHierarchyOperators hT G M κ
      A.average (A.labelAdv (u.B i) (u.B j)) = A.labelAdv (u.B i) (u.B j)) :
    let A := twistedHierarchyOperators hT G M κ
    let F := A.labelProduct u (i, j)
    [ℓ,h,n,hT]ᵂ (F - A.average F) ≤
      (2 * slowCost(n, L)) * ([ℓ,h,n,hT]ᵂ (u.Y i) + [ℓ,h,n,hT]ᵁ (u.B i)) *
        ([ℓ,h,n+1,hT]ᵂ (u.Y j) + [ℓ,h,n+1,hT]ᵁ (u.B j)) := by
  let A := twistedHierarchyOperators hT G M κ
  let U (m : ℕ) : Seminorm ℝ VP := [ℓ,h,m,hT]ᵁ
  let W (m : ℕ) : Seminorm ℝ VP := [ℓ,h,m,hT]ᵂ
  let K := slowCost(n, L)
  let YY := A.labelAdv (u.Y i) (u.Y j)
  let YB := A.labelAdv (u.Y i) (u.B j)
  let BY := A.labelAdv (u.B i) (u.Y j)
  let F := YY + YB + BY
  have hK : 0 ≤ K := slowCost_nonneg False ℓ h n hT G hG
  -- `Y_j` vanishes before `t₀`, so its norm over the slab is at most its weighted norm
  have hy : U (n + 1) (u.Y j) ≤ W (n + 1) (u.Y j) :=
    unweightedSeminorm_le_amplitudeSeminorm_of_inactive False ℓ h (n + 1) hT ht₀ htT γ hγ hpos
      hγle (u.Y j) hzero
  -- the three products that are left, each with the weight on an oscillatory factor
  have hYY : W n YY ≤ K * W n (u.Y i) * W (n + 1) (u.Y j) :=
    (amplitudeSeminorm_labelAdv_left_le ht₀ htT γ hγ hpos hT G M κ (u.Y i) (u.Y j)
      ℓ h hℓ n hG).trans (mul_le_mul_of_nonneg_left hy (mul_nonneg hK (apply_nonneg _ _)))
  have hYB : W n YB ≤ K * W n (u.Y i) * U (n + 1) (u.B j) :=
    amplitudeSeminorm_labelAdv_left_le ht₀ htT γ hγ hpos hT G M κ (u.Y i) (u.B j) ℓ h hℓ n hG
  have hBY : W n BY ≤ K * U n (u.B i) * W (n + 1) (u.Y j) :=
    amplitudeSeminorm_labelAdv_right_le ht₀ htT γ hγ hpos hT G M κ (u.B i) (u.Y j) ℓ h hℓ n hG
  -- their sum is at most the product of the two sums of norms
  have hcap : W n F ≤ K * (W n (u.Y i) + U n (u.B i)) * (W (n + 1) (u.Y j) + U (n + 1) (u.B j)) := by
    calc
      _ ≤ W n YY + W n YB + W n BY :=
        (map_add_le_add (W n) _ _).trans (add_le_add (map_add_le_add (W n) _ _) le_rfl)
      _ ≤ K * W n (u.Y i) * W (n + 1) (u.Y j) + K * W n (u.Y i) * U (n + 1) (u.B j) +
          K * U n (u.B i) * W (n + 1) (u.Y j) := add_le_add (add_le_add hYY hYB) hBY
      _ ≤ _ := by
        have hterm : 0 ≤ K * U n (u.B i) * U (n + 1) (u.B j) :=
          mul_nonneg (mul_nonneg hK (apply_nonneg _ _)) (apply_nonneg _ _)
        calc
          _ ≤ _ + K * U n (u.B i) * U (n + 1) (u.B j) := le_add_of_nonneg_right hterm
          _ = _ := by ring
  -- subtracting the phase average removes `(B_i·d)B_j` and at most doubles the norm
  change W n (A.labelProduct u (i, j) - A.average (A.labelProduct u (i, j))) ≤ _
  rw [A.centered_labelProduct_eq u i j hmean]
  change W n (F - A.average F) ≤ _
  calc
    _ ≤ W n F + W n (A.average F) := map_sub_le_add (W n) _ _
    _ ≤ W n F + W n F := add_le_add le_rfl (amplitudeSeminorm_average_le ℓ h n hT G M κ F
      ht₀ htT γ hγ hpos)
    _ = 2 * W n F := (two_mul _).symm
    _ ≤ 2 * (K * (W n (u.Y i) + U n (u.B i)) *
        (W (n + 1) (u.Y j) + U (n + 1) (u.B j))) := mul_le_mul_of_nonneg_left hcap (by norm_num)
    _ = _ := by ring

/-- In the recurrence both factors of the centered slow term are
measured at the next order. This is `amplitudeSeminorm_centered_labelProduct_le` with the norms
of `Y_i` and `B_i` taken at the order `n + 1` as well. The right side is then
`2 * (3 * Q(n) ^ 2 * L)` times the product of the entries `Z (n + 1) i` and `Z (n + 1) j` of the
table of norms, the form that `actualMeasuredLevels_sourceTermBounds` uses. The proof uses that
the norms are nondecreasing in the order. -/
theorem amplitudeSeminorm_centered_labelProduct_le_succ (hT : 0 < T) (G M : MP) (κ : VP)
    (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) {L : ℝ}
    (hG : ∀ i : Fin 3, [ℓ,h,n,hT]ᵁ (scaledCoframeRowProfile ℓ G i) ≤ L)
    (u : HierarchyProfiles VP SP) (i j : ℕ)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hzero : ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, (u.Y j).val.val.val (t, x) = 0)
    (hmean : let A := twistedHierarchyOperators hT G M κ
      A.average (A.labelAdv (u.B i) (u.B j)) = A.labelAdv (u.B i) (u.B j)) :
    let A := twistedHierarchyOperators hT G M κ
    let F := A.labelProduct u (i, j)
    [ℓ,h,n,hT]ᵂ (F - A.average F) ≤
      (2 * slowCost(n, L)) * ([ℓ,h,n+1,hT]ᵂ (u.Y i) + [ℓ,h,n+1,hT]ᵁ (u.B i)) *
        ([ℓ,h,n+1,hT]ᵂ (u.Y j) + [ℓ,h,n+1,hT]ᵁ (u.B j)) := by
  refine (amplitudeSeminorm_centered_labelProduct_le ht₀ htT γ hγ hpos hT G M κ
    ℓ h hℓ n hG u i j hγle hzero hmean).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ?_)
    (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  · exact amplitudeSeminorm_mono_order False ℓ h (Nat.le_succ n) hT ht₀ htT γ hγ hpos (u.Y i)
  · exact unweightedSeminorm_mono_order False ℓ h (Nat.le_succ n) hT (u.B i)
  · exact mul_nonneg zero_le_two (slowCost_nonneg False ℓ h n hT G hG)

/-- The three slow terms of the mean forcing consume one extra order.
The full-slab oscillation norms are bounded by the active norms since
these profiles vanish before activation.

Statement: let `γ` be continuous and positive with `γ ≤ 1` on `[t₀, T]`, `ℓ ≠ 0`, and let `L` bound
the norms `‖·‖_[n]` of the rows of `ℓ⁻¹ G`. For a table of profiles `u`, suppose that every `Y_p`
and the oscillation `V_i` vanish before `t₀`. Let `s` be the table `actualMeasuredLevels` of the
norms of `u`. Then the norms `‖·‖_[n]` over `[0, T]` of `⟨(Y_i·d)Y_j⟩`, of `⟨(d·V_i)Y_j⟩` and of
`(B_i·d)B_j` are at most `3 * Q(n) ^ 2 * L` times `s.Y (n + 1) i * s.Y (n + 1) j`,
`s.osc (n + 1) i * s.Y (n + 1) j` and `s.mean (n + 1) i * s.mean (n + 1) j`, where `Q(n)` is
`hierarchyQuadraticConstant (Fin 4) n`.

These are the bounds for the three sums of the mean source in the proof of Theorem 5.6 of the
paper; `actualMeasuredLevels_sourceTermBounds` puts them into the recurrence. The proof applies
`unweightedSeminorm_labelAdv_le` and `unweightedSeminorm_slowLabelDivergenceProduct_le`, uses
that the phase average does not increase the norm, and replaces the norm of each oscillatory
factor by its weighted norm with `unweightedSeminorm_le_amplitudeSeminorm_of_inactive`. -/
theorem actualMeasuredLevels_meanForcing_slow_terms (hT : 0 < T) (G M : MP) (κ : VP)
    (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) {L : ℝ}
    (hG : ∀ i : Fin 3, [ℓ,h,n,hT]ᵁ (scaledCoframeRowProfile ℓ G i) ≤ L)
    (u : HierarchyProfiles VP SP) (P : ℕ) (completionSwitch residual : VP) (freq : ℝ)
    (hf : 0 ≤ freq) (i j : ℕ)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hY : ∀ p, ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, (u.Y p).val.val.val (t, x) = 0)
    (hV : ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, (u.V i).val.val.val (t, x) = 0) :
    let A := twistedHierarchyOperators hT G M κ
    let s := actualMeasuredLevels A u P completionSwitch residual freq hf ℓ h hT ht₀ htT γ hγ hpos
    [ℓ,h,n,hT]ᵁ (A.average (A.labelAdv (u.Y i) (u.Y j))) ≤
      slowCost(n, L) * (s.Y (n + 1) i * s.Y (n + 1) j) ∧
    [ℓ,h,n,hT]ᵁ (A.average (slowLabelDivergenceProduct hT G (u.V i) (u.Y j))) ≤
      slowCost(n, L) * (s.osc (n + 1) i * s.Y (n + 1) j) ∧
    [ℓ,h,n,hT]ᵁ (A.labelAdv (u.B i) (u.B j)) ≤
      slowCost(n, L) * (s.mean (n + 1) i * s.mean (n + 1) j) := by
  intro A s
  let U (m : ℕ) : Seminorm ℝ VP := [ℓ,h,m,hT]ᵁ
  let K := slowCost(n, L)
  have hK : 0 ≤ K := slowCost_nonneg False ℓ h n hT G hG
  have hYnext (p : ℕ) : U (n + 1) (u.Y p) ≤ s.Y (n + 1) p :=
    unweightedSeminorm_le_amplitudeSeminorm_of_inactive False ℓ h (n + 1) hT ht₀ htT γ hγ hpos
      hγle (u.Y p) (hY p)
  have hYhere (p : ℕ) : U n (u.Y p) ≤ s.Y (n + 1) p :=
    (unweightedSeminorm_mono_order False ℓ h (Nat.le_succ n) hT (u.Y p)).trans (hYnext p)
  have hVnext : U (n + 1) (u.V i) ≤ s.osc (n + 1) i := by
    refine (unweightedSeminorm_le_amplitudeSeminorm_of_inactive False ℓ h (n + 1) hT ht₀ htT
      γ hγ hpos hγle (u.V i) hV).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg hf (apply_nonneg _ _))
  have hBhere : U n (u.B i) ≤ s.mean (n + 1) i :=
    unweightedSeminorm_mono_order False ℓ h (Nat.le_succ n) hT (u.B i)
  have habsorb {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) (hc : 0 ≤ c) (hb₀ : 0 ≤ b) :
      K * a * b ≤ K * (c * d) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb hb₀ hc) hK
  refine ⟨?_, ?_, ?_⟩
  · exact (unweightedSeminorm_average_le ℓ h n hT G M κ (A.labelAdv (u.Y i) (u.Y j))).trans
      ((unweightedSeminorm_labelAdv_le hT G M κ (u.Y i) (u.Y j) ℓ h hℓ n hG).trans
        (habsorb (hYhere i) (hYnext j) (s.nonneg _ _).2.2.2.2.2.1 (apply_nonneg _ _)))
  · exact (unweightedSeminorm_average_le ℓ h n hT G M κ
      (slowLabelDivergenceProduct hT G (u.V i) (u.Y j))).trans
      ((unweightedSeminorm_slowLabelDivergenceProduct_le False hT ℓ h hℓ n G (u.V i) (u.Y j)
        hG).trans (habsorb hVnext (hYhere j) (s.nonneg _ _).2.2.1 (apply_nonneg _ _)))
  · exact (unweightedSeminorm_labelAdv_le hT G M κ (u.B i) (u.B j) ℓ h hℓ n hG).trans
      (habsorb hBhere le_rfl (s.nonneg _ _).2.2.2.1 (apply_nonneg _ _))

end Active

end

end TorusEuler.HierarchyTwistedProfile
