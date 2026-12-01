/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod
import NavierStokes.Analysis.Calculus.JetBounds
import NavierStokes.AnalyticForce.Gaussian
import Questions.NavierStokes

/-!
# Families of fields that are small in every weighted `C^k` norm, and their series

## Motivation

How does one record that a family of corrections of a field is small with all derivatives and
with every weight `(1 + ‖x‖) ^ N`, and that infinitely many such corrections add up to a smooth
field that decays in space? The results that use this file answer question `analytic` (Hou's
third question, "Could this blowup be built with a real-analytic force?", thought experiment
`analytic-force`). The companion of a flow of Theorem 1.1
(`NavierStokes.AnalyticForce.Companion`) adds to velocity and pressure one correction for each
slab of a partition of the time interval `(0, 1)`. The classes of this file are the bookkeeping
for these corrections and for their sums.

## The idea

A family `g i` of fields on space-time is called small on a set `S` of indices, with sizes
`s i`, if each `g i` is smooth and, for all `k` and `N`,
`(1 + ‖x‖) ^ N * ‖D^k (g i) (t, x)‖ ≤ C * s i` for all `i ∈ S`, with `C` independent of `i` and of
the point. Two cases are used. For the widths `|ρ| ≤ 1` with the size `|ρ|`: the difference
between the Gaussian average of width `ρ` of a smooth field with compact support and the field
is such a family. For one field with the size `1`: every derivative decays faster than every
power of `‖x‖`, uniformly in time. The class is closed under continuous linear maps,
derivatives, sums, and products with fields that are smooth with bounded derivatives. In Lean
the class is `Small S s g`, and the case of one field with the size `1` is `Decaying g`.

A sequence `G n` of fields, indexed by the integers, has `SummableJets` if each `G n` is smooth
with bounded weighted jets and the weighted jets of order `k ≤ |n|` with weight exponent
`N ≤ |n|` are at most `2^(-|n|)`. Its sum is `Decaying`. Small families, evaluated at widths that
are small enough, give such sequences.

Why the sum is `Decaying`: for fixed `k` and `N`, all `n` except finitely many have `k ≤ |n|`
and `N ≤ |n|`. So the weighted jets of order `k` with weight exponent `N` have a summable bound
that does not depend on the point (`SummableJets.exists_summable`). The series is then
differentiated term by term, and the bounds of the terms add up.

`SmallAtEnds η g` is a different smallness, below a function `η` of time on `(0, 1)`. The values
of `g` are at most `η t` at every time of `(0, 1)`. The weighted derivatives up to a given order
are at most `η t` at the times of `(0, 1)` outside a compact interval that depends on the order.

## Main results

* **definition** `NavierStokes.AnalyticForce.Small S s g`: the family `g` is `O(s)` on `S` in
  every weighted `C^k` norm.
* **definition** `NavierStokes.AnalyticForce.Decaying g`: the field `g` is smooth and each of
  its derivatives decays faster than every power of `‖x‖`, uniformly in time.
* **definition** `NavierStokes.AnalyticForce.SummableJets G`: the weighted jets of the sequence
  `G` are summable in the sense above.
* **definition** `NavierStokes.AnalyticForce.SmallAtEnds η g`: the field `g` is at most `η t` at
  every time of `(0, 1)`, and so is each of its weighted derivatives at the times outside a
  compact interval of `(0, 1)` that depends on the order.
* **general lemma** `NavierStokes.AnalyticForce.Small.mollify_sub`: `mollify ρ w - w` is small for
  the widths `|ρ| ≤ 1` with the size `|ρ|`, for smooth `w` with compact support and values in a
  complete space.
* **general lemma** `NavierStokes.AnalyticForce.Small.clm_comp`, `Small.fderiv`, `Small.add`,
  `Small.bilin_left`, `Small.bilin_right`, `Small.time_smul`: the closure properties, for every
  small family.
* **general lemma** `NavierStokes.AnalyticForce.Small.exists_width`: for every `ε > 0`, finitely
  many weighted jets of a family that is small in the width are at most `ε` if `|ρ| ≤ δ`, for some
  `0 < δ ≤ 1`.
* **general lemma** `NavierStokes.AnalyticForce.SummableJets.of_small`: families that are small in
  the width, taken at widths `|ρ n| ≤ 1` at which the weighted jets of order `k ≤ |n|` with weight
  exponent `N ≤ |n|` are at most `2^(-|n|)`, form a sequence with summable jets.
* **general lemma** `NavierStokes.AnalyticForce.SummableJets.decaying_tsum`,
  `SummableJets.iteratedFDeriv_tsum`: the sum of a sequence with summable jets and values in a
  complete space is `Decaying`, and derivatives are taken term by term.

## Relations

* Uses, of this folder: `mollify`, `moment` and `weighted_mollify_sub_le` of
  `NavierStokes.AnalyticForce.Gaussian`, and the class `BoundedSmooth` with
  `BoundedSmooth.of_hasCompactSupport` of `NavierStokes.AnalyticForce.Average`.
  `Small.mollify_sub` restates `weighted_mollify_sub_le` for fields with compact support: the
  radius `R` and the bound `C` for the derivative come from the support and are no longer
  hypotheses.
* Uses, of the older library: `NavierStokes.JetBounds.norm_jet_comp_linear` of
  `NavierStokes.Analysis.Calculus.JetBounds`, for a function of time read as a field on
  space-time (`BoundedSmooth.comp_fst`).
* Uses, of Mathlib: `ContinuousLinearMap.norm_iteratedFDeriv_comp_left` and
  `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear` for the closure properties;
  `contDiff_tsum`, `iteratedFDeriv_tsum_apply` and `fderiv_tsum_apply` of
  `Mathlib.Analysis.Calculus.SmoothSeries` for the series.
* Used by, in this folder: `NavierStokes.AnalyticForce.Companion` (`Small.mollify_sub`,
  `Small.time_smul`, `Small.exists_width`, `SummableJets.of_small`,
  `SummableJets.decaying_tsum`, `Decaying`, `SmallAtEnds`);
  `NavierStokes.AnalyticForce.ClayForce` (`Decaying`, `decaying_iff`);
  `NavierStokes.AnalyticForce.Theorem` (`Decaying`, `SmallAtEnds`).

## What stays open

* `SmallAtEnds η g` controls the derivatives of `g` only at the times of `(0, 1)` outside a
  compact interval `[a, b]`, and the interval depends on the order `j`. Nothing is asked of the
  derivatives of `g` at the times of `[a, b]`, and the definition does not ask that `g` is
  smooth.
* The constants and the thresholds are not evaluated. `Small` and `Decaying` ask that a constant
  `C` exists for each `k` and `N`, and `Small.exists_width` proves that a threshold `δ > 0`
  exists; no value is computed.
* `SummableJets` prescribes the bound `2^(-|n|)` only for the orders `k ≤ |n|` and the weight
  exponents `N ≤ |n|`. For the other weighted jets it asks only that they are bounded. So the
  constants of the sum in `SummableJets.decaying_tsum` are not prescribed.
* Analyticity is not proved in this file; no statement here is about analytic functions.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space SpaceTime)

variable {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-! ## Fields with bounded derivatives -/

/-- A smooth function of time with bounded derivatives, read as a field on space-time, is
smooth with bounded derivatives. -/
theorem BoundedSmooth.comp_fst {c : ℝ → F} (hc : BoundedSmooth c) :
    BoundedSmooth fun z : SpaceTime ↦ c z.1 := by
  refine ⟨hc.contDiff.comp contDiff_fst, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hc.bound k
  refine ⟨C, fun z ↦ ?_⟩
  -- the jet of the composition with the projection to the time, a linear map of norm ≤ 1
  have h : ‖iteratedFDeriv ℝ k (fun z : SpaceTime ↦ c z.1) z‖ ≤
      ‖iteratedFDeriv ℝ k c z.1‖ * ‖ContinuousLinearMap.fst ℝ ℝ Space‖ ^ k :=
    JetBounds.norm_jet_comp_linear isOpen_univ hc.contDiff.contDiffOn
      (ContinuousLinearMap.fst ℝ ℝ Space) (mem_univ _) k
  have h1 : ‖ContinuousLinearMap.fst ℝ ℝ Space‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ Space)
  calc ‖iteratedFDeriv ℝ k (fun z : SpaceTime ↦ c z.1) z‖
      ≤ ‖iteratedFDeriv ℝ k c z.1‖ * ‖ContinuousLinearMap.fst ℝ ℝ Space‖ ^ k := h
    _ ≤ ‖iteratedFDeriv ℝ k c z.1‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hC _

/-! ## Small families -/

/-- A family `g i` of fields on space-time that is `O(s i)` for `i ∈ S` in every weighted `C^k`
norm: each `g i` is smooth, and for all `k` and `N` there is `C` with
`(1 + ‖x‖) ^ N * ‖D^k (g i) (t, x)‖ ≤ C * s i` for all `i ∈ S` and all points. -/
structure Small {ι : Type*} (S : Set ι) (s : ι → ℝ) (g : ι → SpaceTime → F) : Prop where
  /-- Every member of the family is smooth on space-time. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (g i)
  /-- Each weighted jet of the members with index in `S` is at most a constant times the size. -/
  bound : ∀ k N : ℕ, ∃ C : ℝ, ∀ i ∈ S, ∀ z : SpaceTime,
    (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (g i) z‖ ≤ C * s i

/-- The widths `|ρ| ≤ 1` of the Gaussian averages. -/
def widths : Set ℝ := {ρ | |ρ| ≤ 1}

/-- A field on space-time that is smooth and whose derivatives of every order decay faster than
every power of `‖x‖`, uniformly in time: for all `k` and `N` there is `C` with
`(1 + ‖x‖) ^ N * ‖D^k g (t, x)‖ ≤ C` at all points. -/
def Decaying (g : SpaceTime → F) : Prop :=
  Small (univ : Set Unit) (fun _ ↦ 1) fun _ ↦ g

/-- The weight `(1 + ‖x‖) ^ N` is nonnegative. -/
private theorem weight_nonneg (N : ℕ) (z : SpaceTime) : 0 ≤ (1 + ‖z.2‖) ^ N :=
  pow_nonneg (by linarith [norm_nonneg z.2]) N

/-- **The Gaussian average is close to the field.** For a smooth field `w` with compact support and
values in a complete space the family `mollify ρ w - w` is small for `|ρ| ≤ 1`, with the size `|ρ|`.

Why it matters: the families that are small in the width in
`NavierStokes.AnalyticForce.Companion` (`SlabField.small_piece`, `SlabField.small_crossPiece`)
are built from this one.

Proof idea: a smooth field with compact support has bounded derivatives and vanishes for
`‖x‖ > R` for some `R ≥ 0`, so `weighted_mollify_sub_le` gives the bound with the constant
`C * moment N R`, where `C` bounds the derivative of order `k + 1`. -/
theorem Small.mollify_sub [CompleteSpace F] {w : SpaceTime → F} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) : Small widths abs fun ρ z ↦ mollify ρ w z - w z := by
  have hb : BoundedSmooth w := .of_hasCompactSupport hw hs
  refine ⟨fun ρ ↦ (hb.mollify ρ).contDiff.sub hw, fun k N ↦ ?_⟩
  -- the support lies in a ball of radius `R`, so the field vanishes for `‖x‖ > max R 0`
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : SpaceTime)
  obtain ⟨C, hC⟩ := hb.bound (k + 1)
  have hzero : ∀ z : SpaceTime, max R 0 < ‖z.2‖ → w z = 0 := by
    intro z hz
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have h1 : ‖z‖ ≤ R := by simpa using hR hmem
    have h2 : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
    linarith [le_max_left R 0]
  refine ⟨C * moment N (max R 0), fun ρ hρ z ↦ ?_⟩
  exact (weighted_mollify_sub_le hb (le_max_right R 0) hzero N hρ hC z).trans
    (le_of_eq (mul_comm _ _))

section Closure

variable {ι : Type*} {S : Set ι} {s : ι → ℝ}

/-- The image of a small family under a continuous linear map is small.

Why it matters: the time derivative, the Laplacian and the pressure gradient of a correction
are continuous linear maps of its derivatives (`decaying_forceCorr` of
`NavierStokes.AnalyticForce.Companion` uses the case `Decaying.clm_comp`).

Proof idea: the jet of order `k` of `L ∘ g` has norm at most `‖L‖` times the norm of the jet of
`g`. -/
theorem Small.clm_comp {g : ι → SpaceTime → F} (hg : Small S s g) (L : F →L[ℝ] G) :
    Small S s fun i z ↦ L (g i z) := by
  refine ⟨fun i ↦ L.contDiff.comp (hg.contDiff i), fun k N ↦ ?_⟩
  obtain ⟨C, hC⟩ := hg.bound k N
  refine ⟨‖L‖ * C, fun i hi z ↦ ?_⟩
  have h := L.norm_iteratedFDeriv_comp_left (hg.contDiff i).contDiffAt (x := z)
    (Core.natCast_le_infty k)
  calc (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (fun z ↦ L (g i z)) z‖
      ≤ (1 + ‖z.2‖) ^ N * (‖L‖ * ‖iteratedFDeriv ℝ k (g i) z‖) :=
        mul_le_mul_of_nonneg_left h (weight_nonneg N z)
    _ = ‖L‖ * ((1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (g i) z‖) := by ring
    _ ≤ ‖L‖ * (C * s i) := mul_le_mul_of_nonneg_left (hC i hi z) (norm_nonneg L)
    _ = ‖L‖ * C * s i := by ring

/-- The derivatives of a small family form a small family.

Why it matters: the terms of the Navier-Stokes residual contain derivatives of the corrections,
for example the cross terms (`SlabField.small_crossPiece`).

Proof idea: the jet of order `k` of the derivative has the norm of the jet of order `k + 1` of
the field. -/
theorem Small.fderiv {g : ι → SpaceTime → F} (hg : Small S s g) :
    Small S s fun i ↦ fderiv ℝ (g i) := by
  refine ⟨fun i ↦ (hg.contDiff i).fderiv_right le_rfl, fun k N ↦ ?_⟩
  obtain ⟨C, hC⟩ := hg.bound (k + 1) N
  exact ⟨C, fun i hi z ↦ by rw [norm_iteratedFDeriv_fderiv]; exact hC i hi z⟩

/-- The sum of two small families is small.

Why it matters: the cross terms of a correction are a sum of two small terms
(`SlabField.small_crossPiece`).

Proof idea: the jet of a sum is the sum of the jets; by the triangle inequality the constants
add. -/
theorem Small.add {g₁ g₂ : ι → SpaceTime → F} (h₁ : Small S s g₁) (h₂ : Small S s g₂) :
    Small S s fun i z ↦ g₁ i z + g₂ i z := by
  refine ⟨fun i ↦ (h₁.contDiff i).add (h₂.contDiff i), fun k N ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h₁.bound k N
  obtain ⟨C₂, hC₂⟩ := h₂.bound k N
  refine ⟨C₁ + C₂, fun i hi z ↦ ?_⟩
  have hk := Core.natCast_le_infty k
  -- the jet of the sum is the sum of the jets
  have h : iteratedFDeriv ℝ k (fun z ↦ g₁ i z + g₂ i z) z =
      iteratedFDeriv ℝ k (g₁ i) z + iteratedFDeriv ℝ k (g₂ i) z :=
    iteratedFDeriv_add_apply (f := g₁ i) (g := g₂ i) ((h₁.contDiff i).of_le hk).contDiffAt
      ((h₂.contDiff i).of_le hk).contDiffAt
  rw [h]
  calc (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (g₁ i) z + iteratedFDeriv ℝ k (g₂ i) z‖
      ≤ (1 + ‖z.2‖) ^ N * (‖iteratedFDeriv ℝ k (g₁ i) z‖ + ‖iteratedFDeriv ℝ k (g₂ i) z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg N z)
    _ = (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (g₁ i) z‖ +
          (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (g₂ i) z‖ := by ring
    _ ≤ C₁ * s i + C₂ * s i := add_le_add (hC₁ i hi z) (hC₂ i hi z)
    _ = (C₁ + C₂) * s i := by ring

/-- A continuous bilinear map applied to a small family and to a field that is smooth with
bounded derivatives gives a small family.

Why it matters: the advection terms are bilinear in a correction and a field with bounded
derivatives (`SlabField.small_crossPiece`).

Proof idea: the Leibniz bound `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear` bounds
the jet of order `k` by `‖B‖` times a sum of products of jets of `g` and of `w`. The weight
`(1 + ‖x‖) ^ N` goes to the jets of `g`. -/
theorem Small.bilin_left {g : ι → SpaceTime → F} (hg : Small S s g) (B : F →L[ℝ] G →L[ℝ] H)
    {w : SpaceTime → G} (hw : BoundedSmooth w) : Small S s fun i z ↦ B (g i z) (w z) := by
  refine ⟨fun i ↦ B.isBoundedBilinearMap.contDiff.comp ((hg.contDiff i).prodMk hw.contDiff),
    fun k N ↦ ?_⟩
  -- constants for the weighted jets of `g` and for the jets of `w`
  choose Cg hCg using fun j ↦ hg.bound j N
  choose Cw hCw using hw.bound
  refine ⟨‖B‖ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Cg j * Cw (k - j),
    fun i hi z ↦ ?_⟩
  -- the Leibniz bound for the jet of order `k` of the bilinear expression
  have h := B.norm_iteratedFDeriv_le_of_bilinear (hg.contDiff i) hw.contDiff z
    (Core.natCast_le_infty k)
  -- term by term: the weight goes to the jet of `g`
  have hsum : (1 + ‖z.2‖) ^ N * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (g i) z‖ * ‖iteratedFDeriv ℝ (k - j) w z‖ ≤
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Cg j * Cw (k - j)) * s i := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := hCg j i hi z
    have h2 := hCw (k - j) z
    have h3 : 0 ≤ (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ j (g i) z‖ :=
      mul_nonneg (weight_nonneg N z) (norm_nonneg _)
    calc (1 + ‖z.2‖) ^ N * ((k.choose j : ℝ) * ‖iteratedFDeriv ℝ j (g i) z‖ *
          ‖iteratedFDeriv ℝ (k - j) w z‖)
        = (k.choose j : ℝ) * ((1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ j (g i) z‖) *
            ‖iteratedFDeriv ℝ (k - j) w z‖ := by ring
      _ ≤ (k.choose j : ℝ) * (Cg j * s i) * Cw (k - j) := by
          have h4 : 0 ≤ Cg j * s i := h3.trans h1
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) h4)
      _ = (k.choose j : ℝ) * Cg j * Cw (k - j) * s i := by ring
  calc (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (fun z ↦ B (g i z) (w z)) z‖
      ≤ (1 + ‖z.2‖) ^ N * (‖B‖ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (g i) z‖ * ‖iteratedFDeriv ℝ (k - j) w z‖) :=
        mul_le_mul_of_nonneg_left h (weight_nonneg N z)
    _ = ‖B‖ * ((1 + ‖z.2‖) ^ N * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (g i) z‖ * ‖iteratedFDeriv ℝ (k - j) w z‖) := by ring
    _ ≤ ‖B‖ * ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Cg j * Cw (k - j)) * s i) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg B)
    _ = ‖B‖ * (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Cg j * Cw (k - j)) * s i := by
        ring

/-- A continuous bilinear map applied to a field that is smooth with bounded derivatives and
to a small family gives a small family.

Why it matters: the cross terms contain the correction in each of the two arguments of the
advection (`SlabField.small_crossPiece`).

Proof idea: `Small.bilin_left` for the flipped bilinear map. -/
theorem Small.bilin_right {g : ι → SpaceTime → G} (hg : Small S s g) (B : F →L[ℝ] G →L[ℝ] H)
    {w : SpaceTime → F} (hw : BoundedSmooth w) : Small S s fun i z ↦ B (w z) (g i z) :=
  hg.bilin_left B.flip hw

/-- A small family multiplied by a smooth function of time with bounded derivatives is small.

Why it matters: the corrections of the companion carry the factor `bump n(t)`
(`SlabField.small_piece`).

Proof idea: `Small.bilin_right` for the scalar multiplication, with the function of time read
as a field on space-time (`BoundedSmooth.comp_fst`). -/
theorem Small.time_smul {g : ι → SpaceTime → F} (hg : Small S s g) {c : ℝ → ℝ}
    (hc : BoundedSmooth c) : Small S s fun i z ↦ c z.1 • g i z :=
  hg.bilin_right (ContinuousLinearMap.lsmul ℝ ℝ) hc.comp_fst

end Closure

/-- For every `ε > 0`, finitely many weighted jets of a family that is small in the width are at
most `ε` whenever `|ρ| ≤ δ`, for some `0 < δ ≤ 1`: the jets of order and weight exponent up to `M`.

Why it matters: these `δ` give the thresholds for the widths in `exists_admissible` of
`NavierStokes.AnalyticForce.Companion`.

Proof idea: let `S` be the sum of the absolute values of the constants of the jets with
`k, N ≤ M`. Then `δ = min 1 (ε / (S + 1))` works, because each of these jets is at most
`S * |ρ|`. -/
theorem Small.exists_width {g : ℝ → SpaceTime → F} (hg : Small widths abs g) (M : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ρ : ℝ, |ρ| ≤ δ → ∀ k ≤ M, ∀ N ≤ M,
      ∀ z : SpaceTime, (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (g ρ) z‖ ≤ ε := by
  choose C hC using fun k N ↦ hg.bound k N
  -- `S` bounds the finitely many constants with `k, N ≤ M`
  set S : ℝ := ∑ k ∈ Finset.range (M + 1), ∑ N ∈ Finset.range (M + 1), |C k N| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun N _ ↦ abs_nonneg _
  have hle : ∀ k ≤ M, ∀ N ≤ M, |C k N| ≤ S := by
    intro k hk N hN
    have h1 : |C k N| ≤ ∑ N ∈ Finset.range (M + 1), |C k N| :=
      Finset.single_le_sum (f := fun N ↦ |C k N|) (fun N _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have h2 : ∑ N ∈ Finset.range (M + 1), |C k N| ≤ S :=
      Finset.single_le_sum (f := fun k ↦ ∑ N ∈ Finset.range (M + 1), |C k N|)
        (fun k _ ↦ Finset.sum_nonneg fun N _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega))
    exact h1.trans h2
  have hS1 : 0 < S + 1 := by linarith
  -- the threshold is `min 1 (ε / (S + 1))`
  refine ⟨min 1 (ε / (S + 1)), lt_min one_pos (div_pos hε hS1), min_le_left _ _,
    fun ρ hρ k hk N hN z ↦ ?_⟩
  have hρ1 : |ρ| ≤ 1 := hρ.trans (min_le_left _ _)
  have hρ2 : |ρ| ≤ ε / (S + 1) := hρ.trans (min_le_right _ _)
  calc (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (g ρ) z‖ ≤ C k N * |ρ| := hC k N ρ hρ1 z
    _ ≤ |C k N| * |ρ| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg ρ)
    _ ≤ (S + 1) * (ε / (S + 1)) :=
        mul_le_mul ((hle k hk N hN).trans (by linarith)) hρ2 (abs_nonneg ρ) hS1.le
    _ = ε := by field_simp

/-! ## Decaying fields -/

/-- A field is `Decaying` if and only if it is smooth and each of its weighted jets is
bounded. -/
theorem decaying_iff {g : SpaceTime → F} : Decaying g ↔ ContDiff ℝ ∞ g ∧
    ∀ k N : ℕ, ∃ C : ℝ, ∀ z : SpaceTime, (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k g z‖ ≤ C := by
  constructor
  · intro h
    refine ⟨h.contDiff (), fun k N ↦ ?_⟩
    obtain ⟨C, hC⟩ := h.bound k N
    exact ⟨C, fun z ↦ by simpa using hC () (mem_univ _) z⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ ↦ h1, fun k N ↦ ?_⟩
    obtain ⟨C, hC⟩ := h2 k N
    exact ⟨C, fun _ _ z ↦ by simpa using hC z⟩

/-- A decaying field is smooth with bounded derivatives. -/
theorem Decaying.boundedSmooth {g : SpaceTime → F} (hg : Decaying g) : BoundedSmooth g := by
  obtain ⟨h1, h2⟩ := decaying_iff.1 hg
  refine ⟨h1, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := h2 k 0
  exact ⟨C, fun z ↦ by simpa using hC z⟩

/-- The derivative of a decaying field is decaying. -/
theorem Decaying.fderiv {g : SpaceTime → F} (hg : Decaying g) : Decaying (fderiv ℝ g) :=
  Small.fderiv hg

/-- The image of a decaying field under a continuous linear map is decaying. -/
theorem Decaying.clm_comp {g : SpaceTime → F} (hg : Decaying g) (L : F →L[ℝ] G) :
    Decaying fun z ↦ L (g z) :=
  Small.clm_comp hg L

/-- The sum of two decaying fields is decaying. -/
theorem Decaying.add {g₁ g₂ : SpaceTime → F} (h₁ : Decaying g₁) (h₂ : Decaying g₂) :
    Decaying fun z ↦ g₁ z + g₂ z :=
  Small.add h₁ h₂

/-- A continuous bilinear map applied to a decaying field and to a field that is smooth with
bounded derivatives gives a decaying field. -/
theorem Decaying.bilin_left {g : SpaceTime → F} (hg : Decaying g) (B : F →L[ℝ] G →L[ℝ] H)
    {w : SpaceTime → G} (hw : BoundedSmooth w) : Decaying fun z ↦ B (g z) (w z) :=
  Small.bilin_left hg B hw

/-! ## Fields below a function of time, with their derivatives toward the ends -/

/-- **Smallness toward the ends of the time interval `(0, 1)`.** The field `g` is at most `η t`
in norm at every point of every time `0 < t < 1`, and for every `j` there is a compact interval
`[a, b]` inside `(0, 1)` such that at the times `t` of `(0, 1)` outside `[a, b]` the derivatives
of `g` in `(t, x)` of every order `k ≤ j`, with the weight `(1 + ‖x‖) ^ j`, are at most `η t`. The
interval depends on `j`. Nothing is asked of the derivatives of `g` at the times of `[a, b]`,
and the definition does not ask that `g` is smooth. -/
def SmallAtEnds (η : ℝ → ℝ) (g : SpaceTime → F) : Prop :=
  (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space, ‖g (t, x)‖ ≤ η t) ∧
    ∀ j : ℕ, ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Icc a b → ∀ x : Space,
      ∀ k ≤ j, (1 + ‖x‖) ^ j * ‖iteratedFDeriv ℝ k g (t, x)‖ ≤ η t

/-! ## Sequences with summable jets -/

/-- A sequence of fields on space-time, indexed by the integers, whose weighted jets are
summable: each `G n` is smooth, each weighted jet `(1 + ‖x‖) ^ N * ‖D^k (G n) (t, x)‖` is
bounded, and it is at most `2^(-|n|)` when `k ≤ |n|` and `N ≤ |n|`. -/
structure SummableJets (G : ℤ → SpaceTime → F) : Prop where
  /-- Every field of the sequence is smooth on space-time. -/
  contDiff : ∀ n, ContDiff ℝ ∞ (G n)
  /-- Each weighted jet of each field is bounded. -/
  bound : ∀ (k N : ℕ) (n : ℤ), ∃ C : ℝ, ∀ z : SpaceTime,
    (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (G n) z‖ ≤ C
  /-- The weighted jets of order `k ≤ |n|` with weight exponent `N ≤ |n|` of the field number `n`
  are at most `2^(-|n|)`. -/
  small : ∀ (k N : ℕ) (n : ℤ), k ≤ n.natAbs → N ≤ n.natAbs → ∀ z : SpaceTime,
    (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (G n) z‖ ≤ (1 / 2 : ℝ) ^ n.natAbs

/-- Families that are small in the width, evaluated at widths `|ρ n| ≤ 1` at which the weighted
jets of order `k ≤ |n|` with weight exponent `N ≤ |n|` are at most `2^(-|n|)`, form a sequence
with summable jets. Such widths exist by `Small.exists_width`.

Why it matters: with `Small.exists_width` this gives the sequences with summable jets in
`exists_admissible` of `NavierStokes.AnalyticForce.Companion`.

Proof idea: smoothness and a bound for each weighted jet come from the small family at the
width `ρ n`; the bound `2^(-|n|)` is the hypothesis. -/
theorem SummableJets.of_small {g : ℤ → ℝ → SpaceTime → F} (hg : ∀ n, Small widths abs (g n))
    {ρ : ℤ → ℝ} (hρ : ∀ n, |ρ n| ≤ 1)
    (hsmall : ∀ n : ℤ, ∀ k ≤ n.natAbs, ∀ N ≤ n.natAbs, ∀ z : SpaceTime,
      (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (g n (ρ n)) z‖ ≤ (1 / 2 : ℝ) ^ n.natAbs) :
    SummableJets fun n ↦ g n (ρ n) := by
  refine ⟨fun n ↦ (hg n).contDiff (ρ n), fun k N n ↦ ?_, fun k N n hk hN z ↦ hsmall n k hk N hN z⟩
  obtain ⟨C, hC⟩ := (hg n).bound k N
  exact ⟨C * |ρ n|, fun z ↦ hC (ρ n) (hρ n) z⟩

/-- The sequence `2^(-|n|)` is summable over the integers. -/
private theorem summable_half_pow_natAbs : Summable fun n : ℤ ↦ (1 / 2 : ℝ) ^ n.natAbs := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using summable_geometric_two
  · simpa using summable_geometric_two

variable {G' : ℤ → SpaceTime → F}

/-- For each `k` and `N` the weighted jets of a sequence with summable jets have a summable
bound that does not depend on the point. -/
theorem SummableJets.exists_summable (hG : SummableJets G') (k N : ℕ) :
    ∃ v : ℤ → ℝ, Summable v ∧ ∀ n z, (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (G' n) z‖ ≤ v n := by
  choose C hC using fun n ↦ hG.bound k N n
  -- the bound: `2^(-|n|)` if `max k N ≤ |n|`, the constant of the field `n` otherwise
  refine ⟨fun n ↦ if max k N ≤ n.natAbs then (1 / 2 : ℝ) ^ n.natAbs else C n, ?_, fun n z ↦ ?_⟩
  -- it differs from `2^(-|n|)` at finitely many `n`, so it is summable
  · have hfin : {n : ℤ | ¬ max k N ≤ n.natAbs}.Finite := by
      refine (Set.finite_Icc (-(max k N : ℤ)) (max k N)).subset fun n hn ↦ ?_
      have hn' : ¬ max k N ≤ n.natAbs := hn
      rw [Set.mem_Icc]
      omega
    refine summable_half_pow_natAbs.congr_cofinite
      (eventually_cofinite.2 (hfin.subset fun n hn ↦ ?_))
    exact fun hle ↦ hn (by simp only [hle, ↓reduceIte])
  · change _ ≤ if max k N ≤ n.natAbs then (1 / 2 : ℝ) ^ n.natAbs else C n
    split_ifs with h
    · exact hG.small k N n ((le_max_left k N).trans h) ((le_max_right k N).trans h) z
    · exact hC n z

/-- The norms of the jets, without weight, have a summable bound. -/
private theorem SummableJets.exists_summable_norm (hG : SummableJets G') (k : ℕ) :
    ∃ v : ℤ → ℝ, Summable v ∧ ∀ n z, ‖iteratedFDeriv ℝ k (G' n) z‖ ≤ v n := by
  obtain ⟨v, hv, hle⟩ := hG.exists_summable k 0
  exact ⟨v, hv, fun n z ↦ by simpa using hle n z⟩

variable [CompleteSpace F]

/-- The sum of a sequence with summable jets is smooth. -/
theorem SummableJets.contDiff_tsum (hG : SummableJets G') :
    ContDiff ℝ ∞ fun z ↦ ∑' n, G' n z := by
  choose v hv hle using fun k ↦ hG.exists_summable_norm k
  exact _root_.contDiff_tsum (N := ⊤) hG.contDiff (fun k _ ↦ hv k) fun k n z _ ↦ hle k n z

/-- Derivatives of the sum of a sequence with summable jets are taken term by term.

Why it matters: bounds for the jets of the terms pass to the jets of the sum
(`SummableJets.tsum_bound`).

Proof idea: for each order the norms of the jets have a summable bound that does not depend on
the point (`SummableJets.exists_summable`), so `iteratedFDeriv_tsum_apply` of Mathlib applies. -/
theorem SummableJets.iteratedFDeriv_tsum (hG : SummableJets G') (k : ℕ) (z : SpaceTime) :
    iteratedFDeriv ℝ k (fun z ↦ ∑' n, G' n z) z = ∑' n, iteratedFDeriv ℝ k (G' n) z := by
  choose v hv hle using fun k ↦ hG.exists_summable_norm k
  exact _root_.iteratedFDeriv_tsum_apply (N := ⊤) hG.contDiff (fun k _ ↦ hv k)
    (fun k n z _ ↦ hle k n z) le_top z

/-- The values of a sequence with summable jets are summable at every point. -/
theorem SummableJets.summable (hG : SummableJets G') (z : SpaceTime) :
    Summable fun n ↦ G' n z := by
  obtain ⟨v, hv, hle⟩ := hG.exists_summable_norm 0
  exact Summable.of_norm_bounded hv fun n ↦ by simpa using hle n z

/-- The derivatives of a sequence with summable jets are summable at every point. -/
theorem SummableJets.summable_fderiv (hG : SummableJets G') (z : SpaceTime) :
    Summable fun n ↦ fderiv ℝ (G' n) z := by
  obtain ⟨v, hv, hle⟩ := hG.exists_summable_norm 1
  exact Summable.of_norm_bounded hv fun n ↦ by simpa using hle n z

/-- The derivative of the sum of a sequence with summable jets is the sum of the derivatives. -/
theorem SummableJets.fderiv_tsum (hG : SummableJets G') (z : SpaceTime) :
    fderiv ℝ (fun z ↦ ∑' n, G' n z) z = ∑' n, fderiv ℝ (G' n) z := by
  obtain ⟨v, hv, hle⟩ := hG.exists_summable_norm 1
  exact fderiv_tsum_apply hv (fun n ↦ (hG.contDiff n).differentiable (by simp))
    (fun n x ↦ by simpa using hle n x) (hG.summable z) z

/-- The weighted jets of the sum of a sequence with summable jets are bounded. -/
theorem SummableJets.tsum_bound (hG : SummableJets G') (k N : ℕ) :
    ∃ C : ℝ, ∀ z : SpaceTime,
      (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (fun z ↦ ∑' n, G' n z) z‖ ≤ C := by
  obtain ⟨v, hv, hle⟩ := hG.exists_summable k N
  obtain ⟨v₀, hv₀, hle₀⟩ := hG.exists_summable_norm k
  refine ⟨∑' n, v n, fun z ↦ ?_⟩
  -- differentiate term by term, then use the summable bound of the weighted jets
  rw [hG.iteratedFDeriv_tsum k z]
  have hsn : Summable fun n ↦ ‖iteratedFDeriv ℝ k (G' n) z‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hle₀ n z) hv₀
  calc (1 + ‖z.2‖) ^ N * ‖∑' n, iteratedFDeriv ℝ k (G' n) z‖
      ≤ (1 + ‖z.2‖) ^ N * ∑' n, ‖iteratedFDeriv ℝ k (G' n) z‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsn) (weight_nonneg N z)
    _ = ∑' n, (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (G' n) z‖ := tsum_mul_left.symm
    _ ≤ ∑' n, v n := (hsn.mul_left _).tsum_le_tsum (fun n ↦ hle n z) hv

/-- The sum of a sequence of fields with summable jets, with values in a complete space, is a
decaying field: it is smooth on space-time, and each of its derivatives in `(t, x)`, times every
power of `1 + ‖x‖`, is bounded.

Why it matters: the corrections of velocity and pressure of the companion and the sum of the
cross terms are such sums (`decaying_velCorr`, `decaying_preCorr`, `decaying_forceCorr` of
`NavierStokes.AnalyticForce.Companion`).

Proof idea: the sum is smooth (`SummableJets.contDiff_tsum`). Its derivatives are taken term by
term, and the weighted jets of the terms have a summable bound (`SummableJets.tsum_bound`). -/
@[answers analytic : lemma]
theorem SummableJets.decaying_tsum (hG : SummableJets G') :
    Decaying fun z ↦ ∑' n, G' n z :=
  decaying_iff.2 ⟨hG.contDiff_tsum, hG.tsum_bound⟩

end NavierStokes.AnalyticForce
