/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyActualNorms.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.PeriodicLift
public import Euler.Torus.Hierarchy.LevelBounds
public import Euler.Torus.Hierarchy.ProductEstimates
public import Euler.Torus.Hierarchy.TwistedProfiles
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Basic.Real.Pointwise

/-!
# The finite norms of Appendix D on the profiles of the expansion

A profile `f(t, a, s)` of the expansion is measured by summing the suprema of its derivatives in
label and phase up to order `n`, with a factor `ℓ` per label derivative and `h` per phase
derivative. `TorusEuler.HierarchyTwistedProfile.unweightedSeminorm` takes the suprema over `[0, T]`,
and `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm` takes them for `f/γ` over `[t₀, T]`. Both
are real seminorms because a twisted profile and its derivatives are bounded.
`Euler.Torus.Hierarchy.TransverseNorms`, `Euler.Torus.Hierarchy.GraphNorms` and about seventy more
modules use them.

## Motivation

In which norms are the profiles of the finite expansion measured, and why are these norms finite?
This module defines the two norms of equation (D.1) in Appendix D of the paper, `‖f‖_[n]` and
`‖f‖_[n],γ`, on the profiles of Section 5, and proves their first properties, among them the
product estimate (D.4) of Lemma D.1. Theorem 5.6 states the bounds of the expansion at every
order in these norms, and the estimates of one step of the construction of Theorem 1.1
(Lemmas 5.8 to 5.10) are read off from them.

## The idea

A profile is a function `f(t, a, s)` of the time, the label and the phase. Its norm of order `n`
is a sum over the mixed derivatives in `(a, s)` of total order at most `n`. Each term is the
supremum of one derivative, in which every label derivative carries the factor `ℓ` (the radius of
the envelope) and every phase derivative the factor `h` (the width of the wave profile). A mixed
derivative is written as a sorted word in four letters, three for the label directions and one
for the phase, so that each multi-index is counted once. A weight `τ(t)` that depends only on the
time multiplies the profile at each time. It is applied after the times are restricted to a set
`A` and before any derivative is taken, so it does not change the orders in label and phase. With
`τ = 1` and all times of `[0, T]` the result is `‖f‖_[n]`. With `τ = 1/γ` and the times of
`[t₀, T]`, where `γ > 0` is the size of the seed at the origin relative to its maximum, it is
`‖f‖_[n],γ`.

The supremum in each term is a real number. A profile is smooth on the closed time slab, has
period one in the phase and is invariant under the shifts `(a, s) ↦ (a + n, s + k·n)` by the
vectors `n` of the lattice, so it and its derivatives are bounded by their maxima on a compact
cell. This is why the sums are seminorms with real values. The switch `holder` adds to each term
the half-Hölder quotients of the derivative. They are bounded by interpolation between the bound
for the derivative and the bound for its gradient.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm`: for a set of times
  `A ⊆ [0, T]` and a weight `τ` that is bounded on `A`, the seminorm of order `n` of `τ f` over the
  times of `A`, with the scales `ℓ` and `h`.
* **definition** `TorusEuler.HierarchyTwistedProfile.unweightedSeminorm`: the norm `‖f‖_[n]` of
  (D.1), with weight one over all of `[0, T]`.
* **definition** `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm`: the norm `‖f‖_[n],γ` of
  (D.1), with weight `1/γ` over `[t₀, T]`, for `γ` continuous and positive on `[t₀, T]`.
* **lemma** `TorusEuler.hierarchyTwistedMixedWord_bddAbove_weighted`: for every profile, every
  word and every weight bounded on `A ⊆ [0, T]`, the set of values whose supremum is one term of
  the norm is bounded above.
* **lemma** `TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_bilinear_le`: the product
  estimate (D.4). If `fg = B(f, g)` at the times of `A` for a bounded bilinear map `B`, and the
  weights satisfy `τ_fg = τ_f τ_g` on `A`, then the norm of order `n` of `fg` is at most
  `N 2ⁿ · 2 ‖B‖` times the product of the norms of order `n` of `f` and `g`, where `N` is the
  number of words of length at most `n`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.norm_mixedWord_le_amplitudeSeminorm`: at every
  time `t` of `[t₀, T]` and every point, each scaled derivative of `f` of order at most `n` is at
  most `γ(t) ‖f‖_[n],γ`.
* **lemma**
  `TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_le_amplitudeSeminorm_of_inactive`:
  if `γ ≤ 1` on `[t₀, T]` and `f` vanishes at the times before `t₀`, then `‖f‖_[n] ≤ ‖f‖_[n],γ`.
* **definition** `TorusEuler.HierarchyTwistedProfile.actualMeasuredLevels`: the table of the norms
  of the profiles and of the sources of an expansion, the oscillatory ones in `‖·‖_[n],γ` and the
  means in `‖·‖_[n]`, in the form that the induction over the levels takes.

## Relations

The sum over words `TorusEuler.hierarchyFiniteWordNorm`, the sets `TorusEuler.hierarchyJetValues`,
the words `TorusEuler.hierarchyAdmissibleWords`, the scaled directions
`TorusEuler.hierarchyMixedDirection` and the product rule
`TorusEuler.hierarchyFiniteWordNorm_bilinear_le` come from `Euler.Torus.Hierarchy.ProductEstimates`.
The profiles are `TorusEuler.HierarchyTwistedProfile` of `Euler.Torus.Hierarchy.TwistedProfiles`.
`boundedWeightSeminorm_bilinear_le` specializes the product rule to these profiles.
`actualMeasuredLevels` is `TorusEuler.HierarchyMeasuredLevels.ofProfiles`
(`Euler.Torus.Hierarchy.LevelBounds`) with the two norms of this module.

`unweightedSeminorm` and `amplitudeSeminorm` are the norms of every later estimate of the
expansion: about seventy modules of the folders `Hierarchy`, `Induction`, `Launch`, `Paper` and
`Terminal` use them, starting with `Euler.Torus.Hierarchy.TwistedCoefficientNorms` and
`Euler.Torus.Hierarchy.TransverseNorms`. The folder `Paper` states the product rule of Lemma D.1
for the general sum over words (`TorusEuler.paperLemmaD1_product`).

## What stays open

Nothing is estimated here: the module gives the norms and their general rules. The bounds for
the coefficients of a parent, for the two solves and for the sources of each level are proved in
the later modules of this folder. The comparison `‖f‖_[n] ≤ ‖f‖_[n],γ` needs `γ ≤ 1` and a profile
that vanishes before `t₀`. It does not apply to the means, which are present from time zero.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace NNReal Pointwise

namespace TorusEuler

section WordSeminorm

variable {ι T U E M : Type*} [Fintype ι] [LinearOrder ι]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup M] [Module ℝ M]

omit [Fintype ι] [LinearOrder ι] in
private theorem actualWord_zero (D : ι → U → U) (w : List ι) :
    phaseOperatorWord D w (0 : U → E) = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [phaseOperatorWord, ih]
    funext x
    change fderiv ℝ (fun _ : U => (0 : E)) x (D i x) = 0
    simp

omit [Fintype ι] [LinearOrder ι] in
private theorem actualWord_add {D : ι → U → U} (hD : ∀ i, ContDiff ℝ ∞ (D i))
    {f g : U → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : List ι) (x : U) :
    phaseOperatorWord D w (f + g) x = phaseOperatorWord D w f x + phaseOperatorWord D w g x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change fderiv ℝ (phaseOperatorWord D w (f + g)) x (D i x) = _
    rw [show phaseOperatorWord D w (f + g) =
      phaseOperatorWord D w f + phaseOperatorWord D w g from funext ih,
      fderiv_add ((contDiff_phaseOperatorWord hD hf w).differentiable (by simp) x)
        ((contDiff_phaseOperatorWord hD hg w).differentiable (by simp) x)]
    rfl

omit [Fintype ι] [LinearOrder ι] in
/-- Summing two smooth fields adds the supremum bounds of the same derivative word. -/
theorem actualJetValues_add_le (holder : Prop) {D : ι → U → U}
    (hD : ∀ i, ContDiff ℝ ∞ (D i)) (w : List ι) {f g : T → U → E}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hbdf : BddAbove (hierarchyJetValues holder D w f))
    (hbdg : BddAbove (hierarchyJetValues holder D w g)) :
    sSup (hierarchyJetValues holder D w (f + g)) ≤
      sSup (hierarchyJetValues holder D w f) + sSup (hierarchyJetValues holder D w g) := by
  let F := sSup (hierarchyJetValues holder D w f)
  let G := sSup (hierarchyJetValues holder D w g)
  have hF : 0 ≤ F := le_csSup hbdf (Or.inl rfl)
  have hG : 0 ≤ G := le_csSup hbdg (Or.inl rfl)
  refine csSup_le (s := hierarchyJetValues holder D w (f + g)) ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨t, x, rfl⟩ | ⟨hH, t, x, y, rfl⟩)
  · exact add_nonneg hF hG
  · change ‖phaseOperatorWord D w (f t + g t) x‖ ≤ F + G
    rw [actualWord_add hD (hf t) (hg t)]
    exact (norm_add_le _ _).trans (add_le_add
      (le_csSup hbdf (Or.inr (Or.inl ⟨t, x, rfl⟩)))
      (le_csSup hbdg (Or.inr (Or.inl ⟨t, x, rfl⟩))))
  · change ‖phaseOperatorWord D w (f t + g t) x - phaseOperatorWord D w (f t + g t) y‖ /
      Real.sqrt (dist x y) ≤ F + G
    rw [actualWord_add hD (hf t) (hg t), actualWord_add hD (hf t) (hg t), show
      phaseOperatorWord D w (f t) x + phaseOperatorWord D w (g t) x -
        (phaseOperatorWord D w (f t) y + phaseOperatorWord D w (g t) y) =
        (phaseOperatorWord D w (f t) x - phaseOperatorWord D w (f t) y) +
          (phaseOperatorWord D w (g t) x - phaseOperatorWord D w (g t) y) by abel]
    calc
      _ ≤ (‖phaseOperatorWord D w (f t) x - phaseOperatorWord D w (f t) y‖ +
            ‖phaseOperatorWord D w (g t) x - phaseOperatorWord D w (g t) y‖) /
            Real.sqrt (dist x y) :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)
      _ ≤ F + G := by
        rw [add_div]
        exact add_le_add (le_csSup hbdf (Or.inr (Or.inr ⟨hH, t, x, y, rfl⟩)))
          (le_csSup hbdg (Or.inr (Or.inr ⟨hH, t, x, y, rfl⟩)))

omit [Fintype ι] [LinearOrder ι] in
/-- Scalar multiplication scales each actual derivative supremum by the scalar norm. -/
theorem actualJetValues_smul (holder : Prop) {D : ι → U → U}
    (hD : ∀ i, ContDiff ℝ ∞ (D i)) (w : List ι) {f : T → U → E}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (c : ℝ) :
    hierarchyJetValues holder D w (c • f) = ‖c‖ • hierarchyJetValues holder D w f := by
  have hword (t : T) (x : U) :
      phaseOperatorWord D w ((c • f) t) x = c • phaseOperatorWord D w (f t) x :=
    phaseOperatorWord_const_smul hD (hf t) c w x
  ext r
  change r ∈ hierarchyJetValues holder D w (c • f) ↔
    r ∈ (fun q : ℝ => ‖c‖ • q) '' hierarchyJetValues holder D w f
  constructor
  · rintro (rfl | ⟨t, x, rfl⟩ | ⟨hH, t, x, y, rfl⟩)
    · exact ⟨0, Or.inl rfl, mul_zero _⟩
    · exact ⟨_, Or.inr (Or.inl ⟨t, x, rfl⟩), by simp only [hword, norm_smul, smul_eq_mul]⟩
    · refine ⟨_, Or.inr (Or.inr ⟨hH, t, x, y, rfl⟩), ?_⟩
      simp only [hword, ← smul_sub, norm_smul, smul_eq_mul, mul_div_assoc]
  · rintro ⟨q, (rfl | ⟨t, x, rfl⟩ | ⟨hH, t, x, y, rfl⟩), rfl⟩
    · exact Or.inl (mul_zero _)
    · exact Or.inr (Or.inl ⟨t, x, by simp only [hword, norm_smul, smul_eq_mul]⟩)
    · refine Or.inr (Or.inr ⟨hH, t, x, y, ?_⟩)
      simp only [hword, ← smul_sub, norm_smul, smul_eq_mul, mul_div_assoc]

/-- Summing the exact real suprema of the finite derivative family gives a
seminorm whenever these measurements are bounded on the profile space. -/
noncomputable def hierarchyFiniteWordSeminorm (holder : Prop) (D : ι → U → U)
    (n : ℕ) (slice : M →ₗ[ℝ] (T → U → E)) (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hSmooth : ∀ f t, ContDiff ℝ ∞ (slice f t))
    (hBounded : ∀ f w, w ∈ hierarchyAdmissibleWords ι n →
      BddAbove (hierarchyJetValues holder D w (slice f))) : Seminorm ℝ M :=
  Seminorm.of (fun f => hierarchyFiniteWordNorm holder D n (slice f))
    (fun f g => by
      simp only [hierarchyFiniteWordNorm, map_add, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun w hw => actualJetValues_add_le holder hD w
        (hSmooth f) (hSmooth g) (hBounded f w hw) (hBounded g w hw))
    (fun c f => by
      simp only [hierarchyFiniteWordNorm, map_smul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [actualJetValues_smul holder hD w (hSmooth f) c, Real.sSup_smul_of_nonneg (norm_nonneg c)]
      rfl)

/-- The value of `hierarchyFiniteWordSeminorm` on `f` is the sum over words
`hierarchyFiniteWordNorm` of the time slices of `f`. -/
@[simp] theorem hierarchyFiniteWordSeminorm_apply (holder : Prop) (D : ι → U → U)
    (n : ℕ) (slice : M →ₗ[ℝ] (T → U → E)) (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hSmooth : ∀ f t, ContDiff ℝ ∞ (slice f t))
    (hBounded : ∀ f w, w ∈ hierarchyAdmissibleWords ι n →
      BddAbove (hierarchyJetValues holder D w (slice f))) (f : M) :
    hierarchyFiniteWordSeminorm holder D n slice hD hSmooth hBounded f =
      hierarchyFiniteWordNorm holder D n (slice f) := rfl

/-- Each actual pointwise mixed jet is controlled by the finite norm. -/
theorem norm_word_le_hierarchyFiniteWordNorm (holder : Prop) {D : ι → U → U}
    {n : ℕ} {f : T → U → E}
    (hb : ∀ v ∈ hierarchyAdmissibleWords ι n, BddAbove (hierarchyJetValues holder D v f))
    {w : List ι} (hw : w ∈ hierarchyAdmissibleWords ι n) (t : T) (x : U) :
    ‖phaseOperatorWord D w (f t) x‖ ≤ hierarchyFiniteWordNorm holder D n f := by
  refine (le_csSup (hb w hw) (Or.inr (Or.inl ⟨t, x, rfl⟩))).trans ?_
  exact Finset.single_le_sum (fun v hv => le_csSup (hb v hv) (Or.inl rfl)) hw

/-- A common bound on the pointwise mixed jets controls their exact sum
with only the number of admissible multi-indices as a factor. -/
theorem hierarchyFiniteWordNorm_sup_le {D : ι → U → U} {n : ℕ} {f : T → U → E}
    {B : ℝ} (hB : 0 ≤ B)
    (hjets : ∀ w ∈ hierarchyAdmissibleWords ι n, ∀ t x,
      ‖phaseOperatorWord D w (f t) x‖ ≤ B) :
    hierarchyFiniteWordNorm False D n f ≤ (hierarchyAdmissibleWords ι n).card * B := by
  unfold hierarchyFiniteWordNorm
  calc
    _ ≤ ∑ _ ∈ hierarchyAdmissibleWords ι n, B := by
      refine Finset.sum_le_sum fun w hw => csSup_le
        (s := hierarchyJetValues False D w f) ⟨0, Or.inl rfl⟩ ?_
      rintro r (rfl | ⟨t, x, rfl⟩ | ⟨h, _⟩)
      · exact hB
      · exact hjets w hw t x
      · exact h.elim
    _ = _ := by simp

/-- Restricting the time parameter cannot increase the finite mixed norm. -/
theorem hierarchyFiniteWordNorm_restrict_time_le {S : Type*} (incl : S → T)
    (holder : Prop) {D : ι → U → U} {n : ℕ} {f : T → U → E}
    (hb : ∀ w ∈ hierarchyAdmissibleWords ι n, BddAbove (hierarchyJetValues holder D w f)) :
    hierarchyFiniteWordNorm holder D n (f ∘ incl) ≤ hierarchyFiniteWordNorm holder D n f := by
  unfold hierarchyFiniteWordNorm
  refine Finset.sum_le_sum fun w hw => csSup_le
    (s := hierarchyJetValues holder D w (f ∘ incl)) ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨t, x, rfl⟩ | ⟨hH, t, x, y, rfl⟩)
  · exact le_csSup (hb w hw) (Or.inl rfl)
  · exact le_csSup (hb w hw) (Or.inr (Or.inl ⟨incl t, x, rfl⟩))
  · exact le_csSup (hb w hw) (Or.inr (Or.inr ⟨hH, incl t, x, y, rfl⟩))

/-- Every admissible mixed multi-index remains admissible at higher order. -/
theorem hierarchyAdmissibleWords_mono (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Monotone (hierarchyAdmissibleWords ι) := by
  intro n m hnm w hw
  obtain ⟨hlen, hsorted⟩ := mem_hierarchyAdmissibleWords.mp hw
  exact mem_hierarchyAdmissibleWords.mpr ⟨hlen.trans hnm, hsorted⟩

/-- Adding higher orders can only increase the finite mixed norm. -/
theorem hierarchyFiniteWordNorm_mono_order (holder : Prop) {D : ι → U → U}
    {n m : ℕ} (hnm : n ≤ m) {f : T → U → E}
    (hb : ∀ w ∈ hierarchyAdmissibleWords ι m, BddAbove (hierarchyJetValues holder D w f)) :
    hierarchyFiniteWordNorm holder D n f ≤ hierarchyFiniteWordNorm holder D m f :=
  Finset.sum_le_sum_of_subset_of_nonneg (hierarchyAdmissibleWords_mono ι hnm)
    (fun w hw _ => le_csSup (hb w hw) (Or.inl rfl))

end WordSeminorm

noncomputable section

variable {T : ℝ} {k : Vec3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inclusion of the label and phase directions `(a, s)` into the directions `(t, a, s)` of a
profile point, with time component zero. -/
def hierarchyTwistedSliceInclusion : (Vec3 × ℝ) →L[ℝ] HierarchyProfilePoint :=
  inr ℝ ℝ (Vec3 × ℝ)

private theorem hierarchyTwistedSlice_hasFDerivAt (f : HierarchyTwistedProfile T k E)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
    HasFDerivAt (fun z => f.val.val.val (t, z))
      ((fderivWithin ℝ f.val.val.val (hierarchyProfileSlab T) (t, x)).comp
        hierarchyTwistedSliceInclusion) x := by
  have hf := ((HierarchySmoothProfile.smooth f.val.val).differentiableOn (by simp)
    (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hi : HasFDerivAt (fun z : Vec3 × ℝ => (t, z)) hierarchyTwistedSliceInclusion x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact hf.comp_hasFDerivAt x hi (Filter.Eventually.of_forall fun _ => ⟨ht, mem_univ _⟩)

/-- The full label-phase derivative of a twisted profile, with time held fixed. -/
def hierarchyTwistedSliceDerivative (hT : 0 < T) : HierarchyTwistedProfile T k E →ₗ[ℝ]
    HierarchyTwistedProfile T k ((Vec3 × ℝ) →L[ℝ] E) :=
  (HierarchyTwistedProfile.map ((compL ℝ (Vec3 × ℝ) HierarchyProfilePoint E).flip
    hierarchyTwistedSliceInclusion)).comp (HierarchyTwistedProfile.derivative hT)

/-- At a time `t` of `[0, T]`, the profile `hierarchyTwistedSliceDerivative hT f` is the Fréchet
derivative in `(a, s)` of the time slice `f(t, ·)`. -/
theorem hierarchyTwistedSliceDerivative_apply (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
    (hierarchyTwistedSliceDerivative hT f).val.val.val (t, x) =
      fderiv ℝ (fun z => f.val.val.val (t, z)) x := by
  have hx : (t, x) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  simp only [hierarchyTwistedSliceDerivative, LinearMap.comp_apply, HierarchyTwistedProfile.map_val,
    HierarchyPeriodicProfile.map_val, HierarchySmoothProfile.map_apply _ _ hx,
    HierarchyTwistedProfile.derivative_val, HierarchyPeriodicProfile.derivative_val,
    HierarchySmoothProfile.derivative_apply _ _ hx]
  exact (hierarchyTwistedSlice_hasFDerivAt f ht x).fderiv.symm

/-- Mixed coordinate words act linearly and preserve smooth lattice-twisted profiles. -/
def hierarchyTwistedMixedWord (hT : 0 < T) (ℓ h : ℝ) : List (Fin 4) →
    HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k E
  | [] => LinearMap.id
  | i :: w => (HierarchyTwistedProfile.map (ContinuousLinearMap.apply ℝ E
      (hierarchyMixedDirection ℓ h i 0))).comp
      ((hierarchyTwistedSliceDerivative hT).comp (hierarchyTwistedMixedWord hT ℓ h w))

/-- At a time `t` of `[0, T]`, the profile `hierarchyTwistedMixedWord hT ℓ h w f` is the scaled
mixed derivative of the time slice `f(t, ·)` that the word `w` names. -/
theorem hierarchyTwistedMixedWord_apply (hT : 0 < T) (ℓ h : ℝ) (w : List (Fin 4))
    (f : HierarchyTwistedProfile T k E) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
    (hierarchyTwistedMixedWord hT ℓ h w f).val.val.val (t, x) =
      phaseOperatorWord (hierarchyMixedDirection ℓ h) w (fun z => f.val.val.val (t, z)) x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have hx : (t, x) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
    rw [hierarchyTwistedMixedWord, LinearMap.comp_apply, LinearMap.comp_apply,
      HierarchyTwistedProfile.map_val, HierarchyPeriodicProfile.map_val,
      HierarchySmoothProfile.map_apply _ _ hx]
    change (hierarchyTwistedSliceDerivative hT (hierarchyTwistedMixedWord hT ℓ h w f)).val.val.val
      (t, x) (hierarchyMixedDirection ℓ h i 0) = _
    rw [hierarchyTwistedSliceDerivative_apply hT _ ht x, funext ih]
    rfl

/-- Smooth twisted profiles are uniformly bounded on the closed time slab. -/
theorem hierarchyTwistedProfile_exists_norm_bound (f : HierarchyTwistedProfile T k E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x : Vec3 × ℝ, ‖f.val.val.val (t, x)‖ ≤ M := by
  let K : Set HierarchyProfilePoint := Icc 0 T ×ˢ (centeredCell ×ˢ Icc 0 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_centeredCell.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((HierarchySmoothProfile.smooth f.val.val).continuousOn.mono
      (prod_subset_prod_right (subset_univ _)))
  refine ⟨max M 0, le_max_right _ _, fun t ht ⟨a, s⟩ => ?_⟩
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell a
  let a₀ := a - latticeVector n
  let s₀ := s - ⟪k, latticeVector n⟫_ℝ
  have htw : f.val.val.val (t, a, s) = f.val.val.val (t, a₀, s₀) := by
    simpa only [a₀, s₀, sub_add_cancel] using HierarchyTwistedProfile.twistedSlice f t a₀ s₀ n
  have hper : f.val.val.val (t, a₀, Int.fract s₀) = f.val.val.val (t, a₀, s₀) := by
    simpa only [Int.fract, mul_one] using
      (HierarchyPeriodicProfile.phasePeriodic f.val t a₀).sub_int_mul_eq (x := s₀) ⌊s₀⌋
  rw [htw, ← hper]
  exact (hM (t, a₀, Int.fract s₀) ⟨ht, hn, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).trans
    (le_max_left _ _)

/-- Each mixed coordinate jet has a uniform value and half-Hölder bound. -/
theorem hierarchyTwistedMixedWord_exists_halfHolder_bound (hT : 0 < T) (ℓ h : ℝ)
    (w : List (Fin 4)) (f : HierarchyTwistedProfile T k E) :
    let J (t : ℝ) := phaseOperatorWord (hierarchyMixedDirection ℓ h) w (fun z => f.val.val.val (t, z))
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Icc 0 T, ∀ x, ‖J t x‖ ≤ M) ∧
      (∀ t ∈ Icc 0 T, ∀ x y, ‖J t x - J t y‖ ≤ M * Real.sqrt (dist x y)) := by
  let g := hierarchyTwistedMixedWord hT ℓ h w f
  obtain ⟨A, hA, hv⟩ := hierarchyTwistedProfile_exists_norm_bound g
  obtain ⟨B, hB, hd⟩ := hierarchyTwistedProfile_exists_norm_bound (hierarchyTwistedSliceDerivative hT g)
  refine ⟨max A (Real.sqrt (2 * A * B)), hA.trans (le_max_left _ _), ?_, ?_⟩
  · intro t ht x
    change ‖phaseOperatorWord (hierarchyMixedDirection ℓ h) w (fun z => f.val.val.val (t, z)) x‖ ≤ _
    rw [← hierarchyTwistedMixedWord_apply hT ℓ h w f ht x]
    exact (hv t ht x).trans (le_max_left _ _)
  · intro t ht x y
    change ‖phaseOperatorWord (hierarchyMixedDirection ℓ h) w (fun z => f.val.val.val (t, z)) x -
      phaseOperatorWord (hierarchyMixedDirection ℓ h) w (fun z => f.val.val.val (t, z)) y‖ ≤ _
    rw [← hierarchyTwistedMixedWord_apply hT ℓ h w f ht x,
      ← hierarchyTwistedMixedWord_apply hT ℓ h w f ht y]
    have hb (z : Vec3 × ℝ) : ‖fderiv ℝ (fun u => g.val.val.val (t, u)) z‖ ≤ B := by
      rw [← hierarchyTwistedSliceDerivative_apply hT g ht z]
      exact hd t ht z
    have hdiff : ‖g.val.val.val (t, x) - g.val.val.val (t, y)‖ ≤ B * dist x y := by
      simpa only [dist_eq_norm] using
        (convex_univ : Convex ℝ (Set.univ : Set (Vec3 × ℝ))).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => (hierarchyTwistedSlice_hasFDerivAt g ht z).differentiableAt)
          (fun z _ => hb z) (Set.mem_univ y) (Set.mem_univ x)
    have hsum : ‖g.val.val.val (t, x) - g.val.val.val (t, y)‖ ≤ 2 * A := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hv t ht x) (hv t ht y))
    have hsq : ‖g.val.val.val (t, x) - g.val.val.val (t, y)‖ ^ 2 ≤ (2 * A * B) * dist x y := by
      rw [sq, mul_assoc]
      exact mul_le_mul hsum hdiff (norm_nonneg _) (by positivity)
    have hhold : ‖g.val.val.val (t, x) - g.val.val.val (t, y)‖ ≤
        Real.sqrt (2 * A * B) * Real.sqrt (dist x y) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hsq
    exact hhold.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- A bounded time-only multiplier preserves the boundedness of all samples
used for the finite norm, over any subset of the closed time slab.

Statement: let `f` be a twisted profile, `w` a word, `A ⊆ [0, T]` a set of times and `τ` a weight
with `|τ| ≤ B` on `A`. Then the values of the scaled derivative `w` of `τ(t) f(t, ·)` over
`t ∈ A` and all `(a, s)`, together with its half-Hölder quotients when `holder` holds, are bounded
above. Every norm of this module needs this to be a real number, and the later modules use it each
time they compare two of the norms. The proof takes the bound `M` of
`hierarchyTwistedMixedWord_exists_halfHolder_bound` for the derivative without weight and
multiplies it by `max B 0`. -/
theorem hierarchyTwistedMixedWord_bddAbove_weighted (hT : 0 < T) (ℓ h : ℝ)
    (holder : Prop) (w : List (Fin 4)) (f : HierarchyTwistedProfile T k E)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {B : ℝ}
    (hτ : ∀ t ∈ A, ‖τ t‖ ≤ B) :
    BddAbove (hierarchyJetValues holder (hierarchyMixedDirection ℓ h) w
      (fun (t : A) x => τ (t : ℝ) • f.val.val.val ((t : ℝ), x))) := by
  obtain ⟨M, hM, hsup, hhold⟩ := hierarchyTwistedMixedWord_exists_halfHolder_bound hT ℓ h w f
  let D := hierarchyMixedDirection ℓ h
  let J (t : A) := phaseOperatorWord D w (fun z => f.val.val.val ((t : ℝ), z))
  have heq (t : A) (x : Vec3 × ℝ) :
      phaseOperatorWord D w (fun z => τ (t : ℝ) • f.val.val.val ((t : ℝ), z)) x =
        τ (t : ℝ) • J t x := by
    have hs : ContDiff ℝ ∞ (fun z : Vec3 × ℝ => f.val.val.val ((t : ℝ), z)) :=
      contDiffOn_univ.mp ((HierarchySmoothProfile.smooth f.val.val).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨hA t.property, mem_univ _⟩))
    exact phaseOperatorWord_const_smul (fun _ => contDiff_const) hs _ w x
  refine ⟨max B 0 * M, ?_⟩
  rintro r (rfl | ⟨t, x, rfl⟩ | ⟨_, t, x, y, rfl⟩)
  · exact mul_nonneg (le_max_right _ _) hM
  · rw [heq, norm_smul]
    exact mul_le_mul ((hτ t t.property).trans (le_max_left _ _))
      (hsup t (hA t.property) x) (norm_nonneg _) (le_max_right _ _)
  · by_cases hxy : x = y
    · subst y
      simpa only [sub_self, norm_zero, zero_div] using mul_nonneg (le_max_right B 0) hM
    · apply (div_le_iff₀ (Real.sqrt_pos.2 (dist_pos.mpr hxy))).2
      rw [heq, heq, ← smul_sub, norm_smul, mul_assoc]
      exact mul_le_mul ((hτ t t.property).trans (le_max_left _ _))
        (hhold t (hA t.property) x y) (norm_nonneg _) (le_max_right _ _)

end


namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate the profile at times in `A`, with a scalar multiplier depending
only on time. Using inverse amplitude here leaves label and phase orders intact. -/
def weightedSlices (A : Set ℝ) (τ : ℝ → ℝ) :
    HierarchyTwistedProfile T k E →ₗ[ℝ] (A → Vec3 × ℝ → E) where
  toFun f t x := τ t • f.val.val.val (t, x)
  map_add' f g := by
    ext t x
    change τ t • (f.val.val.val (t, x) + g.val.val.val (t, x)) = _
    exact smul_add _ _ _
  map_smul' c f := by
    ext t x
    change τ t • c • f.val.val.val (t, x) = c • τ t • f.val.val.val (t, x)
    rw [smul_comm]

/-- For `A ⊆ [0, T]`, each weighted time slice `τ(t) f(t, ·)`, `t ∈ A`, of a twisted profile is a
smooth function of `(a, s)`. -/
theorem weightedSlices_smooth {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ)
    (f : HierarchyTwistedProfile T k E) (t : A) :
    ContDiff ℝ ∞ (weightedSlices A τ f t) := by
  have h := contDiffOn_univ.mp ((HierarchySmoothProfile.smooth f.val.val).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨hA t.property, mem_univ _⟩))
  exact h.const_smul (τ t)

/-- The actual Appendix D mixed-word seminorm of a lattice-twisted profile.
The time set can be either the full slab or the closed positive-amplitude interval. -/
noncomputable def actualSeminorm (holder : Prop) (ℓ h : ℝ) (n : ℕ)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ)
    (hBounded : ∀ (f : HierarchyTwistedProfile T k E) w,
      w ∈ hierarchyAdmissibleWords (Fin 4) n →
      BddAbove (hierarchyJetValues holder (hierarchyMixedDirection ℓ h) w (weightedSlices A τ f))) :
    Seminorm ℝ (HierarchyTwistedProfile T k E) :=
  hierarchyFiniteWordSeminorm holder (hierarchyMixedDirection ℓ h) n (weightedSlices A τ)
    (fun _ => contDiff_const) (weightedSlices_smooth hA τ) hBounded

/-- The value of `actualSeminorm` on `f` is the sum over words `hierarchyFiniteWordNorm` of the
weighted time slices of `f`, in the scaled label and phase directions. -/
@[simp] theorem actualSeminorm_apply (holder : Prop) (ℓ h : ℝ) (n : ℕ)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ)
    (hBounded : ∀ (f : HierarchyTwistedProfile T k E) w,
      w ∈ hierarchyAdmissibleWords (Fin 4) n →
      BddAbove (hierarchyJetValues holder (hierarchyMixedDirection ℓ h) w (weightedSlices A τ f)))
    (f : HierarchyTwistedProfile T k E) :
    actualSeminorm holder ℓ h n hA τ hBounded f =
      hierarchyFiniteWordNorm holder (hierarchyMixedDirection ℓ h) n (weightedSlices A τ f) := rfl

/-- On a twisted profile every mixed jet is bounded on the slab, so any
bounded time multiplier gives a genuine real-valued finite seminorm.

For a set of times `A ⊆ [0, T]` and a weight `τ` with `|τ| ≤ B` on `A`, this is the seminorm that
sends a twisted profile `f` to the sum, over the sorted words of length at most `n`, of the
supremum over `t ∈ A` and `(a, s)` of the corresponding derivative of `τ(t) f(t, ·)`, with the
factor `ℓ` on each label derivative and `h` on each phase derivative. The two norms of (D.1),
`unweightedSeminorm` and `amplitudeSeminorm`, are its instances, and the general rules are proved
for it once. It is `actualSeminorm` with the boundedness supplied by
`hierarchyTwistedMixedWord_bddAbove_weighted`. -/
noncomputable def boundedWeightSeminorm (holder : Prop) (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {B : ℝ}
    (hτ : ∀ t ∈ A, ‖τ t‖ ≤ B) : Seminorm ℝ (HierarchyTwistedProfile T k E) :=
  actualSeminorm holder ℓ h n hA τ fun f w _ =>
    hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h holder w f hA τ hτ

/-- The value of `boundedWeightSeminorm` on `f` is the sum over words `hierarchyFiniteWordNorm` of
the weighted time slices of `f`, in the scaled label and phase directions. -/
@[simp] theorem boundedWeightSeminorm_apply (holder : Prop) (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {B : ℝ}
    (hτ : ∀ t ∈ A, ‖τ t‖ ≤ B) (f : HierarchyTwistedProfile T k E) :
    boundedWeightSeminorm holder ℓ h n hT hA τ hτ f =
      hierarchyFiniteWordNorm holder (hierarchyMixedDirection ℓ h) n (weightedSlices A τ f) := rfl

/-- Restricting to a smaller time domain lowers a fixed-weight seminorm. -/
theorem boundedWeightSeminorm_mono_time (holder : Prop) (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    {A B : Set ℝ} (hAB : A ⊆ B) (hB : B ⊆ Icc 0 T) (τ : ℝ → ℝ) {C : ℝ}
    (hτ : ∀ t ∈ B, ‖τ t‖ ≤ C) (f : HierarchyTwistedProfile T k E) :
    boundedWeightSeminorm holder ℓ h n hT (hAB.trans hB) τ (fun t ht => hτ t (hAB ht)) f ≤
      boundedWeightSeminorm holder ℓ h n hT hB τ hτ f :=
  hierarchyFiniteWordNorm_restrict_time_le (fun t : A => (⟨t, hAB t.property⟩ : B)) holder
    (f := weightedSlices B τ f) (fun w _ =>
      hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h holder w f hB τ hτ)

/-- The actual fixed-weight seminorm is monotone in derivative order. -/
theorem boundedWeightSeminorm_mono_order (holder : Prop) (ℓ h : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (hT : 0 < T) {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {B : ℝ}
    (hτ : ∀ t ∈ A, ‖τ t‖ ≤ B) (f : HierarchyTwistedProfile T k E) :
    boundedWeightSeminorm holder ℓ h n hT hA τ hτ f ≤
      boundedWeightSeminorm holder ℓ h m hT hA τ hτ f :=
  hierarchyFiniteWordNorm_mono_order holder hnm
    (f := weightedSlices A τ f) (fun w _ =>
      hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h holder w f hA τ hτ)

/-- The time multipliers of a bilinear interaction can be placed on its
factors. This covers active weighted products and full-slab unweighted products.

Statement, the product estimate (D.4) of Lemma D.1: let `B` be a bounded bilinear map and let the
profile `fg` equal `B(f, g)` at the times of `A ⊆ [0, T]`. If the three weights are bounded on `A`
and `τ_fg = τ_f τ_g` there, then the norm of order `n` of `fg` with the weight `τ_fg` is at most
`N 2ⁿ · 2 ‖B‖` times the product of the norms of order `n` of `f` with `τ_f` and of `g` with `τ_g`,
where `N` is the number of words of length at most `n`. With `τ_f = 1` and `τ_g = τ_fg = 1/γ` this
is `‖fg‖_[n],γ ≤ C_n ‖f‖_[n] ‖g‖_[n],γ`. The bounds for the quadratic sources of the expansion use
it. The proof writes the weighted slices of `fg` as `B` of the weighted slices of `f` and `g` and
applies `hierarchyFiniteWordNorm_bilinear_le`. -/
theorem boundedWeightSeminorm_bilinear_le
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    (holder : Prop) (ℓ h : ℝ) (n : ℕ) (hT : 0 < T) {A : Set ℝ} (hA : A ⊆ Icc 0 T)
    (τf τg τfg : ℝ → ℝ) {Cf Cg Cfg : ℝ}
    (hf : ∀ t ∈ A, ‖τf t‖ ≤ Cf) (hg : ∀ t ∈ A, ‖τg t‖ ≤ Cg)
    (hfg : ∀ t ∈ A, ‖τfg t‖ ≤ Cfg) (hweight : ∀ t ∈ A, τfg t = τf t * τg t)
    (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F)
    (fg : HierarchyTwistedProfile T k G)
    (heq : ∀ t ∈ A, ∀ x : Vec3 × ℝ,
      fg.val.val.val (t, x) = B (f.val.val.val (t, x)) (g.val.val.val (t, x))) :
    boundedWeightSeminorm holder ℓ h n hT hA τfg hfg fg ≤
      (hierarchyAdmissibleWords (Fin 4) n).card * (2 : ℝ) ^ n *
        (2 * ‖B‖ * boundedWeightSeminorm holder ℓ h n hT hA τf hf f *
          boundedWeightSeminorm holder ℓ h n hT hA τg hg g) := by
  let D := hierarchyMixedDirection ℓ h
  let u : A → Vec3 × ℝ → E := weightedSlices A τf f
  let v : A → Vec3 × ℝ → F := weightedSlices A τg g
  have hslice : weightedSlices A τfg fg = fun t x => B (u t x) (v t x) := by
    funext t x
    change τfg t • fg.val.val.val (t, x) =
      B (τf t • f.val.val.val (t, x)) (τg t • g.val.val.val (t, x))
    rw [hweight t t.property, heq t t.property]
    simp only [map_smul, smul_apply, smul_smul, mul_comm (τg t) (τf t)]
  change hierarchyFiniteWordNorm holder D n (weightedSlices A τfg fg) ≤ _
  rw [hslice]
  exact hierarchyFiniteWordNorm_bilinear_le B holder (D := D) (fun _ => contDiff_const) n
    (weightedSlices_smooth hA τf f) (weightedSlices_smooth hA τg g)
    (fun w _ => hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h holder w f hA τf hf)
    (fun w _ => hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h holder w g hA τg hg)

/-- The unweighted norm measures the entire time slab.

It is the norm `‖f‖_[n]` of (D.1): the sum over the mixed derivatives in label and phase of total
order at most `n` of their suprema over `[0, T] × ℝ³ × ℝ`, with the factor `ℓ` on each label
derivative and `h` on each phase derivative. The means of the expansion, its coefficients and its
remainder are measured in it. It is `boundedWeightSeminorm` with the weight one. -/
noncomputable def unweightedSeminorm (holder : Prop) (ℓ h : ℝ) (n : ℕ) (hT : 0 < T) :
    Seminorm ℝ (HierarchyTwistedProfile T k E) :=
  boundedWeightSeminorm holder ℓ h n hT (Subset.rfl : Icc (0 : ℝ) T ⊆ Icc 0 T)
    (fun _ => 1) (B := 1) (by simp)

/-- The unweighted norm `‖f‖_[n]` does not decrease when the order `n` is raised. -/
theorem unweightedSeminorm_mono_order (holder : Prop) (ℓ h : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (hT : 0 < T) (f : HierarchyTwistedProfile T k E) :
    unweightedSeminorm holder ℓ h n hT f ≤ unweightedSeminorm holder ℓ h m hT f :=
  boundedWeightSeminorm_mono_order holder ℓ h hnm hT (Subset.rfl : Icc (0 : ℝ) T ⊆ Icc 0 T)
    (fun _ => 1) (B := 1) (by simp) f

/-- The reciprocal of a positive continuous amplitude is bounded on every
nonempty compact subset of the active interval. -/
theorem inverse_amplitude_has_bound {A : Set ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    {γ : ℝ → ℝ} (hγ : ContinuousOn γ A) (hpos : ∀ t ∈ A, 0 < γ t) :
    ∃ B : ℝ, ∀ t ∈ A, ‖(γ t)⁻¹‖ ≤ B := by
  obtain ⟨t, ht, hmin⟩ := hA.exists_isMinOn hne hγ
  refine ⟨(γ t)⁻¹, fun u hu => ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos u hu))]
  exact inv_anti₀ (hpos t ht) (hmin hu)

/-- The Appendix D seminorm with the reciprocal seed amplitude on the
closed interval `[t₀,T]`, where the seed is strictly positive.

It is the norm `‖f‖_[n],γ = ‖f/γ‖_[n]` of (D.1), taken over the times of `[t₀, T]` with
`0 ≤ t₀ ≤ T`, for a function `γ` that is continuous and positive on `[t₀, T]`. The oscillatory
profiles of the expansion and their pressures are measured in it, so that their size is compared
with the size of the seed at the same time. It is `boundedWeightSeminorm` with the weight `1/γ`,
which is bounded on the compact interval by `inverse_amplitude_has_bound`. -/
noncomputable def amplitudeSeminorm (holder : Prop) (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t) :
    Seminorm ℝ (HierarchyTwistedProfile T k E) :=
  boundedWeightSeminorm holder ℓ h n hT (Icc_subset_Icc_left ht₀) (fun t => (γ t)⁻¹)
    (inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos).choose_spec

/-- The value of `amplitudeSeminorm` on `f` is the sum over words `hierarchyFiniteWordNorm` of the
time slices `f(t, ·) / γ(t)`, `t ∈ [t₀, T]`, in the scaled label and phase directions. -/
@[simp] theorem amplitudeSeminorm_apply (holder : Prop) (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (f : HierarchyTwistedProfile T k E) :
    amplitudeSeminorm holder ℓ h n hT ht₀ htT γ hγ hpos f =
      hierarchyFiniteWordNorm holder (hierarchyMixedDirection ℓ h) n
        (weightedSlices (Icc t₀ T) (fun t => (γ t)⁻¹) f) := rfl

/-- The weighted norm `‖f‖_[n],γ` does not decrease when the order `n` is raised. -/
theorem amplitudeSeminorm_mono_order (holder : Prop) (ℓ h : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (hT : 0 < T) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (f : HierarchyTwistedProfile T k E) :
    amplitudeSeminorm holder ℓ h n hT ht₀ htT γ hγ hpos f ≤
      amplitudeSeminorm holder ℓ h m hT ht₀ htT γ hγ hpos f :=
  boundedWeightSeminorm_mono_order holder ℓ h hnm hT (Icc_subset_Icc_left ht₀) (fun t => (γ t)⁻¹)
    (inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos).choose_spec f

/-- Recover the actual scaled pointwise jet from the measured weighted
norm at each active time, with the amplitude factor restored.

Statement: for a twisted profile `f`, a word `w` of length at most `n`, a time `t` of `[t₀, T]`
and a point `(a, s)`, the scaled derivative `w` of `f(t, ·)` at `(a, s)` has norm at most
`γ(t) ‖f‖_[n],γ`. This is how a bound in the weighted norm is read at a fixed time, as in the
proof of Lemma 5.7; `Euler.Torus.Hierarchy.PhysicalVelocityBounds` uses it. The proof bounds the
derivative of `f(t, ·) / γ(t)` by the norm, since it is one of the values in the supremum, and
multiplies by `γ(t) > 0`. -/
theorem norm_mixedWord_le_amplitudeSeminorm (holder : Prop) (ℓ h : ℝ) {n : ℕ} (hT : 0 < T)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (f : HierarchyTwistedProfile T k E) {w : List (Fin 4)}
    (hw : w ∈ hierarchyAdmissibleWords (Fin 4) n) {t : ℝ} (ht : t ∈ Icc t₀ T)
    (x : Vec3 × ℝ) :
    ‖phaseOperatorWord (hierarchyMixedDirection ℓ h) w (fun z => f.val.val.val (t, z)) x‖ ≤
      γ t * amplitudeSeminorm holder ℓ h n hT ht₀ htT γ hγ hpos f := by
  let A := Icc t₀ T
  have hA : A ⊆ Icc 0 T := Icc_subset_Icc_left ht₀
  obtain ⟨B, hb⟩ := inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos
  have hBound (w' : List (Fin 4)) (_ : w' ∈ hierarchyAdmissibleWords (Fin 4) n) :
      BddAbove (hierarchyJetValues holder (hierarchyMixedDirection ℓ h) w'
        (weightedSlices A (fun u => (γ u)⁻¹) f)) :=
    hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h holder w' f hA _ hb
  have hjets := norm_word_le_hierarchyFiniteWordNorm holder hBound hw ⟨t, ht⟩ x
  have hs : ContDiff ℝ ∞ (fun z : Vec3 × ℝ => f.val.val.val (t, z)) := by
    have hs₁ := weightedSlices_smooth hA (fun _ => 1) f ⟨t, ht⟩
    change ContDiff ℝ ∞ (fun z : Vec3 × ℝ => (1 : ℝ) • f.val.val.val (t, z)) at hs₁
    simpa only [one_smul] using hs₁
  change ‖phaseOperatorWord (hierarchyMixedDirection ℓ h) w
    (fun z => (γ t)⁻¹ • f.val.val.val (t, z)) x‖ ≤
      amplitudeSeminorm holder ℓ h n hT ht₀ htT γ hγ hpos f at hjets
  rw [phaseOperatorWord_const_smul (D := hierarchyMixedDirection ℓ h)
    (fun _ => contDiff_const) hs, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos t ht))] at hjets
  have hraw := mul_le_mul_of_nonneg_left hjets (hpos t ht).le
  rwa [← mul_assoc, mul_inv_cancel₀ (hpos t ht).ne', one_mul] at hraw

/-- A profile zero before activation has its full-slab unweighted seminorm
bounded by its weighted active seminorm when the amplitude is at most one.

Statement: let `γ` be continuous and positive on `[t₀, T]` with `γ ≤ 1` there, and let the twisted
profile `f` vanish at all times of `[0, T]` before `t₀`. Then `‖f‖_[n] ≤ ‖f‖_[n],γ`. The proof
of Theorem 5.6 uses this where one factor of a product is an oscillatory profile measured without
the weight, and where the remainder of the expansion is measured in the unweighted norm. The
proof compares the two sums word by word: before `t₀` the derivative vanishes, and from `t₀` on
dividing by `γ(t) ≤ 1` does not decrease its norm. -/
theorem unweightedSeminorm_le_amplitudeSeminorm_of_inactive (holder : Prop) (ℓ h : ℝ) (n : ℕ)
    (hT : 0 < T) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1) (f : HierarchyTwistedProfile T k E)
    (hzero : ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, f.val.val.val (t, x) = 0) :
    unweightedSeminorm holder ℓ h n hT f ≤ amplitudeSeminorm holder ℓ h n hT ht₀ htT γ hγ hpos f := by
  let A := Icc t₀ T
  let S := Icc (0 : ℝ) T
  let D := hierarchyMixedDirection ℓ h
  let u := weightedSlices S (fun _ => 1) f
  let v := weightedSlices A (fun t => (γ t)⁻¹) f
  have hA : A ⊆ S := Icc_subset_Icc_left ht₀
  obtain ⟨B, hb⟩ := inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos
  change hierarchyFiniteWordNorm holder D n u ≤ hierarchyFiniteWordNorm holder D n v
  unfold hierarchyFiniteWordNorm
  -- compare the two sums word by word
  refine Finset.sum_le_sum fun w _ => ?_
  have hv : BddAbove (hierarchyJetValues holder D w v) :=
    hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h holder w f hA _ hb
  have hV : 0 ≤ sSup (hierarchyJetValues holder D w v) := le_csSup hv (Or.inl rfl)
  have hu (t : S) : u t = fun x => f.val.val.val (t, x) := by
    funext x
    exact one_smul ℝ _
  -- on `[t₀, T]` the weighted derivative is the unweighted one divided by `γ(t)`
  have hvscale (t : S) (ht : (t : ℝ) ∈ A) (x : Vec3 × ℝ) :
      phaseOperatorWord D w (v ⟨t, ht⟩) x = (γ t)⁻¹ • phaseOperatorWord D w (u t) x := by
    have heq : v ⟨t, ht⟩ = fun x => (γ t)⁻¹ • u t x := by rw [hu]; rfl
    rw [heq]
    exact phaseOperatorWord_const_smul (D := D) (fun _ => contDiff_const)
      (weightedSlices_smooth (Subset.rfl : S ⊆ S) (fun _ => 1) f t) _ w x
  -- since `γ(t) ≤ 1`, dividing by `γ(t)` does not decrease a norm
  have hnorm (t : S) (ht : (t : ℝ) ∈ A) (z : E) : ‖z‖ ≤ ‖(γ t)⁻¹ • z‖ := by
    have hi : (1 : ℝ) ≤ (γ t)⁻¹ := by simpa using inv_anti₀ (hpos t ht) (hγle t ht)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos t ht))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (norm_nonneg z)
  -- before `t₀` the profile vanishes, and so do its derivatives
  have hzeroWord (t : S) (ht : (t : ℝ) < t₀) : phaseOperatorWord D w (u t) = 0 := by
    rw [hu, show (fun x => f.val.val.val (t, x)) = 0 from funext (hzero t t.property ht),
      actualWord_zero]
  -- each value of the unweighted supremum is at most the weighted supremum: the value zero, a
  -- pointwise value, and a half-Hölder quotient, each split at the time `t₀`
  refine csSup_le (s := hierarchyJetValues holder D w u) ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨t, x, rfl⟩ | ⟨hH, t, x, y, rfl⟩)
  · exact hV
  · by_cases ht : (t : ℝ) < t₀
    · simpa only [hzeroWord t ht, Pi.zero_apply, norm_zero] using hV
    · have hta : (t : ℝ) ∈ A := ⟨le_of_not_gt ht, t.property.2⟩
      refine (hnorm t hta _).trans ?_
      rw [← hvscale t hta x]
      exact le_csSup hv (Or.inr (Or.inl ⟨⟨t, hta⟩, x, rfl⟩))
  · by_cases ht : (t : ℝ) < t₀
    · simpa only [hzeroWord t ht, Pi.zero_apply, sub_self, norm_zero, zero_div] using hV
    · have hta : (t : ℝ) ∈ A := ⟨le_of_not_gt ht, t.property.2⟩
      refine (div_le_div_of_nonneg_right (hnorm t hta _) (Real.sqrt_nonneg _)).trans ?_
      rw [smul_sub, ← hvscale t hta x, ← hvscale t hta y]
      exact le_csSup hv (Or.inr (Or.inr ⟨hH, ⟨t, hta⟩, x, y, rfl⟩))

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ

/-- Measure the hierarchy and its forcing profiles using the actual spatial
supremum seminorm on the slab and the amplitude-weighted seminorm on the active interval.

For operators `A`, profiles `u`, a depth `P`, the switching term of the completion, the residual
of the parent and a frequency, this is the table `HierarchyMeasuredLevels.ofProfiles` in which the
oscillations, their sources, the divergence corrections and the oscillatory pressures are measured
in `‖·‖_[n],γ` on `[t₀, T]` and the means and their sources in `‖·‖_[n]` on `[0, T]`, both without
Hölder quotients. The entry for an oscillation is its norm plus the frequency times the norm of
its pressure. The induction over the levels (`hierarchy_level_bounds`) is applied to tables of
this form. -/
noncomputable def actualMeasuredLevels (A : HierarchyOperators VP SP) (u : HierarchyProfiles VP SP)
    (P : ℕ) (completionSwitch parentResidual : VP) (freq : ℝ) (hf : 0 ≤ freq)
    (ℓ h : ℝ) (hT : 0 < T) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t) :
    HierarchyMeasuredLevels :=
  let U : ℕ → Seminorm ℝ VP := fun n => unweightedSeminorm False ℓ h n hT
  let W : ℕ → Seminorm ℝ VP := fun n => amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos
  let Q : ℕ → Seminorm ℝ SP := fun n => amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos
  HierarchyMeasuredLevels.ofProfiles A u P completionSwitch parentResidual freq hf
    (fun n => U n) (fun n => W n) (fun n => Q n)
    (fun n => apply_nonneg (U n)) (fun n => apply_nonneg (W n)) (fun n => apply_nonneg (Q n))

end HierarchyTwistedProfile

end TorusEuler
