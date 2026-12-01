/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.CascadeClasses
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Derivatives along words of letters

The calculus of the cascade variables `P3 = ℝ × ℝ × R2`, points `(t, s, a)` of time, fast phase and
slow position. A derivative is taken along a word of letters `Ltr` (`t`, `s`, `a k`): `dd v φ x` is
the directional derivative and `iter w φ` the iterated derivative along the word `w`, the first
letter taken last. The counts `nt`, `ns`, `na` of time, phase and slow letters set the price of a
word in the classes of `AffineCore.Cascade.Framework.Classes`.

The main results are linearity and congruence of `iter` on open sets, the Leibniz rule for a
continuous bilinear map as a sum over the `2^|w|` splits of the word (`iter_bilin`, with `splits`
and `pairSum`), the vanishing of all derivatives of a function that vanishes before the planting
time (`iter_eq_zero_of_early`), and periodicity of derivatives (`iter_periodic`). `P3`, the
letters, `nt`, `na`, `dd` and `iter` are defined in `AffineCore.Design.Statement.CascadeClasses`,
and `ns` is the number of phase letters of a word.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.CascadeClasses

namespace Ltr

/-- Whether a letter is the phase letter. -/
@[expose] def isS : Ltr → Bool
  | s => true
  | _ => false

/-- The time letter is a time letter. -/
@[simp] theorem isT_t : isT t = true := by rfl
/-- The phase letter is not a time letter. -/
@[simp] theorem isT_s : isT s = false := by rfl
/-- Slow letters are not time letters. -/
@[simp] theorem isT_a (k : Fin 2) : isT (a k) = false := by rfl
/-- The time letter is not the phase letter. -/
@[simp] theorem isS_t : isS t = false := by rfl
/-- The phase letter is the phase letter. -/
@[simp] theorem isS_s : isS s = true := by rfl
/-- Slow letters are not the phase letter. -/
@[simp] theorem isS_a (k : Fin 2) : isS (a k) = false := by rfl
/-- The time letter is not slow. -/
@[simp] theorem isA_t : isA t = false := by rfl
/-- The phase letter is not slow. -/
@[simp] theorem isA_s : isA s = false := by rfl
/-- Slow letters are slow. -/
@[simp] theorem isA_a (k : Fin 2) : isA (a k) = true := by rfl

/-- The time direction has time component `1`. -/
@[simp] theorem vec_t_fst : (vec t).1 = 1 := by rfl
/-- The time direction has phase component `0`. -/
@[simp] theorem vec_t_snd_fst : (vec t).2.1 = 0 := by rfl
/-- The time direction has slow component `0`. -/
@[simp] theorem vec_t_snd_snd : (vec t).2.2 = 0 := by rfl
/-- The phase direction has time component `0`. -/
@[simp] theorem vec_s_fst : (vec s).1 = 0 := by rfl
/-- The phase direction has phase component `1`. -/
@[simp] theorem vec_s_snd_fst : (vec s).2.1 = 1 := by rfl
/-- The phase direction has slow component `0`. -/
@[simp] theorem vec_s_snd_snd : (vec s).2.2 = 0 := by rfl
/-- A slow direction has time component `0`. -/
@[simp] theorem vec_a_fst (k : Fin 2) : (vec (a k)).1 = 0 := by rfl
/-- A slow direction has phase component `0`. -/
@[simp] theorem vec_a_snd_fst (k : Fin 2) : (vec (a k)).2.1 = 0 := by rfl
/-- The slow direction of `a k` is the unit vector `e_k`. -/
@[simp] theorem vec_a_snd_snd (k : Fin 2) : (vec (a k)).2.2 = BoussinesqBlowup.e k := by rfl

end Ltr

/-- The number of phase letters in a word. -/
@[expose] def ns (w : List Ltr) : ℕ := w.countP (fun l ↦ l.isS)

/-- The empty word has no time letters. -/
@[simp] theorem nt_nil : nt [] = 0 := by rfl
/-- The empty word has no phase letters. -/
@[simp] theorem ns_nil : ns [] = 0 := by rfl
/-- The empty word has no slow letters. -/
@[simp] theorem na_nil : na [] = 0 := by rfl
/-- Prepending a letter adds one time letter exactly when it is `t`. -/
@[simp] theorem nt_cons (l : Ltr) (w : List Ltr) :
    nt (l :: w) = nt w + (if l.isT then 1 else 0) := by
  unfold nt; rw [List.countP_cons]
/-- Prepending a letter adds one phase letter exactly when it is `s`. -/
@[simp] theorem ns_cons (l : Ltr) (w : List Ltr) :
    ns (l :: w) = ns w + (if l.isS then 1 else 0) := by
  unfold ns; rw [List.countP_cons]
/-- Prepending a letter adds one slow letter exactly when it is slow. -/
@[simp] theorem na_cons (l : Ltr) (w : List Ltr) :
    na (l :: w) = na w + (if l.isA then 1 else 0) := by
  unfold na; rw [List.countP_cons]
/-- Time letters add under concatenation. -/
@[simp] theorem nt_append (w w' : List Ltr) : nt (w ++ w') = nt w + nt w' := by
  unfold nt; rw [List.countP_append]
/-- Phase letters add under concatenation. -/
@[simp] theorem ns_append (w w' : List Ltr) : ns (w ++ w') = ns w + ns w' := by
  unfold ns; rw [List.countP_append]
/-- Slow letters add under concatenation. -/
@[simp] theorem na_append (w w' : List Ltr) : na (w ++ w') = na w + na w' := by
  unfold na; rw [List.countP_append]

/-- Every letter is of exactly one kind: `nt w + ns w + na w = |w|`. -/
theorem counts_sum (w : List Ltr) : nt w + ns w + na w = w.length := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp <;> omega

/-- A word has at most `|w|` time letters. -/
theorem nt_le_length (w : List Ltr) : nt w ≤ w.length := List.countP_le_length
/-- A word has at most `|w|` phase letters. -/
theorem ns_le_length (w : List Ltr) : ns w ≤ w.length := List.countP_le_length
/-- A word has at most `|w|` slow letters. -/
theorem na_le_length (w : List Ltr) : na w ≤ w.length := List.countP_le_length

section Derivatives

/-- Differentiating along the empty word does nothing. -/
@[simp] theorem iter_nil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : P3 → E) :
    iter [] φ = φ := by rfl
/-- Differentiating along `l :: w` is `dd l.vec` after differentiating along `w`. -/
@[simp] theorem iter_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : Ltr)
    (w : List Ltr) (φ : P3 → E) :
    iter (l :: w) φ = dd l.vec (iter w φ) := by rfl

/-- Differentiating along `w ++ w'` is differentiating along `w'` and then along `w`. -/
theorem iter_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w w' : List Ltr)
    (φ : P3 → E) : iter (w ++ w') φ = iter w (iter w' φ) := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [ih]

/-- Appending a letter differentiates first in its direction. -/
theorem iter_append_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : List Ltr)
    (l : Ltr) (φ : P3 → E) :
    iter (w ++ [l]) φ = iter w (dd l.vec φ) := by
  rw [iter_append]; rfl

/-- A one-letter word is a directional derivative. -/
theorem iter_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : Ltr) (φ : P3 → E) :
    iter [l] φ = dd l.vec φ := by rfl

/-- `dd` is additive in the direction. -/
theorem dd_dir_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v v' : P3) (φ : P3 → E)
    (x : P3) : dd (v + v') φ x = dd v φ x + dd v' φ x := by
  simp [dd, map_add]

/-- `dd` is homogeneous in the direction. -/
theorem dd_dir_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (v : P3)
    (φ : P3 → E) (x : P3) : dd (c • v) φ x = c • dd v φ x := by
  simp [dd, map_smul]

/-- The derivative in the zero direction is zero. -/
theorem dd_dir_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : P3 → E) (x : P3) :
    dd 0 φ x = 0 := by simp [dd]

/-- A directional derivative of a function smooth on an open set is smooth there. -/
theorem contDiffOn_dd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set P3}
    (hU : IsOpen U) {φ : P3 → E} (hφ : ContDiffOn ℝ ∞ φ U) (v : P3) :
    ContDiffOn ℝ ∞ (dd v φ) U := by
  have h := hφ.fderiv_of_isOpen hU (m := ∞) (le_of_eq (by simp))
  exact h.clm_apply contDiffOn_const

/-- Iterated derivatives of a function smooth on an open set are smooth there. -/
theorem contDiffOn_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set P3}
    (hU : IsOpen U) {φ : P3 → E} (hφ : ContDiffOn ℝ ∞ φ U)
    (w : List Ltr) : ContDiffOn ℝ ∞ (iter w φ) U := by
  induction w with
  | nil => simpa using hφ
  | cons l w ih => simpa using contDiffOn_dd hU ih l.vec

/-- A function smooth on an open set is differentiable at its points. -/
theorem differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set P3} (hU : IsOpen U) {φ : P3 → E}
    (hφ : ContDiffOn ℝ ∞ φ U) {x : P3} (hx : x ∈ U) : DifferentiableAt ℝ φ x :=
  (hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

/-- Directional derivatives of functions that agree on an open set agree there. -/
theorem dd_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set P3} (hU : IsOpen U)
    {φ ψ : P3 → E} (h : EqOn φ ψ U) (v : P3) :
    EqOn (dd v φ) (dd v ψ) U := by
  intro x hx
  have hev : φ =ᶠ[𝓝 x] ψ := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  simp only [dd, hev.fderiv_eq]

/-- Iterated derivatives of functions that agree on an open set agree there. -/
theorem iter_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set P3} (hU : IsOpen U)
    {φ ψ : P3 → E} (h : EqOn φ ψ U) (w : List Ltr) :
    EqOn (iter w φ) (iter w ψ) U := by
  induction w with
  | nil => simpa using h
  | cons l w ih => simpa using dd_congr hU ih l.vec

/-- `dd` is additive in the function, at points of differentiability. -/
private theorem dd_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ ψ : P3 → E} {x : P3}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x)
    (v : P3) : dd v (φ + ψ) x = dd v φ x + dd v ψ x := by
  simp only [dd, fderiv_add hφ hψ, add_apply]

/-- `dd` is additive in the function, for a sum written as `fun y => φ y + ψ y`. -/
theorem dd_add' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ ψ : P3 → E} {x : P3}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x)
    (v : P3) : dd v (fun y ↦ φ y + ψ y) x = dd v φ x + dd v ψ x :=
  dd_add hφ hψ v

/-- `dd` commutes with constant factors, at points of differentiability. -/
theorem dd_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : P3 → E} {x : P3}
    (hφ : DifferentiableAt ℝ φ x) (c : ℝ) (v : P3) :
    dd v (fun y ↦ c • φ y) x = c • dd v φ x := by
  have h := (hφ.hasFDerivAt.const_smul c).fderiv
  change fderiv ℝ (c • φ) x v = c • fderiv ℝ φ x v
  rw [h]; rfl

/-- `dd` commutes with negation. -/
theorem dd_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : P3 → E} {x : P3} (v : P3) :
    dd v (fun y ↦ -φ y) x = -dd v φ x := by
  have h : fderiv ℝ (fun y ↦ -φ y) x = -fderiv ℝ φ x := fderiv_neg
  simp only [dd, h, FunLike.coe_neg, Pi.neg_apply]

/-- Constants have zero directional derivative. -/
theorem dd_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) (v : P3) (x : P3) :
    dd v (fun _ ↦ c) x = 0 := by
  simp [dd]

/-- The zero function has zero directional derivative. -/
private theorem dd_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : P3) (x : P3) :
    dd v (0 : P3 → E) x = 0 := by
  simp [dd]

/-- All iterated derivatives of zero vanish. -/
theorem iter_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : List Ltr) :
    iter w (0 : P3 → E) = 0 := by
  induction w with
  | nil => rfl
  | cons l w ih => funext x; simp [ih, dd_zero]

/-- Iterated derivatives are additive on an open set where both functions are smooth. -/
theorem iter_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set P3} (hU : IsOpen U)
    {φ ψ : P3 → E} (hφ : ContDiffOn ℝ ∞ φ U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (w : List Ltr) :
    EqOn (iter w (φ + ψ)) (iter w φ + iter w ψ) U := by
  induction w with
  | nil => intro x _; rfl
  | cons l w ih =>
    intro x hx
    have h1 := dd_congr hU ih l.vec hx
    simp only [iter_cons]
    rw [h1]
    exact dd_add (differentiableAt_of_contDiffOn hU (contDiffOn_iter hU hφ w) hx)
      (differentiableAt_of_contDiffOn hU (contDiffOn_iter hU hψ w) hx) l.vec

/-- Iterated derivatives commute with constant factors on an open set of smoothness. -/
theorem iter_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set P3}
    (hU : IsOpen U) {φ : P3 → E} (hφ : ContDiffOn ℝ ∞ φ U)
    (c : ℝ) (w : List Ltr) :
    EqOn (iter w (fun y ↦ c • φ y)) (fun y ↦ c • iter w φ y) U := by
  induction w with
  | nil => intro x _; rfl
  | cons l w ih =>
    intro x hx
    have h1 := dd_congr hU ih l.vec hx
    simp only [iter_cons]
    rw [h1]
    exact dd_const_smul (differentiableAt_of_contDiffOn hU (contDiffOn_iter hU hφ w) hx) c l.vec

/-- Iterated derivatives commute with negation. -/
theorem iter_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : P3 → E) (w : List Ltr) :
    iter w (fun y ↦ -φ y) = fun y ↦ -iter w φ y := by
  induction w with
  | nil => rfl
  | cons l w ih => funext x; simp only [iter_cons, ih]; exact dd_neg l.vec

/-- All ways to split a word into two subwords, each letter going to the left or the right word. -/
def splits : List Ltr → List (List Ltr × List Ltr)
  | [] => [([], [])]
  | l :: w => (splits w).flatMap (fun p ↦ [(l :: p.1, p.2), (p.1, l :: p.2)])

/-- The empty word has one split. -/
@[simp] theorem splits_nil : splits [] = [([], [])] := by rfl
/-- Splits of `l :: w`: each split of `w` with `l` put on the left or on the right. -/
@[simp] private theorem splits_cons (l : Ltr) (w : List Ltr) :
    splits (l :: w) = (splits w).flatMap (fun p ↦ [(l :: p.1, p.2), (p.1, l :: p.2)]) := rfl

/-- A word of length `n` has `2^n` splits. -/
theorem length_splits (w : List Ltr) : (splits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [splits_cons, List.length_flatMap]
    have h2 : ∀ p : List Ltr × List Ltr,
        ([(l :: p.1, p.2), (p.1, l :: p.2)] : List (List Ltr × List Ltr)).length = 2 := fun p ↦ rfl
    simp only [h2, List.map_const', List.sum_replicate, smul_eq_mul, ih, List.length_cons, pow_succ]

/-- In a split the two parts share out the time, phase and slow letters and the length of the
word. -/
theorem mem_splits_counts {w : List Ltr} {p : List Ltr × List Ltr} (hp : p ∈ splits w) :
    nt p.1 + nt p.2 = nt w ∧ ns p.1 + ns p.2 = ns w ∧ na p.1 + na p.2 = na w ∧
      p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil =>
    simp only [splits_nil, List.mem_singleton] at hp
    subst hp; simp
  | cons l w ih =>
    simp only [splits_cons, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    obtain ⟨h1, h2, h3, h4⟩ := ih hq
    rcases hpq with rfl | rfl
    all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> cases l <;> simp <;> omega)

/-- The Leibniz sum `Σ_{(p₁, p₂) ∈ L} B (iter p₁ f x) (iter p₂ g x)` over a list of splits. -/
def pairSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (L : List (List Ltr × List Ltr)) (f : P3 → E₁) (g : P3 → E₂)
    (x : P3) : E :=
  (L.map (fun p ↦ B (iter p.1 f x) (iter p.2 g x))).sum

/-- The Leibniz sum over the empty list is zero. -/
@[simp] theorem pairSum_nil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (f : P3 → E₁) (g : P3 → E₂) (x : P3) :
    pairSum B [] f g x = 0 := by rfl

/-- The Leibniz sum over `p :: L` adds the term of `p`. -/
@[simp]
private theorem pairSum_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (p : List Ltr × List Ltr)
    (L : List (List Ltr × List Ltr)) (f : P3 → E₁) (g : P3 → E₂) (x : P3) :
    pairSum B (p :: L) f g x = B (iter p.1 f x) (iter p.2 g x) + pairSum B L f g x := by rfl

/-- The Leibniz sum is additive under concatenation of lists. -/
private theorem pairSum_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (L L' : List (List Ltr × List Ltr)) (f : P3 → E₁)
    (g : P3 → E₂) (x : P3) : pairSum B (L ++ L') f g x = pairSum B L f g x +
      pairSum B L' f g x := by
  simp [pairSum, List.sum_append]

/-- Product rule for a continuous bilinear map: `dd v (B f g) = B (dd v f) g + B f (dd v g)`. -/
theorem dd_bilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E) {f : P3 → E₁} {g : P3 → E₂} {x : P3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : P3) :
    dd v (fun y ↦ B (f y) (g y)) x = B (dd v f x) (g x) + B (f x) (dd v g x) := by
  have h := B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt
  simp only [dd, h.fderiv, add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [add_comm]

/-- `B (f, g)` is smooth on an open set where `f` and `g` are. -/
theorem contDiffOn_bilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E) {U : Set P3} {f : P3 → E₁} {g : P3 → E₂}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun y ↦ B (f y) (g y)) U :=
  (B.contDiff.comp_contDiffOn hf).clm_apply hg

/-- Leibniz sums of smooth functions are smooth on an open set. -/
private theorem contDiffOn_pairSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E) {U : Set P3} (hU : IsOpen U) {f : P3 → E₁}
    {g : P3 → E₂} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (L : List (List Ltr × List Ltr)) :
    ContDiffOn ℝ ∞ (pairSum B L f g) U := by
  induction L with
  | nil =>
    have : pairSum B [] f g = fun _ ↦ (0 : E) := funext (fun y ↦ rfl)
    rw [this]; exact contDiffOn_const
  | cons p L ih =>
    have h1 : ContDiffOn ℝ ∞ (fun y ↦ B (iter p.1 f y) (iter p.2 g y)) U :=
      contDiffOn_bilin B (contDiffOn_iter hU hf p.1) (contDiffOn_iter hU hg p.2)
    have : pairSum B (p :: L) f g = fun y ↦
        B (iter p.1 f y) (iter p.2 g y) + pairSum B L f g y := by
      rfl
    rw [this]
    exact h1.add ih

/-- Differentiating a Leibniz sum along a letter doubles the list of splits by putting the letter on
either side. -/
private theorem dd_pairSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E) {U : Set P3} (hU : IsOpen U) {f : P3 → E₁} {g : P3 → E₂}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (l : Ltr) (L : List (List Ltr × List Ltr))
    {x : P3} (hx : x ∈ U) :
    dd l.vec (pairSum B L f g) x
      = pairSum B (L.flatMap (fun p ↦ [(l :: p.1, p.2), (p.1, l :: p.2)])) f g x := by
  induction L with
  | nil =>
    have : pairSum B [] f g = fun _ ↦ (0 : E) := funext (fun y ↦ rfl)
    rw [this, dd_const]; rfl
  | cons p L ih =>
    have hp : DifferentiableAt ℝ (fun y ↦ B (iter p.1 f y) (iter p.2 g y)) x :=
      differentiableAt_of_contDiffOn hU
        (contDiffOn_bilin B (contDiffOn_iter hU hf p.1) (contDiffOn_iter hU hg p.2)) hx
    have hL : DifferentiableAt ℝ (pairSum B L f g) x :=
      differentiableAt_of_contDiffOn hU (contDiffOn_pairSum B hU hf hg L) hx
    have : pairSum B (p :: L) f g = fun y ↦
        B (iter p.1 f y) (iter p.2 g y) + pairSum B L f g y := by
      rfl
    rw [this, dd_add' hp hL, ih, List.flatMap_cons, pairSum_append]
    congr 1
    rw [dd_bilin B (differentiableAt_of_contDiffOn hU (contDiffOn_iter hU hf p.1) hx)
      (differentiableAt_of_contDiffOn hU (contDiffOn_iter hU hg p.2) hx)]
    simp [pairSum]

/-- Leibniz rule along a word: `iter w (B f g)` is the Leibniz sum over all splits of `w`, on an
open set where `f` and `g` are smooth. -/
theorem iter_bilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E) {U : Set P3} (hU : IsOpen U) {f : P3 → E₁} {g : P3 → E₂}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (w : List Ltr) :
    EqOn (iter w (fun y ↦ B (f y) (g y))) (pairSum B (splits w) f g) U := by
  induction w with
  | nil => intro x _; simp [pairSum]
  | cons l w ih =>
    intro x hx
    rw [iter_cons, dd_congr hU ih l.vec hx, splits_cons]
    exact dd_pairSum B hU hf hg l (splits w) hx

/-- A Leibniz sum is at most the number of splits times a bound on its terms. -/
theorem norm_pairSum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (L : List (List Ltr × List Ltr)) (f : P3 → E₁)
    (g : P3 → E₂) (x : P3) (M : ℝ) (hM : ∀ p ∈ L, ‖B (iter p.1 f x) (iter p.2 g x)‖ ≤ M) :
    ‖pairSum B L f g x‖ ≤ L.length * M := by
  induction L with
  | nil => simp [pairSum]
  | cons p L ih =>
    rw [pairSum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul,
        add_comm ((L.length : ℝ) * M)]
    exact (norm_add_le _ _).trans
        (add_le_add (hM p (List.mem_cons_self)) (ih (fun q hq ↦ hM q (List.mem_cons_of_mem p hq))))

/-- Leibniz rule for products of real functions. -/
theorem iter_mul {U : Set P3} (hU : IsOpen U) {f g : P3 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (w : List Ltr) :
    EqOn (iter w (fun y ↦ f y * g y)) (pairSum (ContinuousLinearMap.mul ℝ ℝ) (splits w) f g) U := by
  have := iter_bilin (ContinuousLinearMap.mul ℝ ℝ) hU hf hg w
  simpa using this

/-- A function that vanishes on an open set has all iterated derivatives zero there. -/
theorem iter_eq_zero_of_eqOn_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set P3}
    (hV : IsOpen V) {φ : P3 → E} (h : ∀ x ∈ V, φ x = 0)
    (w : List Ltr) : ∀ x ∈ V, iter w φ x = 0 := by
  have h0 : EqOn φ (0 : P3 → E) V := fun x hx ↦ by simpa using h x hx
  intro x hx
  have := iter_congr hV h0 w hx
  rw [this, iter_zero]; rfl

/-- The times up to the planting time: `{x | x.1 ≤ t_in}`. -/
def earlySet (tin : ℝ) : Set P3 := {x | x.1 ≤ tin}

/-- The early set is convex. -/
private theorem convex_earlySet (tin : ℝ) : Convex ℝ (earlySet tin) := by
  have : earlySet tin = {x : P3 | (ContinuousLinearMap.fst ℝ ℝ (ℝ × R2)) x ≤ tin} := rfl
  rw [this]
  exact convex_halfSpace_le (ContinuousLinearMap.fst ℝ ℝ (ℝ × R2)).isLinear tin

/-- The early set has nonempty interior. -/
private theorem interior_earlySet_nonempty (tin : ℝ) : (interior (earlySet tin)).Nonempty := by
  have hopen : IsOpen {x : P3 | x.1 < tin} := isOpen_lt continuous_fst continuous_const
  have hsub : {x : P3 | x.1 < tin} ⊆ earlySet tin := fun x hx ↦ by
    simp only [earlySet, Set.mem_ofPred_eq] at hx ⊢; exact le_of_lt hx
  refine ⟨((tin - 1), (0 : ℝ), (0 : R2)), interior_mono hsub ?_⟩
  rw [hopen.interior_eq]
  change tin - 1 < tin
  linarith

/-- The early set has unique derivatives. -/
private theorem uniqueDiffOn_earlySet (tin : ℝ) : UniqueDiffOn ℝ (earlySet tin) :=
  uniqueDiffOn_convex (convex_earlySet tin) (interior_earlySet_nonempty tin)

/-- A differentiable function that vanishes for `t ≤ t_in` has zero derivative at early points. -/
theorem fderiv_eq_zero_of_early {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tin : ℝ}
    {φ : P3 → E} {x : P3} (hx : x.1 ≤ tin)
    (hφ : DifferentiableAt ℝ φ x) (h0 : ∀ y : P3, y.1 ≤ tin → φ y = 0) : fderiv ℝ φ x = 0 := by
  have hxS : x ∈ earlySet tin := hx
  have h1 : HasFDerivWithinAt φ (fderiv ℝ φ x) (earlySet tin) x := hφ.hasFDerivAt.hasFDerivWithinAt
  have hev : φ =ᶠ[𝓝[earlySet tin] x] (fun _ ↦ (0 : E)) :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun y hy ↦ h0 y hy)
  have h2 : HasFDerivWithinAt φ (0 : P3 →L[ℝ] E) (earlySet tin) x :=
    (hasFDerivWithinAt_const (0 : E) x (earlySet tin)).congr_of_eventuallyEq hev (h0 x hx)
  exact (uniqueDiffOn_earlySet tin x hxS).eq h1 h2

/-- A function smooth on an open set and vanishing for `t ≤ t_in` has all iterated derivatives zero
for `t ≤ t_in`, given that this holds at the early points outside the set. -/
theorem iter_eq_zero_of_early {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set P3}
    (hU : IsOpen U) {φ : P3 → E} (hφ : ContDiffOn ℝ ∞ φ U)
    {tin : ℝ} (h0 : ∀ y : P3, y.1 ≤ tin → φ y = 0)
    (hU0 : ∀ y : P3, y.1 ≤ tin → y ∉ U → ∀ w : List Ltr, iter w φ y = 0) (w : List Ltr) :
    ∀ y : P3, y.1 ≤ tin → iter w φ y = 0 := by
  induction w with
  | nil => simpa using h0
  | cons l w ih =>
    intro y hy
    by_cases hyU : y ∈ U
    · simp only [iter_cons, dd]
      rw [fderiv_eq_zero_of_early hy
          (differentiableAt_of_contDiffOn hU (contDiffOn_iter hU hφ w) hyU) ih]
      rfl
    · exact hU0 y hy hyU (l :: w)

/-- Directional derivatives of a function periodic under the shift `p` are periodic. -/
theorem dd_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : P3 → E} {p : P3}
    (h : ∀ x, φ (x + p) = φ x) (v : P3) :
    ∀ x, dd v φ (x + p) = dd v φ x := by
  intro x
  have hfun : (fun y ↦ φ (y + p)) = φ := funext h
  simp only [dd]
  rw [← fderiv_comp_add_right, hfun]

/-- Iterated derivatives of a periodic function are periodic. -/
theorem iter_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : P3 → E} {p : P3}
    (h : ∀ x, φ (x + p) = φ x) (w : List Ltr) :
    ∀ x, iter w φ (x + p) = iter w φ x := by
  induction w with
  | nil => simpa using h
  | cons l w ih => simpa using dd_periodic ih l.vec

end Derivatives

end AffineCore.CascadeClasses
