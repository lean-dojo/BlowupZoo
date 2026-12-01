/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyProductEstimates.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.HalfHolderSpace
public import Euler.Torus.Hierarchy.PhaseJetBounds

/-!
# The finite weighted norms of Appendix D and Leibniz' rule for them

The norms of the expansion are sums over derivatives: `TorusEuler.hierarchyFiniteWordNorm` adds the
suprema of the derivatives along the sorted words of at most `n` weighted directions. Its Leibniz
rule is `TorusEuler.hierarchyFiniteWordNorm_bilinear_le`: for a bounded bilinear `B`, the norm of
`B(f, g)` is at most `N 2ⁿ · 2 ‖B‖ ‖f‖ ‖g‖`, with `N` the number of such words. It needs `f` and `g`
smooth with bounded word derivatives. `Euler.Torus.Hierarchy.ActualNorms` and
`Euler.Torus.Hierarchy.SourceBounds` use it for the profiles and the sources of the expansion.

## Motivation

In which norms are the profiles and the coefficients of Section 5 of the paper measured, and
what does a product cost in them? This module defines the finite sum over derivatives that
underlies the norms `‖f‖_[n]`, `‖f‖_[n],γ` and `‖c‖_[n],1/2` of (D.1) in Appendix D. It proves
Leibniz' rule at finite weighted order: the product estimate (D.4) of Lemma D.1, the form of the
rule with a strict decrease of the order that the differentiated equations of Lemma D.3 use, and
the scaling step of Lemma D.2(c). The bounds of the expansion at every order (Theorem 5.6) and
of the mean (Proposition 5.2) are stated in these norms. These bounds are behind each step of
the proof of Theorem 1.1.

## The idea

A derivative of order `m` in the label and the phase is written as a word of `m` letters, each
letter a direction; the word acts by differentiating in its directions one after the other. For
constant directions the order of the letters does not matter, so the sorted words with at most
`n` letters stand for the multi-indices of order at most `n`, each once. If the three label
directions are multiplied by the envelope radius `ℓ` and the phase direction by the profile
width `h`, a word with `m` label letters and `j` phase letters gives `ℓ^m h^j` times the
derivative. So the weights of (D.1) sit in the directions, and the norm is the sum over the
sorted words of the supremum of the word derivative over all times and points. The Hölder
variant adds the difference quotients with exponent `1/2` to each supremum. A weight in time is
put on the function before it is differentiated, since all derivatives are taken at fixed time.

Leibniz' rule for a bilinear expression `B(f, g)`: a word derivative is the sum over all ways
to give each letter to `f` or to `g`, which are `2^m` terms for a word of length `m`. Each term
is at most `‖B‖` times a word derivative of `f` times one of `g`, and a subword of a sorted
word is sorted, so each factor is at most its norm. This gives (D.4). Leaving out the one term
in which no letter falls on `f` leaves terms in which `g` carries strictly fewer letters. That
is what makes the induction on the order in Lemma D.3 work.

## Main results

* **definition** `TorusEuler.hierarchyAdmissibleWords`: the sorted words of length at most `n`
  in a finite ordered set of letters. For four letters they stand for the mixed derivatives in
  three label directions and the phase, of total order at most `n`.
* **definition** `TorusEuler.hierarchyMixedDirection`: the four weighted directions of (D.1):
  `ℓ` times each label direction and `h` times the phase direction.
* **definition** `TorusEuler.hierarchyFiniteWordNorm`: for a family `f t` of functions and
  direction fields `D`, the sum over the sorted words `w` of length at most `n` of the supremum
  over `t` and `x` of `‖D_w (f t)(x)‖`, and with the switch `holder` also of the half-Hölder
  quotients of `D_w (f t)` (`TorusEuler.hierarchyJetValues`). With the directions above it is
  `‖f‖_[n]`, and for `γ⁻¹ f` it is `‖f‖_[n],γ`.
* **lemma** `TorusEuler.phaseOperatorWord_bilinear`: for a bounded bilinear map `B`, smooth
  direction fields and smooth `f`, `g`, the word derivative of `B(f, g)` is the sum over the
  splits `TorusEuler.hierarchyLeibnizSplits` of the word of `B(D_{w₁} f, D_{w₂} g)`.
* **lemma** `TorusEuler.phaseOperatorWord_bilinear_commutator`: the word derivative of `B(f, g)`
  minus `B(f, D_w g)` is the sum over the splits with a letter on `f`; by
  `TorusEuler.hierarchyLeibnizSplits_order_lt` the factor `g` has fewer letters than `w` in each.
* **lemma** `TorusEuler.phaseOperatorWord_bilinear_bounds`: if the derivatives of `f` along all
  subwords of `w` are at most `Cf` and those of `g` at most `Cg`, the word derivative of
  `B(f, g)` is at most `2^m ‖B‖ Cf Cg`, `m` the length of `w`; and the same holds for half-Hölder
  increments with the constant `2^m · 2 ‖B‖ Cf Cg`.
* **lemma** `TorusEuler.hierarchyFiniteWordNorm_bilinear_le`: the product estimate (D.4). For
  smooth direction fields, families `f`, `g` that are smooth at every time and whose word
  derivatives of order at most `n` are bounded, the norm of order `n` of `B(f, g)` is at most
  `N 2ⁿ · 2 ‖B‖` times the product of the norms of `f` and `g`, where `N` is the number of sorted
  words of length at most `n`. It holds with and without the Hölder quotients.
* **lemma** `TorusEuler.hierarchy_weighted_coefficient_le`: if `D ≥ 1`, `ℓ D^k ≤ 1`, `m ≥ 1` and a
  number is at most `C D^(k(m+1))`, then `ℓ^m` times it is at most `C D^(2k) ℓ`. This is the
  second bound of Lemma D.2(c), which leaves one factor `ℓ`.

## Relations

Word derivatives, `TorusEuler.phaseOperatorWord`, are defined in
`Euler.Torus.Hierarchy.PhaseJetBounds`. `hierarchyFiniteWordNorm_clm_apply_le` is the corollary
of `hierarchyFiniteWordNorm_bilinear_le` for a coefficient with values in linear maps applied to
a field, and `hierarchyFiniteWordNorm_bilinear_le` follows from
`phaseOperatorWord_bilinear_bounds` word by word. `phaseOperatorWord_scaled_directions` and
`phaseOperatorWord_const_smul` say that a scaling of the directions and a factor in time pass
through a word derivative.

The norms of the profiles of the expansion, `unweightedSeminorm` and `amplitudeSeminorm` of
`Euler.Torus.Hierarchy.ActualNorms`, are this sum with the directions `hierarchyMixedDirection`,
and the product rule there specializes `hierarchyFiniteWordNorm_bilinear_le`. About forty-five
modules use the words and the norm, among them `Euler.Torus.Hierarchy.SourceBounds` and
`Euler.Torus.Hierarchy.LinearRelayBounds` for the sources of the levels,
`Euler.Torus.Endpoint.PhysicalJetEstimates` and `Euler.Torus.Endpoint.PhysicalMeanEstimate` for
the mean, and `Euler.Torus.Flow.ParentResidualEstimates` for the residual of the parent.
`Euler.Torus.Hierarchy.OscillatoryDerivativeEstimates` uses the splits and
`phaseOperatorWord_bilinear_commutator` for the differentiated transverse equation. The
statements of Lemma D.1 and Lemma D.2 in the form of the paper, `TorusEuler.paperLemmaD1_product`
and `TorusEuler.paperLemmaD2_weighted`, are in `Euler.Torus.Paper.AppendixDFields` and
`Euler.Torus.Paper.AppendixD`.

## What stays open

The sum is a norm only on families whose word derivatives are bounded: the supremum of an
unbounded set of real numbers is zero in Lean, so the estimates take boundedness as a
hypothesis. `Euler.Torus.Hierarchy.ActualNorms` proves it for the profiles of the expansion.
The rules (D.3) and (D.5) of Lemma D.1 for derivatives, phase averages and phase primitives,
and Lemma D.3 itself, are proved in other modules; here is only the form of Leibniz' rule that
Lemma D.3 needs.
-/

@[expose] public section

open scoped ContDiff

namespace TorusEuler

/-- Assign each derivative in an ordered word to one of the two factors.
The list retains multiplicity when equal coordinate directions recur. -/
def hierarchyLeibnizSplits {ι : Type*} : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | i :: w =>
    (hierarchyLeibnizSplits w).map (fun p => (i :: p.1, p.2)) ++
    (hierarchyLeibnizSplits w).map (fun p => (p.1, i :: p.2))

/-- Each split of a word `w` consists of two subwords of `w`, in the order of `w`, whose lengths
add up to the length of `w`. -/
theorem hierarchyLeibnizSplits_spec {ι : Type*} {w : List ι} {p : List ι × List ι}
    (hp : p ∈ hierarchyLeibnizSplits w) :
    List.Sublist p.1 w ∧ List.Sublist p.2 w ∧ p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil =>
    simp only [hierarchyLeibnizSplits, List.mem_singleton] at hp
    subst p
    exact ⟨.refl _, .refl _, rfl⟩
  | cons i w ih =>
    simp only [hierarchyLeibnizSplits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨h₁, h₂, hlen⟩ := ih hq
      exact ⟨h₁.cons_cons i, h₂.cons i, by simp only [List.length_cons]; omega⟩
    · obtain ⟨h₁, h₂, hlen⟩ := ih hq
      exact ⟨h₁.cons i, h₂.cons_cons i, by simp only [List.length_cons]; omega⟩

/-- A term with a derivative on the coefficient leaves a strictly lower
order derivative of the other factor, within the specified order budget. -/
theorem hierarchyLeibnizSplits_order_lt {ι : Type*} {w : List ι} {p : List ι × List ι}
    (hp : p ∈ hierarchyLeibnizSplits w) (hn : p.1 ≠ []) :
    p.2.length < w.length := by
  have hlen := (hierarchyLeibnizSplits_spec hp).2.2
  have hpos := List.length_pos_iff.mpr hn
  omega

/-- A word of length `m` has `2 ^ m` splits: each letter goes to one of the two factors. -/
@[simp] theorem length_hierarchyLeibnizSplits {ι : Type*} (w : List ι) :
    (hierarchyLeibnizSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [hierarchyLeibnizSplits, ih, pow_succ, Nat.mul_two]

private theorem hierarchyLeibnizSplits_append_undifferentiated {ι : Type*} (w : List ι) :
    hierarchyLeibnizSplits w =
      (hierarchyLeibnizSplits w).filter (fun p => !p.1.isEmpty) ++ [([], w)] := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    let s := hierarchyLeibnizSplits w
    let left (p : List ι × List ι) := (i :: p.1, p.2)
    let right (p : List ι × List ι) := (p.1, i :: p.2)
    let keep (p : List ι × List ι) := !p.1.isEmpty
    simp only [hierarchyLeibnizSplits, List.filter_append, List.filter_map]
    change s.map left ++ s.map right =
      (s.filter (fun _ => true)).map left ++ (s.filter keep).map right ++ [([], i :: w)]
    rw [List.filter_true, show s.map right = ((s.filter keep) ++ [([], w)]).map right from
      congrArg (List.map right) ih, List.map_append, List.append_assoc]
    rfl

section ProductRule

variable {ι U E F G : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem contDiff_listSum {α : Type*} (l : List α) (f : α → U → G)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => (l.map fun i => f i x).sum) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih => exact (hf i).add ih

private theorem directionalDerivative_listSum {α : Type*} (d : U → U) (l : List α)
    (f : α → U → G) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : U) :
    phaseDirectionalDerivative d (fun y => (l.map fun i => f i y).sum) x =
      (l.map fun i => phaseDirectionalDerivative d (f i) x).sum := by
  induction l with
  | nil => simp [phaseDirectionalDerivative]
  | cons i l ih =>
    change fderiv ℝ (f i + fun y => (l.map fun j => f j y).sum) x (d x) = _
    rw [fderiv_add ((hf i).differentiable (by simp) x)
      ((contDiff_listSum l f hf).differentiable (by simp) x)]
    exact congrArg ((phaseDirectionalDerivative d (f i) x) + ·) ih

private theorem directionalDerivative_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    {f : U → E} {g : U → F} {x : U} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x)
    (d : U → U) :
    phaseDirectionalDerivative d (fun y => B (f y) (g y)) x =
      B (phaseDirectionalDerivative d f x) (g x) +
        B (f x) (phaseDirectionalDerivative d g x) := by
  have h := (B.hasFDerivAt.comp x hf.hasFDerivAt).clm_apply hg.hasFDerivAt
  change HasFDerivAt (fun y => B (f y) (g y)) _ x at h
  unfold phaseDirectionalDerivative
  rw [h.fderiv]
  exact add_comm _ _

/-- Exact ordered Leibniz formula for a real continuous bilinear operator,
including application of an operator-valued coefficient to a vector field. For a bounded
bilinear map `B`, smooth direction fields `D i` and smooth `f`, `g`, the derivative of
`y ↦ B (f y) (g y)` along a word `w` at `x` is the sum over the splits `(w₁, w₂)` of `w` of
`B (D_{w₁} f x) (D_{w₂} g x)`. All product estimates of this module follow from this formula.
The proof is an induction on the word: one more letter differentiates each term once in each
factor. -/
theorem phaseOperatorWord_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    {D : ι → U → U} (hD : ∀ i, ContDiff ℝ ∞ (D i))
    {f : U → E} {g : U → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : List ι) (x : U) :
    phaseOperatorWord D w (fun y => B (f y) (g y)) x =
      ((hierarchyLeibnizSplits w).map fun p =>
        B (phaseOperatorWord D p.1 f x) (phaseOperatorWord D p.2 g x)).sum := by
  induction w generalizing x with
  | nil => simp [phaseOperatorWord, hierarchyLeibnizSplits]
  | cons i w ih =>
    change phaseDirectionalDerivative (D i) (phaseOperatorWord D w (fun y => B (f y) (g y))) x = _
    rw [funext ih, directionalDerivative_listSum]
    · simp only [hierarchyLeibnizSplits, List.map_append, List.sum_append, List.map_map,
        Function.comp_apply, phaseOperatorWord, ← List.sum_map_add]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      exact directionalDerivative_bilinear B
        ((contDiff_phaseOperatorWord hD hf p.1).differentiable (by simp) x)
        ((contDiff_phaseOperatorWord hD hg p.2).differentiable (by simp) x) (D i)
    · intro p
      exact (B.contDiff.comp (contDiff_phaseOperatorWord hD hf p.1)).clm_apply
        (contDiff_phaseOperatorWord hD hg p.2)

/-- Scaling the directions multiplies a word derivative by the product of
its coordinate weights. This supplies the weights `ℓ^m * h^j` of (D.1). -/
theorem phaseOperatorWord_scaled_directions (r : ι → ℝ)
    {D : ι → U → U} (hD : ∀ i, ContDiff ℝ ∞ (D i))
    {f : U → E} (hf : ContDiff ℝ ∞ f) (w : List ι) (x : U) :
    phaseOperatorWord (fun i y => r i • D i y) w f x =
      (w.map r).prod • phaseOperatorWord D w f x := by
  induction w generalizing x with
  | nil => simp [phaseOperatorWord]
  | cons i w ih =>
    change fderiv ℝ (phaseOperatorWord (fun i y => r i • D i y) w f) x (r i • D i x) =
      (r i * (w.map r).prod) • fderiv ℝ (phaseOperatorWord D w f) x (D i x)
    rw [funext ih, fderiv_fun_const_smul ((contDiff_phaseOperatorWord hD hf w).differentiable
      (by simp) x)]
    simp [smul_smul]

/-- A time weight may be applied to the field before taking any label or
phase derivative at fixed time. -/
theorem phaseOperatorWord_const_smul {D : ι → U → U}
    (hD : ∀ i, ContDiff ℝ ∞ (D i)) {f : U → E} (hf : ContDiff ℝ ∞ f)
    (r : ℝ) (w : List ι) (x : U) :
    phaseOperatorWord D w (fun y => r • f y) x = r • phaseOperatorWord D w f x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change fderiv ℝ (phaseOperatorWord D w (fun y => r • f y)) x (D i x) =
      r • fderiv ℝ (phaseOperatorWord D w f) x (D i x)
    rw [funext ih, fderiv_fun_const_smul ((contDiff_phaseOperatorWord hD hf w).differentiable
      (by simp) x)]
    rfl

omit [NormedSpace ℝ G] in
private theorem norm_listSum_le {α : Type*} (l : List α) (f : α → G) :
    ‖(l.map f).sum‖ ≤ (l.map fun a => ‖f a‖).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- The word Leibniz formula bounds each derivative by the convolution of
the norms of lower-order derivatives. The directions may already carry
their weights. -/
theorem norm_phaseOperatorWord_bilinear_le (B : E →L[ℝ] F →L[ℝ] G)
    {D : ι → U → U} (hD : ∀ i, ContDiff ℝ ∞ (D i))
    {f : U → E} {g : U → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : List ι) (x : U) :
    ‖phaseOperatorWord D w (fun y => B (f y) (g y)) x‖ ≤
      ((hierarchyLeibnizSplits w).map fun p =>
        ‖B‖ * ‖phaseOperatorWord D p.1 f x‖ * ‖phaseOperatorWord D p.2 g x‖).sum := by
  rw [phaseOperatorWord_bilinear B hD hf hg]
  exact (norm_listSum_le _ _).trans <|
    List.sum_le_sum fun p _ => B.le_opNorm₂ _ _

/-- The differentiated product with its same-level term removed. Every
remaining term uses a strictly lower order derivative of the second factor. Under the
hypotheses of `phaseOperatorWord_bilinear`, the derivative of `B(f, g)` along `w` minus
`B (f x) (D_w g x)` is the sum of `B (D_{w₁} f x) (D_{w₂} g x)` over the splits in which `w₁` is
not empty; in these `w₂` is shorter than `w` (`hierarchyLeibnizSplits_order_lt`). This is the
differentiated equation in the proof of Lemma D.3 of the paper: a derivative that falls on a
coefficient leaves fewer derivatives on the solution.
`Euler.Torus.Hierarchy.OscillatoryDerivativeEstimates` uses it for the transverse equation. The
proof removes the one split with `w₁` empty from the formula `phaseOperatorWord_bilinear`. -/
theorem phaseOperatorWord_bilinear_commutator (B : E →L[ℝ] F →L[ℝ] G)
    {D : ι → U → U} (hD : ∀ i, ContDiff ℝ ∞ (D i))
    {f : U → E} {g : U → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : List ι) (x : U) :
    phaseOperatorWord D w (fun y => B (f y) (g y)) x - B (f x) (phaseOperatorWord D w g x) =
      (((hierarchyLeibnizSplits w).filter fun p => !p.1.isEmpty).map fun p =>
        B (phaseOperatorWord D p.1 f x) (phaseOperatorWord D p.2 g x)).sum := by
  rw [phaseOperatorWord_bilinear B hD hf hg]
  nth_rewrite 1 [hierarchyLeibnizSplits_append_undifferentiated w]
  simp [phaseOperatorWord]

omit [NormedSpace ℝ G] in
private theorem listSum_sub {α : Type*} (l : List α) (f g : α → G) :
    (l.map f).sum - (l.map g).sum = (l.map fun j => f j - g j).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    abel

private theorem norm_bilinear_sub_le (B : E →L[ℝ] F →L[ℝ] G)
    (a a' : E) (b b' : F) :
    ‖B a b - B a' b'‖ ≤
      ‖B‖ * ‖a - a'‖ * ‖b‖ + ‖B‖ * ‖a'‖ * ‖b - b'‖ := by
  have h : B a b - B a' b' = B (a - a') b + B a' (b - b') := by
    simp only [map_sub, _root_.sub_apply]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))

/-- The corresponding convolution bound for differences of the derivatives.
This supplies the numerator of the half-Hölder seminorm. -/
theorem norm_phaseOperatorWord_bilinear_sub_le (B : E →L[ℝ] F →L[ℝ] G)
    {D : ι → U → U} (hD : ∀ i, ContDiff ℝ ∞ (D i))
    {f : U → E} {g : U → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : List ι) (x y : U) :
    ‖phaseOperatorWord D w (fun z => B (f z) (g z)) x -
      phaseOperatorWord D w (fun z => B (f z) (g z)) y‖ ≤
      ((hierarchyLeibnizSplits w).map fun p =>
        ‖B‖ * ‖phaseOperatorWord D p.1 f x - phaseOperatorWord D p.1 f y‖ *
          ‖phaseOperatorWord D p.2 g x‖ +
        ‖B‖ * ‖phaseOperatorWord D p.1 f y‖ *
          ‖phaseOperatorWord D p.2 g x - phaseOperatorWord D p.2 g y‖).sum := by
  rw [phaseOperatorWord_bilinear B hD hf hg, phaseOperatorWord_bilinear B hD hf hg, listSum_sub]
  exact (norm_listSum_le _ _).trans <|
    List.sum_le_sum fun p _ => norm_bilinear_sub_le B _ _ _ _

private theorem listSum_le_card_mul {α : Type*} (l : List α) (f : α → ℝ)
    {M : ℝ} (h : ∀ a ∈ l, f a ≤ M) : (l.map f).sum ≤ (l.length : ℝ) * M := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    exact (add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))).trans_eq (add_comm _ _)

/-- Finite-order sup and difference bounds for a product. The hypotheses
need only hold for subwords of the specified derivative. If the derivatives of `f` along all
subwords of `w` are at most `Cf ≥ 0` in norm and those of `g` at most `Cg`, at every point, then
the derivative of `B(f, g)` along `w` is at most `2 ^ m * ‖B‖ * Cf * Cg`, with `m` the length of
`w`. If moreover the increments of these derivatives between two points `x`, `y` are at most
`Cf * √(dist x y)` and `Cg * √(dist x y)`, then the increment of the derivative of `B(f, g)` is
at most `2 ^ m * (2 * ‖B‖ * Cf * Cg) * √(dist x y)`. `hierarchyFiniteWordNorm_bilinear_le` applies
this to every sorted word. Each of the `2 ^ m` terms of Leibniz' formula is bounded
separately. -/
theorem phaseOperatorWord_bilinear_bounds (B : E →L[ℝ] F →L[ℝ] G)
    {D : ι → U → U} (hD : ∀ i, ContDiff ℝ ∞ (D i))
    {f : U → E} {g : U → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : List ι) {Cf Cg : ℝ} (hCf : 0 ≤ Cf)
    (hF : ∀ v, List.Sublist v w → ∀ x, ‖phaseOperatorWord D v f x‖ ≤ Cf)
    (hG : ∀ v, List.Sublist v w → ∀ x, ‖phaseOperatorWord D v g x‖ ≤ Cg) :
    (∀ x, ‖phaseOperatorWord D w (fun y => B (f y) (g y)) x‖ ≤
      (2 : ℝ) ^ w.length * ‖B‖ * Cf * Cg) ∧
    ((∀ v, List.Sublist v w → ∀ x y,
        ‖phaseOperatorWord D v f x - phaseOperatorWord D v f y‖ ≤ Cf * Real.sqrt (dist x y)) →
      (∀ v, List.Sublist v w → ∀ x y,
        ‖phaseOperatorWord D v g x - phaseOperatorWord D v g y‖ ≤ Cg * Real.sqrt (dist x y)) →
      ∀ x y, ‖phaseOperatorWord D w (fun z => B (f z) (g z)) x -
        phaseOperatorWord D w (fun z => B (f z) (g z)) y‖ ≤
        (2 : ℝ) ^ w.length * (2 * ‖B‖ * Cf * Cg) * Real.sqrt (dist x y)) := by
  have hlen : ((hierarchyLeibnizSplits w).length : ℝ) = (2 : ℝ) ^ w.length := by
    simp
  constructor
  · intro x
    refine (norm_phaseOperatorWord_bilinear_le B hD hf hg w x).trans ?_
    refine (listSum_le_card_mul _ _ (M := ‖B‖ * Cf * Cg) (fun p hp => ?_)).trans_eq ?_
    · obtain ⟨h₁, h₂, _⟩ := hierarchyLeibnizSplits_spec hp
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hF p.1 h₁ x) (norm_nonneg B))
        (hG p.2 h₂ x) (norm_nonneg _) (mul_nonneg (norm_nonneg B) hCf)
    · rw [hlen]
      ring
  · intro hFd hGd x y
    refine (norm_phaseOperatorWord_bilinear_sub_le B hD hf hg w x y).trans ?_
    refine (listSum_le_card_mul _ _ (M := 2 * ‖B‖ * Cf * Cg * Real.sqrt (dist x y))
      (fun p hp => ?_)).trans_eq ?_
    · obtain ⟨h₁, h₂, _⟩ := hierarchyLeibnizSplits_spec hp
      have ha := mul_le_mul
        (mul_le_mul_of_nonneg_left (hFd p.1 h₁ x y) (norm_nonneg B))
        (hG p.2 h₂ x) (norm_nonneg _) (mul_nonneg (norm_nonneg B) (mul_nonneg hCf (Real.sqrt_nonneg _)))
      have hb := mul_le_mul
        (mul_le_mul_of_nonneg_left (hF p.1 h₁ y) (norm_nonneg B))
        (hGd p.2 h₂ x y) (norm_nonneg _) (mul_nonneg (norm_nonneg B) hCf)
      refine (add_le_add ha hb).trans_eq ?_
      ring
    · rw [hlen]
      ring

end ProductRule

section FiniteNorm

variable {ι T U E F G : Type*} [Fintype ι] [LinearOrder ι]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The canonical sorted derivative words of total order at most `n`.
For `Fin 4`, the first three letters specify the label multi-index
and the last specifies the phase order in (D.1). It is the finite set of the words in the
letters `ι` that have at most `n` letters, in nondecreasing order
(`mem_hierarchyAdmissibleWords`). The finite norms of the library are sums over this set, so
each mixed derivative of order at most `n` is counted once. -/
def hierarchyAdmissibleWords (ι : Type*) [Fintype ι] [LinearOrder ι] (n : ℕ) : Finset (List ι) :=
  (Finset.range (n + 1)).biUnion fun k =>
    ((Finset.univ : Finset (Fin k → ι)).image List.ofFn).filter (List.Pairwise (· ≤ ·))

/-- A word is admissible of order `n` exactly when it has at most `n` letters and its letters
are in nondecreasing order. -/
theorem mem_hierarchyAdmissibleWords {n : ℕ} {w : List ι} :
    w ∈ hierarchyAdmissibleWords ι n ↔ w.length ≤ n ∧ w.Pairwise (· ≤ ·) := by
  constructor
  · intro hw
    obtain ⟨k, hk, h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hout, hsorted⟩ := Finset.mem_filter.mp h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hout
    exact ⟨by simpa using Finset.mem_range.mp hk, hsorted⟩
  · rintro ⟨hn, hs⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), Finset.mem_filter.mpr ⟨?_, hs⟩⟩
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get _⟩

/-- Quantities measured by the supremum at each word. The half-Hölder
choice also includes all half-power difference quotients at fixed time,
with the max convention of `HalfHolder`. -/
def hierarchyJetValues (holder : Prop) (D : ι → U → U)
    (w : List ι) (f : T → U → E) : Set ℝ :=
  {r | r = 0 ∨ (∃ t x, ‖phaseOperatorWord D w (f t) x‖ = r) ∨
    (holder ∧ ∃ t x y, ‖phaseOperatorWord D w (f t) x - phaseOperatorWord D w (f t) y‖ /
      Real.sqrt (dist x y) = r)}

/-- The finite weighted norm, when the directional fields already include
their weights and the profile already includes any fixed-time normalization. For a family `f t`
of functions, it is the sum over the sorted words `w` of length at most `n` of the supremum of
`hierarchyJetValues holder D w f`: of the norms of the derivative of `f t` along `w` over all `t`
and all points, and, if `holder` holds, also of its half-Hölder quotients. With the directions
`hierarchyMixedDirection ℓ h` this is the norm `‖f‖_[n]` of (D.1) of the paper, and applied to
`γ⁻¹ f` it is `‖f‖_[n],γ`. It is a real number with the properties of a norm only when these
sets are bounded above; the estimates state this as a hypothesis. -/
noncomputable def hierarchyFiniteWordNorm (holder : Prop) (D : ι → U → U)
    (n : ℕ) (f : T → U → E) : ℝ :=
  ∑ w ∈ hierarchyAdmissibleWords ι n, sSup (hierarchyJetValues holder D w f)

omit [Fintype ι] [LinearOrder ι] in
private theorem hierarchyJetValues_nonempty (holder : Prop) (D : ι → U → U)
    (w : List ι) (f : T → U → E) :
    (hierarchyJetValues holder D w f).Nonempty :=
  ⟨0, Or.inl rfl⟩

private theorem hierarchyJetValues_sup_le_finiteNorm {holder : Prop} {D : ι → U → U}
    {n : ℕ} {f : T → U → E}
    (hbdd : ∀ w ∈ hierarchyAdmissibleWords ι n, BddAbove (hierarchyJetValues holder D w f))
    {w : List ι} (hw : w ∈ hierarchyAdmissibleWords ι n) :
    sSup (hierarchyJetValues holder D w f) ≤ hierarchyFiniteWordNorm holder D n f := by
  apply Finset.single_le_sum _ hw
  intro v hv
  exact le_csSup (hbdd v hv) (Or.inl rfl)

/-- When the jet values of all admissible words of order at most `n` are bounded above, every such
word applied to `f t` is bounded by the finite word norm `M`, and if `holder` holds its increments are
bounded by `M * √(dist x y)`. -/
theorem wordNorm_bounds_of_bdd {holder : Prop} {D : ι → U → U}
    {n : ℕ} {f : T → U → E}
    (hbdd : ∀ w ∈ hierarchyAdmissibleWords ι n, BddAbove (hierarchyJetValues holder D w f))
    {w : List ι} (hw : w ∈ hierarchyAdmissibleWords ι n) (t : T) :
    let M := hierarchyFiniteWordNorm holder D n f
    (∀ x, ‖phaseOperatorWord D w (f t) x‖ ≤ M) ∧
    (holder → ∀ x y, ‖phaseOperatorWord D w (f t) x - phaseOperatorWord D w (f t) y‖ ≤
      M * Real.sqrt (dist x y)) := by
  have hM := hierarchyJetValues_sup_le_finiteNorm hbdd hw
  refine ⟨fun x => (le_csSup (hbdd w hw) (Or.inr (Or.inl ⟨t, x, rfl⟩))).trans hM,
    fun hH x y => ?_⟩
  by_cases hxy : x = y
  · subst y
    simp
  · apply (div_le_iff₀ (Real.sqrt_pos.2 (dist_pos.mpr hxy))).mp
    exact (le_csSup (hbdd w hw) (Or.inr (Or.inr ⟨hH, t, x, y, rfl⟩))).trans hM

/-- The product estimate (D.4) for all admissible derivative orders,
with the sup norm or the half-Hölder norm according to `holder`. Apply
it in the weighted coordinate directions to `f` and the time-normalized
second factor. The constant depends only on the order and the index set.

Statement: let `B` be a bounded bilinear map, `D i` smooth direction fields, and `f`, `g`
families that are smooth at every time and whose derivatives along the sorted words of length
at most `n` are bounded above. Then the norm of order `n` of `(t, x) ↦ B (f t x) (g t x)` is at
most `N * 2 ^ n * (2 * ‖B‖ * ‖f‖ * ‖g‖)`, where `N` is the number of sorted words of length at most
`n` and the norms are `hierarchyFiniteWordNorm` of order `n` with the same directions.

This is Lemma D.1, (D.4), of the paper, and every product in the sources of the expansion is
estimated with it. The proof bounds each word by `phaseOperatorWord_bilinear_bounds`, with the
norms of `f` and `g` as the bounds for their subwords, and sums over the words. -/
theorem hierarchyFiniteWordNorm_bilinear_le (B : E →L[ℝ] F →L[ℝ] G)
    (holder : Prop) {D : ι → U → U} (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (n : ℕ) {f : T → U → E} {g : T → U → F}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hfbd : ∀ w ∈ hierarchyAdmissibleWords ι n, BddAbove (hierarchyJetValues holder D w f))
    (hgbd : ∀ w ∈ hierarchyAdmissibleWords ι n, BddAbove (hierarchyJetValues holder D w g)) :
    hierarchyFiniteWordNorm holder D n (fun t x => B (f t x) (g t x)) ≤
      (hierarchyAdmissibleWords ι n).card * (2 : ℝ) ^ n *
        (2 * ‖B‖ * hierarchyFiniteWordNorm holder D n f * hierarchyFiniteWordNorm holder D n g) := by
  let K := hierarchyAdmissibleWords ι n
  let Mf := hierarchyFiniteWordNorm holder D n f
  let Mg := hierarchyFiniteWordNorm holder D n g
  have hnF : 0 ≤ Mf := Finset.sum_nonneg fun w hw => le_csSup (hfbd w hw) (Or.inl rfl)
  have hnG : 0 ≤ Mg := Finset.sum_nonneg fun w hw => le_csSup (hgbd w hw) (Or.inl rfl)
  let C := (2 : ℝ) ^ n * (2 * ‖B‖ * Mf * Mg)
  have hpos : 0 ≤ C := by dsimp only [C]; positivity
  have hterm (w : List ι) (hw : w ∈ K) :
      sSup (hierarchyJetValues holder D w (fun t x => B (f t x) (g t x))) ≤ C := by
    obtain ⟨horder, hsorted⟩ := mem_hierarchyAdmissibleWords.mp hw
    have hsub (v : List ι) (hv : List.Sublist v w) : v ∈ K :=
      mem_hierarchyAdmissibleWords.mpr ⟨hv.length_le.trans horder, hsorted.sublist hv⟩
    have hpow : (2 : ℝ) ^ w.length ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) horder
    have hbounds (t : T) := phaseOperatorWord_bilinear_bounds B hD (hf t) (hg t)
      w hnF (fun v hv => (wordNorm_bounds_of_bdd hfbd (hsub v hv) t).1)
      (fun v hv => (wordNorm_bounds_of_bdd hgbd (hsub v hv) t).1)
    apply csSup_le (hierarchyJetValues_nonempty _ _ _ _)
    rintro r (rfl | ⟨t, x, rfl⟩ | ⟨hH, t, x, y, rfl⟩)
    · exact hpos
    · refine ((hbounds t).1 x).trans ?_
      dsimp only [C]
      calc
        _ ≤ (2 : ℝ) ^ n * ‖B‖ * Mf * Mg := by gcongr
        _ ≤ _ := by nlinarith [show 0 ≤ (2 : ℝ) ^ n * ‖B‖ * Mf * Mg by positivity]
    · by_cases hxy : x = y
      · subst y
        simpa only [sub_self, norm_zero, zero_div] using hpos
      · apply (div_le_iff₀ (Real.sqrt_pos.2 (dist_pos.mpr hxy))).mpr
        refine ((hbounds t).2
          (fun v hv => (wordNorm_bounds_of_bdd hfbd (hsub v hv) t).2 hH)
          (fun v hv => (wordNorm_bounds_of_bdd hgbd (hsub v hv) t).2 hH) x y).trans ?_
        dsimp only [C]
        gcongr
  change (∑ w ∈ K, sSup (hierarchyJetValues holder D w (fun t x => B (f t x) (g t x)))) ≤ _
  calc
    _ ≤ ∑ _ ∈ K, C := Finset.sum_le_sum hterm
    _ = _ := by simp [K, C, Mf, Mg, mul_assoc]

/-- The real operator-valued coefficient version of (D.4). A time weight
on the second factor remains a time weight on the product by linearity. -/
theorem hierarchyFiniteWordNorm_clm_apply_le
    (holder : Prop) {D : ι → U → U} (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (n : ℕ) {c : T → U → F →L[ℝ] G} {g : T → U → F}
    (hc : ∀ t, ContDiff ℝ ∞ (c t)) (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hcbd : ∀ w ∈ hierarchyAdmissibleWords ι n, BddAbove (hierarchyJetValues holder D w c))
    (hgbd : ∀ w ∈ hierarchyAdmissibleWords ι n, BddAbove (hierarchyJetValues holder D w g)) :
    hierarchyFiniteWordNorm holder D n (fun t x => c t x (g t x)) ≤
      (hierarchyAdmissibleWords ι n).card * (2 : ℝ) ^ n *
        (2 * hierarchyFiniteWordNorm holder D n c * hierarchyFiniteWordNorm holder D n g) := by
  let B : (F →L[ℝ] G) →L[ℝ] F →L[ℝ] G :=
    ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ G)
  have hB : ‖B‖ ≤ 1 := by
    simp only [B, ContinuousLinearMap.opNorm_flip, ContinuousLinearMap.apply]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    simp only [ContinuousLinearMap.coe_id', id, one_mul]
    rfl
  have hnF : 0 ≤ hierarchyFiniteWordNorm holder D n c :=
    Finset.sum_nonneg fun w hw => le_csSup (hcbd w hw) (Or.inl rfl)
  have hnG : 0 ≤ hierarchyFiniteWordNorm holder D n g :=
    Finset.sum_nonneg fun w hw => le_csSup (hgbd w hw) (Or.inl rfl)
  refine (hierarchyFiniteWordNorm_bilinear_le B holder hD n hc hg hcbd hgbd).trans ?_
  calc
    _ ≤ (hierarchyAdmissibleWords ι n).card * (2 : ℝ) ^ n *
        (2 * 1 * hierarchyFiniteWordNorm holder D n c * hierarchyFiniteWordNorm holder D n g) := by
      gcongr
    _ = _ := by rw [mul_one]

end FiniteNorm

/-- The weighted label and phase directions in (D.1), indexed so that
their sorted words represent exactly one word per mixed multi-index. For `i = 0, 1, 2` it is the
constant direction `ℓ` times the `i`-th label direction, and for `i = 3` it is `h` times the
phase direction, in the space of pairs of a label and a phase. A sorted word with `m` label
letters and `j` phase letters then gives `ℓ^m h^j` times a mixed derivative, so the norms of the
profiles are `hierarchyFiniteWordNorm` in these directions. -/
noncomputable def hierarchyMixedDirection (ℓ h : ℝ) (i : Fin 4) : (Vec3 × ℝ) → Vec3 × ℝ :=
  fun _ => Fin.lastCases (h • phaseCoordinateDirection (.inr ()))
    (fun j => ℓ • phaseCoordinateDirection (.inl j)) i

/-- Under the scale choice of Lemma D.2(c), a positive-order coefficient
bound of the form (D.6) leaves one factor of the envelope radius. If `D ≥ 1`, `ℓ ≥ 0`, `C ≥ 0`,
`ℓ * D ^ k ≤ 1`, `m ≥ 1` and `bound ≤ C * D ^ (k * (m + 1))`, then
`ℓ ^ m * bound ≤ C * D ^ (2 * k) * ℓ`. With `bound` the supremum of the label derivatives of
order `m` of a coefficient this is the second bound of Lemma D.2(c) of the paper, which makes
the condition (D.7) of Lemma D.3 hold for a small radius. `Euler.Torus.Paper.AppendixD` uses it.
The proof writes `ℓ ^ m * D ^ (k * (m + 1))` as `D ^ k * (ℓ * D ^ k) ^ m` and keeps one factor
`ℓ * D ^ k`. -/
theorem hierarchy_weighted_coefficient_le {D ℓ C bound : ℝ} {k m : ℕ}
    (hD : 1 ≤ D) (hℓ : 0 ≤ ℓ) (hC : 0 ≤ C) (hscale : ℓ * D ^ k ≤ 1)
    (hm : 1 ≤ m) (hbound : bound ≤ C * D ^ (k * (m + 1))) :
    ℓ ^ m * bound ≤ C * D ^ (2 * k) * ℓ := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  calc
    ℓ ^ m * bound ≤ ℓ ^ m * (C * D ^ (k * (m + 1))) :=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg hℓ _)
    _ = C * D ^ k * (ℓ * D ^ k) ^ m := by
      rw [Nat.mul_succ, pow_add, pow_mul, mul_pow]
      ring
    _ ≤ C * D ^ k * (ℓ * D ^ k) :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one (mul_nonneg hℓ (pow_nonneg hD₀ _))
        hscale (by omega)) (mul_nonneg hC (pow_nonneg hD₀ _))
    _ = _ := by rw [pow_mul]; ring

end TorusEuler
