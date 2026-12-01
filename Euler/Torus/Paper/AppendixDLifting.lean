/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperAppendixDLifting.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.MeanDerivativeLifting
public import Euler.Torus.Hierarchy.ProductEstimates
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Lemma D.3: lifting an estimate of order zero to every derivative order

## Motivation

The two linear problems of a step of the construction, the mean equation and the transverse
equation, come with an estimate of order zero: the endpoint inverse of Theorem 4.2 in a
Hölder norm, and the weighted bound (5.23) along particle paths. Section 5 of the paper needs
the same estimates for all label and phase derivatives, and with one factor only of the
constant of order zero, so that the power of the parent bound `𝖣` does not grow with the
order. Lemma D.3 (Appendix D) provides this: for an equation `ℒ₀v + Σ T_ν(c_ν v) = F` whose
coefficients `c_ν` have small weighted derivatives, condition (D.7), every solution satisfies
`‖v‖_[n],γ ≤ C_n C_low ‖f‖_[n],γ`. Proposition 5.2 and Lemma 5.3 rest on it. Does the library
prove the lemma in this generality? This module states it for abstract vector spaces of
coefficients, solutions and forcings with commuting derivations. Neither main theorem uses
this module.

## The idea

Differentiate the equation along a word of coordinate derivatives. The operator `ℒ₀`
commutes with the derivatives, and the Leibniz rule distributes the letters of the word
between a coefficient and the solution. So the derivative of `v` along the word solves the
same equation, with a right side made of the derivative of `F` and of terms in which at
least one derivative falls on a coefficient and fewer derivatives fall on `v`. Apply the
estimate of order zero to this equation. Each of the new terms carries the product of the
constant of order zero with a weighted derivative of a coefficient, and by (D.7) that
product is bounded by a constant that does not contain the constant of order zero. A strong
induction on the length of the word then bounds every derivative of `v` by the constant of
order zero times the norm of the forcing times a constant that depends on the order and on
the constants of (D.7) only.

## Main results

* **definition** `TorusEuler.appendixDerivativeWord`: the composition of derivative maps along
  a word of letters.
* **definition** `TorusEuler.appendixFiniteDerivativeNorm`: the norm of order `n`, the sum
  over the sorted words of length at most `n` of a seminorm of the derivative along the word.
* **lemma** `TorusEuler.appendixFiniteDerivativeNorm_scaled`: with weighted derivative maps
  `rᵢ Dᵢ`, `rᵢ ≥ 0`, this norm is the sum of the unweighted terms times the products of the
  weights of their letters, as in (D.1).
* **lemma** `TorusEuler.appendixDerivativeWord_equation`: the derivative along a word of a
  solution of `L₀v + Σ Bⱼ(cⱼ, v) = f` solves the same equation with the right side described
  above.
* **lemma** `TorusEuler.appendixSlowCoefficient_word_le`: condition (D.7) for the sum of the
  coefficient derivatives of one order implies it for each word of that order.
* **lemma** `TorusEuler.paperLemmaD3_lifting`: Lemma D.3. If the estimate of order zero
  `p_E(u) ≤ low · p_F(L₀u + Σ Bⱼ(cⱼ, u))` holds for all `u`, the maps `Bⱼ` are bounded by
  `bⱼ`, and `low · Σ bⱼ p_A(D^w cⱼ) ≤ slow(|w|)` for the words with `1 ≤ |w| ≤ n`, then every
  solution of `L₀v + Σ Bⱼ(cⱼ, v) = f` satisfies `‖v‖_n ≤ N (1 + 2^n Σ slow)^n · low · ‖f‖_n`,
  with `N` the number of sorted words of length at most `n`.

## Relations

The arithmetic of the induction is `TorusEuler.meanDerivativeLifting`
(`Euler.Torus.Endpoint.MeanDerivativeLifting`), and the Leibniz splittings of a word are
`TorusEuler.endpointMixedCorrectionPairs`
(`Euler.Torus.Endpoint.SpatialDerivativeHierarchy`). The sorted words are
`TorusEuler.hierarchyAdmissibleWords` (`Euler.Torus.Hierarchy.ProductEstimates`). The working
estimates do not pass through this abstract statement. The mean equation is lifted by
`TorusEuler.endpointWeightedPhysicalMeanEstimate` (`Euler.Torus.Endpoint.PhysicalJetEstimates`)
with the same arithmetic, and the transverse equation by
`TorusEuler.linearODE_wordBounds_Icc` (`Euler.Torus.Hierarchy.OscillatoryDerivativeEstimates`),
which repeats the argument for a linear system of ordinary differential equations. No other
module of the library imports this one.

## What stays open

The statement is about linear spaces with seminorms; that the mean and transverse equations
are instances, with their constraints, quotient by gradients and prescribed data, is not
proved here. The estimate of order zero and condition (D.7) are hypotheses. The constant
`N (1 + 2^n Σ slow)^n` is the one that the induction gives and is not claimed to be the best
one.
-/

@[expose] public section

namespace TorusEuler

section WordDerivatives

variable {I E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Apply coordinate derivative maps in word order, with the outermost
derivative first. The maps can already include coordinate weights. For a family `D` of linear
maps of a real vector space indexed by letters, `appendixDerivativeWord D [i₁, …, iₖ]` is the
composition `D i₁ ∘ ⋯ ∘ D iₖ`, and the empty word gives the identity. In the paper the maps are
`ℓ ∂_{aᵢ}` and `h ∂ₛ` acting on fields. -/
def appendixDerivativeWord (D : I → E →ₗ[ℝ] E) : List I → E →ₗ[ℝ] E
  | [] => LinearMap.id
  | i :: w => (D i).comp (appendixDerivativeWord D w)

/-- The derivative along the empty word is the identity. -/
@[simp] theorem appendixDerivativeWord_nil (D : I → E →ₗ[ℝ] E) (u : E) :
    appendixDerivativeWord D [] u = u := rfl

/-- The derivative along the word `i :: w` is the derivative `D i` of the derivative along
`w`. -/
@[simp] theorem appendixDerivativeWord_cons (D : I → E →ₗ[ℝ] E) (i : I) (w : List I) (u : E) :
    appendixDerivativeWord D (i :: w) u = D i (appendixDerivativeWord D w u) := rfl

/-- Multiplying each coordinate derivative by its weight multiplies the
whole derivative by the product of its letter weights: the derivative along a word `w` for the
maps `rᵢ Dᵢ` is the product of the numbers `rᵢ` over the letters of `w` times the derivative
along `w` for the maps `Dᵢ`. -/
theorem appendixDerivativeWord_scaled (D : I → E →ₗ[ℝ] E) (r : I → ℝ) (w : List I) (u : E) :
    appendixDerivativeWord (fun i => r i • D i) w u = (w.map r).prod • appendixDerivativeWord D w u := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [appendixDerivativeWord_cons, LinearMap.smul_apply, ih, map_smul, List.map_cons,
      List.prod_cons, mul_smul]
    simp only [smul_smul, mul_comm]

/-- Commuting coordinate derivatives can be put into sorted word order: if the maps `Dᵢ`
commute with each other, the derivatives along two words that are permutations of each other
coincide. So a derivative depends only on the multi-index of its word. -/
theorem appendixDerivativeWord_perm (D : I → E →ₗ[ℝ] E)
    (hc : ∀ i j u, D i (D j u) = D j (D i u))
    {w w' : List I} (h : w.Perm w') (u : E) :
    appendixDerivativeWord D w u = appendixDerivativeWord D w' u := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [appendixDerivativeWord_cons, ih]
  | swap i j w => simp only [appendixDerivativeWord_cons, hc j i]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The exact finite norm consists of one word for each mixed multi-index.
The zeroth-order seminorm can be the weighted sup norm or the Hölder norm.
`appendixFiniteDerivativeNorm p D n u` is the sum, over the sorted words `w` of length at most
`n`, of `p (D^w u)`. With weighted derivative maps it is the norm `‖u‖_[n]` of (D.1). -/
noncomputable def appendixFiniteDerivativeNorm [Fintype I] [LinearOrder I]
    (p : Seminorm ℝ E) (D : I → E →ₗ[ℝ] E) (n : ℕ) (u : E) : ℝ :=
  ∑ w ∈ hierarchyAdmissibleWords I n, p (appendixDerivativeWord D w u)

/-- The weighted word norm is the corresponding sum of unweighted jets
multiplied by their coordinate weights, as in (D.1): for weights `rᵢ ≥ 0`, the norm of order `n`
for the maps `rᵢ Dᵢ` is the sum over the sorted words `w` of length at most `n` of the product
of the weights of the letters of `w` times `p (D^w u)`. With the weight `ℓ` on the three label
letters and `h` on the phase letter the products are the factors `ℓ^m h^j` of the paper. -/
theorem appendixFiniteDerivativeNorm_scaled [Fintype I] [LinearOrder I]
    (p : Seminorm ℝ E) (D : I → E →ₗ[ℝ] E) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (n : ℕ) (u : E) :
    appendixFiniteDerivativeNorm p (fun i => r i • D i) n u =
      ∑ w ∈ hierarchyAdmissibleWords I n, (w.map r).prod * p (appendixDerivativeWord D w u) := by
  have h (l : List I) : 0 ≤ (l.map r).prod := by
    induction l with
    | nil => simp
    | cons i l ih => exact mul_nonneg (hr i) ih
  unfold appendixFiniteDerivativeNorm
  apply Finset.sum_congr rfl
  intro w _
  rw [appendixDerivativeWord_scaled, map_smul_eq_mul, Real.norm_of_nonneg (h w)]

private theorem nonneg_appendixFiniteDerivativeNorm [Fintype I] [LinearOrder I]
    (p : Seminorm ℝ E) (D : I → E →ₗ[ℝ] E) (n : ℕ) (u : E) :
    0 ≤ appendixFiniteDerivativeNorm p D n u :=
  Finset.sum_nonneg fun _ _ => apply_nonneg p _

private theorem seminorm_word_le_appendixFiniteDerivativeNorm [Fintype I] [LinearOrder I]
    (p : Seminorm ℝ E) (D : I → E →ₗ[ℝ] E) (hc : ∀ i j u, D i (D j u) = D j (D i u))
    (n : ℕ) (u : E) (w : List I) (hw : w.length ≤ n) :
    p (appendixDerivativeWord D w u) ≤ appendixFiniteDerivativeNorm p D n u := by
  let z := w.mergeSort (fun i j => decide (i ≤ j))
  have hperm : z.Perm w := List.mergeSort_perm _ _
  have hmem : z ∈ hierarchyAdmissibleWords I n :=
    mem_hierarchyAdmissibleWords.mpr
      ⟨hperm.length_eq.trans_le hw, List.pairwise_mergeSort' _ _⟩
  rw [← appendixDerivativeWord_perm D hc hperm u]
  exact Finset.single_le_sum (f := fun w => p (appendixDerivativeWord D w u))
    (fun _ _ => apply_nonneg p _) hmem

/-- The coefficient size at one order sums its distinct coordinate
derivatives of that order. The derivative maps carry the scale factors.
`appendixExactOrderDerivativeNorm p D m u` is the sum of `p (D^w u)` over the sorted words `w` of
length exactly `m`; with weighted maps it is the quantity `ℓ^m |c|_m` of condition (D.7). -/
noncomputable def appendixExactOrderDerivativeNorm [Fintype I] [LinearOrder I]
    (p : Seminorm ℝ E) (D : I → E →ₗ[ℝ] E) (m : ℕ) (u : E) : ℝ :=
  ∑ w ∈ (hierarchyAdmissibleWords I m).filter (fun w => w.length = m), p (appendixDerivativeWord D w u)

/-- For commuting derivative maps, the seminorm of the derivative along any word is at most
the sum over the sorted words of the same length, because the word and its sorted form give
the same derivative. -/
theorem seminorm_word_le_appendixExactOrderDerivativeNorm [Fintype I] [LinearOrder I]
    (p : Seminorm ℝ E) (D : I → E →ₗ[ℝ] E) (hc : ∀ i j u, D i (D j u) = D j (D i u))
    (u : E) (w : List I) :
    p (appendixDerivativeWord D w u) ≤ appendixExactOrderDerivativeNorm p D w.length u := by
  let z := w.mergeSort (fun i j => decide (i ≤ j))
  have hperm : z.Perm w := List.mergeSort_perm _ _
  have hmem : z ∈ (hierarchyAdmissibleWords I w.length).filter (fun w' => w'.length = w.length) :=
    Finset.mem_filter.mpr ⟨mem_hierarchyAdmissibleWords.mpr
      ⟨hperm.length_eq.le, List.pairwise_mergeSort' _ _⟩, hperm.length_eq⟩
  conv_lhs => rw [← appendixDerivativeWord_perm D hc hperm u]
  exact Finset.single_le_sum (f := fun w => p (appendixDerivativeWord D w u))
    (fun _ _ => apply_nonneg p _) hmem

end WordDerivatives

section DerivativeLifting

variable {I J A E F : Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

variable (DA : I → A →ₗ[ℝ] A) (DE : I → E →ₗ[ℝ] E) (DF : I → F →ₗ[ℝ] F)

private theorem appendixDerivativeWord_linear_commute (L₀ : E →ₗ[ℝ] F)
    (hComm : ∀ i v, DF i (L₀ v) = L₀ (DE i v)) (w : List I) (v : E) :
    appendixDerivativeWord DF w (L₀ v) = L₀ (appendixDerivativeWord DE w v) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [appendixDerivativeWord_cons, ih, hComm]

/-- Differentiate the coefficient action. All Leibniz terms apart from
the original coefficient action have a positive coefficient order. Let `B` be a bilinear map
that satisfies the Leibniz rule `D_F(B(a, v)) = B(D_A a, v) + B(a, D_E v)` for each letter. Then
the derivative of `B(a, v)` along a word `w` is `B(a, D^w v)` plus the sum, over the splittings
of `w` into a nonempty word `p₁` and the complementary word `p₂`, of `B(D^{p₁} a, D^{p₂} v)`. -/
theorem appendixDerivativeWord_coefficientAction (B : A →ₗ[ℝ] E →ₗ[ℝ] F)
    (hProduct : ∀ i a v, DF i (B a v) = B (DA i a) v + B a (DE i v))
    (w : List I) (a : A) (v : E) :
    appendixDerivativeWord DF w (B a v) =
      B a (appendixDerivativeWord DE w v) +
        ((endpointMixedCorrectionPairs w).map fun p =>
          B (appendixDerivativeWord DA p.1 a) (appendixDerivativeWord DE p.2 v)).sum := by
  induction w with
  | nil => simp [endpointMixedCorrectionPairs]
  | cons i w ih =>
    simp only [appendixDerivativeWord_cons, ih, map_add, hProduct]
    rw [endpointMixedCorrectionPairs_sum_cons]
    let corr (p : List I × List I) :=
      B (appendixDerivativeWord DA p.1 a) (appendixDerivativeWord DE p.2 v)
    have hMap : DF i ((endpointMixedCorrectionPairs w).map corr).sum =
        ((endpointMixedCorrectionPairs w).map fun p => corr (i :: p.1, p.2) + corr (p.1, i :: p.2)).sum := by
      rw [map_list_sum, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      exact hProduct i _ _
    rw [hMap]
    simp only [appendixDerivativeWord_cons, appendixDerivativeWord_nil, corr]
    abel

omit [Module ℝ F] in
private theorem appendix_sum_list_sum [Fintype J] (l : List (List I × List I))
    (f : J → List I × List I → F) :
    (∑ j, (l.map (f j)).sum) = (l.map fun p => ∑ j, f j p).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The differentiated equation underlying Lemma D.3. Coefficient
actions already include the operators applied after multiplication. Let `L₀` commute with the
derivative maps and let each `Bⱼ` satisfy the Leibniz rule. If `L₀v + Σⱼ Bⱼ(cⱼ, v) = f`, then for
every word `w` the derivative `D^w v` satisfies
`L₀(D^w v) + Σⱼ Bⱼ(cⱼ, D^w v) = D^w f - Σ Σⱼ Bⱼ(D^{p₁} cⱼ, D^{p₂} v)`, the outer sum over the
splittings `(p₁, p₂)` of `w` with `p₁` not empty. So `D^w v` solves the same equation, and the
new terms on the right contain only derivatives of `v` along shorter words. This is the
displayed identity of the proof of Lemma D.3. It follows from
`appendixDerivativeWord_coefficientAction`. -/
theorem appendixDerivativeWord_equation [Fintype J]
    (L₀ : E →ₗ[ℝ] F) (B : J → A →ₗ[ℝ] E →ₗ[ℝ] F) (c : J → A) {v : E} {f : F}
    (hComm : ∀ i u, DF i (L₀ u) = L₀ (DE i u))
    (hProduct : ∀ j i a u, DF i (B j a u) = B j (DA i a) u + B j a (DE i u))
    (hEq : L₀ v + ∑ j, B j (c j) v = f) (w : List I) :
    L₀ (appendixDerivativeWord DE w v) + ∑ j, B j (c j) (appendixDerivativeWord DE w v) =
      appendixDerivativeWord DF w f - ((endpointMixedCorrectionPairs w).map fun p =>
        ∑ j, B j (appendixDerivativeWord DA p.1 (c j)) (appendixDerivativeWord DE p.2 v)).sum := by
  apply eq_sub_of_add_eq
  rw [← appendix_sum_list_sum, add_assoc, ← Finset.sum_add_distrib]
  simp_rw [← appendixDerivativeWord_coefficientAction DA DE DF _ (hProduct _)]
  rw [← appendixDerivativeWord_linear_commute DE DF L₀ hComm w v,
    ← map_sum, ← map_add, hEq]

private theorem seminorm_listSum_le (p : Seminorm ℝ F) {α : Type*} (l : List α) (g : α → F) :
    p (l.map g).sum ≤ (l.map fun x => p (g x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

variable [Fintype I] [LinearOrder I] [Fintype J]

/-- The slow-coefficient bound for the whole order implies the bound for
each word required in the derivative recursion: if the derivative maps of the coefficients
commute and `low · Σⱼ bⱼ ‖cⱼ‖ ≤ S`, where `‖cⱼ‖` is the sum over the sorted words of the length of
`w` (`appendixExactOrderDerivativeNorm`), then `low · Σⱼ bⱼ p_A(D^w cⱼ) ≤ S`. So condition
(D.7), which the paper states with `ℓ^m |c_ν|_m`, gives the hypothesis of
`paperLemmaD3_lifting` for every word. -/
theorem appendixSlowCoefficient_word_le (pA : Seminorm ℝ A)
    (hComm : ∀ i j a, DA i (DA j a) = DA j (DA i a))
    (c : J → A) (b : J → ℝ) (hb : ∀ j, 0 ≤ b j)
    {low S : ℝ} (hLow : 0 ≤ low) (w : List I)
    (hSlow : low * (∑ j, b j * appendixExactOrderDerivativeNorm pA DA w.length (c j)) ≤ S) :
    low * (∑ j, b j * pA (appendixDerivativeWord DA w (c j))) ≤ S := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hLow).trans hSlow
  exact mul_le_mul_of_nonneg_left (seminorm_word_le_appendixExactOrderDerivativeNorm pA DA hComm (c j) w)
    (hb j)

/-- Lemma D.3. The solution space can impose the invariant linear
constraints, and the forcing space can combine the quotient equation
with differentiated data. The derivative maps include the label and
phase weights. For a phase-independent coefficient the positive-order
phase words vanish, so the slow-coefficient hypothesis asks only for
the weighted label derivatives.

Let `A`, `E`, `F` be real vector spaces of coefficients, solutions and forcings, with
seminorms `p_A`, `p_E`, `p_F` and with derivative maps indexed by a finite ordered set of
letters. Let `L₀ : E → F` commute with the derivatives, let the bilinear maps `Bⱼ`, for `j` in a
finite set, satisfy the Leibniz rule and `p_F(Bⱼ(a, u)) ≤ bⱼ p_A(a) p_E(u)`, and let the derivative
maps of `F` commute. Assume the estimate of order zero,
`p_E(u) ≤ low · p_F(L₀u + Σⱼ Bⱼ(cⱼ, u))` for all `u`, and condition (D.7),
`low · Σⱼ bⱼ p_A(D^w cⱼ) ≤ slow(|w|)` for every word `w` with `1 ≤ |w| ≤ n`. Then every solution of
`L₀v + Σⱼ Bⱼ(cⱼ, v) = f` satisfies `‖v‖_n ≤ N G^n · low · ‖f‖_n`, where `‖·‖_n` is
`appendixFiniteDerivativeNorm`, `N` is the number of sorted words of length at most `n` and
`G = 1 + 2^n Σ_{i ≤ n} slow(i)`. The constant of order zero enters once.

In the paper `low` is the constant of the estimate of order zero, the `Bⱼ(cⱼ, ·)` are the
operators `T_ν(c_ν ·)`, and the conclusion is `‖v‖_[n],γ ≤ C_n C_low ‖f‖_[n],γ`. The proof
applies the estimate of order zero to the differentiated equation
(`appendixDerivativeWord_equation`) and closes the resulting recurrence over words with
`meanDerivativeLifting`. -/
theorem paperLemmaD3_lifting (n : ℕ)
    (pA : Seminorm ℝ A) (pE : Seminorm ℝ E) (pF : Seminorm ℝ F)
    (L₀ : E →ₗ[ℝ] F) (B : J → A →ₗ[ℝ] E →ₗ[ℝ] F) (c : J → A)
    (hComm : ∀ i u, DF i (L₀ u) = L₀ (DE i u))
    (hProduct : ∀ j i a u, DF i (B j a u) = B j (DA i a) u + B j a (DE i u))
    (hForcingCommutes : ∀ i j g, DF i (DF j g) = DF j (DF i g))
    (b : J → ℝ) (hB : ∀ j a u, pF (B j a u) ≤ b j * pA a * pE u)
    {low : ℝ} (hLow : 0 ≤ low)
    (hInverse : ∀ u, pE u ≤ low * pF (L₀ u + ∑ j, B j (c j) u))
    (slow : ℕ → ℝ) (hSlow : ∀ m, 0 ≤ slow m)
    (hCoefficient : ∀ w : List I, 1 ≤ w.length → w.length ≤ n →
      low * (∑ j, b j * pA (appendixDerivativeWord DA w (c j))) ≤ slow w.length)
    {v : E} {f : F} (hEq : L₀ v + ∑ j, B j (c j) v = f) :
    let C := ∑ i ∈ Finset.range (n + 1), slow i
    let G := 1 + (2 : ℝ) ^ n * C
    appendixFiniteDerivativeNorm pE DE n v ≤
      ((hierarchyAdmissibleWords I n).card * G ^ n) * low * appendixFiniteDerivativeNorm pF DF n f := by
  let C := ∑ i ∈ Finset.range (n + 1), slow i
  let G := 1 + (2 : ℝ) ^ n * C
  let M := appendixFiniteDerivativeNorm pF DF n f
  let V := fun w => pE (appendixDerivativeWord DE w v)
  let Fsize := fun w => pF (appendixDerivativeWord DF w f)
  let Bsize := fun w => ∑ j, b j * pA (appendixDerivativeWord DA w (c j))
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hSlow i
  have hG : 1 ≤ G := le_add_of_nonneg_right (mul_nonneg (by positivity) hC)
  have hM : 0 ≤ M := nonneg_appendixFiniteDerivativeNorm pF DF n f
  -- the recurrence: the estimate of order zero applied to the differentiated equation
  have hRec (w : List I) :
      V w ≤ low * (Fsize w + ((endpointMixedCorrectionPairs w).map
        fun p => Bsize p.1 * V p.2).sum) := by
    let correction (p : List I × List I) :=
      ∑ j, B j (appendixDerivativeWord DA p.1 (c j)) (appendixDerivativeWord DE p.2 v)
    have hTerm (p : List I × List I) : pF (correction p) ≤ Bsize p.1 * V p.2 := by
      apply (Finset.map_sum_le_sum pF Finset.univ _).trans
      unfold Bsize V
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hB j _ _
    have hNorm :
        pF ((endpointMixedCorrectionPairs w).map correction).sum ≤
          ((endpointMixedCorrectionPairs w).map fun p => Bsize p.1 * V p.2).sum :=
      (seminorm_listSum_le pF _ correction).trans
        (List.sum_le_sum fun p _ => hTerm p)
    apply (hInverse (appendixDerivativeWord DE w v)).trans
    rw [appendixDerivativeWord_equation DA DE DF L₀ B c hComm hProduct hEq w]
    apply mul_le_mul_of_nonneg_left _ hLow
    exact (map_sub_le_add pF _ _).trans (add_le_add le_rfl hNorm)
  -- the induction on the length of the word, with the weights already in the derivative maps
  have hWord (w : List I) (hw : w.length ≤ n) :
      V w ≤ low * M * G ^ w.length := by
    have h := meanDerivativeLifting n V Fsize Bsize (ℓ := 1) (A := low) (C := C) (M := M)
      zero_le_one hLow hM hC (fun _ => apply_nonneg pE _)
      (fun s hs => by
        simpa only [one_pow, one_mul] using
          seminorm_word_le_appendixFiniteDerivativeNorm pF DF hForcingCommutes n f s hs)
      (fun s hs hs' => by
        simpa only [one_pow, one_mul] using (hCoefficient s hs hs').trans
          (Finset.single_le_sum (f := slow) (fun i _ => hSlow i)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hs'))))
      (fun s _ => hRec s) w hw
    simpa only [one_pow, one_mul, G] using h
  -- sum the bounds over the sorted words of length at most `n`
  change (∑ w ∈ hierarchyAdmissibleWords I n, V w) ≤
    ((hierarchyAdmissibleWords I n).card * G ^ n) * low * M
  calc
    _ ≤ ∑ _ ∈ hierarchyAdmissibleWords I n, low * M * G ^ n := by
      apply Finset.sum_le_sum
      intro w hw
      have hlen := (mem_hierarchyAdmissibleWords.mp hw).1
      exact (hWord w hlen).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hG hlen) (mul_nonneg hLow hM))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end DerivativeLifting

end TorusEuler
