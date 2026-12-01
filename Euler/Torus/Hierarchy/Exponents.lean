/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyExponents.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# The exponents of the levels and the sorting of the quadratic terms

Level `p` of the expansion has the exponent `-5/4 - 2(p-1)/3` of the frequency for its oscillation
(`TorusEuler.hierarchyOscExponent`), one less for its divergence correction, and `-5/2 - 2(p-2)/3`
for its mean. `TorusEuler.hierarchy_absorb_parent_loss` shows `loss · freq^{e - spare} ≤ freq^e` for
`spare ≥ 1/12`, if `freq ≥ 1` and `loss · freq^{-1/12} ≤ 1`.
`TorusEuler.hierarchy_advection_filtration` sorts the pairs of a quadratic term into the levels
`2 ≤ p ≤ P` and the tail. `Euler.Torus.Hierarchy.LevelBounds` uses the exponents and
`Euler.Torus.Hierarchy.Cancellation` the sorting.

## Motivation

Which power of the frequency does each level of the expansion carry, and why does a gain of
`λ^{-2/3}` per level leave room to absorb the powers of the parent bound? This module holds the
arithmetic of Theorem 5.6 of the paper (Section 5.5): the exponents in the bounds (5.34) to
(5.36) (`cc:uf:hier:eq:Vbound` through `cc:uf:hier:eq:Cbound`), the exponent of the induction
claim (5.40) (`cc:uf:hier:eq:induction`), and a finite-sum model of the partition of the
quadratic terms into levels and tail in Proposition 5.4 (`cc:uf:hier:prop:identity`). The
induction over the levels and the residual identity both rest on it, and through them the
residual estimate of each step of the construction of Theorem 1.1.

## The idea

Up to powers of the parent bound, the oscillation of level `p` has size
`λ^{-5/4 - 2(p-1)/3}`, its divergence correction is smaller by the factor `λ^{-1}`, and the mean
of level `p ≥ 2` has size `λ^{-5/2 - 2(p-2)/3}`. In the induction the mean is carried with an
exponent that is larger by `1/12`, which is the oscillatory exponent minus `1/2`: that bound
contains no power of the parent bound.

The exponents of the terms of a source are sums. A label advection of the levels `i` and `j` has
the exponent of level `i + j` minus `7/12`. An advection of the phase costs `λ^{3/2}`: a
correction of level `i - 1` acting on level `j` gives the exponent of level `i + j - 1` minus
`1/12`, a mean of level `i` gives it minus `1/4`, and the linear term of a correction gives it
minus `1/3`. Every term has a spare power of at least `λ^{-1/12}`, so a factor `loss` with
`loss · λ^{-1/12} ≤ 1` is absorbed in each term.

The pairs `(i, j)` of a quadratic term are sorted by the level `i + j - shift`, with `shift = 0`
for the label advection and `shift = 1` for the advection of the phase. The levels `2 ≤ p ≤ P`
are the ones that the equations of the expansion cancel; the pairs of a level above `P` are the
tail.

## Main results

* **definition** `TorusEuler.hierarchyOscExponent`: `-5/4 - 2(p-1)/3`, the exponent of the
  oscillation and of the transverse source of level `p` in (5.34).
* **definition** `TorusEuler.hierarchyMeanExponent`: `-5/2 - 2(p-2)/3`, the exponent of the mean
  and of its source in (5.35).
* **definition** `TorusEuler.hierarchyCompletionExponent`: the oscillatory exponent minus one,
  the exponent of the divergence correction in (5.36).
* **definition** `TorusEuler.hierarchyInductiveMeanExponent`: the oscillatory exponent minus
  `1/2`, the exponent of the mean in the induction claim (5.40).
* **lemma** `TorusEuler.hierarchy_fast_completion_exponent`: for `i ≥ 1` and `i + j = p + 1`,
  `3/2` plus the exponent of the correction of level `i - 1` plus the oscillatory exponent of
  level `j` is the oscillatory exponent of level `p` minus `1/12`.
* **lemma** `TorusEuler.hierarchy_absorb_parent_loss`: if `freq ≥ 1`, `loss ≥ 0`,
  `loss · freq^{-1/12} ≤ 1` and `spare ≥ 1/12`, then `loss · freq^{e - spare} ≤ freq^e`.
* **lemma** `TorusEuler.hierarchy_advection_filtration`: a sum over the pairs
  `TorusEuler.hierarchyAdvectionPairs` is the sum over the levels `2 ≤ p ≤ P` of the sums over the
  pairs of level `p`, plus the sum over the tail `TorusEuler.hierarchyTailPairs`.
* **lemma** `TorusEuler.norm_hierarchy_tail_model`: in a seminormed group, with `freq ≥ 1` and
  `loss · freq^{-1/12} ≤ 1`: if a linear term and three families of terms indexed by the tail
  pairs are each at most `A · loss` times `freq` to the exponent of their kind, then their sum is
  at most `A (1 + n₀ + 2 n₁) freq^{-5/4 - 2P/3}`, with `n₀` and `n₁` the numbers of tail pairs for
  `shift = 0` and `shift = 1`.

## Relations

This module uses Mathlib only. `Euler.Torus.Hierarchy.Cancellation` uses the pairs, the tail
and `hierarchy_advection_filtration` for the residual identity. `Euler.Torus.Hierarchy.LevelBounds`
uses the exponents, the identities between them (`TorusEuler.hierarchy_label_product_exponent`,
`TorusEuler.hierarchy_mean_product_exponent`, `TorusEuler.hierarchy_fast_mean_exponent`,
`TorusEuler.hierarchy_completion_previous`) and the two absorption lemmas for the induction
over the levels. `Euler.Torus.Hierarchy.DepthAssembly` applies `norm_hierarchy_tail_model` to the
remainder. `TorusEuler.hierarchy_label_inputs_previous` and
`TorusEuler.hierarchy_phase_inputs_previous` say that a source uses lower levels only, with the
one exception of the new mean acting on the leading wave; the recursion of
`Euler.Torus.Hierarchy.FiniteHierarchyConstruction` relies on them.

## What stays open

This is arithmetic of exponents and of finite sums. No profile and no norm of a profile occurs:
the bounds of the terms are hypotheses of `norm_hierarchy_tail_model`. The condition
`loss · freq^{-1/12} ≤ 1` is the smallness hypothesis `D^C λ^{-1/12} ≤ 1` of Theorem 5.6, taken
as given.
-/

@[expose] public section

namespace TorusEuler

/-- Exponent for the oscillation and transverse source at level `p`.

It is `-5/4 - 2(p-1)/3`: the bound (5.34) of Theorem 5.6 is `λ^{-5/4} λ^{-2(p-1)/3}`, up to a
constant and a power of the parent bound. Level one is the wave, of size `λ^{-5/4}`, and each
level gains `λ^{-2/3}`. -/
noncomputable def hierarchyOscExponent (p : ℕ) : ℝ := -5 / 4 - 2 * ((p : ℝ) - 1) / 3

/-- Exponent for the mean and its source at level `p ≥ 2`.

It is `-5/2 - 2(p-2)/3`: the bound (5.35) of Theorem 5.6 is `λ^{-5/2} λ^{-2(p-2)/3}`. The first
mean has the size of the square of the wave. -/
noncomputable def hierarchyMeanExponent (p : ℕ) : ℝ := -5 / 2 - 2 * ((p : ℝ) - 2) / 3

/-- Exponent for the divergence correction to a level-`p` oscillation.

It is the oscillatory exponent minus one, `-9/4 - 2(p-1)/3`, as in the bound (5.36): the
potential of the correction carries the factor `|κ|⁻¹`, of size `λ^{-1}`. -/
noncomputable def hierarchyCompletionExponent (p : ℕ) : ℝ := hierarchyOscExponent p - 1

/-- Mean exponent used in the induction without a parent-scale factor.

It is the oscillatory exponent minus `1/2`, which is the mean exponent plus `1/12`
(`hierarchy_mean_inductive_shift`). In the induction claim (5.40) the mean is bounded by
`λ^{-1/2}` times the bound of the transverse source, with no power of the parent bound; this is
the bound that the next levels use. -/
noncomputable def hierarchyInductiveMeanExponent (p : ℕ) : ℝ := hierarchyOscExponent p - 1 / 2

/-- The oscillatory exponent decreases with the level. -/
theorem hierarchyOscExponent_antitone : Antitone hierarchyOscExponent := by
  intro i j hij
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold hierarchyOscExponent
  linarith

/-- For `p ≥ 1`, the exponent of the correction of level `p - 1` is the oscillatory exponent of
level `p` minus `1/3`. This is why the correction `C_{p-1}` is grouped with `V_p`. -/
theorem hierarchy_completion_previous {p : ℕ} (hp : 1 ≤ p) :
    hierarchyCompletionExponent (p - 1) = hierarchyOscExponent p - 1 / 3 := by
  unfold hierarchyCompletionExponent hierarchyOscExponent
  rw [Nat.cast_sub hp]
  norm_num
  ring

/-- The mean exponent plus `1/12` is the mean exponent of the induction. -/
theorem hierarchy_mean_inductive_shift (p : ℕ) :
    hierarchyMeanExponent p + 1 / 12 = hierarchyInductiveMeanExponent p := by
  unfold hierarchyMeanExponent hierarchyInductiveMeanExponent hierarchyOscExponent
  ring

/-- The sum of the oscillatory exponents of the levels `i` and `j` is the mean exponent of level
`i + j`, and also the oscillatory exponent of level `i + j` minus `7/12`. These are the exponents
of a label advection `(Z_i·d)Z_j` in the mean source and in the transverse source. -/
theorem hierarchy_label_product_exponent (i j : ℕ) :
    hierarchyOscExponent i + hierarchyOscExponent j =
      hierarchyMeanExponent (i + j) ∧
    hierarchyOscExponent i + hierarchyOscExponent j =
      hierarchyOscExponent (i + j) - 7 / 12 := by
  unfold hierarchyMeanExponent hierarchyOscExponent
  push_cast
  constructor <;> ring

/-- The sum of the mean exponents of the induction of the levels `i` and `j` is the mean
exponent of level `i + j` minus one. This is the exponent of a product `(B_i·d)B_j` of two means,
which is smaller than the other terms of the mean source. -/
theorem hierarchy_mean_product_exponent (i j : ℕ) :
    hierarchyInductiveMeanExponent i + hierarchyInductiveMeanExponent j =
      hierarchyMeanExponent (i + j) - 1 := by
  unfold hierarchyInductiveMeanExponent hierarchyMeanExponent hierarchyOscExponent
  push_cast
  ring

/-- The phase derivative of the correction has the smallest spare exponent.

Statement: for `i ≥ 1` and `i + j = p + 1`, the number `3/2` plus the exponent of the correction
of level `i - 1` plus the oscillatory exponent of level `j` equals the oscillatory exponent of
level `p` minus `1/12`. This is the term `(C_{i-1}·κ) ∂ₛY_j` of the source of level `p`: the
advection of the phase costs `λ^{3/2}`, and what is left over the gain `λ^{-2/3}` per level is
`λ^{-1/12}`. This margin fixes the smallness condition `D^C λ^{-1/12} ≤ 1` of Theorem 5.6. The
proof is arithmetic. -/
theorem hierarchy_fast_completion_exponent {i j p : ℕ} (hi : 1 ≤ i) (hij : i + j = p + 1) :
    3 / 2 + hierarchyCompletionExponent (i - 1) + hierarchyOscExponent j =
      hierarchyOscExponent p - 1 / 12 := by
  have h : (i : ℝ) + j = p + 1 := by exact_mod_cast hij
  unfold hierarchyCompletionExponent hierarchyOscExponent
  rw [Nat.cast_sub hi]
  norm_num
  linarith

/-- The term (B_i) in the supplemental transverse source may have the
same level as the source when (j=1). -/
theorem hierarchy_fast_mean_exponent {i j p : ℕ} (hij : i + j = p + 1) :
    3 / 2 + hierarchyInductiveMeanExponent i + hierarchyOscExponent j =
      hierarchyOscExponent p - 1 / 4 := by
  have h : (i : ℝ) + j = p + 1 := by exact_mod_cast hij
  unfold hierarchyInductiveMeanExponent hierarchyOscExponent
  linarith

/-- Absorb the bounded number of parent-scale factors in each term.
Here `loss` stands for the factor `D^C` in the induction hypothesis.

Statement: if `freq ≥ 1`, `loss ≥ 0`, `loss · freq^{-1/12} ≤ 1` and `spare ≥ 1/12`, then
`loss · freq^{exponent - spare} ≤ freq^{exponent}`. The induction over the levels and the bound
for the remainder apply it to every term of a source, each of which has a spare power of at
least `1/12`. The proof lowers the spare power to `1/12` and uses the hypothesis. -/
theorem hierarchy_absorb_parent_loss {freq loss exponent spare : ℝ}
    (hfreq : 1 ≤ freq) (hloss : 0 ≤ loss)
    (hsmall : loss * freq ^ (-1 / 12 : ℝ) ≤ 1) (hspare : 1 / 12 ≤ spare) :
    loss * freq ^ (exponent - spare) ≤ freq ^ exponent := by
  have hf : 0 < freq := zero_lt_one.trans_le hfreq
  calc
    _ ≤ loss * freq ^ (exponent - 1 / 12) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hfreq (by linarith)) hloss
    _ = (loss * freq ^ (-1 / 12 : ℝ)) * freq ^ exponent := by
      rw [show exponent - 1 / 12 = (-1 / 12 : ℝ) + exponent by ring, Real.rpow_add hf]
      ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hf.le _)

/-- A nonnegative coefficient times a power of a scale `D ≥ 1` increases with the
coefficient and with the exponent. -/
theorem ordered_power {D A B : ℝ} {q r : ℕ}
    (hD : 1 ≤ D) (hA : 0 ≤ A) (hAB : A ≤ B) (hqr : q ≤ r) :
    A * D ^ q ≤ B * D ^ r :=
  mul_le_mul hAB (pow_le_pow_right₀ hD hqr) (pow_nonneg (zero_le_one.trans hD) _) (hA.trans hAB)

/-- The positive index pairs at depth `P`. Phase advection uses `shift=1`
and omits the zero first inputs `C₀` and `B₁`. Label advection uses
`shift=0`. -/
def hierarchyAdvectionPairs (P shift : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (shift + 1) (P + 1)).product (Finset.Icc 1 (P + 1))

/-- A quadratic interaction loses one level when it differentiates the
phase and loses zero levels when it differentiates the labels. -/
def hierarchyAdvectionLevel (shift : ℕ) (ij : ℕ × ℕ) : ℕ := ij.1 + ij.2 - shift

/-- Every pair of `hierarchyAdvectionPairs P shift` has level at least two. -/
theorem hierarchyAdvectionLevel_at_least_two {P shift : ℕ} {ij : ℕ × ℕ}
    (hij : ij ∈ hierarchyAdvectionPairs P shift) :
    2 ≤ hierarchyAdvectionLevel shift ij := by
  have hi := (Finset.mem_product (s := Finset.Icc (shift + 1) (P + 1))
    (t := Finset.Icc 1 (P + 1))).1 hij
  rw [Finset.mem_Icc, Finset.mem_Icc] at hi
  unfold hierarchyAdvectionLevel
  omega

/-- Interactions strictly above the retained hierarchy depth. -/
def hierarchyTailPairs (P shift : ℕ) : Finset (ℕ × ℕ) :=
  (hierarchyAdvectionPairs P shift).filter fun ij => P + shift < ij.1 + ij.2

/-- The diagonal filtration of the two quadratic sums in
`cc:uf:hier:eq:tail`. The tail condition becomes `i+j ≥ P+1` for label
advection and `i+j ≥ P+2` for phase advection.

Statement: for a function `a` on pairs with values in a commutative monoid, the sum of `a` over
`hierarchyAdvectionPairs P shift` equals the sum over the levels `2 ≤ p ≤ P` of the sums over the
pairs of level `p`, plus the sum over `hierarchyTailPairs P shift`. The residual identity of
Proposition 5.4 uses it to split `(W·d̃)W` into the terms that the levels cancel and the terms of
the remainder (5.30). The proof groups the pairs by their level, which is at least two. -/
theorem hierarchy_advection_filtration {E : Type*} [AddCommMonoid E]
    (P shift : ℕ) (a : ℕ × ℕ → E) :
    (∑ ij ∈ hierarchyAdvectionPairs P shift, a ij) =
      (∑ p ∈ Finset.Icc 2 P,
        ∑ ij ∈ hierarchyAdvectionPairs P shift with hierarchyAdvectionLevel shift ij = p, a ij) +
      ∑ ij ∈ hierarchyTailPairs P shift, a ij := by
  let s := hierarchyAdvectionPairs P shift
  let g := hierarchyAdvectionLevel shift
  rw [Finset.sum_fiberwise_eq_sum_filter s _ g a]
  have hprefix : s.filter (fun ij => g ij ∈ Finset.Icc 2 P) =
      s.filter (fun ij => g ij ≤ P) := by
    ext ij
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hm, _, hp⟩
      exact ⟨hm, hp⟩
    · rintro ⟨hm, hp⟩
      exact ⟨hm, hierarchyAdvectionLevel_at_least_two hm, hp⟩
  rw [hprefix]
  have htail : s.filter (fun ij => P + shift < ij.1 + ij.2) =
      s.filter (fun ij => ¬ g ij ≤ P) := by
    ext ij
    simp only [Finset.mem_filter, g, hierarchyAdvectionLevel]
    constructor <;> rintro ⟨hm, hp⟩ <;> exact ⟨hm, by omega⟩
  rw [hierarchyTailPairs, htail]
  exact (Finset.sum_filter_add_sum_filter_not s _ a).symm

/-- Label advection only uses previous levels. -/
theorem hierarchy_label_inputs_previous {i j p : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : i + j = p) : i < p ∧ j < p := by
  omega

/-- Fast advection by a completion uses previous levels. Fast advection
by a mean reaches the current level only when it acts on the leading wave. -/
theorem hierarchy_phase_inputs_previous {i j p : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hij : i + j = p + 1) :
    i - 1 < p ∧ j < p ∧ i ≤ p ∧ (i = p ↔ j = 1) := by
  omega

/-- The mean solve returns to the parent-factor-free bound used in the
next transverse source. -/
theorem hierarchy_absorb_mean_parent_loss {freq loss : ℝ}
    (hfreq : 1 ≤ freq) (hloss : 0 ≤ loss)
    (hsmall : loss * freq ^ (-1 / 12 : ℝ) ≤ 1) (p : ℕ) :
    loss * freq ^ hierarchyMeanExponent p ≤ freq ^ hierarchyInductiveMeanExponent p := by
  have h := hierarchy_absorb_parent_loss hfreq hloss hsmall
    (exponent := hierarchyInductiveMeanExponent p) (spare := 1 / 12) le_rfl
  rw [← hierarchy_mean_inductive_shift, add_sub_cancel_right] at h
  simpa only [hierarchy_mean_inductive_shift] using h

private theorem hierarchy_tail_pair_bounds {P shift : ℕ} {ij : ℕ × ℕ}
    (hij : ij ∈ hierarchyTailPairs P shift) :
    shift + 1 ≤ ij.1 ∧ P + 1 ≤ hierarchyAdvectionLevel shift ij ∧
      ij.1 + ij.2 = hierarchyAdvectionLevel shift ij + shift := by
  have h := Finset.mem_filter.mp hij
  have hm := (Finset.mem_product (s := Finset.Icc (shift + 1) (P + 1))
    (t := Finset.Icc 1 (P + 1))).1 h.1
  have hi := (Finset.mem_Icc.mp hm.1).1
  have ht := h.2
  unfold hierarchyAdvectionLevel
  omega

/-- Given the termwise norm bounds from label and phase advection and the
linear bound, the finite sum has the remainder exponent in
`cc:uf:hier:eq:tail-est`. The constants count the terms of each type.

Statement: in a seminormed group let `freq ≥ 1`, `loss, A ≥ 0` and `loss · freq^{-1/12} ≤ 1`. Let
`linear` have norm at most `A loss freq^{-9/4 - 2(P-1)/3}`; for each tail pair with `shift = 0` let
`slow` have norm at most `A loss` times `freq` to the sum of the two oscillatory exponents; and
for each tail pair with `shift = 1` let `fastCompletion` and `fastMean` have norms at most
`A loss freq^{3/2}` times `freq` to the sum of the exponents of the correction of level `i - 1`,
respectively of the mean of level `i`, and of the oscillation of level `j`. Then the sum of all
these terms has norm at most `A (1 + n₀ + 2 n₁) freq^{-5/4 - 2P/3}`.

This is the arithmetic of the bound (5.38) for the remainder; `hierarchySeminorm_remainder_le`
applies it to the actual remainder. The proof bounds each term by `A freq^{-5/4 - 2P/3}`: its
exponent is that of a level `p ≥ P + 1` minus a spare power of at least `1/12`, which absorbs
`loss`, and the oscillatory exponent decreases with the level. -/
theorem norm_hierarchy_tail_model {E : Type*} [SeminormedAddCommGroup E]
    (P : ℕ) (linear : E) (slow fastCompletion fastMean : ℕ × ℕ → E)
    {freq loss A : ℝ} (hfreq : 1 ≤ freq) (hloss : 0 ≤ loss) (hA : 0 ≤ A)
    (hsmall : loss * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (hlinear : ‖linear‖ ≤ A * (loss * freq ^ hierarchyCompletionExponent P))
    (hslow : ∀ ij ∈ hierarchyTailPairs P 0, ‖slow ij‖ ≤ A *
      (loss * freq ^ (hierarchyOscExponent ij.1 + hierarchyOscExponent ij.2)))
    (hfastCompletion : ∀ ij ∈ hierarchyTailPairs P 1, ‖fastCompletion ij‖ ≤ A *
      (loss * freq ^ (3 / 2 + hierarchyCompletionExponent (ij.1 - 1) + hierarchyOscExponent ij.2)))
    (hfastMean : ∀ ij ∈ hierarchyTailPairs P 1, ‖fastMean ij‖ ≤ A *
      (loss * freq ^ (3 / 2 + hierarchyInductiveMeanExponent ij.1 + hierarchyOscExponent ij.2))) :
    ‖linear + (∑ ij ∈ hierarchyTailPairs P 0, slow ij) +
      (∑ ij ∈ hierarchyTailPairs P 1, (fastCompletion ij + fastMean ij))‖ ≤
      A * (1 + ((hierarchyTailPairs P 0).card : ℝ) + 2 * ((hierarchyTailPairs P 1).card : ℝ)) *
        freq ^ hierarchyOscExponent (P + 1) := by
  let M := A * freq ^ hierarchyOscExponent (P + 1)
  -- a term of a level `p ≥ P + 1` with a spare power of at least `1/12` is at most `M`
  have hbound {p : ℕ} {spare : ℝ} (hp : P + 1 ≤ p) (hs : 1 / 12 ≤ spare) :
      A * (loss * freq ^ (hierarchyOscExponent p - spare)) ≤ M := by
    apply mul_le_mul_of_nonneg_left _ hA
    exact (hierarchy_absorb_parent_loss hfreq hloss hsmall hs).trans
      (Real.rpow_le_rpow_of_exponent_le hfreq (hierarchyOscExponent_antitone hp))
  -- the linear term: spare power `1/3`
  have hlin : ‖linear‖ ≤ M := by
    have he : hierarchyCompletionExponent P = hierarchyOscExponent (P + 1) - 1 / 3 := by
      simpa using hierarchy_completion_previous (p := P + 1) (by omega : 1 ≤ P + 1)
    rw [he] at hlinear
    exact hlinear.trans (hbound le_rfl (by norm_num))
  -- the label advections: spare power `7/12`
  have hlabel : ‖∑ ij ∈ hierarchyTailPairs P 0, slow ij‖ ≤
      ((hierarchyTailPairs P 0).card : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ij ∈ hierarchyTailPairs P 0, M := by
        refine Finset.sum_le_sum fun ij hij => ?_
        obtain ⟨_, hp, hgrade⟩ := hierarchy_tail_pair_bounds hij
        have hterm := hslow ij hij
        rw [(hierarchy_label_product_exponent ij.1 ij.2).2, hgrade, Nat.add_zero] at hterm
        exact hterm.trans (hbound hp (by norm_num))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the phase advections: spare powers `1/12` and `1/4`
  have hphase : ‖∑ ij ∈ hierarchyTailPairs P 1, (fastCompletion ij + fastMean ij)‖ ≤
      ((hierarchyTailPairs P 1).card : ℝ) * (2 * M) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ij ∈ hierarchyTailPairs P 1, 2 * M := by
        refine Finset.sum_le_sum fun ij hij => ?_
        obtain ⟨hi, hp, hgrade⟩ := hierarchy_tail_pair_bounds hij
        have hc := hfastCompletion ij hij
        rw [hierarchy_fast_completion_exponent (by omega : 1 ≤ ij.1) hgrade] at hc
        have hb := hfastMean ij hij
        rw [hierarchy_fast_mean_exponent hgrade] at hb
        have hc' := hc.trans (hbound hp (by norm_num))
        have hb' := hb.trans (hbound hp (by norm_num))
        exact (norm_add_le _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ M + ((hierarchyTailPairs P 0).card : ℝ) * M +
        ((hierarchyTailPairs P 1).card : ℝ) * (2 * M) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hlin hlabel)) hphase)
    _ = _ := by dsimp [M]; ring

end TorusEuler
