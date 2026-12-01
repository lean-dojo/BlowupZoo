/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperAppendixDMultiIndex.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.AppendixDCoordinate

/-!
# Lemma D.2 in the notation of the paper: sums over multi-indices

## Motivation

Appendix D of the paper writes `|c|_m = Σ_{|β| = m} sup|∂^β c|`, the sum over the multi-indices
of order `m`, and states the bound (D.6), `|c|_m ≤ C_m 𝖣^{C(m+1)}`, and Lemma D.2 with this
quantity. The module `Euler.Torus.Paper.AppendixD` proves Lemma D.2 with operator norms of
derivatives. Does the lemma hold as the paper writes it? This module proves that the two
forms of (D.6) are equivalent with the same exponent, and restates the three parts of the
lemma for `|c|_m`. Proposition 5.1 uses the lemma to bound the coefficients `(DₐX)⁻¹`, `κ/λ`,
`λ²/|κ|²` and `P_κ` of the two linear problems over a parent. Neither main theorem uses this
module.

## The idea

A multi-index of order `m` in three variables is represented by the nondecreasing list of
its `m` coordinates. Derivatives of a smooth function along coordinate directions commute, so
every ordered list of `m` coordinates gives the same derivative as its sorted list. Hence the
sum over multi-indices is at most the sum over all ordered lists, and each term of the
latter is a term of the former. With the comparison between ordered lists and operator
norms this gives the equivalence, and each part of Lemma D.2 is then transported through
it. In part (c) the weighted sum `Σ_{m ≤ n} ℓ^m |c|_m` is the norm `‖c‖_[n]` of the paper.

## Main results

* **definition** `TorusEuler.appendixCoefficientMultiIndexNorm`: the quantity `|c|_m`, with one
  term for each multi-index of order `m` (`TorusEuler.appendixCoefficientOrderWords`).
* **definition** `TorusEuler.FiniteCoefficientMultiIndexPower`: the bound (D.6),
  `|c|_m ≤ C_m D^{a(m+1)}` with constants `C_m ≥ 1`, for a smooth family `c` whose coordinate
  derivatives are bounded.
* **lemma** `TorusEuler.finiteCoefficientPower_iff_multiIndex`: for `D ≥ 1`, (D.6) for operator
  norms and (D.6) for `|c|_m` are equivalent, with the same exponent `a`.
* **lemma** `TorusEuler.paperLemmaD2_mul_multiIndex`: Lemma D.2(a). For `D ≥ 1`, the product of
  two coefficients with the exponent `a` has the exponent `2a`.
* **lemma** `TorusEuler.paperLemmaD2_inverse_multiIndex`: Lemma D.2(b). For `D ≥ 1`, if `c` has
  the exponent `a`, is invertible everywhere and `|c⁻¹| ≤ D^a`, then `c⁻¹` has the exponent
  `3a`.
* **lemma** `TorusEuler.paperLemmaD2_weighted_multiIndex`: Lemma D.2(c). For `D ≥ 1`, `ℓ ≥ 0` with
  `ℓ D^a ≤ 1` and `c` with the exponent `a`, there are constants `C_m` with
  `Σ_{m ≤ n} ℓ^m |c|_m ≤ (Σ_{m ≤ n} C_m) D^a` for every `n` and `ℓ^m |c|_m ≤ C_m D^{2a} ℓ` for
  every `m ≥ 1`.

## Relations

Parts (a) and (b) are `TorusEuler.paperLemmaD2_mul` and `TorusEuler.paperLemmaD2_inverse`
(`Euler.Torus.Paper.AppendixD`) read through the equivalence, which rests on
`TorusEuler.finiteCoefficientPower_iff_coordinate` (`Euler.Torus.Paper.AppendixDCoordinate`) and
on the commutation of coordinate derivatives,
`TorusEuler.phaseOperatorWord_constantDirections_perm`. Part (c) uses
`TorusEuler.hierarchy_weighted_coefficient_le` (`Euler.Torus.Hierarchy.ProductEstimates`). The
authors' ledger of the paper's results lists the four lemmas under Lemma D.2. No other module
of the library imports this one.

## What stays open

The constants `C_m` are not computed, and they are not the same in the two forms of (D.6).
That the coefficients of a parent satisfy (D.6) is Proposition 5.1; it is stated in the form
of the paper in `Euler.Torus.Paper.ParentCoefficientStatements`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

variable {I A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Each nondecreasing coordinate word of length `m` represents one
spatial multi-index of order `m`. `appendixCoefficientOrderWords m` is the finite set of these
words: the lists of `m` coordinates in nondecreasing order. -/
def appendixCoefficientOrderWords (m : ℕ) : Finset (List (Fin 3)) :=
  (hierarchyAdmissibleWords (Fin 3) m).filter fun w => w.length = m

/-- The sum of the exact-order coordinate derivative supremums: the quantity `|c|_m` of
Appendix D of the paper, the sum over the multi-indices `β` of order `m` of the supremum over
the index `t` and the point `x` of `|∂^β c(t, x)|`. Each multi-index enters through its
nondecreasing word. -/
def appendixCoefficientMultiIndexNorm (m : ℕ) (c : I → Vec3 → A) : ℝ :=
  ∑ w ∈ appendixCoefficientOrderWords m,
    sSup (hierarchyJetValues False (hierarchyLabelDirection 1) w c)

/-- The coefficient power bound of Appendix D using one term per multi-index.
`FiniteCoefficientMultiIndexPower D a c` says that every `c(t, ·)` is smooth and that there are
constants `C_m ≥ 1` such that each coordinate derivative `∂^β c` is bounded and
`|c|_m ≤ C_m D^{a(m+1)}` for every `m`. This is (D.6) as the paper writes it, with `D` for `𝖣` and
`a` for the exponent `C`. -/
def FiniteCoefficientMultiIndexPower (D : ℝ) (a : ℕ) (c : I → Vec3 → A) : Prop :=
  (∀ t, ContDiff ℝ ∞ (c t)) ∧ ∃ C : ℕ → ℝ, (∀ m, 1 ≤ C m) ∧
    (∀ m w, w ∈ appendixCoefficientOrderWords m →
      BddAbove (hierarchyJetValues False (hierarchyLabelDirection 1) w c)) ∧
    ∀ m, appendixCoefficientMultiIndexNorm m c ≤ C m * D ^ (a * (m + 1))

private theorem appendixLabelDirection_one :
    hierarchyLabelDirection 1 = fun j _ => coordinateDirection j := by
  funext j x
  exact one_smul ℝ (coordinateDirection j)

private theorem appendixDirectionalWord_eq_coordinate (m : ℕ) (β : Fin m → Fin 3)
    {f : Vec3 → A} (hf : ContDiff ℝ ∞ f) (x : Vec3) :
    phaseOperatorWord (hierarchyLabelDirection 1) (List.ofFn β) f x =
      iteratedFDeriv ℝ m f x (fun j => coordinateDirection (β j)) := by
  rw [appendixLabelDirection_one, phaseOperatorWord_constant_eq_iteratedFDeriv _ hf]
  simp only [List.get_ofFn]
  have h (k : ℕ) (hk : k = m) :
      iteratedFDeriv ℝ k f x (fun j => coordinateDirection (β (Fin.cast hk j))) =
        iteratedFDeriv ℝ m f x (fun j => coordinateDirection (β j)) := by subst k; rfl
  exact h _ List.length_ofFn

/-- The operator norm bounds and the manuscript's multi-index bounds
are equivalent without changing the power of the parent parameter: for `D ≥ 1`, a family `c`
satisfies `FiniteCoefficientPower D a c` exactly when it satisfies
`FiniteCoefficientMultiIndexPower D a c`. The three parts of Lemma D.2 are transported through
this equivalence. From operator norms to multi-indices each coordinate derivative is at most
the operator norm, and the constant grows by the number of multi-indices. In the other
direction every ordered list of coordinates gives the same derivative as its sorted list,
because coordinate derivatives of a smooth function commute, and then
`finiteCoefficientPower_iff_coordinate` applies. -/
theorem finiteCoefficientPower_iff_multiIndex {D : ℝ} (hD : 1 ≤ D) {a : ℕ} {c : I → Vec3 → A} :
    FiniteCoefficientPower D a c ↔ FiniteCoefficientMultiIndexPower D a c := by
  constructor
  -- from operator norms: each derivative along a sorted word is at most the operator norm
  · rintro ⟨hs, C, hC, h⟩
    have hb (m : ℕ) (w : List (Fin 3)) (hw : w ∈ appendixCoefficientOrderWords m) :
        C m * D ^ (a * (m + 1)) ∈ upperBounds (hierarchyJetValues False (hierarchyLabelDirection 1) w c) := by
      have hlen := (Finset.mem_filter.mp hw).2
      rintro y (rfl | ⟨t, x, rfl⟩ | ⟨hf, _⟩)
      · have := zero_le_one.trans hD
        exact mul_nonneg (zero_le_one.trans (hC m)) (by positivity)
      · rw [appendixLabelDirection_one, phaseOperatorWord_constant_eq_iteratedFDeriv _ (hs t)]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        calc
          _ ≤ C w.length * D ^ (a * (w.length + 1)) := by
            simpa [coordinateDirection] using h w.length t x
          _ = _ := by rw [hlen]
      · exact hf.elim
    refine ⟨hs, fun m => (1 + (appendixCoefficientOrderWords m).card) * C m, fun m =>
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hC m), fun m w hw => ⟨_, hb m w hw⟩, fun m => ?_⟩
    unfold appendixCoefficientMultiIndexNorm
    calc
      _ ≤ ∑ _w ∈ appendixCoefficientOrderWords m, C m * D ^ (a * (m + 1)) :=
        Finset.sum_le_sum fun w hw => csSup_le ⟨0, Or.inl rfl⟩ (hb m w hw)
      _ = ((appendixCoefficientOrderWords m).card : ℝ) * (C m * D ^ (a * (m + 1))) := by
        simp
      _ ≤ _ := by
        have h₀ : 0 ≤ C m * D ^ (a * (m + 1)) :=
          mul_nonneg (zero_le_one.trans (hC m)) (pow_nonneg (zero_le_one.trans hD) _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h₀
  -- from multi-indices: pass through the sums over all ordered lists of coordinates
  · rintro ⟨hs, C, hC, hb, h⟩
    apply (finiteCoefficientPower_iff_coordinate hD).mpr
    -- an ordered list gives the same derivative as its sorted list, which is a multi-index
    have hp (m : ℕ) (β : Fin m → Fin 3) (p : I × Vec3) :
        ‖iteratedFDeriv ℝ m (c p.1) p.2 (fun j => coordinateDirection (β j))‖ ≤
          C m * D ^ (a * (m + 1)) := by
      let w := (List.ofFn β).mergeSort (· ≤ ·)
      have hperm : w.Perm (List.ofFn β) := List.mergeSort_perm _ _
      have hlen : w.length = m := hperm.length_eq.trans List.length_ofFn
      have hw : w ∈ appendixCoefficientOrderWords m :=
        Finset.mem_filter.mpr ⟨mem_hierarchyAdmissibleWords.mpr
          ⟨hlen.le, List.pairwise_mergeSort' (· ≤ ·) _⟩, hlen⟩
      have hword := congrFun (phaseOperatorWord_constantDirections_perm coordinateDirection (hs p.1) hperm) p.2
      rw [← appendixDirectionalWord_eq_coordinate m β (hs p.1), appendixLabelDirection_one, ← hword,
        ← appendixLabelDirection_one]
      exact (le_csSup (hb m w hw) (Or.inr (Or.inl ⟨p.1, p.2, rfl⟩))).trans
        ((Finset.single_le_sum (fun v hv => le_csSup (hb m v hv) (Or.inl rfl)) hw).trans (h m))
    have hupper (m : ℕ) (β : Fin m → Fin 3) :
        C m * D ^ (a * (m + 1)) ∈ upperBounds (insert 0 (range fun p : I × Vec3 =>
          ‖iteratedFDeriv ℝ m (c p.1) p.2 (fun j => coordinateDirection (β j))‖)) := by
      rintro y (rfl | ⟨p, rfl⟩)
      · have := zero_le_one.trans hD
        exact mul_nonneg (zero_le_one.trans (hC m)) (by positivity)
      · exact hp m β p
    -- there are `3^m` ordered lists of length `m`
    refine ⟨hs, fun m => (3 : ℝ) ^ m * C m, fun m =>
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hC m),
      fun m β => ⟨_, hupper m β⟩, fun m => ?_⟩
    unfold appendixCoefficientCoordinateNorm
    calc
      _ ≤ ∑ _β : Fin m → Fin 3, C m * D ^ (a * (m + 1)) :=
        Finset.sum_le_sum fun β _ => csSup_le ⟨0, mem_insert _ _⟩ (hupper m β)
      _ = _ := by simp [mul_assoc]

/-- Lemma D.2(a) in the ordinary multi-index sums: for `D ≥ 1`, if `c` and `d` satisfy (D.6)
with the exponent `a` (`FiniteCoefficientMultiIndexPower D a`), then their product satisfies
(D.6) with the exponent `2a`. It is `paperLemmaD2_mul` read through
`finiteCoefficientPower_iff_multiIndex`. -/
theorem paperLemmaD2_mul_multiIndex {D : ℝ} {a : ℕ} (hD : 1 ≤ D) {c d : I → Vec3 → A}
    (hc : FiniteCoefficientMultiIndexPower D a c) (hd : FiniteCoefficientMultiIndexPower D a d) :
    FiniteCoefficientMultiIndexPower D (2 * a) (fun t x => c t x * d t x) :=
  (finiteCoefficientPower_iff_multiIndex hD).mp (paperLemmaD2_mul hD
    ((finiteCoefficientPower_iff_multiIndex hD).mpr hc) ((finiteCoefficientPower_iff_multiIndex hD).mpr hd))

/-- Lemma D.2(b) in the ordinary multi-index sums: for `D ≥ 1`, if `c` satisfies (D.6) with
the exponent `a`, every value `c(t, x)` is invertible and `|c(t, x)⁻¹| ≤ D^a`, then the inverse
satisfies (D.6) with the exponent `3a`. It is `paperLemmaD2_inverse` read through
`finiteCoefficientPower_iff_multiIndex`. -/
theorem paperLemmaD2_inverse_multiIndex [CompleteSpace A] {D : ℝ} {a : ℕ} (hD : 1 ≤ D)
    {c : I → Vec3 → A} (hc : FiniteCoefficientMultiIndexPower D a c)
    (hUnit : ∀ t x, IsUnit (c t x)) (hInv : ∀ t x, ‖Ring.inverse (c t x)‖ ≤ D ^ a) :
    FiniteCoefficientMultiIndexPower D (3 * a) (fun t x => Ring.inverse (c t x)) :=
  (finiteCoefficientPower_iff_multiIndex hD).mp (paperLemmaD2_inverse hD
    ((finiteCoefficientPower_iff_multiIndex hD).mpr hc) hUnit hInv)

/-- Lemma D.2(c), including the portion of the radius retained whenever
at least one derivative falls on the coefficient. Let `D ≥ 1`, `ℓ ≥ 0` with `ℓ D^a ≤ 1`, and let
`c` satisfy (D.6) with the exponent `a`. Then there are constants `C_m` such that
`Σ_{m ≤ n} ℓ^m |c|_m ≤ (Σ_{m ≤ n} C_m) D^a` for every `n`, which is `‖c‖_[n] ≤ C_n 𝖣^C` in the
notation of the paper, and `ℓ^m |c|_m ≤ C_m D^{2a} ℓ` for every `m ≥ 1`. The second bound is the
factor of the radius that the lifting lemma D.3 needs when a derivative falls on a
coefficient. The proof writes `ℓ^m D^{a(m+1)} = (ℓ D^a)^m D^a` and keeps one factor `ℓ D^a`
when `m ≥ 1`. -/
theorem paperLemmaD2_weighted_multiIndex {D ℓ : ℝ} {a : ℕ} (hD : 1 ≤ D)
    (hℓ : 0 ≤ ℓ) (hscale : ℓ * D ^ a ≤ 1) {c : I → Vec3 → A}
    (hc : FiniteCoefficientMultiIndexPower D a c) :
    ∃ C : ℕ → ℝ,
      (∀ n, (∑ m ∈ Finset.range (n + 1), ℓ ^ m * appendixCoefficientMultiIndexNorm m c)
        ≤ (∑ m ∈ Finset.range (n + 1), C m) * D ^ a) ∧
      (∀ m ≥ 1, ℓ ^ m * appendixCoefficientMultiIndexNorm m c ≤ C m * D ^ (2 * a) * ℓ) := by
  obtain ⟨_, C, hC, _, hbound⟩ := hc
  have hgain m (hm : 1 ≤ m) := hierarchy_weighted_coefficient_le hD hℓ
    (zero_le_one.trans (hC m)) hscale hm (hbound m)
  refine ⟨C, ?_, hgain⟩
  intro n
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  rcases m with _ | m
  · simpa using hbound 0
  · refine (hgain (m + 1) (by omega)).trans ?_
    calc
      _ = (ℓ * D ^ a) * (C (m + 1) * D ^ a) := by rw [two_mul, pow_add]; ring
      _ ≤ _ := mul_le_of_le_one_left
        (mul_nonneg (zero_le_one.trans (hC (m + 1))) (pow_nonneg (zero_le_one.trans hD) _)) hscale

end

end TorusEuler
