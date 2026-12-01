/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.CellDataDefs
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import PDE.Analysis.Complex.NormSq
public import PDE.Analysis.LinearAlgebra.Matrix
public import PDE.Analysis.Scalar.TriangularPolynomials

/-!
# Basic lemmas on the definitions of `FracCell/CellDataDefs.lean`

These are the short facts on polynomials in `(r, z)`, projections onto them and the symmetric and
antisymmetric parts of a matrix that many proofs use. For example,
`Breakdown.CellCert.CellAnalysis.proj_mem` says that the projection `K.proj d d' F` is a polynomial
of degree at most `d` in `r` and `d'` in `z`, and `Breakdown.CellCert.CellAnalysis.proj_cont` that
it is continuous. `NavierStokes.Unforced.FracCell.GivenModelCover` and
`NavierStokes.Unforced.FracCell.GivenModelRowshape` use the most of them.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.FracCell.CellDataDefs` (The data
of one cell: projections, energies, the cell form and its conditions) do the proofs of the library
use again and again? This module proves each of them once. The statement module holds its
definitions in the order of the statement file and has no lemma of this kind, so they are collected
here (question `unforced`).

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are
`Breakdown.CellCert.CellAnalysis.polyFn`, `Breakdown.CellCert.CellAnalysis.CellBox`,
`Breakdown.CellCert.CellEnergy.testInnerMatrix`, `Breakdown.CellCert.CellEnergy.angularTest`,
`Breakdown.CellCert.CellAnalysis.CellBox.rect` and `Breakdown.CellCert.CellAnalysis.IsCellBox`.

## Main results

* **general lemma** `Breakdown.CellCert.CellAnalysis.poly_cont`: every function in `polyFn d d'`,
  that is, every polynomial function on `ℝ × ℝ` with complex coefficients of degree at most `d` in
  `p.1` and at most `d'` in `p.2`, is continuous (used in 9 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.proj_cont`: for every `K : CellBox`, all `d`,
  `d'` and every `F : ℝ × ℝ → ℂ`, the projection `K.proj d d' F` is continuous on `ℝ × ℝ` (used in 8
  modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.proj_mem`: for every `K : CellBox`, all `d`,
  `d'` and every `F : ℝ × ℝ → ℂ`, the projection `K.proj d d' F` belongs to `polyFn d d'` (used in 7
  modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.poly_add`: if `P` and `Q` belong to
  `polyFn d d'`, then so does their pointwise sum `p ↦ P p + Q p` (used in 5 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.poly_mono`: if `i ≤ d` and `k ≤ d'`, then the
  monomial `p ↦ (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ k` on `ℝ × ℝ` belongs to `polyFn d d'` (used in 5
  modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.poly_smul`: if `f` belongs to `polyFn d d'`,
  then so does `p ↦ c * f p` for every `c : ℂ` (used in 5 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.sym_anti`: for every `s : Fin 3 → Fin 3 → ℂ`,
  `symSq s + antiSq s = sumSq s`: the squares of the symmetric and antisymmetric parts add up to the
  sum of the `‖s a b‖ ^ 2` (used in 5 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.antiSq_nonneg'`: for every
  `Y : Fin 3 → Fin 3 → ℂ`, `0 ≤ antiSq Y`, where `antiSq Y` is the sum over `a`, `b` of
  `‖(Y a b - Y b a) / 2‖ ^ 2` (used in 4 modules).

There are 19 further lemmas of the same kind. Each has its own docstring.

* **general lemma** `Breakdown.CellCert.CellAnalysis.curlGradModeSq_le`,
  `Breakdown.CellCert.CellAnalysis.proj_norm`, `Breakdown.CellCert.CellAnalysis.tailNormSq_nonneg`,
  `Breakdown.CellCert.CellAnalysis.mem_polyFn_iff`, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FracCell.CellDataDefs`,
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`, `PDE.Analysis.Complex.NormSq`,
`PDE.Analysis.LinearAlgebra.Matrix` and `PDE.Analysis.Scalar.TriangularPolynomials`. 33 modules of the library use at least one of its lemmas;
those that use the most are `NavierStokes.Unforced.FracCell.GivenModelCover`,
`NavierStokes.Unforced.FracCell.GivenModelRowshape` and
`NavierStokes.Unforced.FracCell.CellFormBoundSharp`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown.CellCert.CellAnalysis

section

open MeasureTheory

/-- The zero function `(0 : ℝ × ℝ → ℂ)` belongs to `polyFn d d'` for all `d` and `d'`. -/
theorem polyFn_zero (d d' : ℕ) : (0 : ℝ × ℝ → ℂ) ∈ polyFn d d' := ⟨fun _ _ => 0, fun p => by simp⟩

/-- For every `Y : Fin 3 → Fin 3 → ℂ`, `0 ≤ symSq Y`, where `symSq Y` is the sum over `a`, `b` of
`‖(Y a b + Y b a) / 2‖ ^ 2`. -/
theorem symSq_nonneg' (Y : Fin 3 → Fin 3 → ℂ) : 0 ≤ symSq Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For every `W : Fin 3 → Fin 3 → ℂ` and all real `hs`, `ha`, the real part of
`CellScalars.sigmaWeightedPair W W hs ha` is `symSq W / hs + antiSq W / ha`. The pairing of an
array with itself has real part the sum of the squared norms of its entries. -/
theorem swp_self (W : Fin 3 → Fin 3 → ℂ) (hs ha : ℝ) :
    (CellScalars.sigmaWeightedPair W W hs ha).re = symSq W / hs + antiSq W / ha := by
  unfold CellScalars.sigmaWeightedPair
  rw [Complex.add_re, Complex.div_ofReal_re, Complex.div_ofReal_re, ep_self, ep_self]
  rfl

/-- Assume `IsCellData α c K S B Cl R`. For every `n ∈ S.resolved` and all `j`, `l` with
`S.degHigh ≤ max j l`, the weight `S.velWeight n j l` is positive. It is at least
`S.weightFloor`, which is positive. -/
theorem vel_pos {α : ℝ} {k : ℕ} {N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases} {Cl : CellClasses} {slots : ℕ} {R : CellRows N slots k} (hd : IsCellData α c K S B Cl R) {n : ℤ} (hn : n ∈ S.resolved) {j l : ℕ} (h : S.degHigh ≤ max j l) :
    0 < S.velWeight n j l :=
  lt_of_lt_of_le hd.scalars.weightFloor_pos (hd.scalars.vel_weight n hn j l h).1

/-- Assume `IsCellData α c K S B Cl R`. If `n ∉ S.resolved` or `S.degHigh < max j l`, then the
weight `S.symWeight n j l` is positive. It is at least `S.weightFloor`, which is positive. -/
theorem sym_pos {α : ℝ} {k : ℕ} {N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases} {Cl : CellClasses} {slots : ℕ} {R : CellRows N slots k} (hd : IsCellData α c K S B Cl R) {n : ℤ} {j l : ℕ} (h : n ∉ S.resolved ∨ S.degHigh < max j l) :
    0 < S.symWeight n j l :=
  lt_of_lt_of_le hd.scalars.weightFloor_pos (hd.scalars.sym_weight n j l h).1

/-- For every `Y : Fin 3 → Fin 3 → ℂ`, `0 ≤ antiSq Y`, where `antiSq Y` is the sum over `a`, `b`
of `‖(Y a b - Y b a) / 2‖ ^ 2`. -/
theorem antiSq_nonneg' (Y : Fin 3 → Fin 3 → ℂ) : 0 ≤ antiSq Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Assume `IsCellData α c K S B Cl R`. If `n ∉ S.resolved` or `S.degHigh < max j l`, then the
weight `S.antiWeight n j l` is positive. It is at least `S.weightFloor`, which is positive. -/
theorem anti_pos {α : ℝ} {k : ℕ} {N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases} {Cl : CellClasses} {slots : ℕ} {R : CellRows N slots k} (hd : IsCellData α c K S B Cl R) {n : ℤ} {j l : ℕ} (h : n ∉ S.resolved ∨ S.degHigh < max j l) :
    0 < S.antiWeight n j l :=
  lt_of_lt_of_le hd.scalars.weightFloor_pos (hd.scalars.anti_weight n j l h).1

/-- For every `s : Fin 3 → Fin 3 → ℂ`, `symSq s + antiSq s = sumSq s`: the squares of the symmetric
and antisymmetric parts add up to the sum of the `‖s a b‖ ^ 2`. By the parallelogram law for
each pair `s a b`, `s b a`. -/
theorem sym_anti (s : Fin 3 → Fin 3 → ℂ) : symSq s + antiSq s = sumSq s := by
  have par : ∀ x y : ℂ, ‖(x + y) / 2‖ ^ 2 + ‖(x - y) / 2‖ ^ 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    intro x y
    have h := parallelogram_law_with_norm ℝ x y
    rw [norm_div, norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_pow, div_pow, sq, sq, sq, sq]
    linarith
  unfold symSq antiSq sumSq
  simp only [← Finset.sum_add_distrib, par]
  simp only [Fin.sum_univ_three]
  ring

/-- A finite sum of functions in `polyFn d d'` is in `polyFn d d'`: if `f i ∈ polyFn d d'` for
every `i` in the finite set `s`, then `p ↦ ∑ i ∈ s, f i p` is in `polyFn d d'`. By induction
on `s`, adding the coefficient arrays. -/
theorem poly_sum' {d d' : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℂ} (h : ∀ i ∈ s, f i ∈ polyFn d d') :
    (fun p => ∑ i ∈ s, f i p) ∈ polyFn d d' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, fun p => by simp⟩
  | insert i s hi ih =>
    obtain ⟨c1, h1⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨c2, h2⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨fun j l => c1 j l + c2 j l, fun p => ?_⟩
    beta_reduce at h2 ⊢
    rw [Finset.sum_insert hi, h1 p, h2 p, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring

/-- If `P` and `Q` belong to `polyFn d d'`, then so does their pointwise sum `p ↦ P p + Q p`. The
coefficient arrays are added. -/
theorem poly_add {d d' : ℕ} {P Q : ℝ × ℝ → ℂ} (hP : P ∈ polyFn d d') (hQ : Q ∈ polyFn d d') :
    (fun p => P p + Q p) ∈ polyFn d d' := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨c', hc'⟩ := hQ
  refine ⟨c + c', fun p => ?_⟩
  show P p + Q p = _
  rw [hc, hc', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.add_apply]; ring

/-- The constant function `fun _ : ℝ × ℝ => (0 : ℂ)` belongs to `polyFn d d'` for all `d`, `d'`. -/
theorem poly_zero {d d' : ℕ} : (fun _ : ℝ × ℝ => (0 : ℂ)) ∈ polyFn d d' := ⟨0, fun p => by simp⟩

/-- If `F` belongs to `polyFn d d'`, then so does its pointwise complex conjugate
`p ↦ conj (F p)`. The coefficients are conjugated, and the variables `p.1`, `p.2` are real. -/
theorem poly_conj {d d' : ℕ} {F : ℝ × ℝ → ℂ} (hF : F ∈ polyFn d d') :
    (fun p => (starRingEnd ℂ) (F p)) ∈ polyFn d d' := by
  obtain ⟨a, ha⟩ := hF
  exact ⟨fun j l => (starRingEnd ℂ) (a j l), fun p => by simp [ha, map_sum, map_mul, map_pow]⟩

/-- If `F` belongs to `polyFn d d'`, then `p ↦ (p.1 : ℂ) * F p` belongs to `polyFn (d + 1) d'`.
The coefficient array is shifted by one in the first index. -/
theorem poly_mulfst {d d' : ℕ} {F : ℝ × ℝ → ℂ} (hF : F ∈ polyFn d d') :
    (fun p => (p.1 : ℂ) * F p) ∈ polyFn (d + 1) d' := by
  obtain ⟨a, ha⟩ := hF
  refine ⟨Fin.cases (motive := fun _ => Fin (d' + 1) → ℂ) (fun _ => 0) a, fun p => ?_⟩
  dsimp only
  rw [ha, Finset.mul_sum, Fin.sum_univ_succ (n := d + 1)]
  simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, zero_add, Fin.val_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- For every coefficient array `E : GivenModel.CellPoly d`, the function
`p ↦ GivenModel.evalPoly E p.1 p.2` on `ℝ × ℝ` belongs to `polyFn d d`. -/
theorem rs_poly_eval {d : ℕ} (E : GivenModel.CellPoly d) : (fun p : ℝ × ℝ => GivenModel.evalPoly E p.1 p.2) ∈ polyFn d d :=
  ⟨E, fun _p => rfl⟩

/-- The sets `polyFn d d'` grow with the degrees: if `d ≤ e`, `d' ≤ e'` and `F ∈ polyFn d d'`,
then `F ∈ polyFn e e'`. The coefficient array is extended by zero. -/
theorem rs_poly_mono {d d' e e' : ℕ} (h1 : d ≤ e) (h2 : d' ≤ e') {F : ℝ × ℝ → ℂ}
    (hF : F ∈ polyFn d d') : F ∈ polyFn e e' := by
  obtain ⟨a, ha⟩ := hF
  refine ⟨fun j l => if h : (j : ℕ) < d + 1 ∧ (l : ℕ) < d' + 1 then a ⟨j, h.1⟩ ⟨l, h.2⟩ else 0, fun p => ?_⟩
  rw [ha]
  refine Fintype.sum_of_injective (Fin.castLE (by omega)) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro j hj
    refine Finset.sum_eq_zero fun l _ => ?_
    have : ¬ ((j : ℕ) < d + 1) := fun h => hj ⟨⟨j, h⟩, Fin.ext rfl⟩
    simp [this]
  · intro j
    refine Fintype.sum_of_injective (Fin.castLE (by omega)) (Fin.castLE_injective _) _ _ ?_ ?_
    · intro l hl
      have : ¬ ((l : ℕ) < d' + 1) := fun h => hl ⟨⟨l, h⟩, Fin.ext rfl⟩
      simp [this]
    · intro l
      simp only [Fin.val_castLE]
      rw [dite_eq_left ⟨j.isLt, l.isLt⟩]

end

open MeasureTheory ComplexConjugate in
/-- For every `K : CellBox`, all `d`, `d'` and every `F : ℝ × ℝ → ℂ`, the projection
`K.proj d d' F` belongs to `polyFn d d'`. It is either a chosen element of `polyFn d d'` or the
zero function. -/
theorem proj_mem (K : CellBox) (d d' : ℕ) (F : ℝ × ℝ → ℂ) : K.proj d d' F ∈ polyFn d d' := by
  unfold CellBox.proj
  split_ifs with h
  · exact h.choose_spec.1
  · exact ⟨0, fun p => by simp⟩

open MeasureTheory Matrix in
/-- For every `K : CellBox`, all `d`, `d'` and every `F : ℝ × ℝ → ℂ`, the projection
`K.proj d d' F` is continuous on `ℝ × ℝ`. It is a polynomial function of the two variables or
the zero function. -/
theorem proj_cont (K : CellBox) (d d' : ℕ) (F : ℝ × ℝ → ℂ) : Continuous (K.proj d d' F) := by
  unfold CellBox.proj
  split_ifs with h
  · obtain ⟨cf, hcf⟩ := h.choose_spec.1
    rw [show h.choose = fun p : ℝ × ℝ => ∑ j, ∑ l, cf j l * ((p.1 : ℂ) ^ (j : ℕ)) * ((p.2 : ℂ) ^ (l : ℕ)) from
      funext hcf]
    fun_prop
  · exact continuous_const

section

open MeasureTheory Matrix
open scoped ComplexOrder

/-- Let `e` be a bijection from a finite type `ι` onto `Fin (d + 1) × Fin (d' + 1)`. A function `P`
belongs to `scaledPolyFn (fun p => p.1) d d'`, the functions `p.1` times an element of
`polyFn d d'`, if and only if there is `c : ι → ℂ` such that
`P p = ∑ i, c i * CellEnergy.angularTest (e i).1 (e i).2 p` for all `p`. -/
theorem scaled_mem {d d' : ℕ} {ι : Type} [Fintype ι] (e : ι ≃ Fin (d + 1) × Fin (d' + 1)) (P : ℝ × ℝ → ℂ) :
    P ∈ scaledPolyFn (fun p => p.1) d d' ↔
      ∃ c : ι → ℂ, P = fun p => ∑ i, c i * ((CellEnergy.angularTest (e i).1 (e i).2 p : ℝ) : ℂ) := by
  constructor
  · rintro ⟨P₀, ⟨c', hc'⟩, hP⟩
    refine ⟨fun i => c' (e i).1 (e i).2, ?_⟩
    funext p
    rw [hP p, hc' p, ← e.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [Equiv.apply_symm_apply, CellEnergy.angularTest, CellEnergy.monomial]
    push_cast; ring
  · rintro ⟨c, rfl⟩
    refine ⟨fun p => ∑ i, c i * ((CellEnergy.monomial (e i).1 (e i).2 p : ℝ) : ℂ), ⟨fun j l => c (e.symm (j, l)), fun p => ?_⟩,
      fun p => ?_⟩
    · dsimp only
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
      simp only [Equiv.apply_symm_apply, CellEnergy.monomial]
      push_cast; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [CellEnergy.angularTest]
      push_cast; ring

/-- Let `G` be a positive definite matrix and `x` a vector. If every `P ∈ V` has a vector `c` with
`K.normSqOn μ P = star c ⬝ᵥ (G *ᵥ c)` and `K.pairOn μ F P = star c ⬝ᵥ x`, and every `c` arises
in this way from some `P ∈ V`, then `K.testSupremum μ V F = (star x ⬝ᵥ (G⁻¹ *ᵥ x)).re`. The
supremum of `‖star c ⬝ᵥ x‖ ^ 2 / (star c ⬝ᵥ (G *ᵥ c)).re` over `c` has this value. -/
theorem supremum_eq_of (K : CellBox) (μ : ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ → ℂ)) (F : ℝ × ℝ → ℂ) {ι : Type}
    [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (hG : G.PosDef) (x : ι → ℂ)
    (h1 : ∀ P ∈ V, ∃ c : ι → ℂ, ((K.normSqOn μ P : ℝ) : ℂ) = star c ⬝ᵥ (G *ᵥ c) ∧
      K.pairOn μ F P = star c ⬝ᵥ x)
    (h2 : ∀ c : ι → ℂ, ∃ P ∈ V, ((K.normSqOn μ P : ℝ) : ℂ) = star c ⬝ᵥ (G *ᵥ c) ∧
      K.pairOn μ F P = star c ⬝ᵥ x) :
    K.testSupremum μ V F = (star x ⬝ᵥ (G⁻¹ *ᵥ x)).re := by
  rw [← sSup_norm_sq_dotProduct_div_of_posDef hG x]
  unfold CellBox.testSupremum
  congr 1
  ext t
  constructor
  · rintro ⟨P, hP, hpos, rfl⟩
    obtain ⟨c, hn, hp⟩ := h1 P hP
    have hre : K.normSqOn μ P = (star c ⬝ᵥ (G *ᵥ c)).re := by rw [← hn, Complex.ofReal_re]
    exact ⟨c, hre ▸ hpos, by rw [hp, hre]⟩
  · rintro ⟨c, hpos, rfl⟩
    obtain ⟨P, hP, hn, hp⟩ := h2 c
    have hre : K.normSqOn μ P = (star c ⬝ᵥ (G *ᵥ c)).re := by rw [← hn, Complex.ofReal_re]
    exact ⟨P, hP, hre ▸ hpos, by rw [hp, hre]⟩

/-- Let `Ps` be a finite family of real functions on `ℝ × ℝ` with every `μ * F * Ps i` and
`μ * Ps i * Ps i'` integrable on `K.rect`, and let `P p = ∑ i, c i * Ps i p` with `c : ι → ℂ`.
Then `K.normSqOn μ P = star c ⬝ᵥ (CellEnergy.testInnerMatrix K μ Ps *ᵥ c)` as complex numbers,
and `K.pairOn μ F P = star c ⬝ᵥ x` with `x i = ∫ p in K.rect, μ p * F p * Ps i p`. -/
theorem param_eq (K : CellBox) (μ : ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℂ) {ι : Type} [Fintype ι]
    (Ps : ι → ℝ × ℝ → ℝ)
    (hF : ∀ i, IntegrableOn (fun p => (μ p : ℂ) * F p * (Ps i p : ℂ)) K.rect)
    (hP : ∀ i i', IntegrableOn (fun p => μ p * Ps i p * Ps i' p) K.rect) (c : ι → ℂ) :
    ((K.normSqOn μ (fun p => ∑ i, c i * (Ps i p : ℂ)) : ℝ) : ℂ) = star c ⬝ᵥ (CellEnergy.testInnerMatrix K μ Ps *ᵥ c) ∧
    K.pairOn μ F (fun p => ∑ i, c i * (Ps i p : ℂ)) =
      star c ⬝ᵥ (fun i => ∫ p in K.rect, (μ p : ℂ) * F p * (Ps i p : ℂ)) := by
  constructor
  · unfold CellBox.normSqOn CellEnergy.testInnerMatrix CellEnergy.rectIntegral
    rw [← integral_complex_ofReal]
    have hpt : ∀ p : ℝ × ℝ, (((μ p * ‖∑ i, c i * (Ps i p : ℂ)‖ ^ 2 : ℝ)) : ℂ) =
        ∑ i, ∑ i', (starRingEnd ℂ) (c i) * (((μ p * Ps i p * Ps i' p : ℝ)) : ℂ) * c i' := by
      intro p
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i' _ => ?_)
      simp only [map_mul, Complex.conj_ofReal]
      push_cast; ring
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun i _ => ?_)]
    · simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_finsetSum _ (fun i' _ => ?_)]
      · refine Finset.sum_congr rfl (fun i' _ => ?_)
        rw [integral_mul_const, integral_const_mul, integral_complex_ofReal]; ring
      · exact (((hP i i').ofReal).const_mul _).mul_const _
    · refine integrable_finsetSum _ (fun i' _ => ?_)
      exact (((hP i i').ofReal).const_mul _).mul_const _
  · unfold CellBox.pairOn
    have hpt : ∀ p : ℝ × ℝ, (μ p : ℂ) * F p * (starRingEnd ℂ) (∑ i, c i * (Ps i p : ℂ)) =
        ∑ i, (starRingEnd ℂ) (c i) * ((μ p : ℂ) * F p * (Ps i p : ℂ)) := by
      intro p
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [map_mul, Complex.conj_ofReal]; ring
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun i _ => (hF i).const_mul _)]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul]

end

section

open MeasureTheory Matrix Finset

/-- If `f` belongs to `polyFn d d'`, then so does `p ↦ c * f p` for every `c : ℂ`. The coefficients
are multiplied by `c`. -/
theorem poly_smul {d d' : ℕ} {f : ℝ × ℝ → ℂ} (c : ℂ) (h : f ∈ polyFn d d') :
    (fun p => c * f p) ∈ polyFn d d' := by
  obtain ⟨c0, hc0⟩ := h
  refine ⟨fun j l => c * c0 j l, fun p => ?_⟩
  beta_reduce
  simp only [hc0 p, Finset.mul_sum, mul_assoc]

/-- Every function in `polyFn d d'`, that is, every polynomial function on `ℝ × ℝ` with complex
coefficients of degree at most `d` in `p.1` and at most `d'` in `p.2`, is continuous. -/
theorem poly_cont {d d' : ℕ} {P : ℝ × ℝ → ℂ} (h : P ∈ polyFn d d') : Continuous P := by
  obtain ⟨c, hc⟩ := h
  rw [show P = fun p => ∑ j, ∑ l, c j l * ((p.1 : ℂ) ^ (j : ℕ)) * ((p.2 : ℂ) ^ (l : ℕ)) from funext hc]
  fun_prop

/-- If `i ≤ d` and `k ≤ d'`, then the monomial `p ↦ (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ k` on `ℝ × ℝ`
belongs to `polyFn d d'`. The coefficient array has a single nonzero entry, equal to one. -/
theorem poly_mono {d d' i k : ℕ} (hi : i ≤ d) (hk : k ≤ d') :
    (fun p : ℝ × ℝ => (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ k) ∈ polyFn d d' := by
  refine ⟨fun j l => if j = ⟨i, by omega⟩ ∧ l = ⟨k, by omega⟩ then 1 else 0, fun p => ?_⟩
  simp [ite_and, ite_mul, Finset.sum_ite_eq']

end

open MeasureTheory Matrix in
open scoped ComplexOrder in
/-- Suppose `V` is the set of complex combinations `∑ i, c i * Ps i` of a finite family `Ps` of
real functions, `testInnerMatrix K μ Ps` is positive definite, every `μ * F * Ps i` and
`μ * Ps i * Ps i'` is integrable on `K.rect`, and `x i = ∫ p in K.rect, μ p * F p * Ps i p`.
Then `K.testSupremum μ V F = (star x ⬝ᵥ ((CellEnergy.testInnerMatrix K μ Ps)⁻¹ *ᵥ x)).re`. -/
theorem supremum_case (K : CellBox) (μ : ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ → ℂ)) (F : ℝ × ℝ → ℂ) {ι : Type}
    [Fintype ι] [DecidableEq ι] (Ps : ι → ℝ × ℝ → ℝ)
    (hV : ∀ P, P ∈ V ↔ ∃ c : ι → ℂ, P = fun p => ∑ i, c i * ((Ps i p : ℝ) : ℂ))
    (hG : (CellEnergy.testInnerMatrix K μ Ps).PosDef)
    (hF : ∀ i, IntegrableOn (fun p => (μ p : ℂ) * F p * (Ps i p : ℂ)) K.rect)
    (hP : ∀ i i', IntegrableOn (fun p => μ p * Ps i p * Ps i' p) K.rect) (x : ι → ℂ)
    (hx : ∀ i, ∫ p in K.rect, (μ p : ℂ) * F p * (Ps i p : ℂ) = x i) :
    K.testSupremum μ V F = (star x ⬝ᵥ ((CellEnergy.testInnerMatrix K μ Ps)⁻¹ *ᵥ x)).re := by
  have hxe : (fun i => ∫ p in K.rect, (μ p : ℂ) * F p * (Ps i p : ℂ)) = x := funext hx
  apply supremum_eq_of K μ V F _ hG x
  · intro P hPV
    obtain ⟨c, rfl⟩ := (hV P).1 hPV
    exact ⟨c, (param_eq K μ F Ps hF hP c).1, hxe ▸ (param_eq K μ F Ps hF hP c).2⟩
  · intro c
    exact ⟨_, (hV _).2 ⟨c, rfl⟩, (param_eq K μ F Ps hF hP c).1, hxe ▸ (param_eq K μ F Ps hF hP c).2⟩

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellEnergy

open MeasureTheory Matrix in
open scoped ComplexOrder in
/-- Assume `IsCellBox K` and let `μ` be continuous and nonnegative on `K.rect` and positive on
`Ioo K.r₁ K.r₂ ×ˢ Ioo K.z₁ K.z₂`. Then the Gram matrix `testInnerMatrix K μ` of the functions
`angularTest j l`, `j < d1`, `l < d2`, is positive definite. A vector with zero quadratic form
gives a polynomial that vanishes on the open rectangle, so the vector is zero. -/
theorem pairing_pd (K : CellAnalysis.CellBox) (hK : CellAnalysis.IsCellBox K) (μ : ℝ × ℝ → ℝ) (hμc : ContinuousOn μ K.rect)
    (hμ0 : ∀ p ∈ K.rect, 0 ≤ μ p) (hμU : ∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, 0 < μ p)
    (d1 d2 : ℕ) :
    (testInnerMatrix K μ (fun jl : Fin d1 × Fin d2 => angularTest jl.1 jl.2)).PosDef := by
  classical
  set Ps := fun jl : Fin d1 × Fin d2 => angularTest jl.1 jl.2 with hPs
  have hPc : ∀ i, Continuous (Ps i) := fun i => by
    show Continuous (angularTest i.1 i.2)
    unfold angularTest monomial
    fun_prop
  have hint : ∀ i i', IntegrableOn (fun p => μ p * Ps i p * Ps i' p) K.rect := fun i i' =>
    ContinuousOn.integrableOn_compact (CellAnalysis.rect_compact K) ((hμc.mul (hPc i).continuousOn).mul (hPc i').continuousOn)
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · ext i i'
    simp only [conjTranspose_apply, testInnerMatrix, RCLike.star_def, Complex.conj_ofReal, rectIntegral]
    congr 2
    funext p
    ring
  · intro x hx
    have h0F : ∀ i, IntegrableOn (fun p => (μ p : ℂ) * (fun _ => (0 : ℂ)) p * (Ps i p : ℂ)) K.rect := by
      intro i; simp
    rw [← (CellAnalysis.param_eq K μ (fun _ => 0) Ps h0F hint x).1, Complex.zero_lt_real]
    set P := fun p : ℝ × ℝ => ∑ i, x i * (Ps i p : ℂ) with hP
    have hPcont : Continuous P := by
      simp only [hP]; exact continuous_finsetSum _ fun i _ => continuous_const.mul
        (Complex.continuous_ofReal.comp (hPc i))
    have hfc : ContinuousOn (fun p => μ p * ‖P p‖ ^ 2) K.rect :=
      hμc.mul (hPcont.norm.pow 2).continuousOn
    have hnn : 0 ≤ᵐ[volume.restrict K.rect] fun p => μ p * ‖P p‖ ^ 2 := by
      refine (ae_restrict_iff' (CellAnalysis.rect_meas K)).2 (Filter.Eventually.of_forall fun p hp => ?_)
      exact mul_nonneg (hμ0 p hp) (by positivity)
    have hI : Integrable (fun p => μ p * ‖P p‖ ^ 2) (volume.restrict K.rect) :=
      hfc.integrableOn_compact (CellAnalysis.rect_compact K)
    unfold CellAnalysis.CellBox.normSqOn
    rcases (integral_nonneg_of_ae hnn).lt_or_eq with hlt | heq
    · exact hlt
    exfalso
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hI).1 heq.symm
    have hUr : Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂ ⊆ K.rect :=
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
    have hzU := ae_restrict_of_ae_restrict_of_subset hUr hz
    have hEq := Measure.eqOn_open_of_ae_eq hzU (isOpen_Ioo.prod isOpen_Ioo) (hfc.mono hUr) continuousOn_const
    apply hx
    refine eq_zero_of_sum_pow_pow_Ioo x hK.r_order.2 hK.z_order.2 (fun r hr z hz' => ?_)
    have hpU : (r, z) ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂ := ⟨hr, hz'⟩
    have h1 := hEq hpU
    simp only [Pi.zero_apply] at h1
    have hPz : P (r, z) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (hμU _ hpU).ne'
      · exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h)
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (hK.r_order.1.trans_lt hr.1).ne'
    have : P (r, z) = (r : ℂ) * ∑ i, x i * (r : ℂ) ^ (i.1 : ℕ) * (z : ℂ) ^ (i.2 : ℕ) := by
      simp only [hP, hPs, angularTest, monomial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [this] at hPz
    exact (mul_eq_zero.1 hPz).resolve_left hr0

section

open MeasureTheory Matrix
open scoped ComplexOrder

/-- If `IsCellBox K` and `K.r₁ = 0`, then for every `Q : ℕ` the Gram matrix
`testInnerMatrix K (fun p => p.1)` of the functions `angularTest j l`, `j ≤ Q`, `l ≤ Q`, is
positive definite. The weight `p.1` is continuous, nonnegative on `K.rect` and positive on the
open rectangle. -/
theorem pairing_axis_pd (K : CellAnalysis.CellBox) (hK : CellAnalysis.IsCellBox K) (h0 : K.r₁ = 0) (Q : ℕ) :
    (testInnerMatrix K (fun p => p.1) (fun jl : Fin (Q + 1) × Fin (Q + 1) => angularTest jl.1 jl.2)).PosDef :=
  pairing_pd K hK _ continuous_fst.continuousOn (fun _p hp => h0 ▸ hp.1.1) (fun _p hp => h0 ▸ hp.1.1) _ _

/-- If `IsCellBox K` and `K.r₁ ≠ 0`, then for every `Q : ℕ` the Gram matrix
`testInnerMatrix K (angularOffWeight K)` of the functions `angularTest j l`, `j < Q`, `l ≤ Q`,
is positive definite. The weight `(K.r₂ - p.1) / (p.1 * K.r₂)` is continuous and nonnegative on
`K.rect` and positive on the open rectangle, because `0 < K.r₁`. -/
theorem pairing_off_pd (K : CellAnalysis.CellBox) (hK : CellAnalysis.IsCellBox K) (h0 : K.r₁ ≠ 0) (Q : ℕ) :
    (testInnerMatrix K (angularOffWeight K) (fun jl : Fin Q × Fin (Q + 1) => angularTest jl.1 jl.2)).PosDef := by
  have hr1 : 0 < K.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h0)
  have hr2 : 0 < K.r₂ := hr1.trans hK.r_order.2
  refine pairing_pd K hK _ ?_ ?_ ?_ _ _
  · unfold angularOffWeight
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    exact mul_ne_zero (hr1.trans_le hp.1.1).ne' hr2.ne'
  · intro p hp
    unfold angularOffWeight
    exact div_nonneg (by linarith [hp.1.2]) (mul_nonneg (hr1.trans_le hp.1.1).le hr2.le)
  · intro p hp
    unfold angularOffWeight
    exact div_pos (by linarith [hp.1.2]) (mul_pos (hr1.trans hp.1.1) hr2)

end

end Breakdown.CellCert.CellEnergy

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellAnalysis

open MeasureTheory Matrix in
open scoped ComplexOrder in
/-- A function `P : ℝ × ℝ → ℂ` is in `polyFn d d` if and only if it is a combination
`∑ k, c k * monomial k.1 k.2` of the monomials of both degrees at most `d`, with complex
coefficients `c`. -/
theorem mem_polyFn_iff {d : ℕ} (P : ℝ × ℝ → ℂ) :
    P ∈ polyFn d d ↔ ∃ c : Fin (d + 1) × Fin (d + 1) → ℂ,
      P = fun p => ∑ k, c k * ((CellEnergy.monomial k.1 k.2 p : ℝ) : ℂ) := by
  constructor
  · rintro ⟨c', hc'⟩
    refine ⟨fun k => c' k.1 k.2, ?_⟩
    funext p
    rw [hc' p, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [CellEnergy.monomial]; push_cast; ring
  · rintro ⟨c, rfl⟩
    refine ⟨fun j l => c (j, l), fun p => ?_⟩
    dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [CellEnergy.monomial]; push_cast; ring

open MeasureTheory Set Real in
/-- For all `m`, `n`, `H` and every point `p` of `ℝ × ℝ`,
`curlGradModeSq m n H p ≤ 27 * secondModeSq m n H p`. -/
theorem curlGradModeSq_le (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    CellAnalysis.curlGradModeSq m n H p ≤ 27 * CellAnalysis.secondModeSq m n H p := by
  have e1 : CellAnalysis.curlGradModeSq m n H p = ∑ c : Fin 3, CellAnalysis.curlSq (fun a b => modeThird m n H a b c p) := by
    unfold CellAnalysis.curlGradModeSq CellAnalysis.curlSq
    exact Finset.sum_comm
  have e2 : CellAnalysis.secondModeSq m n H p = ∑ c : Fin 3, CellAnalysis.sumSq (fun a b => modeThird m n H a b c p) := by
    simp only [CellAnalysis.secondModeSq, CellAnalysis.sumSq, Fin.sum_univ_three]
    ring
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => curlSq_le _

open MeasureTheory Matrix in
open scoped ComplexOrder in
/-- Parseval's identity for the projection of a cell: for a cell box `K` with `K.r₁ ≠ 0`, bases `B` of
`K` and `F` integrable on `K.rect`, the square norm `K.normSqOn (fun _ => 1)` of `K.proj Q Q F` is
the sum of `‖B.coef K F j l‖ ^ 2` over `j, l ≤ Q`. -/
theorem proj_norm (K : CellBox) (B : CellBases) (hK : IsCellBox K) (hB : IsCellBases K B)
    (h0 : K.r₁ ≠ 0) (Q : ℕ) (F : ℝ × ℝ → ℂ) (hF : IntegrableOn F K.rect) :
    K.normSqOn (fun _ => 1) (K.proj Q Q F) = ∑ jl : Fin (Q + 1) × Fin (Q + 1), ‖B.coef K F jl.1 jl.2‖ ^ 2 := by
  classical
  have hw : ∀ r, K.lineWeight r = 1 := fun r => by simp [CellBox.lineWeight, h0]
  set b := fun i : Fin (Q + 1) × Fin (Q + 1) => CellEnergy.basisFn B i.1 i.2 with hb
  have hbc : ∀ i, Continuous (b i) := fun i => CellEnergy.basis_continuous B _ _
  have hmc : ∀ k : Fin (Q + 1) × Fin (Q + 1), Continuous (CellEnergy.monomial k.1 k.2) := fun k => by
    unfold CellEnergy.monomial; fun_prop
  set c := fun i : Fin (Q + 1) × Fin (Q + 1) => B.coef K F i.1 i.2 with hc
  set Ps := fun p => ∑ i, c i * ((b i p : ℝ) : ℂ) with hPs
  have hPsc : Continuous Ps := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (hbc i))
  have hwF : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * F p) K.rect := by simpa [hw] using hF
  have hmem : Ps ∈ CellAnalysis.polyFn Q Q := by
    have he : ∀ i, ∃ e : Fin (Q + 1) × Fin (Q + 1) → ℝ, ∑ k, e k • CellEnergy.monomial k.1 k.2 = b i := fun i =>
      (Submodule.mem_span_range_iff_exists_fun ℝ).1 (CellEnergy.basis_in_mono B Q i)
    choose e he using he
    refine (mem_polyFn_iff Ps).2 ⟨fun k => ∑ i, c i * (e i k : ℂ), ?_⟩
    funext p
    simp only [hPs]
    have : ∀ i, ((b i p : ℝ) : ℂ) = ∑ k, (e i k : ℂ) * ((CellEnergy.monomial k.1 k.2 p : ℝ) : ℂ) := by
      intro i
      rw [← he i]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; rfl
    simp only [this, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hpairlin : ∀ (P₁ P₂ T : ℝ × ℝ → ℂ), IntegrableOn (fun p => P₁ p * (starRingEnd ℂ) (T p)) K.rect →
      IntegrableOn (fun p => P₂ p * (starRingEnd ℂ) (T p)) K.rect →
      K.pairOn (fun _ => 1) (fun p => P₁ p - P₂ p) T =
        (∫ p in K.rect, P₁ p * (starRingEnd ℂ) (T p)) - ∫ p in K.rect, P₂ p * (starRingEnd ℂ) (T p) := by
    intro P₁ P₂ T h1 h2
    unfold CellBox.pairOn
    rw [← integral_sub h1 h2]
    congr 1; funext p; push_cast; ring
  have hFT : ∀ T : ℝ × ℝ → ℂ, Continuous T → IntegrableOn (fun p => F p * (starRingEnd ℂ) (T p)) K.rect :=
    fun T hT => hF.mul_continuousOn (Complex.continuous_conj.comp hT).continuousOn (rect_compact K)
  have hCT : ∀ P T : ℝ × ℝ → ℂ, Continuous P → Continuous T →
      IntegrableOn (fun p => P p * (starRingEnd ℂ) (T p)) K.rect :=
    fun P T hP hT => (hP.mul (Complex.continuous_conj.comp hT)).continuousOn.integrableOn_compact (rect_compact K)
  have hpoly_cont : ∀ T ∈ CellAnalysis.polyFn Q Q, Continuous T := by
    intro T hT
    obtain ⟨t, rfl⟩ := (mem_polyFn_iff T).1 hT
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (Complex.continuous_ofReal.comp (hmc k))
  have horth : ∀ T ∈ CellAnalysis.polyFn Q Q, K.pairOn (fun _ => 1) (fun p => F p - Ps p) T = 0 := by
    intro T hT
    have hTc := hpoly_cont T hT
    rw [hpairlin F Ps T (hFT T hTc) (hCT Ps T hPsc hTc), sub_eq_zero]
    obtain ⟨t, rfl⟩ := (mem_polyFn_iff T).1 hT
    have hpt : ∀ (P : ℝ × ℝ → ℂ) (p : ℝ × ℝ), P p * (starRingEnd ℂ) (∑ k, t k * ((CellEnergy.monomial k.1 k.2 p : ℝ) : ℂ)) =
        ∑ k, (starRingEnd ℂ) (t k) * (P p * ((CellEnergy.monomial k.1 k.2 p : ℝ) : ℂ)) := by
      intro P p
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, Complex.conj_ofReal]; ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ => ?_, integral_finsetSum _ fun k _ => ?_]
    rotate_left
    · exact ((hPsc.mul (Complex.continuous_ofReal.comp (hmc k))).continuousOn.integrableOn_compact
        (rect_compact K)).const_mul _
    · exact (hF.mul_continuousOn (Complex.continuous_ofReal.comp (hmc k)).continuousOn (rect_compact K)).const_mul _
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_const_mul]
    congr 1
    have hE := CellEnergy.expand K B hK hB Q F hwF (CellEnergy.monomial k.1 k.2) (CellEnergy.mono_span K B hB Q k.1 k.2
      (Nat.lt_succ_iff.mp k.1.2) (Nat.lt_succ_iff.mp k.2.2))
    simp only [hw, Complex.ofReal_one, one_mul] at hE
    rw [hE]
    simp only [hPs, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => ?_]
    rotate_left
    · exact ((continuous_const.mul (Complex.continuous_ofReal.comp (hbc i))).mul
        (Complex.continuous_ofReal.comp (hmc k))).continuousOn.integrableOn_compact (rect_compact K)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    simp only [mul_assoc]
    rw [integral_const_mul, ← integral_complex_ofReal]
    congr 2
    funext p
    push_cast; simp only [hb]; ring
  have hex : ∃ P ∈ CellAnalysis.polyFn Q Q, ∀ T ∈ CellAnalysis.polyFn Q Q, K.pairOn K.lineWeightFn (fun p => F p - P p) T = 0 := by
    refine ⟨Ps, hmem, fun T hT => ?_⟩
    have : K.lineWeightFn = fun _ => 1 := funext fun p => hw p.1
    rw [this]; exact horth T hT
  unfold CellBox.proj
  rw [dite_eq_left hex]
  obtain ⟨hP0mem, hP0orth⟩ := hex.choose_spec
  set P0 := hex.choose
  have hlw : K.lineWeightFn = fun _ => 1 := funext fun p => hw p.1
  rw [hlw] at hP0orth
  have hP0c := hpoly_cont P0 hP0mem
  have hDmem : (fun p => P0 p - Ps p) ∈ CellAnalysis.polyFn Q Q := by
    obtain ⟨c0, hc0⟩ := (mem_polyFn_iff P0).1 hP0mem
    obtain ⟨c1, hc1⟩ := (mem_polyFn_iff Ps).1 hmem
    refine (mem_polyFn_iff _).2 ⟨c0 - c1, ?_⟩
    funext p
    rw [hc0, hc1]
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  set D := fun p => P0 p - Ps p with hD
  have hDc : Continuous D := hP0c.sub hPsc
  have hDD : ∫ p in K.rect, D p * (starRingEnd ℂ) (D p) = 0 := by
    have h1 := horth D hDmem
    have h2 := hP0orth D hDmem
    rw [hpairlin F Ps D (hFT D hDc) (hCT Ps D hPsc hDc)] at h1
    rw [hpairlin F P0 D (hFT D hDc) (hCT P0 D hP0c hDc)] at h2
    have : ∫ p in K.rect, D p * (starRingEnd ℂ) (D p) =
        (∫ p in K.rect, P0 p * (starRingEnd ℂ) (D p)) - ∫ p in K.rect, Ps p * (starRingEnd ℂ) (D p) := by
      rw [← integral_sub (hCT P0 D hP0c hDc) (hCT Ps D hPsc hDc)]
      congr 1; funext p; simp only [hD]; ring
    rw [this]
    linear_combination h1 - h2
  have hnn : 0 ≤ᵐ[volume.restrict K.rect] fun p => ‖D p‖ ^ 2 :=
    Filter.Eventually.of_forall fun p => by positivity
  have hI : Integrable (fun p => ‖D p‖ ^ 2) (volume.restrict K.rect) :=
    (hDc.norm.pow 2).continuousOn.integrableOn_compact (rect_compact K)
  have hzero : ∫ p in K.rect, ‖D p‖ ^ 2 = 0 := by
    have : ((∫ p in K.rect, ‖D p‖ ^ 2 : ℝ) : ℂ) = ∫ p in K.rect, D p * (starRingEnd ℂ) (D p) := by
      rw [← integral_complex_ofReal]
      congr 1; funext p
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast this.trans hDD
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hI).1 hzero
  have hstep : K.normSqOn (fun _ => 1) P0 = K.normSqOn (fun _ => 1) Ps := by
    unfold CellBox.normSqOn
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    have : D p = 0 := by simpa using hp
    have : P0 p = Ps p := sub_eq_zero.1 this
    rw [this]
  rw [hstep]
  have hint : ∀ i i', IntegrableOn (fun p => (fun _ => (1 : ℝ)) p * b i p * b i' p) K.rect := fun i i' =>
    ((continuous_const.mul (hbc i)).mul (hbc i')).continuousOn.integrableOn_compact (rect_compact K)
  have h0F : ∀ i, IntegrableOn (fun p => (((fun _ => (1 : ℝ)) p : ℝ) : ℂ) * (fun _ => (0 : ℂ)) p * (b i p : ℂ)) K.rect := by
    intro i; simp
  have hN := (param_eq K (fun _ => 1) (fun _ => 0) b h0F hint c).1
  have hG : CellEnergy.testInnerMatrix K (fun _ => 1) b = 1 := by
    ext i i'
    have hval : ∫ p in K.rect, (1 : ℝ) * b i p * b i' p =
        if (i.1 : ℕ) = i'.1 ∧ (i.2 : ℕ) = i'.2 then 1 else 0 := by
      rw [← CellEnergy.orth2 K B hB i'.1 i'.2 i.1 i.2]
      congr 1; funext p; rw [hw]
    simp only [CellEnergy.testInnerMatrix, CellEnergy.rectIntegral, Matrix.one_apply, hval]
    have hii : ((i.1 : ℕ) = i'.1 ∧ (i.2 : ℕ) = i'.2) ↔ i = i' := by
      rw [Fin.val_inj, Fin.val_inj, Prod.ext_iff]
    simp only [hii]
    split_ifs <;> simp
  rw [hG, one_mulVec] at hN
  apply Complex.ofReal_injective
  rw [hN]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']

end Breakdown.CellCert.CellAnalysis

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellAnalysis

open MeasureTheory Matrix in
open scoped ENNReal ComplexOrder in
/-- For a cell box `B` (`IsCellBox B`), every `Q` and every `F : ℝ × ℝ → ℂ`, the tail norm squared
`B.tailNormSq Q F` is nonnegative. -/
theorem tailNormSq_nonneg (B : CellBox) (hB : IsCellBox B) (Q : ℕ) (F : ℝ × ℝ → ℂ) : 0 ≤ B.tailNormSq Q F := by
  unfold CellBox.tailNormSq CellBox.normSqOn
  refine setIntegral_nonneg (rect_meas B) (fun p hp => mul_nonneg ?_ (sq_nonneg _))
  simp only [CellBox.lineWeightFn, CellBox.lineWeight]
  split_ifs
  · exact fst_nonneg B hB hp
  · norm_num

end Breakdown.CellCert.CellAnalysis
