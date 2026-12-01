/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.ReductionPointwiseDefs
public import PDE.Analysis.MeasureTheory.Integral

/-!
# Given orthonormal polynomial bases extend to all degrees

## Motivation

The cell system gives the polynomial bases of a cell only up to a degree `D`: finitely many
coefficients, with their orthonormality. The cell calculus needs orthonormal bases of all
degrees. This module shows that the given bases, continued by the Gram-Schmidt family, are such
bases. It serves the analogue with fractional dissipation, in the reduction of the conditions
of one cell to finitely many tests (question `unforced`).

## The idea

Take the given polynomials `P_n` for `n ≤ D` and the members `Q_n` of the Gram-Schmidt family
for `n > D`; each has degree `n`. The family `Q` is orthonormal for the weight, and each `Q_m`
has a nonzero leading coefficient. By induction `Q_m` is then orthogonal to every monomial of
degree less than `m`, hence to every polynomial of degree less than `m`. So the pairing of
`P_n` with `Q_m` vanishes for `n ≤ D < m`, and the mixed family is orthonormal. The radial
basis uses the line weight of the cell on `[r₁, r₂]`, the height basis the weight `1` on
`[z₁, z₂]`.

## Main results

* **all** `Breakdown.CellCert.Reduction.extendBases_of`: `OrthoFamilyStatement` implies
  `ExtendBasesStatement`. That is: for a cell box `K` and bases `B₀` with `IsGivenBases K D B₀`,
  the bases `extendBases K D B₀` satisfy `IsCellBases K` (positive leading coefficients, radial
  and height polynomials orthonormal in all degrees) and agree with `B₀` up to the degree `D`.
* **general lemma** `Breakdown.CellCert.Reduction.ExtendBasesInternal.extend_orth`: for a continuous
  weight `w` on `[s, t]`, a family `cf` of rows of coefficients with nonzero leading
  coefficients that is orthonormal, and a family `cf₀` that is orthonormal in the degrees up to
  `D`: the family that takes `cf₀` for `n ≤ D` and `cf` for `n > D` is orthonormal.
* **general lemma** `Breakdown.CellCert.Reduction.ExtendBasesInternal.cross_zero`: in such a family
  the member of degree `m` is orthogonal to every polynomial of degree `n < m`.
* **general lemma** `Breakdown.CellCert.Reduction.ExtendBasesInternal.family_orth`: assume
  `OrthoFamilyStatement`. For a continuous weight `w` on `[a, b]`, `a < b`, that is nonnegative
  on `[a, b]` and positive on `(a, b)`, the coefficients of `orthoFamily w a b` have positive
  leading terms and form an orthonormal family in the sense of the lemmas above.

The module has 3 further lemmas: the integral of a weighted polynomial as a sum over its
coefficients, the value of a member of the family as a sum over its coefficients, and the
insertion of the weight `1`.

## Relations

Uses `Breakdown.CellCert.Reduction.OrthoFamilyStatement` and
`Breakdown.CellCert.Reduction.ExtendBasesStatement` of
`NavierStokes.Unforced.FracCell.ReductionPointwiseDefs`.
`NavierStokes.Unforced.FracCell.FinalChain` applies
`Breakdown.CellCert.Reduction.extendBases_of` to `Breakdown.CellCert.Reduction.orthoFamily_spec`
for the bases of each cell of the fractional cell system.

The module uses the shared lemma `PDE.Analysis.setIntegral_Icc_pow_mul_orthonormal_eq_zero` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

`OrthoFamilyStatement` is a hypothesis here; it is proved in
`NavierStokes.Unforced.FracCell.ReductionPointwiseOrthoFamily`. That the given bases are
orthonormal up to the degree `D` (`IsGivenBases`) is a hypothesis.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert Assembly CellAnalysis

namespace ExtendBasesInternal

theorem integral_sum_mul (s t : ℝ) (w g : ℝ → ℝ) (hw : Continuous w) (hg : Continuous g) (c : ℕ → ℝ)
    (n : ℕ) :
    ∫ r in Set.Icc s t, w r * (∑ i ∈ Finset.range n, c i * r ^ i) * g r =
      ∑ i ∈ Finset.range n, c i * ∫ r in Set.Icc s t, w r * r ^ i * g r := by
  have hpt : ∀ r, w r * (∑ i ∈ Finset.range n, c i * r ^ i) * g r =
      ∑ i ∈ Finset.range n, c i * (w r * r ^ i * g r) := by
    intro r
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun i _ =>
    (by fun_prop : Continuous fun r => c i * (w r * r ^ i * g r)).integrableOn_Icc)]
  exact Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)

theorem cross_zero (s t : ℝ) (w : ℝ → ℝ) (hw : Continuous w) (cf : ℕ → ℕ → ℝ)
    (hlead : ∀ n, cf n n ≠ 0)
    (horth : ∀ n m, ∫ r in Set.Icc s t, w r * (∑ i ∈ Finset.range (n + 1), cf n i * r ^ i) *
      (∑ i ∈ Finset.range (m + 1), cf m i * r ^ i) = if n = m then 1 else 0)
    (c : ℕ → ℝ) (n m : ℕ) (hnm : n < m) :
    ∫ r in Set.Icc s t, w r * (∑ i ∈ Finset.range (n + 1), c i * r ^ i) *
      (∑ i ∈ Finset.range (m + 1), cf m i * r ^ i) = 0 := by
  have e := integral_sum_mul s t w (fun r => ∑ i ∈ Finset.range (m + 1), cf m i * r ^ i) hw
    (by fun_prop) c (n + 1)
  beta_reduce at e
  rw [e]
  exact Finset.sum_eq_zero (fun i hi => by
    have hin := Finset.mem_range.mp hi
    rw [setIntegral_Icc_pow_mul_orthonormal_eq_zero s t w hw cf hlead horth m i (by omega), mul_zero])

theorem extend_orth (s t : ℝ) (w : ℝ → ℝ) (hw : Continuous w) (cf₀ cf : ℕ → ℕ → ℝ) (D : ℕ)
    (hlead : ∀ n, cf n n ≠ 0)
    (horth : ∀ n m, ∫ r in Set.Icc s t, w r * (∑ i ∈ Finset.range (n + 1), cf n i * r ^ i) *
      (∑ i ∈ Finset.range (m + 1), cf m i * r ^ i) = if n = m then 1 else 0)
    (hst : ∀ n ≤ D, ∀ m ≤ D, ∫ r in Set.Icc s t, w r * (∑ i ∈ Finset.range (n + 1), cf₀ n i * r ^ i) *
      (∑ i ∈ Finset.range (m + 1), cf₀ m i * r ^ i) = if n = m then 1 else 0) (n m : ℕ) :
    ∫ r in Set.Icc s t, w r * (∑ i ∈ Finset.range (n + 1), (if n ≤ D then cf₀ n i else cf n i) * r ^ i) *
      (∑ i ∈ Finset.range (m + 1), (if m ≤ D then cf₀ m i else cf m i) * r ^ i) =
        if n = m then 1 else 0 := by
  by_cases hn : n ≤ D <;> by_cases hm : m ≤ D <;> simp only [hn, hm, ↓reduceIte]
  · exact hst n hn m hm
  · rw [ite_eq_right (by omega)]
    exact cross_zero s t w hw cf hlead horth (cf₀ n) n m (by omega)
  · rw [ite_eq_right (by omega)]
    calc _ = ∫ r in Set.Icc s t, w r * (∑ i ∈ Finset.range (m + 1), cf₀ m i * r ^ i) *
          (∑ i ∈ Finset.range (n + 1), cf n i * r ^ i) := by
          congr 1
          funext r
          ring
      _ = 0 := cross_zero s t w hw cf hlead horth (cf₀ m) m n (by omega)
  · exact horth n m

theorem eval_family (w : ℝ → ℝ) (a b : ℝ) (hd : ∀ n, (orthoFamily w a b n).natDegree = n) (n : ℕ)
    (x : ℝ) : (orthoFamily w a b n).eval x =
      ∑ i ∈ Finset.range (n + 1), (orthoFamily w a b n).coeff i * x ^ i := by
  rw [Polynomial.eval_eq_sum_range, hd n]

theorem family_orth (h : OrthoFamilyStatement) (w : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hw : Continuous w)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ w x) (hpos : ∀ x ∈ Set.Ioo a b, 0 < w x) :
    (∀ n, 0 < (orthoFamily w a b n).coeff n) ∧
      ∀ n m, ∫ r in Set.Icc a b, w r * (∑ i ∈ Finset.range (n + 1), (orthoFamily w a b n).coeff i * r ^ i) *
        (∑ i ∈ Finset.range (m + 1), (orthoFamily w a b m).coeff i * r ^ i) = if n = m then 1 else 0 := by
  have hS := h w a b hab hw.measurable hnn hpos hw.continuousOn
  refine ⟨fun n => (hS n).2.1, fun n m => ?_⟩
  have e := (hS n).2.2 m
  unfold polyPair at e
  simp only [eval_family w a b (fun k => (hS k).1)] at e
  exact e

theorem weight_one_eq (s t : ℝ) (f g : ℝ → ℝ) :
    ∫ z in Set.Icc s t, f z * g z = ∫ z in Set.Icc s t, (fun _ => (1 : ℝ)) z * f z * g z := by
  simp only [one_mul]

end ExtendBasesInternal

open ExtendBasesInternal in
theorem extendBases_of (h : OrthoFamilyStatement) : ExtendBasesStatement := by
  intro K D B₀ hK hB
  obtain ⟨⟨hr0, hr12⟩, ⟨hz0, hz12⟩⟩ := hK
  have hwc : Continuous K.lineWeight := by
    unfold CellBox.lineWeight
    split_ifs <;> fun_prop
  have hR := family_orth h K.lineWeight K.r₁ K.r₂ hr12 hwc
    (fun x hx => by
      unfold CellBox.lineWeight
      split_ifs with h0
      · linarith [hx.1]
      · norm_num)
    (fun x hx => by
      unfold CellBox.lineWeight
      split_ifs with h0
      · linarith [hx.1]
      · norm_num)
  have hZ := family_orth h (fun _ => 1) K.z₁ K.z₂ hz12 continuous_const (fun _ _ => zero_le_one)
    (fun _ _ => one_pos)
  refine ⟨⟨fun j => ?_, fun l => ?_, fun j j' => ?_, fun l l' => ?_⟩, fun j hj i => ?_, fun l hl i => ?_⟩
  · show 0 < (if j ≤ D then B₀.radialCoef j j else (canonicalBases K).radialCoef j j)
    split_ifs with hj
    · exact hB.radial_leading j hj
    · exact hR.1 j
  · show 0 < (if l ≤ D then B₀.heightCoef l l else (canonicalBases K).heightCoef l l)
    split_ifs with hl
    · exact hB.height_leading l hl
    · exact hZ.1 l
  · exact extend_orth K.r₁ K.r₂ K.lineWeight hwc B₀.radialCoef
      (fun n i => (orthoFamily K.lineWeight K.r₁ K.r₂ n).coeff i) D (fun n => (hR.1 n).ne') hR.2
      (fun n hn m hm => hB.radial_orthonormal n hn m hm) j j'
  · refine (weight_one_eq K.z₁ K.z₂ ((extendBases K D B₀).heightPoly l)
      ((extendBases K D B₀).heightPoly l')).trans ?_
    exact extend_orth K.z₁ K.z₂ (fun _ => 1) continuous_const B₀.heightCoef
      (fun n i => (orthoFamily (fun _ => 1) K.z₁ K.z₂ n).coeff i) D (fun n => (hZ.1 n).ne') hZ.2
      (fun n hn m hm => (weight_one_eq K.z₁ K.z₂ (B₀.heightPoly n) (B₀.heightPoly m)).symm.trans
        (hB.height_orthonormal n hn m hm)) l l'
  · show (if j ≤ D then B₀.radialCoef j i else (canonicalBases K).radialCoef j i) = B₀.radialCoef j i
    exact ite_eq_left hj
  · show (if l ≤ D then B₀.heightCoef l i else (canonicalBases K).heightCoef l i) = B₀.heightCoef l i
    exact ite_eq_left hl

end Reduction

end CellCert

end Breakdown
