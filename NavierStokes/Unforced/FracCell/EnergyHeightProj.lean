/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StEnergyProof
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import PDE.Analysis.Scalar.Sums
public import PDE.Analysis.Scalar.Definitions
public import PDE.Analysis.Scalar.TriangularPolynomials

/-!
# The projection on tensor polynomials in an orthonormal basis, at every point

The low part of a mode on a cell is its projection on the polynomials of degree at most `Q` in `r`
and in `z`, defined by an orthogonality property.
`Breakdown.CellCert.CellEnergy.HeightProj.proj_eq_basis` shows, for cell bases `B`, that
`K.proj Q Q F = ∑_{j, l ≤ Q} B.coef K F j l · basisFn B j l` at every point. The hypothesis is that
the line weight times `t(r) s(z) F` is integrable on the rectangle for all continuous `t`, `s`.
`NavierStokes.Unforced.FracCell.EnergyHeight` and eight other modules use the lemma.

## Motivation

The low part of a mode on a cell is the projection on polynomials of degree at most `Q` in
`r` and in `z`. The forms of a cell are written in the coefficients of an orthonormal basis.
This module proves that the projection is the sum of the coefficients times the basis
functions, as functions, and that the remainder is orthogonal to the polynomials. It serves
the analogue with fractional dissipation, in the bound of one cell; the cell layer of the
unforced equations also reaches it (question `unforced`).

## The idea

Take two triangular families of real polynomials, `ρ_j` of degree `j` in `r` and `η_l` of
degree `l` in `z`, with leading coefficients different from zero, orthonormal on `[a₁, a₂]`
for a continuous weight and on `[b₁, b₂]` for the weight one. The products `ρ_j(r) η_l(z)`
are orthonormal on the rectangle, and they span the polynomials of degree at most `Q` in each
variable, because every power is a combination of the first polynomials of a triangular
family. Let `F` be integrable against the weight times products of continuous functions. The
sum `P₀` of its coefficients times the basis functions is a polynomial, and `F - P₀` is
orthogonal to all such polynomials. The projection is defined as a chosen polynomial with
this property; two such polynomials agree. The module proves this for general families and
then for the bases of a cell.

## Main results

* **general lemma** `Breakdown.CellCert.CellEnergy.HeightProj.proj_eq_basis`: for cell bases `B` of
  `K` and `F` such that the line weight times `t(r) s(z) F` is integrable on the rectangle
  for all continuous `t`, `s`: `K.proj Q Q F = ∑_{j, l ≤ Q} B.coef K F j l · ρ_j(r) η_l(z)`
  at every point.
* **general lemma** `Breakdown.CellCert.CellEnergy.HeightProj.proj_orth`: under the same hypothesis,
  `F` minus that sum is orthogonal, for the line weight, to every polynomial of degree at
  most `Q` in each variable.
* **definition** `PDE.Analysis.triPoly` (in `PDE.Analysis.Scalar.Definitions`),
  `Breakdown.CellCert.CellEnergy.HeightProj.bas`: a polynomial `∑_{k ≤ j} co(j, k) x^k` of a
  triangular family, and the product of two of them.
* **general lemma** `Breakdown.CellCert.CellEnergy.HeightProj.span_mem`,
  `Breakdown.CellCert.CellEnergy.HeightProj.ortho2`: a polynomial of degree at most `Q` in
  each variable is a combination of the products, and the products are orthonormal.
* **general lemma** `Breakdown.CellCert.CellEnergy.HeightProj.proj_eq`,
  `Breakdown.CellCert.CellEnergy.HeightProj.orth_gen`: the two statements for general
  families, intervals and weight.

The module has 9 further declarations: the general polynomial class, pairing, projection and
coefficient, and lemmas on finite sums.

## Relations

The projection and the pairing of a cell are defined in
`NavierStokes.Unforced.FracCell.CellDataDefs`, the bases in
`NavierStokes.Unforced.FracCell.StatementDefs`. Nine modules use the first lemma, among them
`NavierStokes.Unforced.FracCell.EnergyHeight`, `NavierStokes.Unforced.FracCell.EnergyRadialParts`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialTailsModes` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowResolved`.

The module uses the shared lemma `Breakdown.CellCert.CellAnalysis.lineWeight_cont` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

The module uses the shared lemmas `PDE.Analysis.pow_eq_sum_mul_triPoly` of
`PDE.Analysis.Scalar.TriangularPolynomials`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellEnergy.HeightProj

open CellAnalysis

def pairOnG (S : Set (ℝ × ℝ)) (m : ℝ × ℝ → ℝ) (F P : ℝ × ℝ → ℂ) : ℂ :=
  ∫ p in S, (m p : ℂ) * F p * (starRingEnd ℂ) (P p)

open Classical in
def projG (S : Set (ℝ × ℝ)) (m : ℝ × ℝ → ℝ) (d d' : ℕ) (F : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  if h : ∃ P ∈ CellAnalysis.polyFn d d', ∀ T ∈ CellAnalysis.polyFn d d', pairOnG S m (fun p => F p - P p) T = 0
  then h.choose else 0

variable (rc hc : ℕ → ℕ → ℝ)

def bas (j l : ℕ) (p : ℝ × ℝ) : ℝ := triPoly rc j p.1 * triPoly hc l p.2

theorem bas_mem {Q j l : ℕ} (hj : j ≤ Q) (hl : l ≤ Q) :
    (fun p => ((bas rc hc j l p : ℝ) : ℂ)) ∈ CellAnalysis.polyFn Q Q := by
  refine ⟨fun i k => (((if (i : ℕ) ≤ j then rc j i else 0) * (if (k : ℕ) ≤ l then hc l k else 0) : ℝ) : ℂ), ?_⟩
  intro p
  show ((bas rc hc j l p : ℝ) : ℂ) = _
  simp only [bas]
  rw [triPoly_eq_sum_fin rc hj, triPoly_eq_sum_fin hc hl, Finset.sum_mul_sum]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

theorem span_mem (hr : ∀ j, rc j j ≠ 0) (hh : ∀ j, hc j j ≠ 0) {Q : ℕ} {T : ℝ × ℝ → ℂ} (hT : T ∈ CellAnalysis.polyFn Q Q) :
    ∃ e : Fin (Q + 1) → Fin (Q + 1) → ℂ, ∀ p, T p = ∑ j, ∑ l, e j l * ((bas rc hc j l p : ℝ) : ℂ) := by
  obtain ⟨c, hc'⟩ := hT
  choose a ha using fun i : Fin (Q + 1) => pow_eq_sum_mul_triPoly rc hr Q i (by omega)
  choose b hb using fun k : Fin (Q + 1) => pow_eq_sum_mul_triPoly hc hh Q k (by omega)
  refine ⟨fun j l => ∑ i, ∑ k, c i k * (a i j : ℂ) * (b k l : ℂ), ?_⟩
  intro p
  rw [hc' p]
  have e1 : ∀ i : Fin (Q + 1), ((p.1 : ℂ) ^ (i : ℕ)) = ∑ j, (a i j : ℂ) * (triPoly rc j p.1 : ℂ) := by
    intro i; rw [← Complex.ofReal_pow, ha i p.1]; push_cast; rfl
  have e2 : ∀ k : Fin (Q + 1), ((p.2 : ℂ) ^ (k : ℕ)) = ∑ l, (b k l : ℂ) * (triPoly hc l p.2 : ℂ) := by
    intro k; rw [← Complex.ofReal_pow, hb k p.2]; push_cast; rfl
  set X : Fin (Q + 1) → Fin (Q + 1) → Fin (Q + 1) → Fin (Q + 1) → ℂ :=
    fun i k j l => c i k * (a i j : ℂ) * (b k l : ℂ) * ((triPoly rc j p.1 : ℂ) * (triPoly hc l p.2 : ℂ)) with hX
  have h1 : ∀ i k, c i k * (∑ j, (a i j : ℂ) * (triPoly rc j p.1 : ℂ)) * (∑ l, (b k l : ℂ) * (triPoly hc l p.2 : ℂ))
      = ∑ j, ∑ l, X i k j l := by
    intro i k
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [hX]; ring
  have h2 : ∀ j l, (∑ i, ∑ k, c i k * (a i j : ℂ) * (b k l : ℂ)) * ((bas rc hc j l p : ℝ) : ℂ)
      = ∑ i, ∑ k, X i k j l := by
    intro j l
    simp only [bas, Complex.ofReal_mul, Finset.sum_mul, hX]
  simp only [e1, e2, h1, h2]
  calc ∑ i, ∑ k, ∑ j, ∑ l, X i k j l = ∑ i, ∑ j, ∑ l, ∑ k, X i k j l := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = ∑ j, ∑ l, ∑ i, ∑ k, X i k j l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)

theorem sum_mem_poly {ι : Type} [Fintype ι] {d d' : ℕ} (e : ι → ℂ) (f : ι → ℝ × ℝ → ℂ)
    (hf : ∀ x, f x ∈ CellAnalysis.polyFn d d') : (fun p => ∑ x, e x * f x p) ∈ CellAnalysis.polyFn d d' := by
  choose c hc using hf
  refine ⟨fun j l => ∑ x, e x * c x j l, fun p => ?_⟩
  simp only [hc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

variable (rc hc : ℕ → ℕ → ℝ) (a₁ a₂ b₁ b₂ : ℝ) (lw : ℝ → ℝ)

theorem ortho2
    (hor : ∀ j j', ∫ r in Set.Icc a₁ a₂, lw r * triPoly rc j r * triPoly rc j' r = if j = j' then 1 else 0)
    (hoz : ∀ l l', ∫ z in Set.Icc b₁ b₂, triPoly hc l z * triPoly hc l' z = if l = l' then 1 else 0)
    (j l j' l' : ℕ) :
    ∫ p in Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂, (lw p.1 : ℂ) * ((bas rc hc j l p : ℝ) : ℂ) * ((bas rc hc j' l' p : ℝ) : ℂ)
      = if j = j' ∧ l = l' then 1 else 0 := by
  have e : ∀ p : ℝ × ℝ, (lw p.1 : ℂ) * ((bas rc hc j l p : ℝ) : ℂ) * ((bas rc hc j' l' p : ℝ) : ℂ)
      = (((lw p.1 * triPoly rc j p.1 * triPoly rc j' p.1) * (triPoly hc l p.2 * triPoly hc l' p.2) : ℝ) : ℂ) := by
    intro p; simp only [bas]; push_cast; ring
  simp_rw [e]
  rw [integral_complex_ofReal, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (f := fun r => lw r * triPoly rc j r * triPoly rc j' r)
      (g := fun z => triPoly hc l z * triPoly hc l' z), hor, hoz]
  split_ifs <;> simp_all

variable (rc hc : ℕ → ℕ → ℝ) (a₁ a₂ b₁ b₂ : ℝ) (lw : ℝ → ℝ)

def coefG (F : ℝ × ℝ → ℂ) (j l : ℕ) : ℂ :=
  ∫ p in Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂, (lw p.1 : ℂ) * F p * ((bas rc hc j l p : ℝ) : ℂ)

theorem proj_eq (hr : ∀ j, rc j j ≠ 0) (hh : ∀ j, hc j j ≠ 0) (hlw : Continuous lw)
    (hor : ∀ j j', ∫ r in Set.Icc a₁ a₂, lw r * triPoly rc j r * triPoly rc j' r = if j = j' then 1 else 0)
    (hoz : ∀ l l', ∫ z in Set.Icc b₁ b₂, triPoly hc l z * triPoly hc l' z = if l = l' then 1 else 0)
    (Q : ℕ) (F : ℝ × ℝ → ℂ)
    (hF : ∀ t s : ℝ → ℝ, Continuous t → Continuous s →
      IntegrableOn (fun p => ((lw p.1 * t p.1 * s p.2 : ℝ) : ℂ) * F p) (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂)) :
    projG (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) (fun p => lw p.1) Q Q F
      = fun p => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), coefG rc hc a₁ a₂ b₁ b₂ lw F j l * ((bas rc hc j l p : ℝ) : ℂ) := by
  set S := Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂ with hS
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcb : ∀ j l, Continuous (fun p : ℝ × ℝ => bas rc hc j l p) := by
    intro j l; unfold bas
    exact ((continuous_triPoly rc j).comp continuous_fst).mul ((continuous_triPoly hc l).comp continuous_snd)
  have hFb : ∀ j l, IntegrableOn (fun p => (lw p.1 : ℂ) * F p * ((bas rc hc j l p : ℝ) : ℂ)) S := by
    intro j l
    refine (hF (fun r => triPoly rc j r) (fun z => triPoly hc l z) (continuous_triPoly rc j)
      (continuous_triPoly hc l)).congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
    simp only [bas]; push_cast; ring
  have hbb : ∀ j l j' l', IntegrableOn
      (fun p => (lw p.1 : ℂ) * ((bas rc hc j' l' p : ℝ) : ℂ) * ((bas rc hc j l p : ℝ) : ℂ)) S := by
    intro j l j' l'
    refine ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn ?_)
    have := hcb j l; have := hcb j' l'
    fun_prop
  have hinner : ∀ e : Fin (Q + 1) → Fin (Q + 1) → ℂ, ∀ j l : Fin (Q + 1),
      ∫ p in S, (lw p.1 : ℂ) * (∑ j' : Fin (Q + 1), ∑ l' : Fin (Q + 1), e j' l' * ((bas rc hc j' l' p : ℝ) : ℂ))
        * ((bas rc hc j l p : ℝ) : ℂ) = e j l := by
    intro e j l
    have h1 : ∀ p : ℝ × ℝ, (lw p.1 : ℂ) * (∑ j' : Fin (Q + 1), ∑ l' : Fin (Q + 1), e j' l' * ((bas rc hc j' l' p : ℝ) : ℂ))
        * ((bas rc hc j l p : ℝ) : ℂ) = ∑ j' : Fin (Q + 1), ∑ l' : Fin (Q + 1),
          e j' l' * ((lw p.1 : ℂ) * ((bas rc hc j' l' p : ℝ) : ℂ) * ((bas rc hc j l p : ℝ) : ℂ)) := by
      intro p; simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    simp_rw [h1]
    rw [integral_finsetSum]
    swap
    · intro j' _; exact integrable_finsetSum _ (fun l' _ => (hbb j l j' l').const_mul _)
    have h2 : ∀ j' : Fin (Q + 1), ∫ p in S, ∑ l' : Fin (Q + 1),
        e j' l' * ((lw p.1 : ℂ) * ((bas rc hc j' l' p : ℝ) : ℂ) * ((bas rc hc j l p : ℝ) : ℂ))
        = ∑ l' : Fin (Q + 1), e j' l' * (if (j' : ℕ) = j ∧ (l' : ℕ) = l then 1 else 0) := by
      intro j'
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl (fun l' _ => ?_)
        rw [integral_const_mul, ortho2 rc hc a₁ a₂ b₁ b₂ lw hor hoz]
      · intro l' _; exact (hbb j l j' l').const_mul _
    simp_rw [h2]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hb; simp [Fin.val_eq_val, hb]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero (fun l' _ => ?_)
      simp [Fin.val_eq_val, hb]
    · simp
  have hpair : ∀ f : ℝ × ℝ → ℂ, (∀ j l : Fin (Q + 1), IntegrableOn
      (fun p => (lw p.1 : ℂ) * f p * ((bas rc hc j l p : ℝ) : ℂ)) S) →
      ∀ e : Fin (Q + 1) → Fin (Q + 1) → ℂ,
      pairOnG S (fun p => lw p.1) f (fun p => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), e j l * ((bas rc hc j l p : ℝ) : ℂ))
        = ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), (starRingEnd ℂ) (e j l) *
          ∫ p in S, (lw p.1 : ℂ) * f p * ((bas rc hc j l p : ℝ) : ℂ) := by
    intro f hf e
    unfold pairOnG
    have h1 : ∀ p : ℝ × ℝ, ((lw p.1 : ℝ) : ℂ) * f p * (starRingEnd ℂ)
        (∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), e j l * ((bas rc hc j l p : ℝ) : ℂ))
        = ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), (starRingEnd ℂ) (e j l) *
          ((lw p.1 : ℂ) * f p * ((bas rc hc j l p : ℝ) : ℂ)) := by
      intro p
      simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    simp_rw [h1]
    rw [integral_finsetSum]
    swap
    · intro j _; exact integrable_finsetSum _ (fun l _ => (hf j l).const_mul _)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [integral_const_mul]
    · intro l _; exact (hf j l).const_mul _
  set P : ℝ × ℝ → ℂ := fun p => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1),
    coefG rc hc a₁ a₂ b₁ b₂ lw F j l * ((bas rc hc j l p : ℝ) : ℂ) with hP
  have hPmem : P ∈ CellAnalysis.polyFn Q Q := by
    have := sum_mem_poly (d := Q) (d' := Q) (fun x : Fin (Q + 1) × Fin (Q + 1) => coefG rc hc a₁ a₂ b₁ b₂ lw F x.1 x.2)
      (fun x p => ((bas rc hc x.1 x.2 p : ℝ) : ℂ)) (fun x => bas_mem rc hc (by omega) (by omega))
    simpa only [hP, Fintype.sum_prod_type] using this
  have hPb : ∀ j l : Fin (Q + 1), IntegrableOn (fun p => (lw p.1 : ℂ) * P p * ((bas rc hc j l p : ℝ) : ℂ)) S := by
    intro j l
    refine ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn ?_)
    have := hcb j l
    have : Continuous P := by
      simp only [hP]
      refine continuous_finsetSum _ (fun j _ => continuous_finsetSum _ (fun l _ => ?_))
      have := hcb j l
      fun_prop
    fun_prop
  have hsubF : ∀ g : ℝ × ℝ → ℂ, (∀ j l : Fin (Q + 1), IntegrableOn
      (fun p => (lw p.1 : ℂ) * g p * ((bas rc hc j l p : ℝ) : ℂ)) S) → ∀ j l : Fin (Q + 1),
      ∫ p in S, (lw p.1 : ℂ) * (F p - g p) * ((bas rc hc j l p : ℝ) : ℂ)
        = coefG rc hc a₁ a₂ b₁ b₂ lw F j l - ∫ p in S, (lw p.1 : ℂ) * g p * ((bas rc hc j l p : ℝ) : ℂ) := by
    intro g hg j l
    rw [coefG, ← integral_sub (hFb j l) (hg j l)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    ring
  have hsubI : ∀ g : ℝ × ℝ → ℂ, (∀ j l : Fin (Q + 1), IntegrableOn
      (fun p => (lw p.1 : ℂ) * g p * ((bas rc hc j l p : ℝ) : ℂ)) S) → ∀ j l : Fin (Q + 1),
      IntegrableOn (fun p => (lw p.1 : ℂ) * (F p - g p) * ((bas rc hc j l p : ℝ) : ℂ)) S := by
    intro g hg j l
    refine ((hFb j l).sub (hg j l)).congr_fun (fun p _ => by simp only [Pi.sub_apply]; ring)
      (measurableSet_Icc.prod measurableSet_Icc)
  have horth : ∀ T ∈ CellAnalysis.polyFn Q Q, pairOnG S (fun p => lw p.1) (fun p => F p - P p) T = 0 := by
    intro T hT
    obtain ⟨e, he⟩ := span_mem rc hc hr hh hT
    have hT' : T = fun p => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), e j l * ((bas rc hc j l p : ℝ) : ℂ) := funext he
    rw [hT', hpair _ (hsubI P hPb) e]
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun l _ => ?_))
    rw [hsubF P hPb j l, hP, hinner]
    simp
  have hex : ∃ P' ∈ CellAnalysis.polyFn Q Q, ∀ T ∈ CellAnalysis.polyFn Q Q, pairOnG S (fun p => lw p.1) (fun p => F p - P' p) T = 0 :=
    ⟨P, hPmem, horth⟩
  unfold projG
  rw [dite_eq_left hex]
  obtain ⟨hmem, hort⟩ := hex.choose_spec
  obtain ⟨e, he⟩ := span_mem rc hc hr hh hmem
  have hchoose : hex.choose = fun p => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), e j l * ((bas rc hc j l p : ℝ) : ℂ) :=
    funext he
  have hcb' : ∀ j l : Fin (Q + 1), IntegrableOn
      (fun p => (lw p.1 : ℂ) * hex.choose p * ((bas rc hc j l p : ℝ) : ℂ)) S := by
    intro j l
    rw [hchoose]
    refine ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn ?_)
    have := hcb j l
    have : Continuous (fun p => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), e j l * ((bas rc hc j l p : ℝ) : ℂ)) := by
      refine continuous_finsetSum _ (fun j _ => continuous_finsetSum _ (fun l _ => ?_))
      have := hcb j l
      fun_prop
    fun_prop
  have hej : ∀ j l : Fin (Q + 1), e j l = coefG rc hc a₁ a₂ b₁ b₂ lw F j l := by
    intro j l
    have h0 := hort (fun p => ((bas rc hc j l p : ℝ) : ℂ)) (bas_mem rc hc (by omega) (by omega))
    have h0' : ∫ p in S, (lw p.1 : ℂ) * (F p - hex.choose p) * ((bas rc hc j l p : ℝ) : ℂ) = 0 := by
      refine Eq.trans ?_ h0
      unfold pairOnG
      refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
      simp [Complex.conj_ofReal]
    rw [hsubF _ hcb' j l, hchoose, hinner] at h0'
    have h0 := h0'
    exact (sub_eq_zero.mp h0).symm
  rw [hchoose]
  funext p
  simp only [hej]
  rfl

theorem orth_gen (hr : ∀ j, rc j j ≠ 0) (hh : ∀ j, hc j j ≠ 0) (hlw : Continuous lw)
    (hor : ∀ j j', ∫ r in Set.Icc a₁ a₂, lw r * triPoly rc j r * triPoly rc j' r = if j = j' then 1 else 0)
    (hoz : ∀ l l', ∫ z in Set.Icc b₁ b₂, triPoly hc l z * triPoly hc l' z = if l = l' then 1 else 0)
    (Q : ℕ) (F : ℝ × ℝ → ℂ)
    (hF : ∀ t s : ℝ → ℝ, Continuous t → Continuous s →
      IntegrableOn (fun p => ((lw p.1 * t p.1 * s p.2 : ℝ) : ℂ) * F p) (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂)) :
    ∀ T ∈ CellAnalysis.polyFn Q Q, pairOnG (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) (fun p => lw p.1)
      (fun p => F p - ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), coefG rc hc a₁ a₂ b₁ b₂ lw F j l * ((bas rc hc j l p : ℝ) : ℂ)) T = 0 := by
  set S := Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂ with hS
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcb : ∀ j l, Continuous (fun p : ℝ × ℝ => bas rc hc j l p) := by
    intro j l; unfold bas
    exact ((continuous_triPoly rc j).comp continuous_fst).mul ((continuous_triPoly hc l).comp continuous_snd)
  have hFb : ∀ j l, IntegrableOn (fun p => (lw p.1 : ℂ) * F p * ((bas rc hc j l p : ℝ) : ℂ)) S := by
    intro j l
    refine (hF (fun r => triPoly rc j r) (fun z => triPoly hc l z) (continuous_triPoly rc j)
      (continuous_triPoly hc l)).congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
    simp only [bas]; push_cast; ring
  have hbb : ∀ j l j' l', IntegrableOn
      (fun p => (lw p.1 : ℂ) * ((bas rc hc j' l' p : ℝ) : ℂ) * ((bas rc hc j l p : ℝ) : ℂ)) S := by
    intro j l j' l'
    refine ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn ?_)
    have := hcb j l; have := hcb j' l'
    fun_prop
  have hinner : ∀ e : Fin (Q + 1) → Fin (Q + 1) → ℂ, ∀ j l : Fin (Q + 1),
      ∫ p in S, (lw p.1 : ℂ) * (∑ j' : Fin (Q + 1), ∑ l' : Fin (Q + 1), e j' l' * ((bas rc hc j' l' p : ℝ) : ℂ))
        * ((bas rc hc j l p : ℝ) : ℂ) = e j l := by
    intro e j l
    have h1 : ∀ p : ℝ × ℝ, (lw p.1 : ℂ) * (∑ j' : Fin (Q + 1), ∑ l' : Fin (Q + 1), e j' l' * ((bas rc hc j' l' p : ℝ) : ℂ))
        * ((bas rc hc j l p : ℝ) : ℂ) = ∑ j' : Fin (Q + 1), ∑ l' : Fin (Q + 1),
          e j' l' * ((lw p.1 : ℂ) * ((bas rc hc j' l' p : ℝ) : ℂ) * ((bas rc hc j l p : ℝ) : ℂ)) := by
      intro p; simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    simp_rw [h1]
    rw [integral_finsetSum]
    swap
    · intro j' _; exact integrable_finsetSum _ (fun l' _ => (hbb j l j' l').const_mul _)
    have h2 : ∀ j' : Fin (Q + 1), ∫ p in S, ∑ l' : Fin (Q + 1),
        e j' l' * ((lw p.1 : ℂ) * ((bas rc hc j' l' p : ℝ) : ℂ) * ((bas rc hc j l p : ℝ) : ℂ))
        = ∑ l' : Fin (Q + 1), e j' l' * (if (j' : ℕ) = j ∧ (l' : ℕ) = l then 1 else 0) := by
      intro j'
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl (fun l' _ => ?_)
        rw [integral_const_mul, ortho2 rc hc a₁ a₂ b₁ b₂ lw hor hoz]
      · intro l' _; exact (hbb j l j' l').const_mul _
    simp_rw [h2]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hb; simp [Fin.val_eq_val, hb]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero (fun l' _ => ?_)
      simp [Fin.val_eq_val, hb]
    · simp
  have hpair : ∀ f : ℝ × ℝ → ℂ, (∀ j l : Fin (Q + 1), IntegrableOn
      (fun p => (lw p.1 : ℂ) * f p * ((bas rc hc j l p : ℝ) : ℂ)) S) →
      ∀ e : Fin (Q + 1) → Fin (Q + 1) → ℂ,
      pairOnG S (fun p => lw p.1) f (fun p => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), e j l * ((bas rc hc j l p : ℝ) : ℂ))
        = ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), (starRingEnd ℂ) (e j l) *
          ∫ p in S, (lw p.1 : ℂ) * f p * ((bas rc hc j l p : ℝ) : ℂ) := by
    intro f hf e
    unfold pairOnG
    have h1 : ∀ p : ℝ × ℝ, ((lw p.1 : ℝ) : ℂ) * f p * (starRingEnd ℂ)
        (∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), e j l * ((bas rc hc j l p : ℝ) : ℂ))
        = ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), (starRingEnd ℂ) (e j l) *
          ((lw p.1 : ℂ) * f p * ((bas rc hc j l p : ℝ) : ℂ)) := by
      intro p
      simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    simp_rw [h1]
    rw [integral_finsetSum]
    swap
    · intro j _; exact integrable_finsetSum _ (fun l _ => (hf j l).const_mul _)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [integral_const_mul]
    · intro l _; exact (hf j l).const_mul _
  set P : ℝ × ℝ → ℂ := fun p => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1),
    coefG rc hc a₁ a₂ b₁ b₂ lw F j l * ((bas rc hc j l p : ℝ) : ℂ) with hP
  have hPmem : P ∈ CellAnalysis.polyFn Q Q := by
    have := sum_mem_poly (d := Q) (d' := Q) (fun x : Fin (Q + 1) × Fin (Q + 1) => coefG rc hc a₁ a₂ b₁ b₂ lw F x.1 x.2)
      (fun x p => ((bas rc hc x.1 x.2 p : ℝ) : ℂ)) (fun x => bas_mem rc hc (by omega) (by omega))
    simpa only [hP, Fintype.sum_prod_type] using this
  have hPb : ∀ j l : Fin (Q + 1), IntegrableOn (fun p => (lw p.1 : ℂ) * P p * ((bas rc hc j l p : ℝ) : ℂ)) S := by
    intro j l
    refine ContinuousOn.integrableOn_compact hSc (Continuous.continuousOn ?_)
    have := hcb j l
    have : Continuous P := by
      simp only [hP]
      refine continuous_finsetSum _ (fun j _ => continuous_finsetSum _ (fun l _ => ?_))
      have := hcb j l
      fun_prop
    fun_prop
  have hsubF : ∀ g : ℝ × ℝ → ℂ, (∀ j l : Fin (Q + 1), IntegrableOn
      (fun p => (lw p.1 : ℂ) * g p * ((bas rc hc j l p : ℝ) : ℂ)) S) → ∀ j l : Fin (Q + 1),
      ∫ p in S, (lw p.1 : ℂ) * (F p - g p) * ((bas rc hc j l p : ℝ) : ℂ)
        = coefG rc hc a₁ a₂ b₁ b₂ lw F j l - ∫ p in S, (lw p.1 : ℂ) * g p * ((bas rc hc j l p : ℝ) : ℂ) := by
    intro g hg j l
    rw [coefG, ← integral_sub (hFb j l) (hg j l)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    ring
  have hsubI : ∀ g : ℝ × ℝ → ℂ, (∀ j l : Fin (Q + 1), IntegrableOn
      (fun p => (lw p.1 : ℂ) * g p * ((bas rc hc j l p : ℝ) : ℂ)) S) → ∀ j l : Fin (Q + 1),
      IntegrableOn (fun p => (lw p.1 : ℂ) * (F p - g p) * ((bas rc hc j l p : ℝ) : ℂ)) S := by
    intro g hg j l
    refine ((hFb j l).sub (hg j l)).congr_fun (fun p _ => by simp only [Pi.sub_apply]; ring)
      (measurableSet_Icc.prod measurableSet_Icc)
  have horth : ∀ T ∈ CellAnalysis.polyFn Q Q, pairOnG S (fun p => lw p.1) (fun p => F p - P p) T = 0 := by
    intro T hT
    obtain ⟨e, he⟩ := span_mem rc hc hr hh hT
    have hT' : T = fun p => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), e j l * ((bas rc hc j l p : ℝ) : ℂ) := funext he
    rw [hT', hpair _ (hsubI P hPb) e]
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun l _ => ?_))
    rw [hsubF P hPb j l, hP, hinner]
    simp
  exact horth

/-- For cell bases `B` of a cell box `K`, the projection `K.proj Q Q F` is the sum
`∑_{j, l ≤ Q} B.coef K F j l · basisFn B j l` at every point. The hypothesis on `F` is that the line
weight times `t(r) s(z) F` is integrable on the rectangle for all continuous `t`, `s`. -/
theorem proj_eq_basis (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (Q : ℕ) (F : ℝ × ℝ → ℂ)
    (hF : ∀ t s : ℝ → ℝ, Continuous t → Continuous s →
      IntegrableOn (fun p => ((K.lineWeight p.1 * t p.1 * s p.2 : ℝ) : ℂ) * F p) K.rect) :
    K.proj Q Q F = fun p => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), B.coef K F j l * ((basisFn B j l p : ℝ) : ℂ) :=
  proj_eq B.radialCoef B.heightCoef K.r₁ K.r₂ K.z₁ K.z₂ K.lineWeight (fun j => (hB.radial_leading j).ne')
    (fun j => (hB.height_leading j).ne') (CellAnalysis.lineWeight_cont K) hB.radial_orthonormal hB.height_orthonormal Q F hF

/-- For cell bases `B` of `K`, `F` minus the sum `∑_{j, l ≤ Q} B.coef K F j l · basisFn B j l` is
orthogonal, for the line weight, to every `T` in `polyFn Q Q`. That is, `K.pairOn K.lineWeightFn` of
this difference and `T` is zero for every polynomial `T` of degree at most `Q` in each variable. The
hypothesis on `F` is that the line weight times `t(r) s(z) F` is integrable on the rectangle for all
continuous `t`, `s`. -/
theorem proj_orth (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (Q : ℕ) (F : ℝ × ℝ → ℂ)
    (hF : ∀ t s : ℝ → ℝ, Continuous t → Continuous s →
      IntegrableOn (fun p => ((K.lineWeight p.1 * t p.1 * s p.2 : ℝ) : ℂ) * F p) K.rect)
    (T : ℝ × ℝ → ℂ) (hT : T ∈ polyFn Q Q) :
    K.pairOn K.lineWeightFn
      (fun p => F p - ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), B.coef K F j l * ((basisFn B j l p : ℝ) : ℂ)) T = 0 :=
  orth_gen B.radialCoef B.heightCoef K.r₁ K.r₂ K.z₁ K.z₂ K.lineWeight (fun j => (hB.radial_leading j).ne')
    (fun j => (hB.height_leading j).ne') (CellAnalysis.lineWeight_cont K) hB.radial_orthonormal hB.height_orthonormal Q F hF T hT

end Breakdown.CellCert.CellEnergy.HeightProj
