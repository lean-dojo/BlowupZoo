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
public import NavierStokes.Unforced.FracCell.StAngularMode
public import NavierStokes.Unforced.FracCell.CellDataDefsLemmas
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula
public import PDE.Analysis.Scalar.Sums

/-!
# The top degrees of the projection of a mode as a quadratic form

## Motivation

The energy term of a cell subtracts, with a weight called the tail shift, the part of the
low gradient modes that lies in the highest polynomial degrees. This part is a difference of
squared norms of projections on polynomial spaces of different degrees. Is it the value of a
diagonal matrix on the data vector? This module proves it. It serves the analogue with
fractional dissipation, in the bound of one cell; the cell layer of the unforced equations
also reaches it (question `unforced`).

## The idea

In the orthonormal polynomial basis of a cell, the projection of a function `F` on the
polynomials of degree at most `d` in `r` and `d'` in `z` has the squared norm
`∑_{j ≤ d, l ≤ d'} |c_{jl}|²`, where `c_{jl}` are the basis coefficients of `F`. This is the
identity of Parseval for a finite orthonormal family, and it needs only that the weight times
`F` is integrable. A difference of two such norms is the sum of `|c_{jl}|²` over the indices
in one set and not in the other. The coefficients of the gradient modes are entries of the
data vector, so the top part is the value of a matrix that is diagonal on the strain slots.

## Main results

* **all** `Breakdown.CellCert.CellEnergy.topForm_holds`: the proposition
  `ModeIntegrableStatement` implies `TopFormStatement`: in an energy setting, for every
  resolved mode `n`, the value of the top matrix at `u` is the sum over the three components
  `a` of the top part of the gradient modes `G_{a r}` and `G_{a z}`.
* **general lemma** `Breakdown.CellCert.CellEnergy.TopFormInternal.normSq_proj`: for cell bases and
  `F` with the line weight times `F` integrable on the rectangle, the squared norm of
  `K.proj d d' F` for the line weight is `∑_{j ≤ d, l ≤ d'} |B.coef K F j l|²`.
* **general lemma** `Breakdown.CellCert.CellEnergy.TopFormInternal.coef_eq`: the pairing of `F` with
  a basis function, for the line weight, is the basis coefficient.
* **general lemma** `Breakdown.CellCert.CellEnergy.TopFormInternal.pairingMat`: the basis functions
  are orthonormal for this pairing.
* **general lemma** `Breakdown.CellCert.CellEnergy.TopFormInternal.mono_expand`: a monomial `rʲ zˡ`
  with `j ≤ d`, `l ≤ d'` is a combination of the basis functions of degrees at most
  `(d, d')`.
* **general lemma** `Breakdown.CellCert.CellEnergy.TopFormInternal.quad_diag`: the value of a matrix
  built from indicator rows and a real diagonal matrix is `∑ wᵢ |u(sᵢ)|²`.

The module has 27 further lemmas: linearity of the pairing in each argument, membership in
the polynomial class, and sums over ranges.

## Relations

The propositions are defined in `NavierStokes.Unforced.FracCell.StEnergyProof` and
`NavierStokes.Unforced.FracCell.StAngularMode`, the top part in
`NavierStokes.Unforced.FracCell.CellDataDefs`. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`. The lemmas on the pairing are used by
`NavierStokes.Unforced.FracCell.LowVelocityExpansion`,
`NavierStokes.Unforced.FracCell.LayoutRowValueVolume`,
`NavierStokes.Unforced.FracCell.SharpEnergyVelocityCoef` and
`NavierStokes.Unforced.FracCell.MeshFarCoef`.

The module uses the shared lemmas `PDE.Analysis.sum_fin_prod_ite_eq_range_sub` of
`PDE.Analysis.Scalar.Sums`.

The module uses the shared lemmas `Breakdown.CellCert.CellEnergy.basisC` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core`.

## What stays open

The theorem has the weighted integrability of the modes as a hypothesis;
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` proves it.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix Finset

noncomputable section

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis CellFormula

namespace TopFormInternal

variable (K : CellBox)

theorem good_of_cont {X : ℝ × ℝ → ℂ} (hX : Continuous X) :
    IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * X p) K.rect :=
  ((CellAnalysis.weight_cont K).mul hX).continuousOn.integrableOn_compact (CellAnalysis.rect_compact K)

theorem int_mul {X T : ℝ × ℝ → ℂ} (hX : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * X p) K.rect)
    (hT : Continuous T) :
    IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * X p * (starRingEnd ℂ) (T p)) K.rect :=
  hX.mul_continuousOn (Complex.continuous_conj.comp hT).continuousOn (CellAnalysis.rect_compact K)

theorem pair_def (X T : ℝ × ℝ → ℂ) : K.pairOn K.lineWeightFn X T =
    ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * X p * (starRingEnd ℂ) (T p) := rfl

theorem pair_sub_left {X Y T : ℝ × ℝ → ℂ} (hX : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * X p) K.rect)
    (hY : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * Y p) K.rect) (hT : Continuous T) :
    K.pairOn K.lineWeightFn (fun p => X p - Y p) T = K.pairOn K.lineWeightFn X T - K.pairOn K.lineWeightFn Y T := by
  rw [pair_def, pair_def, pair_def, ← integral_sub (int_mul K hX hT) (int_mul K hY hT)]
  congr 1
  funext p
  ring

theorem pair_sum_right {ι : Type} (s : Finset ι) {X : ℝ × ℝ → ℂ} {g : ι → ℝ × ℝ → ℂ}
    (hX : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * X p) K.rect) (hg : ∀ i ∈ s, Continuous (g i)) :
    K.pairOn K.lineWeightFn X (fun p => ∑ i ∈ s, g i p) = ∑ i ∈ s, K.pairOn K.lineWeightFn X (g i) := by
  simp only [pair_def, map_sum, Finset.mul_sum]
  exact integral_finsetSum s fun i hi => int_mul K hX (hg i hi)

theorem pair_smul_right (X g : ℝ × ℝ → ℂ) (c : ℂ) :
    K.pairOn K.lineWeightFn X (fun p => c * g p) = (starRingEnd ℂ) c * K.pairOn K.lineWeightFn X g := by
  simp only [pair_def, map_mul]
  rw [← integral_const_mul]
  congr 1
  funext p
  ring

theorem pair_sum_left {ι : Type} (s : Finset ι) {f : ι → ℝ × ℝ → ℂ} {T : ℝ × ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) (hT : Continuous T) :
    K.pairOn K.lineWeightFn (fun p => ∑ i ∈ s, f i p) T = ∑ i ∈ s, K.pairOn K.lineWeightFn (f i) T := by
  simp only [pair_def, Finset.mul_sum, Finset.sum_mul]
  exact integral_finsetSum s fun i hi => int_mul K (good_of_cont K (hf i hi)) hT

theorem pair_smul_left (f T : ℝ × ℝ → ℂ) (c : ℂ) :
    K.pairOn K.lineWeightFn (fun p => c * f p) T = c * K.pairOn K.lineWeightFn f T := by
  simp only [pair_def]
  rw [← integral_const_mul]
  congr 1
  funext p
  ring

theorem pair_conj (X Y : ℝ × ℝ → ℂ) :
    (starRingEnd ℂ) (K.pairOn K.lineWeightFn X Y) = K.pairOn K.lineWeightFn Y X := by
  simp only [pair_def]
  rw [← integral_conj]
  congr 1
  funext p
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

theorem normSq_eq (X : ℝ × ℝ → ℂ) : K.normSqOn K.lineWeightFn X = (K.pairOn K.lineWeightFn X X).re := by
  rw [pair_def]
  have e : ∀ p : ℝ × ℝ, (K.lineWeight p.1 : ℂ) * X p * (starRingEnd ℂ) (X p)
      = ((K.lineWeight p.1 * ‖X p‖ ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [mul_assoc, Complex.mul_conj']
    push_cast
    ring
  simp_rw [e]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  rfl

/-- For cell bases `B` of `K` the basis functions `basisC B j l` are orthonormal for the pairing
with the line weight. That is, `K.pairOn K.lineWeightFn (basisC B j l) (basisC B j' l')` is `1` if
`j = j'` and `l = l'`, and `0` otherwise. -/
theorem pairingMat {B : CellBases} (hB : IsCellBases K B) (j l j' l' : ℕ) :
    K.pairOn K.lineWeightFn (basisC B j l) (basisC B j' l') = if j = j' ∧ l = l' then 1 else 0 := by
  rw [pair_def]
  have e : ∀ p : ℝ × ℝ, (K.lineWeight p.1 : ℂ) * basisC B j l p * (starRingEnd ℂ) (basisC B j' l' p)
      = (((K.lineWeight p.1 * B.radialPoly j p.1 * B.radialPoly j' p.1)
          * (B.heightPoly l p.2 * B.heightPoly l' p.2) : ℝ) : ℂ) := by
    intro p
    simp only [basisC, basisFn, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [e]
  rw [integral_complex_ofReal, CellBox.rect, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r => K.lineWeight r * B.radialPoly j r * B.radialPoly j' r)
      (fun z => B.heightPoly l z * B.heightPoly l' z),
    hB.radial_orthonormal, hB.height_orthonormal]
  split_ifs <;> simp_all

theorem pair_comb_left (B : CellBases) (s : Finset ℕ) (w : ℕ → ℂ) (j : ℕ) {T : ℝ × ℝ → ℂ} (hT : Continuous T) :
    K.pairOn K.lineWeightFn (fun p => ∑ l ∈ s, w l * basisC B j l p) T
      = ∑ l ∈ s, w l * K.pairOn K.lineWeightFn (basisC B j l) T := by
  rw [pair_sum_left K s (f := fun l p => w l * basisC B j l p)
    (fun l _ => continuous_const.mul (continuous_basisC B j l)) hT]
  exact Finset.sum_congr rfl fun l _ => pair_smul_left K _ _ _

theorem pair_comb_right (B : CellBases) (s : Finset ℕ) (w : ℕ → ℂ) (i : ℕ) {X : ℝ × ℝ → ℂ}
    (hX : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * X p) K.rect) :
    K.pairOn K.lineWeightFn X (fun p => ∑ k ∈ s, w k * basisC B i k p)
      = ∑ k ∈ s, (starRingEnd ℂ) (w k) * K.pairOn K.lineWeightFn X (basisC B i k) := by
  rw [pair_sum_right K s (g := fun k p => w k * basisC B i k p) hX
    (fun k _ => continuous_const.mul (continuous_basisC B i k))]
  exact Finset.sum_congr rfl fun k _ => pair_smul_right K _ _ _

/-- For cell bases `B` of `K`, a monomial `rʲ zˡ` with `j ≤ d`, `l ≤ d'` is a combination of the
basis functions `basisC B i k` with `i ≤ d`, `k ≤ d'`. -/
theorem mono_expand {B : CellBases} (hB : IsCellBases K B) {d d' j l : ℕ} (hj : j ≤ d) (hl : l ≤ d') :
    ∃ w : ℕ → ℕ → ℂ, ∀ p : ℝ × ℝ, (p.1 : ℂ) ^ j * (p.2 : ℂ) ^ l
      = ∑ i ∈ range (d + 1), ∑ k ∈ range (d' + 1), w i k * basisC B i k p := by
  obtain ⟨a, ha⟩ := exists_pow_eq_sum_triangular_of_pos B.radialCoef hB.radial_leading d j hj
  obtain ⟨b, hb⟩ := exists_pow_eq_sum_triangular_of_pos B.heightCoef hB.height_leading d' l hl
  refine ⟨fun i k => ((a i * b k : ℝ) : ℂ), fun p => ?_⟩
  have e : (p.1 : ℂ) ^ j * (p.2 : ℂ) ^ l = ((p.1 ^ j * p.2 ^ l : ℝ) : ℂ) := by push_cast; ring
  rw [e, ha p.1, hb p.2, Finset.sum_mul_sum]
  simp only [basisC, basisFn, CellBases.radialPoly, CellBases.heightPoly]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem poly_sum {d d' : ℕ} {ι : Type} (s : Finset ι) {f : ι → ℝ × ℝ → ℂ} (h : ∀ i ∈ s, f i ∈ polyFn d d') :
    (fun p => ∑ i ∈ s, f i p) ∈ polyFn d d' := by
  classical
  simp only [polyFn, Set.mem_ofPred_eq] at h ⊢
  choose! c hc using h
  refine ⟨fun j l => ∑ i ∈ s, c i j l, fun p => ?_⟩
  rw [Finset.sum_congr rfl fun i hi => hc i hi p]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

theorem poly_basis (B : CellBases) {d d' j l : ℕ} (hj : j ≤ d) (hl : l ≤ d') : basisC B j l ∈ polyFn d d' := by
  have e : basisC B j l = fun p => ∑ t ∈ range (j + 1), ∑ s ∈ range (l + 1),
      ((B.radialCoef j t * B.heightCoef l s : ℝ) : ℂ) * ((p.1 : ℂ) ^ t * (p.2 : ℂ) ^ s) := by
    funext p
    simp only [basisC, basisFn, CellBases.radialPoly, CellBases.heightPoly]
    rw [Finset.sum_mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [e]
  refine poly_sum _ fun t ht => poly_sum _ fun s hs => CellAnalysis.poly_smul _ (CellAnalysis.poly_mono ?_ ?_)
  · have := Finset.mem_range.1 ht; omega
  · have := Finset.mem_range.1 hs; omega

/-- The pairing of `F` with a basis function, for the line weight, is the basis coefficient. -/
theorem coef_eq (B : CellBases) (F : ℝ × ℝ → ℂ) (j l : ℕ) :
    K.pairOn K.lineWeightFn F (basisC B j l) = B.coef K F j l := by
  rw [pair_def]
  simp only [basisC, basisFn, Complex.conj_ofReal]
  rfl

theorem normSq_proj {B : CellBases} (hB : IsCellBases K B) {F : ℝ × ℝ → ℂ}
    (hF : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * F p) K.rect) (d d' : ℕ) :
    K.normSqOn K.lineWeightFn (K.proj d d' F)
      = ∑ j ∈ range (d + 1), ∑ l ∈ range (d' + 1), ‖B.coef K F j l‖ ^ 2 := by
  obtain ⟨P₀, hP₀def⟩ : ∃ P₀ : ℝ × ℝ → ℂ,
      P₀ = fun p => ∑ j ∈ range (d + 1), ∑ l ∈ range (d' + 1), B.coef K F j l * basisC B j l p := ⟨_, rfl⟩
  have hrow : ∀ j, Continuous fun p => ∑ l ∈ range (d' + 1), B.coef K F j l * basisC B j l p :=
    fun j => continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_basisC B j l)
  have hP₀c : Continuous P₀ := by
    rw [hP₀def]
    exact continuous_finsetSum _ fun j _ => hrow j
  have hP₀poly : P₀ ∈ polyFn d d' := by
    rw [hP₀def]
    refine poly_sum _ fun j hj => poly_sum _ fun l hl => CellAnalysis.poly_smul _ (poly_basis B ?_ ?_)
    · have := Finset.mem_range.1 hj; omega
    · have := Finset.mem_range.1 hl; omega
  have hP₀b : ∀ j l, j ≤ d → l ≤ d' → K.pairOn K.lineWeightFn P₀ (basisC B j l) = B.coef K F j l := by
    intro j l hj hl
    rw [hP₀def, pair_sum_left K _ (fun j _ => hrow j) (continuous_basisC B j l)]
    simp_rw [pair_comb_left K B _ _ _ (continuous_basisC B j l), pairingMat K hB]
    rw [Finset.sum_eq_single j, Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      simp [hl']
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun l' _ => by simp [hj']
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  have hX : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * (F p - P₀ p)) K.rect := by
    have := hF.sub (good_of_cont K hP₀c)
    refine this.congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
    simp only [Pi.sub_apply]
    ring
  have horthb : ∀ j l, j ≤ d → l ≤ d' →
      K.pairOn K.lineWeightFn (fun p => F p - P₀ p) (basisC B j l) = 0 := by
    intro j l hj hl
    rw [pair_sub_left K hF (good_of_cont K hP₀c) (continuous_basisC B j l), coef_eq, hP₀b j l hj hl, sub_self]
  have horthm : ∀ j l, j ≤ d → l ≤ d' →
      K.pairOn K.lineWeightFn (fun p => F p - P₀ p) (fun p => (p.1 : ℂ) ^ j * (p.2 : ℂ) ^ l) = 0 := by
    intro j l hj hl
    obtain ⟨w, hw⟩ := mono_expand K hB hj hl
    rw [show (fun p : ℝ × ℝ => (p.1 : ℂ) ^ j * (p.2 : ℂ) ^ l) = fun p =>
        ∑ i ∈ range (d + 1), ∑ k ∈ range (d' + 1), w i k * basisC B i k p from funext hw]
    rw [pair_sum_right K (g := fun i p => ∑ k ∈ range (d' + 1), w i k * basisC B i k p) _ hX
      (fun i _ => continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_basisC B i k))]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [pair_comb_right K B _ _ _ hX]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [horthb i k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), mul_zero]
  have hP₀orth : ∀ T ∈ polyFn d d', K.pairOn K.lineWeightFn (fun p => F p - P₀ p) T = 0 := by
    intro T hT
    obtain ⟨c, hc⟩ := hT
    have hT' : T = fun p => ∑ j, ∑ l, c j l * ((p.1 : ℂ) ^ (j : ℕ) * (p.2 : ℂ) ^ (l : ℕ)) :=
      funext fun p => by rw [hc p]; simp only [mul_assoc]
    rw [hT', pair_sum_right K (g := fun j p => ∑ l, c j l * ((p.1 : ℂ) ^ (j : ℕ) * (p.2 : ℂ) ^ (l : ℕ))) _ hX
      (fun j _ => by fun_prop)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [pair_sum_right K (g := fun l p => c j l * ((p.1 : ℂ) ^ (j : ℕ) * (p.2 : ℂ) ^ (l : ℕ))) _ hX
      (fun l _ => by fun_prop)]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [pair_smul_right, horthm j l (Nat.lt_succ_iff.1 j.isLt) (Nat.lt_succ_iff.1 l.isLt), mul_zero]
  have hex : ∃ P ∈ polyFn d d', ∀ T ∈ polyFn d d', K.pairOn K.lineWeightFn (fun p => F p - P p) T = 0 :=
    ⟨P₀, hP₀poly, hP₀orth⟩
  have hproj : K.proj d d' F = hex.choose := by rw [CellBox.proj, dite_eq_left hex]
  obtain ⟨hPpoly, hPorth⟩ := hex.choose_spec
  have hPc := CellAnalysis.poly_cont hPpoly
  have e1 : ∀ T ∈ polyFn d d', K.pairOn K.lineWeightFn hex.choose T = K.pairOn K.lineWeightFn P₀ T := by
    intro T hT
    have a := hPorth T hT
    have b := hP₀orth T hT
    rw [pair_sub_left K hF (good_of_cont K hPc) (CellAnalysis.poly_cont hT)] at a
    rw [pair_sub_left K hF (good_of_cont K hP₀c) (CellAnalysis.poly_cont hT)] at b
    linear_combination b - a
  have hnP : K.normSqOn K.lineWeightFn hex.choose = K.normSqOn K.lineWeightFn P₀ := by
    rw [normSq_eq, normSq_eq, e1 _ hPpoly, ← pair_conj K hex.choose P₀, e1 _ hP₀poly, Complex.conj_re]
  have hFP : K.pairOn K.lineWeightFn P₀ P₀ = K.pairOn K.lineWeightFn F P₀ := by
    have b := hP₀orth P₀ hP₀poly
    rw [pair_sub_left K hF (good_of_cont K hP₀c) hP₀c] at b
    linear_combination -b
  rw [hproj, hnP, normSq_eq, hFP]
  conv_lhs => rw [hP₀def]
  rw [pair_sum_right K _ hF (fun j _ => hrow j)]
  simp_rw [pair_comb_right K B _ _ _ hF, coef_eq, Complex.conj_mul']
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem quad_diag {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : ι → D) (W : Matrix ι ι ℂ) (w : ι → ℝ) (hW : ∀ i i', W i i' = if i = i' then (w i : ℂ) else 0)
    (u : D → ℂ) :
    quadFormValue (formOfRows (fun i d => if d = s i then (1 : ℂ) else 0) W) u = ∑ i, w i * ‖u (s i)‖ ^ 2 := by
  have inner : ∀ d, ∑ d', formOfRows (fun i d => if d = s i then (1 : ℂ) else 0) W d d' * u d'
      = ∑ i, (if d = s i then (1 : ℂ) else 0) * ((w i : ℂ) * u (s i)) := by
    intro d
    simp only [formOfRows, hW, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp [mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]
  have h2 : ∑ d, (starRingEnd ℂ) (u d) * ∑ i, (if d = s i then (1 : ℂ) else 0) * ((w i : ℂ) * u (s i))
      = ∑ i, ((w i * ‖u (s i)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  unfold quadFormValue
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, inner]
  rw [h2, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

theorem rows_eq {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)
    (n : modes) (a b : Fin 3) :
    (fun jl : Fin (Q + 1) × Fin (Q + 1) => lowRow I n (unitArray a b) jl.1 jl.2)
      = fun jl d => if d = I.strainSlot n a b jl.1 jl.2 then (1 : ℂ) else 0 := by
  funext jl d
  simp only [lowRow, unitArray]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · simp
  · intro a' _ ha'
    simp [ha']
  · simp

end TopFormInternal

open TopFormInternal

theorem topForm_holds (hmode : ModeIntegrableStatement) : TopFormStatement := by
  intro α D _ _ k N c K B S modes Q q I v G H u hE n
  have hQ : 2 ≤ Q := by
    have := hE.scalars.degrees
    rw [hE.degHigh_eq]
    omega
  have hint : ∀ a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * gradMode c.order n G a b p) K.rect :=
    fun a b => (hmode c.order v G H hE.field K hE.box n a).2 b
  unfold topForm
  rw [CellFormula.qfv_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [CellFormula.qfv_add, rows_eq I n a 0, rows_eq I n a 2,
    quad_diag (fun jl : Fin (Q + 1) × Fin (Q + 1) => I.strainSlot n a 0 jl.1 jl.2)
      (fun jl jl' => if jl = jl' ∧ Q - 1 ≤ (jl.1 : ℕ) then (1 : ℂ) else 0)
      (fun jl => if Q - 1 ≤ (jl.1 : ℕ) then 1 else 0) (by
      intro i i'
      by_cases h : i = i'
      · subst h
        by_cases h' : Q - 1 ≤ (i.1 : ℕ) <;> simp [h']
      · simp [h]),
    quad_diag (fun jl : Fin (Q + 1) × Fin (Q + 1) => I.strainSlot n a 2 jl.1 jl.2)
      (fun jl jl' => if jl = jl' ∧ (jl.1 : ℕ) ≤ Q - 1 ∧ Q - 1 ≤ (jl.2 : ℕ) then (1 : ℂ) else 0)
      (fun jl => if (jl.1 : ℕ) ≤ Q - 1 ∧ Q - 1 ≤ (jl.2 : ℕ) then 1 else 0) (by
      intro i i'
      by_cases h : i = i'
      · subst h
        by_cases h' : (i.1 : ℕ) ≤ Q - 1 ∧ Q - 1 ≤ (i.2 : ℕ)
        · rw [ite_eq_left ⟨rfl, h'⟩, ite_eq_left rfl, ite_eq_left h', Complex.ofReal_one]
        · rw [ite_eq_right (fun hh => h' hh.2), ite_eq_left rfl, ite_eq_right h', Complex.ofReal_zero]
      · simp [h])]
  simp only [hE.represents.strain]
  rw [CellBox.topPart, normSq_proj K hE.bases (hint a 0) Q Q, normSq_proj K hE.bases (hint a 0) (Q - 2) Q,
    normSq_proj K hE.bases (hint a 2) (Q - 1) Q, normSq_proj K hE.bases (hint a 2) (Q - 1) (Q - 2)]
  exact sum_fin_prod_ite_eq_range_sub Q hQ (fun j l => ‖B.coef K (gradMode c.order n G a 0) j l‖ ^ 2)
    (fun j l => ‖B.coef K (gradMode c.order n G a 2) j l‖ ^ 2)

end Breakdown.CellCert.CellEnergy
