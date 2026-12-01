/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.CellSharpBoundSt
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import NavierStokes.Unforced.FracCell.CellDataDefsLemmas
public import PDE.Analysis.Complex.NormSq
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.Scalar.Inequalities.Composite
public import PDE.Analysis.Scalar.Sums

/-!
# The sharp bound of a cell from its core and from the square integrability of the targets

For the orthonormal polynomial basis of a cell, the inequality of Bessel makes the squares of the
coefficients of a measurable `F` summable when `w |F|²` is integrable on the rectangle, `w` the line
weight. `Breakdown.CellCert.CellAnalysis.cellSharpBound_of` uses this to show that
`SharpTargetSquareStatement` and `SharpCoreStatement` imply `CellSharpBoundStatement`. The core
gives arrays `σ`, `τ` with the inequality and one summable series, and the three summability
conditions of the sharp bound follow from it and from the square integrability of the targets.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` uses the theorem.

## Motivation

The sharp bound of a cell (`CellSharpBoundStatement`) asks for arrays `σ`, `τ` with one
inequality and with three summability conditions on series over the far basis indices. The
inequality with one summability condition is the core (`SharpCoreStatement`). This module
derives the other summability conditions from the fact that the functions whose coefficients
enter are square integrable on the rectangle of the cell (`SharpTargetSquareStatement`). It
serves the analogue with fractional dissipation, and the cell layer of the unforced chain
uses its lemmas too (question `unforced`).

## The idea

For a function `F` on the rectangle with `w |F|²` integrable, where `w` is the line weight,
the inequality of Bessel holds for the orthonormal polynomial basis:
`∑_{i ∈ T} |coef F i|² ≤ ∫ w |F|²` for every finite set `T` of indices. So the squares of the
coefficients are summable. The weights `symWeight`, `antiWeight`, `velWeight` are at least the
positive floor `weightFloor` on the far indices, so the series of squares divided by weights
are summable. This gives the summability for the coefficients of the field and for the
combinations of the row couplings. A penalty term is bounded in absolute value by the
weighted square of `σ` plus the weighted square of the target, so the series of the far sharp
terms is summable when the weighted squares of `σ`, `τ` are, which the core provides.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.cellSharpBound_of`: `SharpTargetSquareStatement` and
  `SharpCoreStatement` imply `CellSharpBoundStatement`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.CellSharpBoundInternal.coefEnergy_fin`: for
  cell bases and a measurable `F` with `w |F|²` integrable on the rectangle,
  `∑_{i ∈ T} ‖B.coef K F i.1 i.2‖² ≤ ∫_{K.rect} w ‖F‖²` for every finite `T`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.CellSharpBoundInternal.coef_summable`: under
  the same hypotheses the squares of the coefficients are summable over `ℕ × ℕ`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.CellSharpBoundInternal.orth`: the products
  `bas B i` of the basis polynomials are orthonormal on the rectangle with the weight `w`.
* **all** `Breakdown.CellCert.CellAnalysis.CellSharpBoundInternal.far_y`,
  `Breakdown.CellCert.CellAnalysis.CellSharpBoundInternal.far_row`: for cell data and arrays
  of matrices and of vectors whose squares are summable over the basis indices, the series
  over the far indices of the squares divided by the weights `symWeight`, `antiWeight` and
  `velWeight` are summable.
* **all** `Breakdown.CellCert.CellAnalysis.CellSharpBoundInternal.far_a`: the series of the far
  sharp terms is summable, if the weighted squares of `σ`, `τ`, of the field coefficients and
  of the row combinations are summable over the far indices.
* **general lemma** `Breakdown.CellCert.CellAnalysis.CellSharpBoundInternal.strain_abs`,
  `Breakdown.CellCert.CellAnalysis.CellSharpBoundInternal.vel_abs`: bounds of the absolute
  value of a penalty term.

The other 42 public declarations are steps: continuity and integrability of the basis
functions, algebra of the squares and of the pairings, positivity of the weights, and the
summability of sums and combinations.

* **general lemma** `Breakdown.CellCert.CellAnalysis.sub_int`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The two statements are in `NavierStokes.Unforced.FracCell.CellSharpBoundSt`. The theorem is
used by `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`. The lemmas on the basis and on
the coefficients are used by `NavierStokes.Unforced.FracCell.SharpCoefTail`,
`NavierStokes.Unforced.FracCell.SharpCore`,
`NavierStokes.Unforced.FracCell.SharpEnergyStrainIdentity`,
`NavierStokes.Unforced.FracCell.SharpEnergyVelocityCoef`,
`NavierStokes.Unforced.FracCell.SharpEnergyVorticityIdentity` and
`NavierStokes.Unforced.CertCell.AssemblyTopBoundCore`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.lineWeight_cont` and
`Breakdown.CellCert.CellAnalysis.rect_compact` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

`SharpTargetSquareStatement` and `SharpCoreStatement` are hypotheses here. The first is proved
in `NavierStokes.Unforced.FracCell.SharpTargetSquare`. The second is derived in
`NavierStokes.Unforced.FracCell.SharpCore` from further statements. Both are supplied in
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace CellSharpBoundInternal

lemma lw_nonneg {K : CellBox} {r : ℝ} (hr : K.r₁ ≤ r) : 0 ≤ K.lineWeight r := by
  unfold CellBox.lineWeight; split_ifs with h
  · linarith
  · norm_num

def bas (B : CellBases) (i : ℕ × ℕ) (p : ℝ × ℝ) : ℝ := B.radialPoly i.1 p.1 * B.heightPoly i.2 p.2

lemma bas_cont (B : CellBases) (i : ℕ × ℕ) : Continuous (bas B i) := by
  unfold bas
  exact ((radialPoly_continuous B _).comp continuous_fst).mul ((heightPoly_continuous B _).comp continuous_snd)

/-- For cell bases `B` of a cell box `K`, the products `bas B i` of the basis polynomials are
orthonormal on the rectangle of `K` for its line weight. That is,
`∫ p in K.rect, K.lineWeight p.1 * bas B i p * bas B i' p` is `1` if `i = i'` and `0` otherwise,
where `bas B i` is a radial polynomial times a height polynomial. -/
lemma orth {K : CellBox} {B : CellBases} (hB : IsCellBases K B) (i i' : ℕ × ℕ) :
    ∫ p in K.rect, K.lineWeight p.1 * bas B i p * bas B i' p = if i = i' then 1 else 0 := by
  have e : ∀ p : ℝ × ℝ, K.lineWeight p.1 * bas B i p * bas B i' p
      = (K.lineWeight p.1 * B.radialPoly i.1 p.1 * B.radialPoly i'.1 p.1)
        * (B.heightPoly i.2 p.2 * B.heightPoly i'.2 p.2) := by
    intro p; unfold bas; ring
  simp_rw [e]
  rw [CellBox.rect, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r => K.lineWeight r * B.radialPoly i.1 r * B.radialPoly i'.1 r)
      (fun z => B.heightPoly i.2 z * B.heightPoly i'.2 z),
    hB.radial_orthonormal, hB.height_orthonormal]
  obtain ⟨j, l⟩ := i
  obtain ⟨j', l'⟩ := i'
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

lemma wbb_int (K : CellBox) (B : CellBases) (i i' : ℕ × ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => K.lineWeight p.1 * bas B i p * bas B i' p) K.rect :=
  (((lineWeight_cont K).comp continuous_fst).mul (bas_cont B i) |>.mul (bas_cont B i')).continuousOn.integrableOn_compact
    (rect_compact K)

lemma g_int {K : CellBox} (B : CellBases) (F : ℝ × ℝ → ℂ)
    (hF : AEStronglyMeasurable F (volume.restrict K.rect))
    (hF2 : IntegrableOn (fun p => K.lineWeight p.1 * ‖F p‖ ^ 2) K.rect) (i : ℕ × ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * F p * ((bas B i p : ℝ) : ℂ)) K.rect := by
  have hb := wbb_int K B i i
  refine Integrable.mono' (hF2.add hb) ?_ ?_
  · exact (((Complex.continuous_ofReal.comp ((lineWeight_cont K).comp continuous_fst)).aestronglyMeasurable).mul hF).mul
      (Complex.continuous_ofReal.comp (bas_cont B i)).aestronglyMeasurable
  · refine (ae_restrict_iff' (rect_meas K)).2 (Filter.Eventually.of_forall fun p hp => ?_)
    have hw := lw_nonneg hp.1.1
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw, Real.norm_eq_abs]
    have h1 := norm_nonneg (F p)
    have h2 := abs_nonneg (bas B i p)
    have h3 : bas B i p * bas B i p = |bas B i p| ^ 2 := by rw [sq_abs]; ring
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg hw (sq_nonneg (‖F p‖ - |bas B i p|))]

/-- The inequality of Bessel in a cell: `∑ i ∈ T, ‖B.coef K F i.1 i.2‖ ^ 2 ≤ ∫ p in K.rect,
K.lineWeight p.1 * ‖F p‖ ^ 2` for every finite `T`. Here `B` are cell bases of the cell box `K`
(`IsCellBases K B`), and `F` is almost everywhere strongly measurable on the rectangle of `K` with
`K.lineWeight p.1 * ‖F p‖ ^ 2` integrable there. -/
lemma coefEnergy_fin {K : CellBox} {B : CellBases} (hB : IsCellBases K B) (F : ℝ × ℝ → ℂ)
    (hF : AEStronglyMeasurable F (volume.restrict K.rect))
    (hF2 : IntegrableOn (fun p => K.lineWeight p.1 * ‖F p‖ ^ 2) K.rect) (T : Finset (ℕ × ℕ)) :
    ∑ i ∈ T, ‖B.coef K F i.1 i.2‖ ^ 2 ≤ ∫ p in K.rect, K.lineWeight p.1 * ‖F p‖ ^ 2 := by
  set c : ℕ × ℕ → ℂ := fun i => B.coef K F i.1 i.2 with hc
  have hg := g_int B F hF hF2
  have hcg : ∀ i, c i = ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * F p * ((bas B i p : ℝ) : ℂ) := fun i => rfl
  have h0 : 0 ≤ ∫ p in K.rect, K.lineWeight p.1 * ‖F p - ∑ i ∈ T, c i * ((bas B i p : ℝ) : ℂ)‖ ^ 2 :=
    setIntegral_nonneg (rect_meas K) fun p hp => mul_nonneg (lw_nonneg hp.1.1) (sq_nonneg _)
  have h0' : 0 ≤ ∫ p in K.rect, (K.lineWeight p.1 * ‖F p‖ ^ 2
      - 2 * ∑ i ∈ T, ((starRingEnd ℂ) (c i) * ((K.lineWeight p.1 : ℂ) * F p * ((bas B i p : ℝ) : ℂ))).re
      + ∑ i ∈ T, ∑ i' ∈ T, (c i * (starRingEnd ℂ) (c i')).re * (K.lineWeight p.1 * bas B i p * bas B i' p)) :=
    h0.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun p =>
      mul_norm_sub_sum_mul_sq_eq (K.lineWeight p.1) (F p) T c (fun i => bas B i p)))
  have iA : ∀ i ∈ T, Integrable (fun p => ((starRingEnd ℂ) (c i) *
      ((K.lineWeight p.1 : ℂ) * F p * ((bas B i p : ℝ) : ℂ))).re) (volume.restrict K.rect) :=
    fun i _ => ((hg i).const_mul _).re
  have iB : ∀ i ∈ T, ∀ i' ∈ T, Integrable (fun p => (c i * (starRingEnd ℂ) (c i')).re *
      (K.lineWeight p.1 * bas B i p * bas B i' p)) (volume.restrict K.rect) :=
    fun i _ i' _ => (wbb_int K B i i').const_mul _
  have iB' : ∀ i ∈ T, Integrable (fun p => ∑ i' ∈ T, (c i * (starRingEnd ℂ) (c i')).re *
      (K.lineWeight p.1 * bas B i p * bas B i' p)) (volume.restrict K.rect) :=
    fun i hi => integrable_finsetSum _ (iB i hi)
  have iA2 := (integrable_finsetSum T iA).const_mul 2
  have hsub : Integrable (fun p => K.lineWeight p.1 * ‖F p‖ ^ 2
      - 2 * ∑ i ∈ T, ((starRingEnd ℂ) (c i) * ((K.lineWeight p.1 : ℂ) * F p * ((bas B i p : ℝ) : ℂ))).re)
      (volume.restrict K.rect) := hF2.sub iA2
  rw [integral_add hsub (integrable_finsetSum _ iB'), integral_sub hF2 iA2, integral_const_mul,
    integral_finsetSum _ iA, integral_finsetSum _ iB'] at h0'
  have eA : ∀ i, ∫ p in K.rect, ((starRingEnd ℂ) (c i) *
      ((K.lineWeight p.1 : ℂ) * F p * ((bas B i p : ℝ) : ℂ))).re = ‖c i‖ ^ 2 := by
    intro i
    have h := integral_re (𝕜 := ℂ) ((hg i).const_mul ((starRingEnd ℂ) (c i)))
    simp only [RCLike.re_to_complex] at h
    rw [h, integral_const_mul, ← hcg, sq_norm_eq_re_mul_conj, mul_comm]
  have eB : ∀ i ∈ T, ∫ p in K.rect, ∑ i' ∈ T, (c i * (starRingEnd ℂ) (c i')).re *
      (K.lineWeight p.1 * bas B i p * bas B i' p) = ‖c i‖ ^ 2 := by
    intro i hi
    rw [integral_finsetSum _ (iB i hi)]
    simp only [integral_const_mul, orth hB, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq T i, ite_eq_left hi, sq_norm_eq_re_mul_conj]
  rw [Finset.sum_congr rfl eB] at h0'
  simp only [eA] at h0'
  linarith

/-- For cell bases `B` of a cell box `K`, the squares `‖B.coef K F i.1 i.2‖ ^ 2` of the coefficients
of `F` are summable over `ℕ × ℕ`. Here `F` is almost everywhere strongly measurable on the rectangle
of `K` and `K.lineWeight p.1 * ‖F p‖ ^ 2` is integrable there. -/
lemma coef_summable {K : CellBox} {B : CellBases} (hB : IsCellBases K B) (F : ℝ × ℝ → ℂ)
    (hF : AEStronglyMeasurable F (volume.restrict K.rect))
    (hF2 : IntegrableOn (fun p => K.lineWeight p.1 * ‖F p‖ ^ 2) K.rect) :
    Summable (fun i : ℕ × ℕ => ‖B.coef K F i.1 i.2‖ ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (coefEnergy_fin hB F hF hF2)

end CellSharpBoundInternal

namespace CellSharpBoundInternal

lemma swap_avg (Y : Fin 3 → Fin 3 → ℂ) :
    ∑ a : Fin 3, ∑ b : Fin 3, (‖Y a b‖ ^ 2 + ‖Y b a‖ ^ 2) / 2 = sumSq Y := by
  have hc : ∑ a : Fin 3, ∑ b : Fin 3, ‖Y b a‖ ^ 2 = ∑ a : Fin 3, ∑ b : Fin 3, ‖Y a b‖ ^ 2 := Finset.sum_comm
  unfold sumSq
  simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hc]
  ring

lemma symSq_le (Y : Fin 3 → Fin 3 → ℂ) : symSq Y ≤ sumSq Y := by
  rw [← swap_avg]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => norm_add_div_two_sq_le _ _

lemma antiSq_le (Y : Fin 3 → Fin 3 → ℂ) : antiSq Y ≤ sumSq Y := by
  rw [← swap_avg]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => norm_sub_div_two_sq_le _ _

lemma sumSq_summable (Y : ℕ × ℕ → Fin 3 → Fin 3 → ℂ) (h : ∀ a b, Summable (fun jl => ‖Y jl a b‖ ^ 2)) :
    Summable (fun jl => sumSq (Y jl)) := by
  unfold sumSq
  exact summable_sum fun a _ => summable_sum fun b _ => h a b

lemma vecSq_summable (Y : ℕ × ℕ → Fin 3 → ℂ) (h : ∀ a, Summable (fun jl => ‖Y jl a‖ ^ 2)) :
    Summable (fun jl => vecSq (Y jl)) := by
  unfold vecSq
  exact summable_sum fun a _ => h a

lemma combo_summable {ι : Type*} (T : Finset ι) (μ : ι → ℝ) (X : ι → ℕ × ℕ → Fin 3 → Fin 3 → ℂ)
    (h : ∀ a ∈ T, ∀ i q, Summable (fun jl => ‖X a jl i q‖ ^ 2)) :
    Summable (fun jl => sumSq (fun i q => ∑ a ∈ T, ((μ a : ℝ) : ℂ) * X a jl i q)) := by
  refine Summable.of_nonneg_of_le
    (f := fun jl => ∑ i : Fin 3, ∑ q : Fin 3, (T.card : ℝ) * ∑ a ∈ T, μ a ^ 2 * ‖X a jl i q‖ ^ 2)
    (fun jl => sumSq_nonneg _) (fun jl => ?_)
    (summable_sum (s := Finset.univ) fun i _ => summable_sum (s := Finset.univ) fun q _ =>
      (summable_sum (s := T) fun a ha => (h a ha i q).mul_left (μ a ^ 2)).mul_left (T.card : ℝ))
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q _ => norm_sum_ofReal_mul_sq_le_card T μ _

lemma combo_vec_summable {ι : Type*} (T : Finset ι) (μ : ι → ℝ) (X : ι → ℕ × ℕ → Fin 3 → ℂ)
    (h : ∀ a ∈ T, ∀ i, Summable (fun jl => ‖X a jl i‖ ^ 2)) :
    Summable (fun jl => vecSq (fun i => ∑ a ∈ T, ((μ a : ℝ) : ℂ) * X a jl i)) := by
  refine Summable.of_nonneg_of_le
    (f := fun jl => ∑ i : Fin 3, (T.card : ℝ) * ∑ a ∈ T, μ a ^ 2 * ‖X a jl i‖ ^ 2)
    (fun jl => vecSq_nonneg _) (fun jl => ?_)
    (summable_sum (s := Finset.univ) fun i _ =>
      (summable_sum (s := T) fun a ha => (h a ha i).mul_left (μ a ^ 2)).mul_left (T.card : ℝ))
  exact Finset.sum_le_sum fun i _ => norm_sum_ofReal_mul_sq_le_card T μ _

variable {α : ℝ} {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
  {Cl : CellClasses} {slots : ℕ} {R : CellRows N slots k}

lemma pair_bound (hd : IsCellData α c K S B Cl R) {n : ℤ} {j l : ℕ} (h : n ∉ S.resolved ∨ S.degHigh < max j l)
    (Y : Fin 3 → Fin 3 → ℂ) :
    symSq Y / S.symWeight n j l + antiSq Y / S.antiWeight n j l ≤ 2 / S.weightFloor * sumSq Y := by
  have hf := hd.scalars.weightFloor_pos
  have e1 := div_le_div₀ (sumSq_nonneg _) (symSq_le Y) hf (hd.scalars.sym_weight n j l h).1
  have e2 := div_le_div₀ (sumSq_nonneg _) (antiSq_le Y) hf (hd.scalars.anti_weight n j l h).1
  have : 2 / S.weightFloor * sumSq Y = sumSq Y / S.weightFloor + sumSq Y / S.weightFloor := by ring
  linarith

lemma pair_nonneg (hd : IsCellData α c K S B Cl R) {n : ℤ} {j l : ℕ} (h : n ∉ S.resolved ∨ S.degHigh < max j l)
    (Y : Fin 3 → Fin 3 → ℂ) :
    0 ≤ symSq Y / S.symWeight n j l + antiSq Y / S.antiWeight n j l :=
  add_nonneg (div_nonneg (symSq_nonneg' _) (sym_pos hd h).le) (div_nonneg (antiSq_nonneg' _) (anti_pos hd h).le)

lemma vel_bound (hd : IsCellData α c K S B Cl R) {n : ℤ} (hn : n ∈ S.resolved) {j l : ℕ} (h : S.degHigh ≤ max j l)
    (V : Fin 3 → ℂ) : vecSq V / S.velWeight n j l ≤ 1 / S.weightFloor * vecSq V := by
  rw [one_div_mul_eq_div]
  exact div_le_div₀ (vecSq_nonneg _) le_rfl hd.scalars.weightFloor_pos (hd.scalars.vel_weight n hn j l h).1

lemma far_y (hd : IsCellData α c K S B Cl R) (T1 : Finset ℤ) (Y : ℤ → ℕ → ℕ → Fin 3 → Fin 3 → ℂ)
    (V : ℤ → ℕ → ℕ → Fin 3 → ℂ)
    (hY : ∀ n ∈ T1, Summable (fun jl : ℕ × ℕ => sumSq (Y n jl.1 jl.2)))
    (hV : ∀ n ∈ S.resolved, Summable (fun jl : ℕ × ℕ => vecSq (V n jl.1 jl.2))) :
    Summable (fun jl : ℕ × ℕ => if S.degNear < max jl.1 jl.2 then
      (∑ n ∈ T1, if (n ∉ S.resolved ∨ S.degHigh < max jl.1 jl.2) then
          symSq (Y n jl.1 jl.2) / S.symWeight n jl.1 jl.2 + antiSq (Y n jl.1 jl.2) / S.antiWeight n jl.1 jl.2
        else 0)
        + ∑ n ∈ S.resolved, vecSq (V n jl.1 jl.2) / S.velWeight n jl.1 jl.2
      else 0) := by
  have hf := hd.scalars.weightFloor_pos
  obtain ⟨_, _, hdeg⟩ := hd.scalars.degrees
  refine Summable.of_nonneg_of_le (fun jl => ?_) (fun jl => ?_)
    ((summable_sum fun n hn => (hY n hn).mul_left (2 / S.weightFloor)).add
      (summable_sum fun n hn => (hV n hn).mul_left (1 / S.weightFloor)))
  · split_ifs with hfar
    · have hlt : S.degHigh < max jl.1 jl.2 := lt_of_le_of_lt (by omega) hfar
      refine add_nonneg (Finset.sum_nonneg fun n _ => ?_) (Finset.sum_nonneg fun n hn => ?_)
      · rw [ite_eq_left (Or.inr hlt)]
        exact pair_nonneg hd (Or.inr hlt) _
      · exact div_nonneg (vecSq_nonneg _) (vel_pos hd hn hlt.le).le
    · exact le_refl 0
  · have g0 : 0 ≤ (∑ n ∈ T1, 2 / S.weightFloor * sumSq (Y n jl.1 jl.2))
        + ∑ n ∈ S.resolved, 1 / S.weightFloor * vecSq (V n jl.1 jl.2) :=
      add_nonneg (Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (sumSq_nonneg _))
        (Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (vecSq_nonneg _))
    split_ifs with hfar
    · have hlt : S.degHigh < max jl.1 jl.2 := lt_of_le_of_lt (by omega) hfar
      refine add_le_add (Finset.sum_le_sum fun n _ => ?_) (Finset.sum_le_sum fun n hn => vel_bound hd hn hlt.le _)
      split_ifs with hc
      · exact pair_bound hd hc _
      · exact mul_nonneg (by positivity) (sumSq_nonneg _)
    · exact g0

lemma far_row (hd : IsCellData α c K S B Cl R) (T1 : Finset ℤ) (W : ℤ → ℕ → ℕ → Fin 3 → Fin 3 → ℂ)
    (V : ℤ → ℕ → ℕ → Fin 3 → ℂ)
    (hW : ∀ n ∈ T1, Summable (fun jl : ℕ × ℕ => sumSq (W n jl.1 jl.2)))
    (hV : ∀ n ∈ S.resolved, Summable (fun jl : ℕ × ℕ => vecSq (V n jl.1 jl.2))) :
    Summable (fun jl : ℕ × ℕ => if S.degNear < max jl.1 jl.2 then
      (∑ n ∈ T1, (CellScalars.sigmaWeightedPair (W n jl.1 jl.2) (W n jl.1 jl.2)
          (S.symWeight n jl.1 jl.2) (S.antiWeight n jl.1 jl.2)).re)
        + ∑ n ∈ S.resolved, vecSq (V n jl.1 jl.2) / S.velWeight n jl.1 jl.2
      else 0) := by
  have h := far_y hd T1 W V hW hV
  refine h.congr fun jl => ?_
  obtain ⟨_, _, hdeg⟩ := hd.scalars.degrees
  split_ifs with hfar
  · have hlt : S.degHigh < max jl.1 jl.2 := lt_of_le_of_lt (by omega) hfar
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ite_eq_left (Or.inr hlt), swp_self]
  · rfl

end CellSharpBoundInternal

namespace CellSharpBoundInternal

lemma pen_hi {hs ha : ℝ} (hs0 : 0 < hs) (ha0 : 0 < ha) (σ Z : Fin 3 → Fin 3 → ℂ) :
    strainPen hs ha σ Z ≤ 2 * (hs * symSq σ + ha * antiSq σ) + (symSq Z / hs + antiSq Z / ha) := by
  have e1 := Finset.sum_nonneg fun (a : Fin 3) (_ : a ∈ Finset.univ) => Finset.sum_nonneg
    fun (b : Fin 3) (_ : b ∈ Finset.univ) =>
      sub_nonneg.2 (two_mul_re_mul_conj_le_young hs0 ((σ a b + σ b a) / 2) ((Z a b + Z b a) / 2))
  have e2 := Finset.sum_nonneg fun (a : Fin 3) (_ : a ∈ Finset.univ) => Finset.sum_nonneg
    fun (b : Fin 3) (_ : b ∈ Finset.univ) =>
      sub_nonneg.2 (two_mul_re_mul_conj_le_young ha0 ((σ a b - σ b a) / 2) ((Z a b - Z b a) / 2))
  unfold strainPen symSq antiSq entryPairing
  simp only [Complex.add_re, Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div] at e1 e2 ⊢
  linarith

lemma vpen_hi {hv : ℝ} (hv0 : 0 < hv) (τ Z : Fin 3 → ℂ) :
    velPen hv τ Z ≤ 2 * (hv * vecSq τ) + vecSq Z / hv := by
  have e1 := Finset.sum_nonneg fun (a : Fin 3) (_ : a ∈ Finset.univ) => sub_nonneg.2 (two_mul_re_mul_conj_le_young hv0 (τ a) (Z a))
  unfold velPen vecSq CellFormula.pairC
  simp only [Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div] at e1 ⊢
  linarith

lemma symSq_add_le (Y W : Fin 3 → Fin 3 → ℂ) :
    symSq (fun a b => Y a b + W a b) ≤ 2 * symSq Y + 2 * symSq W := by
  unfold symSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [show (Y a b + W a b + (Y b a + W b a)) / 2 = (Y a b + Y b a) / 2 + (W a b + W b a) / 2 by ring]
  exact norm_add_sq_le_two_mul _ _

lemma antiSq_add_le (Y W : Fin 3 → Fin 3 → ℂ) :
    antiSq (fun a b => Y a b + W a b) ≤ 2 * antiSq Y + 2 * antiSq W := by
  unfold antiSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [show (Y a b + W a b - (Y b a + W b a)) / 2 = (Y a b - Y b a) / 2 + (W a b - W b a) / 2 by ring]
  exact norm_add_sq_le_two_mul _ _

lemma vecSq_add_le (Y W : Fin 3 → ℂ) : vecSq (fun a => Y a + W a) ≤ 2 * vecSq Y + 2 * vecSq W := by
  unfold vecSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => norm_add_sq_le_two_mul _ _

lemma strain_abs {hs ha : ℝ} (hs0 : 0 < hs) (ha0 : 0 < ha) (σ Y W : Fin 3 → Fin 3 → ℂ) (q : Prop) [Decidable q] :
    |strainPen hs ha σ (fun i j => Y i j + if q then W i j else 0)|
      ≤ 2 * (hs * symSq σ + ha * antiSq σ) + 2 * (symSq Y / hs + antiSq Y / ha)
        + (if q then 2 * (symSq W / hs + antiSq W / ha) else 0) := by
  have hσ : 0 ≤ hs * symSq σ + ha * antiSq σ :=
    add_nonneg (mul_nonneg hs0.le (symSq_nonneg' _)) (mul_nonneg ha0.le (antiSq_nonneg' _))
  have hY : 0 ≤ symSq Y / hs + antiSq Y / ha :=
    add_nonneg (div_nonneg (symSq_nonneg' _) hs0.le) (div_nonneg (antiSq_nonneg' _) ha0.le)
  have hZ : symSq (fun i j => Y i j + if q then W i j else 0) / hs
      + antiSq (fun i j => Y i j + if q then W i j else 0) / ha
      ≤ 2 * (symSq Y / hs + antiSq Y / ha) + (if q then 2 * (symSq W / hs + antiSq W / ha) else 0) := by
    by_cases hq : q
    · simp only [hq, ite_true]
      have f1 := div_le_div_of_nonneg_right (symSq_add_le Y W) hs0.le
      have f2 := div_le_div_of_nonneg_right (antiSq_add_le Y W) ha0.le
      have e : (2 * symSq Y + 2 * symSq W) / hs + (2 * antiSq Y + 2 * antiSq W) / ha
          = 2 * (symSq Y / hs + antiSq Y / ha) + 2 * (symSq W / hs + antiSq W / ha) := by ring
      linarith
    · simp only [hq, ite_false, add_zero]
      linarith
  have hZ0 : 0 ≤ symSq (fun i j => Y i j + if q then W i j else 0) / hs
      + antiSq (fun i j => Y i j + if q then W i j else 0) / ha :=
    add_nonneg (div_nonneg (symSq_nonneg' _) hs0.le) (div_nonneg (antiSq_nonneg' _) ha0.le)
  have lo := pen_ge hs0 ha0 σ (fun i j => Y i j + if q then W i j else 0)
  have hi := pen_hi hs0 ha0 σ (fun i j => Y i j + if q then W i j else 0)
  rw [abs_le]
  constructor <;> linarith

lemma vel_abs {hv : ℝ} (hv0 : 0 < hv) (τ Y W : Fin 3 → ℂ) :
    |velPen hv τ (fun i => Y i + W i)| ≤ 2 * (hv * vecSq τ) + 2 * (vecSq Y / hv) + 2 * (vecSq W / hv) := by
  have hτ : 0 ≤ hv * vecSq τ := mul_nonneg hv0.le (vecSq_nonneg _)
  have hY : 0 ≤ vecSq Y / hv := div_nonneg (vecSq_nonneg _) hv0.le
  have hW : 0 ≤ vecSq W / hv := div_nonneg (vecSq_nonneg _) hv0.le
  have f := div_le_div_of_nonneg_right (vecSq_add_le Y W) hv0.le
  have e : (2 * vecSq Y + 2 * vecSq W) / hv = 2 * (vecSq Y / hv) + 2 * (vecSq W / hv) := by ring
  have lo := vel_ge hv0 τ (fun i => Y i + W i)
  have hi := vpen_hi hv0 τ (fun i => Y i + W i)
  rw [abs_le]
  constructor <;> linarith

end CellSharpBoundInternal

namespace CellSharpBoundInternal

variable {α : ℝ} {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
  {Cl : CellClasses} {slots : ℕ} {R : CellRows N slots k}

lemma far_a (hd : IsCellData α c K S B Cl R) (μ : Fin N → ℝ) (κ ζ : Fin k → ℝ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (σ : ℤ → ℕ → ℕ → Fin 3 → Fin 3 → ℂ) (τ : ℤ → ℕ → ℕ → Fin 3 → ℂ)
    (Y W : ℤ → ℕ → ℕ → Fin 3 → Fin 3 → ℂ) (Yv Wv : ℤ → ℕ → ℕ → Fin 3 → ℂ)
    (hT : ∀ n j l, CellScalars.targetStrain c K S R B μ κ ζ v G n j l
      = fun i q => Y n j l i q + if n ∈ S.resolved ∪ S.band then W n j l i q else 0)
    (hTv : ∀ n j l, CellScalars.targetVelocity c K S R B μ v G n j l = fun i => Yv n j l i + Wv n j l i)
    (hE : Summable (fun jl : ℕ × ℕ => if S.degNear < max jl.1 jl.2 then
            (∑ n ∈ R.yModes, (S.symWeight n jl.1 jl.2 * symSq (σ n jl.1 jl.2)
              + S.antiWeight n jl.1 jl.2 * antiSq (σ n jl.1 jl.2)))
            + ∑ n ∈ S.resolved, S.velWeight n jl.1 jl.2 * vecSq (τ n jl.1 jl.2)
          else 0))
    (hb : Summable (fun jl : ℕ × ℕ => if S.degNear < max jl.1 jl.2 then
      (∑ n ∈ R.yModes, if (n ∉ S.resolved ∨ S.degHigh < max jl.1 jl.2) then
          symSq (Y n jl.1 jl.2) / S.symWeight n jl.1 jl.2 + antiSq (Y n jl.1 jl.2) / S.antiWeight n jl.1 jl.2
        else 0)
        + ∑ n ∈ S.resolved, vecSq (Yv n jl.1 jl.2) / S.velWeight n jl.1 jl.2
      else 0))
    (hw : Summable (fun jl : ℕ × ℕ => if S.degNear < max jl.1 jl.2 then
      (∑ n ∈ S.resolved ∪ S.band, if (n ∉ S.resolved ∨ S.degHigh < max jl.1 jl.2) then
          symSq (W n jl.1 jl.2) / S.symWeight n jl.1 jl.2 + antiSq (W n jl.1 jl.2) / S.antiWeight n jl.1 jl.2
        else 0)
        + ∑ n ∈ S.resolved, vecSq (Wv n jl.1 jl.2) / S.velWeight n jl.1 jl.2
      else 0)) :
    Summable (CellScalars.sharpFarTerm c K S R B μ κ ζ v G σ τ) := by
  obtain ⟨_, _, hdeg⟩ := hd.scalars.degrees
  refine Summable.of_norm_bounded ((hE.mul_left 2).add ((hb.mul_left 2).add (hw.mul_left 2))) fun jl => ?_
  rw [Real.norm_eq_abs]
  unfold CellScalars.sharpFarTerm
  by_cases hfar : S.degNear < max jl.1 jl.2
  · have hlt : S.degHigh < max jl.1 jl.2 := lt_of_le_of_lt (by omega) hfar
    have hcnd : ∀ n : ℤ, n ∉ S.resolved ∨ S.degHigh < max jl.1 jl.2 := fun _ => Or.inr hlt
    simp only [hfar, ite_true]
    have eB : (∑ n ∈ R.yModes, if (n ∉ S.resolved ∨ S.degHigh < max jl.1 jl.2) then
          symSq (Y n jl.1 jl.2) / S.symWeight n jl.1 jl.2 + antiSq (Y n jl.1 jl.2) / S.antiWeight n jl.1 jl.2
        else 0) = ∑ n ∈ R.yModes,
          (symSq (Y n jl.1 jl.2) / S.symWeight n jl.1 jl.2 + antiSq (Y n jl.1 jl.2) / S.antiWeight n jl.1 jl.2) :=
      Finset.sum_congr rfl fun n _ => ite_eq_left (hcnd n)
    have eW : (∑ n ∈ S.resolved ∪ S.band, if (n ∉ S.resolved ∨ S.degHigh < max jl.1 jl.2) then
          symSq (W n jl.1 jl.2) / S.symWeight n jl.1 jl.2 + antiSq (W n jl.1 jl.2) / S.antiWeight n jl.1 jl.2
        else 0) = ∑ n ∈ S.resolved ∪ S.band,
          (symSq (W n jl.1 jl.2) / S.symWeight n jl.1 jl.2 + antiSq (W n jl.1 jl.2) / S.antiWeight n jl.1 jl.2) :=
      Finset.sum_congr rfl fun n _ => ite_eq_left (hcnd n)
    have hS : ∀ n ∈ R.yModes, |CellScalars.sharpStrainTerm c K S R B μ κ ζ v G σ n jl.1 jl.2|
        ≤ 2 * (S.symWeight n jl.1 jl.2 * symSq (σ n jl.1 jl.2) + S.antiWeight n jl.1 jl.2 * antiSq (σ n jl.1 jl.2))
          + 2 * (symSq (Y n jl.1 jl.2) / S.symWeight n jl.1 jl.2 + antiSq (Y n jl.1 jl.2) / S.antiWeight n jl.1 jl.2)
          + (if n ∈ S.resolved ∪ S.band then
              2 * (symSq (W n jl.1 jl.2) / S.symWeight n jl.1 jl.2 + antiSq (W n jl.1 jl.2) / S.antiWeight n jl.1 jl.2)
            else 0) := by
      intro n _
      unfold CellScalars.sharpStrainTerm
      rw [ite_eq_left (hcnd n), hT]
      exact strain_abs (sym_pos hd (hcnd n)) (anti_pos hd (hcnd n)) _ _ _ _
    have hV : ∀ n ∈ S.resolved, |CellScalars.sharpVelocityTerm c K S R B μ v G τ n jl.1 jl.2|
        ≤ 2 * (S.velWeight n jl.1 jl.2 * vecSq (τ n jl.1 jl.2)) + 2 * (vecSq (Yv n jl.1 jl.2) / S.velWeight n jl.1 jl.2)
          + 2 * (vecSq (Wv n jl.1 jl.2) / S.velWeight n jl.1 jl.2) := by
      intro n hn
      unfold CellScalars.sharpVelocityTerm
      rw [ite_eq_left hlt.le, hTv]
      exact vel_abs (vel_pos hd hn hlt.le) _ _ _
    have s1 := Finset.abs_sum_le_sum_abs (fun n => CellScalars.sharpStrainTerm c K S R B μ κ ζ v G σ n jl.1 jl.2) R.yModes
    have s2 := Finset.sum_le_sum hS
    have s3 := Finset.abs_sum_le_sum_abs (fun n => CellScalars.sharpVelocityTerm c K S R B μ v G τ n jl.1 jl.2) S.resolved
    have s4 := Finset.sum_le_sum hV
    simp only [Finset.sum_add_distrib] at s2 s4
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hd.yModes_contain] at s2
    simp only [← Finset.mul_sum] at s2 s4
    have s5 := abs_add_le (∑ n ∈ R.yModes, CellScalars.sharpStrainTerm c K S R B μ κ ζ v G σ n jl.1 jl.2)
      (∑ n ∈ S.resolved, CellScalars.sharpVelocityTerm c K S R B μ v G τ n jl.1 jl.2)
    rw [eB, eW]
    simp only [Finset.sum_add_distrib] at s2 s4 ⊢
    linarith
  · simp [hfar]

end CellSharpBoundInternal

open CellSharpBoundInternal in
theorem cellSharpBound_of (h1 : SharpTargetSquareStatement) (h2 : SharpCoreStatement) :
    CellSharpBoundStatement := by
  intro α hα1 hα2 k N c hc K S B Cl slots R hd hax x hx ζ μ hμ
  obtain ⟨hY, hV, hX, hXv⟩ := h1 α hα1 hα2 c hc K S B Cl R hd hax x hx ζ
  obtain ⟨σ, τ, hE, hmain⟩ := h2 α hα1 hα2 c hc K S B Cl R hd hax x hx ζ μ hμ
  have sY : ∀ n ∈ R.yModes, Summable (fun jl : ℕ × ℕ => sumSq (fun a b =>
      B.coef K (fun p => CellScalars.yFolded c K S x.2.2.2.1 ζ x.1 x.2.1 n p a b) jl.1 jl.2)) :=
    fun n hn => sumSq_summable
      (fun jl a b => B.coef K (fun p => CellScalars.yFolded c K S x.2.2.2.1 ζ x.1 x.2.1 n p a b) jl.1 jl.2)
      (fun a b => coef_summable hd.bases _ (hY n hn a b).1 (hY n hn a b).2)
  have sV : ∀ n ∈ S.resolved, Summable (fun jl : ℕ × ℕ => vecSq (fun a =>
      B.coef K (fun p => CellScalars.yVelocity c K S x.1 x.2.1 n p a) jl.1 jl.2)) :=
    fun n hn => vecSq_summable
      (fun jl a => B.coef K (fun p => CellScalars.yVelocity c K S x.1 x.2.1 n p a) jl.1 jl.2)
      (fun a => coef_summable hd.bases _ (hV n hn a).1 (hV n hn a).2)
  have sW : ∀ n ∈ S.resolved ∪ S.band, Summable (fun jl : ℕ × ℕ => sumSq (fun i q =>
      ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) jl.1 jl.2)) :=
    fun n hn => combo_summable R.rowSet μ
      (fun a jl i q => B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) jl.1 jl.2)
      (fun a ha i q => coef_summable hd.bases _ (hX a ha n hn i q).1 (hX a ha n hn i q).2)
  have sWv : ∀ n ∈ S.resolved, Summable (fun jl : ℕ × ℕ => vecSq (fun i =>
      ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n p i) jl.1 jl.2)) :=
    fun n hn => combo_vec_summable R.rowSet μ
      (fun a jl i => B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n p i) jl.1 jl.2)
      (fun a ha i => coef_summable hd.bases _ (hXv a ha n hn i).1 (hXv a ha n hn i).2)
  have hb := far_y hd R.yModes
    (fun n j l a b => B.coef K (fun p => CellScalars.yFolded c K S x.2.2.2.1 ζ x.1 x.2.1 n p a b) j l)
    (fun n j l a => B.coef K (fun p => CellScalars.yVelocity c K S x.1 x.2.1 n p a) j l) sY sV
  have hw := far_y hd (S.resolved ∪ S.band)
    (fun n j l i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) *
      B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) j l)
    (fun n j l i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) *
      B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n p i) j l) sW sWv
  have hr := far_row hd (S.resolved ∪ S.band)
    (fun n j l i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) *
      B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) j l)
    (fun n j l i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) *
      B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n p i) j l) sW sWv
  refine ⟨σ, τ, far_a hd μ x.2.2.2.1 ζ x.1 x.2.1 σ τ
    (fun n j l a b => B.coef K (fun p => CellScalars.yFolded c K S x.2.2.2.1 ζ x.1 x.2.1 n p a b) j l)
    (fun n j l i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) *
      B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) j l)
    (fun n j l a => B.coef K (fun p => CellScalars.yVelocity c K S x.1 x.2.1 n p a) j l)
    (fun n j l i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) *
      B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n p i) j l)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hE hb hw, hb, hr, hmain⟩

end CellAnalysis

end CellCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellAnalysis

open MeasureTheory in
/-- Let `w p = K.lineWeight p.1`, let `F` be almost everywhere strongly measurable on `K.rect` with
`p ↦ w p * ‖F p‖ ^ 2` integrable on `K.rect`, and let `P` be continuous. Then `F - P` is almost
everywhere strongly measurable on `K.rect` and `p ↦ w p * ‖F p - P p‖ ^ 2` is integrable on
`K.rect`. By `‖F p - P p‖ ^ 2 ≤ 2 * ‖F p‖ ^ 2 + 2 * ‖P p‖ ^ 2`. -/
theorem sub_int (K : CellBox) (F P : ℝ × ℝ → ℂ) (hF : AEStronglyMeasurable F (volume.restrict K.rect))
    (hF2 : IntegrableOn (fun p => K.lineWeight p.1 * ‖F p‖ ^ 2) K.rect) (hP : Continuous P) :
    AEStronglyMeasurable (fun p => F p - P p) (volume.restrict K.rect) ∧
    IntegrableOn (fun p => K.lineWeight p.1 * ‖F p - P p‖ ^ 2) K.rect := by
  have hm : AEStronglyMeasurable (fun p => F p - P p) (volume.restrict K.rect) := hF.sub hP.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  have hPi : IntegrableOn (fun p => K.lineWeight p.1 * ‖P p‖ ^ 2) K.rect :=
    (((lineWeight_cont K).comp continuous_fst).mul (hP.norm.pow 2)).continuousOn.integrableOn_compact
      (rect_compact K)
  refine Integrable.mono' ((hF2.add hPi).const_mul 2)
    ((((lineWeight_cont K).comp continuous_fst).aestronglyMeasurable).mul (hm.norm.pow 2)) ?_
  refine (ae_restrict_iff' (rect_meas K)).2 (Filter.Eventually.of_forall fun p hp => ?_)
  have hw := CellSharpBoundInternal.lw_nonneg (K := K) hp.1.1
  rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _))]
  have h1 : ‖F p - P p‖ ≤ ‖F p‖ + ‖P p‖ := norm_sub_le _ _
  have h2 : ‖F p - P p‖ ^ 2 ≤ 2 * ‖F p‖ ^ 2 + 2 * ‖P p‖ ^ 2 := by
    nlinarith [norm_nonneg (F p - P p), norm_nonneg (F p), norm_nonneg (P p), sq_nonneg (‖F p‖ - ‖P p‖)]
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

end Breakdown.CellCert.CellAnalysis
