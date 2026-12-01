/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.HeatComparisonStatements
public import NavierStokes.Unforced.FreqTr.BilinTestFormula
public import NavierStokes.Unforced.FreqTr.H1Consistency
public import PDE.Analysis.Complex.Coef
public import PDE.Analysis.Complex.Definitions

/-!
# The projection in the whole-space source operator removes the component along the frequency

The source operator `Freq.heatDivFree τ` contains the orthogonal projection of `L²` onto `Freq.X`,
which we compute on the Fourier side. `Breakdown.Periodic.heatDivFreeFactor` shows, given three
properties of the realization, that for `τ > 0` and `A` in `L²` that vanishes outside a ball,
`heatDivFree τ A` is `2π|ξ|` times an element of `Freq.X` with the values `e^(-4π²τ|ξ|²) P_ξ Â(ξ)`.
`NavierStokes.Unforced.Torus.HeatComparison` passes it to `Breakdown.Periodic.r3ValueFormula_of`.

## Motivation

The source operator `Freq.heatDivFree τ` is defined with the orthogonal projection of `L²`
onto the subspace `Freq.X`. What does it do on the Fourier side? This module proves that the
projection removes the component along `ξ`, and so writes `heatDivFree τ A` as `2π|ξ|` times
an explicit element, the proposition `Breakdown.Periodic.HeatDivFreeFactor`. It serves the
heat comparison of the torus chain (question `unforced`).

## The idea

`Freq.X` is the subspace of `L²(ℝ³; ℂ³)` of the functions `W` with `conj W(-ξ) = W(ξ)` and
with no component along `ξ`. For a real field `A` the transform `W = Â` has the first
property. Then `s = W` minus its component along `ξ` lies in `Freq.X`, and so do
`e^(-4π²τ|ξ|²) s` and `2π|ξ| e^(-4π²τ|ξ|²) s`, because the two multipliers are even. The
difference between `2π|ξ| e^(-4π²τ|ξ|²) W` and the last element points along `ξ`, so it is
orthogonal to `Freq.X`. Hence the projection of the first is the last, and `heatDivFree τ A`
has the values `2π|ξ| e^(-4π²τ|ξ|²) P_ξ Â(ξ)`.

## Main results

* **all** `Breakdown.Periodic.heatDivFreeFactor`: for `τ > 0` and every `A` in `L²` that
  vanishes almost everywhere outside a ball there is `g` in `Freq.X` with the values
  `e^(-4π²τ|ξ|²) P_ξ Â(ξ)` almost everywhere such that `heatDivFree τ A` equals `2π|ξ|` times
  `g` almost everywhere. Hypotheses: `Freq.FieldOpRealized`, `Freq.FreqTrL1L2`,
  `Freq.FreqTrConjSym`.
* **general lemma** `Breakdown.Periodic.DivFreeProjection.Internal.divFree_mem_sig`: for `W` in `L²`
  with the reflection symmetry, `W` minus its component along `ξ` lies in `Freq.X`.
* **general lemma** `Breakdown.Periodic.DivFreeProjection.Internal.divFreeVec_eq`: `divFreeVec ξ c`
  is `c` minus its component along `ξ` (`longitudinal ξ c`).
* **general lemma** `Breakdown.Periodic.DivFreeProjection.Internal.freqTr_ae`: for `A` in `L²` that
  vanishes almost everywhere outside a ball, the `L²` Fourier transform agrees almost
  everywhere with the integral transform `freqTrVec A`.
* **general lemma** `Breakdown.Periodic.DivFreeProjection.Internal.inner_longitudinal`,
  `Breakdown.Periodic.DivFreeProjection.Internal.longitudinal_proj`: the component along `ξ`
  is symmetric for the real inner product and vanishes on `z` minus its own component.
* **general lemma** `Breakdown.Periodic.DivFreeProjection.Internal.heat_ae`, `Breakdown.Freq.phi_ae`
  (in `NavierStokes.Unforced.FreqTr.BilinTestFormula`): the two multiplier operators act pointwise
  almost everywhere.
* and 8 further lemmas.

## Relations

The proposition and `Breakdown.Periodic.divFreeVec` are defined in
`NavierStokes.Unforced.Torus.HeatComparisonStatements`. The proof uses
`NavierStokes.Unforced.FreqTr.BilinTestFormula` and
`NavierStokes.Unforced.FreqTr.H1Consistency`. `NavierStokes.Unforced.Torus.HeatComparison`
passes the result to `Breakdown.Periodic.r3ValueFormula_of`;
`NavierStokes.Unforced.Torus.HeatComparisonFreeR3` and
`NavierStokes.Unforced.Torus.HeatComparisonInverse` use the internal lemmas.

## What stays open

Nothing inside the module: the statement holds for every source with support in a ball, given
three properties of the whole-space realization that `NavierStokes.Unforced.Torus.Main`
supplies.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace DivFreeProjection.Internal

open Freq Freq.Internal.H1Consistency

/-- `divFreeVec ξ c` is `c` minus its component along `ξ` (`longitudinal ξ c`). -/
theorem divFreeVec_eq (ξ : Space) (c : Coef) : divFreeVec ξ c = c - longitudinal ξ c := by
  unfold divFreeVec
  split_ifs with h
  · subst h
    simp [longitudinal]
  · congr 1
    ext j
    rw [Freq.longitudinal_coord]
    simp only [PiLp.smul_apply, smul_eq_mul, complexifyVec]
    simp [div_eq_mul_inv, mul_comm]

theorem longitudinal_proj (ξ : Space) (z : Coef) : longitudinal ξ (z - longitudinal ξ z) = 0 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [longitudinal]
  have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hξ)
  set S : ℂ := ∑ i, ((ξ i : ℝ) : ℂ) * z i with hS
  have hr : (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((∑ i, (ξ i) ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ hn, Complex.ofReal_one]
  have hs : ∑ i, ((ξ i : ℝ) : ℂ) * (z - longitudinal ξ z) i = 0 := by
    simp only [PiLp.sub_apply, Freq.longitudinal_coord, mul_sub, Finset.sum_sub_distrib, ← hS]
    rw [Finset.sum_congr rfl (fun i _ => show ((ξ i : ℝ) : ℂ) * ((((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * S * ((ξ i : ℝ) : ℂ)) =
        ((((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * S) * (((ξ i) ^ 2 : ℝ) : ℂ) by push_cast; ring), ← Finset.mul_sum]
    rw [← Complex.ofReal_sum]
    linear_combination (-S) * hr
  ext j
  rw [Freq.longitudinal_coord, hs]
  simp

theorem inner_longitudinal (ξ : Space) (a b : Coef) :
    inner ℝ (longitudinal ξ a) b = inner ℝ a (longitudinal ξ b) := by
  rw [real_inner_eq_re_inner_coef, real_inner_eq_re_inner_coef]
  congr 1
  rw [Freq.longitudinal_eq, Freq.longitudinal_eq, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, ← inner_conj_symm a (freqVec ξ)]
  simp only [Complex.conj_ofReal]
  ring

/-- If `FreqTrL1L2` holds and `A` in `L²` vanishes almost everywhere outside a ball, the `L²`
Fourier transform of `A` agrees almost everywhere with `freqTrVec A`. Here `freqTrVec A` is the
Fourier integral of `A`, and `FreqTrL1L2` says that the `L²` Fourier transform of a function in `L¹`
and `L²` is its Fourier integral almost everywhere. -/
theorem freqTr_ae (h2 : FreqTrL1L2) {b' : ℝ} {A : L2R}
    (hA : ∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) :
    (freqTrR (Freq.complexify A) : Space → PDE.Analysis.Coef) =ᵐ[volume] freqTrVec (⇑A) := by
  set f : Space → PDE.Analysis.Coef := fun x => complexifyVec (A x) with hf
  have hf2 : MemLp f 2 volume := complexifyVec.comp_memLp' (Lp.memLp A)
  have hind : (Metric.closedBall (0 : Space) b').indicator f =ᵐ[volume] f := by
    filter_upwards [hA] with y hy
    by_cases hyB : y ∈ Metric.closedBall (0 : Space) b'
    · exact indicator_of_mem hyB f
    · rw [indicator_of_notMem hyB, hf]
      simp [hy hyB]
  have hf1 : MemLp f 1 volume := by
    have h := (hf2.ae_eq hind.symm).mono_exponent_of_measure_support_ne_top
      (p := 1) (s := Metric.closedBall (0 : Space) b') (fun x hx => indicator_of_notMem hx f)
      measure_closedBall_lt_top.ne (by norm_num)
    exact h.ae_eq hind
  have hc : Freq.complexify A = toLpOrZero 2 f := by
    apply Lp.ext
    filter_upwards [Freq.coe_complexify A, Freq.toLpOrZero_ae hf2] with x e1 e2
    rw [e1, e2]
  rw [hc]
  exact h2 f hf1 hf2

theorem heatFactor_neg (τ : ℝ) (ξ : Space) : Freq.heatFactor τ (-ξ) = Freq.heatFactor τ ξ := by
  simp [Freq.heatFactor, norm_neg]

theorem norm_heat_smul_le (τ : ℝ) (ξ : Space) :
    ‖Freq.heatFactor τ ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef‖ ≤ 1 := by
  refine (norm_smul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans ?_
  unfold Freq.heatFactor
  rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have : 0 ≤ 4 * π ^ 2 * max τ 0 * ‖ξ‖ ^ 2 := by positivity
  linarith

theorem heat_ae (h1 : FieldOpRealized) (τ : ℝ) (f : L2C) :
    (fieldOp id (fun ξ => Freq.heatFactor τ ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef) f : Space → PDE.Analysis.Coef)
      =ᵐ[volume] fun ξ => Freq.heatFactor τ ξ • f ξ := by
  have hc : Continuous (fun ξ : Space => Freq.heatFactor τ ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef) := by
    unfold Freq.heatFactor; fun_prop
  have := Freq.fieldOp_id_ae h1 hc.aestronglyMeasurable
    (norm_heat_smul_le τ) f
  simpa using this

/-- If `FieldOpRealized` holds and `W` in `L²` has the reflection symmetry `reflConj W = W`, then
`W` minus its component along `ξ` lies in `Sig`. In symbols, `W - fieldOp id longitudinal W ∈ Sig`,
and `Sig` is the subspace `Freq.X`. -/
theorem divFree_mem_sig (h1 : FieldOpRealized) (W : L2C) (hW : reflConj W = W) :
    W - fieldOp id longitudinal W ∈ Sig := by
  have hs : ((W - fieldOp id longitudinal W : L2C) : Space → PDE.Analysis.Coef) =ᵐ[volume]
      fun ξ => W ξ - longitudinal ξ (W ξ) := by
    filter_upwards [Lp.coeFn_sub W (fieldOp id longitudinal W), Freq.longitudinal_ae h1 W] with ξ e1 e2
    rw [e1, Pi.sub_apply, e2]
  have hWh : ∀ᵐ ξ ∂volume, conjVec (W (-ξ)) = W ξ := by
    have h := Freq.reflConj_ae h1 W
    rw [hW] at h
    filter_upwards [h] with ξ e using e.symm
  rw [mem_sig_iff]
  constructor
  · apply Lp.ext
    filter_upwards [Freq.reflConj_ae h1 (W - fieldOp id longitudinal W), ae_comp_neg hs, hs, hWh]
      with ξ e1 e2 e3 e4
    rw [e1, e2, e3, map_sub, Freq.conjVec_longitudinal_neg, e4]
  · apply Lp.ext
    filter_upwards [Freq.longitudinal_ae h1 (W - fieldOp id longitudinal W), hs,
      Lp.coeFn_zero PDE.Analysis.Coef 2 (volume : Measure Space)] with ξ e1 e2 e3
    rw [e1, e2, e3, longitudinal_proj]
    rfl

theorem ae_longitudinal_of_mem (h1 : FieldOpRealized) {t : L2C} (ht : t ∈ Sig) :
    ∀ᵐ ξ ∂volume, longitudinal ξ (t ξ) = 0 := by
  have h := Freq.longitudinal_ae h1 t
  rw [((mem_sig_iff t).1 ht).2] at h
  filter_upwards [h, Lp.coeFn_zero PDE.Analysis.Coef 2 (volume : Measure Space)] with ξ e1 e2
  rw [← e1, e2]
  rfl

end DivFreeProjection.Internal

open DivFreeProjection.Internal Freq.Internal.H1Consistency in
/-- If `Freq.FieldOpRealized`, `Freq.FreqTrL1L2` and `Freq.FreqTrConjSym` hold, then
`HeatDivFreeFactor` holds. That proposition says: for `τ > 0` and every `A` in `L²` that vanishes
almost everywhere outside a ball there is `g` in `Freq.X` such that `heatDivFree τ A` equals `2π|ξ|`
times `g` almost everywhere. The values of `g` are `e^(-4π²τ|ξ|²) P_ξ Â(ξ)` almost everywhere, with
`P_ξ = divFreeVec ξ` and `Â = freqTrVec A`. -/
theorem heatDivFreeFactor (h1 : Freq.FieldOpRealized) (h2 : Freq.FreqTrL1L2)
    (h3 : Freq.FreqTrConjSym) : HeatDivFreeFactor := by
  intro b' τ hτ A hA
  set W : Freq.L2C := Freq.freqTrR (Freq.complexify A) with hWdef
  set s : Freq.L2C := W - Freq.fieldOp id Freq.longitudinal W with hsdef
  set H := Freq.fieldOp id (fun ξ => Freq.heatFactor τ ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef) with hHdef
  set M := Freq.fieldOp id (fun ξ => Freq.phiFactor τ ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef) with hMdef
  have hWfreqTr := freqTr_ae h2 hA
  have hs : (s : Space → PDE.Analysis.Coef) =ᵐ[volume] fun ξ => W ξ - Freq.longitudinal ξ (W ξ) := by
    filter_upwards [Lp.coeFn_sub W (Freq.fieldOp id Freq.longitudinal W), Freq.longitudinal_ae h1 W]
      with ξ e1 e2
    rw [e1, Pi.sub_apply, e2]
  have hsig : s ∈ Freq.Sig := divFree_mem_sig h1 W (h3 A)
  have hg : H s ∈ Freq.Sig := mem_sig_of_ae h1 hsig (Freq.heatFactor τ) (DivFreeProjection.Internal.heatFactor_neg τ) (heat_ae h1 τ s)
  have hv : M s ∈ Freq.Sig := mem_sig_of_ae h1 hsig (Freq.phiFactor τ) (Freq.phiFactor_neg τ) (Freq.phi_ae h1 hτ s)
  have hp : (Freq.projX (M W) : Freq.L2C) = M s := by
    rw [Freq.projX, Submodule.coe_orthogonalProjectionOnto_apply]
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv
    intro t ht
    rw [MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_sub (M W) (M s), Freq.phi_ae h1 hτ W, Freq.phi_ae h1 hτ s, hs,
      ae_longitudinal_of_mem h1 ht] with ξ e1 e2 e3 e4 e5
    rw [e1, Pi.sub_apply, e2, e3, e4, ← smul_sub, sub_sub_cancel, real_inner_smul_left,
      inner_longitudinal, e5, inner_zero_right, mul_zero]
    rfl
  have hhl : (Freq.heatDivFree τ A : Freq.L2C) = M s := hp
  refine ⟨⟨H s, hg⟩, ?_, ?_⟩
  · filter_upwards [heat_ae h1 τ s, hs, hWfreqTr] with ξ e1 e2 e3
    show (H s : Space → PDE.Analysis.Coef) ξ = _
    rw [e1, e2, e3, divFreeVec_eq]
  · unfold Freq.IsHalfSspOf
    rw [hhl]
    filter_upwards [Freq.phi_ae h1 hτ s, heat_ae h1 τ s] with ξ e1 e2
    show (M s : Space → PDE.Analysis.Coef) ξ = _ • (H s : Space → PDE.Analysis.Coef) ξ
    rw [e1, e2, smul_smul]
    congr 1
    unfold Freq.phiFactor Freq.heatFactor
    rw [max_eq_left hτ.le]

end Breakdown.Periodic
