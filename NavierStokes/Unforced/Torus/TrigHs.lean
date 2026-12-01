/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.StatementsCoeff
public import NavierStokes.Unforced.Space.Coord
public import PDE.Analysis.Complex.Coef
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The Sobolev inequality between `L⁶` and `H¹` for trigonometric polynomials on the cell

A trigonometric polynomial is periodic, so the Sobolev inequality of `ℝ³` does not apply to it: we
multiply it by a bump that is one on the cell and apply `‖g‖_{L⁶} ≤ C ‖∇g‖_{L²}` to the product. The
main result is `Breakdown.Periodic.trigHs`: there is `C > 0` such that for every finite set `s` of
modes, `‖∑_{k ∈ s} e^(2πi k·x) c k‖_{L⁶(cell)} ≤ C (∑_{k ∈ s} weight k ‖c k‖²)^(1/2)`.
`NavierStokes.Unforced.Torus.TorusSeries`, `NavierStokes.Unforced.Torus.Reduction` and
`NavierStokes.Unforced.Torus.Main` use it, for the `L⁶` series, the trilinear bound and the bound of
`lambdaTorus`.

## Motivation

The bilinear term on the torus is bounded with Hölder's inequality, which needs the `L⁶` norm
of a field in terms of its norm in `V`. This module proves the inequality for trigonometric
polynomials (question `unforced`). It serves the kernel bound and the shell operators of the
chain `torus`.

## The idea

A trigonometric polynomial is periodic, so the Sobolev inequality of `ℝ³` does not apply to it
directly. It is multiplied by a fixed smooth bump that equals one on the ball of radius `3`,
which contains the cell, and vanishes outside the ball of radius `4`. The inequality
`‖g‖_{L⁶} ≤ C ‖∇g‖_{L²}` for compactly supported `C¹` functions on `ℝ³` applies to the
product. The gradient of the product is bounded by the polynomial and its derivatives. Their
`L²` norms over the box `[-4, 4]³`, which consists of `8³` translates of the cell, are
computed with the orthogonality of the characters and give the weighted sum of the squared
coefficients.

## Main results

* **all** `Breakdown.Periodic.trigHs`: the proposition `TrigHs`: there is `C > 0` such that
  for every finite set `s` of modes and all coefficients `c`,
  `‖∑_{k ∈ s} e^{2πi k·x} c k‖_{L⁶(cell)} ≤ C (∑_{k ∈ s} weight k ‖c k‖²)^(1/2)`.
* **general lemma** `Breakdown.Periodic.TrigHs.Internal.integral_norm_sq_trig`: the integral of the
  squared norm of a trigonometric polynomial over a box of side `L`, a natural number, is
  `L³ ∑ ‖c k‖²`.
* **general lemma** `Breakdown.Periodic.TrigHs.Internal.integral_fderiv_cutoff_sq_le`: the `L²` norm
  squared of the gradient of the bump times the polynomial is at most a constant times
  `∑ weight k ‖c k‖²`.
* **general lemma** `Breakdown.Periodic.TrigHs.Internal.fderiv_trig_apply`: the derivative of a
  trigonometric polynomial in the direction `i` has the coefficients `2πi kᵢ c k`.

And about twenty-eight further lemmas on characters and boxes.

## Relations

The proposition is defined in `NavierStokes.Unforced.Torus.StatementsCoeff`. The proof uses
the Sobolev inequality of Mathlib for compactly supported functions. The theorem is used by
`NavierStokes.Unforced.Torus.TorusSeries`, by `NavierStokes.Unforced.Torus.Reduction` for the
trilinear bound, by `NavierStokes.Unforced.Torus.Main` for the bound of `lambdaTorus`, and by
the fractional folder.

## What stays open

Nothing: the inequality is proved for all trigonometric polynomials with values in `ℂ³`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

namespace TrigHs.Internal

def box (a b : ℝ) : Set Space := {x | ∀ i, x i ∈ Icc a b}

theorem character_neg (k : Lattice) (x : Space) :
    character (-k) x = Complex.exp (2 * π * Complex.I * ((inner ℝ (freq k) x : ℝ) : ℂ)) := by
  have h : freq (-k) = -freq k := by simp [freq, neg_smul, Finset.sum_neg_distrib]
  simp [character, h, inner_neg_left]

theorem character_neg_eq_prod (k : Lattice) (x : Space) :
    character (-k) x = ∏ i, Complex.exp (2 * π * Complex.I * (((k i : ℝ) * x i : ℝ) : ℂ)) := by
  rw [character_neg, inner_freq, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

theorem continuous_character_neg (k : Lattice) : Continuous (character (-k)) := by
  have h : character (-k) = fun x => Complex.exp (2 * π * Complex.I * ((inner ℝ (freq k) x : ℝ) : ℂ)) :=
    funext (character_neg k)
  rw [h]
  fun_prop

theorem box_eq (a b : ℝ) :
    box a b = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (Set.univ.pi fun _ => Icc a b) := by
  ext x
  simp only [box, mem_ofPred_eq, mem_preimage, mem_univ_pi]
  rfl

theorem isCompact_box (a b : ℝ) : IsCompact (box a b) := by
  have h : box a b = WithLp.toLp 2 '' (Set.univ.pi fun _ : Fin 3 => Icc a b) := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (Set.mem_univ i)
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

theorem setIntegral_box_prod (a b : ℝ) (φ : Fin 3 → ℝ → ℂ) :
    ∫ x in box a b, ∏ i, φ i (x i) = ∏ i, ∫ t in Icc a b, φ i t := by
  rw [box_eq]
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding (fun y => ∏ i, φ i (y i)) _).trans ?_
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

theorem setIntegral_box_character (a : ℝ) (L : ℕ) (n : Lattice) :
    ∫ x in box a (a + L), character (-n) x = if n = 0 then (L : ℂ) ^ 3 else 0 := by
  simp_rw [character_neg_eq_prod]
  rw [setIntegral_box_prod a (a + L) (fun i t => Complex.exp (2 * π * Complex.I * (((n i : ℝ) * t : ℝ) : ℂ)))]
  simp_rw [integral_Icc_cexp_two_pi_int_mul]
  split_ifs with hn
  · subst hn
    simp
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra h
      push Not at h
      exact hn (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem conj_character_mul (j k : Lattice) (x : Space) :
    (starRingEnd ℂ) (character (-j) x) * character (-k) x = character (-(k - j)) x := by
  rw [character_neg, character_neg, character_neg, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have h : freq (k - j) = freq k - freq j := by
    simp [freq, sub_smul, Finset.sum_sub_distrib]
  rw [h, inner_sub_left]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem integrableOn_character (a b : ℝ) (n : Lattice) : IntegrableOn (character (-n)) (box a b) :=
  (continuous_character_neg n).continuousOn.integrableOn_compact (isCompact_box a b)

/-- The integral of the squared norm of a trigonometric polynomial over a box of side `L`, a natural
number, is `L³ ∑ ‖c k‖²`. -/
theorem integral_norm_sq_trig (a : ℝ) (L : ℕ) (s : Finset Lattice) (c : Lattice → Coef) :
    ∫ x in box a (a + L), ‖trigPoly s c x‖ ^ 2 = (L : ℝ) ^ 3 * ∑ k ∈ s, ‖c k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h : ∀ x, ((‖trigPoly s c x‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ s, ∑ k ∈ s, inner ℂ (c k) (c j) * character (-(j - k)) x := by
    intro x
    rw [← inner_self_eq_ofReal_norm_sq_coef]
    simp only [trigPoly, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← conj_character_mul]
    ring
  simp_rw [h]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    (integrableOn_character _ _ _).const_mul _]
  simp_rw [integral_finsetSum _ fun k _ => (integrableOn_character _ _ _).const_mul _]
  simp_rw [integral_const_mul, setIntegral_box_character, sub_eq_zero, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, inner_self_eq_ofReal_norm_sq_coef]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [hk]
  ring


theorem hasFDerivAt_character_neg (k : Lattice) (x : Space) :
    HasFDerivAt (character (-k))
      (Complex.exp (2 * π * Complex.I * ((inner ℝ (freq k) x : ℝ) : ℂ)) •
        ((2 * π * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (freq k))))) x := by
  have h1 : HasFDerivAt (fun y : Space => ((inner ℝ (freq k) y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ (freq k))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ (freq k)).hasFDerivAt
  have h : character (-k) =
      fun y => Complex.exp (2 * π * Complex.I * ((inner ℝ (freq k) y : ℝ) : ℂ)) :=
    funext (character_neg k)
  rw [h]
  exact (h1.const_mul (2 * π * Complex.I)).cexp

theorem trig_eq (s : Finset Lattice) (c : Lattice → Coef) :
    trigPoly s c = fun x => ∑ k ∈ s, Complex.exp (2 * π * Complex.I * ((inner ℝ (freq k) x : ℝ) : ℂ)) • c k := by
  funext x
  simp only [trigPoly, character_neg]

theorem contDiff_trig (s : Finset Lattice) (c : Lattice → Coef) : ContDiff ℝ 1 (trigPoly s c) := by
  rw [trig_eq]
  refine ContDiff.sum fun k _ => ?_
  have h1 : ContDiff ℝ 1 (fun y : Space => ((inner ℝ (freq k) y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (innerSL ℝ (freq k)).contDiff
  have h2 := Complex.contDiff_exp.comp ((contDiff_const (c := 2 * π * Complex.I)).mul h1)
  exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ) (c k)).contDiff.comp h2

/-- The derivative of a trigonometric polynomial in the direction `i` has the coefficients
`2πi kᵢ c k`. -/
theorem fderiv_trig_apply (s : Finset Lattice) (c : Lattice → Coef) (x : Space) (i : Fin 3) :
    fderiv ℝ (trigPoly s c) x (unitVector i) =
      trigPoly s (fun k => (2 * π * Complex.I * (k i : ℂ)) • c k) x := by
  have h := HasFDerivAt.sum (u := s) fun k _ => (hasFDerivAt_character_neg k x).smul_const (c k)
  have e : trigPoly s c = ∑ k ∈ s, fun y => character (-k) y • c k := by
    funext y
    simp [trigPoly, Finset.sum_apply]
  rw [e, h.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, inner_freq_unitVector, trigPoly, character_neg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  push_cast
  ring

theorem norm_le_of_mem_cell {x : Space} (hx : x ∈ cell) : ‖x‖ ≤ 3 := by
  calc ‖x‖ = ‖∑ i, x i • unitVector i‖ := by rw [← vec_expand x]
    _ ≤ ∑ i, ‖x i • unitVector i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, norm_unitVector, mul_one, Real.norm_eq_abs, abs_le]
        have h := hx i
        constructor <;> linarith [h.1, h.2]
    _ = 3 := by simp

theorem mem_box_of_norm_le {x : Space} (hx : ‖x‖ ≤ 4) : x ∈ box (-4) (-4 + (8 : ℕ)) := by
  intro i
  have h := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at h
  have h2 := abs_le.1 (h.trans hx)
  constructor <;> push_cast <;> linarith [h2.1, h2.2]

def cutoff : ContDiffBump (0 : Space) := ⟨3, 4, by norm_num, by norm_num⟩

theorem norm_fderiv_cutoff_sq_le {M : ℝ} (hM : ∀ x, ‖fderiv ℝ cutoff x‖ ≤ M)
    (s : Finset Lattice) (c : Lattice → Coef) (x : Space) :
    ‖fderiv ℝ (fun y => cutoff y • trigPoly s c y) x‖ ^ 2 ≤
      (6 + 18 * M ^ 2) * (‖trigPoly s c x‖ ^ 2 +
        ∑ i, ‖trigPoly s (fun k => (2 * π * Complex.I * (k i : ℂ)) • c k) x‖ ^ 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have hd : ∀ i, ‖fderiv ℝ (fun y => cutoff y • trigPoly s c y) x (unitVector i)‖ ≤
      ‖trigPoly s (fun k => (2 * π * Complex.I * (k i : ℂ)) • c k) x‖ + M * ‖trigPoly s c x‖ := by
    intro i
    rw [fderiv_fun_smul ((cutoff.contDiff (n := 1)).differentiable one_ne_zero x)
      ((contDiff_trig s c).differentiable one_ne_zero x)]
    rw [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, fderiv_trig_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg cutoff.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) cutoff.le_one
    · rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖fderiv ℝ cutoff x (unitVector i)‖ ≤ ‖fderiv ℝ cutoff x‖ * ‖unitVector i‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M := by rw [norm_unitVector, mul_one]; exact hM x
  have h1 := opNorm_le_sum (fderiv ℝ (fun y => cutoff y • trigPoly s c y) x)
  rw [Fin.sum_univ_three] at h1 ⊢
  have h0 := hd 0
  have h1' := hd 1
  have h2 := hd 2
  set D := ‖fderiv ℝ (fun y => cutoff y • trigPoly s c y) x‖
  set a0 := ‖trigPoly s (fun k => (2 * π * Complex.I * (k 0 : ℂ)) • c k) x‖
  set a1 := ‖trigPoly s (fun k => (2 * π * Complex.I * (k 1 : ℂ)) • c k) x‖
  set a2 := ‖trigPoly s (fun k => (2 * π * Complex.I * (k 2 : ℂ)) • c k) x‖
  set B := ‖trigPoly s c x‖
  have hD : 0 ≤ D := norm_nonneg _
  have ha0 : 0 ≤ a0 := norm_nonneg _
  have ha1 : 0 ≤ a1 := norm_nonneg _
  have ha2 : 0 ≤ a2 := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hS : D ≤ a0 + a1 + a2 + 3 * M * B := by linarith
  have hS2 : D ^ 2 ≤ (a0 + a1 + a2 + 3 * M * B) ^ 2 := pow_le_pow_left₀ hD hS 2
  have hS3 : (a0 + a1 + a2 + 3 * M * B) ^ 2 ≤ 6 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + 18 * M ^ 2 * B ^ 2 := by
    nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a1 - a2), sq_nonneg (a0 - a2),
      sq_nonneg (a0 + a1 + a2 - 3 * M * B)]
  have hS4 : 6 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + 18 * M ^ 2 * B ^ 2 ≤
      (6 + 18 * M ^ 2) * (B ^ 2 + (a0 ^ 2 + a1 ^ 2 + a2 ^ 2)) := by
    nlinarith [sq_nonneg B, mul_nonneg (sq_nonneg M) (add_nonneg (add_nonneg (sq_nonneg a0) (sq_nonneg a1)) (sq_nonneg a2))]
  linarith

/-- The gradient of the bump times a trigonometric polynomial is bounded in `L²` by the weighted
coefficients. If `‖fderiv ℝ cutoff x‖ ≤ M` for all `x`, then `∫ ‖∇(cutoff · trigPoly s c)‖² ≤ (6 +
18 M²) 8³ ∑_{k ∈ s} weight k ‖c k‖²`. The proof restricts the integral to the box `[-4, 4]³`,
outside of which the product vanishes, bounds the integrand with
`Breakdown.Periodic.TrigHs.Internal.norm_fderiv_cutoff_sq_le` by the squares of the polynomial and
of its three derivatives, and computes their integrals over the box, `8³` cells, with
`Breakdown.Periodic.TrigHs.Internal.integral_norm_sq_trig`. -/
theorem integral_fderiv_cutoff_sq_le {M : ℝ} (hM : ∀ x, ‖fderiv ℝ cutoff x‖ ≤ M)
    (s : Finset Lattice) (c : Lattice → Coef) :
    ∫ x, ‖fderiv ℝ (fun y => cutoff y • trigPoly s c y) x‖ ^ 2 ≤
      (6 + 18 * M ^ 2) * 8 ^ 3 * ∑ k ∈ s, weight k * ‖c k‖ ^ 2 := by
  set cd : Fin 3 → Lattice → Coef := fun i k => (2 * π * Complex.I * (k i : ℂ)) • c k with hcd
  have hgc : ContDiff ℝ 1 (fun y => cutoff y • trigPoly s c y) := cutoff.contDiff.smul (contDiff_trig s c)
  have hzero : ∀ x, x ∉ box (-4) (-4 + (8 : ℕ)) →
      ‖fderiv ℝ (fun y => cutoff y • trigPoly s c y) x‖ ^ 2 = 0 := by
    intro x hx
    have hxs : x ∉ tsupport (fun y => cutoff y • trigPoly s c y) := by
      intro h
      have h' := tsupport_smul_subset_left (fun y => cutoff y) (trigPoly s c) h
      rw [cutoff.tsupport_eq] at h'
      exact hx (mem_box_of_norm_le (mem_closedBall_zero_iff.1 h'))
    rw [fderiv_of_notMem_tsupport ℝ hxs]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hK := isCompact_box (-4) (-4 + (8 : ℕ))
  have hI1 : IntegrableOn (fun x => ‖fderiv ℝ (fun y => cutoff y • trigPoly s c y) x‖ ^ 2)
      (box (-4) (-4 + (8 : ℕ))) :=
    ((hgc.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact hK
  have hc1 : ∀ (d : Lattice → Coef), IntegrableOn (fun x => ‖trigPoly s d x‖ ^ 2) (box (-4) (-4 + (8 : ℕ))) :=
    fun d => ((contDiff_trig s d).continuous.norm.pow 2).continuousOn.integrableOn_compact hK
  have hI2 : IntegrableOn (fun x => (6 + 18 * M ^ 2) * (‖trigPoly s c x‖ ^ 2 +
      ∑ i, ‖trigPoly s (cd i) x‖ ^ 2)) (box (-4) (-4 + (8 : ℕ))) :=
    ((hc1 c).add (integrable_finsetSum _ fun i _ => hc1 (cd i))).const_mul _
  refine (integral_mono hI1 hI2 fun x => norm_fderiv_cutoff_sq_le hM s c x).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (hc1 c) (integrable_finsetSum _ fun i _ => hc1 (cd i)),
    integral_finsetSum _ fun i _ => hc1 (cd i)]
  simp_rw [integral_norm_sq_trig]
  have hw : ∀ k, weight k * ‖c k‖ ^ 2 = ‖c k‖ ^ 2 + ∑ i, ‖cd i k‖ ^ 2 := by
    intro k
    simp only [weight, hcd, norm_smul, Breakdown.Periodic.Internal.norm_freq_sq]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_intCast,
      Real.norm_eq_abs, abs_of_pos pi_pos, mul_pow, sq_abs]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  simp_rw [hw, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, Finset.sum_comm]
  push_cast
  ring

theorem setIntegral_cell_eq (s : Finset Lattice) (c : Lattice → Coef) :
    ∫ x in cell, ‖∑ k ∈ s, character (-k) x • c k‖ ^ (6 : ℝ) =
      ∫ x in cell, ‖cutoff x • trigPoly s c x‖ ^ (6 : ℝ) := by
  refine setIntegral_congr_fun (isCompact_box 0 1).measurableSet fun x hx => ?_
  have hx' : x ∈ Metric.closedBall (0 : Space) cutoff.rIn :=
    mem_closedBall_zero_iff.2 (norm_le_of_mem_cell hx)
  simp only [cutoff.one_of_mem_closedBall hx', one_smul, trigPoly]

end TrigHs.Internal

open TrigHs.Internal in
/-- A trigonometric polynomial on the cell is bounded in `L⁶` by the weighted `ℓ²` norm of its
coefficients. This is `TrigHs`: there is `C > 0` such that for every finite set `s` of modes and all
`c`, `(∫_cell ‖∑_{k ∈ s} character (-k) x • c k‖⁶)^(1/6) ≤ C (∑_{k ∈ s} weight k ‖c k‖²)^(1/2)`. The
proof multiplies the polynomial by the bump `cutoff`, which is one on the cell, applies the Sobolev
inequality of Mathlib for compactly supported `C¹` functions on `ℝ³` to the product, and bounds the
`L²` norm of its gradient with `Breakdown.Periodic.TrigHs.Internal.integral_fderiv_cutoff_sq_le`. -/
theorem trigHs : TrigHs := by
  obtain ⟨M, hM⟩ := ((cutoff.contDiff (n := 1)).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (cutoff.hasCompactSupport.fderiv (𝕜 := ℝ))
  set CG : NNReal := SNormLESNormFDerivOfEqConst Coef (volume : Measure Space) ((2 : NNReal) : ℝ)
  set K : ℝ := (6 + 18 * M ^ 2) * 8 ^ 3
  have hK : 0 < K := by positivity
  refine ⟨((CG : ℝ) + 1) * K ^ (1 / 2 : ℝ), by positivity, fun s c => ?_⟩
  set g : Space → Coef := fun y => cutoff y • trigPoly s c y
  have hgc : ContDiff ℝ 1 g := cutoff.contDiff.smul (contDiff_trig s c)
  have hgs : HasCompactSupport g := cutoff.hasCompactSupport.smul_right
  have hG := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure Space) hgc hgs
    (p := 2) (p' := 6) (by norm_num) (by simp) (by simp; norm_num)
  have hm6 : MemLp g ((6 : NNReal) : ENNReal) volume := hgc.continuous.memLp_of_hasCompactSupport hgs
  have hm2 : MemLp (fderiv ℝ g) ((2 : NNReal) : ENNReal) volume :=
    (hgc.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hgs.fderiv (𝕜 := ℝ))
  rw [hm6.eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
    hm2.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)] at hG
  rw [show ((6 : NNReal) : ENNReal).toReal = 6 by simp,
    show ((2 : NNReal) : ENNReal).toReal = 2 by simp] at hG
  simp_rw [Real.rpow_two] at hG
  have hInt2 : 0 ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hA : (∫ x, ‖g x‖ ^ (6 : ℝ)) ^ (6 : ℝ)⁻¹ ≤ (CG : ℝ) * (∫ x, ‖fderiv ℝ g x‖ ^ 2) ^ (2 : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hG
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg hInt2 _))).1 hG
  have hi : Integrable (fun x => ‖g x‖ ^ (6 : ℝ)) := by
    have h := hm6.integrable_norm_rpow (by simp) (by simp)
    rwa [show ((6 : NNReal) : ENNReal).toReal = 6 by simp] at h
  set S := ∑ k ∈ s, weight k * ‖c k‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by unfold weight; positivity) (sq_nonneg _)
  have hI : ∫ x, ‖fderiv ℝ g x‖ ^ 2 ≤ K * S := integral_fderiv_cutoff_sq_le hM s c
  calc (∫ x in cell, ‖∑ k ∈ s, character (-k) x • c k‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ)
      = (∫ x in cell, ‖g x‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by rw [setIntegral_cell_eq]
    _ ≤ (∫ x, ‖g x‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun x => by positivity)
          (setIntegral_le_integral hi (ae_of_all _ fun x => by positivity)) (by norm_num)
    _ ≤ (CG : ℝ) * (∫ x, ‖fderiv ℝ g x‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [one_div, one_div]
        exact hA
    _ ≤ (CG : ℝ) * (K * S) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hInt2 hI (by norm_num)) (NNReal.coe_nonneg _)
    _ = (CG : ℝ) * K ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow hK.le hS]
        ring
    _ ≤ ((CG : ℝ) + 1) * K ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) := by
        have h1 : 0 ≤ K ^ (1 / 2 : ℝ) := Real.rpow_nonneg hK.le _
        have h2 : 0 ≤ S ^ (1 / 2 : ℝ) := Real.rpow_nonneg hS _
        have h3 : 0 ≤ K ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) := mul_nonneg h1 h2
        nlinarith

end Breakdown.Periodic
