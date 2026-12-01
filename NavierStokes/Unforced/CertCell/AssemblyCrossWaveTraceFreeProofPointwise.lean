/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.AssemblyCrossWaveTraceFree
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The pointwise bound of the stretch term for a vorticity gradient of zero trace

When the vorticity gradient of the model has zero trace, the pointwise bound of the stretch term for
one pair of mode amplitudes holds with the constant `√(7/2)/2` in the place of `3/(2√2)`. The main
result is `Breakdown.CertCell.Bridge.traceFreeTripleBound`: `|T| ≤ σc |curl g| |curl g'| +
(√(7/2)/2) γc (|a| |g'| + |a'| |g|)` for `T = stretchTriple gW hW a g a' g'`. Here `σc` bounds the
symmetric part of `gW` and `γc` bounds `curlGradOfSecondDeriv hW`, as operators.
`Breakdown.CertCell.Bridge.crossWaveTraceFreeBound` uses it.

## Motivation

The stretch form couples the vorticity of a perturbation with the strain of the model and
its velocity with the gradient of the vorticity of the model. This module bounds the
symmetrized term for one pair of mode amplitudes, with a constant that uses that the
vorticity gradient of the model has zero trace. It serves the coercive clause in the cell
layer (question `unforced`), chain cell.

## The idea

The part with the strain is at most `σc |curl g| |curl g'|`. The two parts with the vorticity
gradient `C` are one pairing of the gradient amplitude with a matrix built from `C` and the
velocity amplitude `a`: a rotation part of square norm `2 |C a|²` and a spin part of square
norm at most `(γc²/2) |a|²`. The cross term of the two is controlled by the trace condition.
Together the matrix has square norm at most `(7/2) γc² |a|²`. The symmetrization gives the
factor one half.

## Main results

* **general lemma** `Breakdown.CertCell.Bridge.traceFreeTripleBound`: let `gW`, `hW` be amplitudes
  of the gradient and of the second derivative of the model, and `σc, γc ≥ 0`. If the symmetric part
  of `gW` has operator norm at most `σc`, the matrix `curlGradOfSecondDeriv hW` has operator norm at
  most `γc`, and its trace is zero, then for all amplitudes `a`, `g`, `a'`, `g'`, with
  `T = stretchTriple gW hW a g a' g'`:
  `|T| ≤ σc |curl g| |curl g'| + (√(7/2)/2) γc (|a| |g'| + |a'| |g|)`.

This is the only public declaration; 19 private declarations are steps of the proof.

## Relations

`Breakdown.CertCell.Bridge.stretchTriple` is defined in
`NavierStokes.Unforced.CertCell.BridgeStatements`, where
`Breakdown.CertCell.Bridge.StretchTripleBoundHolds` states the bound without the trace
condition, with the constant `3/(2√2)` in the place of `√(7/2)/2`. The lemma is used by
`Breakdown.CertCell.Bridge.crossWaveTraceFreeBound` in
`NavierStokes.Unforced.CertCell.AssemblyCrossWaveTraceFreeProof`.

## What stays open

Nothing: the inequality is algebra on complex amplitudes and is proved as stated.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

private lemma tfCnormSq_add {β : Type*} [Fintype β] (x y : β → ℂ) :
    cnormSq (fun b => x b + y b)
      = cnormSq x + cnormSq y + 2 * (∑ b, x b * (starRingEnd ℂ) (y b)).re := by
  simp only [cnormSq]
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]

private def rotCoeff (v : Fin 3 → ℂ) (ij : Fin 3 × Fin 3) : ℂ :=
  ∑ k : Fin 3, (alternatingSymbol k ij.2 ij.1 : ℂ) * v k

private def crossVec (a : Fin 3 → ℂ) (i l : Fin 3) : ℂ :=
  ∑ n : Fin 3, (alternatingSymbol i l n : ℂ) * a n

private def spinCoeff (C : Fin 3 × Fin 3 → ℂ) (a : Fin 3 → ℂ) (ij : Fin 3 × Fin 3) : ℂ :=
  (1 / 2 : ℂ) * ∑ l : Fin 3, C (ij.2, l) * crossVec a ij.1 l

private def pairForm (C : Fin 3 × Fin 3 → ℂ) (a : Fin 3 → ℂ) (h : Fin 3 × Fin 3 → ℂ) : ℂ :=
  ∑ j : Fin 3, (∑ l : Fin 3, a l * C (j, l)) * curlOfGrad h j
    + (1 / 2 : ℂ) * ∑ i : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
        (alternatingSymbol i l n : ℂ) * C (j, l) * h (i, j) * a n

private lemma pairForm_eq (C : Fin 3 × Fin 3 → ℂ) (a : Fin 3 → ℂ) (h : Fin 3 × Fin 3 → ℂ) :
    pairForm C a h = ∑ ij : Fin 3 × Fin 3,
      (rotCoeff (fun j => ∑ l : Fin 3, C (j, l) * a l) ij + spinCoeff C a ij) * h ij := by
  simp only [pairForm, rotCoeff, spinCoeff, crossVec, curlOfGrad, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

private lemma rotCoeff_cnormSq (v : Fin 3 → ℂ) : cnormSq (rotCoeff v) = 2 * cnormSq v := by
  simp [cnormSq, rotCoeff, Fintype.sum_prod_type, Fin.sum_univ_three, alternatingSymbol]
  norm_num
  ring

private lemma crossVec_cnormSq (a : Fin 3 → ℂ) : ∑ i : Fin 3, cnormSq (crossVec a i) = 2 * cnormSq a := by
  simp [cnormSq, crossVec, Fin.sum_univ_three, alternatingSymbol]
  norm_num
  ring

private lemma spinCoeff_cnormSq_le (C : Fin 3 × Fin 3 → ℂ) (a : Fin 3 → ℂ) (γ : ℝ)
    (hM : ∀ u : Fin 3 → ℂ, cnormSq (fun j => ∑ l : Fin 3, C (j, l) * u l) ≤ γ ^ 2 * cnormSq u) :
    cnormSq (spinCoeff C a) ≤ γ ^ 2 / 2 * cnormSq a := by
  have e : cnormSq (spinCoeff C a)
      = 1 / 4 * ∑ i : Fin 3, cnormSq (fun j => ∑ l : Fin 3, C (j, l) * crossVec a i l) := by
    simp only [cnormSq, spinCoeff, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, mul_pow]
    norm_num
  rw [e]
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hM (crossVec a i)
  rw [← Finset.mul_sum, crossVec_cnormSq] at h
  linarith

private lemma rot_spin_contract (v b : Fin 3 → ℂ) (D : Fin 3 × Fin 3 → ℂ) :
    ∑ ij : Fin 3 × Fin 3, rotCoeff v ij * ((1 / 2 : ℂ) * ∑ l : Fin 3, D (ij.2, l) * crossVec b ij.1 l)
      = (1 / 2 : ℂ) * ∑ j : Fin 3, b j * ∑ k : Fin 3, D (j, k) * v k
        - (1 / 2 : ℂ) * (∑ j : Fin 3, D (j, j)) * ∑ k : Fin 3, v k * b k := by
  simp [rotCoeff, crossVec, Fintype.sum_prod_type, Fin.sum_univ_three, alternatingSymbol]
  norm_num
  ring

private lemma spinCoeff_conj (C : Fin 3 × Fin 3 → ℂ) (a : Fin 3 → ℂ) (ij : Fin 3 × Fin 3) :
    (starRingEnd ℂ) (spinCoeff C a ij)
      = (1 / 2 : ℂ) * ∑ l : Fin 3, (starRingEnd ℂ) (C (ij.2, l)) * crossVec (fun n => (starRingEnd ℂ) (a n)) ij.1 l := by
  simp [spinCoeff, crossVec, map_sum, map_mul, Complex.conj_ofReal, map_ofNat]

private lemma cross_term_le (C : Fin 3 × Fin 3 → ℂ) (a : Fin 3 → ℂ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hM : ∀ u : Fin 3 → ℂ, cnormSq (fun j => ∑ l : Fin 3, C (j, l) * u l) ≤ γ ^ 2 * cnormSq u)
    (htr : ∑ j : Fin 3, C (j, j) = 0) :
    2 * (∑ ij : Fin 3 × Fin 3, rotCoeff (fun j => ∑ l : Fin 3, C (j, l) * a l) ij
        * (starRingEnd ℂ) (spinCoeff C a ij)).re
      ≤ γ * Real.sqrt (cnormSq a) * Real.sqrt (cnormSq (fun j => ∑ l : Fin 3, C (j, l) * a l)) := by
  set v : Fin 3 → ℂ := fun j => ∑ l : Fin 3, C (j, l) * a l with hv
  simp only [spinCoeff_conj]
  have hc := rot_spin_contract v (fun n => (starRingEnd ℂ) (a n)) (fun jl => (starRingEnd ℂ) (C jl))
  rw [hc]
  have htr' : ∑ j : Fin 3, (starRingEnd ℂ) (C (j, j)) = 0 := by
    rw [← map_sum, htr, map_zero]
  rw [htr']
  simp only [mul_zero, zero_mul, sub_zero]
  have hw : ∀ j : Fin 3, ∑ k : Fin 3, (starRingEnd ℂ) (C (j, k)) * v k
      = (starRingEnd ℂ) (∑ k : Fin 3, C (j, k) * (starRingEnd ℂ) (v k)) := by
    intro j
    simp [map_sum, map_mul]
  simp only [hw]
  refine (two_mul_re_half_mul_le_norm _).trans ?_
  refine (tfNorm_sum_mul_le _ _).trans ?_
  have ha : cnormSq (fun j => (starRingEnd ℂ) (a j)) = cnormSq a := by simp [cnormSq]
  have hv2 : cnormSq (fun j => (starRingEnd ℂ) (∑ k : Fin 3, C (j, k) * (starRingEnd ℂ) (v k)))
      = cnormSq (fun j => ∑ k : Fin 3, C (j, k) * (starRingEnd ℂ) (v k)) := by
    simp only [cnormSq, Complex.norm_conj]
  have hvc : cnormSq (fun k => (starRingEnd ℂ) (v k)) = cnormSq v := by simp [cnormSq]
  rw [ha, hv2]
  have hb := sqrt_le_mul_sqrt_of_le hγ (hM (fun k => (starRingEnd ℂ) (v k)))
  rw [hvc] at hb
  calc Real.sqrt (cnormSq a) * Real.sqrt (cnormSq (fun j => ∑ k : Fin 3, C (j, k) * (starRingEnd ℂ) (v k)))
      ≤ Real.sqrt (cnormSq a) * (γ * Real.sqrt (cnormSq v)) :=
        mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = γ * Real.sqrt (cnormSq a) * Real.sqrt (cnormSq v) := by ring

/-- For a trace-free `C` of operator norm at most `γ`, `|pairForm C a h| ≤ √(7/2) γ |a| |h|`. Here
`|·|` is the square root of `cnormSq`, and `pairForm C a h` collects the two parts of the stretch
term that contain the vorticity gradient `C`. The proof writes `pairForm` as the pairing of `h` with
a rotation part plus a spin part (`pairForm_eq`), whose square norms are `2 |C a|²` and at most
`(γ²/2) |a|²`, bounds their cross term by `γ |a| |C a|` using the zero trace (`cross_term_le`), and
applies the inequality of Cauchy and Schwarz. -/
private lemma pairForm_bound (C : Fin 3 × Fin 3 → ℂ) (a : Fin 3 → ℂ) (h : Fin 3 × Fin 3 → ℂ) (γ : ℝ)
    (hγ : 0 ≤ γ)
    (hM : ∀ u : Fin 3 → ℂ, cnormSq (fun j => ∑ l : Fin 3, C (j, l) * u l) ≤ γ ^ 2 * cnormSq u)
    (htr : ∑ j : Fin 3, C (j, j) = 0) :
    ‖pairForm C a h‖ ≤ Real.sqrt (7 / 2) * γ * Real.sqrt (cnormSq a) * Real.sqrt (cnormSq h) := by
  have hM2 : cnormSq (fun ij => rotCoeff (fun j => ∑ l : Fin 3, C (j, l) * a l) ij + spinCoeff C a ij)
      ≤ (Real.sqrt (7 / 2) * γ) ^ 2 * cnormSq a := by
    rw [tfCnormSq_add, rotCoeff_cnormSq]
    have h1 := spinCoeff_cnormSq_le C a γ hM
    have h2 := cross_term_le C a γ hγ hM htr
    have h3 : cnormSq (fun j => ∑ l : Fin 3, C (j, l) * a l) ≤ γ ^ 2 * cnormSq a := hM a
    have h4 := sqrt_le_mul_sqrt_of_le hγ h3
    have h5 : γ * Real.sqrt (cnormSq a) * Real.sqrt (cnormSq (fun j => ∑ l : Fin 3, C (j, l) * a l))
        ≤ γ ^ 2 * cnormSq a := by
      calc γ * Real.sqrt (cnormSq a) * Real.sqrt (cnormSq (fun j => ∑ l : Fin 3, C (j, l) * a l))
          ≤ γ * Real.sqrt (cnormSq a) * (γ * Real.sqrt (cnormSq a)) :=
            mul_le_mul_of_nonneg_left h4 (mul_nonneg hγ (Real.sqrt_nonneg _))
        _ = γ ^ 2 * (Real.sqrt (cnormSq a) * Real.sqrt (cnormSq a)) := by ring
        _ = γ ^ 2 * cnormSq a := by rw [Real.mul_self_sqrt (cnorm_nonneg a)]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    linarith
  rw [pairForm_eq]
  refine (tfNorm_sum_mul_le _ _).trans ?_
  have hs := sqrt_le_mul_sqrt_of_le (mul_nonneg (Real.sqrt_nonneg _) hγ) hM2
  calc _ ≤ (Real.sqrt (7 / 2) * γ * Real.sqrt (cnormSq a)) * Real.sqrt (cnormSq h) :=
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = _ := by ring

private lemma symPart_bound (gW : Fin 3 × Fin 3 → ℂ) (σc : ℝ) (hσ : 0 ≤ σc)
    (hS : ∀ u : Fin 3 → ℂ,
      cnormSq (fun i => ∑ j : Fin 3, ((gW (i, j) + gW (j, i)) / 2) * u j) ≤ σc ^ 2 * cnormSq u)
    (g g' : Fin 3 × Fin 3 → ℂ) :
    ‖∑ i : Fin 3, ∑ j : Fin 3, curlOfGrad g i * ((gW (i, j) + gW (j, i)) / 2) * curlOfGrad g' j‖
      ≤ σc * Real.sqrt (cnormSq (curlOfGrad g)) * Real.sqrt (cnormSq (curlOfGrad g')) := by
  have e : (∑ i : Fin 3, ∑ j : Fin 3, curlOfGrad g i * ((gW (i, j) + gW (j, i)) / 2) * curlOfGrad g' j)
      = ∑ i : Fin 3, curlOfGrad g i * ∑ j : Fin 3, ((gW (i, j) + gW (j, i)) / 2) * curlOfGrad g' j := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [e]
  calc _ ≤ Real.sqrt (cnormSq (curlOfGrad g)) * Real.sqrt (cnormSq
        (fun i => ∑ j : Fin 3, ((gW (i, j) + gW (j, i)) / 2) * curlOfGrad g' j)) :=
        tfNorm_sum_mul_le _ _
    _ ≤ Real.sqrt (cnormSq (curlOfGrad g)) * (σc * Real.sqrt (cnormSq (curlOfGrad g'))) :=
        mul_le_mul_of_nonneg_left (sqrt_le_mul_sqrt_of_le hσ (hS _)) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- With a trace-free vorticity gradient, the stretch term is bounded pointwise with the constant
`√(7/2)/2`. If the symmetric part of `gW` has operator norm at most `σc` and
`curlGradOfSecondDeriv hW` has operator norm at most `γc` and zero trace, then
`T = stretchTriple gW hW a g a' g'` satisfies `|T| ≤ σc |curl g| |curl g'| + (√(7/2)/2) γc (|a| |g'|
+ |a'| |g|)`. The proof writes `T` as half the sum of two strain terms and two terms `pairForm`, and
bounds them by `symPart_bound` and `pairForm_bound`. -/
theorem traceFreeTripleBound (gW : Fin 3 × Fin 3 → ℂ) (hW : Fin 3 × Fin 3 × Fin 3 → ℂ) (σc γc : ℝ)
    (hσ : 0 ≤ σc) (hγ : 0 ≤ γc)
    (hS : ∀ u : Fin 3 → ℂ,
      cnormSq (fun i => ∑ j : Fin 3, ((gW (i, j) + gW (j, i)) / 2) * u j) ≤ σc ^ 2 * cnormSq u)
    (hM : ∀ u : Fin 3 → ℂ,
      cnormSq (fun j => ∑ l : Fin 3, curlGradOfSecondDeriv hW (j, l) * u l) ≤ γc ^ 2 * cnormSq u)
    (htr : ∑ j : Fin 3, curlGradOfSecondDeriv hW (j, j) = 0)
    (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) :
    ‖stretchTriple gW hW a g a' g'‖ ≤
      σc * Real.sqrt (cnormSq (curlOfGrad g)) * Real.sqrt (cnormSq (curlOfGrad g'))
        + Real.sqrt (7 / 2) / 2 * γc * (Real.sqrt (cnormSq a) * Real.sqrt (cnormSq g')
          + Real.sqrt (cnormSq a') * Real.sqrt (cnormSq g)) := by
  have e : stretchTriple gW hW a g a' g' =
      (-(∑ i : Fin 3, ∑ j : Fin 3, curlOfGrad g i * ((gW (i, j) + gW (j, i)) / 2) * curlOfGrad g' j)
        - (∑ i : Fin 3, ∑ j : Fin 3, curlOfGrad g' i * ((gW (i, j) + gW (j, i)) / 2) * curlOfGrad g j)
        + pairForm (curlGradOfSecondDeriv hW) a g' + pairForm (curlGradOfSecondDeriv hW) a' g) / 2 := by
    simp only [stretchTriple, stretchBilin, pairForm]
    ring
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [e, norm_div, h2]
  have s1 := symPart_bound gW σc hσ hS g g'
  have s2 := symPart_bound gW σc hσ hS g' g
  have q1 := pairForm_bound (curlGradOfSecondDeriv hW) a g' γc hγ hM htr
  have q2 := pairForm_bound (curlGradOfSecondDeriv hW) a' g γc hγ hM htr
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc _ ≤ _ := norm_neg_sub_add_add_le _ _ _ _
    _ ≤ σc * Real.sqrt (cnormSq (curlOfGrad g)) * Real.sqrt (cnormSq (curlOfGrad g'))
          + σc * Real.sqrt (cnormSq (curlOfGrad g')) * Real.sqrt (cnormSq (curlOfGrad g))
          + Real.sqrt (7 / 2) * γc * Real.sqrt (cnormSq a) * Real.sqrt (cnormSq g')
          + Real.sqrt (7 / 2) * γc * Real.sqrt (cnormSq a') * Real.sqrt (cnormSq g) :=
        add_le_add (add_le_add (add_le_add s1 s2) q1) q2
    _ = _ := by ring

end Bridge

end CertCell

end Breakdown
