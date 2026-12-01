/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveStatement
public import PDE.Analysis.Scalar.Powers
public import PDE.Analysis.Scalar.Sums

/-!
# The inequality at one point behind the curl weight bound

After the integration by parts, the integrand of the curl weight bound is at each point a sum over
the indices of the alternating symbol `ε`.
`Breakdown.Coercive.CurlWeight.Internal.slice_pointwise_le` bounds this sum by
`(A |Δ| + A' |ω|) |θ|`, where the values `a` of the weight and `p` of its gradient satisfy
`|a| ≤ A`, `|p| ≤ A'`, and `Δ_l = Σ_{i,j} ε_{ijl} d_{ij}`. It is an inequality between finitely many
numbers, proved with the Cauchy-Schwarz inequality in `ℝ³`.
`Breakdown.Coercive.CurlWeight.Internal.slice_bound_abstract` of
`NavierStokes.Unforced.Cert.CoercivePieceFieldCurlWeight` applies it under the integral.

## Motivation

After the integration by parts, the integrand of the curl weight bound is a sum over the
indices of the alternating symbol. This module bounds that sum at one point. It serves the
existence of the multiplier field in the coercive estimate of a certificate
(question `unforced`). The chains certificate, coercive and cell reach it.

## The idea

At a point let `a` be the value of the weight and `p` its gradient, `ω` the curl of the
gradient mode, `d` the matrix of the partial derivatives of `ω`, `Δ_l = Σ_{i,j} ε_{ijl} d_{ij}`
the curl of `ω`, and `θ` the mode of the test field; `ε` is the alternating symbol. The sum
regroups as `Σ_l (Re θ_l · Im(a Δ + p × ω)_l − Im θ_l · Re(a Δ + p × ω)_l)`, where `p × ω` stands
for `Σ_{i,j} ε_{ijl} p_j ω_i`. The Cauchy–Schwarz inequality in `ℝ³` and `|p × ω| ≤ |p| |ω|`
give the bound `(A |Δ| + A' |ω|) |θ|` when `|a| ≤ A` and `|p| ≤ A'`.

## Main results

* **general lemma** `Breakdown.Coercive.CurlWeight.Internal.slice_pointwise_le`: let `a` be real,
  `p ∈ ℝ³`, and `d`, `Δ`, `ω`, `θ` complex with `|a| ≤ A`, `Σ_j p_j² ≤ A'²`, `0 ≤ A'` and
  `Σ_{i,j} ε_{ijl} d_{ij} = Δ_l`. Then the absolute value of the sum over `i`, `j`, `l` of
  `ε_{ijl} (a Re θ_l Im d_{ij} + Re θ_l p_j Im ω_i − a Im θ_l Re d_{ij} − Im θ_l p_j Re ω_i)`
  is at most `(A |Δ| + A' |ω|) |θ|`, with the Euclidean norms of `ℂ³`.

The other seven declarations are private steps of this proof.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveStatement` for
`Breakdown.alternatingSymbol` and `Breakdown.cnormSq`. The lemma is used by
`Breakdown.Coercive.CurlWeight.Internal.slice_bound_abstract` of
`NavierStokes.Unforced.Cert.CoercivePieceFieldCurlWeight`.

## What stays open

Nothing: the lemma is an inequality between finitely many numbers, proved as stated.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace Coercive

namespace CurlWeight.Internal

private theorem cnormSq_eq_re_im (x : Fin 3 → ℂ) :
    cnormSq x = ∑ l : Fin 3, ((x l).re ^ 2 + (x l).im ^ 2) := by
  unfold cnormSq
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem cross_sq_le (p w : Fin 3 → ℝ) :
    ∑ l : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, alternatingSymbol i j l * p j * w i) ^ 2 ≤
      (∑ j : Fin 3, p j ^ 2) * ∑ i : Fin 3, w i ^ 2 := by
  simp only [Fin.sum_univ_three, alternatingSymbol, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  nlinarith [sq_nonneg (p 0 * w 0 + p 1 * w 1 + p 2 * w 2)]

private theorem sum_rewrite {a : ℝ} {p : Fin 3 → ℝ} {d : Fin 3 → Fin 3 → ℂ} {Δ ω θ : Fin 3 → ℂ}
    {Cr Ci : Fin 3 → ℝ}
    (hLr : ∀ l, (Δ l).re = ∑ i, ∑ j, alternatingSymbol i j l * (d i j).re)
    (hLi : ∀ l, (Δ l).im = ∑ i, ∑ j, alternatingSymbol i j l * (d i j).im)
    (hCr : ∀ l, Cr l = ∑ i, ∑ j, alternatingSymbol i j l * p j * (ω i).re)
    (hCi : ∀ l, Ci l = ∑ i, ∑ j, alternatingSymbol i j l * p j * (ω i).im) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * (a * (θ l).re * (d i j).im
      + (θ l).re * p j * (ω i).im - a * (θ l).im * (d i j).re - (θ l).im * p j * (ω i).re)
      = ∑ l : Fin 3, ((θ l).re * (a * (Δ l).im + Ci l) - (θ l).im * (a * (Δ l).re + Cr l)) := by
  simp only [hLr, hLi, hCr, hCi, Fin.sum_univ_three]
  ring

/-- Let `a` be real, `p ∈ ℝ³`, and `d`, `Δ`, `ω`, `θ` complex with `|a| ≤ A`, `Σ_j p_j² ≤ A'²`,
`0 ≤ A'` and `Σ_{i,j} ε_{ijl} d_{ij} = Δ_l`. Then the absolute value of the sum over `i`, `j`, `l`
of `ε_{ijl} (a Re θ_l Im d_{ij} + Re θ_l p_j Im ω_i − a Im θ_l Re d_{ij} − Im θ_l p_j Re ω_i)` is at
most `(A |Δ| + A' |ω|) |θ|`, with the Euclidean norms of `ℂ³`. -/
theorem slice_pointwise_le {a A A' : ℝ} (ha : |a| ≤ A) {p : Fin 3 → ℝ} (hp : ∑ j, p j ^ 2 ≤ A' ^ 2) (hA' : 0 ≤ A')
    {d : Fin 3 → Fin 3 → ℂ} {Δ ω θ : Fin 3 → ℂ}
    (hL : ∀ l, ∑ i, ∑ j, (alternatingSymbol i j l : ℂ) * d i j = Δ l) :
    |∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * (a * (θ l).re * (d i j).im + (θ l).re * p j * (ω i).im
        - a * (θ l).im * (d i j).re - (θ l).im * p j * (ω i).re)|
      ≤ (A * Real.sqrt (cnormSq Δ) + A' * Real.sqrt (cnormSq ω)) * Real.sqrt (cnormSq θ) := by
  have hLr : ∀ l, (Δ l).re = ∑ i, ∑ j, alternatingSymbol i j l * (d i j).re := fun l => by
    rw [← hL l]
    simp [Complex.re_sum, Complex.mul_re]
  have hLi : ∀ l, (Δ l).im = ∑ i, ∑ j, alternatingSymbol i j l * (d i j).im := fun l => by
    rw [← hL l]
    simp [Complex.im_sum, Complex.mul_im]
  obtain ⟨Cr, hCr⟩ : ∃ Cr : Fin 3 → ℝ, ∀ l, Cr l = ∑ i, ∑ j, alternatingSymbol i j l * p j * (ω i).re :=
    ⟨fun l => _, fun l => rfl⟩
  obtain ⟨Ci, hCi⟩ : ∃ Ci : Fin 3 → ℝ, ∀ l, Ci l = ∑ i, ∑ j, alternatingSymbol i j l * p j * (ω i).im :=
    ⟨fun l => _, fun l => rfl⟩
  rw [sum_rewrite hLr hLi hCr hCi, cnormSq_eq_re_im, cnormSq_eq_re_im, cnormSq_eq_re_im]
  have h1 := sq_sum_three_mul_sub_mul_le (fun l => (θ l).re) (fun l => (θ l).im) (fun l => a * (Δ l).im + Ci l)
    (fun l => a * (Δ l).re + Cr l)
  have h2 := sq_sum_three_mul_add_mul_le (fun l => (Δ l).re) (fun l => (Δ l).im) Cr Ci
  have hcr := cross_sq_le p (fun i => (ω i).re)
  have hci := cross_sq_le p (fun i => (ω i).im)
  have ecr : ∑ l : Fin 3, Cr l ^ 2 = ∑ l : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, alternatingSymbol i j l * p j * (ω i).re) ^ 2 :=
    Finset.sum_congr rfl fun l _ => by rw [hCr l]
  have eci : ∑ l : Fin 3, Ci l ^ 2 = ∑ l : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, alternatingSymbol i j l * p j * (ω i).im) ^ 2 :=
    Finset.sum_congr rfl fun l _ => by rw [hCi l]
  have hw0 : 0 ≤ ∑ i : Fin 3, (ω i).re ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw1 : 0 ≤ ∑ i : Fin 3, (ω i).im ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a1 := mul_le_mul_of_nonneg_right hp hw0
  have a2 := mul_le_mul_of_nonneg_right hp hw1
  have hNC : ∑ l : Fin 3, (Cr l ^ 2 + Ci l ^ 2) ≤ A' ^ 2 * ∑ l : Fin 3, ((ω l).re ^ 2 + (ω l).im ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ecr, eci, mul_add]
    linarith
  refine abs_le_mul_sqrt_add_mul_sqrt ha hA' (Finset.sum_nonneg fun l _ => by positivity)
    (Finset.sum_nonneg fun l _ => by positivity) (Finset.sum_nonneg fun l _ => by positivity) h1 ?_ h2 hNC
  simp only [Fin.sum_univ_three]
  ring

end CurlWeight.Internal

end Coercive

end Breakdown
