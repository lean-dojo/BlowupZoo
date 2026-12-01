/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Variational.OrderedSpectrum
import PDE.Analysis.InnerProductSpace.FactorThrough

/-!
# Max-min for a complete family of weak eigenfunctions

## Motivation

`PDE.Analysis.Variational.MinMax` proves the min-max form of the Courant–Fischer principle and
says of the max-min form "which we do not prove". Hou, Wang and Yang define the eigenvalues of
their spectral basis by exactly that form, their equation (6.2):
`λ_n = sup_{dim V_n = n} inf_{u ⟂ V_n} ‖∇u‖² / ‖u‖²`. Is the `n`-th eigenvalue of a compact
coercive problem this max-min?

## The idea

Let the weak eigenfunctions `u_i` map to a Hilbert basis `b_i = j (u_i)` and let `s` hold the
`n` lowest modes, `k` the next one. On vectors orthogonal to the modes of `s`, Parseval gives
`B v v ≥ λ_k ‖j v‖²`, so the span of these modes is a subspace that reaches `λ_k`. No other
`n`-dimensional `W` does better: the `n + 1` modes of `s ∪ {k}` span a space of dimension
`n + 1`, so some nonzero combination `v` of them is orthogonal to `W`, and on such a combination
`B v v = ∑ λ_i c_i² ≤ λ_k ‖j v‖²`.

For the ordered spectrum of a compact coercive problem the same holds with `s = {0, …, n-1}`
and `k = n`. The problem is diagonalized in the closure of the range of `j`, as in
`LowEigenfunctions`, so `j` need not have dense range.

## Main results

All of them hold for every symmetric form and pivot map with the stated properties (scope:
all).

* `isGreatest_eigenvalue_maxmin`: the eigenvalue of a mode `k ∉ s` that separates `s` from the
  rest is the greatest lower Rayleigh bound on the complement of an `s.card`-dimensional space.
* `isGreatest_eigenvalue_maxmin_of_monotone`: the same for eigenvalues indexed by `ℕ` in
  nondecreasing order.
* `exists_ordered_weakEigenfunctions_maxmin`: a compact coercive problem with
  infinite-dimensional range closure has an ordered complete family of weak eigenfunctions whose
  eigenvalues are the max-min values.

## Relations

`isGreatest_eigenvalue_maxmin` is the companion of `isLeast_eigenvalue_minmax`, with `k ∉ s` in
place of `k ∈ s` and `0 ≤ B v v` in place of strict positivity; both use
`energy_sum_weakEigenfunctions` and `mul_norm_sq_le_energy_of_orthogonal`.
`exists_ordered_weakEigenfunctions_maxmin` is proved from
`exists_ordered_hilbertBasis_weakEigenfunctions` on the closure of the range of `j`, so it needs
no dense range. It states the max-min clause in place of the min-max clause, and the
normalization and the completeness of the `j (u n)` in place of the Hilbert basis.
`PDE.Fluid.Stokes.Ball.exists_sector_spectrum` applies it to the ball.

## What stays open

The quotient is written without division, as `r ‖j v‖² ≤ B v v`. The subspaces are subspaces of
`V`; a statement with subspaces of the pivot space is not given. That the `j (u n)` are
orthonormal is in the proof of `exists_ordered_weakEigenfunctions_maxmin` and not in its
statement.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §6.6, Problem 13 (Courant minimax principle), p. 368.
  <https://doi.org/10.1090/gsm/019>
* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3), (6.2), p. 61.
-/

@[expose] public section

noncomputable section

namespace PDE.Analysis.Variational

open scoped BigOperators InnerProductSpace

variable {ι V H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Max-min (Courant–Fischer).** Let `s` be a finite set of modes and `k ∉ s` a mode such that
`λ_i ≤ λ_k` on `s` and `λ_k ≤ λ_i` off `s`. Then `λ_k` is the largest `r` for which some subspace
`W` of dimension `s.card` has `r ‖j v‖² ≤ B v v` for every `v` whose image `j v` is orthogonal to
`j W`: the supremum over `W` of the infimum of the Rayleigh quotient on the orthogonal complement
of `W`, attained by the span of the modes of `s`. The condition `r ‖j v‖² ≤ B v v` includes the
vectors with `j v = 0` without division. -/
theorem isGreatest_eigenvalue_maxmin
    (B : V →L[ℝ] StrongDual ℝ V) (hnonneg : ∀ v, 0 ≤ B v v)
    (hsymm : ∀ v w, B v w = B w v) (j : V →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) (lambda : ι → ℝ) (u : ι → V)
    (hju : ∀ i, j (u i) = b i)
    (hweak : ∀ i v, B (u i) v = lambda i * ⟪b i, j v⟫_ℝ)
    (s : Finset ι) (k : ι) (hk : k ∉ s)
    (hinside : ∀ i ∈ s, lambda i ≤ lambda k)
    (houtside : ∀ i ∉ s, lambda k ≤ lambda i) :
    IsGreatest {r : ℝ | ∃ W : Submodule ℝ V, FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = s.card ∧
        ∀ v, (∀ w ∈ W, ⟪j w, j v⟫_ℝ = 0) → r * ‖j v‖ ^ 2 ≤ B v v}
      (lambda k) := by
  classical
  have hulin : LinearIndependent ℝ u := by
    apply LinearIndependent.of_comp j.toLinearMap
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, hju] using
      b.orthonormal.linearIndependent
  have hspan (t : Finset ι) :
      Module.finrank ℝ (Submodule.span ℝ (u '' (t : Set ι))) = t.card := by
    rw [Set.image_eq_range]
    simpa only [Function.comp_def, Fintype.card_coe] using!
      finrank_span_eq_card (hulin.comp (fun i : t ↦ (i : ι)) Subtype.val_injective)
  constructor
  · -- the span of the modes of `s` attains `λ_k`
    refine ⟨Submodule.span ℝ (u '' (s : Set ι)),
      FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image _), hspan s, fun v hv ↦ ?_⟩
    exact mul_norm_sq_le_energy_of_orthogonal B hnonneg hsymm j b lambda u hju hweak
      (s : Set ι) (lambda k) (fun i hi ↦ houtside i (Finset.mem_coe.not.mp hi)) v
      fun i hi ↦ hju i ▸ hv _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · -- any `W` of dimension `s.card` misses a vector of the span of the modes of `insert k s`
    rintro r ⟨W, hfd, hdim, hlower⟩
    set t := insert k s with ht
    have hcard : t.card = s.card + 1 := Finset.card_insert_of_notMem hk
    set U := Submodule.span ℝ (u '' (t : Set ι)) with hU
    have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (t.finite_toSet.image _)
    let β := Module.finBasis ℝ W
    let L : U →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
      LinearMap.pi fun m ↦ ((innerSL ℝ (j (β m : V))).comp (j.comp U.subtypeL)).toLinearMap
    have hker : LinearMap.ker L ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim, hspan t, hcard]
      exact Nat.lt_succ_self _
    obtain ⟨v, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hβ (m : Fin (Module.finrank ℝ W)) : ⟪j (β m : V), j (v : V)⟫_ℝ = 0 :=
      congrFun (LinearMap.mem_ker.mp hvker) m
    have horth : ∀ w ∈ W, ⟪j w, j (v : V)⟫_ℝ = 0 := by
      intro w hw
      have hrepr : w = ∑ m, β.repr ⟨w, hw⟩ m • (β m : V) := by
        conv_lhs => rw [← Submodule.coe_mk w hw, ← β.sum_repr ⟨w, hw⟩]
        simp only [Submodule.coe_sum, Submodule.coe_smul]
      rw [hrepr, map_sum, sum_inner]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [map_smul, real_inner_smul_left, hβ m, mul_zero]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp v.2
    have hmass : ‖j (v : V)‖ ^ 2 = ∑ i ∈ t, (c i) ^ 2 := by
      rw [← hc]
      simp only [map_sum, map_smul, hju]
      simpa only [real_inner_self_eq_norm_sq, conj_trivial, pow_two] using
        b.orthonormal.inner_sum c c t
    have hupper : B (v : V) (v : V) ≤ lambda k * ‖j (v : V)‖ ^ 2 := by
      rw [hmass, ← hc, energy_sum_weakEigenfunctions B j b b.orthonormal lambda u hju hweak,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact hinside i hi
    have hjv : j (v : V) ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hmass
      have hc0 : ∀ i ∈ t, c i = 0 := fun i hi ↦
        pow_eq_zero_iff two_ne_zero |>.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (c i)).mp hmass.symm i hi)
      refine hvne (Subtype.ext ?_)
      rw [← hc]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [hc0 i hi, zero_smul]
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hjv))).mp
      ((hlower v horth).trans hupper)

/-- **Max-min for an ordered spectrum.** If the eigenvalues are indexed by `ℕ` in nondecreasing
order, then `λ_n` is the largest `r` for which some subspace `W` of dimension `n` has
`r ‖j v‖² ≤ B v v` whenever `j v` is orthogonal to `j W`. For `n = 0` this is the least
eigenvalue as the infimum of the Rayleigh quotient. -/
theorem isGreatest_eigenvalue_maxmin_of_monotone
    (B : V →L[ℝ] StrongDual ℝ V) (hnonneg : ∀ v, 0 ≤ B v v)
    (hsymm : ∀ v w, B v w = B w v) (j : V →L[ℝ] H)
    (b : HilbertBasis ℕ ℝ H) (lambda : ℕ → ℝ) (u : ℕ → V)
    (hju : ∀ i, j (u i) = b i)
    (hweak : ∀ i v, B (u i) v = lambda i * ⟪b i, j v⟫_ℝ) (hmono : Monotone lambda) (n : ℕ) :
    IsGreatest {r : ℝ | ∃ W : Submodule ℝ V, FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = n ∧ ∀ v, (∀ w ∈ W, ⟪j w, j v⟫_ℝ = 0) → r * ‖j v‖ ^ 2 ≤ B v v}
      (lambda n) := by
  have h := isGreatest_eigenvalue_maxmin B hnonneg hsymm j b lambda u hju hweak
    (Finset.range n) n Finset.notMem_range_self
    (fun i hi ↦ hmono (Finset.mem_range.mp hi).le)
    (fun i hi ↦ hmono (not_lt.mp (Finset.mem_range.not.mp hi)))
  rwa [Finset.card_range] at h

section Ordered

open Filter

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **The ordered spectrum of a compact coercive problem, with the max-min formula.** Let `B` be
a symmetric coercive form on `V` and `j : V → H` a compact map whose range has an
infinite-dimensional closure. Then there are numbers `0 < λ_0 ≤ λ_1 ≤ ⋯ → ∞` and vectors `u_n`
with `‖j (u_n)‖ = 1` such that

* `u_n` is a weak eigenfunction: `B (u_n) v = λ_n ⟪j (u_n), j v⟫` for every `v`;
* the family is complete: if `j v` is orthogonal to every `j (u_n)`, then `j v = 0`;
* `λ_n` is the largest `r` for which some subspace `W` of dimension `n` has
  `r ‖j v‖² ≤ B v v` whenever `j v` is orthogonal to `j W` (max-min).

Neither dense range nor injectivity of `j` is assumed: the problem is diagonalized in the closure
of the range of `j`. -/
theorem exists_ordered_weakEigenfunctions_maxmin
    (B : V →L[ℝ] StrongDual ℝ V) (hB : IsCoercive B)
    (hsymm : ∀ v w, B v w = B w v) (j : V →L[ℝ] H) (hcompact : IsCompactOperator j)
    (hinf : ¬FiniteDimensional ℝ (LinearMap.range (j : V →ₗ[ℝ] H)).topologicalClosure) :
    ∃ (lambda : ℕ → ℝ) (u : ℕ → V), Monotone lambda ∧ Tendsto lambda atTop atTop ∧
      (∀ n, 0 < lambda n ∧ ‖j (u n)‖ = 1 ∧ ∀ v, B (u n) v = lambda n * ⟪j (u n), j v⟫_ℝ) ∧
      (∀ v, (∀ n, ⟪j (u n), j v⟫_ℝ = 0) → j v = 0) ∧
      ∀ n, IsGreatest {r : ℝ | ∃ W : Submodule ℝ V, FiniteDimensional ℝ W ∧
        Module.finrank ℝ W = n ∧ ∀ v, (∀ w ∈ W, ⟪j w, j v⟫_ℝ = 0) → r * ‖j v‖ ^ 2 ≤ B v v}
        (lambda n) := by
  set K : Submodule ℝ H := (LinearMap.range (j : V →ₗ[ℝ] H)).topologicalClosure
  have hKclosed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hKclosed.completeSpace_coe
  have hmem : ∀ v, j v ∈ K := fun v ↦ Submodule.le_topologicalClosure _ ⟨v, rfl⟩
  set j' : V →L[ℝ] K := j.codRestrict K hmem
  obtain ⟨b, lambda, u, hmono, htend, hprop, -⟩ :=
    exists_ordered_hilbertBasis_weakEigenfunctions B hB hsymm j'
      (hcompact.codRestrict hmem hKclosed)
      (LinearMap.denseRange_closureRangeRestrict (j : V →ₗ[ℝ] H)) hinf
  have hin (w v : V) : ⟪j' w, j' v⟫_ℝ = ⟪j w, j v⟫_ℝ := rfl
  have hnm (v : V) : ‖j' v‖ = ‖j v‖ := rfl
  have hnonneg (v : V) : 0 ≤ B v v := by
    obtain ⟨c, hc, hcoercive⟩ := hB
    exact (mul_nonneg (mul_nonneg hc.le (norm_nonneg v)) (norm_nonneg v)).trans (hcoercive v)
  refine ⟨lambda, u, hmono, htend, fun n ↦ ⟨(hprop n).1, ?_, fun v ↦ ?_⟩, fun v hv ↦ ?_,
    fun n ↦ isGreatest_eigenvalue_maxmin_of_monotone B hnonneg hsymm j' b lambda u
      (fun i ↦ (hprop i).2.1) (fun i v ↦ (hprop i).2.2 v) hmono n⟩
  · rw [← hnm, (hprop n).2.1, b.orthonormal.norm_eq_one]
  · rw [(hprop n).2.2 v, ← (hprop n).2.1, hin]
  · have hcoef (n : ℕ) : b.repr (j' v) n = 0 := by
      rw [b.repr_apply_apply, ← (hprop n).2.1, hin, hv n]
    have hs := b.hasSum_repr (j' v)
    simp only [hcoef, zero_smul] at hs
    exact congrArg Subtype.val (hs.unique hasSum_zero)

end Ordered

end PDE.Analysis.Variational
