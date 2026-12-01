/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Relax.Dyadic.Basic
import Questions.NavierStokes

/-!
# The dyadic model: small data keep a weighted sup bound

## Motivation

Question `unforced` (from Hou's second question; thought experiment `relax`): in the breakdown
theorem for the dyadic model, in which norm do the data have to be large? This module answers
from the side of regularity. For `ν > 0` and without force there are nonnegative data that are
as large as wanted in the norm of any index `γ ≥ 1 - 2 α` and all of whose solutions keep a
weighted sup bound. So, for the solutions that exist, largeness of the data in such a norm does
not give the breakdown of a weighted sup bound.

## The idea

At a level that is small against the viscosity, the dissipation of a shell absorbs what the
shell below can send into it. So a suitable profile of such levels is an invariant region for
the solutions with nonnegative data, and data below the profile stay below it.

For the dyadic model `a_j' = -ν lam ^ (2 α j) a_j + lam ^ j a_{j-1}² - lam ^ (j + 1) a_j a_{j+1}`
of `NavierStokes.Relax.Dyadic.Basic` without force and with viscosity `ν > 0`, this file proves,
for `lam ≥ 1`, that solutions with nonnegative data that vanish from a shell `N` on and satisfy
`a_j (0) ≤ B lam ^ (-(1 - 2 α) j)` below it, with `B ≥ 0` and `B lam ^ (1 - 2 α + s) ≤ ν`, keep a
weighted sup bound of weight `s ≥ 1 - 2 α` on their whole interval. The proof
is a comparison on each shell: at the level `c_{j+1}` the dissipation of shell `j + 1` absorbs
what shell `j` can send, if `lam ^ (j + 1) c_j² ≤ ν lam ^ (2 α (j + 1)) c_{j+1}`.

The weight `1 - 2 α` is the one that the scaling of the model (`IsSolution.shift`) leaves
invariant. Data of the form `a_j (0) = B lam ^ (-(1 - 2 α) j)` for `j < N`, with `B`
small against `ν` and `N` large, are of this kind and large in every weighted norm of
index `γ ≥ 1 - 2 α`. In the results of this file the weight `s` of the sup bound is prescribed
before the datum is chosen; no single datum is shown to have solutions that are bounded in
every weight.

## Main results

All names are in the namespace `NavierStokes.Dyadic`. All statements are about every solution
of the dyadic model that exists; no solution is constructed.

* **all** `IsSolution.le_of_barrier`: for `lam ≥ 0`, `ν ≥ 0` and numbers `c_j` with
  `lam ^ (j + 1) c_j² ≤ ν lam ^ (2 α (j + 1)) c_{j+1}`, a solution without force with
  `0 ≤ a_j (0) ≤ c_j` for all `j` has `a_j (t) ≤ c_j` on `[0, T]`.
* **all** `IsSolution.regular_of_flat`: for `lam ≥ 1`, `s ≥ 1 - 2 α` and `B ≥ 0` with
  `B lam ^ (1 - 2 α + s) ≤ ν`, a solution without force whose data are nonnegative, satisfy
  `a_j (0) ≤ B lam ^ (-(1 - 2 α) j)` for `j < N` and vanish for `j ≥ N` satisfies
  `Regular lam s (B lam ^ ((s - (1 - 2 α)) N)) T a`. The condition on `B` does not depend on
  `N`.
* **construction** `NavierStokes.Dyadic.exists_regular_of_index_ge`,
  `NavierStokes.Dyadic.exists_bounded_norm_integral`: for `lam > 1`, `ν > 0`, `γ ≥ 1 - 2 α` and
  every `M` there are nonnegative data `d` with finitely many nonzero shells and
  `∑ j < N, lam ^ (2 γ j) d_j² > M²` such that every solution without force from `d`, on every
  `[0, T]`, keeps a weighted sup bound of a prescribed weight `s ≥ 1 - 2 α` with a constant
  that does not depend on `T` or on the solution; respectively, for `T ≥ 0`, has time integrals
  of the cubes of the norms of a prescribed index `σ` of the first `N'` shells that are at most
  `T C₀` with one constant `C₀`. The weight, respectively the index, is prescribed before the
  datum is chosen. These are two existence statements. The witness of each is one explicit datum
  for each choice of the parameters, and the conclusion is about every solution from that datum.

## Relations

* Used here, of `NavierStokes.Relax.Dyadic.Basic`: `IsSolution.nonneg` (the shells stay
  nonnegative), `nonneg_of_neg_mul_le_deriv` (the comparison on each shell) and
  `Regular.integral_norm_cube_le`.
* Inside the module: `IsSolution.regular_of_flat` is `IsSolution.le_of_barrier` for the levels
  `B lam ^ (-(1 - 2 α) j)` up to shell `N` and `B lam ^ (-(1 - 2 α) N) lam ^ (-s (j - N))` from
  shell `N` on. `exists_regular_of_index_ge` applies `IsSolution.regular_of_flat` to the data
  `d_j = ν lam ^ (-(1 - 2 α + s)) lam ^ (-(1 - 2 α) j)`, `j < N`. `exists_bounded_norm_integral`
  is a corollary of `exists_regular_of_index_ge` for the weight `max (σ + 1) (1 - 2 α)`.
* Relation to `NavierStokes.Relax.Dyadic.Breakdown`: for `ν > 0`, `0 < α < 1 / 3` and without
  force, the theorem on the breakdown of a weighted sup bound from data that are large in a
  norm of index `γ`, with a threshold that does not depend on the solution, holds for
  `γ < 1 - 2 α` (`IsSolution.exists_shell_lt`) and, by the results of this file and the
  existence of solutions (on paper, Theorem 4.1 of Cheskidov's paper), for no `γ ≥ 1 - 2 α`.
  The comparison with the published theorem is in the docstring of that module.
* Used later: no module imports this one.

## What stays open

The existence of solutions: for `ν > 0` and `α > 0` Cheskidov's Theorem 4.1 gives a global
solution for every datum of finite energy; it is not formalized. Nothing is proved here for
data that are not small, nothing for the model with a force, and nothing for `ν = 0`, where
the smallness condition of `IsSolution.regular_of_flat` (which has `lam ≥ 1`) forces zero data.

That a breakdown theorem with a threshold that does not depend on the solution fails for the
indices `γ ≥ 1 - 2 α` is not a Lean statement. It needs the existence of solutions from these
data, which is known on paper only, and the comparison of the Lean statements with the
published theorem, which is made by hand in `NavierStokes.Relax.Dyadic.Breakdown`.

## References

* A. Cheskidov, *Blow-up in finite time for the dyadic model of the Navier-Stokes equations*,
  Trans. Amer. Math. Soc. 360 (2008), 5101-5120, arXiv:math/0601074. Theorem 4.1: existence.
  Numbering of arXiv:math/0601074v2; the journal version was not consulted.
-/

namespace NavierStokes.Dyadic

open Set

/-! ### An invariant region -/

/-- **An invariant region.** Let `lam ≥ 0`, `ν ≥ 0`, and let `c_j` be numbers with
`lam ^ (j + 1) c_j² ≤ ν lam ^ (2 α (j + 1)) c_{j+1}` for all `j`. A solution of the dyadic model
without force on `[0, T]` with `0 ≤ a_j (0) ≤ c_j` for all `j` satisfies `a_j (t) ≤ c_j` on
`[0, T]`: at the level `c_{j+1}` the dissipation of shell `j + 1` absorbs what shell `j` can
send.

Why it matters: it bounds every solution from data below the levels `c_j` on its whole
interval, and the levels need not be small in any norm.
Proof idea: induction on the shell. If `a_j ≤ c_j`, then `c_{j+1} - a_{j+1}` satisfies a linear
differential inequality, and `nonneg_of_neg_mul_le_deriv` keeps it nonnegative. -/
theorem IsSolution.le_of_barrier {lam ν α T : ℝ} {a : ℕ → ℝ → ℝ} {c : ℕ → ℝ} (hlam : 0 ≤ lam)
    (hν : 0 ≤ ν) (ha : IsSolution lam ν α 0 T a) (h0 : ∀ j, 0 ≤ a j 0) (hc0 : ∀ j, a j 0 ≤ c j)
    (hc : ∀ j, lam ^ (j + 1) * c j ^ 2 ≤ ν * lam ^ (2 * α * ((j + 1 : ℕ) : ℝ)) * c (j + 1))
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) : a j t ≤ c j := by
  have hpos : ∀ u ∈ Icc 0 T, ∀ i, 0 ≤ a i u := fun u hu i ↦
    ha.nonneg hlam (fun _ _ _ ↦ le_rfl) h0 hu i
  induction j generalizing t with
  | zero =>
    refine sub_nonneg.mp (nonneg_of_neg_mul_le_deriv (f := fun u ↦ c 0 - a 0 u)
      (p := fun _ ↦ ν * lam ^ (2 * α * ((0 : ℕ) : ℝ))) (continuousOn_const.sub (ha 0).1)
      continuousOn_const (fun u hu ↦ ?_) (sub_nonneg.mpr (hc0 0)) ht)
    have hu' := Ioo_subset_Icc_self hu
    have h1 : 0 ≤ lam ^ (0 + 1) * a 0 u * a (0 + 1) u :=
      mul_nonneg (mul_nonneg (pow_nonneg hlam _) (hpos u hu' _)) (hpos u hu' _)
    have h2 : 0 ≤ ν * lam ^ (2 * α * ((0 : ℕ) : ℝ)) * c 0 :=
      mul_nonneg (mul_nonneg hν (Real.rpow_nonneg hlam _)) ((h0 0).trans (hc0 0))
    have key : rhs lam ν α 0 a 0 u ≤ ν * lam ^ (2 * α * ((0 : ℕ) : ℝ)) * (c 0 - a 0 u) := by
      rw [rhs, below_zero, Pi.zero_apply, Pi.zero_apply]
      linarith
    exact ⟨_, ((ha 0).2 u hu).const_sub (c 0), neg_le_neg key⟩
  | succ j ih =>
    refine sub_nonneg.mp (nonneg_of_neg_mul_le_deriv (f := fun u ↦ c (j + 1) - a (j + 1) u)
      (p := fun _ ↦ ν * lam ^ (2 * α * ((j + 1 : ℕ) : ℝ)))
      (continuousOn_const.sub (ha (j + 1)).1) continuousOn_const (fun u hu ↦ ?_)
      (sub_nonneg.mpr (hc0 (j + 1))) ht)
    have hu' := Ioo_subset_Icc_self hu
    have h1 : 0 ≤ lam ^ (j + 1 + 1) * a (j + 1) u * a (j + 1 + 1) u :=
      mul_nonneg (mul_nonneg (pow_nonneg hlam _) (hpos u hu' _)) (hpos u hu' _)
    have h2 : a j u ^ 2 ≤ c j ^ 2 := pow_le_pow_left₀ (hpos u hu' j) (ih hu') 2
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hlam (j + 1))
    have key : rhs lam ν α 0 a (j + 1) u ≤
        ν * lam ^ (2 * α * ((j + 1 : ℕ) : ℝ)) * (c (j + 1) - a (j + 1) u) := by
      rw [rhs, below_succ, Pi.zero_apply, Pi.zero_apply]
      linarith [hc j]
    exact ⟨_, ((ha (j + 1)).2 u hu).const_sub (c (j + 1)), neg_le_neg key⟩

/-! ### Data that are large in a norm of index at least `1 - 2 α` -/

/-- **Data that are flat in the weight `1 - 2 α` up to a shell `N` keep a weighted sup bound.**
Let `lam ≥ 1`, `s ≥ 1 - 2 α`, `B ≥ 0` with `B lam ^ (1 - 2 α + s) ≤ ν`, and let `N` be a shell.
A solution of the dyadic model without force on `[0, T]` whose data are nonnegative, satisfy
`a_j (0) ≤ B lam ^ (-(1 - 2 α) j)` for `j < N` and vanish for `j ≥ N` satisfies the weighted sup
bound `|a_j (t)| ≤ B lam ^ ((s - (1 - 2 α)) N) lam ^ (-s j)` on `[0, T]`. The condition on `B`
does not depend on `N`. The barrier is `B lam ^ (-(1 - 2 α) j)` up to shell `N` and
`B lam ^ (-(1 - 2 α) N) lam ^ (-s (j - N))` from shell `N` on.

Why it matters: the condition on `B` is the same for every `N`. So the data may be large in
every norm of an index `γ ≥ 1 - 2 α`, in which each of the first `N` shells of the profile
`B lam ^ (-(1 - 2 α) j)` counts at least `B²`.
Proof idea: `IsSolution.le_of_barrier` for this barrier. The condition
`B lam ^ (1 - 2 α + s) ≤ ν` gives its hypothesis on every shell. -/
theorem IsSolution.regular_of_flat {lam ν α s B T : ℝ} {a : ℕ → ℝ → ℝ} {N : ℕ}
    (hlam : 1 ≤ lam) (hs : 1 - 2 * α ≤ s) (hB : 0 ≤ B) (hBν : B * lam ^ (1 - 2 * α + s) ≤ ν)
    (ha : IsSolution lam ν α 0 T a) (h0 : ∀ j, 0 ≤ a j 0)
    (hd : ∀ j, j < N → a j 0 ≤ B * lam ^ (-((1 - 2 * α) * (j : ℝ))))
    (hz : ∀ j, N ≤ j → a j 0 = 0) :
    Regular lam s (B * lam ^ ((s - (1 - 2 * α)) * (N : ℝ))) T a := by
  have hlam0 : 0 < lam := one_pos.trans_le hlam
  have hν : 0 ≤ ν := (mul_nonneg hB (Real.rpow_nonneg hlam0.le _)).trans hBν
  -- the exponents of the barrier: `(1 - 2 α) j` up to shell `N`, then
  -- `(1 - 2 α) N + s (j - N)`
  obtain ⟨e, hedef⟩ : ∃ e : ℕ → ℝ, ∀ j, e j = if j ≤ N then (1 - 2 * α) * (j : ℝ) else
      (1 - 2 * α) * (N : ℝ) + s * ((j : ℝ) - (N : ℝ)) := ⟨_, fun _ ↦ rfl⟩
  have he_le : ∀ j, j ≤ N → e j = (1 - 2 * α) * (j : ℝ) := by
    intro j hj
    simp only [hedef, hj, ↓reduceIte]
  have he_ge : ∀ j, N ≤ j → e j = (1 - 2 * α) * (N : ℝ) + s * ((j : ℝ) - (N : ℝ)) := by
    intro j hj
    rcases hj.eq_or_lt with rfl | hlt
    · rw [he_le _ le_rfl]
      ring
    · simp only [hedef, not_le.mpr hlt, ↓reduceIte]
  have hcnn : ∀ j, 0 ≤ B * lam ^ (-(e j)) := fun j ↦
    mul_nonneg hB (Real.rpow_nonneg hlam0.le _)
  -- the data lie below the barrier
  have hc0 : ∀ j, a j 0 ≤ B * lam ^ (-(e j)) := by
    intro j
    rcases lt_or_ge j N with hj | hj
    · rw [he_le j hj.le]
      exact hd j hj
    · rw [hz j hj]
      exact hcnn j
  -- the barrier satisfies the hypothesis of the invariant region on every shell
  have hc : ∀ j, lam ^ (j + 1) * (B * lam ^ (-(e j))) ^ 2 ≤
      ν * lam ^ (2 * α * ((j + 1 : ℕ) : ℝ)) * (B * lam ^ (-(e (j + 1)))) := by
    intro j
    have hE : ((j + 1 : ℕ) : ℝ) + -(e j) * ((2 : ℕ) : ℝ) ≤
        1 - 2 * α + s + (2 * α * ((j + 1 : ℕ) : ℝ) + -(e (j + 1))) := by
      rcases Nat.lt_or_ge j N with hj | hj
      · rw [he_le j hj.le, he_le (j + 1) hj]
        push_cast
        linarith
      · have hjN : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
        rw [he_ge j hj, he_ge (j + 1) (hj.trans (Nat.le_add_right j 1))]
        push_cast
        linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hjN)]
    have h1 : lam ^ (j + 1) * (lam ^ (-(e j))) ^ 2 ≤
        lam ^ (1 - 2 * α + s) * (lam ^ (2 * α * ((j + 1 : ℕ) : ℝ)) * lam ^ (-(e (j + 1)))) := by
      rw [← Real.rpow_natCast lam (j + 1), ← Real.rpow_mul_natCast hlam0.le (-(e j)) 2,
        ← Real.rpow_add hlam0, ← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
      exact Real.rpow_le_rpow_of_exponent_le hlam hE
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hB hB)
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hBν
        (mul_nonneg (Real.rpow_nonneg hlam0.le (2 * α * ((j + 1 : ℕ) : ℝ)))
          (Real.rpow_nonneg hlam0.le (-(e (j + 1)))))) hB
    linarith
  -- the solution stays below the barrier, and the barrier is at most
  -- `B lam ^ ((s - (1 - 2 α)) N) lam ^ (-s j)`
  intro t ht j
  rw [abs_of_nonneg (ha.nonneg hlam0.le (fun _ _ _ ↦ le_rfl) h0 ht j)]
  refine (ha.le_of_barrier hlam0.le hν h0 hc0 hc j ht).trans ?_
  have hexp : -(e j) ≤ (s - (1 - 2 * α)) * (N : ℝ) + -(s * (j : ℝ)) := by
    rcases Nat.lt_or_ge j N with hj | hj
    · have hjN : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj.le
      rw [he_le j hj.le]
      linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hjN)]
    · rw [he_ge j hj]
      linarith
  have h4 := Real.rpow_le_rpow_of_exponent_le hlam hexp
  rw [Real.rpow_add hlam0] at h4
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 hB

/-- **Data that are large in a weighted norm of index `γ ≥ 1 - 2 α` and whose solutions all
keep a weighted sup bound.** Let `lam > 1`, `ν > 0`, `s ≥ 1 - 2 α` and `γ ≥ 1 - 2 α`. For every
`M` there are nonnegative data `d` with finitely many nonzero shells and
`∑ j < N, lam ^ (2 γ j) d_j² > M²`, and a constant `B'`, such that every solution of the dyadic
model without force, on every interval `[0, T]`, that starts from `d` satisfies
`|a_j (t)| ≤ B' lam ^ (-s j)` on `[0, T]`. The constant does not depend on `T` or on the
solution. The weight `s` is prescribed before the datum is chosen. The data are
`d_j = ν lam ^ (-(1 - 2 α + s)) lam ^ (-(1 - 2 α) j)` for `j < N`, with `N` large. No solution
is constructed.

Why it matters: with a threshold that does not depend on the solution, largeness of the data
in a norm of index `γ ≥ 1 - 2 α` does not give the breakdown of a weighted sup bound. Together
with `IsSolution.exists_shell_lt` of `NavierStokes.Relax.Dyadic.Breakdown`, which gives the
breakdown for every index below `1 - 2 α`, this locates the border of the index, for the
solutions that exist.
Proof idea: `IsSolution.regular_of_flat` for the amplitude `B = ν lam ^ (-(1 - 2 α + s))`. Each
of the first `N` shells adds at least `B²` to the norm of index `γ`, so `N > M² / B²` shells
are enough. -/
@[answers unforced : construction]
theorem exists_regular_of_index_ge {lam ν α γ s : ℝ} (hlam : 1 < lam) (hν : 0 < ν)
    (hs : 1 - 2 * α ≤ s) (hγ : 1 - 2 * α ≤ γ) (M : ℝ) :
    ∃ (N : ℕ) (d : ℕ → ℝ) (B' : ℝ), (∀ j, 0 ≤ d j) ∧ (∀ j, N ≤ j → d j = 0) ∧
      M ^ 2 < ∑ j ∈ Finset.range N, lam ^ (2 * γ * (j : ℝ)) * d j ^ 2 ∧
      ∀ (T : ℝ) (a : ℕ → ℝ → ℝ), IsSolution lam ν α 0 T a → (∀ j, a j 0 = d j) →
        Regular lam s B' T a := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  -- the amplitude `B = ν lam ^ (-(1 - 2 α + s))`, which satisfies the smallness condition
  obtain ⟨B, hBdef⟩ : ∃ B, B = ν * lam ^ (-(1 - 2 * α + s)) := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hBdef]
    exact mul_pos hν (Real.rpow_pos_of_pos hlam0 _)
  have hBν : B * lam ^ (1 - 2 * α + s) ≤ ν := by
    rw [hBdef, mul_assoc, ← Real.rpow_add hlam0, neg_add_cancel, Real.rpow_zero, mul_one]
  -- the datum: `B lam ^ (-(1 - 2 α) j)` on the first `N` shells, with `N > M² / B²`
  obtain ⟨N, hN⟩ := exists_nat_gt (M ^ 2 / B ^ 2)
  obtain ⟨d, hddef⟩ : ∃ d : ℕ → ℝ, ∀ j,
      d j = if j < N then B * lam ^ (-((1 - 2 * α) * (j : ℝ))) else 0 := ⟨_, fun _ ↦ rfl⟩
  have hd_lt : ∀ j, j < N → d j = B * lam ^ (-((1 - 2 * α) * (j : ℝ))) := by
    intro j hj
    simp only [hddef, hj, ↓reduceIte]
  have hd_ge : ∀ j, N ≤ j → d j = 0 := by
    intro j hj
    simp only [hddef, not_lt.mpr hj, ↓reduceIte]
  have hdnn : ∀ j, 0 ≤ d j := by
    intro j
    rcases Nat.lt_or_ge j N with hj | hj
    · rw [hd_lt j hj]
      exact mul_nonneg hB.le (Real.rpow_nonneg hlam0.le _)
    · rw [hd_ge j hj]
  -- every shell `j < N` adds at least `B²` to the norm of index `γ`, because `γ ≥ 1 - 2 α`
  have hterm : ∀ j ∈ Finset.range N, B ^ 2 ≤ lam ^ (2 * γ * (j : ℝ)) * d j ^ 2 := by
    intro j hj
    have h1 : lam ^ (2 * γ * (j : ℝ)) * (lam ^ (-((1 - 2 * α) * (j : ℝ)))) ^ 2 =
        lam ^ (2 * (γ - (1 - 2 * α)) * (j : ℝ)) := by
      rw [← Real.rpow_mul_natCast hlam0.le, ← Real.rpow_add hlam0]
      congr 1
      push_cast
      ring
    have h2 : 1 ≤ lam ^ (2 * (γ - (1 - 2 * α)) * (j : ℝ)) :=
      Real.one_le_rpow hlam.le
        (mul_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hγ)) (Nat.cast_nonneg j))
    rw [hd_lt j (Finset.mem_range.mp hj)]
    calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
      _ ≤ B ^ 2 * lam ^ (2 * (γ - (1 - 2 * α)) * (j : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg B)
      _ = lam ^ (2 * γ * (j : ℝ)) * (B * lam ^ (-((1 - 2 * α) * (j : ℝ)))) ^ 2 := by
        rw [← h1]
        ring
  have hsum : (N : ℝ) * B ^ 2 ≤ ∑ j ∈ Finset.range N, lam ^ (2 * γ * (j : ℝ)) * d j ^ 2 := by
    have h := Finset.sum_le_sum hterm
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  -- every solution from this datum keeps the weighted sup bound of `regular_of_flat`
  refine ⟨N, d, B * lam ^ ((s - (1 - 2 * α)) * (N : ℝ)), hdnn, hd_ge,
    ((div_lt_iff₀ (pow_pos hB 2)).mp hN).trans_le hsum,
    fun T a ha had ↦ ha.regular_of_flat (N := N) hlam.le hs hB.le hBν (fun j ↦ ?_)
      (fun j hj ↦ ?_) fun j hj ↦ ?_⟩
  · rw [had]
    exact hdnn j
  · rw [had, hd_lt j hj]
  · rw [had, hd_ge j hj]

/-- **Data that are large in the norm of index `γ ≥ 1 - 2 α` and whose solutions have bounded
norm integrals.** Let `lam > 1`, `ν > 0`, `γ ≥ 1 - 2 α`, and let `σ` be any index. For every `M`
there are nonnegative data `d` with finitely many nonzero shells and
`∑ j < N, lam ^ (2 γ j) d_j² > M²`, and a constant `C₀`, such that for every `T ≥ 0` and every
solution of the dyadic model without force on `[0, T]` that starts from `d`, the time integrals
over `[0, T]` of the cubes of the norms of index `σ` of the first `N'` shells are at most
`T C₀` for all `N'`. The constant does not depend on `T`, on `N'` or on the solution. The index
`σ` is prescribed before the datum is chosen. No solution is constructed.

Why it matters: it is the same statement for the hypothesis in the mean in time of the
breakdown theorems. No solution from these data violates it on any interval.
Proof idea: `exists_regular_of_index_ge` for the weight `max (σ + 1) (1 - 2 α)`, which is larger
than `σ`, and `Regular.integral_norm_cube_le`. -/
theorem exists_bounded_norm_integral {lam ν α γ : ℝ} (hlam : 1 < lam) (hν : 0 < ν)
    (hγ : 1 - 2 * α ≤ γ) (σ M : ℝ) :
    ∃ (N : ℕ) (d : ℕ → ℝ) (C₀ : ℝ), (∀ j, 0 ≤ d j) ∧ (∀ j, N ≤ j → d j = 0) ∧
      M ^ 2 < ∑ j ∈ Finset.range N, lam ^ (2 * γ * (j : ℝ)) * d j ^ 2 ∧
      ∀ (T : ℝ) (a : ℕ → ℝ → ℝ), 0 ≤ T → IsSolution lam ν α 0 T a → (∀ j, a j 0 = d j) →
        ∀ N' : ℕ, ∫ t in (0 : ℝ)..T,
          (∑ j ∈ Finset.range N', (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) *
            √(∑ j ∈ Finset.range N', (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) ≤ T * C₀ := by
  obtain ⟨N, d, B', hd, hdN, hM, h⟩ := exists_regular_of_index_ge
    (s := max (σ + 1) (1 - 2 * α)) hlam hν (le_max_right _ _) hγ M
  exact ⟨N, d, _, hd, hdN, hM, fun T a hT ha had N' ↦
    (h T a ha had).integral_norm_cube_le hlam ((lt_add_one σ).trans_le (le_max_left _ _))
      (fun j ↦ (ha j).1) hT N'⟩

end NavierStokes.Dyadic
