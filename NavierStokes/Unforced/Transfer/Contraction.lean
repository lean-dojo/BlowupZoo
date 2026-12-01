/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Transfer.StatementsAbstract
public import PDE.Analysis.Topology.Continuity

/-!
# The fixed point for the quadratic term of the sequence problem

Given a bounded right inverse `R` of the linear sequence problem, the quadratic equation for the
perturbation has a solution for every small change `ξ` of the initial value. `Breakdown.contraction`
proves `ContractionStatement`: there are `ϱ₀ > 0` and `C₁` such that for `‖ξ‖ ≤ ϱ₀` some `e` with
`‖e‖ ≤ C₁ ‖ξ‖` and a bounded `z` solve the equation with the terms `θⁿ N(zₙ, zₙ)`.
`Breakdown.transferHolds_of_dichotomy` in `NavierStokes.Unforced.Transfer.Exports` passes it to
`Breakdown.transferHolds_of`, and `NavierStokes.Unforced.Frac.ScaledExports` reuses it.

## Motivation

After the linearized problem along the orbit has a bounded right inverse, the nonlinear
problem for the perturbation is a quadratic equation on bounded sequences of pieces. Does it
have a small solution for every small change of the initial value? (question `unforced`) The
module proves this abstractly, for the transfer theorem.

## The idea

The unknowns are a parameter `e` and a bounded sequence `z`. The equation asks that the
linear sequence operator applied to `(e, z)` equals `Γ ξ` in the first entry plus the
quadratic terms `θⁿ N(z n, z n)`. Since `0 < θ ≤ 1`, the right side is a bounded sequence
with norm at most `‖Γ‖ ‖ξ‖ + ‖N‖ ‖z‖²`, and it is Lipschitz in `z` with constant
`‖N‖ (‖z‖ + ‖w‖)`. Applying the right inverse `R` turns the equation into a fixed point
problem `z = G z` with `‖G z‖ ≤ b + K ‖z‖²`. For `8 K b ≤ 1` the map sends the ball of radius
`2b` into itself and contracts it, so it has a fixed point there.

## Main results

* **general lemma** `Breakdown.contraction`: the proposition `ContractionStatement`: for Banach
  spaces `X` and `Y`, operators `A n`, `Γ`, `Ev`, `J`, a bounded bilinear map `N`, `0 < θ ≤ 1` and a
  bounded right inverse `R` of the linear sequence problem, there are `ϱ₀ > 0` and `C₁` such that
  for every `‖ξ‖ ≤ ϱ₀` there are `e` with `‖e‖ ≤ C₁ ‖ξ‖` and a bounded sequence `z` with
  `z n - A n (z n) - θ⁻¹ Γ (Ev (z (n-1))) = θⁿ N(z n, z n)` for `n ≥ 1`, and with `Γ (J e + ξ)` in
  place of the third term for `n = 0`.

## Relations

The statement is defined in `NavierStokes.Unforced.Transfer.StatementsAbstract`.
`Breakdown.transferHolds_of` of `NavierStokes.Unforced.Transfer.Main` applies it with the
bilinear term on a piece as `N`. `NavierStokes.Unforced.Frac.ScaledExports` reuses it.

The module uses the shared lemmas `exists_fixedPoint_norm_le_two_mul` of
`PDE.Analysis.Topology.Continuity`.

## What stays open

Nothing: the statement is about arbitrary Banach spaces and does not mention the equations.
The right inverse is a hypothesis; `Breakdown.stepData_of` supplies it.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal NNReal
open Metric Set

noncomputable section

namespace Breakdown

/-- The quadratic sequence problem has a solution for every small change `ξ` of the initial value.
Given `0 < θ ≤ 1`, a bounded bilinear `N` and a bounded right inverse `R` of the linear sequence
problem, there are `ϱ₀ > 0` and `C₁` such that for `‖ξ‖ ≤ ϱ₀` some `e` with `‖e‖ ≤ C₁ ‖ξ‖` and a
bounded `z` solve that problem with the right side `θⁿ N(z n, z n)` and `J e + ξ` in place of `J e`.
The proof bounds the right side together with `Γ ξ` by `‖Γ‖ ‖ξ‖ + ‖N‖ ‖z‖²`, applies `R` and takes a
fixed point from `PDE.Analysis.exists_fixedPoint_norm_le_two_mul`. -/
theorem contraction : ContractionStatement := by
  intro X Y _ _ _ _ _ _ A Γ Ev J N θ R hθ hθ1 hR
  have hnorm : ∀ (z : lp (fun _ : ℕ => Y) ∞) (n : ℕ), ‖z n‖ ≤ ‖z‖ :=
    fun z n => lp.norm_apply_le_norm ENNReal.top_ne_zero z n
  have hpow : ∀ n : ℕ, ‖θ ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow, Real.norm_of_nonneg hθ.le]
    exact pow_le_one₀ hθ.le hθ1
  -- Entry `n` of the right side, `(if n = 0 then Γ ξ else 0) + θ ^ n • N (z n) (z n)`, has norm at
  -- most `‖Γ‖ * ‖ξ‖ + ‖N‖ * ‖z‖ ^ 2`.
  have hpt : ∀ (ξ : X) (z : lp (fun _ : ℕ => Y) ∞) (n : ℕ),
      ‖(if n = 0 then Γ ξ else 0) + θ ^ n • N (z n) (z n)‖ ≤ ‖Γ‖ * ‖ξ‖ + ‖N‖ * ‖z‖ ^ 2 := by
    intro ξ z n
    have e1 : ‖(if n = 0 then Γ ξ else 0 : Y)‖ ≤ ‖Γ‖ * ‖ξ‖ := by
      split_ifs
      · exact Γ.le_opNorm ξ
      · simp only [norm_zero]; positivity
    have e2 : ‖θ ^ n • N (z n) (z n)‖ ≤ ‖N‖ * ‖z‖ ^ 2 := by
      rw [norm_smul]
      calc ‖θ ^ n‖ * ‖N (z n) (z n)‖ ≤ 1 * (‖N‖ * ‖z n‖ * ‖z n‖) := by
            gcongr
            exacts [hpow n, N.le_opNorm₂ _ _]
        _ ≤ ‖N‖ * ‖z‖ ^ 2 := by
            rw [one_mul, sq, ← mul_assoc]
            gcongr <;> exact hnorm z n
    exact (norm_add_le _ _).trans (add_le_add e1 e2)
  -- So the right side is a bounded sequence `g ξ z`, with `‖g ξ z‖ ≤ ‖Γ‖ * ‖ξ‖ + ‖N‖ * ‖z‖ ^ 2`
  -- (`hgn`).
  have hmem : ∀ (ξ : X) (z : lp (fun _ : ℕ => Y) ∞),
      Memℓp (fun n : ℕ => (if n = 0 then Γ ξ else 0) + θ ^ n • N (z n) (z n)) ∞ := by
    intro ξ z
    refine memℓp_infty ⟨‖Γ‖ * ‖ξ‖ + ‖N‖ * ‖z‖ ^ 2, ?_⟩
    rintro - ⟨n, rfl⟩
    exact hpt ξ z n
  obtain ⟨g, hg⟩ : ∃ g : X → lp (fun _ : ℕ => Y) ∞ → lp (fun _ : ℕ => Y) ∞,
      ∀ ξ z n, g ξ z n = (if n = 0 then Γ ξ else 0) + θ ^ n • N (z n) (z n) :=
    ⟨fun ξ z => ⟨_, hmem ξ z⟩, fun _ _ _ => rfl⟩
  have hgn : ∀ ξ z, ‖g ξ z‖ ≤ ‖Γ‖ * ‖ξ‖ + ‖N‖ * ‖z‖ ^ 2 := fun ξ z =>
    lp.norm_le_of_forall_le (by positivity) fun n => by rw [hg]; exact hpt ξ z n
  -- Lipschitz bound: `‖g ξ z - g ξ w‖ ≤ ‖N‖ * (‖z‖ + ‖w‖) * ‖z - w‖`, since
  -- `N (z n) (z n) - N (w n) (w n)` splits into two terms with `z n - w n`.
  have hgd : ∀ ξ z w, ‖g ξ z - g ξ w‖ ≤ ‖N‖ * (‖z‖ + ‖w‖) * ‖z - w‖ := by
    intro ξ z w
    refine lp.norm_le_of_forall_le (by positivity) fun n => ?_
    have hd : ‖z n - w n‖ ≤ ‖z - w‖ := by
      have := hnorm (z - w) n
      rwa [lp.coeFn_sub, Pi.sub_apply] at this
    have hsplit : N (z n) (z n) - N (w n) (w n) = N (z n - w n) (z n) + N (w n) (z n - w n) := by
      simp only [map_sub, sub_apply]
      abel
    rw [lp.coeFn_sub, Pi.sub_apply, hg, hg, add_sub_add_left_eq_sub, ← smul_sub, hsplit,
      norm_smul]
    calc ‖θ ^ n‖ * ‖N (z n - w n) (z n) + N (w n) (z n - w n)‖
        ≤ 1 * (‖N‖ * ‖z n - w n‖ * ‖z n‖ + ‖N‖ * ‖w n‖ * ‖z n - w n‖) := by
          gcongr
          · exact hpow n
          · exact (norm_add_le _ _).trans (add_le_add (N.le_opNorm₂ _ _) (N.le_opNorm₂ _ _))
      _ ≤ 1 * (‖N‖ * ‖z - w‖ * ‖z‖ + ‖N‖ * ‖w‖ * ‖z - w‖) := by
          gcongr
          · exact hnorm z n
          · exact hnorm w n
      _ = ‖N‖ * (‖z‖ + ‖w‖) * ‖z - w‖ := by ring
  -- With `K = ‖R‖ * ‖N‖` and `B = ‖R‖ * ‖Γ‖`, the radius is `1 / (8 * (K + 1) * (B + 1))` and the
  -- constant is `‖R‖ * (‖Γ‖ + 2 * ‖N‖ * B)`.
  set K := ‖R‖ * ‖N‖ with hKdef
  set B := ‖R‖ * ‖Γ‖ with hBdef
  have hK : 0 ≤ K := by positivity
  have hB : 0 ≤ B := by positivity
  have hden : 0 < 8 * (K + 1) * (B + 1) := by positivity
  refine ⟨1 / (8 * (K + 1) * (B + 1)), by positivity, ‖R‖ * (‖Γ‖ + 2 * ‖N‖ * B), ?_⟩
  -- For `ξ` within the radius, `8 * K * (B * ‖ξ‖) ≤ 1` and `2 * (B * ‖ξ‖) ≤ 1`.
  intro ξ hξ
  have hξ' : 8 * (K + 1) * (B + 1) * ‖ξ‖ ≤ 1 := by
    rw [le_div_iff₀ hden] at hξ
    linarith
  have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  have hsmall : 8 * K * (B * ‖ξ‖) ≤ 1 := by
    have : K * B ≤ (K + 1) * (B + 1) := by nlinarith
    calc 8 * K * (B * ‖ξ‖) = 8 * (K * B) * ‖ξ‖ := by ring
      _ ≤ 8 * ((K + 1) * (B + 1)) * ‖ξ‖ := by gcongr
      _ ≤ 1 := by linarith
  have hsmall2 : 2 * (B * ‖ξ‖) ≤ 1 := by
    have : 2 * B ≤ 8 * (K + 1) * (B + 1) := by nlinarith
    calc 2 * (B * ‖ξ‖) = 2 * B * ‖ξ‖ := by ring
      _ ≤ 8 * (K + 1) * (B + 1) * ‖ξ‖ := by gcongr
      _ ≤ 1 := hξ'
  have hRg : ∀ z, ‖R (g ξ z)‖ ≤ ‖R‖ * (‖Γ‖ * ‖ξ‖ + ‖N‖ * ‖z‖ ^ 2) := fun z =>
    (R.le_opNorm _).trans (by gcongr; exact hgn ξ z)
  -- The map `fun z => (R (g ξ z)).2` has a fixed point `z` with `‖z‖ ≤ 2 * (B * ‖ξ‖)`
  -- (`exists_fixedPoint_norm_le_two_mul`).
  obtain ⟨z, hz, hzn⟩ := exists_fixedPoint_norm_le_two_mul (fun z => (R (g ξ z)).2)
    (B * ‖ξ‖) K (by positivity) hK hsmall
    (fun z => (norm_snd_le _).trans ((hRg z).trans (le_of_eq (by rw [hKdef, hBdef]; ring))))
    (fun z w => by
      rw [← Prod.snd_sub, ← map_sub]
      refine (norm_snd_le _).trans ((R.le_opNorm _).trans ?_)
      calc ‖R‖ * ‖g ξ z - g ξ w‖ ≤ ‖R‖ * (‖N‖ * (‖z‖ + ‖w‖) * ‖z - w‖) := by
            gcongr; exact hgd ξ z w
        _ = K * (‖z‖ + ‖w‖) * ‖z - w‖ := by rw [hKdef]; ring)
  -- The solution is `(R (g ξ z)).1` with `z`. First part: its norm is at most
  -- `‖R‖ * (‖Γ‖ + 2 * ‖N‖ * B) * ‖ξ‖`, because `‖z‖ ^ 2 ≤ 2 * (B * ‖ξ‖)`.
  refine ⟨(R (g ξ z)).1, z, ?_, ?_⟩
  · have hz1 : ‖z‖ ≤ 1 := by linarith
    have hzsq : ‖z‖ ^ 2 ≤ 2 * (B * ‖ξ‖) := by
      calc ‖z‖ ^ 2 = ‖z‖ * ‖z‖ := sq _
        _ ≤ 1 * ‖z‖ := by gcongr
        _ ≤ 2 * (B * ‖ξ‖) := by linarith
    calc ‖(R (g ξ z)).1‖ ≤ ‖R (g ξ z)‖ := norm_fst_le _
      _ ≤ ‖R‖ * (‖Γ‖ * ‖ξ‖ + ‖N‖ * ‖z‖ ^ 2) := hRg z
      _ ≤ ‖R‖ * (‖Γ‖ * ‖ξ‖ + ‖N‖ * (2 * (B * ‖ξ‖))) := by gcongr
      _ = ‖R‖ * (‖Γ‖ + 2 * ‖N‖ * B) * ‖ξ‖ := by ring
  -- Second part, the equation at `n`: the hypothesis `hR` for `g ξ z`, where `(R (g ξ z)).2 = z`.
  -- For `n = 0` the term `Γ ξ` moves to the left side.
  · intro n
    have h := hR (g ξ z) n
    have hz' : (R (g ξ z)).2 = z := hz
    rw [hz', hg] at h
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ite_true, pow_zero, one_smul] at h ⊢
      rw [map_add, ← sub_sub, h]
      abel
    · simp only [ite_eq_right hn, zero_add] at h ⊢
      exact h

end Breakdown
