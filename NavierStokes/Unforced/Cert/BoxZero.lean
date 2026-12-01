/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.FixedPointBox
public import PDE.Analysis.LinearAlgebra.Matrix

/-!
# A zero of a continuous map on a box that stays close to an invertible linear map

## Motivation

The fixed point argument gives, for each parameter of the box, a solution of the equations
with `k` extra forces, and a profile needs a parameter at which the multipliers of these
forces vanish. This module proves the finite dimensional statement that finds such a
parameter, for the step of the certificate chain that uses the box (question `unforced`).

## The idea

Let `Φ` be continuous on the box `[c - r, c + r]` of `ℝᵏ`, and let `M`, `N` be matrices with
`N M = 1`. Suppose that `|Φ(p)ⱼ - (M (p - c))ⱼ| ≤ c₀ + δⱼ` on the box and that
`Σⱼ |Nᵢⱼ| (c₀ + δⱼ) ≤ rᵢ` for every `i`. The map `p ↦ p - N Φ(p)` is continuous, and
`p - N Φ(p) - c = -N (Φ(p) - M (p - c))`, so it sends the box into itself. The fixed point
theorem of Brouwer for a box gives `p` with `N Φ(p) = 0`. Then `Φ(p) = M N Φ(p) = 0`, because
`M N = 1` for square matrices.

## Main results

* **general lemma** `Breakdown.exists_zero_of_inclusion`: for a centre `c` and radii `r ≥ 0` in
  `ℝᵏ`, matrices `M`, `N` with `N M = 1`, a real `c₀`, a vector `δ`, and `Φ` continuous on the box
  with the two inequalities above, there is `p` in the box with `Φ p = 0`.

The module has one further lemma, which is private: `|(N w)ᵢ| ≤ Σⱼ |Nᵢⱼ| |wⱼ|`.

## Relations

The module uses `Breakdown.exists_fixedPoint_box` of `NavierStokes.Unforced.Cert.FixedPointBox`,
the fixed point theorem of Brouwer for a box. `Breakdown.Cert.existsZeroHeldHolds_of` of
`NavierStokes.Unforced.Cert.ExistsZeroHeld` applies the lemma to the adjusted multiplier
`Breakdown.Cert.multiplierOf` of a certificate, with `M = slope`, `N = slopeInverse`,
`c₀ = 2 sizeBound` and `δ = slopeOffset`; the two inequalities come from the clauses
`slope_offset` and `inclusion` and from the size bound of a held solution.

## What stays open

Nothing: the lemma is proved as stated, for every `k`.
-/

open PDE.Analysis

@[expose] public section

namespace Breakdown

open Matrix

theorem exists_zero_of_inclusion {k : ℕ} (center radius : Fin k → ℝ) (hr : ∀ i, 0 ≤ radius i)
    (M N : Matrix (Fin k) (Fin k) ℝ) (hNM : N * M = 1) (c : ℝ) (δ : Fin k → ℝ)
    (Φ : (Fin k → ℝ) → Fin k → ℝ) (hΦ : ContinuousOn Φ (Set.Icc (center - radius) (center + radius)))
    (hdev : ∀ p ∈ Set.Icc (center - radius) (center + radius), ∀ j,
      |Φ p j - (M.mulVec (p - center)) j| ≤ c + δ j)
    (hincl : ∀ i, ∑ j, |N i j| * (c + δ j) ≤ radius i) :
    ∃ p ∈ Set.Icc (center - radius) (center + radius), Φ p = 0 := by
  have hab : center - radius ≤ center + radius := by
    intro i
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith [hr i]
  have hMN : M * N = 1 := mul_eq_one_comm.mp hNM
  have hf : ContinuousOn (fun p => p - N *ᵥ Φ p) (Set.Icc (center - radius) (center + radius)) :=
    continuousOn_id.sub ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hΦ)
  have hid : ∀ p : Fin k → ℝ,
      p - N *ᵥ Φ p - center = -(N *ᵥ (Φ p - M *ᵥ (p - center))) := by
    intro p
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    abel
  have hmap : Set.MapsTo (fun p => p - N *ᵥ Φ p) (Set.Icc (center - radius) (center + radius))
      (Set.Icc (center - radius) (center + radius)) := by
    intro p hp
    have hb : ∀ i, |(p - N *ᵥ Φ p) i - center i| ≤ radius i := by
      intro i
      have h1 : (p - N *ᵥ Φ p) i - center i = -((N *ᵥ (Φ p - M *ᵥ (p - center))) i) := by
        have := congrFun (hid p) i
        simpa only [Pi.sub_apply, Pi.neg_apply] using this
      rw [h1, abs_neg]
      refine (abs_mulVec_apply_le N _ i).trans ((Finset.sum_le_sum ?_).trans (hincl i))
      intro j _
      exact mul_le_mul_of_nonneg_left (by simpa only [Pi.sub_apply] using hdev p hp j) (abs_nonneg _)
    constructor
    · intro i
      have := (abs_le.mp (hb i)).1
      simp only [Pi.sub_apply] at this ⊢
      linarith
    · intro i
      have := (abs_le.mp (hb i)).2
      simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
      linarith
  obtain ⟨p, hp, hfix⟩ := exists_fixedPoint_box _ _ hab _ hf hmap
  refine ⟨p, hp, ?_⟩
  have h0 : N *ᵥ Φ p = 0 := by
    have : p - N *ᵥ Φ p = p - 0 := by simpa using hfix
    exact sub_right_injective this
  calc Φ p = (M * N) *ᵥ Φ p := by rw [hMN, Matrix.one_mulVec]
    _ = M *ᵥ (N *ᵥ Φ p) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h0, Matrix.mulVec_zero]

end Breakdown
