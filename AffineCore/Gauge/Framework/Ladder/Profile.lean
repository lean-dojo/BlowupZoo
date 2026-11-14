/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public import AffineCore.Gauge.Framework.Ladder.Basic

/-!
# Ramp profiles as ladder members

A rescaled profile `t ↦ φ(Γ (t - t0))` with bounded derivatives is a ladder member with the
single-entry ladder `(1, Γ)` (`LadderMem.profile`): its `k`-th derivative is `Γ^k φ^(k)`. The ramps
that switch the layers on have this form.
-/

public section

open Set
open scoped ContDiff

noncomputable section

namespace AffineCore

open LadderAux

/-- Derivatives of a rescaled profile: `(φ(Γ (· - t0)))^(k) = Γ^k φ^(k)(Γ (t - t0))`. -/
theorem iteratedDeriv_profile (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (gam t0 : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s ↦ phi (gam * (s - t0))) t =
      gam ^ k * iteratedDeriv k phi (gam * (t - t0)) := by
  have h1 := iteratedDeriv_comp_sub_const (n := k) (f := fun u ↦ phi (gam * u)) (s := t0)
  have h2 :=
    iteratedDeriv_comp_const_mul (n := k)
        (hphi.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)) gam
  rw [show (fun s ↦ phi (gam * (s - t0))) = fun s ↦ (fun u ↦ phi (gam * u)) (s - t0) from rfl, h1]
  change iteratedDeriv k (fun u ↦ phi (gam * u)) (t - t0) = _
  rw [h2]

namespace LadderMem

/-- A rescaled smooth profile with `|φ^(k)| ≤ M_k ≤ C_k` is a member with size `M_0` and the ladder
`(1, Γ)`. -/
theorem profile (C : CSeq) (n : ℕ) {a b : ℝ} (hab : a < b) (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (M : ℕ → ℝ) (hM : ∀ k ≤ n, ∀ x, |iteratedDeriv k phi x| ≤ M k)
    (hMC : ∀ k, 1 ≤ k → k ≤ n → M k ≤ C k)
    {gam : ℝ} (hgam : 0 < gam) (t0 : ℝ) :
    LadderMem C n a b (fun s ↦ phi (gam * (s - t0))) (M 0) (Ladder.single 1 gam) where
  lt := hab
  smooth := ((hphi.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const))))).contDiffOn
  wf := Ladder.WF_single zero_le_one hgam
  size := fun t _ ↦ by
    rw [Real.norm_eq_abs]
    have := hM 0 (Nat.zero_le n) (gam * (t - t0))
    rwa [iteratedDeriv_zero] at this
  deriv_le := by
    intro k hk hkn t ht
    have hsm : ContDiff ℝ ∞ (fun s ↦ phi (gam * (s - t0))) :=
      hphi.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hsm.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)) ht,
        iteratedDeriv_profile phi hphi gam t0 k t,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hgam, Ladder.L_single, one_mul]
    calc gam ^ k * |iteratedDeriv k phi (gam * (t - t0))| ≤ gam ^ k * M k :=
          mul_le_mul_of_nonneg_left (hM k hkn _) (pow_nonneg hgam.le k)
      _ ≤ gam ^ k * C k := mul_le_mul_of_nonneg_left (hMC k hk hkn) (pow_nonneg hgam.le k)
      _ = C k * gam ^ k := mul_comm _ _

end LadderMem

end AffineCore

end
