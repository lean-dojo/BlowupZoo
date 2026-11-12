/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.CascadeExponents
public import AffineCore.Cascade.Framework.Coefficients

/-!
# The size of the mean row

The mean row of the vorticity force carries the scale `Ystar² piL ℓ⁻² σ⁻²` and, at order `k`, `k`
factors `piL²`. `casc_iii_mean_omega_scale_le` bounds this by `Ybr² N^(-31/20)`, using
`Ystar ≤ Ybr N^(-7/8)` and `120 k ≤ Q`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace AffineCore.Construction.Cascade.CascIIIMeanRowsAux

open AffineCore.CascadeClasses

/-- `(piL²)^k Ystar² piL ℓ⁻² σ⁻² ≤ Ybr² N^(-31/20)` when `Ystar ≤ Ybr N^(-7/8)`, `Ybr ≥ 1` and
`120 k ≤ Q`. -/
theorem casc_iii_mean_omega_scale_le (S : Scales) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    (hY : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) (k : ℕ) (hk : (k : ℝ) * 120 ≤ S.Q) :
    (S.piL ^ 2) ^ k * (S.Ystar ^ 2 * S.piL * S.ell⁻¹ ^ 2 * S.sigma⁻¹ ^ 2)
      ≤ Ybr ^ 2 * S.N ^ (-(31 : ℝ) / 20) := by
  have hN := S.N_pos; have hP := S.piL_pos; have hP1 := S.one_le_piL
  have hb := S.mean_omega_bracket hYbr hY
  have hrow := S.row_omega_le k hk
  calc (S.piL ^ 2) ^ k * (S.Ystar ^ 2 * S.piL * S.ell⁻¹ ^ 2 * S.sigma⁻¹ ^ 2)
      ≤ (S.piL ^ 2) ^ k * (Ybr ^ 2 * S.piL ^ 3 * S.N ^ (-(7 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Ybr ^ 2 * (S.piL ^ (2 * k + 3) * S.N ^ (-(7 : ℝ) / 4)) := by rw [← pow_mul]; ring
    _ ≤ Ybr ^ 2 * (S.piL ^ (3 * k + 3) * S.N ^ (-(7 : ℝ) / 4)) := by
        have hpow : S.piL ^ (2 * k + 3) ≤ S.piL ^ (3 * k + 3) :=
          pow_le_pow_right₀ hP1 (by omega)
        gcongr
    _ ≤ Ybr ^ 2 * S.N ^ (-(31 : ℝ) / 20) := mul_le_mul_of_nonneg_left hrow (by positivity)

end AffineCore.Construction.Cascade.CascIIIMeanRowsAux
