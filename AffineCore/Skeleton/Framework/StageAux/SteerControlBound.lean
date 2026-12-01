/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# A bound on the speed of the steering curve

`abs_Zdot_le` bounds the derivative of the prescribed steering curve by the sizes of the derivatives
of the two profiles.
-/

public section

namespace AffineCore.Skeleton.StageAux.SteerControlBound

open Set

/-- If `|eta'| ≤ H1p` and `|eta2'| ≤ H2p` everywhere, with nonnegative rates, kick and `chi1`, then
`|Zdot| ≤ |z1| H1p Γ + lam chi1 H2p Λ Γ`. -/
theorem abs_Zdot_le {pr : SteerProfiles} (hpr : Regularity.ProfileFacts pr) {H1p H2p : ℝ}
    (hη' : ∀ s : ℝ, |deriv pr.eta s| ≤ H1p) (hη2' : ∀ s : ℝ, |deriv pr.eta2 s| ≤ H2p)
    (c : StageClock) (F : StageFrozen) (hΓ : 0 ≤ c.Gam) (hΛ : 0 ≤ c.Lam) (hlam : 0 ≤ F.lam)
    (hχ1 : 0 ≤ F.chi1) (t : ℝ) :
    |StageField.Zdot pr c F t| ≤
      |F.z1| * H1p * c.Gam + F.lam * F.chi1 * H2p * (c.Lam * c.Gam) := by
  rw [Regularity.Zdot_eq hpr c F t]
  have h1 : |F.z1 * (deriv pr.eta (c.Gam * (t - F.t1)) * c.Gam)| ≤ |F.z1| * H1p * c.Gam := by
    rw [abs_mul, abs_mul, abs_of_nonneg hΓ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hη' _) hΓ) (abs_nonneg _)
  have h2 : |F.lam * F.chi1 * (deriv pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1)) *
      (c.Lam * c.Gam))| ≤ F.lam * F.chi1 * H2p * (c.Lam * c.Gam) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hlam, abs_of_nonneg hχ1,
      abs_of_nonneg (mul_nonneg hΛ hΓ), mul_assoc (F.lam * F.chi1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hη2' _) (mul_nonneg hΛ hΓ))
      (mul_nonneg hlam hχ1)
  calc |-(F.z1 * (deriv pr.eta (c.Gam * (t - F.t1)) * c.Gam)) -
        F.lam * F.chi1 * (deriv pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1)) * (c.Lam * c.Gam))|
      ≤ |-(F.z1 * (deriv pr.eta (c.Gam * (t - F.t1)) * c.Gam))| +
        |F.lam * F.chi1 * (deriv pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1)) * (c.Lam * c.Gam))| :=
        abs_sub _ _
    _ ≤ _ := by rw [abs_neg]; exact add_le_add h1 h2

end AffineCore.Skeleton.StageAux.SteerControlBound
