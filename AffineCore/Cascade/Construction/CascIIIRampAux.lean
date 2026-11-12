/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.CascadeExponents
public import AffineCore.Cascade.Framework.ClassesOps
import AffineCore.Cascade.Framework.Coefficients
import CAS.CEGA

/-!
# The ramp rows in the class `YMem`

The ramp sources of a layer are `w'(t) · amp(t) · P(s) · g(a)`, where the ramp derivative `w'` lives
on the ramp window and the amplitude is small there. `casc_iii_ramp_coeff` and `casc_iii_ramp_mem`
put them in the time class and in `YMem` with weight 1. The amplitudes `N^(-k_m-6)` and `N^(-k_m-5)`
of the ramp rows of temperature and vorticity, after `k` derivatives of cost `N piL²`, are at most
`N^(-29/5)` and `N^(-24/5)` (`casc_iii_ramp_theta_scale_le`, `casc_iii_ramp_omega_scale_le`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.CascIIIRampAux

open AffineCore.CascadeClasses PDE

/-- The product `w' · amp` lies in the time class with amplitude `2^k (Aw piL) Aamp`, when `w'` has
derivatives at most `Aw piL piL^j` and vanishes off the ramp window, where `amp` has derivatives at
most `Aamp piL^j`. -/
private theorem casc_iii_ramp_coeff (S : Scales) {k : ℕ} {wdot amp : ℝ → ℝ} (R : Set ℝ)
    {Aw Aamp : ℝ} (hAw : 0 ≤ Aw) (hAamp : 0 ≤ Aamp) (hws : ContDiffOn ℝ ∞ wdot S.toFrame.cdom)
    (has : ContDiffOn ℝ ∞ amp S.toFrame.cdom)
    (hwb : ∀ j ≤ k, ∀ t ∈ S.toFrame.I, |iteratedDeriv j wdot t| ≤ Aw * S.piL * S.piL ^ j)
    (hwz : ∀ j ≤ k, ∀ t ∈ S.toFrame.I, t ∉ R → iteratedDeriv j wdot t = 0)
    (hab : ∀ j ≤ k, ∀ t ∈ S.toFrame.I, t ∈ R → |iteratedDeriv j amp t| ≤ Aamp * S.piL ^ j) :
    TMem S.toFrame (fun _ ↦ 1) (2 ^ k * (Aw * S.piL) * Aamp) k (wdot * amp) :=
  TMem.mul_of_vanishing hws has R (mul_nonneg hAw S.piL_pos.le) hAamp (fun _ _ ↦ zero_le_one)
    hwb hwz (fun j hj t ht htR ↦ by simpa using hab j hj t ht htR)

/-- The ramp source `w'(t) amp(t) P(s) g(a)` lies in `YMem` with weight 1, under the bounds of
`casc_iii_ramp_coeff` and bounds on the periodic profile `P` and the bump `g`. -/
theorem casc_iii_ramp_mem (S : Scales) {k : ℕ} {wdot amp P : ℝ → ℝ} {g : R2 → ℝ} (R : Set ℝ)
    {Aw Aamp AP Ag : ℝ} (hAw : 0 ≤ Aw) (hAamp : 0 ≤ Aamp) (hAP : 0 ≤ AP)
    (hws : ContDiffOn ℝ ∞ wdot S.toFrame.cdom) (hw0 : ∀ t, t ≤ S.tin → wdot t = 0)
    (has : ContDiffOn ℝ ∞ amp S.toFrame.cdom)
    (hwb : ∀ j ≤ k, ∀ t ∈ S.toFrame.I, |iteratedDeriv j wdot t| ≤ Aw * S.piL * S.piL ^ j)
    (hwz : ∀ j ≤ k, ∀ t ∈ S.toFrame.I, t ∉ R → iteratedDeriv j wdot t = 0)
    (hab : ∀ j ≤ k, ∀ t ∈ S.toFrame.I, t ∈ R → |iteratedDeriv j amp t| ≤ Aamp * S.piL ^ j)
    (hP : ContDiff ℝ ∞ P) (hPper : Function.Periodic P (2 * π))
    (hPb : ∀ i ≤ k, ∀ s : ℝ, |iteratedDeriv i P s| ≤ AP)
    (hg : ContDiff ℝ ∞ g) (hgs : ∀ a : R2, S.ell < ‖a‖ → g a = 0)
    (hgb : ∀ u : List (Fin 2), u.length ≤ k → ∀ a : R2, ‖a‖ ≤ S.ell →
      |iteratedPartialDeriv u g a| ≤ Ag * S.ell⁻¹ ^ u.length) :
    YMem S.toFrame (fun _ ↦ 1) (2 ^ k * (Aw * S.piL) * Aamp * AP * Ag) k
      (fun x ↦ wdot x.1 * amp x.1 * P x.2.1 * g x.2.2) := by
  have hc := casc_iii_ramp_coeff S R hAw hAamp hws has hwb hwz hab
  have hc0 : ∀ t, t ≤ S.tin → (wdot * amp) t = 0 := fun t ht ↦ by cas
  have hP0 := S.piL_pos
  have hAt : 0 ≤ 2 ^ k * (Aw * S.piL) * Aamp := by positivity
  have h := YMem.sepProd hc hc0 hP hPper hPb hg hgs hgb (fun _ _ ↦ zero_le_one) hAt hAP
  have hfun : (fun x : P3 ↦ wdot x.1 * amp x.1 * P x.2.1 * g x.2.2)
      = fun x ↦ (wdot * amp) x.1 * P x.2.1 * g x.2.2 := by rfl
  rw [hfun]
  exact h

/-- `(N piL²)^k N^(-km-6) piL ≤ N^(-29/5)` for `k ≤ km` and `120 km ≤ Q`. -/
theorem casc_iii_ramp_theta_scale_le (S : Scales) (k km : ℕ) (hk : k ≤ km)
    (hkm : (km : ℝ) * 120 ≤ S.Q) :
    (S.N * S.piL ^ 2) ^ k * (S.N ^ (-(km : ℝ) - 6) * S.piL) ≤ S.N ^ (-(29 : ℝ) / 5) := by
  have hN := S.N_pos; have hP := S.piL_pos; have hP1 := S.one_le_piL
  refine le_trans ?_ (S.ramp_theta_le k km hk hkm)
  have e1 : (S.N * S.piL ^ 2) ^ k * (S.N ^ (-(km : ℝ) - 6) * S.piL)
      = S.piL ^ (2 * k + 1) * (S.N ^ (k : ℝ) * S.N ^ (-(km : ℝ) - 6)) := by cas
  have e2 : S.N ^ (k : ℝ) * S.N ^ (-(km : ℝ) - 6) = S.N ^ ((k : ℝ) - km - 6) := by
    rw [← Real.rpow_add hN]; ring_nf
  rw [e1, e2]
  have hpow : S.piL ^ (2 * k + 1) ≤ S.piL ^ (3 * k + 1) := pow_le_pow_right₀ hP1 (by omega)
  exact mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hN _).le

/-- `(N piL²)^k N^(-km-5) piL ≤ N^(-24/5)` for `k ≤ km` and `120 km ≤ Q`. -/
theorem casc_iii_ramp_omega_scale_le (S : Scales) (k km : ℕ) (hk : k ≤ km)
    (hkm : (km : ℝ) * 120 ≤ S.Q) :
    (S.N * S.piL ^ 2) ^ k * (S.N ^ (-(km : ℝ) - 5) * S.piL) ≤ S.N ^ (-(24 : ℝ) / 5) := by
  have hN := S.N_pos; have hP := S.piL_pos; have hP1 := S.one_le_piL
  refine le_trans ?_ (S.ramp_omega_le k km hk hkm)
  have e1 : (S.N * S.piL ^ 2) ^ k * (S.N ^ (-(km : ℝ) - 5) * S.piL)
      = S.piL ^ (2 * k + 1) * (S.N ^ (k : ℝ) * S.N ^ (-(km : ℝ) - 5)) := by cas
  have e2 : S.N ^ (k : ℝ) * S.N ^ (-(km : ℝ) - 5) = S.N ^ ((k : ℝ) - km - 5) := by
    rw [← Real.rpow_add hN]; ring_nf
  rw [e1, e2]
  have hpow : S.piL ^ (2 * k + 1) ≤ S.piL ^ (3 * k + 1) := pow_le_pow_right₀ hP1 (by omega)
  exact mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hN _).le

end AffineCore.Construction.Cascade.CascIIIRampAux
