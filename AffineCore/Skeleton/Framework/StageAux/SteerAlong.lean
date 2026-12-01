/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.RecoverS
import AffineCore.Skeleton.Framework.StageAux.Angles
public import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
public import AffineCore.Skeleton.Framework.StageAux.Stage1SteerMass
import CAS.CEGA

/-!
# The steer model along a trajectory

Derivative formulas along a solution of the stage field, written in angles: the log length `rho` and
the length `χ = ‖ζ‖` of the top covector, and the normalized vorticity `W = Omega_{m-1} / σ` of the
previous layer. `hasDerivAt_chi_M1` and `hasDerivAt_W_M2` put `χ'` and `W'` in the form of the model
equations M1 and M2 of the steer, with time measured in units of the growth rate `Γ = σ κ₀`. The
tilt angles `tiltTop`, `tiltPrev`, their gap `relTiltTop` and the old-layer stretch `oldE2` name the
pieces.

During the steer the blend weight is zero, so the control is the feedback minus `Zdot / ζ_2`
(`control_eq_on_steer`) and the horizontal component of the top covector follows the prescribed
curve `Zsteer` (`zeta1_eq_Zsteer`). `dipPrim` is the primitive of the dip profile. The main result
`steer_chiW_along` feeds bounds on the coefficients into the comparison argument of `RecoverS` and
keeps `χ` and `W` in their windows along the whole steer.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerAlong

open AffineCore.Skeleton.StageAux.RecoverS

/-- Along a solution on which `ζ_i ≠ 0`, the length `‖ζ_i‖` is continuous on `[a, b]`. -/
private theorem continuousOn_chi {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hζ : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0) :
    ContinuousOn (fun s ↦ ‖Readings.zeta P (x s) i‖) (Icc a b) :=
  Along.continuousOn_norm_zeta hx i
    (fun s hs ↦ Readings.det_ne_zero_of_zeta_ne_zero P (x s) i (hζ s hs))

/-- Along a solution, `Omega_j / σ` is continuous on `[a, b]`. -/
private theorem continuousOn_Wsh {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (j : Fin m) (σ : ℝ) :
    ContinuousOn (fun s ↦ (x s).Omega j / σ) (Icc a b) :=
  (Along.continuousOn_Omega hx j).div_const σ

/-- Along a solution on which `Theta_i < 0`, `log Pamp_i` is continuous on `[a, b]`. -/
theorem continuousOn_logPamp_state {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hΘneg : ∀ s ∈ Icc a b, (x s).Theta i < 0) :
    ContinuousOn (fun s ↦ Real.log (Readings.Pamp (x s) i)) (Icc a b) :=
  (Along.continuousOn_Pamp hx i).log (fun s hs ↦ by
    change -((x s).Theta i) ≠ 0
    linarith [hΘneg s hs])

/-- `⟨unitAt a, unitAt b⟩ = cos(b - a)`. -/
theorem inner_unitAt_unitAt (a b : ℝ) :
    inner ℝ (Mat2.unitAt a) (Mat2.unitAt b) = Real.cos (b - a) := by
  rw [inner_coord, (Mat2.unitAt_coord a).1, (Mat2.unitAt_coord a).2, (Mat2.unitAt_coord b).1,
    (Mat2.unitAt_coord b).2, Real.cos_sub]
  ring

/-- `⟨(unitAt a)^⊥, unitAt b⟩ = -sin(b - a)`. -/
theorem inner_perp_unitAt_unitAt (a b : ℝ) :
    inner ℝ (Mat2.perp (Mat2.unitAt a)) (Mat2.unitAt b) = -Real.sin (b - a) := by
  rw [inner_coord, (Mat2.perp_coord _).1, (Mat2.perp_coord _).2, (Mat2.unitAt_coord a).1,
    (Mat2.unitAt_coord a).2, (Mat2.unitAt_coord b).1, (Mat2.unitAt_coord b).2, Real.sin_sub]
  ring

/-- When the covectors of layer `i` and of every layer below have positive vertical component, the
log length `rho_i` has derivative `Σ_{k < i} ramp_k Omega_k sin(gap_k) cos(gap_k)`, where `gap_k` is
the tilt angle of `ζ_i` minus that of `ζ_k`. -/
private theorem hasDerivAt_rho_angle {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hζ2 : ∀ k : Fin m, k ≤ i → 0 < Readings.zeta P (x t) k 1) :
    HasDerivAt (fun s ↦ Readings.rho P (x s) i)
      (∑ k : Fin m, if k < i then
        Readings.ramp eta P t k * (x t).Omega k *
          Real.sin (Real.arcsin (Readings.ehat P (x t) i 0) - Real.arcsin (Readings.ehat P
            (x t) k 0)) *
          Real.cos (Real.arcsin (Readings.ehat P (x t) i 0) - Real.arcsin (Readings.ehat P
            (x t) k 0))
        else 0) t := by
  have hζ : Readings.zeta P (x t) i ≠ 0 := fun h ↦ by
    have := hζ2 i le_rfl; rw [h] at this; exact lt_irrefl _ this
  refine (Along.hasDerivAt_rho_ehat hx ht i hζ).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  split_ifs with hk
  · set φi := Real.arcsin (Readings.ehat P (x t) i 0)
    set φk := Real.arcsin (Readings.ehat P (x t) k 0)
    have hi : Readings.ehat P (x t) i = Mat2.unitAt φi :=
      Angles.ehat_eq_unitAt_arcsin P (x t) i (hζ2 i le_rfl)
    have hk' : Readings.ehat P (x t) k = Mat2.unitAt φk :=
      Angles.ehat_eq_unitAt_arcsin P (x t) k (hζ2 k hk.le)
    rw [hi, hk', inner_unitAt_unitAt, inner_perp_unitAt_unitAt]
    ring
  · simp

/-- A sum over the layers below the top splits into the layers below the previous one and the
previous layer itself. -/
theorem sum_below_last_split {m : ℕ} (hm : 1 ≤ m) (f : Fin (m + 1) → ℝ) :
    (∑ k : Fin (m + 1), if k < Fin.last m then f k else 0) =
      (∑ k : Fin (m + 1), if k.val < m - 1 then f k else 0) + f ⟨m - 1, by omega⟩ := by
  have hsplit : ∀ k : Fin (m + 1), (if k < Fin.last m then f k else 0) =
      (if k.val < m - 1 then f k else 0) + (if k = ⟨m - 1, by omega⟩ then f k else 0) := by grind
  rw [Finset.sum_congr rfl (fun k _ ↦ hsplit k), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- The derivative of `rho` for the top layer, with the term of the previous layer split off from
the older layers. -/
private theorem hasDerivAt_rho_top_angle {m : ℕ} {eta : ℝ → ℝ} {P : Planting (m + 1)}
    {u : ℝ → StageState (m + 1) → ℝ} {U : Set (StageState (m + 1))} {a b : ℝ}
    {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ioo a b) (hζ2 : ∀ k : Fin (m + 1), 0 < Readings.zeta P (x t) k 1) :
    HasDerivAt (fun s ↦ Readings.rho P (x s) (Fin.last m))
      ((∑ k : Fin (m + 1), if k.val < m - 1 then
          Readings.ramp eta P t k * (x t).Omega k *
            Real.sin (Real.arcsin (Readings.ehat P (x t) (Fin.last m) 0) -
              Real.arcsin (Readings.ehat P (x t) k 0)) *
            Real.cos (Real.arcsin (Readings.ehat P (x t) (Fin.last m) 0) -
              Real.arcsin (Readings.ehat P (x t) k 0))
        else 0) +
        Readings.ramp eta P t ⟨m - 1, by omega⟩ * (x t).Omega ⟨m - 1, by omega⟩ *
          Real.sin (Real.arcsin (Readings.ehat P (x t) (Fin.last m) 0) -
            Real.arcsin (Readings.ehat P (x t) ⟨m - 1, by omega⟩ 0)) *
          Real.cos (Real.arcsin (Readings.ehat P (x t) (Fin.last m) 0) -
            Real.arcsin (Readings.ehat P (x t) ⟨m - 1, by omega⟩ 0))) t := by
  refine (hasDerivAt_rho_angle hx ht (Fin.last m) (fun k _ ↦ hζ2 k)).congr_deriv ?_
  exact sum_below_last_split hm _

/-- Along a solution, `Omega_j' = -Aamp_j sin(tilt_j)`, with `tilt_j` the tilt angle
`arcsin(ê_j)_0`. -/
private theorem hasDerivAt_Omega_angle {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (j : Fin m) :
    HasDerivAt (fun s ↦ (x s).Omega j)
      (-(Readings.Aamp P (x t) j * Real.sin (Real.arcsin (Readings.ehat P (x t) j 0)))) t := by
  refine (Along.hasDerivAt_Omega hx ht j).congr_deriv ?_
  have hb := abs_le.1 (Angles.abs_ehat_one_le_one P (x t) j)
  rw [Real.sin_arcsin hb.1 hb.2]
  unfold Readings.bcoef Readings.Aamp Readings.Pamp
  rw [Angles.zeta_one_eq_norm_mul_ehat_one P (x t) j]
  ring

/-- If the control at `t` is `feedbackIdx - zdot / (ζ_i)_1`, then the horizontal component `(ζ_i)_0`
has derivative `zdot` at `t`. -/
private theorem hasDerivAt_zeta1_of_steerControl {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hζ2 : Readings.zeta P (x t) i 1 ≠ 0) {zdot : ℝ}
    (hu : u t (x t) = Readings.feedbackIdx eta P t (x t) i - zdot / Readings.zeta P (x t) i 1) :
    HasDerivAt (fun s ↦ Readings.zeta P (x s) i 0) zdot t := by
  refine (Along.hasDerivAt_zeta1_eq hx ht i hζ2).congr_deriv ?_
  rw [hu]
  field_simp
  ring

/-- The tilt angle `arcsin(ê_top)_0` of the top covector. -/
@[expose] def tiltTop {m : ℕ} (P : Planting (m + 1)) (y : StageState (m + 1)) : ℝ :=
  Real.arcsin (Readings.ehat P y (Fin.last m) 0)

/-- The tilt angle of the covector of the previous layer. -/
@[expose] def tiltPrev {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1)) (y : StageState (m + 1)) : ℝ :=
  Real.arcsin (Readings.ehat P y ⟨m - 1, by omega⟩ 0)

/-- The tilt gap between the top layer and the previous one. -/
@[expose] def relTiltTop {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1)) (y : StageState (m + 1)) : ℝ :=
  tiltTop P y - tiltPrev hm P y

/-- The stretch of the top covector by the older layers:
`Σ_{k < m-1} ramp_k Omega_k sin(gap_k) cos(gap_k)`. -/
@[expose]
def oldE2 {m : ℕ} (eta : ℝ → ℝ) (P : Planting (m + 1)) (t : ℝ) (y : StageState (m + 1)) : ℝ :=
  ∑ k : Fin (m + 1), if k.val < m - 1 then
    Readings.ramp eta P t k * y.Omega k *
      Real.sin (tiltTop P y - Real.arcsin (Readings.ehat P y k 0)) *
      Real.cos (tiltTop P y - Real.arcsin (Readings.ehat P y k 0))
    else 0

/-- With all vertical components positive,
`χ' = χ oldE2 + ramp_{m-1} (χ sin(gap)) cos(gap) Omega_{m-1}` for the top length `χ` and the gap
`relTiltTop`. -/
private theorem hasDerivAt_chi_top_angle {m : ℕ} {eta : ℝ → ℝ} {P : Planting (m + 1)}
    {u : ℝ → StageState (m + 1) → ℝ} {U : Set (StageState (m + 1))} {a b : ℝ}
    {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ioo a b) (hζ2 : ∀ k : Fin (m + 1), 0 < Readings.zeta P (x t) k 1) :
    HasDerivAt (fun s ↦ ‖Readings.zeta P (x s) (Fin.last m)‖)
      (‖Readings.zeta P (x t) (Fin.last m)‖ * oldE2 eta P t (x t) +
        Readings.ramp eta P t ⟨m - 1, by omega⟩ *
          (‖Readings.zeta P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm P (x t))) *
          Real.cos (relTiltTop hm P (x t)) * (x t).Omega ⟨m - 1, by omega⟩) t := by
  have hζ : Readings.zeta P (x t) (Fin.last m) ≠ 0 := fun h ↦ by
    have := hζ2 (Fin.last m); rw [h] at this; exact lt_irrefl _ this
  have h1 := Along.hasDerivAt_norm_zeta hx ht (Fin.last m) hζ
  have h2 := Along.hasDerivAt_rho hx ht (Fin.last m) hζ
  have h3 := hasDerivAt_rho_top_angle hx hm ht hζ2
  have heq := h2.unique h3
  refine h1.congr_deriv ?_
  have hn : ‖Readings.zeta P (x t) (Fin.last m)‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  have key : -(inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) ((Fin.last m).val + 1)
      (Readings.zeta P (x t) (Fin.last m))) (Readings.zeta P (x t) (Fin.last m))) /
      ‖Readings.zeta P (x t) (Fin.last m)‖ =
      ‖Readings.zeta P (x t) (Fin.last m)‖ *
        (-(inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) ((Fin.last m).val + 1)
          (Readings.zeta P (x t) (Fin.last m))) (Readings.zeta P (x t) (Fin.last m))) /
          ‖Readings.zeta P (x t) (Fin.last m)‖ ^ 2) := by grind
  rw [key, heq]
  unfold oldE2 relTiltTop tiltTop tiltPrev
  ring

/-- The model equation M1 for the top length: with `Γ = σ κ₀`, `χ' = Γ (c₁ W + χ oldE2 / Γ)` where
`c₁ = ramp_{m-1} χ sin(gap) cos(gap) / κ₀` and `W = Omega_{m-1} / σ`. -/
private theorem hasDerivAt_chi_M1 {m : ℕ} {eta : ℝ → ℝ} {P : Planting (m + 1)}
    {u : ℝ → StageState (m + 1) → ℝ} {U : Set (StageState (m + 1))} {a b : ℝ}
    {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ioo a b) (hζ2 : ∀ k : Fin (m + 1), 0 < Readings.zeta P (x t) k 1)
    {σ κ₀ Γ : ℝ} (hσ : σ ≠ 0) (hκ₀ : κ₀ ≠ 0) (hΓ : Γ = σ * κ₀) :
    HasDerivAt (fun s ↦ ‖Readings.zeta P (x s) (Fin.last m)‖)
      (Γ * (Readings.ramp eta P t ⟨m - 1, by omega⟩ *
          (‖Readings.zeta P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm P (x t))) *
          Real.cos (relTiltTop hm P (x t)) / κ₀ * ((x t).Omega ⟨m - 1, by omega⟩ / σ) +
        ‖Readings.zeta P (x t) (Fin.last m)‖ * oldE2 eta P t (x t) / Γ)) t := by
  refine (hasDerivAt_chi_top_angle hx hm ht hζ2).congr_deriv ?_
  rw [hΓ]
  have : σ * κ₀ ≠ 0 := mul_ne_zero hσ hκ₀
  field_simp
  ring

/-- `sin(tiltTop) = (ζ_top)_0 / ‖ζ_top‖`. -/
theorem sin_tiltTop_eq {m : ℕ} (P : Planting (m + 1)) (y : StageState (m + 1))
    (hζ : Readings.zeta P y (Fin.last m) ≠ 0) :
    Real.sin (tiltTop P y) =
      Readings.zeta P y (Fin.last m) 0 / ‖Readings.zeta P y (Fin.last m)‖ := by
  unfold tiltTop
  have hb := abs_le.1 (Angles.abs_ehat_one_le_one P y (Fin.last m))
  rw [Real.sin_arcsin hb.1 hb.2, Angles.zeta_one_eq_norm_mul_ehat_one P y (Fin.last m)]
  field_simp [norm_ne_zero_iff.2 hζ]

/-- The derivative `W' = -Aamp_{m-1} sin(tiltPrev) / σ` of `W = Omega_{m-1} / σ`, with
`-sin(tiltPrev)` written as `(χ sin(gap) - (ζ_top)_0) / χ` plus a remainder of second order in the
angles. -/
private theorem hasDerivAt_W_split {m : ℕ} {eta : ℝ → ℝ} {P : Planting (m + 1)}
    {u : ℝ → StageState (m + 1) → ℝ} {U : Set (StageState (m + 1))} {a b : ℝ}
    {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ioo a b) (hζ : Readings.zeta P (x t) (Fin.last m) ≠ 0) (σ : ℝ) :
    HasDerivAt (fun s ↦ (x s).Omega ⟨m - 1, by omega⟩ / σ)
      (Readings.Aamp P (x t) ⟨m - 1, by omega⟩ *
        ((‖Readings.zeta P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm P (x t)) -
            Readings.zeta P (x t) (Fin.last m) 0) / ‖Readings.zeta P (x t) (Fin.last m)‖ +
          (Readings.zeta P (x t) (Fin.last m) 0 * (1 - Real.cos (relTiltTop hm P (x t))) -
            ‖Readings.zeta P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm P (x t)) *
              (1 - Real.cos (tiltTop P (x t)))) / ‖Readings.zeta P (x t) (Fin.last m)‖) / σ) t := by
  have h := (hasDerivAt_Omega_angle hx ht ⟨m - 1, by omega⟩).div_const σ
  refine h.congr_deriv ?_
  have hχ : ‖Readings.zeta P (x t) (Fin.last m)‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  have hφ : Real.sin (tiltTop P (x t)) =
      Readings.zeta P (x t) (Fin.last m) 0 / ‖Readings.zeta P (x t) (Fin.last m)‖ :=
    sin_tiltTop_eq P (x t) hζ
  have hϑ : Real.sin (relTiltTop hm P (x t)) =
      ‖Readings.zeta P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm P (x t)) /
        ‖Readings.zeta P (x t) (Fin.last m)‖ := by field_simp
  have hprev : Real.arcsin (Readings.ehat P (x t) ⟨m - 1, by omega⟩ 0) =
      -(relTiltTop hm P (x t) - tiltTop P (x t)) := by cas
  rw [hprev, Real.sin_neg, RecoverS.sin_sub_of_readings hχ hφ hϑ, RecoverS.angle_remainder_split]
  ring

/-- The model equation M2 for `W`: with `Γ = σ κ₀` and `κ = χ sin(gap) ≠ 0`, `W'` is `Γ` times
`(1 + epsA) (κ / κ₀)` times `(κ - (ζ_top)_0) / (κ χ)` plus the remainder of `hasDerivAt_W_split`. -/
private theorem hasDerivAt_W_M2 {m : ℕ} {eta : ℝ → ℝ} {P : Planting (m + 1)}
    {u : ℝ → StageState (m + 1) → ℝ} {U : Set (StageState (m + 1))} {a b : ℝ}
    {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ioo a b)
    {σ κ₀ Γ : ℝ} (hσ : σ ≠ 0) (hκ₀ : κ₀ ≠ 0) (hΓ : Γ = σ * κ₀)
    (hκ : ‖Readings.zeta P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm P (x t)) ≠ 0) :
    HasDerivAt (fun s ↦ (x s).Omega ⟨m - 1, by omega⟩ / σ)
      (Γ * ((1 + (Readings.Aamp P (x t) ⟨m - 1, by omega⟩ / σ ^ 2 - 1)) *
          (‖Readings.zeta P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm P (x t))) / κ₀ *
          ((‖Readings.zeta P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm P (x t)) -
              Readings.zeta P (x t) (Fin.last m) 0) /
            (‖Readings.zeta P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm P (x t)))) /
          ‖Readings.zeta P (x t) (Fin.last m)‖ +
        (1 + (Readings.Aamp P (x t) ⟨m - 1, by omega⟩ / σ ^ 2 - 1)) *
          ((Readings.zeta P (x t) (Fin.last m) 0 * (1 - Real.cos (relTiltTop hm P (x t))) -
              ‖Readings.zeta P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm P (x t)) *
                (1 - Real.cos (tiltTop P (x t)))) /
            ‖Readings.zeta P (x t) (Fin.last m)‖) / κ₀)) t := by
  have hζ : Readings.zeta P (x t) (Fin.last m) ≠ 0 := by aesop
  refine (hasDerivAt_W_split hx hm ht hζ σ).congr_deriv ?_
  have hA : Readings.Aamp P (x t) ⟨m - 1, by omega⟩ =
      (1 + (Readings.Aamp P (x t) ⟨m - 1, by omega⟩ / σ ^ 2 - 1)) * σ ^ 2 := by grind
  have hΓ0 : Γ ≠ 0 := by rw [hΓ]; exact mul_ne_zero hσ hκ₀
  have key := RecoverS.M2_coefficients (Z := Readings.zeta P (x t) (Fin.last m) 0)
    (χ := ‖Readings.zeta P (x t) (Fin.last m)‖)
    (R := (Readings.zeta P (x t) (Fin.last m) 0 * (1 - Real.cos (relTiltTop hm P (x t))) -
      ‖Readings.zeta P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm P (x t)) *
        (1 - Real.cos (tiltTop P (x t)))) / ‖Readings.zeta P (x t) (Fin.last m)‖)
    hσ hκ₀ hκ hΓ hA
  rw [← key]
  field_simp

/-- When the blend weight `omega1` is zero, the stage control is the feedback of the top layer minus
`Zdot / (ζ_top)_1`. -/
private theorem control_eq_on_steer {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {c : StageClock}
    {F : StageFrozen} {t : ℝ} (hω : StageField.omega1 pr c F t = 0) (y : StageState (m + 1)) :
    StageField.control pr P c F t y =
      Readings.feedbackIdx pr.eta P t y (Fin.last m) -
        StageField.Zdot pr c F t / Readings.zeta P y (Fin.last m) 1 := by
  unfold StageField.control StageField.topZeta2 Readings.feedback
  rw [hω, dite_eq_left ⟨Nat.succ_pos m, le_rfl⟩, dite_eq_left (Nat.succ_pos m), zero_mul, add_zero]
  have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  rw [hlast]

/-- For regular profiles the steering curve `Zsteer` has derivative `Zdot`. -/
private theorem hasDerivAt_Zsteer_design {pr : SteerProfiles} (hpr : Regularity.ProfileFacts pr)
    (c : StageClock)
    (F : StageFrozen) (t : ℝ) :
    HasDerivAt (StageField.Zsteer pr c F) (StageField.Zdot pr c F t) t :=
  (((Regularity.contDiff_Zsteer pr c F hpr.eta_smooth hpr.eta2_smooth).differentiable
    (by simp)).differentiableAt).hasDerivAt

/-- During the steer the horizontal component of the top covector follows the steering curve. For a
solution of `fieldAt l` from the pre-steer state at `t1`, with blend weight zero on `(t1, c)`,
`(ζ_top)_0 = Zsteer` on `[t1, c]`. -/
theorem zeta1_eq_Zsteer {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : Protocol.StageSetup m} (hpr : Regularity.ProfileFacts pr) (hΓ : 0 ≤ S.inp.Gam)
    (hΛ : 0 ≤ S.inp.Lam) (hz2 : 0 ≤ th.z2Lo) {l c : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c x)
    (h0 : x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th))
    (hω : ∀ t ∈ Ioo (S.t1 pr th) c, StageField.omega1 pr S.clock (S.frozenAt pr th l) t = 0) :
    ∀ t ∈ Icc (S.t1 pr th) c,
      Readings.zeta S.P (x t) (Fin.last m) 0 =
        StageField.Zsteer pr S.clock (S.frozenAt pr th l) t := by
  have hx' : ODE.SolvesOn (StageField.fieldWith pr.eta S.P
      (StageField.control pr S.P S.clock (S.frozenAt pr th l))) (S.U th) (S.t1 pr th) c x := hx
  have hcont : ContinuousOn (fun s ↦ Readings.zeta S.P (x s) (Fin.last m) 0 -
      StageField.Zsteer pr S.clock (S.frozenAt pr th l) s) (Icc (S.t1 pr th) c) := by
    have hdet : ∀ s ∈ Icc (S.t1 pr th) c, Mat2.det ((x s).M (Fin.last m)) ≠ 0 := fun s hs ↦
      Readings.det_ne_zero_of_zeta_ne_zero S.P (x s) (Fin.last m)
        (fun h ↦ by
          have := (hx.mem s hs (Fin.last m)).2.2 (by simp)
          rw [h] at this
          exact absurd (hz2.trans_lt this) (by simp))
    have hζc := Along.continuousOn_zeta hx' (Fin.last m) hdet
    refine ContinuousOn.sub ?_ ?_
    · exact ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn hζc
    · exact (Regularity.contDiff_Zsteer pr S.clock _ hpr.eta_smooth
        hpr.eta2_smooth).continuous.continuousOn
  have hderiv : ∀ t ∈ Ioo (S.t1 pr th) c, HasDerivAt (fun s ↦
      Readings.zeta S.P (x s) (Fin.last m) 0 - StageField.Zsteer pr S.clock (S.frozenAt pr th l) s)
      0 t := by
    intro t ht
    have hU := hx.mem t (Ioo_subset_Icc_self ht) (Fin.last m)
    have hζ2 : Readings.zeta S.P (x t) (Fin.last m) 1 ≠ 0 :=
      (hz2.trans_lt (hU.2.2 (by simp))).ne'
    have h1 := hasDerivAt_zeta1_of_steerControl hx' ht (Fin.last m) hζ2
      (control_eq_on_steer (hω t ht) (x t))
    have h2 := hasDerivAt_Zsteer_design hpr S.clock (S.frozenAt pr th l) t
    have h3 := h1.sub h2
    rw [sub_self] at h3
    exact h3
  have hconst := ODE.eq_of_hasDerivAt_zero hcont hderiv
  intro t ht
  have h := hconst t ht
  have hstart : Readings.zeta S.P (x (S.t1 pr th)) (Fin.last m) 0 -
      StageField.Zsteer pr S.clock (S.frozenAt pr th l) (S.t1 pr th) = 0 := by
    rw [h0, Regularity.Zsteer_eq_z1 hpr (c := S.clock) (F := S.frozenAt pr th l) hΓ hΛ
      (show S.t1 pr th ≤ (S.frozenAt pr th l).t1 from le_rfl)]
    change Readings.zeta S.P (S.preSteer pr th (S.t1 pr th)) (Fin.last m) 0 - S.z1 pr th = 0
    unfold Protocol.StageSetup.z1; ring
  rw [hstart] at h
  linarith

/-- If the ramp profile `eta` equals `1` from `1` on and `Γ > 0`, the blend weight is zero from
`ta + 1/Γ` on. -/
theorem omega1_eq_zero_steer {pr : SteerProfiles} (hη : ∀ s : ℝ, 1 ≤ s → pr.eta s = 1)
    {c : StageClock} (hΓ : 0 < c.Gam) {F : StageFrozen} {t : ℝ} (ht : F.ta + 1 / c.Gam ≤ t) :
    StageField.omega1 pr c F t = 0 := by
  unfold StageField.omega1
  have h1 : 1 ≤ c.Gam * (t - F.ta) := by
    have : 1 / c.Gam ≤ t - F.ta := by linarith
    have := mul_le_mul_of_nonneg_left this hΓ.le
    rwa [mul_one_div_cancel hΓ.ne'] at this
  rw [hη _ h1, sub_self]

/-- `relTiltTop` is the relative tilt `BoxesGrowth.relTilt` of the top layer. -/
theorem relTiltTop_eq_relTilt {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1)) (y : StageState (m + 1)) :
    relTiltTop hm P y = BoxesGrowth.relTilt P y (Fin.last m) := by
  unfold relTiltTop tiltTop tiltPrev BoxesGrowth.relTilt BoxesGrowth.tiltChart
  rw [dite_eq_right (show ¬ ((Fin.last m).val = 0) by simp; omega)]
  rfl

section DipPrim
open MeasureTheory intervalIntegral

/-- The primitive `∫_0^{L (τ - 1)} eta2` of the dip profile. -/
@[expose] def dipPrim (eta2 : ℝ → ℝ) (L : ℝ) (τ : ℝ) : ℝ := ∫ y in (0 : ℝ)..(L * (τ - 1)), eta2 y

/-- The primitive of the dip vanishes at `τ = 1`. -/
theorem dipPrim_one (eta2 : ℝ → ℝ) (L : ℝ) : dipPrim eta2 L 1 = 0 := by simp [dipPrim]

/-- For a continuous dip profile, `dipPrim` has derivative `L eta2(L (τ - 1))`. -/
theorem hasDerivAt_dipPrim {eta2 : ℝ → ℝ} (hc : Continuous eta2) (L τ : ℝ) :
    HasDerivAt (dipPrim eta2 L) (L * eta2 (L * (τ - 1))) τ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, eta2 y) (eta2 (L * (τ - 1)))
      (L * (τ - 1)) :=
    integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 : HasDerivAt (fun s : ℝ ↦ L * (s - 1)) (L * 1) τ :=
    ((hasDerivAt_id τ).sub_const 1).const_mul L
  have := h1.comp τ h2
  exact this.congr_deriv (by ring)

/-- For a continuous dip profile, `dipPrim` is continuous. -/
theorem continuous_dipPrim {eta2 : ℝ → ℝ} (hc : Continuous eta2) (L : ℝ) :
    Continuous (dipPrim eta2 L) :=
  continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_dipPrim hc L τ).continuousAt

/-- For a nonnegative integrable dip profile, `L ≥ 0` and `τ ≥ 1`, the increment
`dipPrim τ - dipPrim 1` lies between `0` and the total integral of `eta2`. -/
private theorem dipPrim_sub_one_mem {eta2 : ℝ → ℝ} (hnn : ∀ y, 0 ≤ eta2 y)
    (hint : Integrable eta2) {L τ : ℝ} (hL : 0 ≤ L) (hτ : 1 ≤ τ) :
    0 ≤ dipPrim eta2 L τ - dipPrim eta2 L 1 ∧
      dipPrim eta2 L τ - dipPrim eta2 L 1 ≤ ∫ y, eta2 y := by
  rw [dipPrim_one, sub_zero]
  have hu : 0 ≤ L * (τ - 1) := mul_nonneg hL (by linarith)
  unfold dipPrim
  rw [integral_of_le hu]
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun y _ ↦ hnn y), ?_⟩
  exact setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)

/-- For a nonnegative dip profile of total integral `1`, the increment `dipPrim τ - dipPrim 1` lies
in `[0, 1]`. -/
theorem dipPrim_sub_one_mem_unit {eta2 : ℝ → ℝ} (hnn : ∀ y, 0 ≤ eta2 y)
    (hint : Integrable eta2) (hone : ∫ y, eta2 y = 1) {L τ : ℝ} (hL : 0 ≤ L) (hτ : 1 ≤ τ) :
    0 ≤ dipPrim eta2 L τ - dipPrim eta2 L 1 ∧ dipPrim eta2 L τ - dipPrim eta2 L 1 ≤ 1 := by
  have h := dipPrim_sub_one_mem hnn hint hL hτ
  exact ⟨h.1, hone ▸ h.2⟩

end DipPrim

/-- The steer bootstrap for `χ` and `W`. For a solution of `fieldAt l` from the pre-steer state,
with the kick `l = μ Lam κ₀`, the steer at most `(1 + ℓ) / Γ` long, and the coefficients of M1 and
M2 in their windows (`c₁ ∈ [0, C₁]`, `c₂ ∈ [0, C₂]` with a floor `c₂lo` after the first unit of
time, remainders at most `δ₁`, `δ₂`, `δ₃`), the normalized vorticity `W` stays in `[-wT, Whid]` and
the top length `χ` in `[χlod, χThi + (C₁ Whid + δ₁) ℓ]` on the whole steer. -/
theorem steer_chiW_along {m : ℕ} (hm : 1 ≤ m) {pr : SteerProfiles} {th : StageField.Thresholds}
    {Sset : Protocol.StageSetup m} (hpf : Stage1SteerMass.ProfileFacts pr)
    (hpr : Regularity.ProfileFacts pr) (hz2 : 0 ≤ th.z2Lo)
    (hΓ : 0 < Sset.inp.Gam) (hΛ : 0 < Sset.inp.Lam)
    (hblend : Sset.ta pr th + 1 / Sset.inp.Gam ≤ Sset.t1 pr th)
    {σ κ₀ : ℝ} (hσ : 0 < σ) (hκ₀ : 0 < κ₀) (hΓσ : Sset.inp.Gam = σ * κ₀)
    {l c : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (Sset.fieldAt pr th l) (Sset.U th) (Sset.t1 pr th) c x)
    (h0 : x (Sset.t1 pr th) = Sset.preSteer pr th (Sset.t1 pr th))
    {E : ℝ → ℝ} {ℓ μ C₁ C₂ C₃ c₂lo δ₁ δ₂ δ₃ χloA χhiA Etot w₀ wT WT χTlo χThi χlod Whid : ℝ}
    (hcℓ : Sset.inp.Gam * (c - Sset.t1 pr th) ≤ 1 + ℓ) (hμ : 0 ≤ μ)
    (hlμ : l = μ * Sset.inp.Lam * κ₀)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃)
    (hc₂lo : 0 ≤ c₂lo)
    (hch : ∀ t ∈ Ioo (Sset.t1 pr th) c, ∀ k : Fin (m + 1), 0 < Readings.zeta Sset.P (x t) k 1)
    (hκ : ∀ t ∈ Ioo (Sset.t1 pr th) c,
      0 < ‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t)))
    (hc₁ : ∀ t ∈ Ioo (Sset.t1 pr th) c,
      Readings.ramp pr.eta Sset.P t ⟨m - 1, by omega⟩ *
          (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t))) *
          Real.cos (relTiltTop hm Sset.P (x t)) / κ₀ ∈ Icc 0 C₁)
    (hd₁ : ∀ t ∈ Ioo (Sset.t1 pr th) c,
      |‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * oldE2 pr.eta Sset.P t (x t) / Sset.inp.Gam| ≤ δ₁)
    (hc₂ : ∀ t ∈ Ioo (Sset.t1 pr th) c,
      (1 + (Readings.Aamp Sset.P (x t) ⟨m - 1, by omega⟩ / σ ^ 2 - 1)) *
          (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t))) / κ₀ ∈
        Icc 0 C₂)
    (hc₂d : ∀ t ∈ Ioo (Sset.t1 pr th) c, Sset.t1 pr th + 1 / Sset.inp.Gam < t →
      c₂lo ≤ (1 + (Readings.Aamp Sset.P (x t) ⟨m - 1, by omega⟩ / σ ^ 2 - 1)) *
          (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t))) / κ₀)
    (hd₂ : ∀ t ∈ Ioo (Sset.t1 pr th) c,
      |(1 + (Readings.Aamp Sset.P (x t) ⟨m - 1, by omega⟩ / σ ^ 2 - 1)) *
          ((Readings.zeta Sset.P (x t) (Fin.last m) 0 *
              (1 - Real.cos (relTiltTop hm Sset.P (x t))) -
              ‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t)) *
                (1 - Real.cos (tiltTop Sset.P (x t)))) /
            ‖Readings.zeta Sset.P (x t) (Fin.last m)‖) / κ₀| ≤ δ₂)
    (hd₃ : ∀ t ∈ Ioo (Sset.t1 pr th) c, t < Sset.t1 pr th + 1 / Sset.inp.Gam →
      |1 - Sset.z1 pr th /
          (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t)))| ≤ δ₃)
    (hc₃ : ∀ t ∈ Ioo (Sset.t1 pr th) c, Sset.t1 pr th + 1 / Sset.inp.Gam < t →
      κ₀ / (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t))) ∈
        Icc 0 C₃)
    (hEc : ContinuousOn E (Icc (Sset.t1 pr th + 1 / Sset.inp.Gam) c))
    (hE : ∀ t ∈ Ioo (Sset.t1 pr th + 1 / Sset.inp.Gam) c,
      HasDerivAt E (Sset.inp.Gam * (Sset.inp.Lam *
        pr.eta2 (Sset.inp.Lam * (Sset.inp.Gam * (t - Sset.t1 pr th) - 1)))) t)
    (hEtot : ∀ t ∈ Icc (Sset.t1 pr th + 1 / Sset.inp.Gam) c,
      E t - E (Sset.t1 pr th + 1 / Sset.inp.Gam) ≤ Etot) (hEtot0 : 0 ≤ Etot)
    (hχloA : 0 < χloA)
    (hχas : ∀ t ∈ Ioo (Sset.t1 pr th) c, χloA ≤ ‖Readings.zeta Sset.P (x t) (Fin.last m)‖ ∧
      ‖Readings.zeta Sset.P (x t) (Fin.last m)‖ ≤ χhiA)
    (hrel : δ₂ ≤ c₂lo / χhiA) (hχ₁ : 0 ≤ Sset.chi1 pr th)
    (hχa : ‖Readings.zeta Sset.P (x (Sset.t1 pr th)) (Fin.last m)‖ = Sset.chi1 pr th)
    (hWa : |(x (Sset.t1 pr th)).Omega ⟨m - 1, by omega⟩ / σ| ≤ w₀)
    (hwT : w₀ + (C₂ * δ₃ / χloA + δ₂) * 1 ≤ wT)
    (hWT : w₀ + (C₂ * (1 + δ₃) / χTlo + δ₂) * 1 ≤ WT)
    (hχTlo : χTlo ≤ Sset.chi1 pr th - (C₁ * wT + δ₁) * 1) (hχTlo0 : 0 < χTlo)
    (hχThi : Sset.chi1 pr th + (C₁ * w₀ + δ₁) * 1 +
      C₁ * (C₂ * (1 + δ₃) / χTlo + δ₂) * 1 ^ 2 / 2 ≤ χThi)
    (hχlod : 0 < χlod) (hℓ : 0 ≤ ℓ) (hχlod_le : χlod ≤ χTlo - (C₁ * wT + δ₁) * ℓ)
    (hWhid : WT + (C₂ / χlod + δ₂) * ℓ + C₂ * C₃ * μ * Sset.chi1 pr th / χlod * Etot ≤ Whid) :
    ∀ t ∈ Icc (Sset.t1 pr th) c,
      -wT ≤ (x t).Omega ⟨m - 1, by omega⟩ / σ ∧ χlod ≤ ‖Readings.zeta Sset.P (x t) (Fin.last m)‖ ∧
      (x t).Omega ⟨m - 1, by omega⟩ / σ ≤ Whid ∧
      ‖Readings.zeta Sset.P (x t) (Fin.last m)‖ ≤ χThi + (C₁ * Whid + δ₁) * ℓ := by
  have hx' : ODE.SolvesOn (StageField.fieldWith pr.eta Sset.P
      (StageField.control pr Sset.P Sset.clock (Sset.frozenAt pr th l))) (Sset.U th)
      (Sset.t1 pr th) c x := hx
  set t₁ := Sset.t1 pr th
  set Γ := Sset.inp.Gam
  have hζI : ∀ s ∈ Icc t₁ c, Readings.zeta Sset.P (x s) (Fin.last m) ≠ 0 := fun s hs h ↦ by
    have := (hx.mem s hs (Fin.last m)).2.2 (by simp); rw [h] at this
    exact absurd (hz2.trans_lt this) (by simp)
  have hω : ∀ t ∈ Ioo t₁ c, StageField.omega1 pr Sset.clock (Sset.frozenAt pr th l) t = 0 :=
    fun t ht ↦ omega1_eq_zero_steer hpf.eta_one (c := Sset.clock) hΓ
      (show (Sset.frozenAt pr th l).ta + 1 / Sset.clock.Gam ≤ t from by
        change Sset.ta pr th + 1 / Sset.inp.Gam ≤ t; linarith [ht.1])
  have hZ := zeta1_eq_Zsteer hpr hΓ.le hΛ.le hz2 hx h0 hω
  have hM1 : ∀ t ∈ Ioo t₁ c, HasDerivAt (fun s ↦ ‖Readings.zeta Sset.P (x s) (Fin.last m)‖)
      (Γ * (Readings.ramp pr.eta Sset.P t ⟨m - 1, by omega⟩ *
          (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t))) *
          Real.cos (relTiltTop hm Sset.P (x t)) / κ₀ * ((x t).Omega ⟨m - 1, by omega⟩ / σ) +
        ‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * oldE2 pr.eta Sset.P t (x t) / Γ)) t :=
    fun t ht ↦ hasDerivAt_chi_M1 hx' hm ht (hch t ht) hσ.ne' hκ₀.ne' hΓσ
  have hM2 := fun t (ht : t ∈ Ioo t₁ c) ↦
    hasDerivAt_W_M2 hx' hm ht hσ.ne' hκ₀.ne' hΓσ (hκ t ht).ne'
  have hF1 : (Sset.frozenAt pr th l).t1 = t₁ := rfl
  have hFlam : (Sset.frozenAt pr th l).lam = l := rfl
  have hFchi : (Sset.frozenAt pr th l).chi1 = Sset.chi1 pr th := rfl
  have hclk : Sset.clock.Gam = Γ := rfl
  refine RecoverS.steer_chiW_chain_t (t₁ := t₁) (c := c) (Γ := Γ) (T := 1) (ℓ := ℓ) (μ := μ)
    (L := Sset.inp.Lam) (χ₁ := Sset.chi1 pr th)
    (χ := fun s ↦ ‖Readings.zeta Sset.P (x s) (Fin.last m)‖)
    (W := fun s ↦ (x s).Omega ⟨m - 1, by omega⟩ / σ)
    (c₁ := fun t ↦ Readings.ramp pr.eta Sset.P t ⟨m - 1, by omega⟩ *
          (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t))) *
          Real.cos (relTiltTop hm Sset.P (x t)) / κ₀)
    (d₁ := fun t ↦ ‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * oldE2 pr.eta Sset.P t (x t) / Γ)
    (c₂ := fun t ↦ (1 + (Readings.Aamp Sset.P (x t) ⟨m - 1, by omega⟩ / σ ^ 2 - 1)) *
          (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t))) / κ₀)
    (c₃ := fun t ↦ κ₀ /
      (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t))))
    (d₂ := fun t ↦ (1 + (Readings.Aamp Sset.P (x t) ⟨m - 1, by omega⟩ / σ ^ 2 - 1)) *
          ((Readings.zeta Sset.P (x t) (Fin.last m) 0 *
              (1 - Real.cos (relTiltTop hm Sset.P (x t))) -
              ‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t)) *
                (1 - Real.cos (tiltTop Sset.P (x t)))) /
            ‖Readings.zeta Sset.P (x t) (Fin.last m)‖) / κ₀)
    (d₃ := fun t ↦ 1 - Sset.z1 pr th /
      (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t))))
    (η := fun t ↦ pr.eta (Γ * (t - t₁)))
    (e := fun t ↦ pr.eta2 (Sset.inp.Lam * (Γ * (t - t₁) - 1))) (E := E)
    hΓ zero_le_one hcℓ (continuousOn_chi hx' (Fin.last m) hζI) hM1
    (continuousOn_Wsh hx' ⟨m - 1, by omega⟩ σ) hM2 (fun _ _ ↦ rfl) ?_ ?_ hμ hΛ.le hχ₁ hC₁ hC₂ hC₃
    hδ₁ hδ₂ hδ₃ hc₂lo hc₁ hd₁ hc₂ hc₂d hd₂ ?_ hd₃ hc₃ (fun t _ _ ↦ hpf.eta2_nonneg _) hEc hE hEtot
    hEtot0 hχloA hχas hrel hχa hWa hwT hWT hχTlo hχTlo0 hχThi hχlod hℓ hχlod_le hWhid
  · intro t ht hlt
    have hκt := (hκ t ht).ne'
    obtain ⟨hn0, hs0⟩ := mul_ne_zero_iff.1 hκt
    have hZt : Readings.zeta Sset.P (x t) (Fin.last m) 0 =
        Sset.z1 pr th * (1 - pr.eta (Γ * (t - t₁))) := by
      rw [hZ t (Ioo_subset_Icc_self ht), Stage1SteerMass.Zsteer_eq_first hpf (c := Sset.clock) hΓ hΛ
        (Sset.frozenAt pr th l) (by rw [hF1, hclk]; exact hlt.le)]
      rfl
    have hg : (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t)) -
        Readings.zeta Sset.P (x t) (Fin.last m) 0) /
        (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t))) =
        pr.eta (Γ * (t - t₁)) + (1 - Sset.z1 pr th /
          (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t)))) *
          (1 - pr.eta (Γ * (t - t₁))) := by
      rw [hZt]; field_simp; ring
    simp only [hg]
  · intro t ht hgt
    have hκt := (hκ t ht).ne'
    obtain ⟨hn0, hs0⟩ := mul_ne_zero_iff.1 hκt
    have hZt : Readings.zeta Sset.P (x t) (Fin.last m) 0 =
        -(μ * Sset.inp.Lam * κ₀ * Sset.chi1 pr th *
          pr.eta2 (Sset.inp.Lam * (Γ * (t - t₁) - 1))) := by
      rw [hZ t (Ioo_subset_Icc_self ht), Stage1SteerMass.Zsteer_eq_dip hpf (c := Sset.clock) hΓ
        (Sset.frozenAt pr th l) (by rw [hF1, hclk]; exact hgt.le), hFlam, hFchi, hlμ]
      rfl
    have hg : (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t)) -
        Readings.zeta Sset.P (x t) (Fin.last m) 0) /
        (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t))) =
        1 + μ * (κ₀ /
          (‖Readings.zeta Sset.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm Sset.P (x t)))) *
          Sset.inp.Lam * Sset.chi1 pr th * pr.eta2 (Sset.inp.Lam * (Γ * (t - t₁) - 1)) := by
      rw [hZt]; field_simp; ring
    simp only [hg]
  · intro t _ _
    exact hpf.eta_range _

end SteerAlong
end StageAux
end Skeleton
end AffineCore
