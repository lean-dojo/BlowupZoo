/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.RecoverG
public import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import BoussinesqBlowup.ReducedSystem.Prufer
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The landed layer stays landed during growth, and the relative tilt of the new layer

During the growth phase the previous layer has landed: its horizontal covector component and its
vorticity vanish at the start. Along the growth field they stay zero, so `bcoef` of the previous
layer is zero, its amplitude and `Θ` are constant and its tilt is zero (`zeta1_prev_eq_zero`,
`Omega_prev_eq_zero`, `Pamp_prev_const`, `tiltChart_prev_eq_zero`). The relative tilt of the new
layer then changes at the rate `-(SigmaIdx top - SigmaIdx prev)` (`hasDerivAt_tilt_top_sub_prev`),
whose old-layer part `ErelTilt` is nonnegative and small, so the relative tilt does not increase and
drops at most linearly (`relTilt_top_window_growth`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthExact

/-- Along the growth field, the horizontal covector component of the previous layer stays zero once
it starts at zero. -/
theorem zeta1_prev_eq_zero {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M ⟨m - 1, by omega⟩) ≠ 0)
    (hζ2 : ∀ s ∈ Ioo a b, Readings.zeta P (x s) ⟨m - 1, by omega⟩ 1 ≠ 0)
    (h1 : Readings.zeta P (x a) ⟨m - 1, by omega⟩ 0 = 0) :
    ∀ s ∈ Icc a b, Readings.zeta P (x s) ⟨m - 1, by omega⟩ 0 = 0 := fun s hs ↦ by
  rw [Along.growth_zeta1_below_top_const hx hm hdet hζ2 s hs, h1]

/-- Along the growth field, `bcoef` of the previous layer stays zero. -/
private theorem bcoef_prev_eq_zero {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M ⟨m - 1, by omega⟩) ≠ 0)
    (hζ2 : ∀ s ∈ Ioo a b, Readings.zeta P (x s) ⟨m - 1, by omega⟩ 1 ≠ 0)
    (h1 : Readings.zeta P (x a) ⟨m - 1, by omega⟩ 0 = 0) :
    ∀ s ∈ Icc a b, Readings.bcoef P (x s) ⟨m - 1, by omega⟩ = 0 := fun s hs ↦ by
  unfold Readings.bcoef
  rw [zeta1_prev_eq_zero hx hm hdet hζ2 h1 s hs, mul_zero]

/-- Along the growth field, the vorticity of the previous layer stays zero once it starts at
zero. -/
theorem Omega_prev_eq_zero {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M ⟨m - 1, by omega⟩) ≠ 0)
    (hζ2 : ∀ s ∈ Ioo a b, Readings.zeta P (x s) ⟨m - 1, by omega⟩ 1 ≠ 0)
    (h1 : Readings.zeta P (x a) ⟨m - 1, by omega⟩ 0 = 0) (hΩ : (x a).Omega ⟨m - 1, by omega⟩ = 0) :
    ∀ s ∈ Icc a b, (x s).Omega ⟨m - 1, by omega⟩ = 0 := by
  have hconst := ODE.eq_of_hasDerivAt_zero (Along.continuousOn_Omega hx ⟨m - 1, by omega⟩)
    (fun s hs ↦ by
      have h := Along.hasDerivAt_Omega hx hs ⟨m - 1, by omega⟩
      rw [bcoef_prev_eq_zero hx hm hdet hζ2 h1 s (Ioo_subset_Icc_self hs), zero_mul] at h
      exact h)
  intro s hs
  rw [hconst s hs, hΩ]

/-- Along the growth field, `Θ` of the landed previous layer is constant. -/
theorem Theta_prev_const {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M ⟨m - 1, by omega⟩) ≠ 0)
    (hζ2 : ∀ s ∈ Ioo a b, Readings.zeta P (x s) ⟨m - 1, by omega⟩ 1 ≠ 0)
    (h1 : Readings.zeta P (x a) ⟨m - 1, by omega⟩ 0 = 0) (hΩ : (x a).Omega ⟨m - 1, by omega⟩ = 0) :
    ∀ s ∈ Icc a b, (x s).Theta ⟨m - 1, by omega⟩ = (x a).Theta ⟨m - 1, by omega⟩ :=
  ODE.eq_of_hasDerivAt_zero (Along.continuousOn_Theta hx ⟨m - 1, by omega⟩)
    (fun s hs ↦ by
      have h := Along.hasDerivAt_Theta hx hs ⟨m - 1, by omega⟩
      rw [Omega_prev_eq_zero hx hm hdet hζ2 h1 hΩ s (Ioo_subset_Icc_self hs), mul_zero] at h
      exact h)

/-- Along the growth field, the amplitude of the landed previous layer is constant. -/
theorem Pamp_prev_const {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M ⟨m - 1, by omega⟩) ≠ 0)
    (hζ2 : ∀ s ∈ Ioo a b, Readings.zeta P (x s) ⟨m - 1, by omega⟩ 1 ≠ 0)
    (h1 : Readings.zeta P (x a) ⟨m - 1, by omega⟩ 0 = 0) (hΩ : (x a).Omega ⟨m - 1, by omega⟩ = 0) :
    ∀ s ∈ Icc a b, Readings.Pamp (x s) ⟨m - 1, by omega⟩ = Readings.Pamp (x a) ⟨m - 1, by omega⟩ :=
  fun s hs ↦ by
  unfold Readings.Pamp
  rw [Theta_prev_const hx hm hdet hζ2 h1 hΩ s hs]

/-- Along the growth field, the unit covector of the previous layer stays vertical. -/
theorem ehat_prev_coord0_eq_zero {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M ⟨m - 1, by omega⟩) ≠ 0)
    (hζ2 : ∀ s ∈ Ioo a b, Readings.zeta P (x s) ⟨m - 1, by omega⟩ 1 ≠ 0)
    (h1 : Readings.zeta P (x a) ⟨m - 1, by omega⟩ 0 = 0) :
    ∀ s ∈ Icc a b, Readings.ehat P (x s) ⟨m - 1, by omega⟩ 0 = 0 := fun s hs ↦ by
  change ((1 / ‖Readings.zeta P (x s) ⟨m - 1, by omega⟩‖) • Readings.zeta P (x s) ⟨m - 1,
    by omega⟩) 0 = 0
  rw [PiLp.smul_apply, smul_eq_mul, zeta1_prev_eq_zero hx hm hdet hζ2 h1 s hs, mul_zero]

/-- Along the growth field, the tilt of the previous layer stays zero. -/
theorem tiltChart_prev_eq_zero {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M ⟨m - 1, by omega⟩) ≠ 0)
    (hζ2 : ∀ s ∈ Ioo a b, Readings.zeta P (x s) ⟨m - 1, by omega⟩ 1 ≠ 0)
    (h1 : Readings.zeta P (x a) ⟨m - 1, by omega⟩ 0 = 0) :
    ∀ s ∈ Icc a b, Real.arcsin (Readings.ehat P (x s) ⟨m - 1, by omega⟩ 0) = 0 := fun s hs ↦ by
  rw [ehat_prev_coord0_eq_zero hx hm hdet hζ2 h1 s hs, Real.arcsin_zero]

/-- Along a solution of the stage field, the angle between the top two layers has derivative
`-(SigmaIdx top - SigmaIdx prev)`. -/
private theorem hasDerivAt_tilt_top_sub_prev {m : ℕ} {eta : ℝ → ℝ} {P : Planting (m + 1)}
    {u : ℝ → StageState (m + 1) → ℝ} {U : Set (StageState (m + 1))} {a b : ℝ}
    {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ioo a b) (htop : 0 < Readings.zeta P (x t) (Fin.last m) 1)
    (hprev : 0 < Readings.zeta P (x t) ⟨m - 1, by omega⟩ 1) :
    HasDerivAt (fun s ↦ Real.arcsin (Readings.ehat P (x s) (Fin.last m) 0) -
        Real.arcsin (Readings.ehat P (x s) ⟨m - 1, by omega⟩ 0))
      (-(Readings.SigmaIdx eta P t (x t) (Fin.last m) -
        Readings.SigmaIdx eta P t (x t) ⟨m - 1, by omega⟩)) t := by
  have h := (Along.hasDerivAt_tilt hx ht (Fin.last m) htop).sub
    (Along.hasDerivAt_tilt hx ht ⟨m - 1, by omega⟩ hprev)
  refine h.congr_deriv ?_
  ring

/-- `SigmaIdx top - SigmaIdx prev` as a sum over the layers below of `ramp Ω` times the difference
of the squared sines of the angles to the two top layers. -/
theorem SigmaIdx_last_sub_prev {m : ℕ} (eta : ℝ → ℝ) (P : Planting (m + 1)) (t : ℝ)
    (y : StageState (m + 1)) (hm : 1 ≤ m) :
    Readings.SigmaIdx eta P t y (Fin.last m) - Readings.SigmaIdx eta P t y ⟨m - 1, by omega⟩ =
      Readings.ramp eta P t ⟨m - 1, by omega⟩ * y.Omega ⟨m - 1, by omega⟩ *
          (inner ℝ (Mat2.perp (Readings.ehat P y ⟨m - 1, by omega⟩)) (Readings.ehat P y
            (Fin.last m))) ^ 2 +
        ∑ k : Fin (m + 1), if k.val < m - 1 then
          Readings.ramp eta P t k * y.Omega k *
            ((inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y (Fin.last m))) ^ 2 -
              (inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y ⟨m - 1, by omega⟩)) ^ 2)
          else 0 := by
  unfold Readings.SigmaIdx
  rw [← Finset.sum_sub_distrib]
  have hsplit : ∀ k : Fin (m + 1),
      ((if k < Fin.last m then Readings.ramp eta P t k * y.Omega k *
          (inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y (Fin.last m))) ^ 2 else 0) -
        (if k < (⟨m - 1, by omega⟩ : Fin (m + 1)) then Readings.ramp eta P t k * y.Omega k *
          (inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y ⟨m - 1, by omega⟩)) ^ 2
          else 0)) =
      (if k = ⟨m - 1, by omega⟩ then Readings.ramp eta P t k * y.Omega k *
          (inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y (Fin.last m))) ^ 2 else 0) +
      (if k.val < m - 1 then Readings.ramp eta P t k * y.Omega k *
          ((inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y (Fin.last m))) ^ 2 -
            (inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y ⟨m - 1, by omega⟩)) ^ 2)
        else 0) := by grind
  rw [Finset.sum_congr rfl (fun k _ ↦ hsplit k), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Along the growth field, the relative tilt of the new layer has derivative `-ErelTilt`. -/
theorem hasDerivAt_relTilt_top_growth {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ioo a b) (htop : 0 < Readings.zeta P (x t) (Fin.last m) 1)
    (hprev : 0 < Readings.zeta P (x t) ⟨m - 1, by omega⟩ 1) (hΩ : (x t).Omega ⟨m - 1,
      by omega⟩ = 0) :
    HasDerivAt (fun s ↦ Real.arcsin (Readings.ehat P (x s) (Fin.last m) 0) -
        Real.arcsin (Readings.ehat P (x s) ⟨m - 1, by omega⟩ 0))
      (-(∑ k : Fin (m + 1), if k.val < m - 1 then
          Readings.ramp pr.eta P t k * (x t).Omega k *
            ((inner ℝ (Mat2.perp (Readings.ehat P (x t) k)) (Readings.ehat P (x t)
              (Fin.last m))) ^ 2 -
              (inner ℝ (Mat2.perp (Readings.ehat P (x t) k))
                (Readings.ehat P (x t) ⟨m - 1, by omega⟩)) ^ 2)
          else 0)) t := by
  refine (hasDerivAt_tilt_top_sub_prev hx hm ht htop hprev).congr_deriv ?_
  rw [SigmaIdx_last_sub_prev pr.eta P t (x t) hm, hΩ]
  ring

/-- The old-layer strain on the relative tilt of the new layer:
`Σ ramp Ω (sin² θ_top - sin² θ_prev)`. -/
@[expose]
def ErelTilt {m : ℕ} (eta : ℝ → ℝ) (P : Planting (m + 1)) (t : ℝ) (y : StageState (m + 1)) : ℝ :=
  ∑ k : Fin (m + 1), if k.val < m - 1 then
    Readings.ramp eta P t k * y.Omega k *
      ((inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y (Fin.last m))) ^ 2 -
        (inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y ⟨m - 1, by omega⟩)) ^ 2)
    else 0

/-- Along the growth field, with the previous layer landed and the strain term `ErelTilt` between
`0` and `e₁`, the relative tilt of the new layer does not increase and drops by at most
`e₁ (t - a)`. -/
theorem relTilt_top_window_growth {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M ⟨m - 1, by omega⟩) ≠ 0)
    (hζT : ∀ s ∈ Icc a b, Readings.zeta P (x s) (Fin.last m) ≠ 0)
    (hζP : ∀ s ∈ Icc a b, Readings.zeta P (x s) ⟨m - 1, by omega⟩ ≠ 0)
    (h2T : ∀ s ∈ Ioo a b, 0 < Readings.zeta P (x s) (Fin.last m) 1)
    (h2P : ∀ s ∈ Ioo a b, 0 < Readings.zeta P (x s) ⟨m - 1, by omega⟩ 1)
    (h1 : Readings.zeta P (x a) ⟨m - 1, by omega⟩ 0 = 0) (hΩ : (x a).Omega ⟨m - 1, by omega⟩ = 0)
    {e₁ : ℝ} (hE : ∀ t ∈ Ioo a b, 0 ≤ ErelTilt pr.eta P t (x t) ∧ ErelTilt pr.eta P t (x t) ≤ e₁) :
    ∀ t ∈ Icc a b,
      (Real.arcsin (Readings.ehat P (x a) (Fin.last m) 0) -
          Real.arcsin (Readings.ehat P (x a) ⟨m - 1, by omega⟩ 0)) - e₁ * (t - a) ≤
        Real.arcsin (Readings.ehat P (x t) (Fin.last m) 0) -
          Real.arcsin (Readings.ehat P (x t) ⟨m - 1, by omega⟩ 0) ∧
      Real.arcsin (Readings.ehat P (x t) (Fin.last m) 0) -
          Real.arcsin (Readings.ehat P (x t) ⟨m - 1, by omega⟩ 0) ≤
        Real.arcsin (Readings.ehat P (x a) (Fin.last m) 0) -
          Real.arcsin (Readings.ehat P (x a) ⟨m - 1, by omega⟩ 0) := by
  have hΩ0 := Omega_prev_eq_zero hx hm hdet (fun s hs ↦ (h2P s hs).ne') h1 hΩ
  have hcont : ContinuousOn (fun s ↦ Real.arcsin (Readings.ehat P (x s) (Fin.last m) 0) -
      Real.arcsin (Readings.ehat P (x s) ⟨m - 1, by omega⟩ 0)) (Icc a b) :=
    (Along.continuousOn_tilt hx (Fin.last m) hζT).sub (Along.continuousOn_tilt hx ⟨m - 1,
      by omega⟩ hζP)
  have hder : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ Real.arcsin (Readings.ehat P (x s)
    (Fin.last m) 0) -
      Real.arcsin (Readings.ehat P (x s) ⟨m - 1, by omega⟩ 0)) (-ErelTilt pr.eta P t (x t)) t :=
    fun t ht ↦ hasDerivAt_relTilt_top_growth hx hm ht (h2T t ht) (h2P t ht)
      (hΩ0 t (Ioo_subset_Icc_self ht))
  exact RecoverG.Growth.varthetaTop_window hcont hder hE rfl

/-- For `0 ≤ b ≤ a` with `a + b ≤ π`, `0 ≤ sin² a - sin² b ≤ (a + b)(a - b)`. -/
private theorem sin_sq_sub_sin_sq_window {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hab : a + b ≤ Real.pi) :
    0 ≤ Real.sin a ^ 2 - Real.sin b ^ 2 ∧ Real.sin a ^ 2 - Real.sin b ^ 2 ≤ (a + b) * (a - b) := by
  rw [ReducedSystem.prufer_unique_aux2]
  have h1 : 0 ≤ Real.sin (a + b) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hab
  have h2 : 0 ≤ Real.sin (a - b) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [Real.pi_pos])
  have h3 : Real.sin (a + b) ≤ a + b := Real.sin_le (by linarith)
  have h4 : Real.sin (a - b) ≤ a - b := Real.sin_le (by linarith)
  exact ⟨mul_nonneg h1 h2, mul_le_mul h3 h4 h2 (by linarith)⟩

/-- One term of `ErelTilt` lies in `[0, Ωhi (2Θ + ϑhi) ϑhi]` when the angles and the vorticity are
in range. -/
private theorem ErelTilt_term_window {m : ℕ} (eta : ℝ → ℝ) (P : Planting (m + 1)) (t : ℝ)
    (y : StageState (m + 1)) (hm : 1 ≤ m) (k : Fin (m + 1)) {Θ ϑhi Ωhi : ℝ}
    (hk2 : 0 < Readings.zeta P y k 1) (hT2 : 0 < Readings.zeta P y (Fin.last m) 1)
    (hP2 : 0 < Readings.zeta P y ⟨m - 1, by omega⟩ 1)
    (hθ : 0 ≤ OldStrainState.thetaIdx P y k ⟨m - 1, by omega⟩ ∧
      OldStrainState.thetaIdx P y k ⟨m - 1, by omega⟩ ≤ Θ)
    (hϑ : 0 ≤ BoxesGrowth.relTilt P y (Fin.last m) ∧ BoxesGrowth.relTilt P y (Fin.last m) ≤ ϑhi)
    (hπ : Θ + ϑhi ≤ Real.pi / 2)
    (hw : 0 ≤ Readings.ramp eta P t k ∧ Readings.ramp eta P t k ≤ 1)
    (hΩ : 0 ≤ y.Omega k ∧ y.Omega k ≤ Ωhi) :
    0 ≤ Readings.ramp eta P t k * y.Omega k *
        ((inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y (Fin.last m))) ^ 2 -
          (inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y ⟨m - 1, by omega⟩)) ^ 2) ∧
      Readings.ramp eta P t k * y.Omega k *
        ((inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y (Fin.last m))) ^ 2 -
          (inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.ehat P y ⟨m - 1, by omega⟩)) ^ 2) ≤
        Ωhi * (2 * Θ + ϑhi) * ϑhi := by
  rw [OldStrainState.inner_perp_ehat_ehat P y k (Fin.last m) hk2 hT2,
    OldStrainState.inner_perp_ehat_ehat P y k ⟨m - 1, by omega⟩ hk2 hP2, neg_sq, neg_sq]
  have hrel : BoxesGrowth.relTilt P y (Fin.last m) =
      OldStrainState.thetaIdx P y ⟨m - 1, by omega⟩ (Fin.last m) := by
    rw [OldStrainState.relTilt_eq_thetaIdx P y (Fin.last m) (by simp; omega)]
    congr 1
  have hadd := OldStrainState.thetaIdx_add P y k ⟨m - 1, by omega⟩ (Fin.last m)
  set a := OldStrainState.thetaIdx P y k (Fin.last m)
  set b := OldStrainState.thetaIdx P y k ⟨m - 1, by omega⟩
  have hsq := sin_sq_sub_sin_sq_window (a := a) (b := b) hθ.1 (by linarith [hϑ.1])
    (by linarith [hϑ.2, hθ.2, Real.pi_pos])
  have hdiff : (a + b) * (a - b) ≤ (2 * Θ + ϑhi) * ϑhi := by nlinarith
  have hwΩ : 0 ≤ Readings.ramp eta P t k * y.Omega k := mul_nonneg hw.1 hΩ.1
  have hwΩ' : Readings.ramp eta P t k * y.Omega k ≤ Ωhi := by nlinarith [hw.1, hw.2, hΩ.1, hΩ.2]
  constructor
  · exact mul_nonneg hwΩ hsq.1
  · calc Readings.ramp eta P t k * y.Omega k * (Real.sin a ^ 2 - Real.sin b ^ 2)
        ≤ Ωhi * ((2 * Θ + ϑhi) * ϑhi) :=
          mul_le_mul hwΩ' (hsq.2.trans hdiff) hsq.1 (hwΩ.trans hwΩ')
      _ = Ωhi * (2 * Θ + ϑhi) * ϑhi := by ring

/-- `ErelTilt` lies in `[0, Σ Ωhi (2Θ + ϑhi) ϑhi]` when every old angle and vorticity is in
range. -/
theorem ErelTilt_window {m : ℕ} (eta : ℝ → ℝ) (P : Planting (m + 1)) (t : ℝ)
    (y : StageState (m + 1)) (hm : 1 ≤ m) {Θ Ωhi : Fin (m + 1) → ℝ} {ϑhi : ℝ}
    (hchart : ∀ k : Fin (m + 1), k.val < m - 1 → 0 < Readings.zeta P y k 1)
    (hT2 : 0 < Readings.zeta P y (Fin.last m) 1) (hP2 : 0 < Readings.zeta P y ⟨m - 1, by omega⟩ 1)
    (hθ : ∀ k : Fin (m + 1), k.val < m - 1 → 0 ≤ OldStrainState.thetaIdx P y k ⟨m - 1, by omega⟩ ∧
      OldStrainState.thetaIdx P y k ⟨m - 1, by omega⟩ ≤ Θ k)
    (hϑ : 0 ≤ BoxesGrowth.relTilt P y (Fin.last m) ∧ BoxesGrowth.relTilt P y (Fin.last m) ≤ ϑhi)
    (hπ : ∀ k : Fin (m + 1), k.val < m - 1 → Θ k + ϑhi ≤ Real.pi / 2)
    (hw : ∀ k : Fin (m + 1),
      k.val < m - 1 → 0 ≤ Readings.ramp eta P t k ∧ Readings.ramp eta P t k ≤ 1)
    (hΩ : ∀ k : Fin (m + 1), k.val < m - 1 → 0 ≤ y.Omega k ∧ y.Omega k ≤ Ωhi k) :
    0 ≤ ErelTilt eta P t y ∧
      ErelTilt eta P t y ≤ ∑ k : Fin (m + 1), if k.val < m - 1 then Ωhi k *
        (2 * Θ k + ϑhi) * ϑhi else 0 := by
  unfold ErelTilt
  constructor
  · refine Finset.sum_nonneg (fun k _ ↦ ?_)
    split_ifs with h
    · exact (ErelTilt_term_window eta P t y hm k (hchart k h) hT2 hP2 (hθ k h) hϑ (hπ k h) (hw k h)
        (hΩ k h)).1
    · exact le_rfl
  · refine Finset.sum_le_sum (fun k _ ↦ ?_)
    split_ifs with h
    · exact (ErelTilt_term_window eta P t y hm k (hchart k h) hT2 hP2 (hθ k h) hϑ (hπ k h) (hw k h)
        (hΩ k h)).2
    · exact le_rfl

end GrowthExact
end StageAux
end Skeleton
end AffineCore
