/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes

/-!
# Rate bounds and the inputs of Theorem R

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `feed_rate_pointwise`: The feed rate `|(ξ^⊥ · G) Ω / |ξ|^2|` is at most `|Ω| / |ξ|` times the
  model gradient part `∑ |Θᵢ| |ξᵢ| |det(ξ̂, ξ̂ᵢ)|` plus the error `|G - ∑ Θᵢ ξᵢ|`.
* `det2_eq_norm_mul_det2_unitVec`: `det(v, w) = |v| |w| det(v̂, ŵ)`.
* `logAgrad_rate_bounds_aux_sum`: `∑_{i<m} εᵢ cᵢ ≤ 1.84 epsUpTo ε m C` when `cᵢ ≤ C`.
* `logAgrad_rate_bounds_aux_frame`: For angles in `(0, π)`, `det(ξ̂_m, ξ̂_i)` and `ξ̂_i · ξ̂_m` are
  the sine and cosine of the angle difference.
* `delta_rate_bounds_aux_frame`: The unit wave vector of a layer is `(cos φ, sin φ)` and is the same
  for `xi` and `xiN`.
* `delta_rate_bounds_aux_inner_le`: `|w · E w^⊥| ≤ ‖E‖` for a unit vector `w`.
* `RInputsCore`: The inputs of Theorem R that the planar and the ring bundles state in the same
  form.
* `RInputsCore.prelim_aux_kpos`: The core inputs force `κ > 0`.
* `RInputsCore.prelim_aux_times`: Under the core inputs the stage times agree with those of `T₀`,
  are increasing, and end before `t`.
* `RInputsCore.prelim_aux_carried`: The facts carried from the older stages on `[T.t k, t)`:
  gradient amplitudes within `[e^{-1e-6}, e^{0.123}]` of flat, tilts and relative angles in their
  bands, and clocks in `[2.12, 2.467]`.
* `RInputsCore.prelim_aux_theta_ne`: Older layers keep nonzero temperature amplitude and wave vector
  up to any time of the stage.
* `RInputs.prelim_aux_phi`: A tilt of size below `π/2` puts the angle above `-π/2`.
* `RInputs.prelim_aux_base_data`: The base layer data: `|xiN 0| = 1`, `Θ₀ = -A₀ / N₀`, `A₀` as
  gradient amplitude, and `(xi 0)₀ = -N₀ sin ψ`.
* `RInputsCore.prelim`: The preliminary facts of Theorem R from the core inputs: tilt sizes at most
  `0.0069`, each at most `4.9e-4` times the previous one, with tails summing to `1.001 ψ₀`, and on
  `[T.t k, t)` nonzero wave vectors and amplitudes, a zero tilt before the manoeuvre, and the angle
  bookkeeping of the fan once the newest tilt is small.
* `RInputs.leverWindow_aux_clock`: A clock in `[2.12, 2.467]` gives `σ_{S2} > 0` and `0 < Ω ≤ 2.467
  σ_{S2}`.
* `RInputs.leverWindow_aux_sigmaS2`: If the gradient amplitude at the next stage is at most
  `e^{0.123}` times flat, then `σ_{S2} ≤ e^{0.0615} σ`.
* `aflat_chain_last`: The amplitude chain of a reduced state seen from its last finished layer `k -
  1`.
* `RInputs.leverWindow_aux_tiltsum`: `∑_{i<k} σᵢ ψ_{i+1} ≤ σ_{k-1} (ψ_k + 7e-8)` for a fast growing
  `σ` and tilt sizes at most `0.0069`.
* `leverWindow_of_rate`: The lever window of Theorem R from a two-sided bound on the rate of `log
  (T.Agrad k)`.
-/

public section

noncomputable section
open Real Set MeasureTheory Finset
namespace BoussinesqBlowup
namespace TowerEstimates
open Layer Tower

/-- The feed rate `|(ξ^⊥ · G) Ω / |ξ|^2|` is at most `|Ω| / |ξ|` times the model gradient part
`∑ |Θᵢ| |ξᵢ| |det(ξ̂, ξ̂ᵢ)|` plus the error `|G - ∑ Θᵢ ξᵢ|`. -/
theorem feed_rate_pointwise (ξ G : R2) (hξ : ξ ≠ 0) (Θv : ℕ → ℝ) (xiv : ℕ → R2) (m : ℕ) (Ω : ℝ) :
    |-(inner ℝ (perp ξ) G) / ‖ξ‖ ^ 2 * Ω| ≤
      |Ω| / ‖ξ‖ * ((∑ i ∈ Finset.range m, |Θv i| * ‖xiv i‖ * |det2 (unitVec ξ) (unitVec (xiv i))|) +
        ‖G - ∑ i ∈ Finset.range m, Θv i • xiv i‖) := by
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set Gm : R2 := ∑ i ∈ Finset.range m, Θv i • xiv i with hGm
  have hsplit : inner ℝ (perp ξ) G = (∑ i ∈ Finset.range m, Θv i * det2 ξ (xiv i)) +
      inner ℝ (perp ξ) (G - Gm) := by
    have : G = Gm + (G - Gm) := by abel
    conv_lhs => rw [this]
    rw [inner_add_right, hGm, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_smul_right, Tower.frame2D_facts_aux_inner_perp_left]
  have hdet : ∀ η : R2, det2 ξ η = ‖ξ‖ * ‖η‖ * det2 (unitVec ξ) (unitVec η) := by
    intro η
    by_cases hη : η = 0
    · subst hη; simp [det2, unitVec]
    · simp only [unitVec, Tower.frame2D_facts_aux_det2_smul_left,
          Tower.frame2D_facts_aux_det2_smul_right]
      field_simp
  have hsum : |∑ i ∈ Finset.range m, Θv i * det2 ξ (xiv i)| ≤
      ‖ξ‖ * ∑ i ∈ Finset.range m, |Θv i| * ‖xiv i‖ * |det2 (unitVec ξ) (unitVec (xiv i))| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdet, abs_mul, abs_mul, abs_mul, abs_of_pos hξn, abs_of_nonneg (norm_nonneg _)]
    ring
  have herr : |inner ℝ (perp ξ) (G - Gm)| ≤ ‖ξ‖ * ‖G - Gm‖ := by
    rw [← Tower.frame2D_facts_aux_norm_perp ξ]; exact abs_real_inner_le_norm _ _
  have hG : |inner ℝ (perp ξ) G| ≤
      ‖ξ‖ * ((∑ i ∈ Finset.range m, |Θv i| * ‖xiv i‖ * |det2 (unitVec ξ) (unitVec (xiv i))|) +
        ‖G - Gm‖) := by grind
  have hlhs : |-(inner ℝ (perp ξ) G) / ‖ξ‖ ^ 2 * Ω| = |inner ℝ (perp ξ) G| * |Ω| / ‖ξ‖ ^ 2 := by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (pow_pos hξn 2)]; ring
  rw [hlhs, hGm]
  rw [hGm] at hG
  have hΩ0 : 0 ≤ |Ω| := abs_nonneg _
  calc |inner ℝ (perp ξ) G| * |Ω| / ‖ξ‖ ^ 2
      ≤ ‖ξ‖ * ((∑ i ∈ Finset.range m, |Θv i| * ‖xiv i‖ * |det2 (unitVec ξ) (unitVec (xiv i))|) +
          ‖G - ∑ i ∈ Finset.range m, Θv i • xiv i‖) * |Ω| / ‖ξ‖ ^ 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG hΩ0) (pow_pos hξn 2).le
    _ = |Ω| / ‖ξ‖ * ((∑ i ∈ Finset.range m,
        |Θv i| * ‖xiv i‖ * |det2 (unitVec ξ) (unitVec (xiv i))|) +
          ‖G - ∑ i ∈ Finset.range m, Θv i • xiv i‖) := by grind

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- `det(v, w) = |v| |w| det(v̂, ŵ)`. -/
theorem det2_eq_norm_mul_det2_unitVec (v w : R2) :
    det2 v w = ‖v‖ * ‖w‖ * det2 (unitVec v) (unitVec w) := by
  by_cases hv : v = 0
  · subst hv; simp [det2]
  by_cases hw : w = 0
  · subst hw; simp [det2]
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  unfold unitVec
  rw [Tower.frame2D_facts_aux_det2_smul_left, Tower.frame2D_facts_aux_det2_smul_right]
  field_simp

/-- `∑_{i<m} εᵢ cᵢ ≤ 1.84 epsUpTo ε m C` when `cᵢ ≤ C`. -/
theorem logAgrad_rate_bounds_aux_sum (eps c : ℕ → ℝ) (m : ℕ) (C : ℝ) (heps : ∀ i < m, 0 ≤ eps i)
    (hc : ∀ i < m, c i ≤ C) :
    ∑ i ∈ Finset.range m, eps i * c i ≤ 1.84 * epsUpTo eps m * C := by
  unfold epsUpTo
  rw [← Finset.sum_div, mul_div_cancel₀ _ (by norm_num : (1.84 : ℝ) ≠ 0), Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (hc i (Finset.mem_range.1 hi)) (heps i (Finset.mem_range.1 hi))

/-- For angles in `(0, π)`, `det(ξ̂_m, ξ̂_i)` and `ξ̂_i · ξ̂_m` are the sine and cosine of the angle
difference. -/
theorem logAgrad_rate_bounds_aux_frame (T : Tower.TowerData κ Pr) (i m : ℕ) (u : ℝ)
    (hi : T.xiN i u ≠ 0) (hm : T.xiN m u ≠ 0)
    (hφi : T.phiAng i u ∈ Ioo 0 Real.pi) (hφm : T.phiAng m u ∈ Ioo 0 Real.pi) :
    det2 (unitVec (T.xi m u)) (unitVec (T.xi i u)) = Real.sin (T.phiAng i u - T.phiAng m u) ∧
    inner ℝ (unitVec (T.xi i u)) (unitVec (T.xi m u)) = Real.cos (T.phiAng i u - T.phiAng m u) ∧
    ‖unitVec (T.xi i u)‖ = 1 := by
  have hui : unitVec (T.xi i u) = unitVec (T.xiN i u) :=
    logAgrad_hasDeriv_aux_unitVec_smul _ (amp_ode_aux_N_pos T i) _
  have hum : unitVec (T.xi m u) = unitVec (T.xiN m u) :=
    logAgrad_hasDeriv_aux_unitVec_smul _ (amp_ode_aux_N_pos T m) _
  obtain ⟨-, hdet, hinner⟩ := relAngle_eq_sub (T.xiN i u) (T.xiN m u) hi hm hφi hφm
  rw [hui, hum]
  exact ⟨hdet, hinner, Tower.frame2D_facts_aux_unit_norm _ hi⟩

/-- The unit wave vector of a layer is `(cos φ, sin φ)` and is the same for `xi` and `xiN`. -/
theorem delta_rate_bounds_aux_frame (T : Tower.TowerData κ Pr) (i : ℕ) (u : ℝ)
    (hi : T.xiN i u ≠ 0) :
    unitVec (T.xiN i u) = Real.cos (T.phiAng i u) • e 0 + Real.sin (T.phiAng i u) • e 1 ∧
    unitVec (T.xi i u) = unitVec (T.xiN i u) ∧ ‖unitVec (T.xiN i u)‖ = 1 := by
  obtain ⟨h0, h1⟩ := relAngle_eq_sub_aux_unit (T.xiN i u) hi
  refine ⟨?_, logAgrad_hasDeriv_aux_unitVec_smul _ (amp_ode_aux_N_pos T i) _,
      Tower.frame2D_facts_aux_unit_norm _ hi⟩
  conv_lhs => rw [eq_smul_e_add_smul_e (unitVec (T.xiN i u))]
  rw [h0, h1]
  rfl

/-- `|w · E w^⊥| ≤ ‖E‖` for a unit vector `w`. -/
theorem delta_rate_bounds_aux_inner_le (E : R2 →L[ℝ] R2) (w : R2) (hw : ‖w‖ = 1) :
    |inner ℝ w (E (perp w))| ≤ ‖E‖ := by
  calc |inner ℝ w (E (perp w))| ≤ ‖w‖ * ‖E (perp w)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖E‖ * ‖perp w‖) := mul_le_mul_of_nonneg_left (E.le_opNorm _) (norm_nonneg _)
    _ = ‖E‖ := by rw [Tower.frame2D_facts_aux_norm_perp, hw]; ring

end TowerData

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- The inputs of Theorem R that the planar and the ring bundles state in the same form. -/
structure RInputsCore (T₀ T : Tower.TowerData κ Pr) (k : ℕ) (t : ℝ) : Prop where
  /-- The stage index is at least `1`. -/
  hk : 1 ≤ k
  /-- The reduced state holds. -/
  state : T.StateCore k
  /-- The stage times agree with those of `T₀`. -/
  times : ∀ i, i ≤ k → T.t i = T₀.t i
  /-- The gradient amplitudes stay above `e^{-1e-6}` times their flat values. -/
  gradLow : ∀ m, m ≤ k → ∀ t' ∈ Icc (T.t m) (T.t k), Real.exp (-(1e-6 : ℝ)) ≤
    T.Agrad m t' / T.Aflat m
  /-- The tilt sizes are at most `0.0069` and close to the scheduled ones. -/
  psi0 : ∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 ∧
    Real.exp (-0.042) * T.psi0Sched m ≤ T.psi0 m ∧ T.psi0 m ≤ Real.exp 4e-7 * T.psi0Sched m
  /-- Each scheduled tilt size is at most `4.65e-4` times the previous one. -/
  psi0Sched_ratio : ∀ m, 1 ≤ m → m ≤ k → T.psi0Sched (m + 1) ≤ 4.65e-4 * T.psi0Sched m
  /-- The ratios `ρ m` are at least `2.8e23`. -/
  rho : ∀ m, 1 ≤ m → m ≤ k → (2.8e23 : ℝ) ≤ T.rho m
  /-- The stage lengths are positive and bounded in units of `σ`. -/
  varsigma : ∀ k', 1 ≤ k' → k' ≤ k → 0 < T.varsigma k' ∧
    T.sigmaFlat (k' - 1) * T.varsigma k' ≤ 1.2 ∧ T.sigmaFlat k' * T.varsigma k' ≤
      1.2 * T.rho k' ^ (1 / 2 : ℝ)
  /-- The class facts hold up to `t`. -/
  cls : ClassFacts T k t
  /-- The stage condition holds on `[T.t k, t)`. -/
  weak : ∀ s ∈ Ico (T.t k) t, Tower.StageCond T₀ T k s

/-- The core inputs force `κ > 0`. -/
theorem RInputsCore.prelim_aux_kpos {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t) :
    0 < κ :=
  H.state.kappa_pos

/-- Under the core inputs the stage times agree with those of `T₀`, are increasing, and end before
`t`. -/
theorem RInputsCore.prelim_aux_times {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t) :
    (∀ i, i ≤ k → T.t i = T₀.t i) ∧ (∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j) ∧ T.t k ≤ t ∧
      (∀ i j, i < j → j ≤ k → T.t i < T.t j) := by
  have hmono := H.state.t_mono
  refine ⟨H.times, fun i j hij hjk ↦ ?_, H.cls.elapsed.1, fun i j hij hjk ↦ ?_⟩
  · exact hmono.monotoneOn (by simpa using hij.trans hjk) (by simpa using hjk) hij
  · exact hmono (by simp only [Set.mem_ofPred_eq]; omega) (by simpa using hjk) hij

/-- The facts carried from the older stages on `[T.t k, t)`: gradient amplitudes within
`[e^{-1e-6}, e^{0.123}]` of flat, tilts and relative angles in their bands, and clocks in
`[2.12, 2.467]`. -/
theorem RInputsCore.prelim_aux_carried {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t) :
    ∀ s ∈ Ico (T.t k) t, ∀ m, m + 1 ≤ k →
      (Real.exp (-(1e-6 : ℝ)) ≤ T.Agrad m s / T.Aflat m ∧
        T.Agrad m s / T.Aflat m ≤ Real.exp 0.123) ∧
      T.tauTilt m s ≤ 0.312 * T.psi0 (m + 1) ∧ (1 ≤ m → 0 ≤ T.tauTilt m s) ∧
      (2.12 ≤ T.clock m s ∧ T.clock m s ≤ 2.467) ∧
      (0.1538 * T.psi0 (m + 1) ≤ T.delta m s ∧ T.delta m s ≤ 0.312 * T.psi0 (m + 1)) := by
  intro s hs m hm
  obtain ⟨ht, hle, _, -⟩ := H.prelim_aux_times
  obtain ⟨hWB, hWc, hL, -, -⟩ := H.weak s hs
  have hW : T.WindowsBcore m (T.tIn m) s := by
    rcases Nat.lt_or_ge (m + 1) k with h2 | h2
    · exact (hWB m h2).toWindowsBcore
    · exact hWc m (by omega)
  have hm1 : T.t (m + 1) ≤ s := (hle (m + 1) k hm le_rfl).trans hs.1
  have hm0 : T.t m ≤ s := (hle m k (by omega) (by omega)).trans hs.1
  have hsI : s ∈ Icc (T.tIn m) s := ⟨(hle (m - 1) k (by omega) (by omega)).trans hs.1, le_rfl⟩
  refine ⟨hW.grad s hsI hm0, hW.tilt s hsI hm1, fun h1 ↦ ?_, hW.clock s hsI hm1, hW.angle s hsI hm1⟩
  have hA := (hL m h1 (by omega)).2 hm
  have hm1' : T₀.t (m + 1) ≤ s := by rw [← ht (m + 1) hm]; exact hm1
  exact (hA.tilt s ⟨hm1', le_rfl⟩).1

/-- Older layers keep nonzero temperature amplitude and wave vector up to any time of the stage. -/
theorem RInputsCore.prelim_aux_theta_ne {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t)
    (m : ℕ) (hm : m + 1 ≤ k) (s : ℝ) (hs : s ∈ Ico (T.t k) t) :
    ∀ u ∈ Icc (T.t m) s, T.Theta m u ≠ 0 ∧ T.xi m u ≠ 0 := by
  intro u hu
  have hAf := H.state.Aflat_pos m (by omega)
  have hpos : 0 < T.Agrad m u := by
    have hg : Real.exp (-(1e-6 : ℝ)) ≤ T.Agrad m u / T.Aflat m := by
      rcases le_or_gt u (T.t k) with h1 | h1
      · exact H.gradLow m (by omega) u ⟨hu.1, h1⟩
      · exact (H.prelim_aux_carried u ⟨h1.le, lt_of_le_of_lt hu.2 hs.2⟩ m hm).1.1
    have := lt_of_lt_of_le (Real.exp_pos _) hg
    rw [lt_div_iff₀ hAf] at this; linarith
  unfold Tower.TowerData.Agrad at hpos
  constructor
  · intro h0; rw [h0, abs_zero, zero_mul] at hpos; exact lt_irrefl _ hpos
  · intro h0; rw [h0, norm_zero, mul_zero] at hpos; exact lt_irrefl _ hpos

/-- A tilt of size below `π/2` puts the angle above `-π/2`. -/
theorem RInputs.prelim_aux_phi (T : Tower.TowerData κ Pr) (m : ℕ) (s : ℝ) (h0 : T.xiN m s ≠ 0)
    (hτ : |T.tauTilt m s| < Real.pi / 2) : -(Real.pi / 2) < T.phiAng m s := by
  have h := (lab_angle_of_tilt (T.xiN m s) h0 hτ).1
  have hτ' := (abs_lt.1 hτ).1
  change -(Real.pi / 2) < Complex.arg (T.zc m s)
  unfold Tower.TowerData.zc
  unfold Tower.TowerData.tauTilt Tower.TowerData.zc at hτ'
  rw [h]; linarith [Real.pi_pos]

/-- The base layer data: `|xiN 0| = 1`, `Θ₀ = -A₀ / N₀`, `A₀` as gradient amplitude, and
`(xi 0)₀ = -N₀ sin ψ`. -/
theorem RInputs.prelim_aux_base_data (T : Tower.TowerData κ Pr) (s : ℝ) :
    ‖T.xiN 0 s‖ = 1 ∧ T.Theta 0 s = -(T.base.A0 / T.base.N0) ∧ T.Agrad 0 s = T.base.A0 ∧
      (T.xi 0 s) 0 = -(T.base.N0 * Real.sin (T.ψ s)) := by
  have hn : ‖frameE2 (T.ψ s)‖ = 1 := by
    have h2 : ‖frameE2 (T.ψ s)‖ ^ 2 = 1 := by
      rw [BoussinesqBlowup.normSq_coord]
      simp [frameE2, e, Real.sin_sq_add_cos_sq]
    nlinarith [norm_nonneg (frameE2 (T.ψ s))]
  have hN := T.base.N0_pos
  have hA := T.base.A0_ge
  have h1 : ‖T.xiN 0 s‖ = 1 := by unfold Tower.TowerData.xiN; simpa using hn
  have h2 : T.Theta 0 s = -(T.base.A0 / T.base.N0) := by rfl
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold Tower.TowerData.Agrad Tower.TowerData.xi
    rw [h2, norm_smul, h1]
    unfold Tower.TowerData.N
    simp only [ite_true, Real.norm_eq_abs, abs_neg, mul_one]
    rw [abs_of_pos (div_pos (by linarith) hN), abs_of_pos hN]
    field_simp
  · unfold Tower.TowerData.xi Tower.TowerData.xiN Tower.TowerData.N
    simp [frameE2, e]

/-- The preliminary facts of Theorem R from the core inputs: tilt sizes at most `0.0069`, each at
most `4.9e-4` times the previous one, with tails summing to `1.001 ψ₀`, and on `[T.t k, t)` nonzero
wave vectors and amplitudes, a zero tilt before the manoeuvre, and the angle bookkeeping of the fan
once the newest tilt is small. -/
theorem RInputsCore.prelim {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t) :
    (∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069) ∧
    (∀ m, 1 ≤ m → m + 1 ≤ k → T.psi0 (m + 1) ≤ 4.9e-4 * T.psi0 m) ∧
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ k → T.psi0 j ≤ T.psi0 i) ∧
    (∀ m, m + 1 ≤ k → ∑ j ∈ Finset.Ico m k, T.psi0 (j + 1) ≤ 1.001 * T.psi0 (m + 1)) ∧
    ∀ s ∈ Ico (T.t k) t,
      (∀ i, i ≤ k → T.xiN i s ≠ 0 ∧ T.xi i s ≠ 0 ∧ T.Theta i s ≠ 0) ∧
      (s ≤ T.manStart (k + 1) → T.tauTilt k s = 0) ∧
      (|T.tauTilt k s| ≤ 7e-4 * T.psi0 k →
        (∀ m, m ≤ k → T.phiAng m s ∈ Ioo 0 Real.pi ∧ T.phiAng m s = T.tauTilt m s + Real.pi / 2 ∧
          T.tauTilt m s = T.tauTilt k s + ∑ j ∈ Finset.Ico m k, T.delta j s) ∧
        (∀ m, m + 1 ≤ k → 0.153 * T.psi0 k ≤ T.tauTilt m s ∧
          T.tauTilt m s ≤ 0.314 * T.psi0 (m + 1))) := by
  have hSR := H.state
  have hk := H.hk
  obtain ⟨ht, hle, htk, hlt⟩ := H.prelim_aux_times
  have hψ := H.psi0
  have hratS := H.psi0Sched_ratio
  have hE : ∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 :=
    fun m hm hmk ↦ ⟨(hψ m hm hmk).1, (hψ m hm hmk).2.1⟩
  have hr : Real.exp 4e-7 * (4.65e-4 * Real.exp 0.042) ≤ 4.9e-4 := by cega
  have hF : ∀ m, 1 ≤ m → m + 1 ≤ k → T.psi0 (m + 1) ≤ 4.9e-4 * T.psi0 m := by
    intro m hm hmk
    obtain ⟨hp0, _, hconv, _⟩ := hψ m hm (by omega)
    obtain ⟨-, -, -, hhi1⟩ := hψ (m + 1) (by omega) hmk
    have hrat := hratS m hm (by omega)
    have hSm : T.psi0Sched m ≤ Real.exp 0.042 * T.psi0 m := by
      have h := mul_le_mul_of_nonneg_left hconv (Real.exp_pos 0.042).le
      rw [← mul_assoc, ← Real.exp_add, show (0.042 : ℝ) + -0.042 = 0 by norm_num,
          Real.exp_zero, one_mul] at h
      exact h
    calc T.psi0 (m + 1) ≤ Real.exp 4e-7 * T.psi0Sched (m + 1) := hhi1
      _ ≤ Real.exp 4e-7 * (4.65e-4 * T.psi0Sched m) :=
        mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le
      _ ≤ Real.exp 4e-7 * (4.65e-4 * (Real.exp 0.042 * T.psi0 m)) := by gcongr
      _ = Real.exp 4e-7 * (4.65e-4 * Real.exp 0.042) * T.psi0 m := by ring
      _ ≤ 4.9e-4 * T.psi0 m := mul_le_mul_of_nonneg_right hr hp0.le
  have hdec : ∀ i j, 1 ≤ i → i ≤ j → j ≤ k → T.psi0 j ≤ T.psi0 i := by
    intro i j hi hij hjk
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      have h1 := hF j (by omega) hjk
      have h0 := (hE j (by omega) (by omega)).1
      have := ih (by omega)
      nlinarith
  have htail : ∀ d m, m + 1 + d = k → ∑ j ∈ Finset.Ico m k, T.psi0 (j + 1) ≤
      1.001 * T.psi0 (m + 1) := by
    intro d
    induction d with
    | zero =>
      intro m hmk
      have : Finset.Ico m k = {m} := by rw [← hmk]; simp
      rw [this, Finset.sum_singleton]
      have := (hE (m + 1) (by omega) (by omega)).1
      linarith
    | succ d ih =>
      intro m hmk
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have h1 := ih (m + 1) (by omega)
      have h2 := hF (m + 1) (by omega) (by omega)
      have h0 := (hE (m + 1) (by omega) (by omega)).1
      nlinarith
  have htail' : ∀ m, m + 1 ≤ k → ∑ j ∈ Finset.Ico m k, T.psi0 (j + 1) ≤ 1.001 * T.psi0 (m + 1) :=
    fun m hm ↦ htail (k - (m + 1)) m (by omega)
  refine ⟨hE, hF, hdec, htail', fun s hs ↦ ?_⟩
  have hnz : ∀ i, i ≤ k → T.xiN i s ≠ 0 ∧ T.xi i s ≠ 0 ∧ T.Theta i s ≠ 0 := by
    intro i hi
    have hxi_of : T.xi i s ≠ 0 → T.xiN i s ≠ 0 :=
      fun h h0 ↦ h (by unfold Tower.TowerData.xi; rw [h0, smul_zero])
    rcases Nat.lt_or_ge i k with hik | hik
    · obtain ⟨hΘ, hx⟩ := H.prelim_aux_theta_ne i hik s hs s
          ⟨(hle i k hik.le le_rfl).trans hs.1, le_rfl⟩
      exact ⟨hxi_of hx, hx, hΘ⟩
    · have hieq : i = k := le_antisymm hi hik
      subst hieq
      obtain ⟨-, -, -, -, hAk, -⟩ := H.weak s hs
      have hg := (hAk s ⟨by rw [← ht i le_rfl]; exact hs.1, le_rfl⟩).1
      have hAf := hSR.Aflat_pos i le_rfl
      have hpos : 0 < T.Agrad i s := by
        have := lt_of_lt_of_le (Real.exp_pos _) hg
        rw [lt_div_iff₀ hAf] at this; linarith
      unfold Tower.TowerData.Agrad at hpos
      have hΘ : T.Theta i s ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero, zero_mul] at hpos; exact lt_irrefl _ hpos
      have hx : T.xi i s ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, mul_zero] at hpos; exact lt_irrefl _ hpos
      exact ⟨hxi_of hx, hx, hΘ⟩
  have hexc := H.cls.excursion s ⟨hs.1, hs.2.le⟩
  have hψk := hE k hk le_rfl
  refine ⟨hnz, hexc.1, fun hτk ↦ ?_⟩
  have hB := fan_bookkeeping T k s (fun j ↦ 0.312 * T.psi0 (j + 1)) (fun i hi ↦ (hnz i hi).1)
    (by nlinarith [hψk.2])
    (fun j hj ↦ by
      obtain ⟨-, -, -, -, hang⟩ := H.prelim_aux_carried s hs j (by omega)
      have := (hE (j + 1) (by omega) (by omega)).1
      exact ⟨by nlinarith [hang.1], hang.2⟩)
    (fun m hm ↦ by
      rcases Nat.lt_or_ge m k with hmk | hmk
      · rw [← Finset.mul_sum]
        have h1 := htail' m hmk
        have h2 := (hE (m + 1) (by omega) (by omega)).2
        nlinarith
      · have : Finset.Ico m k = ∅ := Finset.Ico_eq_empty (by omega)
        rw [this, Finset.sum_empty]; norm_num)
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨h1, -, h3, h4⟩ := hB m hm
    exact ⟨h1, h4, h3⟩
  · obtain ⟨-, -, h3, -⟩ := hB m (by omega)
    have hδnn : ∀ j ∈ Finset.Ico m k, 0 ≤ T.delta j s := fun j hj ↦ by
      have hj := (Finset.mem_Ico.1 hj).2
      obtain ⟨-, -, -, -, hang⟩ := H.prelim_aux_carried s hs j (by omega)
      have := (hE (j + 1) (by omega) (by omega)).1
      nlinarith [hang.1]
    have hδup : ∑ j ∈ Finset.Ico m k, T.delta j s ≤ 0.312 * (1.001 * T.psi0 (m + 1)) := by
      calc ∑ j ∈ Finset.Ico m k, T.delta j s ≤ ∑ j ∈ Finset.Ico m k, 0.312 * T.psi0 (j + 1) :=
            Finset.sum_le_sum fun j hj ↦ (H.prelim_aux_carried s hs j (by grind)).2.2.2.2.2
        _ = 0.312 * ∑ j ∈ Finset.Ico m k, T.psi0 (j + 1) := by rw [Finset.mul_sum]
        _ ≤ 0.312 * (1.001 * T.psi0 (m + 1)) := by nlinarith [htail' m hm]
    have hδlo : T.delta (k - 1) s ≤ ∑ j ∈ Finset.Ico m k, T.delta j s :=
      Finset.single_le_sum hδnn (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    have hland := (H.prelim_aux_carried s hs (k - 1) (by omega)).2.2.2.2.1
    rw [show k - 1 + 1 = k by omega] at hland
    have hkm : T.psi0 k ≤ T.psi0 (m + 1) := hdec (m + 1) k (by omega) hm le_rfl
    have hτk' := abs_le.1 hτk
    constructor
    · nlinarith [hτk'.1]
    · nlinarith [hτk'.2, (hE (m+1) (by omega) hm).1]

/-- A clock in `[2.12, 2.467]` gives `σ_{S2} > 0` and `0 < Ω ≤ 2.467 σ_{S2}`. -/
theorem RInputs.leverWindow_aux_clock (T : Tower.TowerData κ Pr) (m : ℕ) (s : ℝ)
    (h : T.clock m s ∈ Icc (2.12 : ℝ) 2.467) :
    0 < T.sigmaS2 m ∧ 0 < T.Omega m s ∧ T.Omega m s ≤ 2.467 * T.sigmaS2 m := by
  have hσ0 : 0 ≤ T.sigmaS2 m := Real.sqrt_nonneg _
  unfold Tower.TowerData.clock at h
  have hσ : 0 < T.sigmaS2 m := by
    have hσne : T.sigmaS2 m ≠ 0 := by
      intro hz
      have hlow := h.1
      rw [hz, div_zero] at hlow
      norm_num at hlow
    exact lt_of_le_of_ne hσ0 (Ne.symm hσne)
  have h1 := (le_div_iff₀ hσ).1 h.1
  have h2 := (div_le_iff₀ hσ).1 h.2
  exact ⟨hσ, by linarith, h2⟩

/-- If the gradient amplitude at the next stage is at most `e^{0.123}` times flat, then
`σ_{S2} ≤ e^{0.0615} σ`. -/
theorem RInputs.leverWindow_aux_sigmaS2 (T : Tower.TowerData κ Pr) (m : ℕ) (hκ : 0 < κ)
    (hA : 0 < T.Aflat m)
    (h : T.Agrad m (T.t (m + 1)) / T.Aflat m ≤ Real.exp 0.123) :
    T.sigmaS2 m ≤ Real.exp 0.0615 * T.sigmaFlat m := by
  have h1 : T.Agrad m (T.t (m + 1)) ≤ Real.exp 0.123 * T.Aflat m := (div_le_iff₀ hA).1 h
  unfold Tower.TowerData.sigmaS2 Tower.TowerData.sigmaFlat
  have he : Real.sqrt (Real.exp 0.123) = Real.exp 0.0615 := by
    rw [show (0.123 : ℝ) = 0.0615 + 0.0615 by norm_num, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [← he, ← Real.sqrt_mul (Real.exp_pos _).le]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- The amplitude chain of a reduced state seen from its last finished layer `k - 1`. -/
theorem aflat_chain_last (T : Tower.TowerData κ Pr) (k : ℕ) (hk : 1 ≤ k)
    (hS : T.StateCore k) :
    (∑ i ∈ Finset.range k, T.Aflat i ≤ (1 + 2e-5) * T.Aflat (k - 1)) ∧
    (∀ i, i + 1 ≤ k → T.Aflat i ≤ T.Aflat (k - 1)) ∧
    (2 ≤ k → T.sigmaFlat (k - 2) ≤ 1e-5 * T.sigmaFlat (k - 1)) ∧ 0 < T.sigmaFlat (k - 1) ∧
    T.sigmaFlat (k - 1) ^ 2 = κ * T.Aflat (k - 1) ∧ 316 ≤ T.sigmaFlat (k - 1) := by
  have hκ : 0 < κ := hS.kappa_pos
  obtain ⟨hA, hσmono, hσsum⟩ := aflat_chain T k hS
  have hpos := hS.Aflat_pos
  have hσpos : ∀ i ≤ k, 0 < T.sigmaFlat i := fun i hi ↦ Real.sqrt_pos.2 (mul_pos hκ (hpos i hi))
  have hsq : ∀ i ≤ k, T.sigmaFlat i ^ 2 = κ * T.Aflat i := fun i hi ↦
    Real.sq_sqrt (mul_pos hκ (hpos i hi)).le
  have hle : ∀ i, i + 1 ≤ k → T.Aflat i ≤ T.Aflat (k - 1) := by
    intro i hi
    have h := hA i (k - 1) (by omega) (by omega)
    have h1 : (1 : ℝ) ≤ (1e10 : ℝ) ^ (k - 1 - i) := one_le_pow₀ (by norm_num)
    nlinarith [hpos i (by omega)]
  have hσ1 : 316 ≤ T.sigmaFlat (k - 1) := by
    have h0 : T.Aflat 0 ≤ T.Aflat (k - 1) := hle 0 (by omega)
    have hb := hS.S7_base
    rw [← schedule_prefix_aux_aflat0] at hb
    have h2 := hsq (k - 1) (by omega)
    have h5 : (1e5 : ℝ) ≤ T.sigmaFlat (k - 1) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h0 hκ.le]
    nlinarith [hσpos (k - 1) (by omega)]
  refine ⟨?_, hle, ?_, hσpos _ (by omega), hsq _ (by omega), hσ1⟩
  · have hterm : ∀ i ∈ Finset.range k, T.Aflat i ≤ T.sigmaFlat i * T.sigmaFlat (k - 1) / κ := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [le_div_iff₀ hκ, ← sub_nonneg]
      have h1 := hσmono i (k - 1) (by omega) (by omega)
      have h2 := hsq i hi'.le
      nlinarith [hσpos i hi'.le]
    calc ∑ i ∈ Finset.range k, T.Aflat i ≤ ∑ i ∈ Finset.range k,
          T.sigmaFlat i * T.sigmaFlat (k - 1) / κ :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range k, T.sigmaFlat i) * T.sigmaFlat (k - 1) / κ := by
          rw [Finset.sum_mul, Finset.sum_div]
      _ ≤ ((1 + 2e-5) * T.sigmaFlat (k - 1)) * T.sigmaFlat (k - 1) / κ := by
          apply div_le_div_of_nonneg_right _ hκ.le
          exact mul_le_mul_of_nonneg_right (hσsum k hk (by omega)) (hσpos _ (by omega)).le
      _ = (1 + 2e-5) * T.Aflat (k - 1) := by grind
  · intro hk2
    have h := hA (k - 2) (k - 1) (by omega) (by omega)
    rw [show k - 1 - (k - 2) = 1 by omega, pow_one] at h
    unfold Tower.TowerData.sigmaFlat
    have h1 : κ * T.Aflat (k - 2) ≤ (1e-5) ^ 2 * (κ * T.Aflat (k - 1)) := by nlinarith
    calc Real.sqrt (κ * T.Aflat (k - 2)) ≤
          Real.sqrt ((1e-5) ^ 2 * (κ * T.Aflat (k - 1))) := Real.sqrt_le_sqrt h1
      _ = 1e-5 * Real.sqrt (κ * T.Aflat (k - 1)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1e-5)]

/-- `∑_{i<k} σᵢ ψ_{i+1} ≤ σ_{k-1} (ψ_k + 7e-8)` for a fast growing `σ` and tilt sizes at most
`0.0069`. -/
theorem RInputs.leverWindow_aux_tiltsum (σ ψ : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) (hσ0 : ∀ i, 0 ≤ σ i)
    (hψ : ∀ i, 1 ≤ i → i ≤ k → 0 ≤ ψ i ∧ ψ i ≤ 0.0069)
    (hsum : 2 ≤ k → ∑ i ∈ Finset.range (k - 1), σ i ≤ (1 + 2e-5) * σ (k - 2))
    (hstep : 2 ≤ k → σ (k - 2) ≤ 1e-5 * σ (k - 1)) :
    ∑ i ∈ Finset.range k, σ i * ψ (i + 1) ≤ σ (k - 1) * (ψ k + 7e-8) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ, Nat.add_sub_cancel]
  have htail : ∑ i ∈ Finset.range k', σ i * ψ (i + 1) ≤ σ k' * 7e-8 := by
    rcases Nat.eq_zero_or_pos k' with hk0 | hk0
    · subst hk0; simp only [Finset.range_zero, sum_empty]; exact mul_nonneg (hσ0 0) (by norm_num)
    · have h1 : ∑ i ∈ Finset.range k', σ i * ψ (i + 1) ≤ ∑ i ∈ Finset.range k', σ i * 0.0069 :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hψ (i + 1) (by omega)
            (by have := Finset.mem_range.1 hi; omega)).2 (hσ0 i)
      rw [← Finset.sum_mul] at h1
      have h2 := hsum (by omega)
      have h3 := hstep (by omega)
      rw [show k' + 1 - 1 = k' by omega] at h2 h3
      rw [show k' + 1 - 2 = k' - 1 by omega] at h2 h3
      nlinarith [hσ0 (k' - 1), hσ0 k']
  nlinarith [hσ0 k', (hψ (k' + 1) (by omega) le_rfl).1]

/-- The lever window of Theorem R from a two-sided bound on the rate of `log (T.Agrad k)`. -/
theorem leverWindow_of_rate (T : Tower.TowerData κ Pr) (k : ℕ) (t LO HI : ℝ) (hκ : 0 < κ)
    (hAf : 0 < T.Aflat k)
    (htIn : T.tIn k ≤ T.t k) (htk : T.t k ≤ t) (hman : T.t k < T.manStart (k + 1))
    (hAc : ContinuousOn (fun s ↦ T.Agrad k s) (Icc (T.tIn k) t))
    (hne : ∀ s ∈ Ico (T.t k) t, T.Agrad k s ≠ 0)
    (hrate : ∀ s, T.t k < s → s < t → s ≤ T.manStart (k + 1) →
      ∃ r, HasDerivAt (fun s ↦ Real.log (T.Agrad k s)) r s ∧ -LO ≤ r ∧ r ≤ HI)
    (hLO0 : 0 ≤ LO) (hHI0 : 0 ≤ HI) (hLOw : LO * (min t (T.manStart (k + 1)) - T.t k) ≤ 1e-6)
    (hHIw : HI * (min t (T.manStart (k + 1)) - T.t k) ≤ 0.0066) :
    (∀ u ∈ Icc (T.t k) (min t (T.manStart (k + 1))),
      Real.exp (-0.0066) ≤ T.Agrad k u / T.Aflat k ∧ T.Agrad k u / T.Aflat k ≤ Real.exp 0.0066) ∧
    (T.manStart (k + 1) ≤ t →
      Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ T.frakAman k ∧
      T.frakAman k ≤ Real.exp 0.0066 * T.frakA k) := by
  have hAflat : T.Agrad k (T.t k) = T.Aflat k := rfl
  have hkey : ∀ u, T.t k ≤ u → u < t → u ≤ T.manStart (k + 1) →
      Real.exp (-(1e-6 : ℝ)) ≤ T.Agrad k u / T.Aflat k ∧ T.Agrad k u / T.Aflat k ≤
        Real.exp 0.0066 := by
    intro u hu1 hu2 hu3
    have hne' : ∀ s ∈ Icc (T.t k) u, T.Agrad k s ≠ 0 :=
      fun s hs ↦ hne s ⟨hs.1, lt_of_le_of_lt hs.2 hu2⟩
    have hcont : ContinuousOn (fun s ↦ Real.log (T.Agrad k s)) (Icc (T.t k) u) :=
      (hAc.mono (Icc_subset_Icc htIn hu2.le)).log hne'
    have hinc := increment_of_rate (fun s ↦ Real.log (T.Agrad k s)) (T.t k) u (-LO) HI hcont
      (fun s hs ↦ hrate s hs.1 (lt_of_lt_of_le hs.2 hu2.le) (hs.2.le.trans hu3)) u ⟨hu1, le_rfl⟩
    have hd : u - T.t k ≤ min t (T.manStart (k + 1)) - T.t k := by grind
    have hApos' : 0 < T.Agrad k u :=
      lt_of_le_of_ne (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hne' u ⟨hu1, le_rfl⟩).symm
    have hlog : Real.log (T.Agrad k u) - Real.log (T.Agrad k (T.t k)) =
        Real.log (T.Agrad k u / T.Aflat k) := by
      cas
    rw [hlog] at hinc
    have hratio : 0 < T.Agrad k u / T.Aflat k := div_pos hApos' hAf
    have hLOd : LO * (u - T.t k) ≤ 1e-6 := (mul_le_mul_of_nonneg_left hd hLO0).trans hLOw
    have hHId : HI * (u - T.t k) ≤ 0.0066 := (mul_le_mul_of_nonneg_left hd hHI0).trans hHIw
    rw [← Real.exp_log hratio]
    exact ⟨Real.exp_le_exp.2 (by linarith [hinc.1]), Real.exp_le_exp.2 (by linarith [hinc.2])⟩
  have hmain : ∀ u ∈ Icc (T.t k) (min t (T.manStart (k + 1))),
      Real.exp (-(1e-6 : ℝ)) ≤ T.Agrad k u / T.Aflat k ∧ T.Agrad k u / T.Aflat k ≤
        Real.exp 0.0066 := by
    intro u hu
    have hut : u ≤ t := hu.2.trans (min_le_left _ _)
    have hum : u ≤ T.manStart (k + 1) := hu.2.trans (min_le_right _ _)
    rcases lt_or_eq_of_le hut with hlt | heq
    · exact hkey u hu.1 hlt hum
    · rw [heq] at hum ⊢
      rcases eq_or_lt_of_le htk with h0 | h0
      · rw [← h0, hAflat, div_self hAf.ne']
        exact ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp (by norm_num)⟩
      · have := right_nhdsWithin_Ico_neBot h0
        have hT : Filter.Tendsto (fun u ↦ T.Agrad k u / T.Aflat k) (nhdsWithin t (Ico (T.t k) t))
            (nhds (T.Agrad k t / T.Aflat k)) :=
          ((hAc t ⟨htIn.trans htk, le_rfl⟩).mono_left
            (nhdsWithin_mono _
              (fun x hx ↦ ⟨htIn.trans (And.left hx), (And.right hx).le⟩))).div_const _
        have hev : ∀ᶠ u in nhdsWithin t (Ico (T.t k) t),
            Real.exp (-(1e-6 : ℝ)) ≤ T.Agrad k u / T.Aflat k ∧ T.Agrad k u / T.Aflat k ≤
              Real.exp 0.0066 :=
          eventually_nhdsWithin_of_forall fun u hu ↦ hkey u hu.1 hu.2 (hu.2.le.trans hum)
        exact ⟨ge_of_tendsto hT (hev.mono fun _ h ↦ h.1), le_of_tendsto hT (hev.mono fun _ h ↦ h.2)⟩
  refine ⟨fun u hu ↦
      ⟨(Real.exp_le_exp.2 (by norm_num)).trans (hmain u hu).1, (hmain u hu).2⟩, fun hms ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hmain (T.manStart (k + 1)) ⟨hman.le, le_min hms le_rfl⟩
  unfold Tower.TowerData.frakAman Tower.TowerData.frakA
  rw [le_div_iff₀ hAf] at h1
  rw [div_le_iff₀ hAf] at h2
  have h1' := mul_le_mul_of_nonneg_left h1 hκ.le
  have h2' := mul_le_mul_of_nonneg_left h2 hκ.le
  constructor
  · calc Real.exp (-(1e-6 : ℝ)) * (κ * T.Aflat k) =
          κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) := by ring
      _ ≤ κ * T.Agrad k (T.manStart (k + 1)) := h1'
  · calc κ * T.Agrad k (T.manStart (k + 1)) ≤ κ * (Real.exp 0.0066 * T.Aflat k) := h2'
      _ = Real.exp 0.0066 * (κ * T.Aflat k) := by ring

end TowerData
end TowerEstimates
end BoussinesqBlowup
