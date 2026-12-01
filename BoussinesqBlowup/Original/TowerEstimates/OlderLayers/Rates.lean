/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes

/-!
# Rate bounds and the inputs of Theorem R

Bounds the rates of the tower quantities along a partial run: the feed rate
(`feed_rate_pointwise`), the kinematic coefficients (`kin_coef_pointwise`), `log A_m`
(`logAgrad_rate_bounds`) and the relative angles (`delta_rate_bounds`). It defines the inputs
`RInputs` of Theorem R and their shared core `RInputsCore`, proves the preliminary facts
(`RInputsCore.prelim`, `RInputs.prelim`) and the window of the lever (`RInputs.leverWindow`). The
rates of angles and covectors are in
`BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates`, and the rates along a run with
the schedule sizes in
`BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes`.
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

/-- The parent's wave vector is dual transported by the site gradient of layer `m` minus the
velocity gradient of the parent itself. -/
theorem parent_isDualTransported (T : Tower.TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (hτ : T.tIn m ≤ τ')
    (hwf : (T.bg m τ').WellFormed) (hwf' : 2 ≤ m → (T.bg (m - 1) τ').WellFormed)
    (hmono : 2 ≤ m → T.tIn (m - 1) ≤ T.tIn m)
    (hkin' : 2 ≤ m → ∃ R' : RecipeKin κ (T.P (m - 1)).M (T.bg (m - 1) τ'), T.IsKinOn (m - 1) τ' R')
    (hbase : m = 1 → T.BaseOK ∧ ∀ u ∈ Icc (T.tIn m) τ',
      HasDerivWithinAt T.ψ (deriv T.ψ u) (Icc (T.tIn m) τ') u)
    (hdiff : ∀ u ∈ Icc (T.tIn m) τ', DifferentiableAt ℝ (T.uL (m - 1) u) 0) :
    IsDualTransported (fun u ↦ T.Dlt m u - fderiv ℝ (T.uL (m - 1) u) 0) (Icc (T.tIn m) τ')
      (T.xi (m - 1)) := by
  obtain ⟨hfm, -⟩ := site_gradients_traceless_aux T m τ' hwf
  have hsplit : ∀ u, T.Ult m u = fun x ↦ T.Ult (m - 1) u x + T.uL (m - 1) u x := by
    intro u; funext x
    simp only [Tower.TowerData.Ult]
    rw [show Finset.range m = Finset.range (m - 1 + 1) by rw [Nat.sub_add_cancel hm],
        Finset.sum_range_succ]
    abel
  have hold : ∀ u ∈ Icc (T.tIn m) τ', T.Dlt (m - 1) u = fderiv ℝ (T.Ult (m - 1) u) 0 ∧
      DifferentiableAt ℝ (T.Ult (m - 1) u) 0 ∧
      HasDerivWithinAt (T.xi (m - 1))
        (-(ContinuousLinearMap.adjoint (T.Dlt (m - 1) u)) (T.xi (m - 1) u))
        (Icc (T.tIn m) τ') u := by
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have hm1 : m = 1 := by omega
      subst hm1
      obtain ⟨-, hψd⟩ := hbase rfl
      intro u hu
      have hU0 : T.Ult 0 u = T.uSt u := by funext x; simp [Tower.TowerData.Ult]
      have hDlt0 : T.Dlt 0 u = fderiv ℝ (T.Ult 0 u) 0 := by
        have h : T.Dlt 0 u = fderiv ℝ (fun x ↦ T.Ult 0 (min u u) x) 0 := rfl
        rw [h, min_self]
      have hD0 : T.Dlt 0 u = deriv T.ψ u • Jop := by
        rw [hDlt0, hU0]; exact steering_site_gradient T u
      refine ⟨hDlt0, ?_, ?_⟩
      · have hd1 := ((hfm u hu).2.1.differentiable (by simp) 0)
        have h : T.Ult 0 u = fun x ↦ T.Ult 1 u x - T.uL 0 u x := by cas
        change DifferentiableAt ℝ (T.Ult 0 u) 0
        rw [h]; exact hd1.sub (hdiff u hu)
      · obtain ⟨hder, hadj, -⟩ := xiN_base_hasDeriv T (hψd u hu)
        have h := hder.const_smul (T.N 0)
        have hfun : (T.N 0 • T.xiN 0) = T.xi 0 := by funext y; rfl
        rw [hfun] at h
        change HasDerivWithinAt (T.xi 0) (-(ContinuousLinearMap.adjoint (T.Dlt 0 u)) (T.xi 0 u))
            (Icc (T.tIn 1) τ') u
        refine h.congr_deriv ?_
        rw [hadj, hD0, smul_neg, ← map_smul]
        rfl
    · obtain ⟨hf', -⟩ := site_gradients_traceless_aux T (m - 1) τ' (hwf' h2)
      have hsub : Icc (T.tIn m) τ' ⊆ Icc (T.tIn (m - 1)) τ' := Icc_subset_Icc (hmono h2) le_rfl
      obtain ⟨R', hK'⟩ := hkin' h2
      obtain ⟨-, htr, -⟩ := xiN_transport T (m - 1) (by omega) τ' R' hK' (hwf' h2)
      intro u hu
      exact ⟨(hf' u (hsub hu)).1, (hf' u (hsub hu)).2.1.differentiable (by simp) 0,
          (htr u (hsub hu)).mono hsub⟩
  intro u hu
  obtain ⟨hDm, hsmU, -⟩ := hfm u hu
  obtain ⟨hDo, hdo, htr⟩ := hold u hu
  have hfun : T.uL (m - 1) u = fun x ↦ T.Ult m u x - T.Ult (m - 1) u x := by
    funext x; rw [hsplit u]; simp
  have hgrad : fderiv ℝ (T.uL (m - 1) u) 0 = T.Dlt m u - T.Dlt (m - 1) u := by
    rw [hfun, hDm, hDo]
    exact fderiv_sub ((hsmU.differentiable (by simp)) 0) hdo
  have hgen : T.Dlt m u - fderiv ℝ (T.uL (m - 1) u) 0 = T.Dlt (m - 1) u := by rw [hgrad]; abel
  change HasDerivWithinAt (T.xi (m - 1))
    (-(ContinuousLinearMap.adjoint (T.Dlt m u - fderiv ℝ (T.uL (m - 1) u) 0)) (T.xi (m - 1) u))
      (Icc (T.tIn m) τ') u
  rw [hgen]; exact htr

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

/-- The kinematic coefficients of Lemma 6.5 pointwise: `|b| ≤ |ξ_N| |τ_tilt|`, and `a` is the model
sum `∑ Aᵢ det(ξ̂, ξ̂ᵢ) / (|ξ_N| A4)` up to the gradient error divided by `|ξ_N| A4`. -/
theorem kin_coef_pointwise (T : Tower.TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hK : T.IsKinOn m τ' R) (u : ℝ)
    (hu : u ∈ Icc (T.tIn m) τ')
    (h0 : T.xiN m u ≠ 0) (hφ : -(Real.pi / 2) < T.phiAng m u) (hA4 : 0 < T.Aflat4 m)
    (hΘ : ∀ i < m, T.Theta i u < 0) :
    |R.b u| ≤ ‖T.xiN m u‖ * |T.tauTilt m u| ∧
      |R.a u - (∑ i ∈ Finset.range m,
          T.Agrad i u * det2 (unitVec (T.xiN m u)) (unitVec (T.xi i u))) /
          (‖T.xiN m u‖ * T.Aflat4 m)| ≤ ‖T.Glt m u - GM T m u‖ / (‖T.xiN m u‖ * T.Aflat4 m) := by
  have hsτ : T.tIn m ≤ τ' := hu.1.trans hu.2
  have hxiN : Layer.xiN R.Xt u = T.xiN m u := (xiN_eq_recipe T m hm τ' R hK u hu).symm
  have hG : (T.bg m τ').G u = T.Glt m u := by
    simp only [Tower.TowerData.Glt, Background.G, Tower.TowerData.bg, min_self, min_eq_left hu.2]
  have hAf : (T.bg m τ').Aflat = T.Aflat4 m := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left hsτ]
  have hn : ‖T.xiN m u‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hnpos : 0 < ‖T.xiN m u‖ := norm_pos_iff.2 h0
  set ξ := T.xiN m u
  constructor
  · obtain ⟨hc0, -, htilt⟩ := tilt_geometry ξ h0
    have hb : R.b u = ξ 0 := by
      change Layer.bCoef R.Xt u = ξ 0
      rw [Layer.bCoef, hxiN]
    have hτ : T.tauTilt m u = T.phiAng m u - Real.pi / 2 := htilt hφ
    have hφ' : T.phiAng m u = T.tauTilt m u + Real.pi / 2 := by rw [hτ]; ring
    have hcos : Real.cos (T.phiAng m u) = -Real.sin (T.tauTilt m u) := by
      rw [hφ', Real.cos_add_pi_div_two]
    have hb' : R.b u = -(‖ξ‖ * Real.sin (T.tauTilt m u)) := by
      rw [hb, hc0]
      change ‖ξ‖ * Real.cos (T.phiAng m u) = _
      rw [hcos, mul_neg]
    rw [hb', abs_neg, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (norm_nonneg _)
  · have ha : R.a u = -(inner ℝ (perp ξ) (T.Glt m u)) / (‖ξ‖ ^ 2 * T.Aflat4 m) := by
      change Layer.aCoef (T.bg m τ') R.Xt u = _
      rw [Layer.aCoef, hxiN, hG, hAf]
    have hkey : -(inner ℝ (perp ξ) (GM T m u)) =
        ‖ξ‖ * ∑ i ∈ Finset.range m, T.Agrad i u * det2 (unitVec ξ) (unitVec (T.xi i u)) := by
      simp only [GM, ThetaS]
      rw [inner_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him := Finset.mem_range.1 hi
      rw [inner_smul_right, Tower.frame2D_facts_aux_inner_perp_left,
          det2_eq_norm_mul_det2_unitVec,
        Tower.TowerData.Agrad, abs_of_neg (hΘ i him)]
      ring
    have hsplit : inner ℝ (perp ξ) (T.Glt m u) =
        inner ℝ (perp ξ) (GM T m u) + inner ℝ (perp ξ) (T.Glt m u - GM T m u) := by
      rw [← inner_add_right, add_sub_cancel]
    set S := ∑ i ∈ Finset.range m, T.Agrad i u * det2 (unitVec ξ) (unitVec (T.xi i u))
    set E := inner ℝ (perp ξ) (T.Glt m u - GM T m u)
    have hA0 : T.Aflat4 m ≠ 0 := hA4.ne'
    have hdiff : R.a u - S / (‖ξ‖ * T.Aflat4 m) = -E / (‖ξ‖ ^ 2 * T.Aflat4 m) := by grind
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by positivity : 0 < ‖ξ‖ ^ 2 * T.Aflat4 m)]
    calc |E| / (‖ξ‖ ^ 2 * T.Aflat4 m) ≤ ‖perp ξ‖ * ‖T.Glt m u -
          GM T m u‖ / (‖ξ‖ ^ 2 * T.Aflat4 m) :=
          div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)
      _ = ‖T.Glt m u - GM T m u‖ / (‖ξ‖ * T.Aflat4 m) := by
          rw [Tower.frame2D_facts_aux_norm_perp]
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

/-- Two-sided bounds on the rate of `log A_m`: between `Θ'/Θ - 1.84 epsUpTo σ_{m-1}` and
`Θ'/Θ + ∑ Ωᵢ sin(φᵢ - φ_m) + 1.84 epsUpTo σ_{m-1}`, for ordered angles and nonnegative clocks. -/
theorem logAgrad_rate_bounds (T : Tower.TowerData κ Pr) (m : ℕ) (eps : ℕ → ℝ) {S : Set ℝ} {u θ' : ℝ}
    (hξ : HasDerivWithinAt (T.xiN m) (-(ContinuousLinearMap.adjoint (T.Dlt m u) (T.xiN m u))) S u)
    (hΘ : HasDerivWithinAt (T.Theta m) θ' S u) (hΘ0 : T.Theta m u ≠ 0) (hN : 0 < T.N m)
    (h0 : T.xiN m u ≠ 0)
    (hjets : ∀ i < m, Tower.SiteJetBounds T eps i u) (heps : ∀ i < m, 0 ≤ eps i)
    (hσ : ∀ i < m, T.sigmaFlat i ≤ T.sigmaFlat (m - 1))
    (hφm : T.phiAng m u ∈ Ioo 0 Real.pi)
    (hang : ∀ i < m, T.xiN i u ≠ 0 ∧ T.phiAng i u ∈ Ioo 0 Real.pi ∧
      T.phiAng m u ≤ T.phiAng i u ∧ T.phiAng i u - T.phiAng m u ≤ Real.pi / 2)
    (hΩ : ∀ i < m, 0 ≤ T.Omega i u) :
    ∃ r, HasDerivWithinAt (fun s ↦ Real.log (T.Agrad m s)) r S u ∧
      θ' / T.Theta m u - 1.84 * epsUpTo eps m * T.sigmaFlat (m - 1) ≤ r ∧
      r ≤ θ' / T.Theta m u + (∑ i ∈ Finset.range m,
        T.Omega i u * Real.sin (T.phiAng i u - T.phiAng m u)) +
        1.84 * epsUpTo eps m * T.sigmaFlat (m - 1) := by
  have hder := logAgrad_hasDeriv T m hξ hΘ h0 hΘ0 hN
  refine ⟨_, hder, ?_⟩
  set w := unitVec (T.xi m u)
  have hxi : T.xi m u ≠ 0 := smul_ne_zero hN.ne' h0
  have hw1 : ‖w‖ = 1 := Tower.frame2D_facts_aux_unit_norm _ hxi
  set E := T.Dlt m u - DM T m u with hE
  have hE1 : ‖E‖ ≤ 1.84 * epsUpTo eps m * T.sigmaFlat (m - 1) :=
    ((site_coefficients_perturbed T eps m u hjets).1).trans
      (logAgrad_rate_bounds_aux_sum eps _ m _ heps hσ)
  have hsplit : classMGradient (deriv T.ψ u) (fun i ↦ OmegaS T i u)
      (fun i ↦ unitVec (T.xi i u)) m + E =
      T.Dlt m u := by
    rw [hE]; change DM T m u + (T.Dlt m u - DM T m u) = T.Dlt m u; abel
  have hframe : ∀ i < m, det2 w (unitVec (T.xi i u)) = Real.sin (T.phiAng i u - T.phiAng m u) ∧
      inner ℝ (unitVec (T.xi i u)) w = Real.cos (T.phiAng i u - T.phiAng m u) ∧
      ‖unitVec (T.xi i u)‖ = 1 :=
    fun i hi ↦ logAgrad_rate_bounds_aux_frame T i m u (hang i hi).1 h0 (hang i hi).2.1 hφm
  have hv : ∀ i < m, ‖unitVec (T.xi i u)‖ = 1 := fun i hi ↦ (hframe i hi).2.2
  have hord : ∀ i < m, 0 ≤ inner ℝ (unitVec (T.xi i u)) w ∧ 0 ≤ det2 w (unitVec (T.xi i u)) := by
    intro i hi
    obtain ⟨hd, hin, -⟩ := hframe i hi
    obtain ⟨-, -, h1, h2⟩ := hang i hi
    rw [hd, hin]
    exact ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h2,
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])⟩
  have hΩ' : ∀ i < m, 0 ≤ (fun i ↦ OmegaS T i u) i := fun i hi ↦ hΩ i hi
  obtain ⟨hlo, hhi⟩ := orr_rate_pointwise (deriv T.ψ u) (fun i ↦ OmegaS T i u)
      (fun i ↦ unitVec (T.xi i u)) m hv
    w hw1 E hΩ' hord
  rw [hsplit] at hlo hhi
  have hsum : (∑ i ∈ Finset.range m, (fun i ↦ OmegaS T i u) i * det2 w (unitVec (T.xi i u))) =
      ∑ i ∈ Finset.range m, T.Omega i u * Real.sin (T.phiAng i u - T.phiAng m u) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(hframe i (Finset.mem_range.1 hi)).1]; rfl
  rw [hsum] at hhi
  constructor <;> linarith

/-- The rate of `log |Θ_m|` is at most `|Ω_m| / A_m` times the model gradient part plus the jet
error `1.84 epsUpTo Λ`. -/
theorem logTheta_rate_bound (T : Tower.TowerData κ Pr) (m : ℕ) (eps : ℕ → ℝ) (u Λ : ℝ)
    (hΘ0 : T.Theta m u ≠ 0) (hxi : T.xi m u ≠ 0)
    (hjets : ∀ i < m, Tower.SiteJetBounds T eps i u) (heps : ∀ i < m, 0 ≤ eps i)
    (hA : ∀ i < m, T.Agrad i u ≤ Λ) :
    |(-(inner ℝ (perp (T.xi m u)) (T.Glt m u)) / ‖T.xi m u‖ ^ 2 * T.Omega m u) / T.Theta m u| ≤
      |T.Omega m u| / T.Agrad m u *
        ((∑ i ∈ Finset.range m, T.Agrad i u * |det2 (unitVec (T.xi m u)) (unitVec (T.xi i u))|) +
          1.84 * epsUpTo eps m * Λ) := by
  have h1 := feed_rate_pointwise (T.xi m u) (T.Glt m u) hxi (fun i ↦ T.Theta i u)
      (fun i ↦ T.xi i u) m
    (T.Omega m u)
  have hGM : (T.Glt m u - ∑ i ∈ Finset.range m, T.Theta i u • T.xi i u) =
      T.Glt m u - GM T m u := rfl
  have h2 : ‖T.Glt m u - GM T m u‖ ≤ 1.84 * epsUpTo eps m * Λ :=
    ((site_coefficients_perturbed T eps m u hjets).2).trans
      (logAgrad_rate_bounds_aux_sum eps _ m Λ heps hA)
  have hΘpos : 0 < |T.Theta m u| := abs_pos.2 hΘ0
  have hξpos : 0 < ‖T.xi m u‖ := norm_pos_iff.2 hxi
  have hApos : 0 < T.Agrad m u := mul_pos hΘpos hξpos
  have hAeq : T.Agrad m u = |T.Theta m u| * ‖T.xi m u‖ := rfl
  have hsum : (∑ i ∈ Finset.range m,
      |T.Theta i u| * ‖T.xi i u‖ * |det2 (unitVec (T.xi m u)) (unitVec (T.xi i u))|) =
      ∑ i ∈ Finset.range m, T.Agrad i u * |det2 (unitVec (T.xi m u)) (unitVec (T.xi i u))| := rfl
  rw [hGM, hsum] at h1
  set B := ∑ i ∈ Finset.range m, T.Agrad i u * |det2 (unitVec (T.xi m u)) (unitVec (T.xi i u))|
  have hΩ0 : 0 ≤ |T.Omega m u| / ‖T.xi m u‖ := div_nonneg (abs_nonneg _) hξpos.le
  have h3 : |-(inner ℝ (perp (T.xi m u)) (T.Glt m u)) / ‖T.xi m u‖ ^ 2 * T.Omega m u| ≤
      |T.Omega m u| / ‖T.xi m u‖ * (B + 1.84 * epsUpTo eps m * Λ) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hΩ0)
  rw [abs_div, div_le_iff₀ hΘpos, hAeq]
  calc |-(inner ℝ (perp (T.xi m u)) (T.Glt m u)) / ‖T.xi m u‖ ^ 2 * T.Omega m u|
      ≤ |T.Omega m u| / ‖T.xi m u‖ * (B + 1.84 * epsUpTo eps m * Λ) := h3
    _ = |T.Omega m u| / (|T.Theta m u| * ‖T.xi m u‖) * (B + 1.84 * epsUpTo eps m * Λ) *
        |T.Theta m u| := by
      grind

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

/-- The rate of the relative angle `δ_j` splits as `M + C + O`. The shear part `M` is the change of
the `Ωᵢ sin^2` terms and is nonpositive, the common error `C` is at most `2 (1.84 epsUpTo σ) δ_j`,
and the newest error `O` at most `ε_j σ_j`. -/
theorem delta_rate_bounds (T : Tower.TowerData κ Pr) (j : ℕ) (eps : ℕ → ℝ) {S : Set ℝ} {u : ℝ}
    (hξ : HasDerivWithinAt (T.xiN j) (-(ContinuousLinearMap.adjoint (T.Dlt j u) (T.xiN j u))) S u)
    (hξ' : HasDerivWithinAt (T.xiN (j + 1))
      (-(ContinuousLinearMap.adjoint (T.Dlt (j + 1) u) (T.xiN (j + 1) u))) S u)
    (hsplit : T.Dlt (j + 1) u = T.Dlt j u + fderiv ℝ (T.uL j u) 0)
    (hjets : ∀ i ≤ j, Tower.SiteJetBounds T eps i u) (heps : ∀ i ≤ j, 0 ≤ eps i)
    (hσ : ∀ i < j, T.sigmaFlat i ≤ T.sigmaFlat (j - 1))
    (hφ : ∀ i ≤ j + 1, T.xiN i u ≠ 0 ∧ T.phiAng i u ∈ Ioo 0 Real.pi)
    (hord : T.phiAng (j + 1) u ≤ T.phiAng j u ∧
      ∀ i < j, T.phiAng j u ≤ T.phiAng i u ∧ T.phiAng i u - T.phiAng (j + 1) u ≤ Real.pi / 2)
    (hΩ : ∀ i ≤ j, 0 ≤ T.Omega i u) :
    ∃ r M C O : ℝ, HasDerivWithinAt (T.delta j) r S u ∧ r = M + C + O ∧
      M = (∑ i ∈ Finset.range j, T.Omega i u *
            (Real.sin (T.phiAng i u - T.phiAng j u) ^ 2 -
              Real.sin (T.phiAng i u - T.phiAng (j + 1) u) ^ 2)) -
          T.Omega j u * Real.sin (T.phiAng j u - T.phiAng (j + 1) u) ^ 2 ∧
      M ≤ 0 ∧
      |C| ≤ 2 * (1.84 * epsUpTo eps j * T.sigmaFlat (j - 1)) * (T.phiAng j u - T.phiAng (j + 1) u) ∧
      |O| ≤ eps j * T.sigmaFlat j := by
  obtain ⟨h0j, hφj⟩ := hφ j (by omega)
  obtain ⟨h0j1, hφj1⟩ := hφ (j + 1) le_rfl
  obtain ⟨hfj, hvj, hwj⟩ := delta_rate_bounds_aux_frame T j u h0j
  obtain ⟨hfj1, hvj1, hwj1⟩ := delta_rate_bounds_aux_frame T (j + 1) u h0j1
  set wj := unitVec (T.xiN j u)
  set wj1 := unitVec (T.xiN (j + 1) u)
  set a := deriv T.ψ u
  set Ωv : ℕ → ℝ := fun i ↦ OmegaS T i u
  set v : ℕ → R2 := fun i ↦ unitVec (T.xi i u) with hv
  set Ec := T.Dlt j u - DM T j u with hEc
  set Pj := ContinuousLinearMap.smulRight (innerSL ℝ (v j)) (perp (v j)) with hPj
  set Eo := fderiv ℝ (T.uL j u) 0 - Ωv j • Pj with hEo
  have hDM : DM T j u = classMGradient a Ωv v j := rfl
  have hDj : T.Dlt j u = classMGradient a Ωv v j + Ec := by rw [hEc, hDM]; abel
  have hsucc : classMGradient a Ωv v (j + 1) = classMGradient a Ωv v j + Ωv j • Pj := by
    unfold classMGradient; rw [Finset.sum_range_succ, hPj]; abel
  have hDj1 : T.Dlt (j + 1) u = classMGradient a Ωv v (j + 1) + (Ec + Eo) := by
    rw [hsplit, hsucc, hEo, hDj]; abel
  have hEc1 : ‖Ec‖ ≤ 1.84 * epsUpTo eps j * T.sigmaFlat (j - 1) :=
    ((site_coefficients_perturbed T eps j u (fun i hi ↦ hjets i hi.le)).1).trans
      (logAgrad_rate_bounds_aux_sum eps _ j _ (fun i hi ↦ heps i hi.le) hσ)
  have hEo1 : ‖Eo‖ ≤ eps j * T.sigmaFlat j := by
    have h := (hjets j le_rfl).vel
    have hP : Pj = ContinuousLinearMap.smulRight (innerSL ℝ (‖T.xi j u‖⁻¹ • T.xi j u))
        (perp (‖T.xi j u‖⁻¹ • T.xi j u)) := by
      rw [hPj, hv]; simp only [unitVec, one_div]
    rw [hEo, hP]; exact h
  have hslit : T.zc j u * (starRingEnd ℂ) (T.zc (j + 1) u) ∈ Complex.slitPlane := by
    obtain ⟨harg, -, -⟩ := relAngle_eq_sub (T.xiN j u) (T.xiN (j + 1) u) h0j h0j1 hφj hφj1
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, mul_ne_zero (lab_angle_of_tilt_aux_ne _ h0j)
        ((map_ne_zero _).2 (lab_angle_of_tilt_aux_ne _ h0j1))⟩
    show Complex.arg (T.zc j u * (starRingEnd ℂ) (T.zc (j + 1) u)) ≠ Real.pi
    have : Complex.arg (T.zc j u * (starRingEnd ℂ) (T.zc (j + 1) u)) =
        T.phiAng j u - T.phiAng (j + 1) u := harg
    rw [this]; linarith [hφj.2, hφj1.1]
  obtain ⟨hder, -⟩ := angle_rates T j hξ hξ' h0j h0j1
  have hder := hder hslit
  have hid := consec_rate_identity a Ωv v j Ec Eo wj wj1 hwj hwj1
  rw [← hDj, ← hDj1] at hid
  have hdet : ∀ i ≤ j, det2 wj (v i) = Real.sin (T.phiAng i u - T.phiAng j u) ∧
      det2 wj1 (v i) = Real.sin (T.phiAng i u - T.phiAng (j + 1) u) := by
    intro i hi
    obtain ⟨h0i, hφi⟩ := hφ i (by omega)
    obtain ⟨d1, -, -⟩ := logAgrad_rate_bounds_aux_frame T i j u h0i h0j hφi hφj
    obtain ⟨d2, -, -⟩ := logAgrad_rate_bounds_aux_frame T i (j + 1) u h0i h0j1 hφi hφj1
    rw [hvj] at d1; rw [hvj1] at d2
    exact ⟨d1, d2⟩
  set M := (∑ i ∈ Finset.range j, T.Omega i u *
      (Real.sin (T.phiAng i u - T.phiAng j u) ^ 2 -
        Real.sin (T.phiAng i u - T.phiAng (j + 1) u) ^ 2)) -
    T.Omega j u * Real.sin (T.phiAng j u - T.phiAng (j + 1) u) ^ 2 with hM
  set C := inner ℝ wj1 (Ec (perp wj1)) - inner ℝ wj (Ec (perp wj))
  set O := inner ℝ wj1 (Eo (perp wj1))
  have hM' : ((∑ i ∈ Finset.range j, Ωv i * (det2 wj (v i) ^ 2 - det2 wj1 (v i) ^ 2)) -
      Ωv j * det2 wj1 (v j) ^ 2) = M := by
    rw [hM, (hdet j le_rfl).2]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨d1, d2⟩ := hdet i (Finset.mem_range.1 hi).le
        rw [d1, d2]
        rfl
  refine ⟨_, M, C, O, hder, ?_, rfl, ?_, ?_, ?_⟩
  · rw [← hM', ← hid]; ring
  · have h := (consec_classM_bounds (fun i ↦ T.Omega i u) (fun i ↦
        Real.sin (T.phiAng i u - T.phiAng j u))
      (fun i ↦ Real.sin (T.phiAng i u - T.phiAng (j + 1) u)) j
        (Real.sin (T.phiAng j u - T.phiAng (j + 1) u))
      hΩ ?_).1
    · exact h
    · intro i hi
      obtain ⟨h1, h2⟩ := hord.2 i hi
      have hlo : 0 ≤ T.phiAng i u - T.phiAng j u := by linarith
      constructor
      · exact Real.sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [Real.pi_pos, hord.1])
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2
            (by linarith [hord.1])
  · have h := common_error_bound Ec (T.phiAng j u) (T.phiAng (j + 1) u)
    rw [← hfj, ← hfj1] at h
    have hnn : 0 ≤ T.phiAng j u - T.phiAng (j + 1) u := by linarith [hord.1]
    rw [abs_of_nonneg hnn] at h
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right hEc1 hnn
    nlinarith
  · exact (delta_rate_bounds_aux_inner_le Eo wj1 hwj1).trans hEo1

end TowerData

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- The inputs of Theorem R for stage `k` up to time `t`: the run, the base, the stage state,
Hypothesis H1 for the own layers, the stage PDE facts and well-formed backgrounds, the jet bounds
with their error budgets, the class facts, and the stage condition on `[T.t k, t)` and at the
parking time. -/
structure RInputs (T₀ T : Tower.TowerData κ Pr) (k : ℕ) (c : ControlMember flatScheme) (βnext t : ℝ)
    (Cg Cε : ℝ → ℝ) (C : ℕ → ℝ) : Prop where
  /-- The stage index is at least `1`. -/
  hk : 1 ≤ k
  /-- `T` is a partial run of stage `k` up to `t`. -/
  run : Tower.IsPartialRun T₀ T k c βnext t
  /-- The base satisfies `BaseOK`. -/
  base : T.BaseOK
  /-- The stage state holds. -/
  state : T.State Cg k
  /-- Hypothesis H1 holds for each layer at its own stage time. -/
  H1own : ∀ m, 1 ≤ m → m ≤ k → T.H1m m (C m) (T.t m)
  /-- The stage PDE facts hold on `[T.t k, t)`. -/
  pde : ∀ s ∈ Ico (T.t k) t, Tower.StagePDE Cg T k s
  /-- The backgrounds at `t` are well formed with `Aflat ≥ 1`. -/
  wfAt : ∀ m, 1 ≤ m → m ≤ k → (T.bg m t).WellFormed ∧ 1 ≤ (T.bg m t).Aflat
  /-- The site jet bounds hold after each stage with errors `epsJ`. -/
  jets : ∀ i, i ≤ k → ∀ s ∈ Icc (T.t i) t, Tower.SiteJetBounds T (T.epsJ Cε) i s
  /-- The jet errors satisfy the budget `Abs10UpTo`. -/
  abs : Abs10UpTo (k + 1) (T.epsJ Cε) (fun j ↦ Real.exp (-0.05) * T₀.psi0Sched j)
  /-- The linearised H2 budget holds for the older layers. -/
  linH2 : ∀ m, 2 ≤ m → m ≤ k →
    T.epsJ Cε (m - 1) * T.sigmaFlat (m - 1) *
        (Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.varsigma j) *
      (2 + 3 * (Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.varsigma j) *
        (1 + 6.7 * T.sigmaFlat (m - 1))) ≤ 2e-3
  /-- The class facts hold up to `t`. -/
  cls : ClassFacts T k t
  /-- The stage condition holds on `[T.t k, t)`. -/
  weak : ∀ s ∈ Ico (T.t k) t, Tower.StageCond T₀ T k s
  /-- The stage condition holds at the parking time `T.t k`. -/
  park : Tower.StageCond T₀ T k (T.t k)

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

/-- The Theorem R inputs force `κ > 0`. -/
theorem RInputs.prelim_aux_kpos {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) : 0 < κ :=
  H.state.1.toStateCore.kappa_pos

/-- The planar inputs of Theorem R give the shared core `RInputsCore`. -/
theorem RInputs.toCore {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) : RInputsCore T₀ T k t := by
  obtain ⟨hψ, -, hrat, -, -, -, -, -, -, hρ, hς⟩ := schedule_sizes T k Cg H.state
  obtain ⟨hagree, -⟩ := isPartialRun_pins T₀ T k c βnext t H.run
  exact ⟨H.hk, H.state.1.toStateCore, fun i hi ↦ (hagree.times i hi).1,
    fun m hm t' ht' ↦ (H.state.1.S4_grad m hm t' ht').1, hψ, hrat, hρ, hς, H.cls, H.weak⟩

/-- `RInputsCore.prelim_aux_times` for the full Theorem R inputs. -/
theorem RInputs.prelim_aux_times {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    (∀ i, i ≤ k → T.t i = T₀.t i) ∧ (∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j) ∧ T.t k ≤ t ∧
      (∀ i j, i < j → j ≤ k → T.t i < T.t j) :=
  H.toCore.prelim_aux_times

/-- `RInputsCore.prelim_aux_carried` for the full Theorem R inputs. -/
theorem RInputs.prelim_aux_carried {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ s ∈ Ico (T.t k) t, ∀ m, m + 1 ≤ k →
      (Real.exp (-(1e-6 : ℝ)) ≤ T.Agrad m s / T.Aflat m ∧
        T.Agrad m s / T.Aflat m ≤ Real.exp 0.123) ∧
      T.tauTilt m s ≤ 0.312 * T.psi0 (m + 1) ∧ (1 ≤ m → 0 ≤ T.tauTilt m s) ∧
      (2.12 ≤ T.clock m s ∧ T.clock m s ≤ 2.467) ∧
      (0.1538 * T.psi0 (m + 1) ≤ T.delta m s ∧ T.delta m s ≤ 0.312 * T.psi0 (m + 1)) :=
  H.toCore.prelim_aux_carried

/-- `RInputsCore.prelim_aux_theta_ne` for the full Theorem R inputs. -/
theorem RInputs.prelim_aux_theta_ne {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm : m + 1 ≤ k)
    (s : ℝ) (hs : s ∈ Ico (T.t k) t) : ∀ u ∈ Icc (T.t m) s, T.Theta m u ≠ 0 ∧ T.xi m u ≠ 0 :=
  H.toCore.prelim_aux_theta_ne m hm s hs

/-- A tilt of size below `π/2` puts the angle above `-π/2`. -/
theorem RInputs.prelim_aux_phi (T : Tower.TowerData κ Pr) (m : ℕ) (s : ℝ) (h0 : T.xiN m s ≠ 0)
    (hτ : |T.tauTilt m s| < Real.pi / 2) : -(Real.pi / 2) < T.phiAng m s := by
  have h := (lab_angle_of_tilt (T.xiN m s) h0 hτ).1
  have hτ' := (abs_lt.1 hτ).1
  change -(Real.pi / 2) < Complex.arg (T.zc m s)
  unfold Tower.TowerData.zc
  unfold Tower.TowerData.tauTilt Tower.TowerData.zc at hτ'
  rw [h]; linarith [Real.pi_pos]

/-- During the stage every layer up to `k` has a kinematic recipe with a well-formed background and
`Aflat ≥ 1`. -/
theorem RInputs.prelim_aux_kinWF {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ u ∈ Icc (T.t k) t, ∀ m, 1 ≤ m → m ≤ k →
      ∃ R : RecipeKin κ (T.P m).M (T.bg m u), T.IsKinOn m u R ∧ (T.bg m u).WellFormed ∧
      1 ≤ (T.bg m u).Aflat := by
  intro u hu m hm1 hmk
  rcases lt_or_eq_of_le hu.2 with hlt | heq
  · obtain ⟨⟨R, hK, -, K, hS4, hG, -⟩, -⟩ := H.pde u ⟨hu.1, hlt⟩ m hm1 hmk
    exact ⟨R, hK, hS4.wf, hG.Aflat.1⟩
  · subst heq
    obtain ⟨-, -, -, -, -, -, hkin⟩ := isPartialRun_pins T₀ T k c βnext u H.run
    obtain ⟨R, hK⟩ := hkin m hm1 (by omega)
    exact ⟨R, hK, (H.wfAt m hm1 hmk).1, (H.wfAt m hm1 hmk).2⟩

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

/-- `RInputsCore.prelim` for the full Theorem R inputs. -/
theorem RInputs.prelim {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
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
          T.tauTilt m s ≤ 0.314 * T.psi0 (m + 1))) :=
  H.toCore.prelim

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

/-- The amplitude chain below stage `k`: the amplitudes sum to `(1 + 2e-5) A_{k-1}`, each is at most
`A_{k-1}`, `σ_{k-2} ≤ 1e-5 σ_{k-1}`, and `σ_{k-1}^2 = κ A_{k-1}`. -/
theorem RInputs.leverWindow_aux_chain (T : Tower.TowerData κ Pr) (k : ℕ) (hk : 1 ≤ k)
    (hS : T.StateRed k) :
    (∑ i ∈ Finset.range k, T.Aflat i ≤ (1 + 2e-5) * T.Aflat (k - 1)) ∧
    (∀ i, i + 1 ≤ k → T.Aflat i ≤ T.Aflat (k - 1)) ∧
    (2 ≤ k → T.sigmaFlat (k - 2) ≤ 1e-5 * T.sigmaFlat (k - 1)) ∧ 0 < T.sigmaFlat (k - 1) ∧
    T.sigmaFlat (k - 1) ^ 2 = κ * T.Aflat (k - 1) := by
  have hκ : 0 < κ := hS.toStateCore.kappa_pos
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := aflat_chain_last T k hk hS.toStateCore
  exact ⟨h1, h2, h3, h4, h5⟩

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

/-- The window of the lever. Before the manoeuvre the gradient amplitude of the newest layer stays
within `e^{±0.0066}` of flat, and at the manoeuvre `𝔄_man` lies between `e^{-1e-6} 𝔄_k` and
`e^{0.0066} 𝔄_k`. -/
theorem RInputs.leverWindow {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    (∀ u ∈ Icc (T.t k) (min t (T.manStart (k + 1))),
      Real.exp (-0.0066) ≤ T.Agrad k u / T.Aflat k ∧ T.Agrad k u / T.Aflat k ≤ Real.exp 0.0066) ∧
    (T.manStart (k + 1) ≤ t →
      Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ T.frakAman k ∧
      T.frakAman k ≤ Real.exp 0.0066 * T.frakA k) := by
  obtain ⟨hagree, -, htk₀, hman₀, -, -, hkinW⟩ := isPartialRun_pins _ _ _ _ _ _ H.run
  have hR : T.StateRed k := H.state.1
  have hk : 1 ≤ k := H.hk
  have httk : T.t k = T₀.t k := (hagree.times k le_rfl).1
  have htk : T.t k ≤ t := by rw [httk]; exact htk₀
  have hman : T.t k < T.manStart (k + 1) := by rw [httk]; exact hman₀
  have hκ : 0 < κ := H.prelim_aux_kpos
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have htIn : T.tIn k ≤ T.t k := htmono (k - 1) k (by omega) le_rfl
  have hAf4eq : (T.bg k t).Aflat = T.Aflat4 k := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left (htIn.trans htk)]
  obtain ⟨hwf, hAf1⟩ := H.wfAt k hk le_rfl
  have hA4 : 0 < T.Aflat4 k := by rw [← hAf4eq]; linarith
  obtain ⟨R, hK⟩ := hkinW k hk (by omega)
  obtain ⟨hTξ, -, _⟩ := xiN_transport T k hk t R hK hwf
  obtain ⟨-, -, -, -, hode⟩ := amp_ode T k hk hκ hA4 t R hK hwf
  obtain ⟨-, -, hAc, -⟩ := reduced_continuity T k hk hκ hA4 t R hK hwf
  have hramp := hR.ramp_end k hk le_rfl
  obtain ⟨hψ, -, -, -, hpre⟩ := RInputs.prelim H
  have hρ := (schedule_sizes T k Cg H.state).2.2.2.2.2.2.2.2.2.1
  obtain ⟨hAsum, hAle, hσstep, hσpos, hσsq⟩ := RInputs.leverWindow_aux_chain T k hk hR
  obtain ⟨-, hσmono, hσsum⟩ := aflat_chain T k hR.toStateCore
  have hApos := hR.Aflat_pos
  have heps0 : ∀ i ≤ k, 0 ≤ T.epsJ Cε i := fun i hi ↦ (H.abs.2.1 i (by omega)).1
  have hεk : 0 ≤ epsUpTo (T.epsJ Cε) k ∧ epsUpTo (T.epsJ Cε) k ≤ 1e-8 := by
    obtain ⟨h0, h1, h2⟩ := epsUpTo_le _ _ (k + 1) H.abs k (by omega)
    exact ⟨h0, h1.trans h2⟩
  set σ := T.sigmaFlat (k - 1) with hσdef
  have hψk := hψ k hk le_rfl
  set HI := σ * (0.826 * T.psi0 k + 1e-7) with hHI
  set LO := σ * 2e-8 with hLO
  have hrate : ∀ s, T.t k < s → s < t → s ≤ T.manStart (k + 1) →
      ∃ r, HasDerivAt (fun s ↦ Real.log (T.Agrad k s)) r s ∧ -LO ≤ r ∧ r ≤ HI := by
    intro s hs1 hs2 hs3
    have hsI : s ∈ Ico (T.t k) t := ⟨hs1.le, hs2⟩
    have hsJ : s ∈ Icc (T.tIn k) t := ⟨htIn.trans hs1.le, hs2.le⟩
    have hws := H.weak s hsI
    obtain ⟨hnz, hτ0, hfan⟩ := hpre s hsI
    have hτk : T.tauTilt k s = 0 := hτ0 hs3
    obtain ⟨hang, hτ⟩ := hfan (by rw [hτk, abs_zero]; exact mul_nonneg (by norm_num) hψk.1.le)
    have hWc : ∀ i, i + 1 ≤ k → T.WindowsBcore i (T.tIn i) s := by
      intro i hi
      by_cases h2 : i + 2 ≤ k
      · exact (hws.1 i h2).toWindowsBcore
      · exact hws.2.1 i (by omega)
    have htis : ∀ i, i ≤ k → T.t i ≤ s := fun i hi ↦ (htmono i k hi le_rfl).trans hs1.le
    have htIns : ∀ i, i ≤ k → T.tIn i ≤ s :=
      fun i hi ↦ (htmono (i - 1) k (by omega) le_rfl).trans hs1.le
    have hgrad : ∀ i, i + 1 ≤ k → T.Agrad i s ≤ Real.exp 0.123 * T.Aflat i := by
      intro i hi
      have h := ((hWc i hi).grad s ⟨htIns i (by omega), le_rfl⟩ (htis i (by omega))).2
      exact (div_le_iff₀ (hApos i (by omega))).1 h
    have hclk : ∀ i, i + 1 ≤ k → 0 < T.Omega i s ∧
        T.Omega i s ≤ 2.467 * Real.exp 0.0615 * T.sigmaFlat i := by
      intro i hi
      have hc := (hWc i hi).clock s ⟨htIns i (by omega), le_rfl⟩ (htis (i + 1) hi)
      obtain ⟨_, hΩ, hΩle⟩ := RInputs.leverWindow_aux_clock T i s hc
      have hg :=
        ((hWc i hi).grad (T.t (i + 1)) ⟨htmono (i - 1) (i + 1) (by omega) hi, htis (i + 1) hi⟩
        (htmono i (i + 1) (by omega) hi)).2
      have hS2le := RInputs.leverWindow_aux_sigmaS2 T i hκ (hApos i (by omega)) hg
      exact ⟨hΩ,
          hΩle.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hS2le (by norm_num))⟩
    have hlev : Real.exp (-(1e-6 : ℝ)) ≤ T.Agrad k s / T.Aflat k :=
      (hws.2.2.2.2.1 s ⟨by rw [← httk]; exact hs1.le, le_rfl⟩).1
    obtain ⟨hΩk0, hΩk⟩ := H.cls.leverClock s ⟨hs1.le, hs2.le⟩
    have h30 : (3.0 : ℝ) = 3 := by norm_num
    rw [h30] at hΩk
    obtain ⟨hξN0, hξ0, hΘ0⟩ := hnz k le_rfl
    have hjets : ∀ i < k, Tower.SiteJetBounds T (T.epsJ Cε) i s := fun i hi ↦
      H.jets i hi.le s ⟨htis i hi.le, hs2.le⟩
    have heps : ∀ i < k, 0 ≤ T.epsJ Cε i := fun i hi ↦ heps0 i hi.le
    have hσ' : ∀ i < k, T.sigmaFlat i ≤ T.sigmaFlat (k - 1) :=
      fun i hi ↦ hσmono i (k - 1) (by omega) (by omega)
    obtain ⟨hΘd, -⟩ := hode s ⟨by linarith, hs2⟩
    have hφk := (hang k le_rfl)
    have hangs : ∀ i < k, T.xiN i s ≠ 0 ∧ T.phiAng i s ∈ Ioo 0 Real.pi ∧
        T.phiAng k s ≤ T.phiAng i s ∧ T.phiAng i s - T.phiAng k s ≤ Real.pi / 2 := by
      intro i hi
      obtain ⟨hφi, hφi', -⟩ := hang i hi.le
      obtain ⟨hτlo, hτhi⟩ := hτ i hi
      have hψi := hψ (i + 1) (by omega) hi
      refine ⟨(hnz i hi.le).1, hφi, ?_, ?_⟩
      · rw [hφi', hφk.2.1, hτk]; linarith
      · rw [hφi', hφk.2.1, hτk]; linarith [Real.pi_gt_three]
    have hΩs : ∀ i < k, 0 ≤ T.Omega i s := fun i hi ↦ (hclk i hi).1.le
    obtain ⟨r, hr, hrlo, hrhi⟩ := logAgrad_rate_bounds T k (T.epsJ Cε) (S := Icc (T.tIn k) t)
      (hTξ s hsJ) hΘd.hasDerivWithinAt hΘ0 (amp_ode_aux_N_pos T k) hξN0 hjets heps hσ'
        hφk.1 hangs hΩs
    set Λ := Real.exp 0.123 * T.Aflat (k - 1) with hΛ
    have hAΛ : ∀ i < k, T.Agrad i s ≤ Λ := fun i hi ↦
      (hgrad i hi).trans (mul_le_mul_of_nonneg_left (hAle i hi) (Real.exp_pos _).le)
    have hΘrate := logTheta_rate_bound T k (T.epsJ Cε) s Λ hΘ0 hξ0 hjets heps hAΛ
    have hlev' : Real.exp (-(1e-6 : ℝ)) * T.Aflat k ≤ T.Agrad k s :=
      (le_div_iff₀ (hApos k le_rfl)).1 hlev
    have hsumA : ∑ i ∈ Finset.range k,
        T.Agrad i s * |det2 (unitVec (T.xi k s)) (unitVec (T.xi i s))| ≤
        Real.exp 0.123 * ((1 + 2e-5) * T.Aflat (k - 1)) := by
      calc ∑ i ∈ Finset.range k, T.Agrad i s * |det2 (unitVec (T.xi k s)) (unitVec (T.xi i s))|
          ≤ ∑ i ∈ Finset.range k, Real.exp 0.123 * T.Aflat i := Finset.sum_le_sum fun i hi ↦ by
            have hi' := Finset.mem_range.1 hi
            have hd : |det2 (unitVec (T.xi k s)) (unitVec (T.xi i s))| ≤ 1 := by
              refine (Tower.abs_det2_le _ _).trans ?_
              rw [Tower.frame2D_facts_aux_unit_norm _ hξ0,
                  Tower.frame2D_facts_aux_unit_norm _ (hnz i hi'.le).2.1]
              norm_num
            have hA0 : 0 ≤ T.Agrad i s := mul_nonneg (abs_nonneg _) (norm_nonneg _)
            have h1 := mul_le_mul_of_nonneg_left hd hA0
            have h2 := hgrad i hi'
            rw [mul_one] at h1
            exact h1.trans h2
        _ = Real.exp 0.123 * ∑ i ∈ Finset.range k, T.Aflat i := by rw [Finset.mul_sum]
        _ ≤ Real.exp 0.123 * ((1 + 2e-5) * T.Aflat (k - 1)) :=
            mul_le_mul_of_nonneg_left hAsum (Real.exp_pos _).le
    have he123 : Real.exp 0.123 ≤ 1.1403 := by cega
    have hρk := hρ k hk le_rfl
    have hAkk : T.Aflat k = T.rho k * T.Aflat (k - 1) := by
      rw [Tower.TowerData.rho, div_mul_cancel₀ _ (hApos (k - 1) (by omega)).ne']
    have hσk : T.sigmaFlat k = Real.sqrt (T.rho k) * σ := by
      rw [hσdef]; unfold Tower.TowerData.sigmaFlat
      rw [hAkk, show κ * (T.rho k * T.Aflat (k - 1)) = T.rho k * (κ * T.Aflat (k - 1)) by ring,
        Real.sqrt_mul (by linarith)]
    have hsqrtρ : (500000000000 : ℝ) ≤ Real.sqrt (T.rho k) := by
      apply Real.le_sqrt_of_sq_le
      have h25 : ((500000000000 : ℝ)) ^ 2 = 250000000000000000000000 := by norm_num
      rw [h25]; linarith [hρk]
    have hΘpart : |T.Omega k s| / T.Agrad k s *
        ((∑ i ∈ Finset.range k, T.Agrad i s * |det2 (unitVec (T.xi k s)) (unitVec (T.xi i s))|) +
          1.84 * epsUpTo (T.epsJ Cε) k * Λ) ≤ σ * 7e-12 := by
      have hnum : (∑ i ∈ Finset.range k,
          T.Agrad i s * |det2 (unitVec (T.xi k s)) (unitVec (T.xi i s))|) +
          1.84 * epsUpTo (T.epsJ Cε) k * Λ ≤ 1.1404 * T.Aflat (k - 1) := by
        rw [hΛ]
        have hA0 := (hApos (k - 1) (by omega)).le
        have hA1 : 0 ≤ (1 + 2e-5) * T.Aflat (k - 1) := by positivity
        have h1 := mul_le_mul_of_nonneg_right he123 hA1
        have h2 : 1.84 * epsUpTo (T.epsJ Cε) k * (Real.exp 0.123 * T.Aflat (k - 1)) ≤
            1.84 * 1e-8 * (1.1403 * T.Aflat (k - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hεk.2 (by norm_num))
            (mul_le_mul_of_nonneg_right he123 hA0)
            (by positivity) (by norm_num)
        linarith
      have hΩA : |T.Omega k s| / T.Agrad k s ≤
          3 * T.sigmaFlat k / (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) := by
        rw [abs_of_nonneg hΩk0]
        exact div_le_div₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hΩk
          (mul_pos (Real.exp_pos _) (hApos k le_rfl)) hlev'
      have hnn2 : 0 ≤ (∑ i ∈ Finset.range k,
          T.Agrad i s * |det2 (unitVec (T.xi k s)) (unitVec (T.xi i s))|) +
          1.84 * epsUpTo (T.epsJ Cε) k * Λ := by
        refine add_nonneg (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          (abs_nonneg _)) ?_
        exact mul_nonneg (mul_nonneg (by norm_num) hεk.1)
            (mul_nonneg (Real.exp_pos _).le (hApos _ (by omega)).le)
      have hexp6 : (Real.exp (-(1e-6 : ℝ)))⁻¹ ≤ 1.000002 := by cega
      calc |T.Omega k s| / T.Agrad k s *
            ((∑ i ∈ Finset.range k, T.Agrad i s * |det2 (unitVec (T.xi k s))
              (unitVec (T.xi i s))|) +
              1.84 * epsUpTo (T.epsJ Cε) k * Λ)
          ≤ (3 * T.sigmaFlat k / (Real.exp (-(1e-6 : ℝ)) * T.Aflat k)) *
            (1.1404 * T.Aflat (k - 1)) :=
            mul_le_mul hΩA hnum hnn2
              (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
                (mul_pos (Real.exp_pos _) (hApos k le_rfl)).le)
        _ = 3 * 1.1404 * (Real.exp (-(1e-6 : ℝ)))⁻¹ * (σ / Real.sqrt (T.rho k)) := by
            have hρ0 : (0 : ℝ) < T.rho k := by linarith
            have hA0 : T.Aflat (k - 1) ≠ 0 := (hApos (k - 1) (by omega)).ne'
            have he0 : Real.exp (-(1e-6 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
            set q := Real.sqrt (T.rho k)
            have hq0 : q ≠ 0 := (Real.sqrt_pos.2 hρ0).ne'
            have hqq : q * q = T.rho k := Real.mul_self_sqrt hρ0.le
            rw [hσk, hAkk, ← hqq]
            field_simp
        _ ≤ 3 * 1.1404 * 1.000002 * (σ / 500000000000) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hexp6 (by norm_num)) _ (by positivity)
                (by positivity)
            exact div_le_div_of_nonneg_left hσpos.le (by norm_num) hsqrtρ
        _ = (3 * 1.1404 * 1.000002 / 500000000000) * σ := by ring
        _ ≤ 7e-12 * σ := mul_le_mul_of_nonneg_right (by norm_num) hσpos.le
        _ = σ * 7e-12 := by ring
    have hΘabs : |(-(inner ℝ (perp (T.xi k s)) (T.Glt k s)) / ‖T.xi k s‖ ^ 2 * T.Omega k s) /
        T.Theta k s| ≤ σ * 7e-12 :=
      hΘrate.trans hΘpart
    obtain ⟨hΘlo, hΘhi⟩ := abs_le.1 hΘabs
    have he0615 : Real.exp 0.0615 ≤ 1.0656 := by cega
    have hstretch : ∑ i ∈ Finset.range k, T.Omega i s * Real.sin (T.phiAng i s - T.phiAng k s) ≤
        σ * (0.826 * T.psi0 k + 5.8e-8) := by
      have hterm : ∀ i ∈ Finset.range k, T.Omega i s * Real.sin (T.phiAng i s - T.phiAng k s) ≤
          (2.467 * 1.0656 * 0.314) * (T.sigmaFlat i * T.psi0 (i + 1)) := by
        intro i hi
        have hi' := Finset.mem_range.1 hi
        obtain ⟨_, hφi', -⟩ := hang i hi'.le
        obtain ⟨hτlo, hτhi⟩ := hτ i hi'
        have hdiff : T.phiAng i s - T.phiAng k s = T.tauTilt i s := by rw [hφi', hφk.2.1, hτk]; ring
        rw [hdiff]
        have hψi := hψ (i + 1) (by omega) hi'
        have hτnn : 0 ≤ T.tauTilt i s := by linarith
        have hsin : Real.sin (T.tauTilt i s) ≤ 0.314 * T.psi0 (i + 1) :=
          (Real.sin_le hτnn).trans hτhi
        have hsin0 : 0 ≤ Real.sin (T.tauTilt i s) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hτnn (by linarith [Real.pi_gt_three])
        obtain ⟨_, hΩi⟩ := hclk i hi'
        have hσi0 : 0 ≤ T.sigmaFlat i := Real.sqrt_nonneg _
        calc T.Omega i s * Real.sin (T.tauTilt i s) ≤ (2.467 * Real.exp 0.0615 * T.sigmaFlat i) *
              (0.314 * T.psi0 (i + 1)) :=
              mul_le_mul hΩi hsin hsin0 (by positivity)
          _ ≤ (2.467 * 1.0656 * T.sigmaFlat i) * (0.314 * T.psi0 (i + 1)) := by
              apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) hψi.1.le)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he0615 (by norm_num)) hσi0
          _ = (2.467 * 1.0656 * 0.314) * (T.sigmaFlat i * T.psi0 (i + 1)) := by ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hts := RInputs.leverWindow_aux_tiltsum T.sigmaFlat T.psi0 k hk
          (fun i ↦ Real.sqrt_nonneg _)
        (fun i h1 h2 ↦ ⟨(hψ i h1 h2).1.le, (hψ i h1 h2).2⟩)
        (fun hk2 ↦ by
          have := hσsum (k - 1) (by omega) (by omega);
              rwa [show k - 1 - 1 = k - 2 by omega] at this)
        hσstep
      rw [← hσdef] at hts
      have h1 := mul_le_mul_of_nonneg_left hts (by norm_num : (0 : ℝ) ≤ 2.467 * 1.0656 * 0.314)
      have h2 : (2.467 * 1.0656 * 0.314) * (σ * (T.psi0 k + 7e-8)) ≤
          σ * (0.826 * T.psi0 k + 5.8e-8) := by
        have e1 : (2.467 * 1.0656 * 0.314) * (σ * (T.psi0 k + 7e-8)) =
            σ * ((2.467 * 1.0656 * 0.314) * T.psi0 k + (2.467 * 1.0656 * 0.314) * 7e-8) := by ring
        rw [e1]
        apply mul_le_mul_of_nonneg_left _ hσpos.le
        have := hψk.1.le
        norm_num
        linarith
      exact h1.trans h2
    refine ⟨r, hr.hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt htIn hs1) hs2), ?_, ?_⟩
    · have hεσ : 1.84 * epsUpTo (T.epsJ Cε) k * σ ≤ 1.84 * 1e-8 * σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεk.2 (by norm_num)) hσpos.le
      have h3 : -(σ * 2e-8) ≤ -(σ * 7e-12) - 1.84 * 1e-8 * σ := by linarith [hσpos]
      rw [hLO]
      exact h3.trans (by linarith [hrlo, hΘlo, hεσ])
    · have hεσ : 1.84 * epsUpTo (T.epsJ Cε) k * σ ≤ 1.84 * 1e-8 * σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεk.2 (by norm_num)) hσpos.le
      have h3 : σ * 7e-12 + σ * (0.826 * T.psi0 k + 5.8e-8) + 1.84 * 1e-8 * σ ≤
          σ * (0.826 * T.psi0 k + 1e-7) := by
        linarith
      rw [hHI]
      exact hrhi.trans ((add_le_add (add_le_add hΘhi hstretch) hεσ).trans h3)
  have hd : min t (T.manStart (k + 1)) - T.t k ≤ 1.09 / σ := by rw [hσdef]; exact H.cls.window
  have hσ0 : σ ≠ 0 := hσpos.ne'
  have hLO0 : 0 ≤ LO := by rw [hLO]; positivity
  have hHI0 : 0 ≤ HI := by
    rw [hHI]; exact mul_nonneg hσpos.le
        (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.826) hψk.1.le])
  have hLOw : LO * (1.09 / σ) = 2.18e-8 := by rw [hLO]; field_simp; norm_num
  have hHIw : HI * (1.09 / σ) = 1.09 * (0.826 * T.psi0 k + 1e-7) := by rw [hHI]; field_simp
  refine leverWindow_of_rate T k t LO HI hκ (hApos k le_rfl) htIn htk hman hAc (fun s hs ↦ ?_)
      hrate hLO0 hHI0
    ((mul_le_mul_of_nonneg_left hd hLO0).trans (by rw [hLOw]; norm_num))
    ((mul_le_mul_of_nonneg_left hd hHI0).trans (by rw [hHIw]; linarith [hψk.2]))
  obtain ⟨-, hx, hΘ⟩ := (hpre s hs).1 k le_rfl
  exact mul_ne_zero (abs_ne_zero.2 hΘ) (norm_ne_zero_iff.2 hx)

end TowerData
end TowerEstimates
end BoussinesqBlowup
