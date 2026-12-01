/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeValues
public import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table
public import DeGregorio.Certificates.Residual.Convolution.ThirdBoundaryIntegral
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeValues
public meta import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table
public meta import DeGregorio.Certificates.Residual.Convolution.ThirdBoundaryIntegral

/-!
# Support terms in the second residual derivative

The support rational term is multiplied by the vanishing profile before its
variation is estimated. Its modulus uses the midpoint distance to support,
which remains positive on the last panel. This avoids requiring a bounded
third velocity derivative at the support endpoint.
-/

@[expose] public noncomputable section

open Set DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (abs_sub_referenceMidpoint_le)

namespace DeGregorio.Certificates.Residual.Convolution

/-- The support second jet is checked from the last polynomial's exact coefficients. -/
theorem abs_candidateEndpointSecondQ_le :
    |(candidateEndpointSecondQ : ℝ)| ≤ 181 / 1000 := by
  have h : |candidateEndpointSecondQ| ≤ 181 / 1000 := by cega [fast]
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using hr

/-- The support slope is checked from the stored integer slope vector. -/
theorem abs_candidate_endpoint_slope_le :
    |GlobalReplay.candidateSlopes (Fin.last 8000)| ≤ (83 / 125 : ℝ) := by
  have h : |candidateSlopeQ (Fin.last 8000)| ≤ 83 / 125 := by cega [fast]
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, candidateSlopeQ_cast] using hr

/-- Both support logarithms at a midpoint have a uniform finite bound. -/
theorem abs_evenKnotLog_midpoint_le (i : Fin 8000) :
    |evenKnotLog (referenceMidpointQ i) 10| ≤ (11 : ℝ) := by
  have hm := referenceMidpoint_mem_panel i
  have hs := mem_support_of_mem_referencePanel i ⟨hm.1.le, hm.2.le⟩
  have hd := half_cell_le_ten_sub_referenceMidpoint i
  have hsmall (t : ℝ) (ht : t ∈ Icc (1 / 1600 : ℝ) 10) :
      |Real.log t| ≤ 8 := by cega
  have hlarge (t : ℝ) (ht : t ∈ Icc (10 : ℝ) 20) :
      |Real.log t| ≤ 3 := by cega
  have h₁ := hsmall (10 - (referenceMidpointQ i : ℝ)) ⟨hd, by linarith [hs.1]⟩
  have h₂ := hlarge ((referenceMidpointQ i : ℝ) + 10) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [evenKnotLog_eq_log_sub, sub_neg_eq_add,
    show (referenceMidpointQ i : ℝ) - 10 = -(10 - (referenceMidpointQ i : ℝ)) by cas,
    Real.log_neg_eq_log]
  exact (abs_add_le _ _).trans (by linarith)

/-- Multiplication by the source also controls the sum of the two support logarithms. -/
theorem abs_candidate_jet_mul_evenLog_sub_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x| *
      |evenKnotLog x 10 - evenKnotLog (referenceMidpointQ i) 10| ≤ 2907 / 1600000 := by
  let m : ℝ := referenceMidpointQ i
  let p : ℝ := (profilePanel GlobalReplay.candidateSlopes i).eval x
  have hxc : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) :=
    ⟨hx.1.le, hx.2.le⟩
  have hm := referenceMidpoint_mem_panel i
  have hxs := mem_support_of_mem_referencePanel i hxc
  have hms := mem_support_of_mem_referencePanel i ⟨hm.1.le, hm.2.le⟩
  have hp : |p| ≤ 301 / 100 := abs_candidate_jet_le_of_checked i (sharpSource_checked i) hxc
  have ho := abs_candidate_jet_mul_supportLog_sub_le i (sharpSource_checked i) hx
  have hl := CAS.Analysis.abs_log_sub_log_le
    (a := x + 10) (b := m + 10) (ε := 10) (by norm_num)
    (by linarith [hxs.1]) (by dsimp [m]; linarith [hms.1])
  simp only [add_sub_add_right_eq_sub] at hl
  have hd := abs_sub_referenceMidpoint_le i hxc
  have hlb : |Real.log (x + 10) - Real.log (m + 10)| ≤ 1 / 16000 := by linarith
  have hmul := mul_le_mul hp hlb (abs_nonneg _) (by norm_num)
  have he : evenKnotLog x 10 - evenKnotLog m 10 =
      -((Real.log (x + 10) - Real.log (x - 10)) -
        (Real.log (m + 10) - Real.log (m - 10))) +
        2 * (Real.log (x + 10) - Real.log (m + 10)) := by
    simp only [evenKnotLog_eq_log_sub, sub_neg_eq_add]
    cas
  change |p| * |evenKnotLog x 10 - evenKnotLog m 10| ≤ _
  rw [he]
  have ht := mul_le_mul_of_nonneg_left
    (abs_add_le (-((Real.log (x + 10) - Real.log (x - 10)) -
      (Real.log (m + 10) - Real.log (m - 10))))
      (2 * (Real.log (x + 10) - Real.log (m + 10)))) (abs_nonneg p)
  simp only [abs_neg, abs_mul, mul_add] at ht
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
  change |p| * _ ≤ _ at ho
  nlinarith

/-- The vanishing factor controls the right quotient using only a midpoint denominator. -/
theorem abs_candidate_support_quotient_sub_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x / (x - 10) -
      (profilePanel GlobalReplay.candidateSlopes i).eval (referenceMidpointQ i : ℝ) /
        ((referenceMidpointQ i : ℝ) - 10)| ≤
      (501 / 250) * |x - (referenceMidpointQ i : ℝ)| /
        (10 - (referenceMidpointQ i : ℝ)) := by
  let m : ℝ := referenceMidpointQ i
  let p := (profilePanel GlobalReplay.candidateSlopes i).eval
  have hxc : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) :=
    ⟨hx.1.le, hx.2.le⟩
  have hm := referenceMidpoint_mem_panel i
  have hms := mem_support_of_mem_referencePanel i ⟨hm.1.le, hm.2.le⟩
  have hr := mem_support_of_mem_referencePanel i
    (show referenceMesh.panelRight i ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
      from ⟨(referenceMesh.panelLeft_lt_panelRight i).le, le_rfl⟩)
  have hx10 : x < 10 := hx.2.trans_le hr.2
  have hm10 : m < 10 := hm.2.trans_le hr.2
  have hp := abs_candidate_jet_le_endpoint i hxc
  have hq : |p x / (x - 10)| ≤ 501 / 500 := by
    rw [abs_div, abs_of_neg (by linarith : x - 10 < 0)]
    apply (div_le_iff₀ (by linarith : 0 < -(x - 10))).mpr
    dsimp only [p]
    linarith
  have hd := abs_candidate_jet_sub_le i hxc ⟨hm.1.le, hm.2.le⟩
  have he : p x / (x - 10) - p m / (m - 10) =
      (p x - p m) / (m - 10) +
        (p x / (x - 10)) * (m - x) / (m - 10) := by
    have hxne : x - 10 ≠ 0 := by linarith
    have hmne : m - 10 ≠ 0 := by linarith
    cas using hxne hmne
  change |p x / (x - 10) - p m / (m - 10)| ≤ _
  rw [he]
  have ht := abs_add_le ((p x - p m) / (m - 10))
    ((p x / (x - 10)) * (m - x) / (m - 10))
  simp only [abs_div, abs_mul, abs_of_neg (by linarith : m - 10 < 0),
    abs_sub_comm m x] at ht
  have hd' : |p x - p m| ≤ 501 / 500 * |x - m| := hd
  have hh := mul_le_mul_of_nonneg_right hq (abs_nonneg (x - m))
  have hden : 0 < -(m - 10) := by linarith
  have h₁ := div_le_div_of_nonneg_right hd' hden.le
  have h₂ := div_le_div_of_nonneg_right hh hden.le
  have heq : (501 / 500 : ℝ) * |x - m| / -(m - 10) +
      (501 / 500 : ℝ) * |x - m| / -(m - 10) =
        (501 / 250) * |x - m| / (10 - m) := by cas
  exact ht.trans (by simpa only [abs_div] using (add_le_add h₁ h₂).trans_eq heq)

/-- The reflected support quotient has a regular Lipschitz bound on every panel. -/
theorem abs_candidate_reflected_support_quotient_sub_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).eval x / (x + 10) -
      (profilePanel GlobalReplay.candidateSlopes i).eval (referenceMidpointQ i : ℝ) /
        ((referenceMidpointQ i : ℝ) + 10)| ≤
      (3 / 20) * |x - (referenceMidpointQ i : ℝ)| := by
  let m : ℝ := referenceMidpointQ i
  let p := (profilePanel GlobalReplay.candidateSlopes i).eval
  have hm := referenceMidpoint_mem_panel i
  have hxs := mem_support_of_mem_referencePanel i hx
  have hms := mem_support_of_mem_referencePanel i ⟨hm.1.le, hm.2.le⟩
  have hxpos : 0 < x + 10 := by linarith [hxs.1]
  have hmpos : 0 < m + 10 := by dsimp [m]; linarith [hms.1]
  have hp : |p x| ≤ 301 / 100 := abs_candidate_jet_le_of_checked i (sharpSource_checked i) hx
  have hq : |p x / (x + 10)| ≤ 301 / 1000 := by
    rw [abs_div, abs_of_pos hxpos]
    calc
      _ ≤ (301 / 100 : ℝ) / 10 := by gcongr; linarith [hxs.1]
      _ = _ := by norm_num
  have hd : |p x - p m| ≤ 501 / 500 * |x - m| :=
    abs_candidate_jet_sub_le i hx ⟨hm.1.le, hm.2.le⟩
  have he : p x / (x + 10) - p m / (m + 10) =
      (p x - p m) / (m + 10) +
        (p x / (x + 10)) * (m - x) / (m + 10) := by
    cas using hxpos.ne' hmpos.ne'
  change |p x / (x + 10) - p m / (m + 10)| ≤ _
  rw [he]
  have ht := abs_add_le ((p x - p m) / (m + 10))
    ((p x / (x + 10)) * (m - x) / (m + 10))
  rw [abs_div, abs_div, abs_mul, abs_of_pos hmpos, abs_sub_comm m x] at ht
  have h₁ : |p x - p m| / (m + 10) ≤ (501 / 500 * |x - m|) / 10 := by
    gcongr
    dsimp [m]
    linarith [hms.1]
  have h₂ : |p x / (x + 10)| * |x - m| / (m + 10) ≤
      (301 / 1000 * |x - m|) / 10 := by
    gcongr
    dsimp [m]
    linarith [hms.1]
  nlinarith [abs_nonneg (x - m)]

end DeGregorio.Certificates.Residual.Convolution
