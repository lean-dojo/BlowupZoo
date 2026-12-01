/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.Global
public import DeGregorio.Profiles.Data.Replay
public import CAS.CEGA
public import PDE.Analysis.Approximation.Splines.HermiteSign
public import PDE.Analysis.Approximation.Splines.HermiteFactorAssembly
public import DeGregorio.LinearStability.Weight

/-!
# Certified slopes at both support endpoints

The first stored candidate and the checked residual error put the
canonical origin slope below `-1/2`. The proof uses only the exact-mesh residual
certificate. The final backward-difference slope is determined directly
by the exact smoothed endpoint samples. Both slopes have strict margins.
-/

@[expose] public section

namespace DeGregorio.Profiles

open CAS.Splines GlobalReplay EndpointReplay

/-- The exact origin slope has a strict negative margin, hence is nonzero. -/
theorem exactSlopes_zero_lt_neg_one_half : exactSlopes 0 < -(1 / 2 : ℝ) := by
  have hc : candidateSlopes 0 + GlobalReplay.slopeError < -(1 / 2 : ℝ) := by
    change (slopeInteger 0 : ℝ) / denominator + GlobalReplay.slopeError < -(1 / 2 : ℝ)
    unfold GlobalReplay.slopeError
    have h : 2 * (slopeInteger 0 + (residualBudget : ℤ)) < -(denominator : ℤ) := by
      cega [fast]
    have hr : (2 : ℝ) * ((slopeInteger 0 : ℝ) + residualBudget) < -denominator := by
      exact_mod_cast h
    rw [← add_div]
    apply (div_lt_iff₀ (by norm_num [denominator] : (0 : ℝ) < denominator)).mpr
    apply (mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
    convert hr using 1
    ring
  exact (exact_slopes_mem 0).2.trans_lt hc

/-- The canonical last slope is an exact positive rational number. -/
theorem exactSlopes_last_eq :
    exactSlopes (Fin.last 8000) = 191226942908378975 / 288230376151711744 := by
  rw [exactSlopes_last]
  unfold HermiteSlopeSystem.backwardDifference
  change (3 * sourceRoundedValues 8000 - 4 * sourceRoundedValues 7999 +
    sourceRoundedValues 7998) / (2 * (1 / 800)) = _
  rw [sourceRoundedValues_last, sourceRoundedValues_7999, sourceRoundedValues_7998]
  norm_num

/-- The last slope exceeds `1/2`. -/
theorem one_half_lt_exactSlopes_last : 1 / 2 < exactSlopes (Fin.last 8000) := by
  rw [exactSlopes_last_eq]
  norm_num

end DeGregorio.Profiles
end

/-!
## Strict negativity of the canonical interpolated profile

Negative interior nodal values and a quantitative enclosure of the exact slopes
make every Bernstein control nonpositive. At least one endpoint of every panel
is strictly negative, giving strict negativity throughout `(0,10)`.

The slope condition is a finite sufficient certificate, not a consequence of
nodal signs alone. The natural first row supplies the required origin slope
sign; the checked backward difference supplies the final slope sign.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines

namespace DeGregorio.Profiles

open EndpointReplay

/-- The first exact slope is nonpositive once the next slope has its lower enclosure. -/
private theorem exactSlopes_zero_nonpos_of_one_lower
    (hone : 2400 * sourceRoundedValues 1 ≤ exactSlopes 1) :
    exactSlopes 0 ≤ 0 := by
  have h := naturalOriginRow_exactSlopes
  simp only [HermiteData.NaturalOriginRow, referenceInput] at h
  change 2 * exactSlopes 0 + exactSlopes 1 =
    3 * (sourceRoundedValues 1 - sourceRoundedValues 0) /
      (referenceMesh.panelRight 0 - referenceMesh.panelLeft 0) at h
  rw [referenceMesh_panel_width, sourceRoundedValues_zero] at h
  norm_num at h
  linarith

/-- Finite nodal signs and exact slope bounds exclude overshoot on every panel,
including the first and last panels with zero endpoint values. -/
theorem interpolatedProfile_exactSlopes_neg_of_slope_bounds
    (hnodes : ∀ i : Fin 8001, i ≠ 0 → i ≠ Fin.last 8000 → sourceRoundedValues i < 0)
    (hslopes : ∀ i : Fin 8001, i ≠ 0 → i ≠ Fin.last 8000 →
      |exactSlopes i| ≤ -2400 * sourceRoundedValues i)
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    interpolatedProfile exactSlopes x < 0 := by
  have hzero : exactSlopes 0 ≤ 0 := by
    apply exactSlopes_zero_nonpos_of_one_lower
    have h := (abs_le.mp (hslopes 1 (by decide) (by decide))).1
    linarith
  have hlast : 0 ≤ exactSlopes (Fin.last 8000) :=
    le_trans (by norm_num) one_half_lt_exactSlopes_last.le
  have hvlast : sourceRoundedValues (Fin.last 8000) = 0 :=
    (referenceInput_endpoints exactSlopes).2
  have hleft (i : Fin 8000) :
      sourceRoundedValues i.castSucc + exactSlopes i.castSucc / 2400 ≤ 0 := by
    by_cases hi : i.castSucc = 0
    · rw [hi, sourceRoundedValues_zero, zero_add]
      exact div_nonpos_of_nonpos_of_nonneg hzero (by norm_num)
    · have h := (abs_le.mp (hslopes i.castSucc hi (Fin.castSucc_ne_last i))).2
      linarith
  have hright (i : Fin 8000) :
      sourceRoundedValues i.succ - exactSlopes i.succ / 2400 ≤ 0 := by
    by_cases hi : i.succ = Fin.last 8000
    · rw [hi, hvlast, zero_sub]
      exact neg_nonpos.mpr (div_nonneg hlast (by norm_num))
    · have h := (abs_le.mp (hslopes i.succ (Fin.succ_ne_zero i) hi)).1
      linarith
  apply (referenceInput exactSlopes).compactOddProfile_neg_of_controls referenceMesh
    referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
    (referenceInput_endpoints exactSlopes).2 hnodes
  · intro i
    change sourceRoundedValues i.castSucc +
      (referenceMesh.panelRight i - referenceMesh.panelLeft i) * exactSlopes i.castSucc / 3 ≤ 0
    rw [referenceMesh_panel_width]
    convert hleft i using 1
    cas
  · intro i
    change sourceRoundedValues i.succ -
      (referenceMesh.panelRight i - referenceMesh.panelLeft i) * exactSlopes i.succ / 3 ≤ 0
    rw [referenceMesh_panel_width]
    convert hright i using 1
    cas
  · simpa only [referenceMesh_endpoints.2] using hx

end DeGregorio.Profiles
end
end

/-!
## Regional factor signs for the canonical reconstructed profile

Bernstein controls for `f - κ * (x - center) * f'` on a contiguous set of
physical panels certify strict sign on the open interval between its boundary
knots. All controls must be nonpositive; endpoint controls at interior knots
must be strictly negative. The two excluded boundary knots need no strict sign.

The exact slope residual theorem transports rational candidate controls to
the canonical profile. The concrete full-mesh inequalities are finite hypotheses.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines

namespace DeGregorio.Profiles

open EndpointReplay

/-- A factor's Bernstein coefficient on one exact physical paper panel. -/
def factorControl (κ center : ℝ) (slope : Fin 8001 → ℝ) (i : Fin 8000)
    (k : Fin 4) : ℝ :=
  hermiteFactorControl κ (referenceMesh.panelLeft i - center) (1 / 800)
    (sourceRoundedValues i.castSucc) (sourceRoundedValues i.succ)
    (slope i.castSucc) (slope i.succ) k

/-- The coefficient's error radius for a common physical slope error. -/
def factorRadius (κ center : ℝ) (i : Fin 8000) (k : Fin 4) : ℝ :=
  hermiteFactorRadius κ (referenceMesh.panelLeft i - center) (1 / 800) k

/-- An upper bound computed solely from candidate slopes and an error allowance. -/
def factorUpper (κ center : ℝ) (candidate : Fin 8001 → ℝ) (ε : ℝ)
    (i : Fin 8000) (k : Fin 4) : ℝ :=
  factorControl κ center candidate i k + factorRadius κ center i k * ε

/-- Exact slope residual enclosures transport every candidate Bernstein control. -/
private theorem factorControl_le_upper (κ center : ℝ) (candidate : Fin 8001 → ℝ)
    {ε : ℝ} (herror : ‖candidate - exactSlopes‖ ≤ ε) (i : Fin 8000) (k : Fin 4) :
    factorControl κ center exactSlopes i k ≤ factorUpper κ center candidate ε i k := by
  have hpoint (j : Fin 8001) : |exactSlopes j - candidate j| ≤ ε := by
    rw [abs_sub_comm]
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (norm_le_pi_norm (candidate - exactSlopes) j).trans herror
  exact hermiteFactorControl_le_of_slope_error κ (referenceMesh.panelLeft i - center) (1 / 800)
    (sourceRoundedValues i.castSucc) (sourceRoundedValues i.succ)
    (exactSlopes i.castSucc) (exactSlopes i.succ)
    (candidate i.castSucc) (candidate i.succ) ε k (hpoint _) (hpoint _)

/-- Finite control bounds on a contiguous panel region. Strict endpoint controls
are required precisely at knots interior to that region. -/
structure FactorControlBounds (κ center : ℝ) (first last : ℕ)
    (candidate : Fin 8001 → ℝ) (ε : ℝ) : Prop where
  /-- Four nonpositive controls on each active panel. -/
  nonpositive : ∀ i : Fin 8000, first ≤ i.val → i.val < last →
    ∀ k : Fin 4, factorUpper κ center candidate ε i k ≤ 0
  /-- Strict left controls at included left knots. -/
  left_strict : ∀ i : Fin 8000, first < i.val → i.val < last →
    factorUpper κ center candidate ε i 0 < 0
  /-- Strict right controls at included right knots. -/
  right_strict : ∀ i : Fin 8000, first ≤ i.val → i.val + 1 < last →
    factorUpper κ center candidate ε i 3 < 0

/-- Finite exact controls imply strict factor sign on the whole open knot region.
At least two panels ensure a strictly negative endpoint control on each panel. -/
private theorem factor_interpolatedProfile_neg_of_controls (κ center : ℝ)
    (first last : ℕ) (hlength : first + 1 < last) (hlast : last ≤ 8000)
    (hnonpos : ∀ i : Fin 8000, first ≤ i.val → i.val < last →
      ∀ k : Fin 4, factorControl κ center exactSlopes i k ≤ 0)
    (hleft : ∀ i : Fin 8000, first < i.val → i.val < last →
      factorControl κ center exactSlopes i 0 < 0)
    (hright : ∀ i : Fin 8000, first ≤ i.val → i.val + 1 < last →
      factorControl κ center exactSlopes i 3 < 0)
    {x : ℝ} (hx : x ∈ Ioo ((first : ℝ) / 800) ((last : ℝ) / 800)) :
    interpolatedProfile exactSlopes x -
      κ * (x - center) * deriv (interpolatedProfile exactSlopes) x < 0 := by
  have hsupport : x ∈ Ioo 0 10 := by
    have hf : (0 : ℝ) ≤ first := Nat.cast_nonneg _
    have hl : (last : ℝ) ≤ 8000 := by exact_mod_cast hlast
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨i, hpanel⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨hsupport.1.le, hsupport.2.le⟩)
  have hp : (i.val : ℝ) / 800 ≤ x ∧ x ≤ ((i.val : ℝ) + 1) / 800 := by
    simpa only [StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight, referenceMesh,
      StrictKnotMesh.knot, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      using (show referenceMesh.panelLeft i ≤ x ∧ x ≤ referenceMesh.panelRight i from hpanel)
  have hfirst : first ≤ i.val := by
    have he : (first : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [hx.1, hp.2]
    have hn : first < i.val + 1 := Nat.cast_lt.mp he
    omega
  have hilast : i.val < last := by
    have he : (i.val : ℝ) < last := by linarith [hx.2, hp.1]
    exact Nat.cast_lt.mp he
  apply (referenceInput exactSlopes).factor_compactOddProfile_neg_of_controls referenceMesh
    referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1 κ center i
    (by simpa only [referenceMesh_endpoints.2] using hsupport) hpanel
  · intro k
    rw [referenceMesh_panel_width]
    exact hnonpos i hfirst hilast k
  · rw [referenceMesh_panel_width]
    change factorControl κ center exactSlopes i 0 < 0 ∨
      factorControl κ center exactSlopes i 3 < 0
    by_cases hi : first < i.val
    · exact Or.inl (hleft i hi hilast)
    · exact Or.inr (hright i hfirst (by omega))
  · intro hxl
    rw [referenceMesh_panel_width]
    apply hleft i _ hilast
    change x = (i.val : ℝ) / 800 at hxl
    have he : (first : ℝ) < i.val := by linarith [hx.1]
    exact Nat.cast_lt.mp he
  · intro hxr
    rw [referenceMesh_panel_width]
    apply hright i hfirst
    have hxr' : x = ((i.val : ℝ) + 1) / 800 := by
      simpa only [StrictKnotMesh.panelRight, referenceMesh, StrictKnotMesh.knot,
        Fin.val_succ, Nat.cast_add, Nat.cast_one] using hxr
    have he : ((i.val + 1 : ℕ) : ℝ) < last := by
      push_cast
      linarith [hx.2]
    exact Nat.cast_lt.mp he

/-- Candidate controls and a proved slope enclosure give strict factor sign.
The hypotheses are finite arithmetic control inequalities. -/
theorem factor_interpolatedProfile_neg_of_candidate
    (κ center : ℝ) (first last : ℕ) (hlength : first + 1 < last) (hlast : last ≤ 8000)
    (candidate : Fin 8001 → ℝ) {ε : ℝ} (herror : ‖candidate - exactSlopes‖ ≤ ε)
    (hcontrols : FactorControlBounds κ center first last candidate ε)
    {x : ℝ} (hx : x ∈ Ioo ((first : ℝ) / 800) ((last : ℝ) / 800)) :
    interpolatedProfile exactSlopes x -
      κ * (x - center) * deriv (interpolatedProfile exactSlopes) x < 0 := by
  apply factor_interpolatedProfile_neg_of_controls κ center first last hlength hlast _ _ _ hx
  · intro i hi hj k
    exact (factorControl_le_upper κ center candidate herror i k).trans
      (hcontrols.nonpositive i hi hj k)
  · intro i hi hj
    exact (factorControl_le_upper κ center candidate herror i 0).trans_lt
      (hcontrols.left_strict i hi hj)
  · intro i hi hj
    exact (factorControl_le_upper κ center candidate herror i 3).trans_lt
      (hcontrols.right_strict i hi hj)

end DeGregorio.Profiles
end
end
