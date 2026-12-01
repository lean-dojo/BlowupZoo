/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.Integrability
public import DeGregorio.Profiles.Approximation.Error

/-!
# Transfer of absolute candidate residual enclosures to the canonical profile

The normalization, Hilbert, profile-value, and first-jet errors come from the
verified slope residual. The transport error retains its distance to the
support boundary. Expanding the difference of residuals before enclosing it
preserves the small slope-error factors.
-/

@[expose] public section

open Set PDE.Analysis CAS.Splines CAS.Continuum
open RationalInterval

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The residual of the canonical profile with its own exact normalization. -/
noncomputable def canonicalResidual (x : ℝ) : ℝ :=
  (Approximation.normalization exactSlopes + deriv (interpolatedVelocity exactSlopes) x) *
      interpolatedProfile exactSlopes x -
    (Approximation.normalization exactSlopes * x + interpolatedVelocity exactSlopes x) *
      deriv (interpolatedProfile exactSlopes) x

/-- The continuous extension of the canonical residual from a single open panel. -/
noncomputable def canonicalPanelResidual (i : Fin 8000) (x : ℝ) : ℝ :=
  (Approximation.normalization exactSlopes + deriv (interpolatedVelocity exactSlopes) x) *
      (profilePanel exactSlopes i).eval x -
    (Approximation.normalization exactSlopes * x + interpolatedVelocity exactSlopes x) *
      (profilePanel exactSlopes i).derivative.eval x

/-- The canonical residual agrees with its panel extension away from knots. -/
theorem canonicalResidual_eq_panel (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    canonicalResidual x = canonicalPanelResidual i x := by
  unfold canonicalResidual canonicalPanelResidual
  rw [interpolatedProfile_eq_panel exactSlopes i ⟨hx.1.le, hx.2.le⟩,
    deriv_interpolatedProfile_eq_panel exactSlopes i hx]

/-- Every closed paper panel lies in the positive support half. -/
theorem mem_support_of_mem_referencePanel (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) : x ∈ Icc
      (0 : ℝ) 10 := by
  have hl := referenceMesh.strictMono_knot.monotone (Fin.zero_le i.castSucc)
  have hr := referenceMesh.strictMono_knot.monotone (Fin.le_last i.succ)
  rw [referenceMesh_endpoints.1] at hl
  rw [referenceMesh_endpoints.2] at hr
  exact ⟨hl.trans hx.1, hx.2.trans hr⟩

/-- The profile-value error also controls the closed panel polynomials. -/
theorem abs_panel_value_error_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel exactSlopes i).eval x -
      (profilePanel GlobalReplay.candidateSlopes i).eval x| ≤ GlobalReplay.slopeError / 400 := by
  simpa only [Approximation.profileError, Pi.sub_apply,
    interpolatedProfile_eq_panel exactSlopes i hx,
    interpolatedProfile_eq_panel GlobalReplay.candidateSlopes i hx] using
      Approximation.abs_profileError_le x

/-- The assembled derivative theorem gives a `2ε` first-jet error, even at knots. -/
theorem abs_panel_first_error_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel exactSlopes i).derivative.eval x -
      (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x| ≤
        2 * GlobalReplay.slopeError := by
  have he := (referenceInput exactSlopes).contDiff_assembledEvaluator referenceMesh
  have hc := (referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator referenceMesh
  have h := Approximation.abs_deriv_assembledError_le (mem_support_of_mem_referencePanel i hx)
  rw [Approximation.assembledError,
    deriv_sub (he.differentiable_one x) (hc.differentiable_one x),
    HermiteData.deriv_assembledEvaluator_eq_jet _ _ i hx,
    HermiteData.deriv_assembledEvaluator_eq_jet _ _ i hx] at h
  exact h

/-- The certified slope radius, as a rational number. -/
def slopeErrorQ : ℚ := (GlobalReplay.residualBudget : ℚ) / GlobalReplay.denominator

/-- The rational and real error radii use the same profile budget. -/
theorem slopeErrorQ_cast : (slopeErrorQ : ℝ) = GlobalReplay.slopeError := by
  simp only [slopeErrorQ, GlobalReplay.slopeError, Rat.cast_div, Rat.cast_natCast]

/-- A symmetric rational enclosure of a prescribed nonnegative error radius. -/
def symmetricErrorInterval (r : ℚ) (hr : 0 ≤ r) : RationalInterval :=
  ⟨⟨-r, r⟩, (neg_nonpos.mpr hr).trans hr⟩

/-- An absolute error bound gives membership in the symmetric enclosure. -/
theorem symmetricErrorInterval_sound {r : ℚ} (hr : 0 ≤ r) {x : ℝ}
    (hx : |x| ≤ (r : ℝ)) : (symmetricErrorInterval r hr).MemReal x := by
  simpa only [symmetricErrorInterval, MemReal, Rat.cast_neg] using abs_le.mp hx

/-- The error in the reaction coefficient `c+u'`. -/
def reactionErrorInterval : RationalInterval :=
  symmetricErrorInterval (6 * slopeErrorQ) (by unfold slopeErrorQ; positivity)

/-- The uniform profile-value error interval. -/
def profileValueErrorInterval : RationalInterval :=
  symmetricErrorInterval (slopeErrorQ / 400) (by unfold slopeErrorQ; positivity)

/-- The first-jet error interval on a closed paper panel. -/
def profileFirstErrorInterval : RationalInterval :=
  symmetricErrorInterval (2 * slopeErrorQ) (by unfold slopeErrorQ; positivity)

/-- A cell upper bound on distance to the nearer support endpoint. -/
def supportDistanceUpper (X : RationalInterval) : ℚ :=
  max 0 (min X.hi (10 - X.lo))

/-- The transport error interval retains the certified boundary-distance factor. -/
def transportCellErrorInterval (X : RationalInterval) : RationalInterval :=
  symmetricErrorInterval (6 * slopeErrorQ * supportDistanceUpper X)
    (mul_nonneg (by unfold slopeErrorQ; positivity) (le_max_left _ _))

/-- The frozen normalization and PV bounds enclose the reaction error. -/
theorem reactionErrorInterval_sound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    reactionErrorInterval.MemReal
      ((Approximation.normalization exactSlopes + deriv (interpolatedVelocity exactSlopes) x) -
        (candidateNormalization +
          deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x)) := by
  have hh := Approximation.abs_hilbert_error_le
    (x := x) (by simpa only [abs_of_nonneg hx.1] using hx.2)
  rw [← (hasDerivAt_interpolatedVelocity exactSlopes x).deriv,
    ← (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).deriv] at hh
  have hc := Approximation.abs_normalization_error_le
  change |Approximation.normalization exactSlopes - candidateNormalization| ≤ _ at hc
  apply symmetricErrorInterval_sound
  rw [Rat.cast_mul, Rat.cast_ofNat, slopeErrorQ_cast]
  have heq :
      (Approximation.normalization exactSlopes + deriv (interpolatedVelocity exactSlopes) x) -
          (candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x) =
        (Approximation.normalization exactSlopes - candidateNormalization) +
          (deriv (interpolatedVelocity exactSlopes) x -
            deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x) := by cas
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add hc hh).trans (by cas))

/-- The frozen transport estimate encloses the transport difference throughout a cell. -/
theorem transportCellErrorInterval_sound {X : RationalInterval} {x : ℝ}
    (hx : X.MemReal x) (hs : x ∈ Icc (0 : ℝ) 10) :
    (transportCellErrorInterval X).MemReal
      ((Approximation.normalization exactSlopes * x + interpolatedVelocity exactSlopes x) -
        (candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x)) := by
  have hd : min x (10 - x) ≤ (supportDistanceUpper X : ℝ) := by
    have hle : min x (10 - x) ≤ min (X.hi : ℝ) (10 - (X.lo : ℝ)) :=
      min_le_min hx.2 (sub_le_sub_left hx.1 10)
    simpa only [supportDistanceUpper, Rat.cast_max, Rat.cast_min, Rat.cast_zero,
      Rat.cast_sub, Rat.cast_ofNat] using hle.trans (le_max_right 0 _)
  have heq :
      (Approximation.normalization exactSlopes * x + interpolatedVelocity exactSlopes x) -
          (candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x) =
        Approximation.transportError x := by
    unfold Approximation.transportError Approximation.velocityError
      Approximation.normalization candidateNormalization
    simp only [Pi.sub_apply]
    cas
  apply symmetricErrorInterval_sound
  rw [heq, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, slopeErrorQ_cast]
  exact (Approximation.abs_transportError_le hs).trans
    (mul_le_mul_of_nonneg_left hd (by positivity [GlobalReplay.slopeError_pos.le]))

/-- Expand a residual difference while keeping its four small error factors explicit. -/
def residualDifferenceInterval (A B P Q dA dB dP dQ : RationalInterval) : RationalInterval :=
  ((dA.mul P).add ((A.add dA).mul dP)).sub
    ((dB.mul Q).add ((B.add dB).mul dQ))

/-- Exact interval arithmetic for the residual difference expansion. -/
private theorem residualDifferenceInterval_sound
    {A B P Q dA dB dP dQ : RationalInterval} {a b p q ac bc pc qc : ℝ}
    (ha : A.MemReal ac) (hb : B.MemReal bc) (hp : P.MemReal pc) (hq : Q.MemReal qc)
    (hda : dA.MemReal (a - ac)) (hdb : dB.MemReal (b - bc))
    (hdp : dP.MemReal (p - pc)) (hdq : dQ.MemReal (q - qc)) :
    (residualDifferenceInterval A B P Q dA dB dP dQ).MemReal
      ((a * p - b * q) - (ac * pc - bc * qc)) := by
  have heq : (a * p - b * q) - (ac * pc - bc * qc) =
      ((a - ac) * pc + (ac + (a - ac)) * (p - pc)) -
        ((b - bc) * qc + (bc + (b - bc)) * (q - qc)) := by cas
  rw [heq]
  exact sub_sound (add_sound (mul_sound hda hp) (mul_sound (add_sound ha hda) hdp))
    (add_sound (mul_sound hdb hq) (mul_sound (add_sound hb hdb) hdq))

/-- Certified primitive candidate bounds imply a canonical panel residual-difference enclosure. -/
theorem canonicalPanelResidualDifference_mem {A B P Q X : RationalInterval}
    (i : Fin 8000) {x : ℝ} (hx : X.MemReal x)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (ha : A.MemReal
      (candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x))
    (hb : B.MemReal
      (candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x))
    (hp : P.MemReal ((profilePanel GlobalReplay.candidateSlopes i).eval x))
    (hq : Q.MemReal ((profilePanel GlobalReplay.candidateSlopes i).derivative.eval x)) :
    (residualDifferenceInterval A B P Q reactionErrorInterval (transportCellErrorInterval X)
      profileValueErrorInterval profileFirstErrorInterval).MemReal
        (canonicalPanelResidual i x - candidatePanelResidual i x) := by
  apply residualDifferenceInterval_sound ha hb hp hq
  · exact reactionErrorInterval_sound (mem_support_of_mem_referencePanel i hpanel)
  · exact transportCellErrorInterval_sound hx (mem_support_of_mem_referencePanel i hpanel)
  · apply symmetricErrorInterval_sound
    simpa only [Rat.cast_div, Rat.cast_ofNat, slopeErrorQ_cast] using
      abs_panel_value_error_le i hpanel
  · apply symmetricErrorInterval_sound
    simpa only [Rat.cast_mul, Rat.cast_ofNat, slopeErrorQ_cast] using
      abs_panel_first_error_le i hpanel

end DeGregorio.Certificates.Residual
