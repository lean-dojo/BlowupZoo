/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.TimeField.Amplitude.Scaling
public import Euler.Analysis.Physical.Graph.Gevrey

/-!
# Jet bounds under amplitude scaling

Under the Euler rescaling `A ↦ ε⁻¹ A(t/ε)` on `[0, ε]` the spatial jets scale by `ε⁻¹`, and those of
the time derivative by `ε⁻²`. The spatial radius of Gevrey bounds is unchanged.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TimeRescaling

open Set ContinuousLinearMap EulerLpTranslation
open scoped ContDiff BoundedContinuousFunction

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

/-- `‖a · id‖ ≤ a` for `a ≥ 0`. -/
private theorem smul_id_norm_le (a : ℝ) (ha : 0 ≤ a) : ‖a • ContinuousLinearMap.id ℝ V‖ ≤ a := by
  apply opNorm_le_bound _ ha
  intro v
  simp only [smul_apply, id_apply, norm_smul, Real.norm_of_nonneg ha, le_refl]

/-- The jets of the rescaled coefficient have norm at most `ε⁻¹` times the original. -/
theorem coefficient_jet_norm (ε : ℝ) (hε : 0 < ε)
    (A : SmoothTimeField (Icc (0 : ℝ) 1) E V) (n : ℕ) :
    letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
    ‖(coefficient ε hε A).jet n‖ ≤ ε⁻¹ * ‖A.jet n‖ := by
  apply ((A.compTime (timeMap ε hε)).map_jet_norm_le
    (ε⁻¹ • ContinuousLinearMap.id ℝ V) n).trans
  exact mul_le_mul (smul_id_norm_le ε⁻¹ (inv_nonneg.mpr hε.le))
    (A.compTime_jet_norm (timeMap ε hε) n) (norm_nonneg _) (inv_nonneg.mpr hε.le)

/-- Scaling by `a ≥ 0` multiplies a jet bound constant by `a` and keeps the radius. -/
theorem mapField_hasJetBound (a : ℝ) (ha : 0 ≤ a) (F : SmoothL2Field V)
    (C R : ℝ) (hF : F.HasJetBound C R) :
    (SmoothL2Field.mapField (a • ContinuousLinearMap.id ℝ V) F).HasJetBound (a * C) R := by
  intro n
  apply (SmoothL2Field.norm_jetLp_map_le _ F n).trans
  apply (mul_le_mul_of_nonneg_right (smul_id_norm_le a ha) (norm_nonneg _)).trans
  exact (mul_le_mul_of_nonneg_left (hF n) ha).trans_eq (by ring)

end Euler.TimeRescaling
