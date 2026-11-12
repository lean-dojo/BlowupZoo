/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Linear.ShortTimeGrowth

import Euler.Analysis.Cutoffs.Spatial
public import Euler.Construction.Stage.Geometry.Forward.LowBounds
import Euler.Packets.Flow.ShortTime.PhysicalGrowth
import Euler.Transverse.Packets.Data.Time

/-!
# Low bounds for the first packet

On the short base interval the transported normal and the homogeneous velocity have size at most
two. This gives the size and sign estimates of the first packet (§5.6) without any amplification
hypothesis.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.2 and 16.3.
-/

public section

noncomputable section

namespace Euler.PacketFirstLowBounds

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.VolterraConvolution Euler.PacketSourcePropagator Euler.PacketForwardFactorization
  Euler.PacketGeometryLowBounds

/-- The ratio `4 · cutoffBound` of the first packet. -/
def firstRatio : ℝ := 4*cutoffBound

/-- The first ratio is positive. -/
theorem firstRatio_pos : 0 < firstRatio := by unfold firstRatio; positivity [cutoffBound_pos]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U) (CM : ℝ) (hCM : 0 ≤ CM) (x : ℝ^3)
  (hM : ∀ t : Icc (0 : ℝ) D.T, ‖D.M.field t x‖ ≤ CM)
  (hshort : CM * D.T ≤ 1 / 2)

include hCM hM hshort in
/-- The transported normal has norm at most two on the base interval. -/
private theorem normal_norm_le_two
    (hzero : ‖D.normal.field ⟨0, le_rfl, D.T_pos.le⟩ x‖ = 1)
    (t : Icc (0 : ℝ) D.T) : ‖D.normal.field t x‖ ≤ 2 := by
  let f : ℝ → ℝ^3 := fun r ↦ extendPath D.T D.T_pos.le D.normal.field r x
  let f' : ℝ → ℝ^3 := fun r ↦ extendPath D.T D.T_pos.le D.normalDerivative r x
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) D.T) :
      HasDerivWithinAt f (f' r) (Icc (0 : ℝ) D.T) r := D.normal_hasDerivWithinAt r hr x
  have hb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) D.T) : ‖f' r‖ ≤ CM*‖f r‖ := by
    simp only [f, f', extendPath, projIcc_of_mem D.T_pos.le hr, Data.normalDerivative_apply,
        norm_neg]
    exact (((D.M.field ⟨r, hr⟩ x).adjoint.le_opNorm _).trans
      (by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right (hM ⟨r, hr⟩) (norm_nonneg _)))
  have h := Euler.ShortTimeLinearGrowth.norm_le_two D.T CM hCM f f' hd hb hshort
    ⟨0, le_rfl, D.T_pos.le⟩ t t.property.1
  simpa only [f, extendPath, projIcc_of_mem D.T_pos.le t.property,
    projIcc_of_mem D.T_pos.le ⟨le_rfl, D.T_pos.le⟩, hzero, mul_one] using h

variable [CompleteSpace U]

include hCM hM hshort in
/-- The uncut primary has norm at most two on the base interval. -/
private theorem uncut_norm_le_two (ξ : U)
    (hzero : ‖D.frame.field ⟨0, le_rfl, D.T_pos.le⟩ x ξ‖ = 1)
    (t : Icc (0 : ℝ) D.T) : ‖uncutVelocity D ξ t x‖ ≤ 2 := by
  let f : ℝ → ℝ^3 := fun r ↦ uncutVelocity D ξ r x
  let f' : ℝ → ℝ^3 := fun r ↦ physicalRhs D (projIcc 0 D.T D.T_pos.le r) x (f r)
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) D.T) :
      HasDerivWithinAt f (f' r) (Icc (0 : ℝ) D.T) r := by
    simpa only [f, f', projIcc_of_mem D.T_pos.le hr, physicalRhs,
      Euler.PacketPrimaryFactorization.physicalGenerator_apply] using uncutVelocity_equation D ξ
          ⟨r, hr⟩ x
  have hb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) D.T) : ‖f' r‖ ≤ CM*‖f r‖ := by
    simp only [f', projIcc_of_mem D.T_pos.le hr, physicalRhs_norm]
    exact (D.M.field ⟨r, hr⟩ x).le_of_opNorm_le (hM ⟨r, hr⟩) _
  have h := Euler.ShortTimeLinearGrowth.norm_le_two D.T CM hCM f f' hd hb hshort
    ⟨0, le_rfl, D.T_pos.le⟩ t t.property.1
  simpa only [f, uncutVelocity_initial, hzero, mul_one] using h

include hCM hM hshort in
/-- The product of the normal and the canonical velocity is bounded by the first ratio. -/
theorem primary_size_le (ξ : U)
    (hn : ‖D.normal.field ⟨0, le_rfl, D.T_pos.le⟩ x‖ = 1)
    (hv : ‖D.frame.field ⟨0, le_rfl, D.T_pos.le⟩ x ξ‖ = 1)
    (t : Icc (0 : ℝ) D.T) :
    ‖D.normal.field t x‖*‖canonicalVelocity D ξ t x‖ ≤ firstRatio := by
  have hnormal := normal_norm_le_two D CM hCM x hM hshort hn t
  have hvelocity := uncut_norm_le_two D CM hCM x hM hshort ξ hv t
  rw [canonicalVelocity, norm_smul, Real.norm_of_nonneg (innerCutoff_nonneg x)]
  calc
    _ = innerCutoff x*(‖D.normal.field t x‖*‖uncutVelocity D ξ t x‖) := by ring
    _ ≤ cutoffBound*(2*2) := mul_le_mul (cutoff_le x)
      (mul_le_mul hnormal hvelocity (norm_nonneg _) (by norm_num))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) cutoffBound_pos.le
    _ = _ := by unfold firstRatio; ring

/-- The sign `m · Mv ≥ 0` passes from the uncut primary to the canonical velocity. -/
theorem primary_flux_nonneg (ξ : U) (t : Icc (0 : ℝ) D.T)
    (hflux : x ∈ tsupport innerCutoff →
      0 ≤ ⟪D.normal.field t x, D.M.field t x (uncutVelocity D ξ t x)⟫_ℝ) :
    0 ≤ ⟪D.normal.field t x, D.M.field t x (canonicalVelocity D ξ t x)⟫_ℝ := by
  rw [canonicalVelocity, map_smul, real_inner_smul_right]
  by_cases hcut : innerCutoff x=0
  · rw [hcut, zero_mul]
  · exact mul_nonneg (innerCutoff_nonneg x)
      (hflux (subset_tsupport _ (Function.mem_support.mpr hcut)))

end Euler.PacketFirstLowBounds
