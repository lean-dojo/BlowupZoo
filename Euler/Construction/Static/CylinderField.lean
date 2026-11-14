/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Sobolev.Classical.Solenoidal
import Mathlib.Analysis.Normed.Operator.Prod

import Euler.Mean.Solenoidal.Cylinder
import Euler.Analysis.Cylinder.Endpoint.TerminalAmplitude
public import Euler.Analysis.Smooth.L2.Gevrey

/-!
# A spatial field as a static cylinder field

A smooth spatial `L²` field `u` on `ℝ³` is embedded in the lifted cylinder `ℝ³ × ℝ/Pℤ` as a field
that depends neither on time nor on the periodic variable. Its translation orbit is the embedded
orbit of `u`, so it is smooth, and its time derivative is zero. Classical divergence zero of `u`
gives membership in the lifted divergence-free space for every `κ` and `m`. A factorial jet bound
`‖Dⁿu‖ ≤ C Rⁿ (n!)²` gives the mixed Sobolev word bound of order `q` with radius
`sobolevCoefficientRadius (Fin 4) R` and amplitude `√P · amp(q, R, C)`. This is the input of the
small-data correction used to build the base flow of §5.1.

## Main definitions

* `spatialOrbit`: the translation orbit `a ↦ u(· + a.1)` of `u` in `L²(ℝ³)`, indexed by the lifted
  tangent space
* `field`: the constant-in-time cylinder field with representative `z ↦ u(z.2.1)`, independent of
  the periodic variable

## Main results

* `spatialOrbit_smooth`: the spatial translation orbit is smooth
* `embeddedOrbit_smooth`: the translation orbit of the embedded cylinder field is smooth
* `field_time`: the static field has time derivative zero
* `field_divergence`: if `u` is classically divergence free, the static field lies in the lifted
  divergence-free space for every `κ` and `m`
* `spatialOrbit_derivative_norm`: the `n`-th derivative of the spatial orbit is bounded by the `L²`
  norm of the `n`-th jet of `u`
* `field_wordBound`: a jet bound `u.HasJetBound C R` gives the order-`q` word bound of the static
  field with radius `sobolevCoefficientRadius (Fin 4) R` and amplitude `√P · amp(q, R, C)`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.StaticCylinder

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit Euler.LiftedGradientSpace
  EulerLpTranslation Euler.LpCylinderTranslation Euler.CylinderSpatialEmbedding
  Euler.CylinderSpatialMean Euler.MeanCylinderSolenoidal Euler.CylinderClassicalSolenoidal
  Euler.PacketCylinderField Euler.ParameterWordGevrey Euler.Gevrey Euler.CylinderSobolev
open scoped ContDiff

variable (P T : ℝ) [Fact (0 < P)] (u : SmoothL2Field ℝ^3)

/-- The translation orbit `a ↦ u(· + a.1)` of `u` in `L²(ℝ³)`, indexed by the lifted tangent
space. -/
def spatialOrbit (a : LiftTangent) : Lp ℝ^3 2 (volume : Measure ℝ^3) :=
  EulerLpTranslation.translation a.1 u.toLp

/-- The spatial translation orbit is smooth. -/
private theorem spatialOrbit_smooth : ContDiff ℝ ∞ (spatialOrbit u) :=
  u.translation_contDiff.comp contDiff_fst

/-- The translation orbit of the embedded cylinder field is smooth. -/
private theorem embeddedOrbit_smooth :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a (embedding P u.toLp)) := by
  have he : (fun a : LiftTangent ↦ translate P a (embedding P u.toLp)) =
      (embedding P) ∘ spatialOrbit u := by
    funext a
    exact embedding_translate P a u.toLp
  rw [he]
  exact (embedding P).contDiff.comp (spatialOrbit_smooth u)

/-- The constant-in-time cylinder field with representative `z ↦ u(z.2.1)`, independent of the
periodic variable. -/
@[expose] def field : Field P T (fun z ↦ u.field z.2.1) :=
  Field.ofLifted (ContinuousMap.const (Icc (0 : ℝ) T) (embedding P u.toLp))
    (by exact constantPath_orbit_contDiff P _ (embeddedOrbit_smooth P u))
    (fun _ z ↦ u.field z.1)
    (fun _ ↦ u.smooth.continuous.comp continuous_fst)
    (fun _ ↦ by exact embedding_representative P u.toLp u.field u.toLp_ae)
    (fun _ _ _ ↦ rfl)

/-- The path of the static field is the constant path at the embedding of `u`. -/
@[simp] theorem field_path :
    (field P T u).path=ContinuousMap.const (Icc (0 : ℝ) T) (embedding P u.toLp) := by rfl

/-- The static field has time derivative zero. -/
theorem field_time (hT : 0 ≤ T) : TimeDerivative hT (field P T u) (Field.zero P T) := by
  intro t
  change HasDerivWithinAt (fun _ : ℝ ↦ embedding P u.toLp) 0 (Icc (0 : ℝ) T) t
  exact hasDerivWithinAt_const _ _ _

/-- If `u` is classically divergence free, the static field lies in the lifted divergence-free
space for every `κ` and `m`. -/
theorem field_divergence (κ : ℝ) (m : ℝ^3)
    (hu : ∀ x, divergence u.field x = 0) (t : Icc (0 : ℝ) T) :
    (field P T u).path t ∈ divergenceFreeSpace P κ m := by
  apply mem_of_classical P κ m (embedding P u.toLp) (fun z ↦ u.field z.1)
    (embedding_representative P u.toLp u.field u.toLp_ae)
  · intro z
    exact u.smooth.comp (contDiff_const.add contDiff_fst)
  · exact lift_classical_divergence P κ m u.field u.smooth hu

/-- The `n`-th derivative of the spatial orbit is bounded by the `L²` norm of the `n`-th jet of
`u`. -/
private theorem spatialOrbit_derivative_norm (n : ℕ) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (spatialOrbit u) a‖ ≤ ‖u.jetLp n‖ := by
  let L := ContinuousLinearMap.fst ℝ ℝ^3 ℝ
  have he : spatialOrbit u=(fun b : ℝ^3 ↦ EulerLpTranslation.translation b u.toLp) ∘ L := rfl
  rw [he,L.iteratedFDeriv_comp_right u.translation_contDiff a (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ EulerLpTranslation.translation b u.toLp) a.1‖*
        ∏ _i : Fin n, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg L)
        (fun _ _ ↦ ContinuousLinearMap.norm_fst_le ℝ ℝ^3 ℝ)
    _ = ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ EulerLpTranslation.translation b u.toLp) a.1‖ := by
      norm_num
    _ ≤ ‖u.jetLp n‖ := u.norm_iteratedFDeriv_translation_le n a.1

/-- A jet bound `u.HasJetBound C R` gives the order-`q` word bound of the static field with
radius `sobolevCoefficientRadius (Fin 4) R` and amplitude `√P · amp(q, R, C)`. -/
theorem field_wordBound (q : ℕ) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hb : u.HasJetBound C R) :
    (field P T u).WordBound q (sobolevCoefficientRadius (Fin 4) R)
      (Real.sqrt P*sobolevCoefficientAmplitude (Fin 4) q R C) 0 := by
  have hF := spatialOrbit_smooth u
  have hFb (n : ℕ) (a : LiftTangent) :
      ‖iteratedFDeriv ℝ n (spatialOrbit u) a‖ ≤ C*majorant R 0 n :=
    (spatialOrbit_derivative_norm u n a).trans
        (by simpa only [majorant,Nat.add_zero,mul_assoc] using hb n)
  have hB (n : ℕ) : block standardDirection q (spatialOrbit u) n 0 ≤
      sobolevCoefficientAmplitude (Fin 4) q R C*majorant
          (sobolevCoefficientRadius (Fin 4) R) 0 n := by
    have hh := coefficientBlock_of_tensor_bound standardDirection
      (fun i ↦ by cases i using Fin.cases <;> simp [Prod.norm_def]) q (spatialOrbit u)
      hF R C hR hC hFb n 0
    have hp : (1 : ℝ) ≤ (2 : ℝ)^q := one_le_pow₀ (by norm_num)
    exact ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hp
      (block_nonneg standardDirection q (spatialOrbit u) n 0))).trans hh
  intro n
  have hc := constantPath_block_le (K := Icc (0 : ℝ) T) P standardDirection q
    (embedding P u.toLp) (embeddedOrbit_smooth P u) n 0
  have he : (fun a : LiftTangent ↦ translate P a (embedding P u.toLp)) =
      (embedding P) ∘ spatialOrbit u := by
    funext a
    exact embedding_translate P a u.toLp
  rw [he] at hc
  have hm :=
      block_comp_clm_le standardDirection q (embedding (V := ℝ^3) P) (spatialOrbit u) hF n 0
  apply hc.trans (hm.trans _)
  exact (mul_le_mul (embedding_norm P) (hB n)
    (block_nonneg standardDirection q (spatialOrbit u) n 0) (Real.sqrt_nonneg P)).trans_eq (by ring)

end Euler.StaticCylinder
