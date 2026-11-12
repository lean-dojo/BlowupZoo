/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascadeLemmaIBridgeAux
import AffineCore.Cascade.Construction.LayerHypsOfAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.LevelSettingFacets

/-!
# Cascade lemma (i): parity of a layer

The layer temperature is odd, and its stream function and vorticity are even on `[0, T*)`
(`cascadeLemma_i_par_closed.proof`). The proof needs no table coefficients and no threshold, so it
uses the zero table `zeroTableClipar`, which other parts reuse.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Cascade

namespace cascadeLemma_i_par_closed.aux

open AffineCore.Construction.Cascade

/-- Transposition of planar matrices as a continuous linear map. -/
private def transposeLClipar : Mat2 →L[ℝ] Mat2 :=
  LinearMap.toContinuousLinearMap
    { toFun := Mat2.transpose
      map_add' := fun A B ↦ by simp [Mat2.transpose]
      map_smul' := fun c A ↦ by simp [Mat2.transpose] }

/-- The covector `M⁻ᵀ p` is smooth in time where `M⁻¹` is. -/
theorem covec_smooth_clipar {U : Set ℝ} {Minv : ℝ → Mat2} (h : ContDiffOn ℝ ∞ Minv U) (p : R2) :
    ContDiffOn ℝ ∞ (fun t ↦ TwoScale.covec (Minv t) p) U := by
  have hfun : (fun t ↦ TwoScale.covec (Minv t) p)
      = (fun A : Mat2 ↦ (ContinuousLinearMap.apply ℝ R2 p) (transposeLClipar A)) ∘ Minv := by rfl
  rw [hfun]
  exact (((ContinuousLinearMap.apply ℝ R2 p).comp transposeLClipar).contDiff).comp_contDiffOn h

/-- The level table with all coefficients zero. -/
def zeroTableClipar : LevelTableCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The zero level table has nonnegative coefficients. -/
theorem zeroTable_clipar_nonneg : zeroTableClipar.CoeffsNonneg :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

end cascadeLemma_i_par_closed.aux

/-- Lemma 5.3 (i), parity, from Lemma 5.2 (f). Under the cascade hypotheses `layerTheta` is odd and
`layerPsi`, `layerOmega` are even on `[0, T*)`. -/
theorem cascadeLemma_i_par_closed.proof (h52f : ClassAlgebraStatement) :
    cascadeLemma_i_par_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  refine ⟨cascadeLemma_i_par_closed.aux.zeroTableClipar,
      cascadeLemma_i_par_closed.aux.zeroTable_clipar_nonneg, fun _ ↦ 0, fun _ ↦ le_rfl, 0,
    fun N1 k S hStd _ _ _ m _ K Θb Ψb L Minv ah bh Sc Y hhyp ↦ ?_⟩
  obtain ⟨hH, -, hSc, hPins, hYstar, hSet⟩ := hhyp
  have H := Construction.Cascade.LayerHypsOfAux.layerHyps_of hStd.skel.valid hH.base hSc
      hPins hYstar hSet
  have hMs := hSet.data.Minv_smooth
  exact Construction.Cascade.CascadeLemmaIBridgeAux.par_of_layer h52f CRc H
    (Construction.Cascade.LayerHypsOfAux.levelEqs_h0 hSet)
      (Construction.Cascade.LayerHypsOfAux.levelEqs_hsol hSet)
    hMs (cascadeLemma_i_par_closed.aux.covec_smooth_clipar hMs L.p) (fun t ht ↦
      hSet.data.zeta_eq ht)

end AffineCore.Cascade
