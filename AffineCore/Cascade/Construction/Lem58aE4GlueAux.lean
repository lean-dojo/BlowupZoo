/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Construction.CascadeLemmaIBridgeAux
import AffineCore.Cascade.Construction.PlanarMeanAux
import AffineCore.Cascade.Construction.CascadeIForcesRegAux
import PDE.Analysis.Calculus.Laplacian.Regularity

/-!
# Zero integral of the layer vorticity residual

Glue for part (a) of Lemma 5.8. The fields of a layer are regular (part (i) of the cascade lemma,
`reg_e4`) and vanish outside the ball of radius `1/4` (`vanish_off_ball_e4`). With
`PlanarMeanAux.integral_Etilde_eq_zero` this gives that the vorticity residual
`∂_t Δψ + (D x + ∇⊥ψ) · ∇Δψ - ∂_0 θ` of the layer on a trace free linear background is integrable
with integral zero at every time of the slab (`layer_Etilde_integral`).
-/

public section

noncomputable section
open Real Set MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LayerResidualIntegral

open BoussinesqBlowup AffineCore.Planar AffineCore.Planar.Slab
open AffineCore.Cascade AffineCore.Construction.Cascade.LevelsOfLayerAux

/-- `[0, T*)` is a time slab when `T* > 0`. -/
private theorem isTimeSlab_e4 (S : AffineCore.SkeletonReadout) (hT : 0 < S.Tstar) :
    IsTimeSlab (Ico 0 S.Tstar) :=
  Or.inr ⟨S.Tstar, hT, rfl⟩

/-- Under the layer hypotheses, for a family starting at `V0of`, `W0of` and solving its forced
systems, the regularity part `cascadeLemma_i_reg` of the cascade lemma holds. -/
theorem reg_e4 {W : AffineCore.LemmaSWindows} {P : AffineCore.DesignParams}
    {B : AffineCore.ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : AffineCore.SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ}
    {Sc : AffineCore.CascadeClasses.Scales} {L : LayerCoeffs} {Minv : ℝ → AffineCore.Mat2}
    {ah bh : ℝ → ℝ}
    (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh)
    {Y : ℕ → LevelPair} (h0 : Y 0 = (V0of P N1 k S m Sc, W0of P N1 k S m Sc))
    (hsol : ∀ n, 1 ≤ n → n ≤ AffineCore.J k m →
      AffineCore.Cascade.SolvesForced Sc.toFrame ah bh (AffineCore.Cascade.fPair L Y n)
        (AffineCore.Cascade.yPair Y n))
    (hMs : ContDiffOn ℝ ∞ Minv Sc.toFrame.cdom)
    (hzI : ∀ t ∈ Sc.toFrame.I, S.zeta m t = TwoScale.covec (Minv t) L.p) :
    cascadeLemma_i_reg P N1 k S m L Y :=
  CascadeLemmaIBridgeAux.reg_of_layer h52f CRc H h0 hsol hMs
    (CascadeIForcesRegAux.cd_covecVec hMs L.p) hzI

/-- If the layer is regular and its tube lies in the ball of radius `1/4`, the layer temperature and
stream function vanish outside that ball on `[0, T*)`. -/
private theorem vanish_off_ball_e4 {P : AffineCore.DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : AffineCore.SkeletonReadout}
    {m : ℕ} {L : LayerCoeffs} {Y : ℕ → LevelPair} (hreg : cascadeLemma_i_reg P N1 k S m L Y)
    (hball : ∀ τ ∈ S.Iwin m, TwoScale.tube (S.Minv m τ) (AffineCore.ell P N1 m) ⊆
      Metric.closedBall (0 : R2) (1 / 4)) :
    (∀ τ ∈ Ico 0 S.Tstar, ∀ y : R2, 1 / 4 < ‖y‖ → layerTheta P N1 k S m Y τ y = 0) ∧
      (∀ τ ∈ Ico 0 S.Tstar, ∀ y : R2, 1 / 4 < ‖y‖ → layerPsi P N1 k S m L Y τ y = 0) := by
  obtain ⟨-, -, hvan, htube⟩ := hreg
  have key : ∀ τ ∈ Ico 0 S.Tstar, ∀ y : R2, 1 / 4 < ‖y‖ →
      layerTheta P N1 k S m Y τ y = 0 ∧ layerPsi P N1 k S m L Y τ y = 0 := by
    intro τ hτ y hy
    rcases le_or_gt τ (S.tIn m) with h | h
    · exact hvan τ h y
    · have hI : τ ∈ S.Iwin m := ⟨h.le, hτ.2⟩
      refine htube τ hτ y (fun hmem ↦ ?_)
      have := hball τ hI hmem
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
  exact ⟨fun τ hτ y hy ↦ (key τ hτ y hy).1, fun τ hτ y hy ↦ (key τ hτ y hy).2⟩

/-- Under the layer hypotheses, with the tube in the ball of radius `1/4` and `tr D = 0`, the
vorticity residual of the layer on the linear background `D` is integrable on the plane with
integral zero. -/
theorem layer_Etilde_integral {W : AffineCore.LemmaSWindows} {P : AffineCore.DesignParams}
    {B : AffineCore.ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : AffineCore.SkeletonReadout} {m : ℕ}
    {Cb Cprime cj : ℕ → ℝ} {Sc : AffineCore.CascadeClasses.Scales} {L : LayerCoeffs}
    {Minv : ℝ → AffineCore.Mat2}
    {ah bh : ℝ → ℝ} (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh)
    {Y : ℕ → LevelPair} (h0 : Y 0 = (V0of P N1 k S m Sc, W0of P N1 k S m Sc))
    (hsol : ∀ n, 1 ≤ n → n ≤ AffineCore.J k m →
      AffineCore.Cascade.SolvesForced Sc.toFrame ah bh (AffineCore.Cascade.fPair L Y n)
        (AffineCore.Cascade.yPair Y n))
    (hMs : ContDiffOn ℝ ∞ Minv Sc.toFrame.cdom)
    (hzI : ∀ t ∈ Sc.toFrame.I, S.zeta m t = TwoScale.covec (Minv t) L.p)
    (hball : ∀ τ ∈ S.Iwin m, TwoScale.tube (S.Minv m τ) (AffineCore.ell P N1 m) ⊆
      Metric.closedBall (0 : R2) (1 / 4))
    (D : R2 →L[ℝ] R2) (htr : Mat2.tr D = 0) {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) :
    Integrable (fun x ↦ pdt (fun τ y ↦ Δ (layerPsi P N1 k S m L Y τ) y) t x
        + advect (fun y ↦ D y + perpGrad (layerPsi P N1 k S m L Y t) y)
            (fun y ↦ Δ (layerPsi P N1 k S m L Y t) y) x - pd 0 (layerTheta P N1 k S m Y t) x)
      ∧ ∫ x, (pdt (fun τ y ↦ Δ (layerPsi P N1 k S m L Y τ) y) t x
        + advect (fun y ↦ D y + perpGrad (layerPsi P N1 k S m L Y t) y)
            (fun y ↦ Δ (layerPsi P N1 k S m L Y t) y) x -
              pd 0 (layerTheta P N1 k S m Y t) x) = 0 := by
  have hreg := reg_e4 h52f CRc H h0 hsol hMs hzI
  obtain ⟨hθR, hψR⟩ := vanish_off_ball_e4 hreg hball
  have hT : 0 < S.Tstar := lt_of_le_of_lt ht.1 ht.2
  exact PlanarMeanAux.integral_Etilde_eq_zero (isTimeSlab_e4 S hT) hreg.1 hreg.2.1 hθR hψR D htr ht

/-- A regular layer has the pointwise `C²` and differentiability facts that `ownedOmega_child_58`
asks for, at every time after planting. -/
theorem layer_pointwise_reg {P : AffineCore.DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : AffineCore.SkeletonReadout}
    {m : ℕ} {L : LayerCoeffs} {Y : ℕ → LevelPair} (hreg : cascadeLemma_i_reg P N1 k S m L Y)
    {t : ℝ} (ht : t ∈ Ioo (S.tIn m) S.Tstar) (htin : 0 < S.tIn m) (x : R2) :
    (∀ᶠ τ in 𝓝 t, ContDiffAt ℝ 2 (layerPsi P N1 k S m L Y τ) x) ∧
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (layerPsi P N1 k S m L Y t) y) ∧
      DifferentiableAt ℝ (fun τ ↦ Δ (layerPsi P N1 k S m L Y τ) x) t ∧
      DifferentiableAt ℝ (fun y ↦ Δ (layerPsi P N1 k S m L Y t) y) x ∧
      DifferentiableAt ℝ (layerTheta P N1 k S m Y t) x := by
  obtain ⟨hθ, hψ, -, -⟩ := hreg
  have hT : 0 < S.Tstar := htin.trans (ht.1.trans ht.2)
  have hS := isTimeSlab_e4 S hT
  have ht0 : 0 < t := htin.trans ht.1
  have htS : t ∈ Ico 0 S.Tstar := ⟨ht0.le, ht.2⟩
  have hnhds : ∀ᶠ τ in 𝓝 t, τ ∈ Ico 0 S.Tstar :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds (⟨ht0, ht.2⟩ : t ∈ Ioo 0 S.Tstar))
      (fun τ hτ ↦ ⟨hτ.1.le, hτ.2⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hnhds.mono (fun τ hτ ↦
        ((slice_contDiff hψ hτ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  · exact Filter.Eventually.of_forall
      (fun y ↦ ((slice_contDiff hψ htS).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  · have hL := laplacian_slice_contDiffOn_of_le hS hψ (m := 1) PlanarMeanAux.one_two_le_infty_pm
    exact (differentiableWithinAt_time hS hL one_ne_zero htS x).differentiableAt (Ici_mem_nhds ht0)
  · exact ((slice_contDiff hψ htS).laplacian (k := 1) PlanarMeanAux.one_two_le_infty_pm
      |>.differentiable one_ne_zero) x
  · exact ((slice_contDiff hθ htS).differentiable (by simp)) x

end AffineCore.Construction.Cascade.LayerResidualIntegral
