/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Assembled
import AffineCore.Assembly.Statement.Base
public import AffineCore.Assembly.Statement.LayerFacts
import AffineCore.Assembly.Construction.TotalsAux
import AffineCore.Assembly.Construction.OwnedForces
import AffineCore.Assembly.Proofs.BaseProfileSwap
import AffineCore.Assembly.Proofs.TemperatureBounded

/-!
# Theorem 7.2 (a): the forces split into base and layer forces

Each total force of the assembled solution is the base force plus the sum of the forces owned by the
layers. The layer forces vanish before planting and beyond some stage on each `[0, τ]`, the
vorticity forces of the layers are even with zero integral, and all base and layer forces are smooth
(`ForceSplittingStatement.proof`). The planting times increase to `T*`, so only finitely many layers
act before any `τ < T*`.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

namespace Assembly

open BoussinesqBlowup Planar AffineCore.Construction.Assembly.TotalsAux
open AffineCore.Construction.Assembly.OwnedForces

namespace ForceSplittingStatement

/-- From Lemma S (b): `T* > 0`, every planting time lies in `(0, T*)`, and `t_in(m) → T*`. -/
theorem plantingTimes_of_lemS_b {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : StageAnalysis.Timeline W P ε N1 k S) :
    0 < S.Tstar ∧ (∀ m, 1 ≤ m → 0 < S.tIn m ∧ S.tIn m < S.Tstar) ∧
      Tendsto S.tIn atTop (𝓝 S.Tstar) := by
  obtain ⟨hT, h1, hstage, -, hlim, -⟩ := hb
  have hpos : ∀ m, 1 ≤ m → 0 < S.tIn m := by
    intro m hm
    induction m with
    | zero => exact absurd hm (by omega)
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; rw [h1]; exact one_pos
      · have h := hstage n hn
        calc (0 : ℝ) < S.tIn n := ih hn
          _ < S.tA n := h.1
          _ < S.tOne n := h.2.1
          _ < S.tB n := h.2.2.1
          _ = S.tIn (n + 1) := h.2.2.2.1
  refine ⟨hT, fun m hm ↦ ⟨hpos m hm, ?_⟩, hlim⟩
  have h := hstage m hm
  calc S.tIn m < S.tA m := h.1
    _ < S.tOne m := h.2.1
    _ < S.tB m := h.2.2.1
    _ < S.Tstar := h.2.2.2.2.1

/-- By Proposition 7.1 (a), the base stream function is supported in the ball of radius `R_H`. -/
theorem tsupport_basePsi_subset {P : DesignParams} (hP : P.Admissible) {B : ProfileBounds}
    {S : SkeletonReadout} (h : BaseProfileSwap P B S) {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) :
    tsupport (Fields.basePsi P S t) ⊆ Metric.ball (0 : R2) P.RH := by
  have heq : Fields.basePsi P S t = fun x ↦ S.psidot t * P.H x := funext (h.2.2.2.2.2.2.2.2.1 t ht)
  rw [heq]
  exact (tsupport_mul_subset_right (f := fun _ : R2 ↦ S.psidot t) (g := P.H)).trans hP.H_support

/-- The facts `BaseLayerFacts` from the base, the planting times and the layer properties: smooth,
odd temperatures and even stream functions supported in the ball of radius `1/4`, finite norms, and
vanishing before planting. -/
private theorem facts {P : DesignParams} (hP : P.Admissible) {B : ProfileBounds}
    {S : SkeletonReadout} (hbase : BaseProfileSwap P B S)
    (hT : 0 < S.Tstar) (htIn : ∀ m, 1 ≤ m → 0 < S.tIn m ∧ S.tIn m < S.Tstar)
    (hlim : Tendsto S.tIn atTop (𝓝 S.Tstar)) {θL ψL : ℕ → ℝ → R2 → ℝ}
    (hθL : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θL m z.1 z.2) (Ico 0 S.Tstar ×ˢ univ))
    (hθLo : ∀ m, 1 ≤ m → OddOn (Ico 0 S.Tstar) (θL m))
    (hθLs : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 S.Tstar,
      tsupport (θL m t) ⊆ Metric.closedBall (0 : R2) (1 / 4))
    (hθLn : ∀ m, 1 ≤ m → ∀ j : ℕ, cnormST (Ico 0 S.Tstar) j (θL m) < ⊤)
    (hψL : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψL m z.1 z.2) (Ico 0 S.Tstar ×ˢ univ))
    (hψLe : ∀ m, 1 ≤ m → EvenOn (Ico 0 S.Tstar) (ψL m))
    (hψLs : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 S.Tstar,
      tsupport (ψL m t) ⊆ Metric.closedBall (0 : R2) (1 / 4))
    (hψLn : ∀ m, 1 ≤ m → ∀ j : ℕ, cnormST (Ico 0 S.Tstar) j (ψL m) < ⊤)
    (hv : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, t ≤ S.tIn m → ∀ x : R2, θL m t x = 0 ∧ ψL m t x = 0) :
    BaseLayerFacts S.Tstar S.tIn P.R0 P.RH (Fields.baseTheta P S) (Fields.basePsi P S) θL ψL := by
  obtain ⟨h1, h2, h3, -, -, -, -, h8, _, h10, -, h12⟩ := id hbase
  have hR := asm_R0_add_one_le_RH hP
  have hR0 := hP.two_lt_R0
  exact
    { fact_T_pos := hT
      fact_R0_le := by linarith
      fact_quarter_lt := by linarith
      fact_half_le := by linarith
      fact_tIn_pos := fun m hm ↦ (htIn m hm).1
      fact_tIn_lt := fun m hm ↦ (htIn m hm).2
      fact_tIn_lim := hlim
      fact_thetaB_smooth := h1
      fact_thetaB_odd := h2
      fact_thetaB_supp := h3
      fact_thetaB_norm := fun j ↦ (h12 j).1
      fact_PsiB_smooth := h8
      fact_PsiB_even := h10
      fact_PsiB_supp := fun t ht ↦ tsupport_basePsi_subset hP hbase ht
      fact_PsiB_norm := fun j ↦ (h12 j).2
      fact_thetaL_smooth := hθL
      fact_thetaL_odd := hθLo
      fact_thetaL_supp := hθLs
      fact_thetaL_vanish := fun m hm t _ htm x ↦ (hv m hm t htm x).1
      fact_thetaL_norm := hθLn
      fact_psiL_smooth := hψL
      fact_psiL_even := hψLe
      fact_psiL_supp := hψLs
      fact_psiL_vanish := fun m hm t _ htm x ↦ (hv m hm t htm x).2
      fact_psiL_norm := hψLn }

end ForceSplittingStatement

open Assembly.ForceSplittingStatement in
/-- Theorem 7.2 (a): the residuals of the totals are the base ones plus the layer sum of the owned
parts, which are smooth with finite norms, for every readout in full standing and layer fields in
`LayersOf`, given the cascade facts and Proposition 3.3 (b), (e). -/
theorem ForceSplittingStatement.proof (hcf : CascadeFactsClosed) (h33b : SubstForcesStatement)
    (h33e : SubstNormBoundsStatement) : ForceSplittingStatement := by
  intro W A C P B ε N1 k S hH θL ψL hL
  have hP : P.Admissible := hH.budg.skel.admissible
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := hH.budg.skel.facts
  obtain ⟨hT, htIn, hlim⟩ := plantingTimes_of_lemS_b hS.b
  obtain ⟨lθ, lψ, lv, lsθ, lsψ, loθ, leψ, -, lnθ, lnψ⟩ :=
    Assembly.TemperatureBoundedStatement.layerFacts_of_layersOf hL
      (hcf W A C P B ε N1 k S hH θL ψL hL)
  have F := facts hP (BaseProfileSwapStatement.proof W A C P B ε N1 k S hH.budg) hT htIn hlim lθ
      loθ lsθ lnθ lψ leψ
    lsψ lnψ lv
  have hφ : IsUnitBump P.phi0 := ⟨hP.phi0_smooth, hP.phi0_radial, hP.phi0_support, hP.phi0_integral⟩
  exact ⟨fun t ht x ↦ F.residual_telescope h33b hφ ht x, F.owned_locFinite P.phi0,
    fun m hm t ht htm x ↦ F.owned_eq_zero_of_le_tIn h33b hφ hm ht htm x,
    fun m hm ↦ F.ownedOmega_even_mean_zero h33b hφ hm,
    (F.base_contDiffOn h33b hφ).1, (F.base_contDiffOn h33b hφ).2.1,
    (F.base_contDiffOn h33b hφ).2.2, fun j ↦ F.base_cnormST_lt_top h33e hφ j,
    fun m hm ↦ F.owned_contDiffOn h33b hφ hm,
    fun m hm j ↦ F.owned_cnormST_lt_top h33b h33e hφ hm j⟩

end Assembly

end AffineCore
