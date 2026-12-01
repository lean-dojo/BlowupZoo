/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Construction.LayerHypsOfAux
import AffineCore.Cascade.Construction.LevelStructureExistence

/-!
# Proposition 5.7 (ii) and existence from the layer hypotheses

We apply the level data of a layer (`LevelsOfLayerAux.dataOf`) to Proposition 5.7.
`levelStructure_of_layerHyps` gives part (ii) for a family in the level setting of the layer, and
`exists_levelFamily_of_layerHyps` gives the existence part, a level family with `J = 2 k_m + 8`
levels.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade
namespace LevelStructureFacts

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- Under the layer hypotheses, `L` agrees with `fieldsOf L` at the layer scales and has smooth
coefficients. -/
private theorem coeffsAgree_and_regular_of_layerHyps {W : StageWindows} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ}
    {Sc : AffineCore.CascadeClasses.Scales} {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2}
    {ah bh : ℝ → ℝ}
    (H : LevelsOfLayerAux.LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) :
    Decomp.CoeffsAgree Sc.toFrame Sc L (Decomp.fieldsOf L)
      ∧ Decomp.CoeffsRegular Sc.toFrame L := by
  have hN0 : Sc.N ≠ 0 := (zero_lt_one.trans Sc.one_lt_N).ne'
  have hs0 : Sc.sigma ≠ 0 := (zero_lt_one.trans_le Sc.one_le_sigma).ne'
  obtain ⟨-, -, -, -, -, -, hN, hsig, hp⟩ := LayerHypsOfAux.scales_split H.hSc
  exact ⟨Decomp.coeffsAgree_fieldsOf (H.hN.trans hN.symm) (H.hsig.trans hsig.symm)
      (H.hp.trans hp.symm) H.hone hN0 hs0,
    ⟨H.hkinv, H.hkap, fun j ↦ ⟨H.hcp j, H.hGt j, H.he1 j, fun l ↦ H.hCm j l⟩⟩⟩

/-- Proposition 5.7 (ii) for a family in the level setting of layer `m`, under the layer hypotheses.
-/
theorem levelStructure_of_layerHyps {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ}
    {Sc : AffineCore.CascadeClasses.Scales} {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2}
    {ah bh : ℝ → ℝ} (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LevelsOfLayerAux.LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh)
    (Y : ℕ → AffineCore.Cascade.LevelPair)
    (hLS : AffineCore.Cascade.LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m)
      (S.ramp P N1 k m) (S.Theta m) (S.OmegaHat P N1 m)
      (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t)
      P.F P.fBump ah bh (AffineCore.J k m) Y) :
    AffineCore.Cascade.LevelStructure Sc.toFrame L (AffineCore.J k m)
      (AffineCore.Cascade.truncLv Y (AffineCore.J k m + 1)) := by
  obtain ⟨hZ, hθ, hω⟩ := LevelsOfLayerAux.leaves_of h52f CRc H
  obtain ⟨hZp, hpθ, hpω⟩ := LevelsOfLayerAux.parityLeaves_of CRc H
  obtain ⟨hagree, hreg⟩ := coeffsAgree_and_regular_of_layerHyps H
  have hm := LevelsOfLayerAux.coeffMem_of h52f CRc H
  have hJ1 : 2 * AffineCore.J k m ≤ AffineCore.Cascade.rStar k m + 1 := by
    unfold AffineCore.J AffineCore.Cascade.rStar; omega
  have hJ : 2 * (2 * AffineCore.J k m + 4) + 1 ≤ (LevelsOfLayerAux.dataOf CRc H).rstar := by
    change _ ≤ AffineCore.Cascade.rStar k m
    unfold AffineCore.J AffineCore.Cascade.rStar; omega
  have hYeq := LevelsOfLayerAux.levels_of h52f CRc H hJ1 (LayerHypsOfAux.levelEqs_h0 hLS)
    (LayerHypsOfAux.levelEqs_hsol hLS)
  exact levelStructure_of_levelData Sc L (AffineCore.J k m) Y (LevelsOfLayerAux.dataOf CRc H)
    rfl rfl rfl rfl hagree hreg (LevelsOfLayerAux.kapOf CRc H 0)
    (LevelsOfLayerAux.kap_of_nonneg CRc H 0) (hm.fl_kinv 0 (Nat.zero_le _)) hJ hZ hθ hω hZp hpθ hpω
    hYeq

/-- Under the layer hypotheses there is a family of levels satisfying `LevelFamilyOK` with the
ramped amplitudes of layer `m`, the profile `F`, the bump `fBump` and `J k m` levels. -/
theorem exists_levelFamily_of_layerHyps {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ}
    {Sc : AffineCore.CascadeClasses.Scales} {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2}
    {ah bh : ℝ → ℝ} (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LevelsOfLayerAux.LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) :
    ∃ Y : ℕ → AffineCore.Cascade.LevelPair,
      AffineCore.Cascade.LevelFamilyOK Sc.toFrame L (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
        (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (AffineCore.J k m)
        Y := by
  obtain ⟨hZ, hθ, hω⟩ := LevelsOfLayerAux.leaves_of h52f CRc H
  obtain ⟨hZp, hpθ, hpω⟩ := LevelsOfLayerAux.parityLeaves_of CRc H
  obtain ⟨hagree, hreg⟩ := coeffsAgree_and_regular_of_layerHyps H
  have hJ : 2 * AffineCore.J k m + 1 ≤ (LevelsOfLayerAux.dataOf CRc H).rstar := by
    change _ ≤ AffineCore.Cascade.rStar k m
    unfold AffineCore.J AffineCore.Cascade.rStar; omega
  have hA : ∀ t ∈ (LevelsOfLayerAux.dataOf CRc H).D.cdom,
      (LevelsOfLayerAux.dataOf CRc H).Acoef t = AffineCore.Cascade.ampOp (ah t) (bh t) :=
    fun t _ ↦ (AmpOpBridge.ampOp_eq_antidiag (ah t) (bh t)).symm
  exact ⟨(LevelsOfLayerAux.dataOf CRc H).levels,
    levelFamilyOK_levels (LevelsOfLayerAux.dataOf CRc H) L ah bh
      (fun t ↦ S.ramp P N1 k m t * S.Theta m t) (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t)
      P.F P.fBump hZ hθ hω hZp hpθ hpω rfl rfl hagree hreg hA rfl rfl (AffineCore.J k m) hJ⟩

end LevelStructureFacts
end AffineCore.Construction.Cascade
