/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.SourcesOffTube

import AffineCore.Cascade.Construction.JointReflection
public import AffineCore.Cascade.Construction.ParityCalculus
public import AffineCore.Cascade.Construction.CascadeIForcesAux

/-!
# Parity and support of the layer vorticity residual

Part (a) of Lemma 5.8 says that the vorticity residual `layerE` of a layer is even in `x` and zero
outside the tube. Evenness follows from the level parities: the summed temperature is odd and the
summed stream function even under the joint reflection (`layerE_even_LP`). The support follows from
the levels vanishing for `|a| > ℓ`, which the level invariants give
(`layerE_zero_off_tube_of_levelOK_LP`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LayerResidualSymmetry

open AffineCore.Framework.Cascade (HasParity sNegL aNegL sNegL_apply aNegL_apply)
open AffineCore.CascadeClasses (SPeriodic OffTube)
open AffineCore.Construction.Cascade.JointReflection
open AffineCore.Construction.Cascade.ParityCalculus

open AffineCore.Cascade

/-- The sum of the level temperatures up to `J` is odd under the joint reflection, given the level
parities up to `J`. -/
private theorem sumV_jointOdd_LP {Y : ℕ → LevelPair} {J : ℕ} (h : LevPar Y (J + 1)) :
    HasParity jNegL (-1) (Fields.sumUpTo J (lvV Y)) :=
  Framework.Cascade.HasParity.fsum (Finset.range (J + 1)) (fun j hj ↦ by
    have hj' := Finset.mem_range.1 hj
    have := joint_of_bi (h j hj').1.sPar (h j hj').1.aPar
    rwa [neg_mul, CascadeIForcesAux.epsSign_mul_self] at this)

/-- The sum of the level stream functions up to `J` is even under the joint reflection. -/
private theorem sumPsi_jointEven_LP (L : LayerCoeffs) {Y : ℕ → LevelPair} {J : ℕ}
    (h : LevPar Y (J + 1)) :
    HasParity jNegL 1 (Fields.sumUpTo J (PsiLv L Y)) :=
  Framework.Cascade.HasParity.fsum (Finset.range (J + 1)) (fun j hj ↦ by
    have hj' := Finset.mem_range.1 hj
    have hP := psiLv_par_56A L h hj'
    have := joint_of_bi hP.sPar hP.aPar
    rwa [CascadeIForcesAux.epsSign_mul_self] at this)

/-- The vorticity residual of the layer is even in `x`, given the level parities. -/
theorem layerE_even_LP {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {L : LayerCoeffs} {Y : ℕ → LevelPair} (h : LevPar Y (J k m + 1)) (t : ℝ)
    (x : BoussinesqBlowup.R2) : layerE P N1 k S m L Y t (-x) = layerE P N1 k S m L Y t x :=
  Eomega_natural_even (sumV_jointOdd_LP h) (sumPsi_jointEven_LP L h) _ _ _ _ t x

/-- The vorticity residual vanishes at points with `|Minv x| > ℓ` when all levels vanish for
`|a| > ℓ`. -/
private theorem layerE_zero_outside_LP {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {L : LayerCoeffs} {Y : ℕ → LevelPair} {ℓ : ℝ}
    (hV : ∀ n, n ≤ J k m → OffTube ℓ (lvV Y n)) (hW : ∀ n, n ≤ J k m → OffTube ℓ (lvW Y n))
    {t : ℝ} {x : BoussinesqBlowup.R2} (hx : ℓ < ‖S.Minv m t x‖) :
      layerE P N1 k S m L Y t x = 0 := by
  have h1 : OffTube ℓ (Fields.sumUpTo (J k m) (lvV Y)) :=
    CascadeClasses.OffTube.fsum (Finset.range (J k m + 1)) (fun j hj ↦ hV j (by
      have := Finset.mem_range.1 hj; omega))
  have h2 : OffTube ℓ (Fields.sumUpTo (J k m) (PsiLv L Y)) :=
    CascadeClasses.OffTube.fsum (Finset.range (J k m + 1)) (fun j hj ↦
      SourcesOffTube.OffTube.Psi L (hW j (by
      have := Finset.mem_range.1 hj; omega)))
  exact Eomega_natural_eq_zero h1 h2 _ _ _ _ hx

/-- The vorticity residual vanishes outside the tube of the layer when all levels vanish for
`|a| > ℓ_m`. -/
private theorem layerE_zero_off_tube_LP {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {L : LayerCoeffs} {Y : ℕ → LevelPair}
    (hV : ∀ n, n ≤ J k m → OffTube (ell P N1 m) (lvV Y n))
    (hW : ∀ n, n ≤ J k m → OffTube (ell P N1 m) (lvW Y n)) {t : ℝ} {x : BoussinesqBlowup.R2}
    (hx : x ∉ TwoScale.tube (S.Minv m t) (ell P N1 m)) : layerE P N1 k S m L Y t x = 0 :=
  layerE_zero_outside_LP hV hW (by simpa [TwoScale.tube] using hx)

/-- The level invariants give vanishing for `|a| > ℓ` when `2n + 1 ≤ rstar`. -/
theorem vanOut_of_levelOK_LP {C : AffineCore.Framework.Cascade.LevelData} {Y : ℕ → LevelPair}
    {n : ℕ} (h : C.LevelOK Y n) (hn : 2 * n + 1 ≤ C.rstar) :
    OffTube C.D.ell (lvV Y n) ∧ OffTube C.D.ell (lvW Y n) :=
  ⟨fun x hx ↦ (h.memV 0 (by omega)).suppA x hx, fun x hx ↦ (h.memW 0 (by omega)).suppA x hx⟩

/-- The vorticity residual vanishes outside the tube when the family satisfies the level invariants
of level data with radius `ℓ_m` and `2J + 1 ≤ rstar`. -/
theorem layerE_zero_off_tube_of_levelOK_LP {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {L : LayerCoeffs} {Y : ℕ → LevelPair}
    {C : AffineCore.Framework.Cascade.LevelData} (hell : C.D.ell = ell P N1 m)
    (hJ : 2 * J k m + 1 ≤ C.rstar) (hOK : ∀ n, n ≤ J k m → C.LevelOK Y n) {t : ℝ}
    {x : BoussinesqBlowup.R2} (hx : x ∉ TwoScale.tube (S.Minv m t) (ell P N1 m)) :
    layerE P N1 k S m L Y t x = 0 := by
  refine layerE_zero_off_tube_LP (fun n hn ↦ ?_) (fun n hn ↦ ?_) hx
  · exact hell ▸ (vanOut_of_levelOK_LP (hOK n hn) (by omega)).1
  · exact hell ▸ (vanOut_of_levelOK_LP (hOK n hn) (by omega)).2

end AffineCore.Construction.Cascade.LayerResidualSymmetry
