/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.Prop57iiParityAux
import AffineCore.Cascade.Construction.Prop57iiTruncAux

public import AffineCore.Cascade.Construction.Prop57iiAtAux
public import AffineCore.Cascade.Construction.LevelSourcesAux

/-!
# Proposition 5.7 (ii) from level data

Part (ii) of Proposition 5.7 (`LevelStructure`) collects the qualitative structure of the levels of
a layer: parities, zero `s` means, flatness to infinite order at the planting time, vanishing on the
flat core and the shape of level zero. `levelStructure_of_levelData` proves it for the statement's
family when it comes from framework level data whose sources are the builders of the layer
coefficients.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade
namespace LevelStructureFacts

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The cascade levels of level data with the three leaves and parity leaves, truncated at `M` with
`2M ≤ rstar + 1`, form a regular family. -/
theorem familyRegular_trunc (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (hZp : C.ParityLeafZ) (hpθ : C.ParityLeafTheta) (hpω : C.ParityLeafOmega)
    (F : ℕ → Pair) (hF : C.IsCascade F) (M : ℕ) (hM : 2 * M ≤ C.rstar + 1) :
    Decomp.FamilyRegular C.D (trunc F M) := by
  intro j
  by_cases hj : j < M
  · rw [trunc_of_lt hj]
    have hl := C.levelOK_all hZ hθ hω hF j
    have hp := parityOK_level C hZp hpθ hpω F hF j
    exact ⟨(hl.memV 0 (by omega)).smooth, (hl.memW 0 (by omega)).smooth, hp.pV, hp.pW,
      (hl.memW 0 (by omega)).mean_zero⟩
  · have hz : trunc F M j = (fun _ ↦ 0, fun _ ↦ 0) := by simp [trunc, hj]
    rw [hz]
    exact ⟨contDiffOn_const, contDiffOn_const, fun _ ↦ rfl, fun _ ↦ rfl, fun x _ ↦ smean_zero x⟩

/-- The corrections `Zq` of the truncated cascade, for `q ≤ J + 2`, are flat to infinite order at
the planting time. -/
private theorem prop_5_7_ii_flatAtTin_zq (C : LevelData)
    (L : AffineCore.Cascade.LayerCoeffs) (J : ℕ)
    (F : ℕ → Pair) (hF : C.IsCascade F) (hZ : C.LeafZ) (hθ : C.LeafTheta) (hω : C.LeafOmega)
    (hZp : C.ParityLeafZ) (hpθ : C.ParityLeafTheta) (hpω : C.ParityLeafOmega)
    (hBZ : C.calZ = Construction.Cascade.calZ C.S (Decomp.fieldsOf L))
    (hagree : Decomp.CoeffsAgree C.D C.S L (Decomp.fieldsOf L))
    (hkS : ContDiffOn ℝ ∞ L.kinv C.D.cdom) (hJ : 2 * (2 * J + 4) + 1 ≤ C.rstar) (q : ℕ)
    (hq : q ≤ J + 2) :
    AffineCore.Cascade.FlatAtTin C.D
      (AffineCore.Cascade.Zq L (AffineCore.Cascade.truncLv F (J + 1)) q) := by
  have hreg := familyRegular_trunc C hZ hθ hω hZp hpθ hpω F hF (J + 1) (by omega)
  have e := LevelSourcesAux.Zq_eqOn (Sc := C.S) (Lfw := Decomp.fieldsOf L)
    (Y := AffineCore.Cascade.truncLv F (J + 1)) hagree hkS hreg q
  obtain ⟨hN, hσ, -, -, -, -, -, -, -, hN0, hσ0⟩ := hagree
  have hW : YMem C.D C.S.wt (C.ampV q 1) 0 (dd Ltr.s.vec (trunc F (J + 1) q).2) :=
    ((C.inv_trunc (C.inv_all hZ hθ hω hF) (J + 1) (q + 1) q (Nat.lt_succ_self q)).memW 1
      (by omega)).toYMem.dd_s
  have hT : ∃ B : ℝ, YMem C.D C.S.wt B 0
      (LevelSourcesAux.zTail C.S (Decomp.fieldsOf L) (trunc F (J + 1)) q) := by
    by_cases hq0 : q = 0
    · refine ⟨0, ?_⟩
      have ez : LevelSourcesAux.zTail C.S (Decomp.fieldsOf L) (trunc F (J + 1)) q
          = fun _ ↦ 0 := funext (fun x ↦ by simp [LevelSourcesAux.zTail, hq0])
      rw [ez]
      exact YMem.zero le_rfl (fun t ht ↦ C.D.wt_nonneg ht)
    · refine ⟨C.ampZ q 0, ?_⟩
      have ez : LevelSourcesAux.zTail C.S (Decomp.fieldsOf L) (trunc F (J + 1)) q
          = C.calZ (trunc F (J + 1)) q := funext (fun x ↦ by
        simp only [LevelSourcesAux.zTail, hq0, ite_false, hBZ])
      rw [ez]
      exact ((inv_invZ_trunc C hZ hθ hω F hF (J + 1) (q + 1)).2 q (by omega)
        (Nat.lt_succ_self q)).1 0 (by omega)
  obtain ⟨B, hT⟩ := hT
  have hmem := (hW.add hT).const_mul (L.N / L.sigma)
  have hc : L.N / L.sigma * (L.sigma / L.N) = 1 := by
    rw [hN, hσ]
    field_simp
  have eZ : EqOn (AffineCore.Cascade.Zq L (AffineCore.Cascade.truncLv F (J + 1)) q)
      (fun x ↦ L.N / L.sigma * (dd Ltr.s.vec (AffineCore.Cascade.truncLv F (J + 1) q).2 x
        + LevelSourcesAux.zTail C.S (Decomp.fieldsOf L) (AffineCore.Cascade.truncLv F (J + 1)) q x))
      C.D.slab := by
    intro x hx
    have ex := e hx
    simp only at ex
    calc AffineCore.Cascade.Zq L (AffineCore.Cascade.truncLv F (J + 1)) q x
        = (L.N / L.sigma * (L.sigma / L.N))
            * AffineCore.Cascade.Zq L (AffineCore.Cascade.truncLv F (J + 1)) q x := by
          rw [hc, one_mul]
      _ = L.N / L.sigma
            * (L.sigma / L.N
              * AffineCore.Cascade.Zq L (AffineCore.Cascade.truncLv F (J + 1)) q x) :=
          mul_assoc _ _ _
      _ = _ := by rw [ex]
  intro w x hx
  have hxs : x ∈ C.D.slab := ⟨by rw [hx]; exact C.D.t0_lt_tin, by rw [hx]; exact C.D.tin_lt_Tstar⟩
  rw [ iter_congr C.D.isOpen_slab eZ _ hxs]
  exact hmem.iter_eq_zero_of_early _ x (le_of_eq hx)

/-- Proposition 5.7 (ii) for a family `Y` that is the cascade of level data with the builder sources
of `L`, when `2(2J + 4) + 1 ≤ rstar` and `kinv` lies in the time class. -/
theorem levelStructure_of_levelData (Sc : AffineCore.CascadeClasses.Scales)
    (L : AffineCore.Cascade.LayerCoeffs) (J : ℕ) (Y : ℕ → AffineCore.Cascade.LevelPair)
    (C : LevelData) (hS : C.S = Sc)
    (hBθ : C.Stheta = Construction.Cascade.Stheta C.S (Decomp.fieldsOf L))
    (hBω : C.Stomega = Construction.Cascade.Stomega C.S (Decomp.fieldsOf L))
    (hBZ : C.calZ = Construction.Cascade.calZ C.S (Decomp.fieldsOf L))
    (hagree : Decomp.CoeffsAgree C.D C.S L (Decomp.fieldsOf L)) (hreg : Decomp.CoeffsRegular C.D L)
    (kap : ℝ) (hkap : 0 ≤ kap) (hk : TMem C.D (fun _ ↦ 1) kap 0 L.kinv)
    (hJ : 2 * (2 * J + 4) + 1 ≤ C.rstar)
    (hZ : C.LeafZ) (hθ : C.LeafTheta) (hω : C.LeafOmega)
    (hZp : C.ParityLeafZ) (hpθ : C.ParityLeafTheta) (hpω : C.ParityLeafOmega)
    (hYeq : ∀ n : ℕ, n ≤ J → Y n = C.levels n) :
    AffineCore.Cascade.LevelStructure Sc.toFrame L J (AffineCore.Cascade.truncLv Y (J + 1)) := by
  have eY : AffineCore.Cascade.truncLv Y (J + 1) = AffineCore.Cascade.truncLv C.levels (J + 1) := by
    funext j
    by_cases hj : j < J + 1
    · simp only [AffineCore.Cascade.truncLv, hj, ite_true, hYeq j (by omega)]
    · simp only [AffineCore.Cascade.truncLv, hj, ite_false]
  have eD : Sc.toFrame = C.D := by
    rw [show C.D = C.S.toFrame from rfl, hS]
  rw [eY, eD]
  have hF := C.levels_isCascade
  obtain ⟨hkS, -, hrest⟩ := hreg
  have hcp : ∀ k, ContDiffOn ℝ ∞ ((Decomp.fieldsOf L).cp k) C.D.cdom := fun k ↦ (hrest k).1
  have hCm : ∀ k l, ContDiffOn ℝ ∞ ((Decomp.fieldsOf L).Cm k l) C.D.cdom :=
    fun k l ↦ (hrest k).2.2.2 l
  have hreg' := familyRegular_trunc C hZ hθ hω hZp hpθ hpω C.levels hF (J + 1)
    (by omega)
  refine levelStructure_of_cascade C L J C.levels hF hZ hθ hω hZp hpθ hpω hagree.1 hagree.2.1 kap
    hkap hk hJ (fun q ↦ ?_) (fun n _ _ ↦ ?_) (fun n hn _ ↦ ?_) (fun q hq ↦ ?_)
  · rw [Decomp.calZ_eq hagree, hBZ]
    rfl
  · rw [hBθ]
    exact LevelSourcesAux.Stheta_eqOn hagree hkS hreg' n
  · rw [hBω]
    exact LevelSourcesAux.Stomega_eqOn hagree hkS hcp hCm hreg' hn
  · exact prop_5_7_ii_flatAtTin_zq C L J C.levels hF hZ hθ hω hZp hpθ hpω hBZ hagree hkS hJ q hq

end LevelStructureFacts
end AffineCore.Construction.Cascade
