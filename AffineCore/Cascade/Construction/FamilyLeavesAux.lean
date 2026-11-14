/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.LeafT1Aux

public import AffineCore.Cascade.Construction.Builders
import AffineCore.Cascade.Construction.LeafT2Aux
import AffineCore.Cascade.Framework.LeafParity

/-!
# The leaf families of the cascade

We collect the leaves of the source terms into the three leaf families of the level data: the
temperature leaf `LeafTheta` (`T1`, `T2`, `T3`), the vorticity leaf `LeafOmega` (`U1` to `U5`) and
the correction leaf `LeafZ` (`Z1`, `Z2`), with the row constants `rowTheta`, `rowOmega` and
`rowCalZ` summed from the leaves. `familyLeaves_fl` and `familyParity_fl` give the three bounds and
the three parity leaves at once, from the time class bounds `CoeffMem` of the layer coefficients.
-/

public section

noncomputable section
open Real

namespace AffineCore.Construction.Cascade.FamilyLeavesAux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The time class bounds of the layer coefficients that the leaves use: `kinv` with amplitudes
`kap r`, `cp`, `Cm` and `e1t` with `Cbar r * piL`, and `Gt` with `Cbar r * piL²`, for all orders
`r ≤ rstar`. -/
structure CoeffMem (C : LevelData) (L : LayerCoeffFns) (kap Cbar : ℕ → ℝ) : Prop where
  /-- The bounds on `kinv` are nonnegative. -/
  fl_kap : ∀ r, 0 ≤ kap r
  /-- The bounds `Cbar` are nonnegative. -/
  fl_Cbar : ∀ r, 0 ≤ Cbar r
  /-- `kinv` lies in the time class with amplitude `kap r`. -/
  fl_kinv : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r L.kinv
  /-- The mixed coefficients lie in the time class with amplitude `Cbar r * piL`. -/
  fl_cp : ∀ r, r ≤ C.rstar → ∀ (k : Fin 2), TMem C.D (fun _ ↦ 1) (Cbar r * C.S.piL) r (L.cp k)
  /-- The metric coefficients lie in the time class with amplitude `Cbar r * piL`. -/
  fl_Cm : ∀ r, r ≤ C.rstar → ∀ (k l : Fin 2), TMem C.D (fun _ ↦ 1) (Cbar r * C.S.piL) r (L.Cm k l)
  /-- The gradient coefficients lie in the time class with amplitude `Cbar r * piL²`. -/
  fl_Gt : ∀ r, r ≤ C.rstar → ∀ (k : Fin 2), TMem C.D (fun _ ↦ 1) (Cbar r * C.S.piL ^ 2) r (L.Gt k)
  /-- The buoyancy coefficients lie in the time class with amplitude `Cbar r * piL`. -/
  fl_e1t : ∀ r, r ≤ C.rstar → ∀ (k : Fin 2), TMem C.D (fun _ ↦ 1) (Cbar r * C.S.piL) r (L.e1t k)

/-- The row constants of the temperature leaf, the sum of those of `T1`, `T2` and `T3`. -/
def rowTheta (kap Cbar : ℕ → ℝ) (Ybr : ℝ) (r : ℕ) : ℝ :=
  LeafT1Aux.cT1 kap Cbar r + LeafT2Aux.rowT2 Ybr kap r + LevelData.cT3 kap Ybr r

/-- The row constants of the vorticity leaf, the sum of those of `U1` to `U5`. -/
def rowOmega (kap Cbar : ℕ → ℝ) (Ybr : ℝ) (r : ℕ) : ℝ :=
  LeafU1Aux.constU1 kap Cbar r + LeafU2Aux.rowU2 kap Cbar r + LevelData.cU3 Cbar r
    + LeafU4Aux.constU4 kap Ybr r + LeafU5Aux.rowU5 kap Ybr r

/-- The row constants of the correction leaf, the sum of those of `Z1` and `Z2`. -/
def rowCalZ (kap Cbar : ℕ → ℝ) (r : ℕ) : ℝ :=
  LevelData.cZ1 kap Cbar r + LevelData.cZ2 kap Cbar r

/-- The temperature row constants are nonnegative. -/
theorem rowTheta_nonneg {kap Cbar : ℕ → ℝ} {Ybr : ℝ} (hkap : ∀ r, 0 ≤ kap r)
    (hCbar : ∀ r, 0 ≤ Cbar r) (hYbr : 0 ≤ Ybr) (r : ℕ) : 0 ≤ rowTheta kap Cbar Ybr r := by
  unfold rowTheta LeafT1Aux.cT1 LevelData.cT3
  have := hkap (r + 1); have := hkap (r + 3); have := hCbar r
  have := LeafT2Aux.rowT2_nonneg (kap := kap) hYbr hkap r
  positivity

/-- The vorticity row constants are nonnegative. -/
theorem rowOmega_nonneg {kap Cbar : ℕ → ℝ} {Ybr : ℝ} (hkap : ∀ r, 0 ≤ kap r)
    (hCbar : ∀ r, 0 ≤ Cbar r) (hYbr : 0 ≤ Ybr) (r : ℕ) : 0 ≤ rowOmega kap Cbar Ybr r := by
  unfold rowOmega LeafU1Aux.constU1 LeafU2Aux.rowU2 LevelData.cU3 LeafU4Aux.constU4
    LeafU4Aux.constU4half LeafU5Aux.rowU5
  have := hkap (r + 1); have := hkap (r + 3); have := hCbar r; have := hCbar (r + 1)
  positivity

/-- The correction row constants are nonnegative. -/
theorem rowCalZ_nonneg {kap Cbar : ℕ → ℝ} (hkap : ∀ r, 0 ≤ kap r) (hCbar : ∀ r, 0 ≤ Cbar r)
    (r : ℕ) : 0 ≤ rowCalZ kap Cbar r := by
  unfold rowCalZ LevelData.cZ1 LevelData.cZ2
  have := hkap r; have := hkap (r + 2); have := hCbar r
  positivity

/-- The leaf constants of the level data, made of the three row constant sequences. -/
def leafConstsOf (kap Cbar : ℕ → ℝ) (Ybr : ℝ) (hkap : ∀ r, 0 ≤ kap r) (hCbar : ∀ r, 0 ≤ Cbar r)
    (hYbr : 0 ≤ Ybr) : LeafConsts where
  cth := rowTheta kap Cbar Ybr
  com := rowOmega kap Cbar Ybr
  cZ := rowCalZ kap Cbar
  cth_nonneg := rowTheta_nonneg hkap hCbar hYbr
  com_nonneg := rowOmega_nonneg hkap hCbar hYbr
  cZ_nonneg := rowCalZ_nonneg hkap hCbar

/-- The temperature leaf holds when the source of the level data is `Stheta` and its row constants
are `rowTheta`, given the coefficient bounds `CoeffMem`. -/
private theorem leafTheta_fl (C : LevelData) (L : LayerCoeffFns) {kap Cbar : ℕ → ℝ}
    (hm : CoeffMem C L kap Cbar)
    (hS : C.Stheta = Stheta C.S L) (hc : C.cth = rowTheta kap Cbar C.U.Ybr) : C.LeafTheta := by
  have h1 := LeafT1Aux.leafS_T1 C hm.fl_kap hm.fl_Cbar hm.fl_kinv hm.fl_Gt
  have h2 := LeafT2Aux.leafS_T2_guarded C hm.fl_kap hm.fl_kinv
  have h3 := LevelData.leafS_T3 C hm.fl_kap hm.fl_kinv
  have h := LevelData.TermLeafS.add C (LevelData.TermLeafS.add C h1 h2) h3
  change C.TermLeafS C.Stheta C.cth
  rw [hS, hc]
  exact LevelData.TermLeafS.of_eq C h (fun F n x ↦ rfl)

/-- The vorticity leaf holds when the source and correction of the level data are `Stomega` and
`calZ` and its row constants are `rowOmega`, given the coefficient bounds. -/
private theorem leafOmega_fl (C : LevelData) (L : LayerCoeffFns) {kap Cbar : ℕ → ℝ}
    (hm : CoeffMem C L kap Cbar)
    (hS : C.Stomega = Stomega C.S L) (hZ : C.calZ = calZ C.S L)
    (hc : C.com = rowOmega kap Cbar C.U.Ybr) : C.LeafOmega := by
  have h1 := LeafU1Aux.termU1_leafS C hm.fl_kap hm.fl_Cbar hm.fl_kinv hm.fl_cp
  have h2 := LeafU2Aux.leafS_U2_guarded C hm.fl_kap hm.fl_Cbar hm.fl_kinv hm.fl_Cm
  have h3 := LevelData.leafS_U3 C hm.fl_Cbar hm.fl_e1t
  have h4 := LeafU4Aux.leafS_U4_ofLayer C hm.fl_kap hm.fl_kinv
  have h5 := LeafU5Aux.leafS_U5_guarded C hm.fl_kap hm.fl_kinv
  have h := LevelData.TermLeafS.add C (LevelData.TermLeafS.add C
    (LevelData.TermLeafS.add C (LevelData.TermLeafS.add C h1 h2) h3) h4) h5
  change C.TermLeafS C.Stomega C.com
  rw [hS, hc]
  refine LevelData.TermLeafS.of_eq C h (fun F n x ↦ ?_)
  change U1 C.S L F n x + U2 C.S L F n x + U3 C.S L F n x + U4 C.S L F n x + U5 C.S L F n x = _
  rw [U1_eq, U2_eq, U3_eq, U4_eq C L F n hZ, U5_eq C L F n hZ]

/-- The correction leaf holds when the correction of the level data is `calZ` and its row constants
are `rowCalZ`, given the coefficient bounds. -/
private theorem leafZ_fl (C : LevelData) (L : LayerCoeffFns) {kap Cbar : ℕ → ℝ}
    (hm : CoeffMem C L kap Cbar)
    (hZ : C.calZ = calZ C.S L) (hc : C.cZ = rowCalZ kap Cbar) : C.LeafZ := by
  have h1 := LevelData.leafZ_Z1 C hm.fl_kap hm.fl_Cbar hm.fl_kinv hm.fl_cp
  have h2 := LevelData.leafZ_Z2 C hm.fl_kap hm.fl_Cbar hm.fl_kinv hm.fl_Cm
  have h := LevelData.TermLeafZ.add C h1 h2
  change C.TermLeafZ C.calZ C.cZ
  rw [hZ, hc]
  exact LevelData.TermLeafZ.of_eq C h (fun F q x ↦ rfl)

/-- The correction `calZ` has the parity of its level. -/
private theorem parityLeafZ_fl (C : LevelData) (L : LayerCoeffFns) (hZ : C.calZ = calZ C.S L) :
    C.ParityLeafZ := by
  have h := (LeafParity.parityZ_Z1 C L.kinv L.cp).add (LeafParity.parityZ_Z2 C L.kinv L.Cm)
  change LevelData.TermParityZ C.calZ
  rw [hZ]
  exact h.of_eq (fun F q x ↦ rfl)

/-- The temperature source `Stheta` has the parity of a temperature of its level. -/
private theorem parityLeafTheta_fl (C : LevelData) (L : LayerCoeffFns)
    (hS : C.Stheta = Stheta C.S L) :
    C.ParityLeafTheta := by
  have h :=
    ((LeafT1Aux.parity_T1 C L.kinv L.Gt C.calZ).add (LeafT2Aux.parity_T2 C.S L.kinv C.calZ)).add
    (LeafParity.parityTheta_T3 C L.kinv C.calZ)
  change LevelData.TermParityTheta C.calZ C.Stheta
  rw [hS]
  exact h.of_eq (fun F n x ↦ rfl)

/-- The vorticity source `Stomega` has the parity of a vorticity source of its level. -/
private theorem parityLeafOmega_fl (C : LevelData) (L : LayerCoeffFns)
    (hS : C.Stomega = Stomega C.S L) (hZ : C.calZ = calZ C.S L) : C.ParityLeafOmega := by
  have h := ((((LeafU1Aux.termU1_parity C L.kinv L.cp C.calZ).add
      (LeafU2Aux.parity_U2 C L.Cm L.kinv C.calZ)).add (LeafParity.parityOmega_U3 C
        L.e1t C.calZ)).add
      (LeafU4Aux.parity_U4 C L.kinv)).add (LeafU5Aux.parity_U5 C L.kinv)
  change LevelData.TermParityOmega C.calZ C.Stomega
  rw [hS]
  refine h.of_eq (fun F n x ↦ ?_)
  change U1 C.S L F n x + U2 C.S L F n x + U3 C.S L F n x + U4 C.S L F n x + U5 C.S L F n x = _
  rw [U1_eq, U2_eq, U3_eq, U4_eq C L F n hZ, U5_eq C L F n hZ]

/-- The three leaf bounds of the level data, when its sources are the builders of these coefficients
and its leaf constants are `leafConstsOf`. -/
theorem familyLeaves_fl (C : LevelData) (L : LayerCoeffFns) {kap Cbar : ℕ → ℝ}
    (hm : CoeffMem C L kap Cbar) (hS : C.Stheta = Stheta C.S L) (hO : C.Stomega = Stomega C.S L)
    (hZ : C.calZ = calZ C.S L)
    (hLC : C.LC = leafConstsOf kap Cbar C.U.Ybr hm.fl_kap hm.fl_Cbar C.U.Ybr_nonneg) :
    C.LeafZ ∧ C.LeafTheta ∧ C.LeafOmega :=
  ⟨leafZ_fl C L hm hZ (by change C.LC.cZ = _; rw [hLC]; rfl),
    leafTheta_fl C L hm hS (by change C.LC.cth = _; rw [hLC]; rfl),
    leafOmega_fl C L hm hO hZ (by change C.LC.com = _; rw [hLC]; rfl)⟩

/-- The three parity leaves of the level data, when its sources are the builders of these
coefficients. -/
theorem familyParity_fl (C : LevelData) (L : LayerCoeffFns) (hS : C.Stheta = Stheta C.S L)
    (hO : C.Stomega = Stomega C.S L) (hZ : C.calZ = calZ C.S L) :
    C.ParityLeafZ ∧ C.ParityLeafTheta ∧ C.ParityLeafOmega :=
  ⟨parityLeafZ_fl C L hZ, parityLeafTheta_fl C L hS, parityLeafOmega_fl C L hO hZ⟩

end AffineCore.Construction.Cascade.FamilyLeavesAux
