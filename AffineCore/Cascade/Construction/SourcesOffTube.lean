/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.LevelOps
public import AffineCore.Cascade.Framework.Operators
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Support off the tube for Proposition 5.7 (i)

`OffTube ℓ φ` says that `φ` vanishes where `|a| > ℓ`, outside the tube of the layer. The class
`YMem` of Proposition 5.7 (i) asks for this support. It passes through every operator of the
recursion (`AffineCore.Cascade.Framework.Operators`), and here through the stream function and so
to all corrections and sources of a family whose levels are supported in the tube.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.SourcesOffTube

open AffineCore.Cascade
open AffineCore.CascadeClasses

/-- The stream function keeps vanishing off the tube. -/
theorem OffTube.Psi {ℓ : ℝ} (L : LayerCoeffs) {X : CascadeClasses.P3 → ℝ}
    (hX : OffTube ℓ X) : OffTube ℓ (AffineCore.Cascade.Psi L X) :=
  (OffTube.tcoef_mul L.kinv hX.sAnti).const_mul (L.N * L.sigma)⁻¹

/-- The stream functions of a family supported in the tube vanish off the tube. -/
theorem OffTube.PsiLv {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (i : ℕ) :
    OffTube ℓ (AffineCore.Cascade.PsiLv L Y i) :=
  OffTube.Psi L (hY i).2

/-- The flat corrections of a family supported in the tube vanish off the tube. -/
theorem OffTube.Zflat {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) :
    ∀ q : ℕ, OffTube ℓ (AffineCore.Cascade.Zflat L Y q)
  | 0 => OffTube.zero ℓ
  | 1 => (OffTube.D1 L.cp (OffTube.PsiLv L hY 0)).const_mul L.N
  | q + 2 => ((OffTube.D1 L.cp (OffTube.PsiLv L hY (q + 1))).const_mul L.N).add
      (OffTube.DeltaM L.Cm (OffTube.PsiLv L hY q))

/-- The corrections `Zq` of a family supported in the tube vanish off the tube. -/
theorem OffTube.Zq {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (q : ℕ) :
    OffTube ℓ (AffineCore.Cascade.Zq L Y q) := by
  intro x hx
  have h1 := (((OffTube.PsiLv L hY q).dd Ltr.s.vec).dd Ltr.s.vec) x hx
  have h2 := OffTube.Zflat L hY q x hx
  change L.N ^ 2 * L.kap x.1 * CascadeClasses.dd Ltr.s.vec
      (CascadeClasses.dd Ltr.s.vec (AffineCore.Cascade.PsiLv L Y q)) x
      + AffineCore.Cascade.Zflat L Y q x = 0
  rw [h1, h2, mul_zero, add_zero]

/-- `termT1` of a family supported in the tube vanishes off the tube. -/
theorem OffTube.termT1 {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (n : ℕ) :
    OffTube ℓ (AffineCore.Cascade.termT1 L Y n) :=
  (((OffTube.PsiLv L hY (n - 1)).dd (Ltr.a 1).vec).neg.mul_tcoef (L.Gt 0)).add
    (((OffTube.PsiLv L hY (n - 1)).dd (Ltr.a 0).vec).mul_tcoef (L.Gt 1))

/-- `termT2` of a family supported in the tube vanishes off the tube. -/
theorem OffTube.termT2 {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (n : ℕ) :
    OffTube ℓ (AffineCore.Cascade.termT2 L Y n) :=
  (OffTube.fsum (Finset.range n)
    (fun i _ ↦ OffTube.Js (OffTube.PsiLv L hY i) (hY (n - 1 - i)).1 L.p)).const_mul L.N

/-- `termT3` of a family supported in the tube vanishes off the tube. -/
theorem OffTube.termT3 {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (n : ℕ) :
    OffTube ℓ (AffineCore.Cascade.termT3 L Y n) :=
  OffTube.fsum (Finset.range (n - 1))
    (fun i _ ↦ OffTube.brA (OffTube.PsiLv L hY i) _)

/-- The temperature source of a family supported in the tube vanishes off the tube. -/
theorem OffTube.Stheta {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (n : ℕ) :
    OffTube ℓ (AffineCore.Cascade.Stheta L Y n) :=
  ((OffTube.termT1 L hY n).add (OffTube.termT2 L hY n)).add (OffTube.termT3 L hY n)

/-- `termU1` of a family supported in the tube vanishes off the tube. -/
theorem OffTube.termU1 {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (n : ℕ) :
    OffTube ℓ (AffineCore.Cascade.termU1 L Y n) :=
  ((OffTube.D1 L.cp (OffTube.PsiLv L hY (n - 1))).const_mul L.N).dd Ltr.t.vec

/-- `termU2` of a family supported in the tube vanishes off the tube. -/
theorem OffTube.termU2 {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) :
    ∀ n : ℕ, OffTube ℓ (AffineCore.Cascade.termU2 L Y n)
  | 0 => OffTube.zero ℓ
  | 1 => OffTube.zero ℓ
  | n + 2 => (OffTube.DeltaM L.Cm (OffTube.PsiLv L hY n)).dd Ltr.t.vec

/-- `termU3` of a family supported in the tube vanishes off the tube. -/
theorem OffTube.termU3 {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (n : ℕ) :
    OffTube ℓ (AffineCore.Cascade.termU3 L Y n) :=
  ((OffTube.tcoef_mul (L.e1t 0) ((hY (n - 1)).1.dd (Ltr.a 0).vec)).add
    (OffTube.tcoef_mul (L.e1t 1) ((hY (n - 1)).1.dd (Ltr.a 1).vec))).neg

/-- `termU4` of a family supported in the tube vanishes off the tube. -/
theorem OffTube.termU4 {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (n : ℕ) :
    OffTube ℓ (AffineCore.Cascade.termU4 L Y n) :=
  (OffTube.fsum (Finset.range n)
    (fun i _ ↦ OffTube.Js (OffTube.PsiLv L hY i) (OffTube.Zq L hY (n - 1 - i)) L.p)).const_mul L.N

/-- `termU5` of a family supported in the tube vanishes off the tube. -/
theorem OffTube.termU5 {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (n : ℕ) :
    OffTube ℓ (AffineCore.Cascade.termU5 L Y n) :=
  OffTube.fsum (Finset.range (n - 1))
    (fun i _ ↦ OffTube.brA (OffTube.PsiLv L hY i) _)

/-- The vorticity source `Somega` of a family supported in the tube vanishes off the tube. -/
theorem OffTube.Somega {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (n : ℕ) :
    OffTube ℓ (AffineCore.Cascade.Somega L Y n) :=
  ((((OffTube.termU1 L hY n).add (OffTube.termU2 L hY n)).add (OffTube.termU3 L hY n)).add
    (OffTube.termU4 L hY n)).add (OffTube.termU5 L hY n)

/-- The scaled vorticity source of a family supported in the tube vanishes off the tube. -/
theorem OffTube.Stomega {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair}
    (hY : ∀ j, OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) (n : ℕ) :
    OffTube ℓ (AffineCore.Cascade.Stomega L Y n) :=
  (OffTube.Somega L hY n).const_mul (L.sigma / L.N)

end AffineCore.Construction.Cascade.SourcesOffTube
