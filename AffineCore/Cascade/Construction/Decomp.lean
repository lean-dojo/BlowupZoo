/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Construction.Builders
public import AffineCore.Cascade.Statement.Levels

/-!
# Matching the statement coefficients with the framework coefficients

The cascade lemma is stated with the coefficients `LayerCoeffs` and level pairs of the statement,
while the leaf bounds are proved over the framework's `LayerCoeffFns`.
`CoeffsAgree` says when the two descriptions of a layer match, and `Psi_eq`, `calZ_eq`, `termT2_eq`,
`termT3_eq` and `termU3_eq` turn the statement's stream function, correction and source terms into
the builders of `Builders.lean`. `CoeffsRegular` and `FamilyRegular` collect the smoothness that the
later steps ask of the coefficients and of the levels.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.Decomp

open AffineCore.CascadeClasses

/-- The statement coefficients `L` and the framework coefficients `Lfw` describe the same layer at
the scales `Sc`: the same `N`, `σ`, `p` and coefficient functions, `kap · kinv = 1` on the time
domain, and `N ≠ 0`, `σ ≠ 0`. -/
@[expose] def CoeffsAgree (D : Frame) (Sc : Scales) (L : AffineCore.Cascade.LayerCoeffs)
    (Lfw : LayerCoeffFns) : Prop :=
  L.N = Sc.N ∧ L.sigma = Sc.sigma ∧ L.p = Sc.p ∧ L.kinv = Lfw.kinv ∧ L.cp = Lfw.cp ∧ L.Cm = Lfw.Cm ∧
    L.Gt = Lfw.Gt ∧ L.e1t = Lfw.e1t ∧ (∀ t ∈ D.cdom, L.kap t * L.kinv t = 1) ∧
    Sc.N ≠ 0 ∧ Sc.sigma ≠ 0

/-- The coefficient functions `kinv`, `kap`, `cp`, `Gt`, `e1t` and `Cm` of `L` are smooth on the
time domain `D.cdom`. -/
@[expose] def CoeffsRegular (D : Frame) (L : AffineCore.Cascade.LayerCoeffs) : Prop :=
  ContDiffOn ℝ ∞ L.kinv D.cdom ∧ ContDiffOn ℝ ∞ L.kap D.cdom ∧
    (∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom ∧ ContDiffOn ℝ ∞ (L.Gt k) D.cdom ∧
      ContDiffOn ℝ ∞ (L.e1t k) D.cdom ∧
      ∀ l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)

/-- The framework coefficients read off the statement coefficients `L`. -/
@[expose] def fieldsOf (L : AffineCore.Cascade.LayerCoeffs) : LayerCoeffFns :=
  ⟨L.kinv, L.cp, L.Cm, L.Gt, L.e1t⟩

/-- `L` and `fieldsOf L` agree as soon as `N`, `σ` and `p` match the scales, `kap · kinv = 1` on the
time domain and `N`, `σ` are nonzero. -/
theorem coeffsAgree_fieldsOf {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    (hN : L.N = Sc.N) (hs : L.sigma = Sc.sigma) (hp : L.p = Sc.p)
    (hk : ∀ t ∈ D.cdom, L.kap t * L.kinv t = 1) (hN0 : Sc.N ≠ 0) (hs0 : Sc.sigma ≠ 0) :
    CoeffsAgree D Sc L (fieldsOf L) :=
  ⟨hN, hs, hp, rfl, rfl, rfl, rfl, rfl, hk, hN0, hs0⟩

/-- Every level of the family `Y` is smooth on the slab and `2π` periodic in `s`, and its vorticity
has zero `s` mean on the slab. -/
@[expose] def FamilyRegular (D : Frame) (Y : ℕ → AffineCore.Cascade.LevelPair) : Prop :=
  ∀ j, ContDiffOn ℝ ∞ (Y j).1 D.slab ∧ ContDiffOn ℝ ∞ (Y j).2 D.slab ∧ SPeriodic (Y j).1 ∧
    SPeriodic (Y j).2 ∧ ∀ x ∈ D.slab, smean (Y j).2 x = 0

/-- Under `CoeffsAgree`, the statement's stream function `Cascade.Psi L` is the framework's `PsiS`.
-/
theorem Psi_eq {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs} {Lfw : LayerCoeffFns}
    (h : CoeffsAgree D Sc L Lfw) (X : P3 → ℝ) : AffineCore.Cascade.Psi L X =
      PsiS Sc Lfw.kinv X := by
  obtain ⟨hN, hs, -, hk, -⟩ := h
  funext y
  simp only [AffineCore.Cascade.Psi, PsiS, hN, hs, hk]

/-- Under `CoeffsAgree`, the statement's correction `Cascade.calZ` is the framework's `calZ`. -/
theorem calZ_eq {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs} {Lfw : LayerCoeffFns}
    (h : CoeffsAgree D Sc L Lfw) (Y : ℕ → AffineCore.Cascade.LevelPair) (q : ℕ) :
    AffineCore.Cascade.calZ L Y q = Construction.Cascade.calZ Sc Lfw Y q := by
  have hPsi := Psi_eq h
  obtain ⟨hN, hs, _, hk, hcp, hCm, -⟩ := h
  funext x
  simp only [AffineCore.Cascade.calZ, Construction.Cascade.calZ]
  congr 1
  · simp only [AffineCore.Cascade.termZ1, Construction.Cascade.Z1,
        AffineCore.Cascade.lvW, hN, hk, hcp]
  · rcases q with _ | _ | q
    · rfl
    · rfl
    · simp only [AffineCore.Cascade.termZ2, Construction.Cascade.Z2, AffineCore.Cascade.PsiLv,
        AffineCore.Cascade.lvW, hs, hN, hCm, hPsi]

/-- Under `CoeffsAgree`, the statement's fast transport term `termT2` is the framework's `T2`. -/
theorem termT2_eq {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns}
    (h : CoeffsAgree D Sc L Lfw) (Y : ℕ → AffineCore.Cascade.LevelPair) (n : ℕ) :
    AffineCore.Cascade.termT2 L Y n = Construction.Cascade.T2 Sc Lfw Y n := by
  have hPsi := Psi_eq h
  obtain ⟨hN, _, hp, _, -⟩ := h
  funext x
  simp only [AffineCore.Cascade.termT2, Construction.Cascade.T2, AffineCore.Cascade.PsiLv,
    AffineCore.Cascade.lvW, AffineCore.Cascade.lvV, hN, hp, hPsi]
  rfl

/-- Under `CoeffsAgree`, the statement's slow transport term `termT3` is the framework's `T3`. -/
theorem termT3_eq {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns}
    (h : CoeffsAgree D Sc L Lfw) (Y : ℕ → AffineCore.Cascade.LevelPair) (n : ℕ) :
    AffineCore.Cascade.termT3 L Y n = Construction.Cascade.T3 Sc Lfw Y n := by
  have hPsi := Psi_eq h
  funext x
  simp only [AffineCore.Cascade.termT3, Construction.Cascade.T3, AffineCore.Cascade.PsiLv,
    AffineCore.Cascade.lvW, AffineCore.Cascade.lvV, hPsi]

/-- Under `CoeffsAgree`, `σ / N` times the statement's buoyancy term `termU3` is the framework's
`U3`, which carries the factor `σ / N` inside. -/
theorem termU3_eq {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns}
    (h : CoeffsAgree D Sc L Lfw) (Y : ℕ → AffineCore.Cascade.LevelPair) (n : ℕ) (x : P3) :
    L.sigma / L.N * AffineCore.Cascade.termU3 L Y n x = Construction.Cascade.U3 Sc Lfw Y n x := by
  obtain ⟨hN, hs, _, _, _, _, _, he, -⟩ := h
  simp only [AffineCore.Cascade.termU3, Construction.Cascade.U3, AffineCore.Cascade.lvV, hN, hs, he]
  change Sc.sigma / Sc.N * -(Lfw.e1t 0 x.1 * dd (Ltr.a 0).vec (Y (n - 1)).1 x
      + Lfw.e1t 1 x.1 * dd (Ltr.a 1).vec (Y (n - 1)).1 x) = _
  ring

end AffineCore.Construction.Cascade.Decomp
