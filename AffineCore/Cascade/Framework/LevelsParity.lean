/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Levels
public import AffineCore.Cascade.Statement.ClassAlgebra

/-!
# The parity of the levels

The parity invariant of the cascade: level `j` is phase odd times `(-1)^j`, has slow parity `(-1)^j`
and is phase periodic (`ParityOK`). Given parity leaf conditions on the source terms (`ParityLeafZ`,
`ParityLeafTheta`, `ParityLeafOmega`), the induction `parity_all` proves the invariant for every
level of a cascade. Evaluated in physical variables, every level's temperature part is odd in `x`
(`natural_level_odd`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2 e)

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

/-- A pair of functions with a parity has that parity as a vector field. -/
theorem HasParity.pairOf {L : P3 →L[ℝ] P3} {ε : ℝ} {φ ψ : P3 → ℝ} (hφ : HasParity L ε φ)
    (hψ : HasParity L ε ψ) : HasParity L ε (pairOf φ ψ) := by
  intro x
  change φ (L x) • e 0 + ψ (L x) • e 1 = ε • (φ x • e 0 + ψ x • e 1)
  rw [hφ x, hψ x, smul_add, smul_eq_mul, smul_eq_mul, smul_smul, smul_smul]

/-- Components of a field with a parity have that parity. -/
theorem HasParity.comp {L : P3 →L[ℝ] P3} {ε : ℝ} {F : P3 → R2} (h : HasParity L ε F) (i : Fin 2) :
    HasParity L ε (Cascade.comp i F) := by
  intro x; simp only [Cascade.comp, h x, PiLp.smul_apply, smul_eq_mul]

/-- Parity is kept under negation. -/
theorem HasParity.neg' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : P3 →L[ℝ] P3} {ε : ℝ} {φ : P3 → E} (h : HasParity L ε φ) :
      HasParity L ε (fun x ↦ -φ x) := by
  intro x; simp [h x]

/-- The oscillating part keeps the slow parity. -/
theorem aParity_Pne {ε : ℝ} {φ : P3 → ℝ} (h : HasParity aNegL ε φ) : HasParity aNegL ε (Pne φ) := by
  intro x; simp only [Pne, h x, aParity_smean h x, smul_eq_mul, mul_sub]

/-- A phase-odd periodic function is its own oscillating part. -/
private theorem Pne_of_sOdd {φ : P3 → ℝ} (h : HasParity sNegL (-1) φ) (hper : SPeriodic φ) :
    Pne φ = φ := by
  funext x; simp [Pne, sOdd_smean_eq_zero h hper x]

/-- The oscillating part keeps phase evenness. -/
private theorem sParity_Pne_even {φ : P3 → ℝ} (h : HasParity sNegL 1 φ) :
    HasParity sNegL 1 (Pne φ) := by
  intro x; simp only [Pne, h x, sParity_smean_even φ x, one_smul]

/-- The oscillating part keeps phase parity `±1` of a periodic function. -/
theorem sParity_Pne {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {φ : P3 → ℝ} (h : HasParity sNegL ε φ)
    (hper : SPeriodic φ) : HasParity sNegL ε (Pne φ) := by
  rcases hε with rfl | rfl
  · exact sParity_Pne_even h
  · rw [Pne_of_sOdd h hper]; exact h

/-- The level sign `(-1)^j` is `1` or `-1`. -/
theorem lsign_cases (j : ℕ) : Cascade.epsSign j = 1 ∨ Cascade.epsSign j = -1 := by
  unfold Cascade.epsSign
  rcases Nat.even_or_odd j with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

/-- Minus the level sign is `1` or `-1`. -/
private theorem neg_lsign_cases (j : ℕ) : -Cascade.epsSign j = 1 ∨ -Cascade.epsSign j = -1 := by
  rcases lsign_cases j with h | h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h]; norm_num)

/-- The level sign of level zero is `1`. -/
@[simp] theorem lsign_zero : Cascade.epsSign 0 = 1 := by simp [Cascade.epsSign]

/-- `-(-1)^j (-1)^j = -1`. -/
theorem neg_lsign_mul_lsign (j : ℕ) : -Cascade.epsSign j * Cascade.epsSign j = -1 := by
  rcases lsign_cases j with h | h <;> rw [h] <;> norm_num

namespace LevelData

/-- The parity invariant of level `j`. -/
structure ParityOK (F : ℕ → Pair) (j : ℕ) : Prop where
  /-- The temperature part has phase parity `-(-1)^j`. -/
  sV : HasParity sNegL (-Cascade.epsSign j) (F j).1
  /-- The vorticity part has phase parity `-(-1)^j`. -/
  sW : HasParity sNegL (-Cascade.epsSign j) (F j).2
  /-- The temperature part has slow parity `(-1)^j`. -/
  aV : HasParity aNegL (Cascade.epsSign j) (F j).1
  /-- The vorticity part has slow parity `(-1)^j`. -/
  aW : HasParity aNegL (Cascade.epsSign j) (F j).2
  /-- The temperature part is phase periodic. -/
  pV : SPeriodic (F j).1
  /-- The vorticity part is phase periodic. -/
  pW : SPeriodic (F j).2

/-- Parity of a `𝒵` term at level `q`: phase and slow parity `(-1)^q`, and phase periodic. -/
@[expose] def ParityZ (Z : P3 → ℝ) (q : ℕ) : Prop :=
  HasParity sNegL (Cascade.epsSign q) Z ∧ HasParity aNegL (Cascade.epsSign q) Z ∧ SPeriodic Z

/-- Parity leaf condition for a `𝒵`-type term. -/
@[expose] def TermParityZ (X : (ℕ → Pair) → ℕ → P3 → ℝ) : Prop :=
  ∀ (F : ℕ → Pair) (q : ℕ), 1 ≤ q → (∀ j < q, ParityOK F j) → ParityZ (X F q) q

/-- Parity leaf condition for a temperature source: phase parity `-(-1)^n`, slow parity `(-1)^n`. -/
@[expose] def TermParityTheta (Z X : (ℕ → Pair) → ℕ → P3 → ℝ) : Prop :=
  ∀ (F : ℕ → Pair) (n : ℕ), 1 ≤ n → (∀ j < n, ParityOK F j) →
    (∀ q, 1 ≤ q → q < n → ParityZ (Z F q) q) →
    HasParity sNegL (-Cascade.epsSign n) (X F n) ∧ HasParity aNegL (Cascade.epsSign n) (X F n) ∧
    SPeriodic (X F n)

/-- Parity leaf condition for a vorticity source: phase and slow parity `(-1)^n`. -/
@[expose] def TermParityOmega (Z X : (ℕ → Pair) → ℕ → P3 → ℝ) : Prop :=
  ∀ (F : ℕ → Pair) (n : ℕ), 1 ≤ n → (∀ j < n, ParityOK F j) →
    (∀ q, 1 ≤ q → q < n → ParityZ (Z F q) q) →
    HasParity sNegL (Cascade.epsSign n) (X F n) ∧ HasParity aNegL (Cascade.epsSign n) (X F n) ∧
    SPeriodic (X F n)

/-- `𝒵` parity conditions add. -/
theorem TermParityZ.add {X₁ X₂ : (ℕ → Pair) → ℕ → P3 → ℝ} (h₁ : TermParityZ X₁)
    (h₂ : TermParityZ X₂) : TermParityZ (fun F q x ↦ X₁ F q x + X₂ F q x) := by
  intro F q hq hP
  obtain ⟨a1, b1, c1⟩ := h₁ F q hq hP
  obtain ⟨a2, b2, c2⟩ := h₂ F q hq hP
  exact ⟨a1.add a2, b1.add b2, c1.add c2⟩

/-- `𝒵` parity conditions transfer along pointwise equal terms. -/
theorem TermParityZ.of_eq {X X' : (ℕ → Pair) → ℕ → P3 → ℝ} (h : TermParityZ X)
    (hX : ∀ F q x, X' F q x = X F q x) : TermParityZ X' := by
  intro F q hq hP; rw [show X' F q = X F q from funext (hX F q)]; exact h F q hq hP

/-- Temperature parity conditions add. -/
theorem TermParityTheta.add {Z X₁ X₂ : (ℕ → Pair) → ℕ → P3 → ℝ} (h₁ : TermParityTheta Z X₁)
    (h₂ : TermParityTheta Z X₂) : TermParityTheta Z (fun F n x ↦ X₁ F n x + X₂ F n x) := by
  intro F n hn hP hZ
  obtain ⟨a1, b1, c1⟩ := h₁ F n hn hP hZ
  obtain ⟨a2, b2, c2⟩ := h₂ F n hn hP hZ
  exact ⟨a1.add a2, b1.add b2, c1.add c2⟩

/-- Vorticity parity conditions add. -/
theorem TermParityOmega.add {Z X₁ X₂ : (ℕ → Pair) → ℕ → P3 → ℝ} (h₁ : TermParityOmega Z X₁)
    (h₂ : TermParityOmega Z X₂) : TermParityOmega Z (fun F n x ↦ X₁ F n x + X₂ F n x) := by
  intro F n hn hP hZ
  obtain ⟨a1, b1, c1⟩ := h₁ F n hn hP hZ
  obtain ⟨a2, b2, c2⟩ := h₂ F n hn hP hZ
  exact ⟨a1.add a2, b1.add b2, c1.add c2⟩

/-- Temperature parity conditions transfer along pointwise equal terms. -/
theorem TermParityTheta.of_eq {Z X X' : (ℕ → Pair) → ℕ → P3 → ℝ} (h : TermParityTheta Z X)
    (hX : ∀ F n x, X' F n x = X F n x) : TermParityTheta Z X' := by
  intro F n hn hP hZ; rw [show X' F n = X F n from funext (hX F n)]; exact h F n hn hP hZ

/-- Vorticity parity conditions transfer along pointwise equal terms. -/
theorem TermParityOmega.of_eq {Z X X' : (ℕ → Pair) → ℕ → P3 → ℝ} (h : TermParityOmega Z X)
    (hX : ∀ F n x, X' F n x = X F n x) : TermParityOmega Z X' := by
  intro F n hn hP hZ; rw [show X' F n = X F n from funext (hX F n)]; exact h F n hn hP hZ

/-- The parity leaf of the `𝒵` term. -/
@[expose] def ParityLeafZ (C : LevelData) : Prop := TermParityZ C.calZ

/-- The parity leaf of the temperature source. -/
@[expose] def ParityLeafTheta (C : LevelData) : Prop := TermParityTheta C.calZ C.Stheta

/-- The parity leaf of the vorticity source. -/
@[expose] def ParityLeafOmega (C : LevelData) : Prop := TermParityOmega C.calZ C.Stomega

/-- The base pair satisfies the parity invariant at level zero. -/
private theorem parityOK_zero (C : LevelData) : ParityOK (fun _ ↦ (C.V0, C.W0)) 0 :=
  ⟨fun x ↦ by simpa using C.hV0s x, fun x ↦ by simpa using C.hW0s x,
    fun x ↦ by simpa using C.hV0a x, fun x ↦ by simpa using C.hW0a x, C.hV0per, C.hW0per⟩

/-- With the three parity leaves, every level of a cascade satisfies the parity invariant. -/
theorem parity_all (C : LevelData) (hZp : C.ParityLeafZ) (hθ : C.ParityLeafTheta)
    (hω : C.ParityLeafOmega) {F : ℕ → Pair} (hF : C.IsCascade F) : ∀ n, ∀ j < n, ParityOK F j := by
  intro n
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · exact ih j hj'
    cases j with
    | zero =>
      have h0 := C.parityOK_zero
      have hz : F 0 = (C.V0, C.W0) := hF.zero
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hz]; exact h0.sV
      · rw [hz]; exact h0.sW
      · rw [hz]; exact h0.aV
      · rw [hz]; exact h0.aW
      · rw [hz]; exact h0.pV
      · rw [hz]; exact h0.pW
    | succ m =>
      set G := trunc F (m + 1)
      have hPG : ∀ j < m + 1, ParityOK G j := by
        intro j hj
        have := ih j hj
        have hGj : G j = F j := trunc_of_lt hj
        exact ⟨by rw [hGj]; exact this.sV, by rw [hGj]; exact this.sW, by rw [hGj]; exact this.aV,
          by rw [hGj]; exact this.aW, by rw [hGj]; exact this.pV, by rw [hGj]; exact this.pW⟩
      have hPZ : ∀ q, 1 ≤ q → q < m + 1 → ParityZ (C.calZ G q) q :=
        fun q hq hqm ↦ hZp G q hq (fun j hj ↦ hPG j (lt_trans hj hqm))
      obtain ⟨hTs, hTa, hTp⟩ := hθ G (m + 1) (by omega) hPG hPZ
      obtain ⟨hOs, hOa, hOp⟩ := hω G (m + 1) (by omega) hPG hPZ
      have f1s : HasParity sNegL (-Cascade.epsSign (m + 1)) (fun x ↦
          -(Pne (C.Stheta G (m + 1)) x)) :=
        (sParity_Pne (neg_lsign_cases (m + 1)) hTs hTp).neg'
      have f1a : HasParity aNegL (Cascade.epsSign (m + 1)) (fun x ↦
          -(Pne (C.Stheta G (m + 1)) x)) :=
        (aParity_Pne hTa).neg'
      have f2s : HasParity sNegL (-Cascade.epsSign (m + 1)) (fun x ↦
          -(sAnti (Pne (C.Stomega G (m + 1))) x)) :=
        (sParity_sAnti (sParity_Pne (lsign_cases (m + 1)) hOs hOp) (Pne_periodic hOp)).neg'
      have f2a : HasParity aNegL (Cascade.epsSign (m + 1)) (fun x ↦
          -(sAnti (Pne (C.Stomega G (m + 1))) x)) :=
        (aParity_sAnti (aParity_Pne hOa)).neg'
      have hfs : HasParity sNegL (-Cascade.epsSign (m + 1)) (C.forcing G (m + 1)) := f1s.pairOf f2s
      have hfa : HasParity aNegL (Cascade.epsSign (m + 1)) (C.forcing G (m + 1)) := f1a.pairOf f2a
      have hfp : SPeriodic (C.forcing G (m + 1)) := fun x ↦ by
        have h1 := (Pne_periodic hTp) x
        have h2 := (sAnti_periodic (Pne_periodic hOp)) x
        simp only [LevelGeom.forcing, pairOf, h1, h2]
      have hdp : SPeriodic (duh C.D C.R (C.forcing G (m + 1))) := duh_periodic hfp
      have hlevel : F (m + 1) = C.nextPair G (m + 1) := hF.succ m
      have hp0 : SPeriodic (comp 0 (duh C.D C.R (C.forcing G (m + 1)))) := fun x ↦ by
        change duh C.D C.R (C.forcing G (m + 1)) (x + sPer) 0 =
            duh C.D C.R (C.forcing G (m + 1)) x 0
        rw [hdp x]
      have hp1 : SPeriodic (comp 1 (duh C.D C.R (C.forcing G (m + 1)))) := fun x ↦ by
        change duh C.D C.R (C.forcing G (m + 1)) (x + sPer) 1 =
            duh C.D C.R (C.forcing G (m + 1)) x 1
        rw [hdp x]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlevel]; exact ((duh_sParity hfs).comp 0).cutT (fun _ ↦ rfl)
      · rw [hlevel]; exact ((duh_sParity hfs).comp 1).cutT (fun _ ↦ rfl)
      · rw [hlevel]; exact ((duh_aParity hfa).comp 0).cutT (fun _ ↦ rfl)
      · rw [hlevel]; exact ((duh_aParity hfa).comp 1).cutT (fun _ ↦ rfl)
      · rw [hlevel]; exact hp0.cutT
      · rw [hlevel]; exact hp1.cutT

/-- In physical variables `x ↦ Φ(t, N ⟨ζ, x⟩, M⁻¹ x)`, phase parity `ε` and slow parity `ε'` give
parity `ε ε'` under `x ↦ -x`. -/
theorem natural_neg {ε ε' : ℝ} {Φ : P3 → ℝ} (hs : HasParity sNegL ε Φ) (ha : HasParity aNegL ε' Φ)
    (N : ℝ) (zeta : ℝ → R2) (Minv : ℝ → (R2 →L[ℝ] R2)) (t : ℝ) (x : R2) :
    natural N zeta Minv Φ (t, -x) = (ε * ε') * natural N zeta Minv Φ (t, x) := by
  simp only [natural, inner_neg_right, mul_neg, map_neg]
  have h1 := hs ((t, N * inner ℝ (zeta t) x, -(Minv t x)) : P3)
  have h2 := ha ((t, N * inner ℝ (zeta t) x, Minv t x) : P3)
  simp only [sNegL_apply, aNegL_apply, smul_eq_mul] at h1 h2
  rw [h1, h2, mul_assoc]

/-- The temperature part of every level is odd in `x`. -/
theorem natural_level_odd {F : ℕ → Pair} {j : ℕ} (h : ParityOK F j) (N : ℝ) (zeta : ℝ → R2)
    (Minv : ℝ → (R2 →L[ℝ] R2)) (t : ℝ) (x : R2) :
    natural N zeta Minv (F j).1 (t, -x) = -natural N zeta Minv (F j).1 (t, x) := by
  rw [natural_neg h.sV h.aV, neg_lsign_mul_lsign, neg_one_mul]

end LevelData

end AffineCore.Framework.Cascade
