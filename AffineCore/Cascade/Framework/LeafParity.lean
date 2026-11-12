/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.LevelsParity
public import AffineCore.Cascade.Framework.LeafU3
public import AffineCore.Cascade.Framework.LeafT3
public import AffineCore.Cascade.Framework.LeafZ1
public import AffineCore.Cascade.Framework.LeafZ2
import AffineCore.Cascade.Construction.LeafT1Aux
import AffineCore.Cascade.Construction.LeafU5Aux
import AffineCore.Cascade.Construction.Lem56CMeansAux
import AffineCore.Cascade.Construction.Lem56COpsAux

/-!
# Parity of the source terms

We prove the parity leaf conditions for four source terms of the cascade: `Z1`, `Z2` (the `𝒵`
terms), `U3` (a vorticity source) and `T3` (a temperature source). The helpers in `LeafParity.aux`
track the level signs and the parity of slow derivatives and of `DeltaM`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

namespace LeafParity.aux

/-- `(-1)^n = -(-1)^(n-1)` for `n ≥ 1`. -/
private theorem lsign_eq_neg_lsign_pred {n : ℕ} (hn : 1 ≤ n) : Cascade.epsSign n =
    -Cascade.epsSign (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Cascade.epsSign, pow_succ]

/-- `(-1)^(m+2) = (-1)^m`. -/
theorem lsign_add_two (m : ℕ) : Cascade.epsSign (m + 2) = Cascade.epsSign m := by
  simp [Cascade.epsSign, pow_succ]

/-- `(-1)^i (-1)^(n-2-i) = (-1)^n` for `i < n - 1`. -/
private theorem lsign_mul_lsign_of_lt {n i : ℕ} (hi : i < n - 1) :
    Cascade.epsSign i * Cascade.epsSign (n - 2 - i) = Cascade.epsSign n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hj : m + 2 - 2 - i = m - i := by omega
  have hm : i + (m - i) = m := by omega
  rw [hj, Cascade.epsSign, Cascade.epsSign, Cascade.epsSign, ← pow_add, hm, pow_add]
  norm_num

/-- A time coefficient times a slow derivative keeps the phase parity. -/
private theorem sParity_tmul_dd_a {ε : ℝ} (hε : ε ≠ 0) {φ : P3 → ℝ} (h : HasParity sNegL ε φ)
    (c : ℝ → ℝ) (k : Fin 2) : HasParity sNegL ε (fun x ↦ c x.1 * dd (Ltr.a k).vec φ x) := by
  have := (HasParity.of_t sNegL (fun x ↦ rfl) c).mul (h.dd_fixed sNegL_sNegL hε (sNegL_vec_a k))
  simpa using this

/-- A time coefficient times a slow derivative flips the slow parity. -/
private theorem aParity_tmul_dd_a {ε : ℝ} (hε : ε ≠ 0) {φ : P3 → ℝ} (h : HasParity aNegL ε φ)
    (c : ℝ → ℝ) (k : Fin 2) : HasParity aNegL (-ε) (fun x ↦ c x.1 * dd (Ltr.a k).vec φ x) := by
  have := (HasParity.of_t aNegL (fun x ↦ rfl) c).mul (h.dd_reversed aNegL_aNegL hε (aNegL_vec_a k))
  simpa using this

/-- `DeltaM Cm Ψ` has parity `ε` under `L` when each of its four terms
`x ↦ Cm k l x.1 * ∂_{a_k} ∂_{a_l} Ψ x` has parity `ε` under `L`. -/
theorem hasParity_deltaM {L : P3 →L[ℝ] P3} {ε : ℝ} {Ψ : P3 → ℝ} (Cm : Fin 2 → Fin 2 → ℝ → ℝ)
    (hkl : ∀ k l : Fin 2,
      HasParity L ε (fun x ↦ Cm k l x.1 * dd (Ltr.a k).vec (dd (Ltr.a l).vec Ψ) x)) :
    HasParity L ε (DeltaM Cm Ψ) := by
  have hsum := HasParity.fsum Finset.univ
    (fun k _ ↦ HasParity.fsum Finset.univ (fun l _ ↦ hkl k l))
  intro x
  simpa [DeltaM] using hsum x

/-- `DeltaM` keeps the phase parity. -/
theorem deltaM_sParity {ε : ℝ} (hε : ε ≠ 0) {Ψ : P3 → ℝ} (h : HasParity sNegL ε Ψ)
    (Cm : Fin 2 → Fin 2 → ℝ → ℝ) : HasParity sNegL ε (DeltaM Cm Ψ) := by
  have hkl : ∀ k l : Fin 2,
      HasParity sNegL ε (fun x ↦ Cm k l x.1 * dd (Ltr.a k).vec (dd (Ltr.a l).vec Ψ) x) :=
    fun k l ↦ sParity_tmul_dd_a hε (h.dd_fixed sNegL_sNegL hε (sNegL_vec_a l)) (Cm k l) k
  exact hasParity_deltaM Cm hkl

/-- `DeltaM` keeps the slow parity. -/
theorem deltaM_aParity {ε : ℝ} (hε : ε ≠ 0) {Ψ : P3 → ℝ} (h : HasParity aNegL ε Ψ)
    (Cm : Fin 2 → Fin 2 → ℝ → ℝ) : HasParity aNegL ε (DeltaM Cm Ψ) := by
  have hkl : ∀ k l : Fin 2,
      HasParity aNegL ε (fun x ↦ Cm k l x.1 * dd (Ltr.a k).vec (dd (Ltr.a l).vec Ψ) x) := by
    intro k l
    have :=
      aParity_tmul_dd_a (neg_ne_zero.2 hε) (h.dd_reversed aNegL_aNegL hε (aNegL_vec_a l)) (Cm k l) k
    rwa [neg_neg] at this
  exact hasParity_deltaM Cm hkl

end LeafParity.aux

namespace LeafParity
open LeafParity.aux

/-- Parity leaf for `Z1`. -/
theorem parityZ_Z1 (C : LevelData) (kinv : ℝ → ℝ) (cp : Fin 2 → ℝ → ℝ) :
    LevelData.TermParityZ (C.Z1 kinv cp) := by
  intro F q hq hP
  have hl : LevelData.ParityOK F (q - 1) := hP (q - 1) (by omega)
  have hεs : -Cascade.epsSign (q - 1) ≠ 0 :=
    neg_ne_zero.2 (Construction.Cascade.LeafT1Aux.lsign_ne_zero_T1 (q - 1))
  have hεa : Cascade.epsSign (q - 1) ≠ 0 := Construction.Cascade.LeafT1Aux.lsign_ne_zero_T1 (q - 1)
  refine ⟨?_, ?_, ?_⟩
  · have h := ((HasParity.of_t sNegL (fun x ↦ rfl) kinv).mul
      ((sParity_tmul_dd_a hεs hl.sW (cp 0) 0).add
        (sParity_tmul_dd_a hεs hl.sW (cp 1) 1))).const_smul
      (2 / C.S.N)
    rw [lsign_eq_neg_lsign_pred hq]
    intro x
    simpa [LevelData.Z1, smul_eq_mul] using h x
  · have h := ((HasParity.of_t aNegL (fun x ↦ rfl) kinv).mul
      ((aParity_tmul_dd_a hεa hl.aW (cp 0) 0).add
        (aParity_tmul_dd_a hεa hl.aW (cp 1) 1))).const_smul
      (2 / C.S.N)
    rw [lsign_eq_neg_lsign_pred hq]
    intro x
    simpa [LevelData.Z1, smul_eq_mul] using h x
  · intro x
    have h2 : (x + sPer).1 = x.1 := by simp [sPer]
    simp only [LevelData.Z1]
    rw [hl.pW.dd (Ltr.a 0).vec x, hl.pW.dd (Ltr.a 1).vec x, h2]

/-- Parity leaf for `Z2`. -/
theorem parityZ_Z2 (C : LevelData) (kinv : ℝ → ℝ) (Cm : Fin 2 → Fin 2 → ℝ → ℝ) :
    LevelData.TermParityZ (C.Z2 kinv Cm) := by
  intro F q hq hP
  match q, hq with
  | 1, _ =>
    have hfun : C.Z2 kinv Cm F 1 = fun _ ↦ 0 := rfl
    rw [hfun]
    exact ⟨fun x ↦ by simp, fun x ↦ by simp, fun _ ↦ rfl⟩
  | m + 2, _ =>
    have hl : LevelData.ParityOK F m := hP m (by omega)
    have hε : Cascade.epsSign m ≠ 0 := Construction.Cascade.LeafT1Aux.lsign_ne_zero_T1 m
    have ps : HasParity sNegL (Cascade.epsSign m) (C.Psi kinv (F m).2) := by
      have := Construction.Cascade.LeafT1Aux.psiS_T1 C kinv hl.sW hl.pW
      rwa [neg_neg] at this
    have pa : HasParity aNegL (Cascade.epsSign m) (C.Psi kinv (F m).2) :=
      Construction.Cascade.LeafT1Aux.psiA_T1 C kinv hl.aW
    have pp : SPeriodic (C.Psi kinv (F m).2) :=
      Construction.Cascade.LeafT1Aux.psiPer_T1 C kinv hl.pW
    have hfun : C.Z2 kinv Cm F (m + 2) = fun x ↦
        C.S.sigma / C.S.N * DeltaM Cm (C.Psi kinv (F m).2) x := rfl
    rw [hfun]
    refine ⟨?_, ?_, ?_⟩
    · have h := (deltaM_sParity hε ps Cm).const_smul (C.S.sigma / C.S.N)
      rw [lsign_add_two]
      intro x
      simpa [smul_eq_mul] using h x
    · have h := (deltaM_aParity hε pa Cm).const_smul (C.S.sigma / C.S.N)
      rw [lsign_add_two]
      intro x
      simpa [smul_eq_mul] using h x
    · exact Construction.Cascade.SourceMeans.lem_5_6_C_sPeriodic_tcoeff_mul
          (fun _ ↦ C.S.sigma / C.S.N)
          (Construction.Cascade.SourceMeans.lem_5_6_C_asm_DeltaM_periodic Cm pp)

/-- Parity leaf for `U3`. -/
theorem parityOmega_U3 (C : LevelData) (e1t : Fin 2 → ℝ → ℝ) (Z : (ℕ → Pair) → ℕ → P3 → ℝ) :
    LevelData.TermParityOmega Z (C.U3 e1t) := by
  intro F n hn hP _
  have hl : LevelData.ParityOK F (n - 1) := hP (n - 1) (by omega)
  have hεs : -Cascade.epsSign (n - 1) ≠ 0 :=
    neg_ne_zero.2 (Construction.Cascade.LeafT1Aux.lsign_ne_zero_T1 (n - 1))
  have hεa : Cascade.epsSign (n - 1) ≠ 0 := Construction.Cascade.LeafT1Aux.lsign_ne_zero_T1 (n - 1)
  refine ⟨?_, ?_, ?_⟩
  · have h := ((sParity_tmul_dd_a hεs hl.sV (e1t 0) 0).add
        (sParity_tmul_dd_a hεs hl.sV (e1t 1) 1)).const_smul
      (-(C.S.sigma / C.S.N))
    rw [lsign_eq_neg_lsign_pred hn]
    intro x
    simpa [LevelData.U3, smul_eq_mul] using h x
  · have h := ((aParity_tmul_dd_a hεa hl.aV (e1t 0) 0).add
        (aParity_tmul_dd_a hεa hl.aV (e1t 1) 1)).const_smul
      (-(C.S.sigma / C.S.N))
    rw [lsign_eq_neg_lsign_pred hn]
    intro x
    simpa [LevelData.U3, smul_eq_mul] using h x
  · intro x
    have h2 : (x + sPer).1 = x.1 := by simp [sPer]
    simp only [LevelData.U3]
    rw [hl.pV.dd (Ltr.a 0).vec x, hl.pV.dd (Ltr.a 1).vec x, h2]

/-- Parity leaf for `T3`. -/
theorem parityTheta_T3 (C : LevelData) (kinv : ℝ → ℝ) (Z : (ℕ → Pair) → ℕ → P3 → ℝ) :
    LevelData.TermParityTheta Z (C.T3 kinv) := by
  intro F n hn hP _
  refine ⟨?_, ?_, ?_⟩
  · refine HasParity.fsum _ (fun i hi ↦ ?_)
    have hi' : i < n - 1 := Finset.mem_range.1 hi
    have hin : i < n := by omega
    have hjn : n - 2 - i < n := by omega
    have hΨ := Construction.Cascade.LeafT1Aux.psiS_T1 C kinv (hP i hin).sW (hP i hin).pW
    have h := Construction.Cascade.LeafU5Aux.sParity_brA
        (neg_ne_zero.2 (neg_ne_zero.2 (Construction.Cascade.LeafT1Aux.lsign_ne_zero_T1 i)))
      (neg_ne_zero.2 (Construction.Cascade.LeafT1Aux.lsign_ne_zero_T1 (n - 2 - i))) hΨ
        (hP (n - 2 - i) hjn).sV
    have hs : -(-Cascade.epsSign i) * (-Cascade.epsSign (n - 2 - i)) = -Cascade.epsSign n := by
      rw [neg_neg, mul_neg, lsign_mul_lsign_of_lt hi']
    rwa [hs] at h
  · refine HasParity.fsum _ (fun i hi ↦ ?_)
    have hi' : i < n - 1 := Finset.mem_range.1 hi
    have hin : i < n := by omega
    have hjn : n - 2 - i < n := by omega
    have hΨ := Construction.Cascade.LeafT1Aux.psiA_T1 C kinv (hP i hin).aW
    have h := Construction.Cascade.LeafU5Aux.aParity_brA
        (Construction.Cascade.LeafT1Aux.lsign_ne_zero_T1 i)
        (Construction.Cascade.LeafT1Aux.lsign_ne_zero_T1 (n - 2 - i)) hΨ (hP (n - 2 - i) hjn).aV
    rwa [lsign_mul_lsign_of_lt hi'] at h
  · refine SPeriodic.fsum _ (fun i hi ↦ ?_)
    have hi' : i < n - 1 := Finset.mem_range.1 hi
    exact Construction.Cascade.LeafU5Aux.periodic_brA
        (Construction.Cascade.LeafT1Aux.psiPer_T1 C kinv (hP i (by omega)).pW)
        (hP (n - 2 - i) (by omega)).pV

end LeafParity

end AffineCore.Framework.Cascade
