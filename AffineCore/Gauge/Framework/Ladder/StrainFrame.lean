/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.Main
public import AffineCore.Gauge.Framework.Ladder.LinearSystem
import AffineCore.Gauge.Framework.Ladder.Recursion
import AffineCore.Gauge.Framework.Ladder.Planar
import AffineCore.Gauge.Framework.Ladder.PiControl
import AffineCore.Gauge.Framework.Ladder.PiReadout
import AffineCore.Gauge.Construction.TimeRegularity.CovectorControl
import AffineCore.Framework.ODE.Propagator
import CAS.CEGA
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux

/-!
# `Π`-control of the strain and the flow maps

The ingredients of items A1 and A2 of Theorem A, from the items of Proposition 4.20. The strain
below layer `m` is `ψ' R + Σ_j ramp_j Ω_j (perp ê_j ⊗ ê_j)`. With the stirring rate controlled
(`Pi1`, `psidotTerm`) and each landed shear controlled through `Pi3` and `Pi4` (`shearTerm`), the
strain is `Π`-controlled with gauge `Π_m` (`strainControl`). A flow map solving `M' = D M` with `D`
controlled and `M` bounded is then controlled with the linear-system constants `D_b(0)`
(`frameControl`), and so is its inverse, which solves `(M⁻¹)' = -M⁻¹ D` (`frameInvControl`).

`piConstOf E` is the master constant sequence that dominates both a demand `E` and its own
linear-system constants, and `strainConst`, `budgetCM`, `budgetCA`, `budgetCG`, `budgetConstA2` are
the constants these items are stated with.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace AffineCore.TimeRegularity

open Ladders

/-- The linear-system constants of nonnegative coefficients are nonnegative. -/
private theorem StrainFrame.Dconst_nonneg {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) : ∀ j i, 0 ≤ Dconst c j i
  | 0 => fun i ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [Dconst_zero_zero]; exact zero_le_one
      · rw [Dconst_zero_of_pos c hi.ne']
  | j + 1 => fun i ↦ by
      rw [Dconst_succ]
      refine add_nonneg (StrainFrame.Dconst_nonneg hc j (i + 1)) (Finset.sum_nonneg fun a _ ↦ ?_)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (StrainFrame.Dconst_nonneg hc j a)) (hc _)

/-- Frame control: if `D` is `Π`-controlled with size `P`, `M' = D M` on `[t₁, T)` and `‖M‖ ≤ K`,
then `M` is controlled to one order more with constants `D_b(0)`, size `K` and gauge `P`. -/
theorem StrainFrame.frameControl {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ℕ → ℝ} {n : ℕ} {t₁ T P K : ℝ} {D M : ℝ → V →L[ℝ] V}
    (hD : IsPiControlled C n t₁ T D P P)
    (hM : ∀ t ∈ Ico t₁ T, HasDerivWithinAt M ((D t).comp (M t)) (Ico t₁ T) t)
    (hK : ∀ t ∈ Ico t₁ T, ‖M t‖ ≤ K) (hP : 0 ≤ P) (hC : ∀ i, 0 ≤ C i) :
    IsPiControlled (fun b ↦ Dconst C b 0) (n + 1) t₁ T M K P := by
  have hB : IsPiControlled C n t₁ T (fun t ↦ ContinuousLinearMap.compL ℝ V V V (D t)) P P :=
    IsPiControlled.piClm (ContinuousLinearMap.compL ℝ V V V)
      (ContinuousLinearMap.norm_compL_le ℝ V V V) hD
  have hODE : ∀ t ∈ Ico t₁ T,
      HasDerivWithinAt M ((fun t ↦ ContinuousLinearMap.compL ℝ V V V (D t)) t (M t))
        (Ico t₁ T) t := by
    intro t ht
    rw [ContinuousLinearMap.compL_apply]
    exact hM t ht
  have hc : ∀ i ≤ n, ∀ t ∈ Ico t₁ T,
      ‖iteratedDerivWithin i (fun t ↦ ContinuousLinearMap.compL ℝ V V V (D t)) (Ico t₁ T) t‖
        ≤ C i * P ^ (i + 1) := by
    intro i hi t ht
    have := hB.2 i hi t ht
    rw [pow_succ, ← mul_assoc]
    exact this
  refine ⟨contDiffOn_of_linearODE (uniqueDiffOn_Ico t₁ T) hB.1 hODE, ?_⟩
  intro b hb t ht
  have h := norm_iteratedDerivWithin_le_of_linearODE_Ico hB.1 hODE hc (m := b) (by omega) ht
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left (hK t ht)
    (mul_nonneg (StrainFrame.Dconst_nonneg hC b 0) (pow_nonneg hP b))

/-- A two-sided inverse is `Ring.inverse`. -/
private theorem StrainFrame.inverse_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : V →L[ℝ] V) (h1 : A.comp B = ContinuousLinearMap.id ℝ V)
    (h2 : B.comp A = ContinuousLinearMap.id ℝ V) : Ring.inverse A = B := by
  let u : Units (V →L[ℝ] V) := ⟨A, B, h1, h2⟩
  have h : Ring.inverse (u : V →L[ℝ] V) = ((u⁻¹ : Units (V →L[ℝ] V)) : V →L[ℝ] V) :=
    Ring.inverse_unit u
  exact h

/-- Derivative of the inverse along `M' = D M`: `(M⁻¹)' = -M⁻¹ D`. -/
private theorem StrainFrame.hasDerivWithinAt_inverse {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (M : ℝ → V →L[ℝ] V) (D B : V →L[ℝ] V) (s : Set ℝ) (t : ℝ)
    (hM : HasDerivWithinAt M (D.comp (M t)) s t)
    (h1 : (M t).comp B = ContinuousLinearMap.id ℝ V)
    (h2 : B.comp (M t) = ContinuousLinearMap.id ℝ V) :
    HasDerivWithinAt (fun τ ↦ Ring.inverse (M τ)) (-(B.comp D)) s t := by
  let u : Units (V →L[ℝ] V) := ⟨M t, B, h1, h2⟩
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivWithinAt t hM
  refine h.congr_deriv ?_
  rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  change -(B * D.comp (M t) * B) = -(B.comp D)
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_id]

/-- The inverse flow map solves `(M⁻¹)' = -M⁻¹ D` within `[t₁, T)`. -/
private theorem StrainFrame.hasDerivWithinAt_inv {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {t₁ T : ℝ} {D M Minv : ℝ → V →L[ℝ] V}
    (hM : ∀ t ∈ Ico t₁ T, HasDerivWithinAt M ((D t).comp (M t)) (Ico t₁ T) t)
    (hinv : ∀ t ∈ Ico t₁ T, (M t).comp (Minv t) = ContinuousLinearMap.id ℝ V ∧
      (Minv t).comp (M t) = ContinuousLinearMap.id ℝ V)
    {t : ℝ} (ht : t ∈ Ico t₁ T) :
    HasDerivWithinAt Minv (-((Minv t).comp (D t))) (Ico t₁ T) t := by
  have h := StrainFrame.hasDerivWithinAt_inverse M (D t) (Minv t) (Ico t₁ T) t
      (hM t ht) (hinv t ht).1
    (hinv t ht).2
  refine h.congr_of_mem (fun τ hτ ↦ ?_) ht
  exact (StrainFrame.inverse_eq _ _ (hinv τ hτ).1 (hinv τ hτ).2).symm

/-- Inverse frame control: the inverse flow map is controlled with constants `D_b(0)`, size `K` and
gauge `P`, under the hypotheses of `frameControl`. -/
theorem StrainFrame.frameInvControl {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    {C : ℕ → ℝ} {n : ℕ} {t₁ T P K : ℝ} {D M Minv : ℝ → V →L[ℝ] V}
    (hD : IsPiControlled C n t₁ T D P P)
    (hM : ∀ t ∈ Ico t₁ T, HasDerivWithinAt M ((D t).comp (M t)) (Ico t₁ T) t)
    (hinv : ∀ t ∈ Ico t₁ T, (M t).comp (Minv t) = ContinuousLinearMap.id ℝ V ∧
      (Minv t).comp (M t) = ContinuousLinearMap.id ℝ V)
    (hK : ∀ t ∈ Ico t₁ T, ‖Minv t‖ ≤ K) (hP : 0 ≤ P) (hC : ∀ i, 0 ≤ C i) :
    IsPiControlled (fun b ↦ Dconst C b 0) (n + 1) t₁ T Minv K P := by
  have hL : ‖-(ContinuousLinearMap.compL ℝ V V V).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_neg, ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.norm_compL_le ℝ V V V
  have hB : IsPiControlled C n t₁ T
      (fun t ↦ (-(ContinuousLinearMap.compL ℝ V V V).flip) (D t)) P P :=
    IsPiControlled.piClm (-(ContinuousLinearMap.compL ℝ V V V).flip) hL hD
  have hODE : ∀ t ∈ Ico t₁ T,
      HasDerivWithinAt Minv ((fun t ↦ (-(ContinuousLinearMap.compL ℝ V V V).flip) (D t)) t (Minv t))
        (Ico t₁ T) t := by
    intro t ht
    have : (fun t ↦ (-(ContinuousLinearMap.compL ℝ V V V).flip) (D t)) t (Minv t)
        = -((Minv t).comp (D t)) := by rfl
    rw [this]
    exact StrainFrame.hasDerivWithinAt_inv hM hinv ht
  have hc : ∀ i ≤ n, ∀ t ∈ Ico t₁ T,
      ‖iteratedDerivWithin i (fun t ↦ (-(ContinuousLinearMap.compL ℝ V V V).flip) (D t))
        (Ico t₁ T) t‖ ≤ C i * P ^ (i + 1) := by
    intro i hi t ht
    have := hB.2 i hi t ht
    rw [pow_succ, ← mul_assoc]
    exact this
  refine ⟨contDiffOn_of_linearODE (uniqueDiffOn_Ico t₁ T) hB.1 hODE, ?_⟩
  intro b hb t ht
  have h := norm_iteratedDerivWithin_le_of_linearODE_Ico hB.1 hODE hc (m := b) (by omega) ht
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left (hK t ht)
    (mul_nonneg (StrainFrame.Dconst_nonneg hC b 0) (pow_nonneg hP b))

/-- The constants of a landed vorticity: `C_W + C'_k (c_unit + c_Q^k)`. -/
noncomputable def StrainFrame.omegaConst (W : StageWindows) (A : Letters) (C' : ℕ → ℝ) (k : ℕ) :
    ℝ :=
  W.CW + C' k * (A.cUnit + A.cQ ^ k)

/-- The constants of a landed shear, the convolution of the vorticity constants with
`convSeq C' C'`. -/
noncomputable def StrainFrame.shearConst (W : StageWindows) (A : Letters) (C' : ℕ → ℝ) : ℕ → ℝ :=
  convSeq (StrainFrame.omegaConst W A C') (convSeq C' C')

/-- The size factor `1` of a landed shear. -/
noncomputable def StrainFrame.shearSize : ℝ := 1

/-- From item 4 of Proposition 4.20: each landed vorticity `Ω_j`, `j < m`, is `Π_m`-controlled with
size `σ_j`. -/
private theorem StrainFrame.piOmega (W : StageWindows) (A : Letters) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C' : ℕ → ℝ) (m j : ℕ) (hj : 1 ≤ j) (hjm : j + 1 ≤ m)
    (hPi4 : Pi4 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.Omega m)
    (hΩs : ContDiffOn ℝ ∞ (S.Omega j) (Ico (S.tIn m) S.Tstar))
    (hC' : ∀ i, 0 ≤ C' i) (hPi : 0 ≤ gaugePi P N1 m) (hsig : 0 ≤ S.sigma j) (hCW : 0 ≤ W.CW)
    (hcU : 0 ≤ A.cUnit) :
    IsPiControlled (StrainFrame.omegaConst W A C') (Q P m) (S.tIn m) S.Tstar (S.Omega j)
      (S.sigma j) (gaugePi P N1 m) := by
  obtain ⟨h0, hk⟩ := hPi4 j hj hjm
  refine ⟨hΩs, fun n hn t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    rw [iteratedDerivWithin_zero, pow_zero, mul_one]
    have h1 : W.CW * S.sigma j ≤ StrainFrame.omegaConst W A C' 0 * S.sigma j := by
      apply mul_le_mul_of_nonneg_right _ hsig
      unfold StrainFrame.omegaConst
      have : 0 ≤ C' 0 * (A.cUnit + A.cQ ^ 0) := by
        rw [pow_zero]
        exact mul_nonneg (hC' 0) (by linarith)
      linarith
    exact (h0 t ht).trans h1
  · have h2 := ((hk n hnpos hn).2 t ht).2
    unfold unitTwo at h2
    refine h2.trans ?_
    unfold StrainFrame.omegaConst
    have : 0 ≤ W.CW * gaugePi P N1 m ^ n * S.sigma j := by positivity
    nlinarith

/-- The vorticity constants are nonnegative. -/
private theorem StrainFrame.omegaConst_nonneg (W : StageWindows) (A : Letters) (C' : ℕ → ℝ)
    (hC' : ∀ i, 0 ≤ C' i) (hCW : 0 ≤ W.CW) (hcU : 0 ≤ A.cUnit) (hcQ : 0 ≤ A.cQ) (b : ℕ) :
    0 ≤ StrainFrame.omegaConst W A C' b := by
  unfold StrainFrame.omegaConst
  have : 0 ≤ A.cQ ^ b := pow_nonneg hcQ b
  exact add_nonneg hCW (mul_nonneg (hC' b) (by linarith))

/-- The shear constants are nonnegative. -/
private theorem StrainFrame.shearConst_nonneg (W : StageWindows) (A : Letters) (C' : ℕ → ℝ)
    (hC' : ∀ i, 0 ≤ C' i) (hCW : 0 ≤ W.CW) (hcU : 0 ≤ A.cUnit) (hcQ : 0 ≤ A.cQ) (b : ℕ) :
    0 ≤ StrainFrame.shearConst W A C' b :=
  TransferAux.convSeq_nonneg (StrainFrame.omegaConst_nonneg W A C' hC' hCW hcU hcQ)
    (TransferAux.convSeq_nonneg hC' hC') b

/-- The shear size factor is nonnegative. -/
private theorem StrainFrame.shearSize_nonneg : 0 ≤ StrainFrame.shearSize := by cas

/-- Each landed shear `ramp_j Ω_j (perp ê_j ⊗ ê_j)` is `Π_m`-controlled with size `σ_j`, from items
3 and 4 of Proposition 4.20 and a ramp equal to one. -/
private theorem StrainFrame.shearTerm (W : StageWindows) (A : Letters) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C' : ℕ → ℝ) (m j : ℕ) (hj : 1 ≤ j) (hjm : j + 1 ≤ m)
    (hPi3 : Pi3 C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.ehat (fun i t ↦ Mat2.perp (S.ehat i t))
      S.tilt m)
    (hPi4 : Pi4 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.Omega m)
    (hramp : ∀ t ∈ Ico (S.tIn m) S.Tstar, S.ramp P N1 k j t = 1)
    (hΩs : ContDiffOn ℝ ∞ (S.Omega j) (Ico (S.tIn m) S.Tstar))
    (hC' : ∀ i, 0 ≤ C' i) (hPi : 0 ≤ gaugePi P N1 m) (hsig : 0 ≤ S.sigma j) (hCW : 0 ≤ W.CW)
    (hcU : 0 ≤ A.cUnit) :
    IsPiControlled (StrainFrame.shearConst W A C') (Q P m) (S.tIn m) S.Tstar
      (fun t ↦ (S.ramp P N1 k j t * S.Omega j t) • Mat2.outer (Mat2.perp (S.ehat j t)) (S.ehat j t))
      (StrainFrame.shearSize * S.sigma j) (gaugePi P N1 m) := by
  have hΩ := StrainFrame.piOmega W A P N1 k S C' m j hj hjm hPi4 hΩs hC' hPi hsig hCW hcU
  have hjle : j ≤ m := by omega
  obtain ⟨hE, hEp, -, -⟩ := hPi3 j hjle
  have hT := IsPiControlled.piOuter hEp hE
  have hprod := IsPiControlled.piSmul hΩ hT
  have heq : EqOn
      (fun t ↦ (S.ramp P N1 k j t * S.Omega j t) • Mat2.outer (Mat2.perp (S.ehat j t)) (S.ehat j t))
      (fun t ↦ S.Omega j t • Mat2.outer (Mat2.perp (S.ehat j t)) (S.ehat j t))
      (Ico (S.tIn m) S.Tstar) := fun t ht ↦ by cas
  have hsize : StrainFrame.shearSize * S.sigma j = S.sigma j * (1 * 1) := by cas
  rw [hsize]
  exact IsPiControlled.piCongr hprod heq

/-- Repacking: a function controlled with larger constants is controlled with `C` when its size
bound holds with `C 0`. -/
theorem StrainFrame.piRepack {Cbig C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S P : ℝ} (hf : IsPiControlled Cbig n t₁ T f S P)
    (h0 : ∀ t ∈ Ico t₁ T, ‖f t‖ ≤ C 0 * S) (hC : ∀ k, 1 ≤ k → k ≤ n → Cbig k ≤ C k)
    (hS : 0 ≤ S) (hP : 0 ≤ P) : IsPiControlled C n t₁ T f S P := by
  refine ⟨hf.1, fun k hk t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    simpa [iteratedDerivWithin_zero] using h0 t ht
  · exact (hf.2 k hk t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hC k hkpos hk) (pow_nonneg hP _)) hS)

/-- From item 1 of Proposition 4.20: the rotation part `ψ' R` is `Π_m`-controlled with size
`Π_m`. -/
private theorem StrainFrame.psidotTerm (A : Letters) (P : DesignParams) (N1 : ℝ)
    (S : SkeletonReadout) (C' : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hPi1 : Pi1 A C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.psi m)
    (hpsi : ContDiffOn ℝ ∞ S.psi (Ico (S.tIn m) S.Tstar))
    (hpsi' : ∀ t ∈ Ico (S.tIn m) S.Tstar,
      HasDerivWithinAt S.psi (S.psidot t) (Ico (S.tIn m) S.Tstar) t) :
    IsPiControlled (fun b ↦ C' (b + 1) * A.cQ ^ (b + 1)) (Q P m - 1)
      (S.tIn m) S.Tstar (fun t ↦ S.psidot t • Mat2.rotGen) (gaugePi P N1 m) (gaugePi P N1 m) := by
  have hQ : Q P m - 1 + 1 = Q P m :=
    Nat.sub_add_cancel (Skeleton.StageAux.ScheduleAux.one_le_Q P m hm)
  have hshift : IsPiControlled (fun b ↦ C' (b + 1) * A.cQ ^ (b + 1)) (Q P m - 1) (S.tIn m) S.Tstar
      S.psidot (gaugePi P N1 m) (gaugePi P N1 m) := by
    refine IsPiControlled.piOfDerivShift (C := fun b ↦ C' b * A.cQ ^ b) hpsi hpsi' ?_
    intro b hb1 hb t ht
    rw [hQ] at hb
    exact hPi1 b hb1 hb t ht
  exact IsPiControlled.piSmulConst Mat2.rotGen AffineCore.Planar.norm_rotGen.le hshift

/-- Size of the strain below: `‖D_below‖ ≤ C_ψ + C_W Σ_{j < m} σ_j`. -/
private theorem StrainFrame.Dbelow_size (W : StageWindows) (A : Letters) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (C' : ℕ → ℝ) (m : ℕ)
    (hpsidot : ∀ t ∈ Ico (S.tIn m) S.Tstar, |S.psidot t| ≤ P.Cpsi)
    (hPi4 : Pi4 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.Omega m)
    (hramp : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → ∀ t ∈ Ico (S.tIn m) S.Tstar, S.ramp P N1 k j t = 1)
    {t : ℝ} (ht : t ∈ Ico (S.tIn m) S.Tstar) :
    ‖S.Dbelow P N1 k m t‖ ≤ P.Cpsi + W.CW * ∑ j ∈ Finset.Ico 1 m, S.sigma j := by
  unfold SkeletonReadout.Dbelow
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, AffineCore.Planar.norm_rotGen, mul_one, Real.norm_eq_abs]
    exact hpsidot t ht
  · rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.1 hj
    have hΩ := (hPi4 j hj1 (Nat.succ_le_of_lt hjm)).1 t ht
    rw [Real.norm_eq_abs] at hΩ
    rw [norm_smul, AffineCore.Planar.norm_outer, Mat2.norm_perp_eq, PiControlAux.ehat_norm, mul_one,
      mul_one, hramp j hj1 (Nat.succ_le_of_lt hjm) t ht, one_mul, Real.norm_eq_abs]
    exact hΩ

/-- Strain control from the rotation and shear terms, given the schedule bounds `Σ σ_j ≤ 2 Π_m`,
`C_ψ + C_W Σ σ_j ≤ Π_m` and the constant inequality. -/
private theorem StrainFrame.strainControl_of_terms (W : StageWindows) (A : Letters)
    (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C' C Csh : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) (Ssh : ℝ)
    (hPi1 : Pi1 A C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.psi m)
    (hPi4 : Pi4 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.Omega m)
    (hpsi : ContDiffOn ℝ ∞ S.psi (Ico (S.tIn m) S.Tstar))
    (hpsi' : ∀ t ∈ Ico (S.tIn m) S.Tstar,
      HasDerivWithinAt S.psi (S.psidot t) (Ico (S.tIn m) S.Tstar) t)
    (hpsidot : ∀ t ∈ Ico (S.tIn m) S.Tstar, |S.psidot t| ≤ P.Cpsi)
    (hramp : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → ∀ t ∈ Ico (S.tIn m) S.Tstar, S.ramp P N1 k j t = 1)
    (hshear : ∀ j ∈ Finset.Ico 1 m,
      IsPiControlled Csh (Q P m) (S.tIn m) S.Tstar
        (fun t ↦ (S.ramp P N1 k j t * S.Omega j t) •
          Mat2.outer (Mat2.perp (S.ehat j t)) (S.ehat j t))
        (Ssh * S.sigma j) (gaugePi P N1 m))
    (hCsh : ∀ b : ℕ, 0 ≤ Csh b) (hSsh : 0 ≤ Ssh) (hLet_gaugePi : 1 ≤ gaugePi P N1 m)
    (hSched_sigmaSum : ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ 2 * gaugePi P N1 m)
    (hSched_sizeBudget : P.Cpsi + W.CW * ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ gaugePi P N1 m)
    (hC0 : 1 ≤ C 0)
    (hC_strain : ∀ b : ℕ, 1 ≤ b → b ≤ Q P m - 1 →
      C' (b + 1) * A.cQ ^ (b + 1) + 2 * Ssh * Csh b ≤ C b) :
    IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar (S.Dbelow P N1 k m) (gaugePi P N1 m)
      (gaugePi P N1 m) := by
  have hPi0 : 0 ≤ gaugePi P N1 m := zero_le_one.trans hLet_gaugePi
  have hψ := StrainFrame.psidotTerm A P N1 S C' m hm hPi1 hpsi hpsi'
  have hsum := IsPiControlled.piSum (Finset.Ico 1 m) hPi0 hshear
  have hsum' : IsPiControlled (fun b ↦ 2 * Ssh * Csh b) (Q P m - 1) (S.tIn m) S.Tstar
      (fun t ↦ ∑ j ∈ Finset.Ico 1 m,
        (S.ramp P N1 k j t * S.Omega j t) • Mat2.outer (Mat2.perp (S.ehat j t)) (S.ehat j t))
      (gaugePi P N1 m) (gaugePi P N1 m) := by
    refine IsPiControlled.piMonoEnvelope (IsPiControlled.piOfLe hsum (Nat.sub_le _ _)) fun b _ ↦ ?_
    have hS : ∑ j ∈ Finset.Ico 1 m, Ssh * S.sigma j ≤ Ssh * (2 * gaugePi P N1 m) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hSched_sigmaSum hSsh
    have hnn : 0 ≤ Csh b * gaugePi P N1 m ^ b := mul_nonneg (hCsh b) (pow_nonneg hPi0 _)
    calc Csh b * gaugePi P N1 m ^ b * ∑ j ∈ Finset.Ico 1 m, Ssh * S.sigma j
        ≤ Csh b * gaugePi P N1 m ^ b * (Ssh * (2 * gaugePi P N1 m)) :=
          mul_le_mul_of_nonneg_left hS hnn
      _ = 2 * Ssh * Csh b * gaugePi P N1 m ^ b * gaugePi P N1 m := by ring
  have hbig : IsPiControlled (fun b ↦ C' (b + 1) * A.cQ ^ (b + 1) + 2 * Ssh * Csh b) (Q P m - 1)
      (S.tIn m) S.Tstar (S.Dbelow P N1 k m) (gaugePi P N1 m) (gaugePi P N1 m) := by
    refine IsPiControlled.piCongr
        (IsPiControlled.piAdd (S := gaugePi P N1 m) hPi0 hψ hsum' fun b _ ↦ ?_)
      fun t _ ↦ rfl
    ring_nf
    exact le_rfl
  refine StrainFrame.piRepack hbig (fun t ht ↦ ?_) hC_strain hPi0 hPi0
  have h := StrainFrame.Dbelow_size W A P N1 k S C' m hpsidot hPi4 hramp ht
  nlinarith [h, hSched_sizeBudget, hC0, hPi0]

/-- Strain control: the strain below layer `m` is `Π_m`-controlled with size `Π_m` up to order
`Q_m - 1`, from items 1, 3 and 4 of Proposition 4.20 and the schedule bounds. -/
theorem StrainFrame.strainControl (W : StageWindows) (A : Letters) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C' C : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hPi1 : Pi1 A C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.psi m)
    (hPi3 : Pi3 C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.ehat (fun i t ↦
      Mat2.perp (S.ehat i t)) S.tilt m)
    (hPi4 : Pi4 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.Omega m)
    (hpsi : ContDiffOn ℝ ∞ S.psi (Ico (S.tIn m) S.Tstar))
    (hpsi' : ∀ t ∈ Ico (S.tIn m) S.Tstar,
      HasDerivWithinAt S.psi (S.psidot t) (Ico (S.tIn m) S.Tstar) t)
    (hpsidot : ∀ t ∈ Ico (S.tIn m) S.Tstar, |S.psidot t| ≤ P.Cpsi)
    (hOmega : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → ContDiffOn ℝ ∞ (S.Omega j) (Ico (S.tIn m) S.Tstar))
    (hramp : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → ∀ t ∈ Ico (S.tIn m) S.Tstar, S.ramp P N1 k j t = 1)
    (hC'_nonneg : ∀ i : ℕ, 0 ≤ C' i)
    (hLet_CW : 0 ≤ W.CW) (hLet_cUnit : 0 ≤ A.cUnit) (hLet_cQ : 0 ≤ A.cQ)
    (hLet_gaugePi : 1 ≤ gaugePi P N1 m)
    (hSched_sigma_nonneg : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → 0 ≤ S.sigma j)
    (hSched_sigmaSum : ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ 2 * gaugePi P N1 m)
    (hSched_sizeBudget : P.Cpsi + W.CW * ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ gaugePi P N1 m)
    (hC0 : 1 ≤ C 0)
    (hC_strain : ∀ b : ℕ, 1 ≤ b → b ≤ Q P m - 1 →
      C' (b + 1) * A.cQ ^ (b + 1) + 2 * StrainFrame.shearConst W A C' b ≤ C b) :
    IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar (S.Dbelow P N1 k m) (gaugePi P N1 m)
      (gaugePi P N1 m) := by
  have hPi0 : 0 ≤ gaugePi P N1 m := zero_le_one.trans hLet_gaugePi
  refine StrainFrame.strainControl_of_terms W A P N1 k S C' C (StrainFrame.shearConst W A C') m hm
    StrainFrame.shearSize hPi1 hPi4 hpsi hpsi' hpsidot hramp (fun j hj ↦ ?_)
    (StrainFrame.shearConst_nonneg W A C' hC'_nonneg hLet_CW hLet_cUnit hLet_cQ)
    StrainFrame.shearSize_nonneg hLet_gaugePi hSched_sigmaSum hSched_sizeBudget
    hC0 (fun b hb1 hb ↦ ?_)
  · obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.1 hj
    exact StrainFrame.shearTerm W A P N1 k S C' m j hj1 (Nat.succ_le_of_lt hjm) hPi3 hPi4
      (hramp j hj1 (Nat.succ_le_of_lt hjm)) (hOmega j hj1 (Nat.succ_le_of_lt hjm)) hC'_nonneg hPi0
      (hSched_sigma_nonneg j hj1 (Nat.succ_le_of_lt hjm)) hLet_CW hLet_cUnit
  · have h := hC_strain b hb1 hb
    simpa [StrainFrame.shearSize] using h

/-- `D_{n+1}(0)` depends only on the coefficients up to `n`. -/
private theorem StrainFrame.Dconst_congr_zero {c c' : ℕ → ℝ} {n : ℕ} (h : ∀ i ≤ n, c i = c' i) :
    Dconst c (n + 1) 0 = Dconst c' (n + 1) 0 := by
  suffices hs : ∀ j i, i + j ≤ n + 1 → Dconst c j i = Dconst c' j i from hs (n + 1) 0 (by omega)
  intro j
  induction j with
  | zero => intro i _; rfl
  | succ j ih =>
    intro i hij
    rw [Dconst_succ, Dconst_succ, ih (i + 1) (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hai : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rw [ih a (by omega), h (i - a) (by omega)]

/-- The step of `piConstOf`: the larger of the demand at `n + 1` and `D_{n+1}(0)`. -/
noncomputable def StrainFrame.piConstStep (E : ℕ → ℝ) (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  max (E (n + 1)) (Dconst c (n + 1) 0)

/-- The step of `piConstOf` is index local. -/
private theorem StrainFrame.piConstStep_local (E : ℕ → ℝ) :
    IndexLocal (StrainFrame.piConstStep E) := by
  intro n c c' h
  unfold StrainFrame.piConstStep
  rw [StrainFrame.Dconst_congr_zero h]

/-- The constants dominating a demand `E` and their own linear-system constants. -/
noncomputable def StrainFrame.piConstOf (E : ℕ → ℝ) : ℕ → ℝ :=
  masterConst (StrainFrame.piConstStep E)

/-- `piConstOf E 0 = 1`. -/
theorem StrainFrame.piConstOf_zero (E : ℕ → ℝ) : StrainFrame.piConstOf E 0 = 1 := by rfl

/-- `piConstOf E ≥ 1`. -/
theorem StrainFrame.one_le_piConstOf (E : ℕ → ℝ) (b : ℕ) : 1 ≤ StrainFrame.piConstOf E b :=
  one_le_masterConst b

/-- `piConstOf E` is a constant sequence. -/
theorem StrainFrame.isConstSeq_piConstOf (E : ℕ → ℝ) : IsConstSeq (StrainFrame.piConstOf E) :=
  fun b ↦ StrainFrame.one_le_piConstOf E b

/-- `piConstOf E` dominates the demand from order one on. -/
theorem StrainFrame.le_piConstOf (E : ℕ → ℝ) {b : ℕ} (hb : 1 ≤ b) :
    E b ≤ StrainFrame.piConstOf E b := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  exact (le_max_left _ _).trans (step_le_masterConst_succ (StrainFrame.piConstStep_local E) n)

/-- `piConstOf E` dominates its own linear-system constants. -/
theorem StrainFrame.Dconst_le_piConstOf (E : ℕ → ℝ) (b : ℕ) :
    Dconst (StrainFrame.piConstOf E) b 0 ≤ StrainFrame.piConstOf E b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Dconst_zero_zero, StrainFrame.piConstOf_zero]
  · obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
    exact (le_max_right _ _).trans (step_le_masterConst_succ (StrainFrame.piConstStep_local E) n)

/-- `piConstOf E` is monotone. -/
theorem StrainFrame.piConstOf_mono (E : ℕ → ℝ) : Monotone (StrainFrame.piConstOf E) :=
  masterConst_mono

/-- The strain constants: `piConstOf` of the demand of `strainControl`. -/
@[expose]
noncomputable def StrainFrame.strainConst (W : StageWindows) (A : Letters) (C' : ℕ → ℝ) : ℕ → ℝ :=
  StrainFrame.piConstOf fun b ↦ C' (b + 1) * A.cQ ^ (b + 1) + 2 * StrainFrame.shearConst W A C' b

/-- The demand of item A1: `C'_{b+1} c_Q^(b+1) + 2 shearConst_b`. -/
@[expose] noncomputable def StrainFrame.budgetDemandA1 (W : StageWindows) (A : Letters)
    (C' : ℕ → ℝ) (b : ℕ) : ℝ :=
  C' (b + 1) * A.cQ ^ (b + 1) + 2 * StrainFrame.shearConst W A C' b

/-- The flow map constants of item A2: the linear-system constants of the strain constants. -/
@[expose]
noncomputable def StrainFrame.budgetCM (W : StageWindows) (A : Letters) (C' : ℕ → ℝ) (b : ℕ) : ℝ :=
  Dconst (StrainFrame.strainConst W A C') b 0

/-- `1 + C'_b (c_unit + c_Q^b)`. -/
@[expose] noncomputable def StrainFrame.budgetCA (A : Letters) (C' : ℕ → ℝ) (b : ℕ) : ℝ :=
  1 + C' b * (A.cUnit + A.cQ ^ b)

/-- The convolution of `budgetCA` with `C'`. -/
@[expose] noncomputable def StrainFrame.budgetCG (A : Letters) (C' : ℕ → ℝ) : ℕ → ℝ :=
  convSeq (StrainFrame.budgetCA A C') C'

/-- The demand of item A2. -/
@[expose] noncomputable def StrainFrame.budgetDemandA2 (W : StageWindows) (A : Letters)
    (C' : ℕ → ℝ) (b : ℕ) : ℝ :=
  max (C' (b + 1) * A.cQ ^ (b + 1)) (max (C' b) (max (StrainFrame.budgetCA A C' b)
    (max (convSeq (StrainFrame.budgetCA A C') C' b) (max (StrainFrame.budgetCG A C' b)
    (max (convSeq C' (StrainFrame.budgetCG A C') b)
    (max (convSeq (convSeq C' (StrainFrame.budgetCG A C')) C' b)
    (max (2 * convSeq (StrainFrame.budgetCG A C') (StrainFrame.budgetCM W A C') b)
    (max (convSeq (StrainFrame.budgetCM W A C') (StrainFrame.budgetCM W A C') b)
      (StrainFrame.budgetCM W A C' b)))))))))

/-- The constants of item A2: `piConstOf` of its demand. -/
@[expose] noncomputable def StrainFrame.budgetConstA2 (W : StageWindows) (A : Letters)
    (C' : ℕ → ℝ) : ℕ → ℝ :=
  StrainFrame.piConstOf (StrainFrame.budgetDemandA2 W A C')

/-- The strain constants are nonnegative. -/
theorem StrainFrame.strainConst_nonneg (W : StageWindows) (A : Letters) (C' : ℕ → ℝ) (b : ℕ) :
    0 ≤ StrainFrame.strainConst W A C' b := zero_le_one.trans (StrainFrame.one_le_piConstOf _ b)

/-- The flow map constants are nonnegative. -/
theorem StrainFrame.budgetCM_nonneg (W : StageWindows) (A : Letters) (C' : ℕ → ℝ) (b : ℕ) :
    0 ≤ StrainFrame.budgetCM W A C' b :=
  StrainFrame.Dconst_nonneg (StrainFrame.strainConst_nonneg W A C') b 0

/-- The flow map constants are `1` at order zero. -/
theorem StrainFrame.budgetCM_zero (W : StageWindows) (A : Letters) (C' : ℕ → ℝ) :
    StrainFrame.budgetCM W A C' 0 = 1 := by rfl

/-- `budgetCA ≥ 0`. -/
theorem StrainFrame.budgetCA_nonneg (A : Letters) (C' : ℕ → ℝ) (hC' : ∀ i, 0 ≤ C' i)
    (hcU : 0 ≤ A.cUnit)
    (hcQ : 0 ≤ A.cQ) (b : ℕ) : 0 ≤ StrainFrame.budgetCA A C' b := by
  unfold StrainFrame.budgetCA
  exact add_nonneg zero_le_one (mul_nonneg (hC' b) (add_nonneg hcU (pow_nonneg hcQ b)))

/-- `budgetCG ≥ 0`. -/
theorem StrainFrame.budgetCG_nonneg (A : Letters) (C' : ℕ → ℝ) (hC' : ∀ i, 0 ≤ C' i)
    (hcU : 0 ≤ A.cUnit)
    (hcQ : 0 ≤ A.cQ) (b : ℕ) : 0 ≤ StrainFrame.budgetCG A C' b :=
  TransferAux.convSeq_nonneg (StrainFrame.budgetCA_nonneg A C' hC' hcU hcQ) hC' b

/-- The self-convolution of the flow map constants is `1` at order zero. -/
theorem StrainFrame.convSeq_budgetCM_zero (W : StageWindows) (A : Letters) (C' : ℕ → ℝ) :
    convSeq (StrainFrame.budgetCM W A C') (StrainFrame.budgetCM W A C') 0 = 1 := by
  simp [convSeq, StrainFrame.budgetCM_zero]

/-- The constants of item A2 dominate its demand from order one on. -/
theorem StrainFrame.le_budgetConstA2 {W : StageWindows} {A : Letters} {C' : ℕ → ℝ} {e : ℝ} {b : ℕ}
    (hb : 1 ≤ b) (he : e ≤ StrainFrame.budgetDemandA2 W A C' b) :
      e ≤ StrainFrame.budgetConstA2 W A C' b :=
  he.trans (StrainFrame.le_piConstOf (StrainFrame.budgetDemandA2 W A C') hb)

/-- Control passes to larger nonnegative constants when `C 0 > 0`. -/
theorem StrainFrame.piMono_of_pos {C D : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S P : ℝ} (h : IsPiControlled C n t₁ T f S P) (hne : t₁ < T)
    (hC0 : 0 < C 0) (hle : ∀ b, C b ≤ D b) (hD : ∀ b, 0 ≤ D b) (hP : 0 ≤ P) :
    IsPiControlled D n t₁ T f S P := by
  have h0 := h.2 0 (Nat.zero_le _) t₁ ⟨le_rfl, hne⟩
  rw [pow_zero, mul_one] at h0
  have hS : 0 ≤ S := by
    by_contra hS
    have : C 0 * S < 0 := mul_neg_of_pos_of_neg hC0 (lt_of_not_ge hS)
    exact absurd ((norm_nonneg _).trans h0) (not_le.2 this)
  exact IsPiControlled.piMono h le_rfl (fun b _ ↦ hle b) (fun b _ ↦ hD b) hP hS le_rfl

/-- Item A1 of Theorem A passes to larger nonnegative constants. -/
theorem StrainFrame.strainControl_mono {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {C D : ℕ → ℝ} {m : ℕ} (h : StrainFrameControl P N1 k S C m) (hne : S.tIn m < S.Tstar)
    (hC0 : 0 < C 0) (hle : ∀ b, C b ≤ D b) (hD : ∀ b, 0 ≤ D b) (hP : 0 ≤ gaugePi P N1 m) :
      StrainFrameControl P N1 k S D m := by
  refine ⟨StrainFrame.piMono_of_pos h.1 hne hC0 hle hD hP, h.2.1, fun K hK ↦ ?_⟩
  obtain ⟨hM, hMinv⟩ := h.2.2 K hK
  exact ⟨StrainFrame.piMono_of_pos hM hne hC0 hle hD hP,
      StrainFrame.piMono_of_pos hMinv hne hC0 hle hD hP⟩

end AffineCore.TimeRegularity
