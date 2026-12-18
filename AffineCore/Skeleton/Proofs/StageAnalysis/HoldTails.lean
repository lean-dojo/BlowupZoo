/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.FamilyWindow
import AffineCore.Skeleton.Framework.StageAux.ReadoutNumbering
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Framework.ODE.ElementaryBounds
import AffineCore.Skeleton.Framework.StageAux.OldStrainErrorsCore

/-!
# Step H (vii), the tails of the older layers

We prove `HoldTailsStatement`. At a stage `m ≥ 2`, for every older layer `j < m` the coefficient
mass `∫ |â_j| + |b̂_j|` from `t_a(j + 1)` to `t_b(m)` is bounded by `kTail` times the tilts `s_j`,
`s_{j+1}`, the log gain and the inverse gradient scales of the stages in between. Here
`â_j = 𝒢_j / (|ζ_j| σ_{j-1})` and `b̂_j = σ_{j-1} ζ_{j,0}`.

The contribution of stage `m` is `StageTail`. Pointwise, `|â_j| + |b̂_j|` is at most
`((1 + g) sin s_j / ζlo + ζhi Φ) σ_{j-1}`, from the bound on `𝒢_j` in Step H (vi) and the bounds on
the polar angles. For the layer just below (`j + 1 = m`) the integral runs over the blend of length
`1/Γ_m` and the steer of length `(1 + 1/L_m)/Γ_m`. For the older layers it runs over the whole
stage, of length at most `CS / σ_{m-2}` by Step H (iv). `assemble` adds the
contribution of stage `m` to the tail mass that (H) carries from the earlier stages.
-/

public section

noncomputable section
open Set MeasureTheory

namespace AffineCore.StageAnalysis

open BoussinesqBlowup

namespace HoldTailsStatement

/-- For `0 < G ≤ (1 + g) σ' Γ`, `z ≥ ζlo > 0` and `σ' > 0`, `G/(z σ') ≤ (1 + g) Γ / ζlo`. This
bounds `â_j`. -/
private theorem ahat_le {G g σ' Γ z zlo : ℝ} (hG : 0 < G) (hGle : G ≤ (1 + g) * σ' * Γ)
    (hz : zlo ≤ z) (hzlo : 0 < zlo) (hσ : 0 < σ') : G / (z * σ') ≤ (1 + g) * Γ / zlo := by
  have hzpos : 0 < z := hzlo.trans_le hz
  rw [div_le_div_iff₀ (mul_pos hzpos hσ) hzlo]
  calc G * zlo ≤ (1 + g) * σ' * Γ * zlo := mul_le_mul_of_nonneg_right hGle hzlo.le
    _ ≤ (1 + g) * σ' * Γ * z := by nlinarith
    _ = (1 + g) * Γ * (z * σ') := by ring

/-- For `z0 = n_z sin φ` with `0 ≤ n_z ≤ ζhi`, `|φ| ≤ B` and `σ' ≥ 0`, `|σ' z0| ≤ σ' ζhi B`. This
bounds `b̂_j`. -/
private theorem bhat_le {σ' z0 nz φ zhi B : ℝ} (hσ : 0 ≤ σ')
    (hpolar : z0 = nz * Real.sin φ)
    (hnz : 0 ≤ nz) (hnzhi : nz ≤ zhi) (hφ : |φ| ≤ B) : |σ' * z0| ≤ σ' * zhi * B := by
  rw [hpolar, abs_mul, abs_of_nonneg hσ, abs_mul, abs_of_nonneg hnz]
  have hsin : |Real.sin φ| ≤ B := (Real.abs_sin_le_abs (x := φ)).trans hφ
  calc σ' * (nz * |Real.sin φ|) ≤ σ' * (zhi * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hnzhi hsin (abs_nonneg _) (hnz.trans hnzhi)) hσ
    _ = σ' * zhi * B := by ring

/-- The contribution of stage `m` to the tail of layer `j`: `|â_j| + |b̂_j|` is integrable over the
stage, for `j + 1 = m` its integral over `[t_a(m), t_b(m)]` is at most
`kTail (s_j / L_m + s_{j+1})`, and for `j + 2 ≤ m` its integral over the stage times `σ_{m-2}` is at
most `kTail (s_j + s_{j+1}) σ_{j-1}`. -/
def StageTail (L : StageLetters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m j : ℕ) : Prop :=
  IntervalIntegrable (fun t ↦ |S.ahat P N1 k j t| + |S.bhat j t|) volume (S.tIn m) (S.tB m) ∧
  (j + 1 = m →
    IntervalIntegrable (fun t ↦ |S.ahat P N1 k j t| + |S.bhat j t|) volume (S.tA m) (S.tB m) ∧
    (∫ t in (S.tA m)..(S.tB m), (|S.ahat P N1 k j t| + |S.bhat j t|)) ≤
      L.kTail * (S.sTilt P N1 k j / SkeletonReadout.L P N1 k m + S.sTilt P N1 k (j + 1))) ∧
  (j + 2 ≤ m →
    (∫ t in (S.tIn m)..(S.tB m), (|S.ahat P N1 k j t| + |S.bhat j t|)) * S.sigma (m - 2) ≤
      L.kTail * (S.sTilt P N1 k j + S.sTilt P N1 k (j + 1)) * S.sigma (j - 1))

/-- Step H (vii) at stage `m` from `StageTail` for every older layer `j`, adding to it the tail mass
up to `t_in(m)` that (H) provides when `j + 2 ≤ m`. -/
private theorem assemble {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hm : 2 ≤ m)
    (hH : hypH W L P ε εs N1 k S m) (hσ : 0 < S.sigma (m - 2))
    (htail : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → StageTail L P N1 k S m j) :
    HoldTails L P N1 k S m := by
  intro j hj hjm
  obtain ⟨hint, hb, hc⟩ := htail j hj hjm
  rcases Nat.lt_or_ge (j + 1) m with hlt | hge
  · have hj2 : j + 2 ≤ m := hlt
    obtain ⟨hint0, hcum0⟩ := hH.2.tail_mass j hj hj2
    have hintAll := hint0.trans hint
    have hcσ := hc hj2
    have hstage : (∫ t in (S.tIn m)..(S.tB m), (|S.ahat P N1 k j t| + |S.bhat j t|)) ≤
        L.kTail * (S.sTilt P N1 k j + S.sTilt P N1 k (j + 1)) * S.sigma (j - 1) *
          (S.sigma (m - 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hσ]
      exact hcσ
    refine ⟨hintAll, fun h ↦ absurd h (by omega), hc, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint,
      Nat.Ico_succ_right_eq_insert_Ico (by omega : j + 2 ≤ m),
      Finset.sum_insert Finset.right_notMem_Ico, mul_add]
    linarith
  · have hjm' : j + 1 = m := le_antisymm hjm hge
    subst hjm'
    obtain ⟨hintA, hbd⟩ := hb rfl
    have hempty : Finset.Ico (j + 2) (j + 1 + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    refine ⟨hintA, fun _ ↦ hbd, fun h ↦ absurd h (by omega), ?_⟩
    rw [hempty, Finset.sum_empty, mul_zero, add_zero]
    exact hbd

/-- For an admissible design every ramp `η_i` is continuous in time. -/
private theorem ramp_continuous {P : DesignParams} (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (i : ℕ) : Continuous (S.ramp P N1 k i) := by
  change Continuous (fun t ↦ if i = 0 then (1 : ℝ) else P.eta (S.Gam P N1 k i * (t - S.tIn i)))
  split_ifs
  · exact continuous_const
  · exact hP.eta_smooth.continuous.comp (by fun_prop)

/-- The tilt of layer `i ≤ j` is continuous on `I` when `ψ` and the polar angles `φ_1, …, φ_j`
are. -/
private theorem tilt_continuousOn {S : SkeletonReadout} {I : Set ℝ} {j : ℕ}
    (hψ : ContinuousOn S.psi I) (hφ : ∀ i, 1 ≤ i → i ≤ j → ContinuousOn (S.phi i) I)
    (i : ℕ) (hi : i ≤ j) : ContinuousOn (S.tilt i) I := by
  change ContinuousOn (fun t ↦ if i = 0 then -S.psi t else S.phi i t) I
  split_ifs with h
  · exact hψ.neg
  · exact hφ i (Nat.one_le_iff_ne_zero.2 h) hi

/-- The layer gradient `A_i`, `i ≤ j`, is continuous on `I` when the covectors and amplitudes
`ζ_1, …, ζ_j` and `Θ_1, …, Θ_j` are. -/
private theorem Aamp_continuousOn {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout}
    {I : Set ℝ} {j : ℕ} (hζ : ∀ i, 1 ≤ i → i ≤ j → ContinuousOn (S.zeta i) I)
    (hΘ : ∀ i, 1 ≤ i → i ≤ j → ContinuousOn (S.Theta i) I) (i : ℕ) (hi : i ≤ j) :
    ContinuousOn (S.Aamp P N1 i) I := by
  change ContinuousOn (fun t ↦ if i = 0 then P.A0 else N P N1 i * ‖S.zeta i t‖ * S.Pamp i t) I
  split_ifs with h
  · exact continuousOn_const
  · have h1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 h
    exact (continuousOn_const.mul (hζ i h1 hi).norm).mul (hΘ i h1 hi).neg

/-- The growth coefficient `𝒢_j` is continuous on `I` when `ψ` and the covectors, amplitudes and
polar angles of the layers up to `j` are. -/
private theorem calG_continuousOn {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {I : Set ℝ} {j : ℕ}
    (hζ : ∀ i, 1 ≤ i → i ≤ j → ContinuousOn (S.zeta i) I)
    (hΘ : ∀ i, 1 ≤ i → i ≤ j → ContinuousOn (S.Theta i) I) (hψ : ContinuousOn S.psi I)
    (hφ : ∀ i, 1 ≤ i → i ≤ j → ContinuousOn (S.phi i) I) :
    ContinuousOn (S.calG P N1 k j) I := by
  change ContinuousOn (fun t ↦ ∑ i ∈ Finset.range j,
    S.ramp P N1 k i t * S.Aamp P N1 i t * Real.sin (S.thetaPair i j t)) I
  refine continuousOn_finsetSum _ fun i hi ↦ ?_
  have hij : i ≤ j := (Finset.mem_range.1 hi).le
  refine (((ramp_continuous hP N1 k S i).continuousOn).mul
    (Aamp_continuousOn hζ hΘ i hij)).mul ?_
  exact Real.continuous_sin.comp_continuousOn
    ((tilt_continuousOn hψ hφ j le_rfl).sub
      (tilt_continuousOn hψ hφ i hij))

/-- The tail integrand `|â_j| + |b̂_j|` is continuous on `I` under the continuity hypotheses of
`calG_continuousOn`, when `ζ_j` does not vanish on `I` and `σ_{j-1} ≠ 0`. -/
private theorem integrand_continuousOn {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {I : Set ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hζ : ∀ i, 1 ≤ i → i ≤ j → ContinuousOn (S.zeta i) I)
    (hΘ : ∀ i, 1 ≤ i → i ≤ j → ContinuousOn (S.Theta i) I) (hψ : ContinuousOn S.psi I)
    (hφ : ∀ i, 1 ≤ i → i ≤ j → ContinuousOn (S.phi i) I)
    (hz : ∀ t ∈ I, S.zeta j t ≠ 0) (hσ : S.sigma (j - 1) ≠ 0) :
    ContinuousOn (fun t ↦ |S.ahat P N1 k j t| + |S.bhat j t|) I := by
  have hcalG := calG_continuousOn hP (k := k) (N1 := N1) hζ hΘ hψ hφ
  have hahat : ContinuousOn (S.ahat P N1 k j) I := by
    change ContinuousOn (fun t ↦ S.calG P N1 k j t / (‖S.zeta j t‖ * S.sigma (j - 1))) I
    exact hcalG.div ((hζ j hj le_rfl).norm.mul continuousOn_const)
      (fun t ht ↦ mul_ne_zero (norm_ne_zero_iff.2 (hz t ht)) hσ)
  have hbhat : ContinuousOn (S.bhat j) I := by
    change ContinuousOn (fun t ↦ S.sigma (j - 1) * (S.zeta j t) 0) I
    exact continuousOn_const.mul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous.comp_continuousOn
        (hζ j hj le_rfl))
  exact hahat.abs.add hbhat.abs

/-- The clause for the older layers in scalar form. If `0 ≤ f ≤ (A s_j + B s_{j+1}) σ_j` on
`[a, b]`, `(b - a) σ2 ≤ T` and `T A, T B ≤ K`, then `(∫ f) σ2 ≤ K (s_j + s_{j+1}) σ_j`. -/
theorem clause_c {f : ℝ → ℝ} {a b σ2 T A B sj sj1 σj K : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, 0 ≤ f t ∧ f t ≤ (A * sj + B * sj1) * σj) (hσ2 : 0 ≤ σ2)
    (hlen : (b - a) * σ2 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hsj : 0 ≤ sj) (hsj1 : 0 ≤ sj1)
    (hσj : 0 ≤ σj) (hKA : T * A ≤ K) (hKB : T * B ≤ K) :
    (∫ t in a..b, f t) * σ2 ≤ K * (sj + sj1) * σj := by
  have h1 : (∫ t in a..b, f t) ≤ (A * sj + B * sj1) * σj * (b - a) :=
    ODE.integral_le_of_abs_le_const hab fun t ht ↦ (abs_of_nonneg (hf t ht).1).trans_le (hf t ht).2
  have hC : 0 ≤ (A * sj + B * sj1) * σj := by positivity
  calc (∫ t in a..b, f t) * σ2 ≤ (A * sj + B * sj1) * σj * (b - a) * σ2 :=
        mul_le_mul_of_nonneg_right h1 hσ2
    _ = (A * sj + B * sj1) * σj * ((b - a) * σ2) := by ring
    _ ≤ (A * sj + B * sj1) * σj * T := mul_le_mul_of_nonneg_left hlen hC
    _ = (T * A) * sj * σj + (T * B) * sj1 * σj := by ring
    _ ≤ K * sj * σj + K * sj1 * σj := by
        have h2 : (T * A) * sj * σj ≤ K * sj * σj :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKA hsj) hσj
        have h3 : (T * B) * sj1 * σj ≤ K * sj1 * σj :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKB hsj1) hσj
        linarith
    _ = K * (sj + sj1) * σj := by ring

/-- The integral of a nonnegative function bounded by `C₁` on `[a, c]` and by `C₂` on `[c, b]` is at
most `C₁ (c - a) + C₂ (b - c)`. -/
theorem clause_b_split {f : ℝ → ℝ} {a c b C₁ C₂ : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : IntervalIntegrable f volume a c) (h2 : IntervalIntegrable f volume c b)
    (hf1 : ∀ t ∈ Icc a c, 0 ≤ f t ∧ f t ≤ C₁) (hf2 : ∀ t ∈ Icc c b, 0 ≤ f t ∧ f t ≤ C₂) :
    (∫ t in a..b, f t) ≤ C₁ * (c - a) + C₂ * (b - c) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  refine add_le_add (ODE.integral_le_of_abs_le_const hac fun t ht ↦ ?_)
    (ODE.integral_le_of_abs_le_const hcb fun t ht ↦ ?_)
  · exact (abs_of_nonneg (hf1 t ht).1).trans_le (hf1 t ht).2
  · exact (abs_of_nonneg (hf2 t ht).1).trans_le (hf2 t ht).2

/-- If `N1 > 0` then every frequency `N_j` with `j ≥ 1` is nonzero. -/
private theorem N_ne_zero {P : DesignParams} {N1 : ℝ} (h1 : 0 < N1) :
    ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0
  | 0, h => absurd h (by omega)
  | 1, _ => by change N1 ≠ 0; exact h1.ne'
  | (j + 2), _ => by
      change N P N1 (j + 1) ^ Q P (j + 2) ≠ 0
      exact pow_ne_zero _ (N_ne_zero h1 (j + 1) (by omega))

/-- Continuity on stage `n + 1` of the protocol of record. When the record agrees with the member of
the kick family at the landing root on the stage and the covectors do not vanish there, `ψ` and the
covectors, amplitudes `Θ_i` and polar angles `φ_i` of the layers `i ≤ n + 1` are continuous on
`[t_in, t_b]`. -/
private theorem regular {W : StageWindows} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ} (hP : P.Admissible) {n : ℕ} (hn : 1 ≤ n)
    (hND : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (hN1 : 0 < N1) (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k (n + 1))
    (hL : 0 < logGain P N1 k (n + 1))
    (hlam : (Protocol.readout W P N1 k).lam (n + 1) ∈
      Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)))
    (hfal : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
      ((Protocol.readout W P N1 k).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).psi t =
          (Protocol.readout W P N1 k).psi t ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
          (Protocol.familyReadout W P N1 k (n + 1)
            ((Protocol.readout W P N1 k).lam (n + 1))).M j t =
              (Protocol.readout W P N1 k).M j t ∧
            (Protocol.familyReadout W P N1 k (n + 1)
              ((Protocol.readout W P N1 k).lam (n + 1))).Minv j t =
              (Protocol.readout W P N1 k).Minv j t ∧
            (Protocol.familyReadout W P N1 k (n + 1)
              ((Protocol.readout W P N1 k).lam (n + 1))).zeta j t =
              (Protocol.readout W P N1 k).zeta j t ∧
            (Protocol.familyReadout W P N1 k (n + 1)
              ((Protocol.readout W P N1 k).lam (n + 1))).phi j t =
              (Protocol.readout W P N1 k).phi j t ∧
            (Protocol.familyReadout W P N1 k (n + 1)
              ((Protocol.readout W P N1 k).lam (n + 1))).Theta j t =
              (Protocol.readout W P N1 k).Theta j t ∧
            (Protocol.familyReadout W P N1 k (n + 1)
              ((Protocol.readout W P N1 k).lam (n + 1))).Omega j t =
              (Protocol.readout W P N1 k).Omega j t)
    (hlen : ∀ i, 1 ≤ i → i ≤ n + 1 → ∀ t ∈ (Protocol.readout W P N1 k).Wwin (n + 1),
      0 < ‖(Protocol.readout W P N1 k).zeta i t‖) :
    (∀ i, 1 ≤ i → i ≤ n + 1 →
      ContinuousOn ((Protocol.readout W P N1 k).zeta i)
          (Icc ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1))) ∧
      ContinuousOn ((Protocol.readout W P N1 k).Theta i)
          (Icc ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1))) ∧
      ContinuousOn ((Protocol.readout W P N1 k).phi i)
          (Icc ((Protocol.readout W P N1 k).tIn (n + 1))
            ((Protocol.readout W P N1 k).tB (n + 1)))) ∧
    ContinuousOn (Protocol.readout W P N1 k).psi
      (Icc ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1))) := by
  set S : SkeletonReadout := Protocol.readout W P N1 k with hSdef
  set pd := Protocol.protocolData W.CS P N1 k with hpd
  set R : SkeletonReadout := Protocol.familyReadout W P N1 k (n + 1) (S.lam (n + 1)) with hRdef
  have hN := N_ne_zero (P := P) hN1
  have hΓ' : 0 ≤ (Protocol.Readout.stageSetup pd n).inp.Gam := by
    have h := Skeleton.ReadoutDict.readout_Gam_succ W P N1 k n
    rw [← hSdef] at h
    rw [hpd] at *
    exact le_of_lt (h ▸ hΓ)
  have hΛ' : 0 ≤ (Protocol.Readout.stageSetup pd n).inp.Lam := by
    have h := Skeleton.ReadoutDict.readout_Lam_succ W P N1 k n
    have hLam : SkeletonReadout.Lam P N1 k (n + 1) = logGain P N1 k (n + 1) := by
      change (if n + 1 ≤ 1 then P.Lambda1 else logGain P N1 k (n + 1)) = _
      rw [ite_eq_right (by omega)]
    rw [hpd]
    change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam
    rw [← h, hLam]
    exact hL.le
  have hbl : 0 ≤ (Protocol.Readout.stageSetup pd n).inp.blendLen /
      (Protocol.Readout.stageSetup pd n).inp.Gam := by
    have h := Skeleton.ReadoutDict.inputs_blendLen W P N1 k n
    rw [hpd]
    rw [show (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.blendLen = 1
      from h]
    rw [hpd] at hΓ'
    exact div_nonneg zero_le_one hΓ'
  have hl : S.lam (n + 1) ∈ Icc 0 (Protocol.Readout.stageSetup pd n).inp.lamMax := by
    have h := Skeleton.ReadoutDict.readout_lamMax_succ W P N1 k n
    rw [← hSdef] at h
    rw [hpd]
    change S.lam (n + 1) ∈ Icc 0
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).lamMax
    rw [← h]
    exact hlam
  have hsol := Skeleton.StageAux.FamilyWindow.solvesOn_family_protocolData W hP N1 k n hN
    (hpd ▸ hΓ') (hpd ▸ hΛ') (hpd ▸ hbl) (hpd ▸ hND) (hpd ▸ hl)
  have htIn : S.tIn (n + 1) = Protocol.Readout.tIn pd n := by rfl
  have htB : S.tB (n + 1) = Protocol.Readout.tB pd n := by rfl
  have hcz := fun (j : Fin (n + 1)) ↦
    Skeleton.StageAux.ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k (S.lam (n + 1)) hsol j
  have hcΘ := fun (j : Fin (n + 1)) ↦
    (Skeleton.StageAux.ReadoutAlong.familyReadout_continuousOn_Omega W P N1 k (S.lam (n + 1))
      hsol j).2
  have hI : Icc (S.tIn (n + 1)) (S.tB (n + 1)) =
      Icc (Protocol.Readout.tIn pd n) (Protocol.Readout.tB pd n) := by rw [htIn, htB]
  refine ⟨fun i hi hin ↦ ?_, ?_⟩
  · have hz : ContinuousOn (S.zeta i) (Icc (S.tIn (n + 1)) (S.tB (n + 1))) := by
      have h := (hcz ⟨i - 1, by omega⟩).1
      have hi' : (i - 1) + 1 = i := by omega
      simp only [hi'] at h
      rw [hI]
      refine (hpd ▸ h).congr fun t ht ↦ ?_
      rw [← hI] at ht
      exact ((hfal t ht).2 i hi hin).2.2.1.symm
    have hΘ : ContinuousOn (S.Theta i) (Icc (S.tIn (n + 1)) (S.tB (n + 1))) := by
      have h := hcΘ ⟨i - 1, by omega⟩
      have hi' : (i - 1) + 1 = i := by omega
      simp only [hi'] at h
      rw [hI]
      refine (hpd ▸ h).congr fun t ht ↦ ?_
      rw [← hI] at ht
      exact ((hfal t ht).2 i hi hin).2.2.2.2.1.symm
    refine ⟨hz, hΘ, ?_⟩
    have hunit : ContinuousOn (fun t ↦ (Mat2.unitVec (S.zeta i t)) 0)
        (Icc (S.tIn (n + 1)) (S.tB (n + 1))) := by
      have h1 : ContinuousOn (fun t ↦ (1 / ‖S.zeta i t‖) • S.zeta i t)
          (Icc (S.tIn (n + 1)) (S.tB (n + 1))) :=
        ((continuousOn_const.div hz.norm fun t ht ↦ (hlen i hi hin t ht).ne')).smul hz
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous.comp_continuousOn h1
    change ContinuousOn (fun t ↦ Real.arcsin ((Mat2.unitVec (S.zeta i t)) 0)) _
    exact Real.continuous_arcsin.comp_continuousOn hunit
  · have h := (hcz ⟨0, by omega⟩).2.2
    rw [hI]
    refine (hpd ▸ h).congr fun t ht ↦ ?_
    rw [← hI] at ht
    exact (hfal t ht).1.symm

/-- For `n ≥ 1` the blend of stage `n + 1` lasts `1/Γ` and its steer lasts `(1 + 1/L)/Γ`. -/
private theorem windows (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (Protocol.readout W P N1 k).tOne (n + 1) - (Protocol.readout W P N1 k).tA (n + 1) =
        ((Protocol.readout W P N1 k).Gam P N1 k (n + 1))⁻¹ ∧
      (Protocol.readout W P N1 k).tB (n + 1) - (Protocol.readout W P N1 k).tOne (n + 1) =
        (1 + (logGain P N1 k (n + 1))⁻¹) * ((Protocol.readout W P N1 k).Gam P N1 k (n + 1))⁻¹ := by
  have hA := Skeleton.StageAux.ReadoutNumbering.readout_tA W P N1 k (m := n + 1) (by omega)
  have hO := Skeleton.StageAux.ReadoutNumbering.readout_tOne W P N1 k (m := n + 1) (by omega)
  have hB := Skeleton.StageAux.ReadoutNumbering.readout_tB W P N1 k (m := n + 1) (by omega)
  have hG := Skeleton.ReadoutDict.readout_Gam_succ W P N1 k n
  have hbl := Skeleton.ReadoutDict.inputs_blendLen W P N1 k n
  have hsl := Skeleton.ReadoutDict.inputs_steerLen W P N1 k n
  have hLam := Skeleton.ReadoutDict.readout_Lam_succ W P N1 k n
  have hLam' : SkeletonReadout.Lam P N1 k (n + 1) = logGain P N1 k (n + 1) := by
    change (if n + 1 ≤ 1 then P.Lambda1 else logGain P N1 k (n + 1)) = _
    rw [ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel] at hA hO hB
  obtain ⟨-, e1, e2, e3, -⟩ :=
    Skeleton.StageAux.Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n
  rw [hA, hO, hB, hG, e1, e2, e3]
  constructor
  · change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta _ _ +
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.blendLen /
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam -
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta _ _ =
      ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam)⁻¹
    rw [show (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.blendLen = 1
      from hbl]
    change _ = ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam)⁻¹
    ring
  · change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1 _ _ +
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.steerLen /
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam -
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1 _ _ =
      (1 + (logGain P N1 k (n + 1))⁻¹) *
        ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam)⁻¹
    rw [show (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.steerLen =
      1 + 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam from hsl,
      ← hLam, hLam']
    change _ = (1 + (logGain P N1 k (n + 1))⁻¹) *
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam)⁻¹
    ring

/-- Pointwise bound on the tail integrand. If `|ζ_j| ∈ [ζlo, ζhi]` with `ζlo > 0`,
`0 < 𝒢_j ≤ (1 + g) σ_{j-1} Γ_j`, `ζ_{j,0} = |ζ_j| sin φ_j` and `|φ_j| ≤ Φ`, then
`0 ≤ |â_j| + |b̂_j| ≤ ((1 + g) sin s_j / ζlo + ζhi Φ) σ_{j-1}`. -/
private theorem pointwise {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {j : ℕ} {t g zlo zhi Φ : ℝ} (hσ : 0 < S.sigma (j - 1)) (hzlo : 0 < zlo)
    (hz1 : zlo ≤ ‖S.zeta j t‖) (hz2 : ‖S.zeta j t‖ ≤ zhi) (hG0 : 0 < S.calG P N1 k j t)
    (hG1 : S.calG P N1 k j t ≤ (1 + g) * S.sigma (j - 1) * S.Gam P N1 k j)
    (hpolar : (S.zeta j t) 0 = ‖S.zeta j t‖ * Real.sin (S.phi j t)) (hφ : |S.phi j t| ≤ Φ) :
    0 ≤ |S.ahat P N1 k j t| + |S.bhat j t| ∧
      |S.ahat P N1 k j t| + |S.bhat j t| ≤
        ((1 + g) * Real.sin (S.sTilt P N1 k j) / zlo + zhi * Φ) * S.sigma (j - 1) := by
  refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  have hΓ : S.Gam P N1 k j = S.sigma (j - 1) * Real.sin (S.sTilt P N1 k j) := rfl
  have hzpos : 0 < ‖S.zeta j t‖ := hzlo.trans_le hz1
  have ha : |S.ahat P N1 k j t| ≤ (1 + g) * S.Gam P N1 k j / zlo := by
    change |S.calG P N1 k j t / (‖S.zeta j t‖ * S.sigma (j - 1))| ≤ _
    rw [abs_of_nonneg (div_nonneg hG0.le (mul_pos hzpos hσ).le)]
    exact ahat_le hG0 hG1 hz1 hzlo hσ
  have hb : |S.bhat j t| ≤ S.sigma (j - 1) * zhi * Φ := by
    change |S.sigma (j - 1) * (S.zeta j t) 0| ≤ _
    exact bhat_le hσ.le hpolar (norm_nonneg _) hz2 hφ
  rw [hΓ] at ha
  have : (1 + g) * (S.sigma (j - 1) * Real.sin (S.sTilt P N1 k j)) / zlo + S.sigma (j - 1) * zhi * Φ
      = ((1 + g) * Real.sin (S.sTilt P N1 k j) / zlo + zhi * Φ) * S.sigma (j - 1) := by ring
  linarith

/-- The letter arithmetic of the clause for the layer below. The blend contribution over `1/Γ` and
the steer contribution over `(1 + 1/L)/Γ`, with `L σ' ≤ 2Γ` and `L ≥ 2`, add up to at most
`K (s'/L + s)` once `K` dominates `2 (5A + ζhi (kB/2 + 3 (c + 1)(1 + kφ/2)))`. -/
private theorem b_algebra {A zhi kB kφ c εs s s' L σp Γ K : ℝ}
    (hA : 0 ≤ A) (hzhi : 0 ≤ zhi) (hkB : 0 ≤ kB) (hkφ : 0 ≤ kφ) (hc : 0 ≤ c)
    (hεh : εs ≤ 1 / 2) (hs : 0 ≤ s) (hs' : 0 ≤ s') (hL : 2 ≤ L) (hσp : 0 < σp) (hΓ : 0 < Γ)
    (hΓlo : L * σp ≤ 2 * Γ)
    (hK : 2 * (5 * A + zhi * (kB / 2 + 3 * (c + 1) * (1 + kφ / 2))) ≤ K) :
    (A * s' + zhi * (kB * εs * s)) * σp * Γ⁻¹ +
        (A * s' + zhi * ((c * (1 + kφ * εs) + 1 + kφ * εs) * (L * s))) * σp *
          ((1 + L⁻¹) * Γ⁻¹) ≤
      K * (s' / L + s) := by
  have hLpos : 0 < L := by linarith
  have hu : σp * Γ⁻¹ ≤ 2 / L := by
    have hσ : σp ≤ 2 * Γ / L := by
      rw [le_div_iff₀ hLpos]
      linarith
    calc σp * Γ⁻¹ ≤ (2 * Γ / L) * Γ⁻¹ := mul_le_mul_of_nonneg_right hσ (inv_nonneg.2 hΓ.le)
      _ = 2 / L := by field_simp
  have hLinv : L⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL
  have h1 : A * s' * σp * Γ⁻¹ + A * s' * σp * ((1 + L⁻¹) * Γ⁻¹) ≤ 5 * A * (s' / L) := by
    have : A * s' * σp * Γ⁻¹ + A * s' * σp * ((1 + L⁻¹) * Γ⁻¹)
        = A * s' * (2 + L⁻¹) * (σp * Γ⁻¹) := by ring
    rw [this]
    calc A * s' * (2 + L⁻¹) * (σp * Γ⁻¹) ≤ A * s' * (5 / 2) * (2 / L) := by
          apply mul_le_mul _ hu (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 5 * A * (s' / L) := by ring
  have h2 : zhi * (kB * εs * s) * σp * Γ⁻¹ ≤ zhi * (kB / 2) * s := by
    have : zhi * (kB * εs * s) * σp * Γ⁻¹ = zhi * kB * s * (εs * (σp * Γ⁻¹)) := by ring
    rw [this]
    have hε2 : εs * (σp * Γ⁻¹) ≤ 1 / 2 := by
      calc εs * (σp * Γ⁻¹) ≤ (1 / 2) * (2 / L) :=
            mul_le_mul hεh hu (by positivity) (by norm_num)
        _ = L⁻¹ := by rw [inv_eq_one_div]; ring
        _ ≤ 1 / 2 := hLinv
    calc zhi * kB * s * (εs * (σp * Γ⁻¹)) ≤ zhi * kB * s * (1 / 2) :=
          mul_le_mul_of_nonneg_left hε2 (by positivity)
      _ = zhi * (kB / 2) * s := by ring
  have h3 : zhi * ((c * (1 + kφ * εs) + 1 + kφ * εs) * (L * s)) * σp * ((1 + L⁻¹) * Γ⁻¹) ≤
      zhi * (3 * (c + 1) * (1 + kφ / 2)) * s := by
    have : zhi * ((c * (1 + kφ * εs) + 1 + kφ * εs) * (L * s)) * σp * ((1 + L⁻¹) * Γ⁻¹)
        = zhi * s * ((c + 1) * (1 + kφ * εs)) * ((1 + L⁻¹) * (L * (σp * Γ⁻¹))) := by ring
    rw [this]
    have hf1 : (c + 1) * (1 + kφ * εs) ≤ (c + 1) * (1 + kφ / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have hf2 : (1 + L⁻¹) * (L * (σp * Γ⁻¹)) ≤ 3 := by
      have : L * (σp * Γ⁻¹) ≤ 2 := by
        calc L * (σp * Γ⁻¹) ≤ L * (2 / L) := mul_le_mul_of_nonneg_left hu hLpos.le
          _ = 2 := by field_simp
      calc (1 + L⁻¹) * (L * (σp * Γ⁻¹)) ≤ (3 / 2) * 2 :=
            mul_le_mul (by linarith) this (by positivity) (by positivity)
        _ = 3 := by norm_num
    calc zhi * s * ((c + 1) * (1 + kφ * εs)) * ((1 + L⁻¹) * (L * (σp * Γ⁻¹)))
        ≤ zhi * s * ((c + 1) * (1 + kφ / 2)) * 3 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by positivity)) hf2 (by positivity)
          positivity
      _ = zhi * (3 * (c + 1) * (1 + kφ / 2)) * s := by ring
  have hsplit : (A * s' + zhi * (kB * εs * s)) * σp * Γ⁻¹ +
        (A * s' + zhi * ((c * (1 + kφ * εs) + 1 + kφ * εs) * (L * s))) * σp *
          ((1 + L⁻¹) * Γ⁻¹)
      = (A * s' * σp * Γ⁻¹ + A * s' * σp * ((1 + L⁻¹) * Γ⁻¹)) +
        zhi * (kB * εs * s) * σp * Γ⁻¹ +
        zhi * ((c * (1 + kφ * εs) + 1 + kφ * εs) * (L * s)) * σp * ((1 + L⁻¹) * Γ⁻¹) := by linarith
  rw [hsplit]
  have hZ : 0 ≤ zhi * (kB / 2 + 3 * (c + 1) * (1 + kφ / 2)) := by positivity
  have hK1 : 5 * A ≤ K := by linarith
  have hK2 : zhi * (kB / 2) + zhi * (3 * (c + 1) * (1 + kφ / 2)) ≤ K := by linarith
  have hsL : 0 ≤ s' / L := by positivity
  calc _ ≤ 5 * A * (s' / L) + zhi * (kB / 2) * s + zhi * (3 * (c + 1) * (1 + kφ / 2)) * s := by
        linarith
    _ = 5 * A * (s' / L) + (zhi * (kB / 2) + zhi * (3 * (c + 1) * (1 + kφ / 2))) * s := by ring
    _ ≤ K * (s' / L) + K * s :=
        add_le_add (mul_le_mul_of_nonneg_right hK1 hsL) (mul_le_mul_of_nonneg_right hK2 hs)
    _ = K * (s' / L + s) := by ring

/-- The first covector component of a layer is `‖ζ‖ sin φ` when a family readout agrees with `S`
in `ζ` and `φ` and the second component is positive. -/
private theorem polar_of_family {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m i : ℕ} {lam t : ℝ}
    (hz : (Protocol.familyReadout W P N1 k m lam).zeta i t = S.zeta i t)
    (hφ : (Protocol.familyReadout W P N1 k m lam).phi i t = S.phi i t) (h2 : 0 < (S.zeta i t) 1) :
    (S.zeta i t) 0 = ‖S.zeta i t‖ * Real.sin (S.phi i t) := by
  have h2' : 0 < ((Protocol.familyReadout W P N1 k m lam).zeta i t) 1 := by rw [hz]; exact h2
  have hchart := Skeleton.StageAux.ReadoutAlong.familyReadout_zeta_chart W P N1 k m lam i t h2'
  rw [hz, hφ] at hchart
  have := congrArg (fun v : R2 ↦ v 0) hchart
  simp only [PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord _).1] at this
  exact this

/-- A function continuous on `[a, b]` is interval integrable on every `[c, d] ⊆ [a, b]`. -/
private theorem intervalIntegrable_of_Icc {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable f volume c d :=
  ((hf.mono (Icc_subset_Icc hac hdb)).mono (by rw [uIcc_of_le hcd])).intervalIntegrable

/-- `(1 + k ε) sin s / z ≤ (1 + k / 2) / z * s` for `0 ≤ k`, `0 ≤ ε ≤ 1 / 2`, `0 ≤ s`, `0 < z`. -/
private theorem sin_arith {k ε s z : ℝ} (hk : 0 ≤ k) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hs : 0 ≤ s)
    (hz : 0 < z) : (1 + k * ε) * Real.sin s / z ≤ (1 + k / 2) / z * s := by
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hz]
  have h1 : Real.sin s ≤ s := Real.sin_le hs
  have h3 : k * ε ≤ k * (1 / 2) := mul_le_mul_of_nonneg_left hε hk
  calc (1 + k * ε) * Real.sin s
      ≤ (1 + k * ε) * s := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (1 + k / 2) * s := mul_le_mul_of_nonneg_right (by linarith) hs

/-- A stage length bound `x ≤ (1 + k ε)(1 + 2 / L + L⁻²)` gives `x ≤ 4 + 2 k` for `0 ≤ k`,
`ε ≤ 1 / 2` and `2 ≤ L`. -/
private theorem len_arith {x k ε L : ℝ} (hk : 0 ≤ k) (hε : ε ≤ 1 / 2) (hL2 : 2 ≤ L)
    (h : x ≤ (1 + k * ε) * (1 + 2 / L + (L ^ 2)⁻¹)) : x ≤ 4 + 2 * k := by
  have hLpos : 0 < L := by linarith
  have hL1 : 2 / L ≤ 1 := by rw [div_le_one hLpos]; exact hL2
  have hL1' : (L ^ 2)⁻¹ ≤ 1 := by
    rw [inv_eq_one_div, div_le_one (by positivity)]
    have := mul_le_mul hL2 hL2 (by norm_num) hLpos.le
    linarith only [this]
  have h4 : 1 + 2 / L + (L ^ 2)⁻¹ ≤ 4 := by linarith only [hL1, hL1']
  have h5 : 1 + k * ε ≤ 1 + k / 2 := by
    have := mul_le_mul_of_nonneg_left hε hk
    linarith only [this]
  calc x ≤ (1 + k * ε) * (1 + 2 / L + (L ^ 2)⁻¹) := h
    _ ≤ (1 + k / 2) * 4 := mul_le_mul h5 h4 (by positivity) (by positivity)
    _ = 4 + 2 * k := by ring

/-- The tail domination `2 (X + Y + T (A + B)) ≤ K` with nonnegative parts gives `T A ≤ K`,
`T B ≤ K` and `2 (X + Y) ≤ K`. -/
private theorem tail_consts {X Y T A B K : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hdom : 2 * (X + Y + T * (A + B)) ≤ K) :
    T * A ≤ K ∧ T * B ≤ K ∧ 2 * (X + Y) ≤ K := by
  have hTA := mul_nonneg hT hA
  have hTB := mul_nonneg hT hB
  have e : T * (A + B) = T * A + T * B := by ring
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hdom, hTA, hTB, hX, hY, e]

/-- At a stage `n + 1 ≥ 2` with tilt in `(0, εs]` and `εs ≤ 1 / 2`, `L σ_{n-1} ≤ 2 Γ_{n+1}`. -/
private theorem gam_lower {P : DesignParams} {N1 εs : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {n : ℕ} (hn : 1 ≤ n) (hσn : 0 < S.sigma n) (hs_pos : 0 < S.sTilt P N1 k (n + 1))
    (hs_le : S.sTilt P N1 k (n + 1) ≤ εs) (hεhalf : εs ≤ 1 / 2) :
    logGain P N1 k (n + 1) * S.sigma (n - 1) ≤ 2 * S.Gam P N1 k (n + 1) := by
  have hn1 : n + 1 - 1 = n := by omega
  have hΓdef : S.Gam P N1 k (n + 1) = S.sigma (n + 1 - 1) * Real.sin (S.sTilt P N1 k (n + 1)) :=
    rfl
  have hsdef : S.sTilt P N1 k (n + 1) =
      logGain P N1 k (n + 1) * S.sigma (n + 1 - 2) / S.sigma (n + 1 - 1) := by
    change (if n + 1 ≤ 1 then P.sStar else
      logGain P N1 k (n + 1) * S.sigma (n + 1 - 2) / S.sigma (n + 1 - 1)) = _
    rw [ite_eq_right (by omega)]
  have hn2 : n + 1 - 2 = n - 1 := by omega
  rw [hn1] at hΓdef hsdef
  rw [hn2] at hsdef
  rw [hΓdef]
  have hss : S.sTilt P N1 k (n + 1) * S.sigma n = logGain P N1 k (n + 1) * S.sigma (n - 1) := by
    rw [hsdef]; field_simp
  have hhalf := ODE.half_le_sin hs_pos.le ((hs_le.trans hεhalf).trans (by norm_num))
  have := mul_le_mul_of_nonneg_left hhalf hσn.le
  linarith only [this, hss]

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in

/-- Step H (vii) at a stage `m ≥ 2` of the protocol of record, from the standing hypotheses, the
schedule facts, no default, (H), the closure, the landing root and Steps H (ii), (iv) and (vi). -/
private theorem core {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P)
    (hP : P.Admissible) (hεs : 0 < εs) (hSm : SmallEnough W L P ε εs)
    (hSF : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) {m : ℕ} (hm : 2 ≤ m)
    (hND : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m)
    (hcl : Closure W L P ε εs N1 k m) (hroot : Root W L P εs N1 k m)
    (hii : HoldOlderLayers W L P ε εs N1 k (Protocol.readout W P N1 k) m)
    (hiv : HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) m)
    (hvi : HoldLengths W L P ε εs N1 k (Protocol.readout W P N1 k) m) :
    HoldTails L P N1 k (Protocol.readout W P N1 k) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  set S : SkeletonReadout := Protocol.readout W P N1 k
  have hzlo : 0 < W.zetaLo := hW.zetaLo_pos
  have hz2lo : 0 < W.zeta2Lo := hW.zeta2Lo_pos
  have hzhi : 0 ≤ W.zetaHi := by linarith [hW.zetaHi_gt]
  have hCvth : 0 ≤ W.Cvth := by linarith [hW.Cvth_gt]
  have hkCG : 0 ≤ L.kCalGsharp := hL.kCalGsharp_pos.le
  have hkSL : 0 ≤ L.kStageLen := hL.kStageLen_pos.le
  have hkBP : 0 ≤ L.kBlendPrev := hL.kBlendPrev_pos.le
  have hkPS : 0 ≤ L.kPhiSteer := hL.kPhiSteer_pos.le
  have hcH : 0 ≤ P.cLam * P.H2 := mul_nonneg hP.cLam_pos.le (zero_le_one.trans hP.one_le_H2)
  have hεhalf : εs ≤ 1 / 2 := hSm.epss_le_half
  obtain ⟨hzwlo, hzwhi⟩ := hSm.zetaLen_window
  have hcw := hSm.chart_window
  have hdom := hDom.kTail_dom2
  have hclk : SchedClockLaw W P N1 S.sigma (n + 1 - 1) :=
    Skeleton.StageAux.OldStrainErrorsCore.clockLaw _ _ _ _ _ _ _ _ _ hH
  have hS3 := ScheduleFacts.S3 hSF hclk
  have hS5 := ScheduleFacts.S5 hSF hclk
  have hS8 := ScheduleFacts.S8 hSF hclk
  have hN1 : 0 < N1 := SchedS8.N_pos hS8 (j := 1) (by omega)
  have hLpos : 0 < logGain P N1 k (n + 1) := SchedS5.L_pos hS5 (by omega) le_rfl
  have hLε : 1 ≤ εs * logGain P N1 k (n + 1) := SchedS5.one_le_eps_L hS5 (by omega) le_rfl
  have hL2 : 2 ≤ logGain P N1 k (n + 1) := by
    have := mul_le_mul_of_nonneg_right hεhalf hLpos.le
    linarith only [this, hLε]
  have hs_nonneg : ∀ j, 1 ≤ j → j ≤ n + 1 → 0 ≤ S.sTilt P N1 k j := by
    intro j hj hjm
    rcases Nat.lt_or_ge j 2 with h | h
    · have hj1 : j = 1 := by omega
      subst hj1
      have h1 : S.sTilt P N1 k 1 = P.sStar := by simp [SkeletonReadout.sTilt, stageTilt]
      rw [h1]
      exact hP.sStar_pos.le
    · exact (SchedS3.s_pos hS3 h hjm).le
  have hs_pos : 0 < S.sTilt P N1 k (n + 1) := SchedS3.s_pos hS3 (j := n + 1) (by omega) le_rfl
  have hs_le : S.sTilt P N1 k (n + 1) ≤ εs := SchedS3.s_le hS3 (j := n + 1) (by omega) le_rfl
  have hvarpi : S.varpi P N1 k (n + 1) = logGain P N1 k (n + 1) * S.sTilt P N1 k (n + 1) :=
    SchedS3.varpi_eq hS3 (j := n + 1) (by omega) le_rfl
  have hσ : ∀ j, j < n + 1 → 0 < S.sigma j := hH.1.sigma_pos
  obtain ⟨htA, htO, htB', -, hΓ, -, hstage⟩ := hiv
  have hstretch : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → ∀ t ∈ S.Wwin (n + 1),
      1 - L.kZetaLen * εs ≤ ‖S.zeta j t‖ ∧ ‖S.zeta j t‖ ≤ 3 / 2 + L.kZetaLen * εs := by
    first
      | exact fun j hj hjm t ht ↦ (hvi.2.1 j hj hjm t ht).1
      | exact fun j hj hjm t ht ↦ (hvi.2 j hj hjm t ht).1
  have hchart : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → ∀ t ∈ S.Wwin (n + 1),
      1 - L.kZeta2 * εs ≤ (S.zeta j t) 1 := by
    first
      | exact fun j hj hjm t ht ↦ (hvi.2.1 j hj hjm t ht).2.2.1.1
      | exact fun j hj hjm t ht ↦ (hvi.2.1 j hj hjm t ht).2.1.1
      | exact fun j hj hjm t ht ↦ (hvi.2 j hj hjm t ht).2.2.1.1
      | exact fun j hj hjm t ht ↦ (hvi.2 j hj hjm t ht).2.1.1
  have hsharp : ∀ q : ℕ, 1 ≤ q → q ≤ n + 1 → ∀ t ∈ S.Wwin (n + 1),
      0 < S.calG P N1 k q t ∧
        S.calG P N1 k q t ≤ (1 + L.kCalGsharp * εs) * S.sigma (q - 1) * S.Gam P N1 k q := by
    first
      | exact fun q hq hqm t ht ↦
          ⟨(hvi.2.2 q hq hqm t ht).1, by rw [mul_assoc]; exact (hvi.2.2 q hq hqm t ht).2.1⟩
      | exact fun q hq hqm t ht ↦
          ⟨(hvi.2.2.2 q hq hqm t ht).1, by rw [mul_assoc]; exact (hvi.2.2.2 q hq hqm t ht).2.1⟩
  have hfam := hroot.2.2.2.2.2.2
  have hlam := hroot.2.2.2.2.1.1
  have hfal : ∀ t ∈ Icc (S.tIn (n + 1)) (S.tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) (S.lam (n + 1))).psi t = S.psi t ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
          (Protocol.familyReadout W P N1 k (n + 1) (S.lam (n + 1))).M j t = S.M j t ∧
            (Protocol.familyReadout W P N1 k (n + 1) (S.lam (n + 1))).Minv j t = S.Minv j t ∧
            (Protocol.familyReadout W P N1 k (n + 1) (S.lam (n + 1))).zeta j t = S.zeta j t ∧
            (Protocol.familyReadout W P N1 k (n + 1) (S.lam (n + 1))).phi j t = S.phi j t ∧
            (Protocol.familyReadout W P N1 k (n + 1) (S.lam (n + 1))).Theta j t = S.Theta j t ∧
            (Protocol.familyReadout W P N1 k (n + 1) (S.lam (n + 1))).Omega j t = S.Omega j t := by
    first
      | exact fun t ht ↦ ⟨(hfam.2 t ht).1, (hfam.2 t ht).2⟩
      | exact fun t ht ↦ ⟨(hfam t ht).1, (hfam t ht).2.2⟩
  have hlen : ∀ i, 1 ≤ i → i ≤ n + 1 → ∀ t ∈ S.Wwin (n + 1), 0 < ‖S.zeta i t‖ :=
    fun i hi hin t ht ↦ hzlo.trans_le (hzwlo.trans ((hstretch i hi hin t ht).1))
  have hpolar : ∀ i, 1 ≤ i → i ≤ n + 1 → ∀ t ∈ S.Wwin (n + 1),
      (S.zeta i t) 0 = ‖S.zeta i t‖ * Real.sin (S.phi i t) := by
    intro i hi hin t ht
    obtain ⟨-, -, hz, hφ, -⟩ := (hfal t ht).2 i hi hin
    exact polar_of_family hz hφ (hz2lo.trans_le (hcw.le.trans (hchart i hi hin t ht)))
  obtain ⟨hreg, hψ⟩ := regular hP hn hND hN1 hΓ hLpos hlam hfal hlen
  have htIB : S.tIn (n + 1) ≤ S.tB (n + 1) := by linarith
  have hcont : ∀ j, 1 ≤ j → j ≤ n →
      ContinuousOn (fun t ↦ |S.ahat P N1 k j t| + |S.bhat j t|)
        (Icc (S.tIn (n + 1)) (S.tB (n + 1))) := by
    intro j hj hjn
    exact integrand_continuousOn hP hj
      (fun i hi hij ↦ (hreg i hi (by omega)).1) (fun i hi hij ↦ (hreg i hi (by omega)).2.1) hψ
      (fun i hi hij ↦ (hreg i hi (by omega)).2.2)
      (fun t ht ↦ norm_pos_iff.1 (hlen j hj (by omega) t ht)) (hσ (j - 1) (by omega)).ne'
  refine assemble hm hH (hσ (n + 1 - 2) (by omega)) fun j hj hjm ↦ ?_
  have hjn : j ≤ n := by omega
  have hint := intervalIntegrable_of_Icc (hcont j hj hjn) le_rfl htIB le_rfl
  have hpt : ∀ t ∈ S.Wwin (n + 1), ∀ Φ : ℝ, |S.phi j t| ≤ Φ →
      0 ≤ |S.ahat P N1 k j t| + |S.bhat j t| ∧
        |S.ahat P N1 k j t| + |S.bhat j t| ≤
          ((1 + L.kCalGsharp * εs) * Real.sin (S.sTilt P N1 k j) / W.zetaLo + W.zetaHi * Φ) *
            S.sigma (j - 1) := by
    intro t ht Φ hΦ
    obtain ⟨hz1, hz2⟩ := hstretch j hj (by omega) t ht
    obtain ⟨hG0, hG1⟩ := hsharp j hj (by omega) t ht
    exact pointwise (hσ (j - 1) (by omega)) hzlo (hzwlo.trans hz1)
      (hz2.trans hzwhi) hG0 hG1 (hpolar j hj (by omega) t ht) hΦ
  have hsin := sin_arith hkCG hεs.le hεhalf (hs_nonneg j hj (by omega)) hzlo
  have hAnn : 0 ≤ (1 + L.kCalGsharp / 2) / W.zetaLo := by positivity
  have hBnn : 0 ≤ 3 * W.zetaHi * W.Cvth := by positivity
  have hXnn : 0 ≤ 5 * (1 + L.kCalGsharp / 2) / W.zetaLo := by positivity
  have hYnn : 0 ≤ W.zetaHi *
      (L.kBlendPrev / 2 + 3 * (P.cLam * P.H2 + 1) * (1 + L.kPhiSteer / 2)) := by
    positivity
  have hTnn : 0 ≤ 4 + 2 * L.kStageLen := by positivity
  obtain ⟨hKA, hKB, hdomX⟩ := tail_consts hXnn hYnn hTnn hAnn hBnn hdom
  refine ⟨hint, fun hjm' ↦ ?_, fun hj2 ↦ ?_⟩
  · have hjn' : n = j := by omega
    subst hjn'
    have hsub1 : Icc (S.tA (n + 1)) (S.tOne (n + 1)) ⊆ Icc (S.tIn (n + 1)) (S.tB (n + 1)) :=
      Icc_subset_Icc htA.le htB'.le
    have hsub2 : Icc (S.tOne (n + 1)) (S.tB (n + 1)) ⊆ Icc (S.tIn (n + 1)) (S.tB (n + 1)) :=
      Icc_subset_Icc (htA.le.trans htO.le) le_rfl
    have hi1 := intervalIntegrable_of_Icc (hcont n hj le_rfl) htA.le htO.le htB'.le
    have hi2 := intervalIntegrable_of_Icc (hcont n hj le_rfl) (htA.le.trans htO.le) htB'.le le_rfl
    obtain ⟨-, hblend, hsteer⟩ := hcl (S.lam (n + 1)) hlam
    have hn1 : n + 1 - 1 = n := by omega
    have hφ1 : ∀ t ∈ Icc (S.tA (n + 1)) (S.tOne (n + 1)),
        |S.phi n t| ≤ L.kBlendPrev * εs * S.sTilt P N1 k (n + 1) := by
      intro t ht
      have h := (hblend t ht).1
      rw [hn1, ((hfal t (hsub1 ht)).2 n hj (by omega)).2.2.2.1] at h
      exact h
    have hφ2 : ∀ t ∈ Icc (S.tOne (n + 1)) (S.tB (n + 1)),
        |S.phi n t| ≤ (P.cLam * P.H2 * (1 + L.kPhiSteer * εs) + 1 + L.kPhiSteer * εs) *
          (logGain P N1 k (n + 1) * S.sTilt P N1 k (n + 1)) := by
      intro t ht
      have h := (hsteer t ht).2.2.2.1
      rw [hn1, ((hfal t (hsub2 ht)).2 n hj (by omega)).2.2.2.1, hvarpi] at h
      exact h
    have hf1 : ∀ t ∈ Icc (S.tA (n + 1)) (S.tOne (n + 1)),
        0 ≤ |S.ahat P N1 k n t| + |S.bhat n t| ∧ |S.ahat P N1 k n t| + |S.bhat n t| ≤
          ((1 + L.kCalGsharp / 2) / W.zetaLo * S.sTilt P N1 k n +
            W.zetaHi * (L.kBlendPrev * εs * S.sTilt P N1 k (n + 1))) * S.sigma (n - 1) := by
      intro t ht
      obtain ⟨h0, h1⟩ := hpt t (hsub1 ht) _ (hφ1 t ht)
      refine ⟨h0, h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hsin])
          (hσ _ (by omega)).le)⟩
    have hf2 : ∀ t ∈ Icc (S.tOne (n + 1)) (S.tB (n + 1)),
        0 ≤ |S.ahat P N1 k n t| + |S.bhat n t| ∧ |S.ahat P N1 k n t| + |S.bhat n t| ≤
          ((1 + L.kCalGsharp / 2) / W.zetaLo * S.sTilt P N1 k n +
            W.zetaHi * ((P.cLam * P.H2 * (1 + L.kPhiSteer * εs) + 1 + L.kPhiSteer * εs) *
              (logGain P N1 k (n + 1) * S.sTilt P N1 k (n + 1)))) * S.sigma (n - 1) := by
      intro t ht
      obtain ⟨h0, h1⟩ := hpt t (hsub2 ht) _ (hφ2 t ht)
      refine ⟨h0, h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hsin])
          (hσ _ (by omega)).le)⟩
    have hsplit := clause_b_split htO.le htB'.le hi1 hi2 hf1 hf2
    obtain ⟨hw1, hw2⟩ := windows W P N1 k hn
    rw [hw1, hw2] at hsplit
    refine ⟨hi1.trans hi2, hsplit.trans ?_⟩
    have hσp := hσ (n - 1) (by omega)
    have hΓlo := gam_lower hj (hσ n (by omega)) hs_pos hs_le hεhalf
    have hdomb : 2 * (5 * ((1 + L.kCalGsharp / 2) / W.zetaLo) +
        W.zetaHi * (L.kBlendPrev / 2 + 3 * (P.cLam * P.H2 + 1) * (1 + L.kPhiSteer / 2))) ≤
        L.kTail := Eq.trans_le (by ring) hdomX
    exact b_algebra hAnn hzhi hkBP hkPS hcH hεhalf
      (hs_nonneg (n + 1) (by omega) le_rfl) (hs_nonneg n hj (by omega)) hL2 hσp hΓ hΓlo hdomb
  · have hφ : ∀ t ∈ S.Wwin (n + 1), |S.phi j t| ≤ 3 * W.Cvth * S.sTilt P N1 k (j + 1) :=
      fun t ht ↦ ((hii.1 j hj (by omega)).1 t ht).2
    have hσ2 := hσ (n + 1 - 2) (by omega)
    have hlen' : (S.tB (n + 1) - S.tIn (n + 1)) * S.sigma (n + 1 - 2) ≤ 4 + 2 * L.kStageLen :=
      len_arith hkSL hεhalf hL2 ((le_div_iff₀ hσ2).1 hstage.1)
    refine clause_c htIB (fun t ht ↦ ?_) hσ2.le hlen' hAnn hBnn
      (hs_nonneg j hj (by omega)) (hs_nonneg (j + 1) (by omega) (by omega))
      (hσ (j - 1) (by omega)).le hKA hKB
    obtain ⟨h0, h1⟩ := hpt t ht _ (hφ t ht)
    refine ⟨h0, h1.trans (mul_le_mul_of_nonneg_right ?_ (hσ _ (by omega)).le)⟩
    have : W.zetaHi * (3 * W.Cvth * S.sTilt P N1 k (j + 1)) =
        3 * W.zetaHi * W.Cvth * S.sTilt P N1 k (j + 1) := by ring
    linarith only [hsin, this]

end HoldTailsStatement

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
open StageAnalysis.HoldTailsStatement in
/-- Step H (vii) holds at every later stage under the standing hypotheses, (H), the stage index
facts, the family facts, the landing conclusions and Steps H (ii), (iv) and (vi). -/
theorem HoldTailsStatement.proof : HoldTailsStatement := by
  first
    |
      exact fun W L P ε εs N1 k hW hL hDom hP _ _ _ hεs hSm _ hSF m hm hND _ _ hH _ _
          _ _ _ _ _ _ _ _ hcl hroot _ _ _ _ hii hiv hvi ↦
        core hW hL hDom hP hεs hSm hSF hm hND hH hcl hroot hii hiv hvi
    |
      exact fun W L P ε εs N1 k hW hL hDom hP _ _ _ hεs hSm _ hSF m hm hND _ _ hH _ _
          _ _ _ _ _ _ _ hcl hroot _ _ _ _ hii hiv hvi ↦
        core hW hL hDom hP hεs hSm hSF hm hND hH hcl hroot hii hiv hvi
    |
      exact fun W L P ε εs N1 k hW hL hDom hP _ _ _ hεs hSm _ hSF m hm hND hH _
          _ _ _ _ _ _ _ hcl hroot _ _ _ _ hii hiv hvi ↦
        core hW hL hDom hP hεs hSm hSF hm hND hH hcl hroot hii hiv hvi
    |
      exact fun W L P ε εs N1 k hW hL hDom hP _ _ _ hεs hSm _ hSF m hm hND hH _ _
          _ _ _ _ _ _ _ hcl hroot _ _ _ _ hii hiv hvi ↦
        core hW hL hDom hP hεs hSm hSF hm hND hH hcl hroot hii hiv hvi
    |
      exact fun W L P ε εs N1 k hW hL hDom hP _ _ _ hεs hSm _ hSF m hm hND hH _ _
          _ _ _ _ _ _ _ _ _ hcl hroot _ _ _ _ hii hiv hvi ↦
        core hW hL hDom hP hεs hSm hSF hm hND hH hcl hroot hii hiv hvi

end AffineCore.StageAnalysis
end
