/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Framework.ODE.Flow
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Framework.ODE.Propagator
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldTimeline
import AffineCore.Gauge.Framework.Ladder.PiReadout

/-!
# Step H (viii), the mass part

We prove `HoldStrainMassStatement`. On the window of stage `m ≥ 2` the symmetric part of the strain
below every layer `j ≤ m` is at most half the sum of the ramp-weighted vorticities `η_i |Ω_i|`, and
the vorticity of the layer below integrates, times `sin s_m`, to at most `1/2 + kDsym εs` over the
steer and to at most `kDsym εs` over growth and blend.

The strain bound is `sym_bound`: the rotation generator is antisymmetric and
the symmetric part of each shear `u^⊥ ⊗ u` has norm at most `|u|²/2`. The steer mass comes from
`SteerMasses` at the landing root. Before the steer, `Ω_{m-1}` vanishes in growth and is at most
`kBlendPrev εs σ_{m-1}` during the blend, which lasts `1/Γ_m = 1/(σ_{m-1} sin s_m)`.
-/

public section

noncomputable section
open Set MeasureTheory

namespace AffineCore

open BoussinesqBlowup Mat2

namespace StageAnalysis

namespace HoldStrainMassStatement

open Protocol
open Skeleton Skeleton.StageAux

/-- At the landing root, the member of the kick family has the same unit directions `ê_j`, `j ≤ m`,
as the protocol of record at every time of stage `m`. -/
theorem atLam_ehat_eq {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).ehat j t =
      (Protocol.readout W P N1 k).ehat j t := by
  unfold SkeletonReadout.ehat
  rcases Nat.eq_zero_or_pos j with hj | hj
  · rw [ite_eq_left hj, ite_eq_left hj, (h.2 t ht).1]
  · rw [ite_eq_right (Nat.pos_iff_ne_zero.1 hj), ite_eq_right (Nat.pos_iff_ne_zero.1 hj),
      ((h.2 t ht).2 j hj hjm).2.2.2.1]

/-- The rotation generator is antisymmetric, `rotGenᵀ = -rotGen`. -/
private theorem transpose_rotGen : transpose rotGen = -rotGen := by
  unfold transpose
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [show (-rotGen) x = -(rotGen x) from rfl, rotGen_apply, rotGen_apply, inner_neg_left,
    inner_coord, inner_coord]
  obtain ⟨px0, px1⟩ := perp_coord x
  obtain ⟨py0, py1⟩ := perp_coord y
  rw [px0, px1, py0, py1]
  ring

/-- The symmetric part of the shear `u^⊥ ⊗ u` has operator norm at most `|u|²/2`. -/
private theorem norm_symOuter_le (u : R2) :
    ‖(2 : ℝ)⁻¹ • (outer (perp u) u + outer u (perp u))‖ ≤ (1 / 2) * ‖u‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hsq : ‖((2 : ℝ)⁻¹ • (outer (perp u) u + outer u (perp u))) w‖ ^ 2
      = ((1 / 2) * ‖u‖ ^ 2 * ‖w‖) ^ 2 := by
    rw [normSq_coord, mul_pow, mul_pow, normSq_coord u, normSq_coord w]
    have happ : ((2 : ℝ)⁻¹ • (outer (perp u) u + outer u (perp u))) w
        = (2 : ℝ)⁻¹ • (inner ℝ u w • perp u + inner ℝ (perp u) w • u) := by rfl
    have h0 : ((2 : ℝ)⁻¹ • (outer (perp u) u + outer u (perp u))) w 0
        = 2⁻¹ * (inner ℝ u w * perp u 0 + inner ℝ (perp u) w * u 0) := by rfl
    have h1 : ((2 : ℝ)⁻¹ • (outer (perp u) u + outer u (perp u))) w 1
        = 2⁻¹ * (inner ℝ u w * perp u 1 + inner ℝ (perp u) w * u 1) := by rfl
    obtain ⟨p0, p1⟩ := perp_coord u
    rw [h0, h1, inner_coord, inner_coord, p0, p1]
    ring
  have hnn : 0 ≤ (1 / 2) * ‖u‖ ^ 2 * ‖w‖ := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq.le

/-- The symmetric strain below layer `j` is at most half the ramp-weighted vorticity sum:
`‖(D_j + D_jᵀ)/2‖ ≤ (1/2) Σ_{1 ≤ i < j} η_i |Ω_i|` whenever the ramps are nonnegative. The rotation
part `ψ̇ rotGen` drops out because it is antisymmetric. -/
theorem sym_bound (S : SkeletonReadout) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ)
    (j : ℕ) (t : ℝ) (hramp : ∀ i, 1 ≤ i → i < j → 0 ≤ S.ramp P N1 k i t) :
    ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k j t + transpose (S.Dbelow P N1 k j t))‖ ≤
      (1 / 2) * ∑ i ∈ Finset.Ico 1 j, S.ramp P N1 k i t * |S.Omega i t| := by
  have hsym : (2 : ℝ)⁻¹ • (S.Dbelow P N1 k j t + transpose (S.Dbelow P N1 k j t))
      = ∑ i ∈ Finset.Ico 1 j, (S.ramp P N1 k i t * S.Omega i t) •
          ((2 : ℝ)⁻¹ • (outer (perp (S.ehat i t)) (S.ehat i t) +
            outer (S.ehat i t) (perp (S.ehat i t)))) := by
    unfold SkeletonReadout.Dbelow
    rw [transpose_add, transpose_smul,
      transpose_rotGen, transpose_sum]
    simp only [transpose_smul, transpose_outer_swap]
    have hcancel : S.psidot t • rotGen + S.psidot t • -rotGen = 0 := by norm_num
    rw [add_add_add_comm, hcancel, zero_add, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_add, smul_smul, mul_comm ((2 : ℝ)⁻¹)]
  rw [hsym, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hramp i (Finset.mem_Ico.mp hi).1
    (Finset.mem_Ico.mp hi).2)]
  have h := norm_symOuter_le (S.ehat i t)
  rw [Ladders.PiControlAux.ehat_norm, one_pow, mul_one] at h
  calc S.ramp P N1 k i t * |S.Omega i t| *
        ‖(2 : ℝ)⁻¹ • (outer (perp (S.ehat i t)) (S.ehat i t) +
          outer (S.ehat i t) (perp (S.ehat i t)))‖
      ≤ S.ramp P N1 k i t * |S.Omega i t| * (1 / 2) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (hramp i (Finset.mem_Ico.mp hi).1
          (Finset.mem_Ico.mp hi).2) (abs_nonneg _))
    _ = 1 / 2 * (S.ramp P N1 k i t * |S.Omega i t|) := by ring

/-- An integrable function bounded by `C` on `[a, b]` has integral at most `C (b - a)`. -/
theorem integral_le_const_mul {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hC : ∀ u ∈ Icc a b, f u ≤ C) :
    ∫ u in a..b, f u ≤ C * (b - a) := by
  have h := intervalIntegral.integral_mono_on hab hf intervalIntegrable_const hC
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  exact h

/-- From the landing root and the steer masses, `|Ω_{m-1}|` is integrable over the steer `[t₁, t_b]`
with `∫ |Ω_{m-1}| sin s_m ≤ 1/2 + kDsym εs`. -/
private theorem steer_mass {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {εs N1 : ℝ} {k : ℕ → ℕ} {m : ℕ} (hm : 2 ≤ m) (hroot : Root W L P εs N1 k m)
    (hsm : SteerMasses W L P εs N1 k m)
    (hwin : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tOne m ∧
      (Protocol.readout W P N1 k).tOne m ≤ (Protocol.readout W P N1 k).tB m) :
    IntervalIntegrable (fun t ↦ |(Protocol.readout W P N1 k).Omega (m - 1) t|) volume
        ((Protocol.readout W P N1 k).tOne m) ((Protocol.readout W P N1 k).tB m) ∧
      (∫ t in ((Protocol.readout W P N1 k).tOne m)..((Protocol.readout W P N1 k).tB m),
          |(Protocol.readout W P N1 k).Omega (m - 1) t|) *
        Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k m) ≤ 1 / 2 + L.kDsym * εs := by
  obtain ⟨-, -, -, -, ⟨hlam, -, -⟩, -, hfam⟩ := hroot
  obtain ⟨-, -, hint, -, -, hmass⟩ := hsm ((Protocol.readout W P N1 k).lam m) hlam
  have heq : EqOn
      (fun t ↦
        |(Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Omega (m - 1) t|)
      (fun t ↦ |(Protocol.readout W P N1 k).Omega (m - 1) t|)
      (uIcc ((Protocol.readout W P N1 k).tOne m) ((Protocol.readout W P N1 k).tB m)) := by
    intro t ht
    rw [uIcc_of_le hwin.2] at ht
    have h := ((hfam.2 t ⟨hwin.1.trans ht.1, ht.2⟩).2 (m - 1) (by omega) (by omega))
    change |_| = |_|
    rw [h.2.2.2.2.2]
  refine ⟨hint.congr (heq.mono uIoc_subset_uIcc), ?_⟩
  rw [← intervalIntegral.integral_congr heq]
  exact hmass

/-- From the closure and the landing root, `|Ω_{m-1}| ≤ kBlendPrev εs σ_{m-1}` during the blend
`[t_a, t₁]` of the protocol of record. -/
private theorem blend_bound {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {m : ℕ} (hm : 2 ≤ m) (hroot : Root W L P εs N1 k m)
    (hcl : Closure W L P ε εs N1 k m)
    (hwin : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tA m ∧
      (Protocol.readout W P N1 k).tOne m ≤ (Protocol.readout W P N1 k).tB m) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tOne m),
      |(Protocol.readout W P N1 k).Omega (m - 1) t| ≤
        L.kBlendPrev * εs * (Protocol.readout W P N1 k).sigma (m - 1) := by
  intro t ht
  obtain ⟨-, -, -, -, ⟨hlam, -, -⟩, -, hfam⟩ := hroot
  obtain ⟨-, hblend, -⟩ := hcl ((Protocol.readout W P N1 k).lam m) hlam
  have h := ((hfam.2 t ⟨hwin.1.trans ht.1, ht.2.trans hwin.2⟩).2 (m - 1) (by omega) (by omega))
  rw [← h.2.2.2.2.2]
  exact (hblend t ht).2.1

/-- The mass of the layer below before the steer. If `Ω_{m-1}` is continuous on the stage, vanishes
in growth and is at most `kBlendPrev εs σ_{m-1}` in the blend of length `1/Γ_m` with
`Γ_m = σ_{m-1} sin s_m`, and `kBlendPrev ≤ kDsym`, then `|Ω_{m-1}|` is integrable on the stage and
`∫_{t_in}^{t₁} |Ω_{m-1}| sin s_m ≤ kDsym εs`. -/
private theorem presteer_mass {L : StageLetters} {P : DesignParams}
    {εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hεs : 0 ≤ εs)
    (hdom : L.kBlendPrev ≤ L.kDsym)
    (htimes : S.tIn m ≤ S.tA m ∧ S.tA m ≤ S.tOne m ∧ S.tOne m ≤ S.tB m)
    (hblendlen : S.tOne m = S.tA m + (S.Gam P N1 k m)⁻¹)
    (hGampos : 0 < S.Gam P N1 k m) (hsig : 0 ≤ S.sigma (m - 1))
    (hcont : ContinuousOn (S.Omega (m - 1)) (Icc (S.tIn m) (S.tB m)))
    (hgrowth : ∀ t ∈ Icc (S.tIn m) (S.tA m), S.Omega (m - 1) t = 0)
    (hblend : ∀ t ∈ Icc (S.tA m) (S.tOne m),
      |S.Omega (m - 1) t| ≤ L.kBlendPrev * εs * S.sigma (m - 1)) :
    IntervalIntegrable (fun t ↦ |S.Omega (m - 1) t|) volume (S.tIn m) (S.tB m) ∧
      (∫ t in (S.tIn m)..(S.tOne m), |S.Omega (m - 1) t|) * Real.sin (S.sTilt P N1 k m) ≤
        L.kDsym * εs := by
  have hGam : S.Gam P N1 k m = S.sigma (m - 1) * Real.sin (S.sTilt P N1 k m) := by rfl
  have habs : ContinuousOn (fun t ↦ |S.Omega (m - 1) t|) (Icc (S.tIn m) (S.tB m)) :=
    continuous_abs.continuousOn.comp hcont (mapsTo_univ _ _)
  have hIall : IntervalIntegrable (fun t ↦ |S.Omega (m - 1) t|) volume (S.tIn m) (S.tB m) :=
    habs.intervalIntegrable_of_Icc (htimes.1.trans (htimes.2.1.trans htimes.2.2))
  have hI1 : IntervalIntegrable (fun t ↦ |S.Omega (m - 1) t|) volume (S.tIn m) (S.tA m) :=
    (habs.mono (Icc_subset_Icc_right (htimes.2.1.trans htimes.2.2))).intervalIntegrable_of_Icc
      htimes.1
  have hI2 : IntervalIntegrable (fun t ↦ |S.Omega (m - 1) t|) volume (S.tA m) (S.tOne m) :=
    ((habs.mono (Icc_subset_Icc htimes.1 htimes.2.2))).intervalIntegrable_of_Icc htimes.2.1
  refine ⟨hIall, ?_⟩
  have hz : ∫ t in (S.tIn m)..(S.tA m), |S.Omega (m - 1) t| = 0 := by
    rw [← intervalIntegral.integral_zero (a := S.tIn m) (b := S.tA m)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le htimes.1] at ht
    change |S.Omega (m - 1) t| = 0
    rw [hgrowth t ht, abs_zero]
  have hb : ∫ t in (S.tA m)..(S.tOne m), |S.Omega (m - 1) t| ≤
      L.kBlendPrev * εs * S.sigma (m - 1) * (S.tOne m - S.tA m) :=
    integral_le_const_mul htimes.2.1 hI2 hblend
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, hz, zero_add]
  have hlen : S.tOne m - S.tA m = (S.Gam P N1 k m)⁻¹ := by rw [hblendlen]; ring
  have hsin : 0 ≤ Real.sin (S.sTilt P N1 k m) := by nlinarith
  have hkey : L.kBlendPrev * εs * S.sigma (m - 1) * (S.tOne m - S.tA m) *
      Real.sin (S.sTilt P N1 k m)
      = L.kBlendPrev * εs := by grind
  calc (∫ t in (S.tA m)..(S.tOne m), |S.Omega (m - 1) t|) * Real.sin (S.sTilt P N1 k m)
      ≤ L.kBlendPrev * εs * S.sigma (m - 1) * (S.tOne m - S.tA m) * Real.sin (S.sTilt P N1 k m) :=
        mul_le_mul_of_nonneg_right hb hsin
    _ = L.kBlendPrev * εs := hkey
    _ ≤ L.kDsym * εs := mul_le_mul_of_nonneg_right hdom hεs

/-- The blend of stage `n + 1` of the protocol of record lasts `1/Γ_{n+1}`, so
`t₁ = t_a + 1/Γ_{n+1}`. -/
theorem tOne (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) : (Protocol.readout W P N1 k).tOne (n + 1) =
      (Protocol.readout W P N1 k).tA (n + 1) +
        ((Protocol.readout W P N1 k).Gam P N1 k (n + 1))⁻¹ := by
  rw [ReadoutDict.readout_Gam_succ, Bridge.readout_tOne_succ, Bridge.readout_tA_succ]
  rw [inv_eq_one_div]
  rfl

end HoldStrainMassStatement

open StageAnalysis.HoldStrainMassStatement Skeleton Skeleton.StageAux in
/-- The mass part of Step H (viii) holds at every later stage under the standing hypotheses, the
stage index facts, the family facts, the landing conclusions and Steps H (iii) and (iv). -/
theorem HoldStrainMassStatement.proof : HoldStrainMassStatement := by
  intro W L P ε εs N1 k _ _ hDom hP _ _ _ hεs hsmall _ hsched m hm hnd hHbelow hndBelow hH
    hidx0 hidx1 hG hGhit hB hS h413 h414 hmodel hsigns hcl hroot hsm hland hwit hclock hiii hiv
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 + 1 := ⟨m - 2, by omega⟩
  set S : SkeletonReadout := Protocol.readout W P N1 k with hSdef
  have hfal : FamilyAtLam W P N1 k (n + 1 + 1) := hroot.2.2.2.2.2.2
  have hlam : S.lam (n + 1 + 1) ∈ Icc 0 (S.lamMax P N1 k (n + 1 + 1)) := hroot.2.2.2.2.1.1
  obtain ⟨ht1, ht2, ht3, -, -, -, -, hlen⟩ := hiv
  obtain ⟨hΓ, hΛ, -, -, -, hN1, -⟩ :=
    StageAnalysis.HoldTimelineStatement.rates_pos W L P ε εs N1 k S hsmall hsched (n + 1 + 1) hm hH
  have hσ : 0 ≤ S.sigma (n + 1 + 1 - 1) := (hH.1.sigma_pos (n + 1 + 1 - 1) (by omega)).le
  have hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          (S.lam (n + 1 + 1)))
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          (S.lam (n + 1 + 1))) := by
    have H := StageAnalysis.HoldTimelineStatement.regularInputs W P N1 k hP hN1 n hΓ hΛ.le
    have hl := hlam
    rw [hSdef, ReadoutDict.readout_lamMax_succ] at hl
    exact RunGlue.solvesOn_family H hnd hl
  have hΩcont : ContinuousOn (S.Omega (n + 1 + 1 - 1))
      (Icc (S.tIn (n + 1 + 1)) (S.tB (n + 1 + 1))) := by
    have h := (ReadoutAlong.familyReadout_continuousOn_Omega W P N1 k _ hsol ⟨n, by omega⟩).1
    rw [show (⟨n, _⟩ : Fin (n + 1 + 1)).val + 1 = n + 1 + 1 - 1 from rfl, hSdef,
      ← Bridge.readout_tIn_succ, ← Bridge.readout_tB_succ] at h
    exact h.congr fun t ht ↦ (FamilyAtLam.atLam_Omega_eq hfal ht (by omega) (by omega)).symm
  have hbootR : BootB W P ε N1 k (Protocol.familyReadout W P N1 k (n + 1 + 1) (S.lam (n + 1 + 1)))
      (n + 1 + 1) (S.tB (n + 1 + 1)) := (hcl _ hlam).1
  have hbootS : BootB W P ε N1 k S (n + 1 + 1) (S.tB (n + 1 + 1)) :=
    StageAnalysis.HoldTimelineStatement.bootB_of_family W P ε N1 k hm le_rfl hfal hbootR
  have hchart : ∀ t ∈ Icc (S.tIn (n + 1 + 1)) (S.tB (n + 1 + 1)), ∀ i : ℕ, 1 ≤ i →
      i + 1 ≤ n + 1 + 1 - 1 →
      0 < (S.zeta i t) 1 := fun t ht i hi him ↦ by
    have h16 := ((hbootS.2 t ht).2.1 i hi (by omega)).2.2
    change (0 : ℝ) < _
    linarith
  have h1tIn : 1 ≤ S.tIn (n + 1 + 1) := HypHTransport.one_le_tIn W L P ε εs N1 k hH
  have hctrlS : ∀ t ∈ Icc (S.tIn (n + 1 + 1)) (S.tA (n + 1 + 1)),
      S.psidot t = S.feedback P N1 k (n + 1 + 1 - 1) t := fun t ht ↦
    StageAnalysis.HoldTimelineStatement.growth_control W P N1 k hP hN1 hm hΓ hΛ.le
      (by rw [Bridge.protocolData_tin]; exact h1tIn.trans ht.1) ht.2
      (hidx0 t ⟨ht.1, ht.2.trans_lt (ht2.trans ht3)⟩)
      (fun i hi him ↦ hchart t ⟨ht.1, ht.2.trans (ht2.trans ht3).le⟩ i hi him)
  have hctrlR :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1 + 1) (S.lam (n + 1 + 1))).tIn (n + 1 + 1))
      (S.tA (n + 1 + 1)),
      (Protocol.familyReadout W P N1 k (n + 1 + 1) (S.lam (n + 1 + 1))).psidot t =
        (Protocol.familyReadout W P N1 k (n + 1 + 1) (S.lam (n + 1 + 1))).feedback P N1 k
          (n + 1 + 1 - 1) t := by
    intro t ht
    have ht' : t ∈ Icc (S.tIn (n + 1 + 1)) (S.tA (n + 1 + 1)) := ht
    rw [hfal.1 t ⟨ht'.1, ht'.2.trans_lt (ht2.trans ht3)⟩,
      StageAnalysis.HoldTimelineStatement.feedback_agree _ _ _ _ hfal (by omega) (by omega)
        ⟨ht'.1, ht'.2.trans (ht2.trans ht3).le⟩]
    exact hctrlS t ht'
  have hgrowth : ∀ t ∈ Icc (S.tIn (n + 1 + 1)) (S.tA (n + 1 + 1)),
      S.Omega (n + 1 + 1 - 1) t = 0 := by
    have hHR := HypHTransport.hypH_familyReadout_of_readout_of_lt W L P ε εs N1 k
        (S.lam (n + 1 + 1))
      (ht1.trans (ht2.trans ht3)) hH
    have hbootJ :
        BootBJ W (Protocol.familyReadout W P N1 k (n + 1 + 1) (S.lam (n + 1 + 1))) (n + 1 + 1)
        (S.tA (n + 1 + 1)) := by
      rw [StageAnalysis.HoldTimelineStatement.bootB_J_family]
      exact ⟨ht1.le, (ht2.trans ht3).le, by linarith⟩
    have hbootRa := Skeleton.StageAux.HypHTransport.bootB_mono hbootR (ht2.trans ht3).le
    have hex := ((hG _ hlam (S.tA (n + 1 + 1))).1 hm hbootJ hHR hbootRa hctrlR).2
    intro t ht
    rw [← FamilyAtLam.atLam_Omega_eq hfal ⟨ht.1, ht.2.trans (ht2.trans ht3).le⟩
        (by omega) (by omega)]
    exact (hex t ht).2.2.1
  have hsteer := steer_mass hm hroot hsm ⟨(ht1.trans ht2).le, ht3.le⟩
  have hblend := blend_bound (ε := ε) hm hroot hcl ⟨ht1.le, ht3.le⟩
  have hpre := presteer_mass hεs.le hDom.kDsym_dom1
    ⟨ht1.le, ht2.le, ht3.le⟩ (tOne W P N1 k (n + 1))
    hΓ hσ hΩcont hgrowth hblend
  exact ⟨fun j _ t _ ↦ sym_bound S P N1 k j t
      (fun i _ _ ↦ Skeleton.ReadoutDict.ramp_nonneg S _ N1 k hP i t),
    hpre.1, hsteer.2, hpre.2⟩

end StageAnalysis

end AffineCore
