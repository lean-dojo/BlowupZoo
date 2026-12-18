/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.StageAux.Angles
import AffineCore.Skeleton.Framework.StageAux.ClosureGlue
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import AffineCore.Skeleton.Framework.StageAux.FamilyWindow
import AffineCore.Skeleton.Framework.StageAux.GenSchedGlue
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.ReadoutRates
import AffineCore.Skeleton.Framework.StageAux.SelectedSteer
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefWindow
import BoussinesqBlowup.ReducedSystem.Prufer
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Proofs.StageAnalysis.HoldLengths.OldLayers
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS1
import CAS.ExactTactic

/-!
# Step H (vi), lengths and amplitudes on a stage

`HoldLengthsStatement.proof` proves Step H (vi). On the window of stage `m ≥ 2` the first covector
keeps length one, every covector `ζ_j` with `j ≤ m` has length in
`[1 - kZetaLen εs, 3/2 + kZetaLen εs]` and vertical component and `cos φ_j` above `1 - kZeta2 εs`,
every amplitude `Θ_j` is negative with
`P_j ≤ e^{1 + v̄ + ε + (kGain + kGainAll + kBlendGain) εs} N_j^{-7/8}` and, after its hit,
`P_j ≥ N_j^{-7/8}` and `A_j ≥ (1 - kZetaLen εs) N_j^β`, and the growth coefficients `𝒢_q` are
positive and at most `(1 + kCalGsharp εs) σ_{q-1} Γ_q`.

The proof splits into parts on the shared hypotheses `Inputs`. `part_old` treats the older
layers with Step H (ii) and the gain anchors of (H). `part_new` treats the newest layer in growth,
blend and steer, from the growth and blend boxes, the gain of the blend and the closure at the
landing root. `part_sharp` bounds the coefficients `𝒢_q` with the tilt bands of Step H (v) and the
smallness of the older amplitudes, and `part_cos` gets `cos φ_j` from Step H (v). The bounds on the
older layers from Step H (ii), `old_from_ii` and `Aamp_floor`, are in
`AffineCore.Skeleton.Proofs.StageAnalysis.HoldLengths.OldLayers`.
-/

public section

noncomputable section
open Set
namespace AffineCore
namespace StageAnalysis
namespace HoldLengthsStatement

/-- The newest layer during the steer `[t₁, t_b]` of stage `m`, from the closure and the landing
root: `|ζ_m|` lies in `[1 - kZetaLen εs, 3/2 + kZetaLen εs]`, `Θ_m < 0`, `P_m` is at least
`N_m^{-7/8}` and at most `e^{1 + v̄ + ε + (kGain + kGainAll + kBlendGain) εs} N_m^{-7/8}`, and
`A_m ≥ (1 - kZetaLen εs) N_m^β`. -/
private theorem new_steer (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (hm : 2 ≤ m) (hL : L.Valid) (hD : L.Dominates W P)
    (hε : 0 ≤ ε) (hεs : 0 ≤ εs) (hgainAll : L.kGainAll * εs ≤ 1)
    (hclo : Closure W L P ε εs N1 k m) (hroot : Root W L P εs N1 k m)
    (hord : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tA m ∧
      (Protocol.readout W P N1 k).tA m ≤ (Protocol.readout W P N1 k).tOne m ∧
      (Protocol.readout W P N1 k).tOne m ≤ (Protocol.readout W P N1 k).tB m)
    (hN : 0 < N P N1 m)
    (hPa : (Protocol.readout W P N1 k).Pamp m ((Protocol.readout W P N1 k).tA m) =
      N P N1 m ^ (-(7 : ℝ) / 8))
    (hAamp : ∀ t, (Protocol.readout W P N1 k).Aamp P N1 m t =
      N P N1 m * ‖(Protocol.readout W P N1 k).zeta m t‖ * (Protocol.readout W P N1 k).Pamp m t) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne m) ((Protocol.readout W P N1 k).tB m),
      (1 - L.kZetaLen * εs ≤ ‖(Protocol.readout W P N1 k).zeta m t‖ ∧
        ‖(Protocol.readout W P N1 k).zeta m t‖ ≤ 3 / 2 + L.kZetaLen * εs) ∧
      (Protocol.readout W P N1 k).Theta m t < 0 ∧
      (Protocol.readout W P N1 k).Pamp m t ≤
        Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) *
          N P N1 m ^ (-(7 : ℝ) / 8) ∧
      (N P N1 m ^ (-(7 : ℝ) / 8) ≤ (Protocol.readout W P N1 k).Pamp m t ∧
        (1 - L.kZetaLen * εs) * N P N1 m ^ beta ≤ (Protocol.readout W P N1 k).Aamp P N1 m t) := by
  set S := Protocol.readout W P N1 k
  have hfam : FamilyAtLam W P N1 k m := hroot.2.2.2.2.2.2
  have hlam : S.lam m ∈ Icc 0 (S.lamMax P N1 k m) := hroot.2.2.2.2.1.1
  obtain ⟨-, -, hsteerR⟩ := hclo (S.lam m) hlam
  intro t ht
  have hm1 : 1 ≤ m := by omega
  have htW : t ∈ Icc (S.tIn m) (S.tB m) := ⟨(hord.1.trans hord.2.1).trans ht.1, ht.2⟩
  have htA : S.tA m ∈ Icc (S.tIn m) (S.tB m) := ⟨hord.1, hord.2.1.trans hord.2.2⟩
  obtain ⟨hlen, -, -, -, -, hΘ, hP, hPa0, hgain, -, -⟩ := hsteerR t ht
  rw [Skeleton.StageAux.FamilyAtLam.atLam_zeta_eq hfam htW hm1 le_rfl] at hlen
  rw [Skeleton.StageAux.FamilyAtLam.atLam_Theta_eq hfam htW hm1 le_rfl] at hΘ
  rw [Skeleton.StageAux.FamilyAtLam.atLam_Pamp_eq hfam htW hm1 le_rfl] at hP hgain
  rw [Skeleton.StageAux.FamilyAtLam.atLam_Pamp_eq hfam htA hm1 le_rfl] at hPa0 hgain
  have hKZ : L.kChi * εs ≤ L.kZetaLen * εs := mul_le_mul_of_nonneg_right hD.kZetaLen_dom hεs
  have hlen' : 1 - L.kZetaLen * εs ≤ ‖S.zeta m t‖ ∧ ‖S.zeta m t‖ ≤ 3 / 2 + L.kZetaLen * εs :=
    ⟨by linarith [hlen.1], by linarith [hlen.2]⟩
  refine ⟨hlen', hΘ, ?_, ?_⟩
  · rw [hPa] at hgain hPa0
    have h1 : S.Pamp m t / N P N1 m ^ (-(7 : ℝ) / 8) ≤ Real.exp (1 + W.vbar + L.kGainAll * εs) := by
      rw [← Real.exp_log (div_pos hP hPa0)]
      exact Real.exp_le_exp.2 hgain.2
    have h2 : Real.exp (1 + W.vbar + L.kGainAll * εs) ≤
        Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) := by
      apply Real.exp_le_exp.2
      have : 0 ≤ (L.kGain + L.kBlendGain) * εs :=
        mul_nonneg (add_pos hL.kGain_pos hL.kBlendGain_pos).le hεs
      nlinarith
    rw [div_le_iff₀ hPa0] at h1
    calc S.Pamp m t ≤ Real.exp (1 + W.vbar + L.kGainAll * εs) * N P N1 m ^ (-(7 : ℝ) / 8) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hPa0.le
  · rw [hPa] at hgain hPa0
    have h1 : 1 ≤ S.Pamp m t / N P N1 m ^ (-(7 : ℝ) / 8) := by
      rw [← Real.exp_log (div_pos hP hPa0), ← Real.exp_zero]
      exact Real.exp_le_exp.2 (by linarith [hgain.1])
    rw [le_div_iff₀ hPa0, one_mul] at h1
    refine ⟨h1, ?_⟩
    rw [hAamp t]
    have hb : N P N1 m ^ beta = N P N1 m * N P N1 m ^ (-(7 : ℝ) / 8) := by
      rw [show beta = 1 + (-(7 : ℝ) / 8) by delta beta; norm_num, Real.rpow_add hN, Real.rpow_one]
    rw [hb]
    have hz : 0 ≤ 1 - L.kZetaLen * εs ∨ 1 - L.kZetaLen * εs < 0 := le_or_gt 0 _
    rcases hz with _ | hz
    · calc (1 - L.kZetaLen * εs) * (N P N1 m * N P N1 m ^ (-(7 : ℝ) / 8))
          = N P N1 m * (1 - L.kZetaLen * εs) * N P N1 m ^ (-(7 : ℝ) / 8) := by ring
        _ ≤ N P N1 m * ‖S.zeta m t‖ * S.Pamp m t :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlen'.1 hN.le) h1 hPa0.le
            (mul_nonneg hN.le (norm_nonneg _))
    · have : (1 - L.kZetaLen * εs) * (N P N1 m * N P N1 m ^ (-(7 : ℝ) / 8)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hz.le (mul_nonneg hN.le hPa0.le)
      exact this.trans (mul_nonneg (mul_nonneg hN.le (norm_nonneg _)) hP.le)

/-- Along a member of the kick family, on an interval `[a, b]` of the stage window where the older
covectors have positive vertical components, `a > 0` and `Ω ≤ 0` for the newest layer, its amplitude
`P = -Θ` is nondecreasing, because `Θ' = a Ω ≤ 0`. -/
private theorem new_Pamp_monotone (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ)
    {n : ℕ} (l : ℝ)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    {a b : ℝ} (ha : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ a)
    (hb : b ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)
    (hchart : ∀ t ∈ Ioo a b, ∀ i' : Fin (n + 1), i'.val + 1 < n + 1 →
      0 < (Protocol.familyReadout W P N1 k (n + 1) l).zeta (i'.val + 1) t 1)
    (hpos : ∀ t ∈ Ioo a b, 0 < (Protocol.familyReadout W P N1 k (n + 1) l).acoef P N1 k (n + 1) t ∧
      (Protocol.familyReadout W P N1 k (n + 1) l).Omega (n + 1) t ≤ 0) :
    MonotoneOn ((Protocol.familyReadout W P N1 k (n + 1) l).Pamp (n + 1)) (Icc a b) := by
  set R := Protocol.familyReadout W P N1 k (n + 1) l
  have hcΘ := (Skeleton.StageAux.ReadoutAlong.familyReadout_continuousOn_Omega W P N1 k l hsol
      (Fin.last n)).2
  have hlast : (Fin.last n).val + 1 = n + 1 := by simp
  rw [hlast] at hcΘ
  have hanti : AntitoneOn (R.Theta (n + 1)) (Icc a b) := by
    refine BoussinesqBlowup.ReducedSystem.antitoneOn_of_hasDerivAt_nonpos
      (f' := fun t ↦ R.acoef P N1 k (n + 1) t * R.Omega (n + 1) t)
      (hcΘ.mono (Icc_subset_Icc ha hb)) ?_ ?_
    · intro t ht
      have ht' : t ∈ Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
          (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n) :=
        ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
      have h := Skeleton.StageAux.ReadoutAlong.familyReadout_hasDerivAt_Theta W P N1 k l hsol
          (Fin.last n) ht'
        (fun i' hi' ↦ hchart t ht i' (by simpa using hi'))
      rw [hlast] at h
      exact h
    · intro t ht
      obtain ⟨ha', hΩ⟩ := hpos t ht
      exact mul_nonpos_of_nonneg_of_nonpos ha'.le hΩ
  intro s hs t ht hst
  change -R.Theta (n + 1) s ≤ -R.Theta (n + 1) t
  linarith [hanti hs ht hst]

/-- The newest layer in growth and blend. If `Θ_m < 0` and `P_m` is nondecreasing on `[t_in, t_a]`
and on `[t_a, t₁]`, `P_m(t_a) = N_m^{-7/8}` and the log gain of the blend is at most
`1 + kBlendGain εs`, then on `[t_in, t₁]` the amplitude stays below
`e^{1 + v̄ + ε + (kGain + kGainAll + kBlendGain) εs} N_m^{-7/8}` and is at least `N_m^{-7/8}` after
`t_a`. -/
private theorem new_early (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (S : SkeletonReadout) (m : ℕ) (hL : L.Valid) (hε : 0 ≤ ε) (hεs : 0 ≤ εs)
    (hv : 0 ≤ W.vbar)
    (hord : S.tIn m ≤ S.tA m ∧ S.tA m ≤ S.tOne m)
    (hΘg : ∀ t ∈ Icc (S.tIn m) (S.tA m), S.Theta m t < 0)
    (hΘb : ∀ t ∈ Icc (S.tA m) (S.tOne m), S.Theta m t < 0)
    (hmonoG : MonotoneOn (S.Pamp m) (Icc (S.tIn m) (S.tA m)))
    (hmonoB : MonotoneOn (S.Pamp m) (Icc (S.tA m) (S.tOne m)))
    (hPa : S.Pamp m (S.tA m) = N P N1 m ^ (-(7 : ℝ) / 8)) (hN : 0 < N P N1 m)
    (hgain : Real.log (S.Pamp m (S.tOne m) / S.Pamp m (S.tA m)) ≤ 1 + L.kBlendGain * εs) :
    ∀ t ∈ Icc (S.tIn m) (S.tOne m),
      S.Theta m t < 0 ∧
      S.Pamp m t ≤ Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) *
        N P N1 m ^ (-(7 : ℝ) / 8) ∧
      (S.tA m ≤ t → N P N1 m ^ (-(7 : ℝ) / 8) ≤ S.Pamp m t) := by
  have hNp : 0 < N P N1 m ^ (-(7 : ℝ) / 8) := Real.rpow_pos_of_pos hN _
  have hPa0 : 0 < S.Pamp m (S.tA m) := by rw [hPa]; exact hNp
  have hP1 : 0 < S.Pamp m (S.tOne m) := by
    have := hΘb (S.tOne m) ⟨hord.2, le_rfl⟩
    change 0 < -S.Theta m (S.tOne m); linarith
  have hP1le : S.Pamp m (S.tOne m) ≤ Real.exp (1 + L.kBlendGain * εs) * N P N1 m ^ (-(7 : ℝ) / 8)
      := by
    rw [← hPa]
    have := Real.exp_le_exp.2 hgain
    rw [Real.exp_log (div_pos hP1 hPa0), div_le_iff₀ hPa0] at this
    exact this
  have hexp : Real.exp (1 + L.kBlendGain * εs) ≤
      Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) := by
    apply Real.exp_le_exp.2
    have : 0 ≤ (L.kGain + L.kGainAll) * εs := mul_nonneg (add_pos hL.kGain_pos
        hL.kGainAll_pos).le hεs
    nlinarith
  have hone : (1 : ℝ) ≤ Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) := by
    apply Real.one_le_exp
    have : 0 ≤ (L.kGain + L.kGainAll + L.kBlendGain) * εs :=
      mul_nonneg (add_pos (add_pos hL.kGain_pos hL.kGainAll_pos) hL.kBlendGain_pos).le hεs
    linarith
  intro t ht
  rcases le_or_gt t (S.tA m) with hta | hta
  · have hPt : S.Pamp m t ≤ S.Pamp m (S.tA m) := hmonoG ⟨ht.1, hta⟩ ⟨hord.1, le_rfl⟩ hta
    refine ⟨hΘg t ⟨ht.1, hta⟩, ?_, fun h ↦ ?_⟩
    · rw [hPa] at hPt
      calc S.Pamp m t ≤ N P N1 m ^ (-(7 : ℝ) / 8) := hPt
        _ = 1 * N P N1 m ^ (-(7 : ℝ) / 8) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hone hNp.le
    · have : t = S.tA m := le_antisymm hta h
      rw [this, hPa]
  · have hPt : S.Pamp m t ≤ S.Pamp m (S.tOne m) := hmonoB ⟨hta.le, ht.2⟩ ⟨hord.2, le_rfl⟩ ht.2
    have hPt' : S.Pamp m (S.tA m) ≤ S.Pamp m t := hmonoB ⟨le_rfl, hord.2⟩ ⟨hta.le, ht.2⟩ hta.le
    refine ⟨hΘb t ⟨hta.le, ht.2⟩, ?_, fun _ ↦ by rw [← hPa]; exact hPt'⟩
    exact hPt.trans (hP1le.trans (mul_le_mul_of_nonneg_right hexp hNp.le))

/-- After the planting time of stage `m`, the ramps of all the older layers `1 ≤ j ≤ m - 1` equal
one. -/
private theorem ramps_one (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (hP : P.Admissible)
    (hH : hypH W L P ε εs N1 k S m) {t : ℝ} (ht : S.tIn m ≤ t) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → S.ramp P N1 k j t = 1 := by
  have htimes := hH.1.times
  have hramp := hH.1.ramp_done
  have hchain : ∀ d j : ℕ, 1 ≤ j → j + d ≤ m → S.tIn j ≤ S.tIn (j + d) := by
    intro d
    induction d with
    | zero => intro j _ _; simp
    | succ d ih =>
      intro j hj hjd
      have h1 := ih j hj (by omega)
      obtain ⟨a, b, c, e⟩ := htimes (j + d) (by omega) (by omega)
      rw [show j + (d + 1) = j + d + 1 by omega, ← e]
      linarith
  intro j hj hjm
  obtain ⟨hΓ, hr⟩ := hramp j hj (by omega)
  obtain ⟨_, b, c, e⟩ := htimes j hj (by omega)
  have hle : S.tIn j + (S.Gam P N1 k j)⁻¹ ≤ t := by
    have := hchain (m - (j + 1)) (j + 1) (by omega) (by omega)
    rw [show j + 1 + (m - (j + 1)) = m by omega, ← e] at this
    linarith
  change (if j = 0 then (1 : ℝ) else P.eta (S.Gam P N1 k j * (t - S.tIn j))) = 1
  rw [ite_eq_right (by omega)]
  apply hP.eta_one
  have : (S.Gam P N1 k j)⁻¹ ≤ t - S.tIn j := by linarith
  calc (1 : ℝ) = S.Gam P N1 k j * (S.Gam P N1 k j)⁻¹ := (mul_inv_cancel₀ hΓ.ne').symm
    _ ≤ S.Gam P N1 k j * (t - S.tIn j) := mul_le_mul_of_nonneg_left this hΓ.le

/-- Smallness of the amplitudes below layer `q - 1`. If `A_0 ≤ εs U`, each `A_i` with `i ≤ q - 2`
lies in `[0, (1 + K εs) σ_i²]` with `σ_i² ≤ CSig N_i^β`, and the clock law windows below sum to at
most `2 εs² CSig U / cSig`, then
`|A_0| + Σ_{i < q-1} |A_i| ≤ (1 + 2 εs (1 + K εs) CSig/cSig) εs U`. -/
private theorem old_tail (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (S : SkeletonReadout)
    {q : ℕ} {t K εs U : ℝ} (hK : 0 ≤ K * εs) (hc : 0 < W.cSig)
    (hA0 : 0 ≤ P.A0) (hA0U : P.A0 ≤ εs * U)
    (hApos : ∀ i : ℕ, 1 ≤ i → i ≤ q - 2 → 0 ≤ S.Aamp P N1 i t)
    (hA : ∀ i : ℕ, 1 ≤ i → i ≤ q - 2 → S.Aamp P N1 i t ≤ (1 + K * εs) * S.sigma i ^ 2)
    (hclock : ∀ i : ℕ, 1 ≤ i → i ≤ q - 2 → S.sigma i ^ 2 ≤ W.CSig * N P N1 i ^ beta)
    (htail : W.cSig * (∑ i ∈ Finset.Ico 1 (q - 1), W.CSig * N P N1 i ^ beta) ≤
      2 * εs ^ 2 * (W.CSig * U)) :
    |P.A0| + ∑ i ∈ Finset.Ico 1 (q - 1), |S.Aamp P N1 i t| ≤
      (1 + 2 * εs * (1 + K * εs) * (W.CSig / W.cSig)) * (εs * U) := by
  have hmem : ∀ i ∈ Finset.Ico 1 (q - 1), 1 ≤ i ∧ i ≤ q - 2 := by grind
  have h1 : ∑ i ∈ Finset.Ico 1 (q - 1), |S.Aamp P N1 i t| ≤
      (1 + K * εs) * ∑ i ∈ Finset.Ico 1 (q - 1), W.CSig * N P N1 i ^ beta := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨hi1, hi2⟩ := hmem i hi
    rw [abs_of_nonneg (hApos i hi1 hi2)]
    exact (hA i hi1 hi2).trans (mul_le_mul_of_nonneg_left (hclock i hi1 hi2) (by linarith))
  have h2 : ∑ i ∈ Finset.Ico 1 (q - 1), W.CSig * N P N1 i ^ beta ≤
      2 * εs ^ 2 * (W.CSig * U) / W.cSig := by
    rw [le_div_iff₀ hc]; linarith
  rw [abs_of_nonneg hA0]
  have h3 : (1 + K * εs) * (2 * εs ^ 2 * (W.CSig * U) / W.cSig) =
      2 * εs * (1 + K * εs) * (W.CSig / W.cSig) * (εs * U) := by ring
  calc P.A0 + ∑ i ∈ Finset.Ico 1 (q - 1), |S.Aamp P N1 i t|
      ≤ εs * U + (1 + K * εs) * (2 * εs ^ 2 * (W.CSig * U) / W.cSig) :=
        add_le_add hA0U (h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith)))
    _ = (1 + 2 * εs * (1 + K * εs) * (W.CSig / W.cSig)) * (εs * U) := by rw [h3]; ring

/-- The coefficient `𝒢_q` of an older layer `2 ≤ q ≤ m - 1`. With the ramps equal to one,
`A_{q-1}/σ_{q-1}²` within `kAmpHold εs` of one, the tilt `ϑ_q` between
`(2/3 - kVarthetaFloor εs) s_q` and `(1 + kVarthetaHi εs) s_q`, and the amplitudes below at most
`kT εs σ_{q-1}² sin s_q`, the letter conditions give `0 < 𝒢_q ≤ (1 + kCalGsharp εs) σ_{q-1} Γ_q`. -/
private theorem old_calG (L : StageLetters) (P : DesignParams)
    (εs N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) {q : ℕ} {t kT : ℝ}
    (hq : 2 ≤ q) (hqm : q ≤ m - 1) (hεs : 0 < εs) (hε2 : εs ≤ 1 / 2)
    (hramps : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → S.ramp P N1 k j t = 1)
    (hKA : L.kAmpHold * εs ≤ 1)
    (hAlo : 1 - L.kAmpHold * εs ≤ S.Aamp P N1 (q - 1) t / S.sigma (q - 1) ^ 2)
    (hAhi : S.Aamp P N1 (q - 1) t / S.sigma (q - 1) ^ 2 ≤ 1 + L.kAmpHold * εs)
    (hϑlo : (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k q ≤ S.vartheta q t)
    (hϑlo0 : 0 ≤ 2 / 3 - L.kVarthetaFloor * εs)
    (hϑhi : S.vartheta q t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k q)
    (hKV : L.kVarthetaHi * εs ≤ 1 / 2)
    (hs0 : 0 < S.sTilt P N1 k q) (hs : S.sTilt P N1 k q ≤ εs) (hσ : 0 < S.sigma (q - 1))
    (hGam : S.Gam P N1 k q = S.sigma (q - 1) * Real.sin (S.sTilt P N1 k q))
    (htail : |P.A0| + ∑ i ∈ Finset.Ico 1 (q - 1), |S.Aamp P N1 i t| ≤
      kT * εs * S.sigma (q - 1) ^ 2 * Real.sin (S.sTilt P N1 k q))
    (hdom : (1 + L.kAmpHold * εs) * (1 + L.kVarthetaHi * εs) * (1 + εs) + kT * εs ≤
      1 + L.kCalGsharp * εs)
    (hpos : kT * εs < (1 - L.kAmpHold * εs) * (2 / 3 - L.kVarthetaFloor * εs) *
      (1 - ((1 + L.kVarthetaHi * εs) * S.sTilt P N1 k q) ^ 2 / 6)) :
    0 < S.calG P N1 k q t ∧
      S.calG P N1 k q t ≤ (1 + L.kCalGsharp * εs) * S.sigma (q - 1) * S.Gam P N1 k q := by
  have hσ2 : 0 < S.sigma (q - 1) ^ 2 := by positivity
  have hAlo' : (1 - L.kAmpHold * εs) * S.sigma (q - 1) ^ 2 ≤ S.Aamp P N1 (q - 1) t := by
    rwa [le_div_iff₀ hσ2] at hAlo
  have hAhi' : S.Aamp P N1 (q - 1) t ≤ (1 + L.kAmpHold * εs) * S.sigma (q - 1) ^ 2 := by
    rwa [div_le_iff₀ hσ2] at hAhi
  have hsπ : S.sTilt P N1 k q ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsinc : S.sTilt P N1 k q ≤ (1 + εs) * Real.sin (S.sTilt P N1 k q) :=
    Skeleton.StageAux.ScheduleItemsS1.schedB1_le_sin_mul _ _ hs0 hs (by linarith)
  have hcπ : (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k q ≤ Real.pi / 2 := by
    nlinarith [Real.pi_gt_three]
  exact Skeleton.StageAux.SteerAcoefWindow.calG_pos_and_le (by omega)
    (fun i hi1 hiq ↦ hramps i hi1 (by omega)) hKA hϑlo0 hs0 hsπ hsinc hσ hGam hAlo' hAhi' hϑlo hϑhi
    hcπ htail hdom hpos

/-- The tilt of the newest layer over the whole stage. The growth drift, the blend drift and the
steer band give `(1/2 - kVarthetaFloor εs) s_m ≤ ϑ_m ≤ (1 + max kVarthetaHi kBlendDrift εs) s_m` on
the stage window. -/
private theorem top_cone (L : StageLetters) (εs : ℝ) (S : SkeletonReadout)
    (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (hεs : 0 ≤ εs) (hL : L.Valid) (hs : 0 ≤ S.sTilt P N1 k m)
    (hblend : (L.kGrowthDrift + L.kBlendDrift) * εs ≤ 1 / 2)
    (hord : S.tIn m ≤ S.tA m ∧ S.tA m ≤ S.tOne m ∧ S.tOne m ≤ S.tB m)
    (hGd : ∀ t ∈ Icc (S.tIn m) (S.tA m), 0 ≤ S.sTilt P N1 k m - S.vartheta m t ∧
      S.sTilt P N1 k m - S.vartheta m t ≤ L.kGrowthDrift * εs * S.sTilt P N1 k m)
    (hBd : ∀ t ∈ Icc (S.tA m) (S.tOne m),
      |S.vartheta m t - S.vartheta m (S.tA m)| ≤ L.kBlendDrift * εs * S.sTilt P N1 k m)
    (hSt : ∀ t ∈ Icc (S.tOne m) (S.tB m), (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k m ≤
      S.vartheta m t ∧ S.vartheta m t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k m) :
    ∀ t ∈ S.Wwin m, (1 / 2 - L.kVarthetaFloor * εs) * S.sTilt P N1 k m ≤ S.vartheta m t ∧
      S.vartheta m t ≤ (1 + max L.kVarthetaHi L.kBlendDrift * εs) * S.sTilt P N1 k m := by
  intro t ht
  have hKF : 0 ≤ L.kVarthetaFloor * εs * S.sTilt P N1 k m :=
    mul_nonneg (mul_nonneg hL.kVarthetaFloor_pos.le hεs) hs
  have hK : 0 ≤ max L.kVarthetaHi L.kBlendDrift * εs * S.sTilt P N1 k m :=
    mul_nonneg (mul_nonneg ((le_max_left _ _).trans' hL.kVarthetaHi_pos.le) hεs) hs
  have hKBm : L.kBlendDrift * εs * S.sTilt P N1 k m ≤ max L.kVarthetaHi L.kBlendDrift * εs *
      S.sTilt P N1 k m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hεs) hs
  have hKVm : L.kVarthetaHi * εs * S.sTilt P N1 k m ≤ max L.kVarthetaHi L.kBlendDrift * εs *
      S.sTilt P N1 k m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hεs) hs
  have hhalf : (L.kGrowthDrift + L.kBlendDrift) * εs * S.sTilt P N1 k m ≤ 1 / 2 * S.sTilt P N1 k
      m :=
    mul_le_mul_of_nonneg_right hblend hs
  have hKB : 0 ≤ L.kBlendDrift * εs * S.sTilt P N1 k m :=
    mul_nonneg (mul_nonneg hL.kBlendDrift_pos.le hεs) hs
  have elo : (1 / 2 - L.kVarthetaFloor * εs) * S.sTilt P N1 k m =
      1 / 2 * S.sTilt P N1 k m - L.kVarthetaFloor * εs * S.sTilt P N1 k m := by ring
  have ehi : (1 + max L.kVarthetaHi L.kBlendDrift * εs) * S.sTilt P N1 k m =
      S.sTilt P N1 k m + max L.kVarthetaHi L.kBlendDrift * εs * S.sTilt P N1 k m := by ring
  rw [elo, ehi]
  rcases lt_or_ge t (S.tOne m) with hte | hts
  · rcases le_or_gt t (S.tA m) with hta | hta
    · obtain ⟨hg1, hg2⟩ := hGd t ⟨ht.1, hta⟩
      constructor <;> linarith
    · obtain ⟨hga1, hga2⟩ := hGd (S.tA m) ⟨hord.1, le_rfl⟩
      obtain ⟨hb1, hb2⟩ := abs_le.1 (hBd t ⟨hta.le, hte.le⟩)
      constructor <;> linarith
  · obtain ⟨hlo, hhi⟩ := hSt t ⟨hts, ht.2⟩
    have e2 : (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k m =
        2 / 3 * S.sTilt P N1 k m - L.kVarthetaFloor * εs * S.sTilt P N1 k m := by ring
    have e3 : (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k m =
        S.sTilt P N1 k m + L.kVarthetaHi * εs * S.sTilt P N1 k m := by ring
    rw [e2] at hlo; rw [e3] at hhi
    constructor <;> linarith

/-- The letter inequalities behind the length band of the newest covector:
`1 - kZetaLen εs ≤ (1 - kGrowthDrift εs) e^{-kBlendDrift εs}` and
`(1 + 2 kGrowthDrift εs) e^{kBlendDrift εs} ≤ 3/2 + kZetaLen εs`. -/
private theorem letters_len (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs : ℝ) (hL : L.Valid) (hD : L.Dominates W P) (hεs : 0 ≤ εs)
    (hsmall : SmallEnough W L P ε εs) :
    1 - L.kZetaLen * εs ≤ (1 - L.kGrowthDrift * εs) * Real.exp (-(L.kBlendDrift * εs)) ∧
    (1 + 2 * (L.kGrowthDrift * εs)) * Real.exp (L.kBlendDrift * εs) ≤ 3 / 2 + L.kZetaLen * εs := by
  set a := L.kGrowthDrift * εs with ha
  set b := L.kBlendDrift * εs with hb
  have ha0 : 0 ≤ a := mul_nonneg hL.kGrowthDrift_pos.le hεs
  have hb0 : 0 ≤ b := mul_nonneg hL.kBlendDrift_pos.le hεs
  have hab : a + b ≤ 1 / 2 := by
    have := hsmall.blend_chi1; rw [ha, hb]; linarith
  have hdom : 2 * (a + b) ≤ L.kZetaLen * εs := by
    have h1 : L.kChi1 ≤ L.kZetaLen := (le_max_left _ _).trans hD.kZetaLen_dom2
    have h2 := hD.kChi1_dom
    have : 2 * (L.kGrowthDrift + L.kBlendDrift) * εs ≤ L.kZetaLen * εs :=
      mul_le_mul_of_nonneg_right (h2.trans h1) hεs
    rw [ha, hb]; linarith
  have h1 := Real.add_one_le_exp (-b)
  have hmul : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp b ≤ 1 + 2 * b := by nlinarith
  constructor
  · have : (1 - a) * (1 - b) ≤ (1 - a) * Real.exp (-b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · have : (1 + 2 * a) * Real.exp b ≤ (1 + 2 * a) * (1 + 2 * b) :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    nlinarith

/-- The letter inequality behind the vertical component of the newest covector,
`1 - kZeta2 εs ≤ (1 - kZetaLen εs)(1 - ((kTheta0 + kPsi) εs s_*)²/2)`. -/
private theorem letters_chart (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs : ℝ) (hW : W.Valid) (hL : L.Valid) (hD : L.Dominates W P) (hεs : 0 ≤ εs)
    (hsmall : SmallEnough W L P ε εs) :
    1 - L.kZeta2 * εs ≤
      (1 - L.kZetaLen * εs) * (1 - ((L.kTheta0 + L.kPsi) * εs * P.sStar) ^ 2 / 2) := by
  set C := (L.kTheta0 + L.kPsi) * P.sStar with hC
  have hε1 : εs ≤ 1 := by linarith [hsmall.epss_le_half]
  have hz0 : 0 ≤ L.kZetaLen * εs := mul_nonneg hL.kZetaLen_pos.le hεs
  have hdom : L.kZetaLen + C ^ 2 ≤ L.kZeta2 := by
    have := hD.kZeta2_dom3; rw [hC]; linarith [hW.Cvth_gt]
  have e : ((L.kTheta0 + L.kPsi) * εs * P.sStar) ^ 2 = C ^ 2 * εs ^ 2 := by rw [hC]; ring
  rw [e]
  have hb : C ^ 2 * εs ^ 2 / 2 ≤ C ^ 2 * εs / 2 := by
    have : εs ^ 2 ≤ εs := by nlinarith
    nlinarith
  have h1 : 1 - L.kZetaLen * εs - C ^ 2 * εs ^ 2 / 2 ≤
      (1 - L.kZetaLen * εs) * (1 - C ^ 2 * εs ^ 2 / 2) := by nlinarith
  have h2 : (L.kZetaLen + C ^ 2) * εs ≤ L.kZeta2 * εs := mul_le_mul_of_nonneg_right hdom hεs
  nlinarith

/-- The two letter inequalities that `old_calG` needs, for `0 ≤ kA ≤ kAmpHold`,
`ϑ0 ≥ 1/4` and `0 ≤ s ≤ εs`: the domination of the product of the error factors by
`1 + kCalGsharp εs`, and the strict smallness of the tail against the lower band of `𝒢_q`. -/
private theorem letters_calG (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs : ℝ) (hW : W.Valid) (hL : L.Valid) (hD : L.Dominates W P) (hP : P.Admissible)
    (hPW : P.Compatible W) (hεs : 0 < εs)
    (hε4 : ε ≤ 1 / 4) (hsmall : SmallEnough W L P ε εs) {kA ϑ0 s : ℝ} (hkA0 : 0 ≤ kA)
    (hkA : kA ≤ L.kAmpHold) (hϑ0 : 1 / 4 ≤ ϑ0) (hs0 : 0 ≤ s) (hs : s ≤ εs) :
    (1 + kA * εs) * (1 + L.kVarthetaHi * εs) * (1 + εs) +
        (1 + 2 * εs * (1 + L.kAmpHold * εs) * (W.CSig / W.cSig)) * εs ≤ 1 + L.kCalGsharp * εs ∧
    (1 + 2 * εs * (1 + L.kAmpHold * εs) * (W.CSig / W.cSig)) * εs <
      (1 - kA * εs) * ϑ0 * (1 - ((1 + L.kVarthetaHi * εs) * s) ^ 2 / 6) := by
  have hc : 0 < W.cSig := Real.exp_pos _
  have hT : 2 * εs * (1 + L.kAmpHold * εs) * (W.CSig / W.cSig) ≤ 1 := by
    have h := hsmall.tail_clock
    rw [show 2 * εs * (1 + L.kAmpHold * εs) * (W.CSig / W.cSig) =
      (2 * (1 + L.kAmpHold * εs) * εs * W.CSig) / W.cSig by ring, div_le_one hc]
    exact h
  have hT0 : 0 ≤ 2 * εs * (1 + L.kAmpHold * εs) * (W.CSig / W.cSig) := by
    have h1 : 0 ≤ L.kAmpHold * εs := mul_nonneg hL.kAmpHold_pos.le hεs.le
    have h2 : 0 ≤ W.CSig / W.cSig :=
      div_nonneg (mul_nonneg (by linarith [hW.zetaHi_gt]) (Real.exp_pos _).le) hc.le
    positivity
  have he : εs ≤ 1 / 16 := by
    have h1 := hsmall.kRed_eighth
    have h2 : 2 ≤ L.kRed := by
      have := hD.kRed_dom_c1
      have hk := mul_nonneg hL.kKappa_pos.le (add_nonneg zero_le_one (sq_nonneg W.Cvth))
      nlinarith [hW.Cvth_gt]
    nlinarith
  have ha' : L.kAmpHold * εs ≤ 1 / 4 := hsmall.ampHold_eps.trans hε4
  have ha : kA * εs ≤ L.kAmpHold * εs := mul_le_mul_of_nonneg_right hkA hεs.le
  have ha0 : 0 ≤ kA * εs := mul_nonneg hkA0 hεs.le
  have hb : L.kVarthetaHi * εs ≤ 1 / 4 := by
    have := hsmall.vartheta_eps
    have h0 : L.kVarthetaHi * εs ≤ ε := le_trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hεs.le) this
    linarith
  have hb0 : 0 ≤ L.kVarthetaHi * εs := mul_nonneg hL.kVarthetaHi_pos.le hεs.le
  have hS : 2 ≤ L.kSigmaEps := by
    have h1 := hD.kSigmaEps_dom
    have h2 := hD.kSigmaSum_dom
    have h3 : 1 ≤ W.Cvth ^ 2 := by nlinarith [hW.Cvth_gt]
    have hCWall : 0 < W.CWall := by linarith [hPW.CWall_gt, hP.cLam_pos]
    have h4 : 1 ≤ W.CW + W.CWall + 1 := by linarith [hW.CW_gt, hW.vbar_gt]
    nlinarith
  constructor
  · have hdom := hD.kCalGsharp_dom
    set a := kA * εs
    set b := L.kVarthetaHi * εs
    set T := 2 * εs * (1 + L.kAmpHold * εs) * (W.CSig / W.cSig)
    have h1 : (1 + a) * (1 + b) * (1 + εs) =
        1 + a + b + εs + (a * b + a * εs + b * εs + a * b * εs) := by linarith
    have ha4 : a ≤ 1 / 4 := ha.trans ha'
    have p1 : a * b ≤ 1 / 4 * b := mul_le_mul_of_nonneg_right ha4 hb0
    have p2 : a * εs ≤ 1 / 4 * εs := mul_le_mul_of_nonneg_right ha4 hεs.le
    have p3 : b * εs ≤ b * (1 / 16) := mul_le_mul_of_nonneg_left he hb0
    have p4 : a * b * εs ≤ 1 / 4 * b * (1 / 16) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha4 hb0) he hεs.le (by positivity)
    have h2 : a * b + a * εs + b * εs + a * b * εs ≤ b / 2 + εs / 2 := by linarith
    have h3 : (1 + T) * εs ≤ 2 * εs := by cas
    have h4 : (L.kAmpHold + 2 * L.kVarthetaHi + L.kSigmaEps + 2) * εs ≤ L.kCalGsharp * εs :=
      mul_le_mul_of_nonneg_right hdom hεs.le
    have h5 : 2 * εs ≤ L.kSigmaEps * εs := mul_le_mul_of_nonneg_right hS hεs.le
    nlinarith
  · have hl : (1 + 2 * εs * (1 + L.kAmpHold * εs) * (W.CSig / W.cSig)) * εs ≤ 1 / 8 := by nlinarith
    have hu : ((1 + L.kVarthetaHi * εs) * s) ^ 2 / 6 ≤ 1 / 96 := by
      have h1 : (1 + L.kVarthetaHi * εs) * s ≤ (5 / 4) * (1 / 16) :=
        mul_le_mul (by linarith) (hs.trans he) hs0 (by norm_num)
      have h0 : 0 ≤ (1 + L.kVarthetaHi * εs) * s := by positivity
      nlinarith
    have hr : (3 / 4) * (1 / 4) * (1 - 1 / 96) ≤
        (1 - kA * εs) * ϑ0 * (1 - ((1 + L.kVarthetaHi * εs) * s) ^ 2 / 6) := by
      have h1 : 3 / 4 ≤ 1 - kA * εs := by linarith
      have h2 : 1 - 1 / 96 ≤ 1 - ((1 + L.kVarthetaHi * εs) * s) ^ 2 / 6 := by linarith
      exact mul_le_mul (mul_le_mul h1 hϑ0 (by norm_num) (by linarith)) h2 (by norm_num)
        (mul_nonneg (by linarith) (by linarith))
    linarith

/-- From the angle bands of Step H (v), `cos φ_j ≥ 1 - kZeta2 εs` for every layer `j ≤ m` on the
window of stage `m`. -/
private theorem part_cos (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (hW : W.Valid) (hL : L.Valid) (hD : L.Dominates W P)
    (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) (hv : HoldAngles L P ε εs N1 k (Protocol.readout W P N1 k) (n
        + 2)) :
    ∀ t ∈ (Protocol.readout W P N1 k).Wwin (n + 2), ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 →
      1 - L.kZeta2 * εs ≤ Real.cos ((Protocol.readout W P N1 k).phi j t) := by
  set S := Protocol.readout W P N1 k
  intro t ht j hj hjm
  obtain ⟨-, hθ0, hψ, -⟩ := hv
  obtain ⟨h0lo, h0hi⟩ := hθ0 j hj hjm t ht
  obtain ⟨hψlo, hψhi⟩ := hψ t ht
  have hφ : S.phi j t = S.thetaPair 0 j t - S.psi t := by
    change S.phi j t = (if j = 0 then -S.psi t else S.phi j t) - (if (0 : ℕ) = 0 then -S.psi t else
        S.phi 0 t)
      - S.psi t
    rw [ite_eq_right (by omega), ite_eq_left rfl]; ring
  set δ := (L.kTheta0 + L.kPsi) * εs * P.sStar with hδ
  have habs : |S.phi j t| ≤ δ := by grind
  have hc := Real.one_sub_sq_div_two_le_cos (x := S.phi j t)
  have hsq : S.phi j t ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.1 habs).1 (abs_le.1 habs).2
  have hδ2 : δ ^ 2 / 2 ≤ L.kZeta2 * εs := by
    have hε1 : εs ≤ 1 := by linarith [hsmall.epss_le_half]
    have hsq0 : 0 ≤ ((L.kTheta0 + L.kPsi) * P.sStar) ^ 2 := sq_nonneg _
    have h2 : ((L.kTheta0 + L.kPsi) * P.sStar) ^ 2 * εs ≤ 2 * L.kZeta2 :=
      (mul_le_of_le_one_right hsq0 hε1).trans (by
        have h1 := hD.kZeta2_dom3
        have h2 := hL.kZetaLen_pos
        have h3 := hW.Cvth_gt
        linarith)
    have h3 : δ ^ 2 / 2 = ((L.kTheta0 + L.kPsi) * P.sStar) ^ 2 * εs * εs / 2 := by rw [hδ]; ring
    rw [h3]
    have := mul_le_mul_of_nonneg_right h2 hεs.le
    linarith
  linarith

/-- The hypotheses at stage `n + 2` that the three parts of Step H (vi) share. -/
structure Inputs (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) : Prop where
  /-- The kick, growth, covector, vorticity, tilt and integral windows obey their required
  separation inequalities. -/
  hW : W.Valid
  /-- Every stage-error coefficient in `L` is positive. -/
  hL : L.Valid
  /-- Each stage letter dominates the combinations of window, design and other stage constants
  collected by its estimate. -/
  hD : L.Dominates W P
  /-- The design cutoffs and profiles satisfy the required smoothness, support, symmetry and
  normalization conditions. -/
  hP : P.Admissible
  /-- The design kick range, first-stage steering rate and angle and integral scales fit the
  prescribed windows. -/
  hPW : P.Compatible W
  /-- The main error tolerance is positive. -/
  hε : 0 < ε
  /-- The main error tolerance is at most each of `1/4`, the initial tilt and `Ctl`. -/
  hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl
  /-- The stage error tolerance is positive. -/
  hεs : 0 < εs
  /-- The stage error is at most the main error and one half, and its products with the letters
  keep recovered bands inside assumed bands. -/
  hsmall : SmallEnough W L P ε εs
  /-- The schedule facts along the gradient scales of the protocol of record. -/
  hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma
  /-- The stage number `n+2` is at least two. -/
  hm : 2 ≤ n + 2
  /-- The setup of this stage, of index `n + 1`, has no default. -/
  hND : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
    (Protocol.protocolData W.CS P N1 k).th
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 2 - 1))
  /-- Hypothesis (H) at stage `n + 2`. -/
  hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 2)
  /-- The protocol runs stage index `n + 1` on `[t_in(n + 2), t_b(n + 2))`. -/
  hidx : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn (n + 2)) ((Protocol.readout W P N1 k).tB
      (n + 2)),
    Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n + 2 - 1
  /-- The exact part and the box form of Step G along every member of the kick family. -/
  hG : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) → ∀ t' : ℝ,
    GrowthExact W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) t' ∧
      GrowthBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) t'
  /-- The hit of Step G in box form along every member of the kick family. -/
  hGhit : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) →
    GrowthHitBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2)
  /-- Step B in box form along every member of the kick family. -/
  hB : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) → ∀ t' : ℝ,
    BlendBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) t'
  /-- The gain of the blend along every member of the kick family. -/
  hBg : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) → ∀ t' : ℝ,
    BlendGain W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) t'
  /-- Step S along every member of the kick family. -/
  hS : ∀ lam t' : ℝ,
    SteerPrescription W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) lam t'
  /-- Lemma 4.13 along every member of the kick family. -/
  h13 : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) → ∀ t' : ℝ,
    OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) t'
  /-- Lemma 4.14 along every member of the kick family. -/
  h14 : ∀ lam t' : ℝ,
    SteerReduction W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) lam t'
  /-- The closure of stage `n + 2`. -/
  hclo : Closure W L P ε εs N1 k (n + 2)
  /-- The landing root of stage `n + 2` and the signs of its landing function. -/
  hroot : Root W L P εs N1 k (n + 2)
  /-- Step H (ii) at stage `n + 2`. -/
  hii : HoldOlderLayers W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 2)
  /-- Step H (v) at stage `n + 2`. -/
  hv : HoldAngles L P ε εs N1 k (Protocol.readout W P N1 k) (n + 2)

/-- A kick in `[0, λ_max]` of the readout at stage `n + 2` is in the kick range of the setup of
index `n + 1`. -/
private theorem lam_mem_stageSetup (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) {lam : ℝ} (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2))) :
    lam ∈ Icc 0
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax := by
  refine ⟨hlam.1, ?_⟩
  change lam ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).lamMax
  rw [← Skeleton.ReadoutDict.readout_lamMax_succ W P N1 k (n + 1)]
  exact hlam.2

/-- At the landing kick `λ_{n+2}`, hypothesis (H) at stage `n + 2` holds for the family readout,
and the bootstrap (J) of the readout holds at `t_b`. -/
private theorem family_hypH_bootBJ (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (h : Inputs W L P ε εs N1 k n) :
    hypH W L P ε εs N1 k
        (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2)))
        (n + 2) ∧
      BootBJ W (Protocol.readout W P N1 k) (n + 2) ((Protocol.readout W P N1 k).tB (n + 2)) := by
  obtain ⟨hW, -, -, hP, -, -, -, -, hsmall, hsched, -, hND, hH, hidx, -, hGhit, -, -, -, -, -,
      hclo, hroot, -, -⟩ := h
  set S := Protocol.readout W P N1 k
  obtain ⟨_, _, _, _, _, hord⟩ :=
    Skeleton.StageAux.ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  have hlam : S.lam (n + 2) ∈ Icc 0 (S.lamMax P N1 k (n + 2)) := hroot.2.2.2.2.1.1
  have htInlt : S.tIn (n + 2) < S.tB (n + 2) :=
    lt_of_le_of_lt (hord.1.trans hord.2.1) (hord.2.2.1.trans hord.2.2.2)
  have hHR := Skeleton.StageAux.HypHTransport.hypH_familyReadout_of_readout W L P ε εs N1 k
    (by omega : 1 ≤ n + 2) (S.lam (n + 2)) (hidx _ ⟨le_rfl, htInlt⟩)
    (Skeleton.StageAux.HypHTransport.one_le_tIn W L P ε εs N1 k hH) hH
  exact ⟨hHR, Skeleton.StageAux.ClosureGlue.bootB_J_tB_family W L P ε εs N1 k n hW hP hsmall
    hsched hND hH hHR hclo hroot (hGhit (S.lam (n + 2)) hlam)⟩

/-- The part of Step H (vi) for the first and the older layers: `|ζ_1| = 1`, and for `j ≤ m - 1` the
sign of `Θ_j`, the band of `P_j`, the length band of `ζ_j`, its vertical component above
`1 - kZeta2 εs` and the floor of `A_j`. -/
private theorem part_old (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (h : Inputs W L P ε εs N1 k n) :
    (∀ t ∈ (Protocol.readout W P N1 k).Wwin (n + 2), ‖(Protocol.readout W P N1 k).zeta 1 t‖ = 1) ∧
    ∀ t ∈ (Protocol.readout W P N1 k).Wwin (n + 2), ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 - 1 →
      ((Protocol.readout W P N1 k).Theta j t < 0 ∧
        (N P N1 j ^ (-(7 : ℝ) / 8) ≤ (Protocol.readout W P N1 k).Pamp j t ∧
          (Protocol.readout W P N1 k).Pamp j t ≤
            Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) *
              N P N1 j ^ (-(7 : ℝ) / 8)) ∧
        1 - L.kZetaLen * εs ≤ ‖(Protocol.readout W P N1 k).zeta j t‖ ∧
        (1 - L.kZetaLen * εs) * N P N1 j ^ beta ≤ (Protocol.readout W P N1 k).Aamp P N1 j t) ∧
      1 - L.kZeta2 * εs ≤ ((Protocol.readout W P N1 k).zeta j t) 1 ∧
      ‖(Protocol.readout W P N1 k).zeta j t‖ ≤ 3 / 2 + L.kZetaLen * εs := by
  obtain ⟨hHR, hJ⟩ := family_hypH_bootBJ W L P ε εs N1 k n h
  obtain ⟨hW, hL, hD, hP, -, hε, hεle, hεs, hsmall, hsched, hm, hND, hH, -, -, -, -, -, -,
      h13, -, hclo, hroot, hii, -⟩ := h
  set S := Protocol.readout W P N1 k
  obtain ⟨_, _, _, _, _, hord⟩ :=
    Skeleton.StageAux.ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  have hord3 : S.tIn (n + 2) ≤ S.tA (n + 2) ∧ S.tA (n + 2) ≤ S.tOne (n + 2) ∧
      S.tOne (n + 2) ≤ S.tB (n + 2) := ⟨hord.1, hord.2.1, (hord.2.2.1.trans hord.2.2.2).le⟩
  have hW' : S.tIn (n + 2) ≤ S.tB (n + 2) := hord3.1.trans (hord3.2.1.trans hord3.2.2)
  have hε4 : ε ≤ 1 / 4 := (hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hHH := hH.1
  have hclkl : SchedClockLaw W P N1 S.sigma (n + 2 - 1) :=
    Skeleton.StageAux.GenSchedGlue.clockLaw_of_hypH W L P εs N1 k hHH
  obtain ⟨-, -, hS3, -, _, -, -, -, -, -, -, -, -, -, hS15⟩ := hsched (n + 2) hclkl
  have hNpos : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 → 0 < N P N1 j := fun j hj hjm ↦
    lt_trans zero_lt_one (sched_S15.one_lt_N hS15 hj hjm)
  obtain ⟨H, _, _, _, _, hN⟩ :=
    Skeleton.StageAux.ClosureGlue.stage_setup_kit W L P ε εs N1 k n hW hP hsmall hsched hH
  have hlam : S.lam (n + 2) ∈ Icc 0 (S.lamMax P N1 k (n + 2)) := hroot.2.2.2.2.1.1
  have hlam' : S.lam (n + 2) ∈
      Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax :=
    lam_mem_stageSetup W P N1 k n hlam
  have hsol := Skeleton.StageAux.FamilyWindow.solvesOn_family_protocolData W hP N1 k (n + 1) hN
    H.Gam_nonneg H.Lam_nonneg H.blend_nonneg hND hlam'
  have hAt : FamilyAtLam W P N1 k (n + 2) := hroot.2.2.2.2.2.2
  have hbootR := (hclo (S.lam (n + 2)) hlam).1
  have h13d := (h13 (S.lam (n + 2)) hlam (S.tB (n + 2))).2.2.2 hm hJ hHR hbootR
  have hold_zeta2 : ∀ t ∈ S.Wwin (n + 2), ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 - 1 →
      1 - L.kZeta2 * εs ≤ (S.zeta j t) 1 := by
    intro t ht j hj hjm
    obtain ⟨-, -, -, -, hchart, -⟩ := h13d t ht
    have h := hchart j hj hjm
    rwa [Skeleton.StageAux.FamilyAtLam.atLam_zeta_eq hAt ht hj (by omega)] at h
  have hbase : ∀ t ∈ S.Wwin (n + 2), ‖S.zeta 1 t‖ = 1 := by
    intro t ht
    have hw : ∀ {s : ℝ}, s ∈ S.Wwin (n + 2) →
        s ∈ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1))
          (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) (n + 1)) := fun hs ↦ hs
    have h0 : ‖(Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2))).zeta 1
        (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1))‖ = 1 := by
      have := hHH.rigid_base (S.tIn (n + 2)) ⟨?_, le_rfl⟩
      · rw [← Skeleton.StageAux.FamilyAtLam.atLam_zeta_eq hAt ⟨le_rfl, hW'⟩ (le_refl 1) (by omega)]
          at this
        exact this
      · have htimes := hHH.times
        have hchain : ∀ d : ℕ, 1 + d ≤ n + 2 → S.tIn 1 ≤ S.tIn (1 + d) := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            obtain ⟨a, b, c, e⟩ := htimes (1 + d) (by omega) (by omega)
            rw [show 1 + (d + 1) = 1 + d + 1 by omega, ← e]
            linarith [ih (by omega)]
        have := hchain (n + 1) (by omega)
        rwa [show 1 + (n + 1) = n + 2 by omega] at this
    have h := Skeleton.StageAux.ReadoutRates.norm_zeta_one_eq_one W P N1 k (S.lam (n + 2)) hsol
        h0 (hw ht)
    rwa [Skeleton.StageAux.FamilyAtLam.atLam_zeta_eq hAt ht (le_refl 1) (by omega)] at h
  have hz : ∀ t ∈ S.Wwin (n + 2), ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 - 1 → S.zeta j t ≠ 0 := by
    intro t ht j hj hjm h0
    have h := hold_zeta2 t ht j hj hjm
    rw [h0] at h
    simp at h
    linarith [hsmall.chart_window, hW.zeta2Lo_pos]
  have hhold : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 - 1 →
      0 ≤ L.kLogPHold * εs * S.sTilt P N1 k j ∧ L.kLogPHold * εs * S.sTilt P N1 k j ≤ ε := by
    intro j hj hjm
    have hK : 0 ≤ L.kLogPHold * εs := mul_nonneg hL.kLogPHold_pos.le hεs.le
    rcases Nat.lt_or_ge j 2 with hj1 | hj2
    · have : j = 1 := by omega
      subst this
      have hs1 : S.sTilt P N1 k 1 = P.sStar := by rfl
      rw [hs1]
      exact ⟨mul_nonneg hK hP.sStar_pos.le, hsmall.logPHold_eps1⟩
    · obtain ⟨hs0, hs1, -⟩ := hS3.1 j hj2 (by omega)
      refine ⟨mul_nonneg hK hs0.le, ?_⟩
      have h1 : L.kLogPHold * εs ≤ 1 := hsmall.logPHold_eps
      calc L.kLogPHold * εs * S.sTilt P N1 k j ≤ 1 * S.sTilt P N1 k j :=
            mul_le_mul_of_nonneg_right h1 hs0.le
        _ ≤ εs := by rw [one_mul]; exact hs1
        _ ≤ ε := hsmall.epss_le_eps
  have hold := old_from_ii W L P ε εs N1 k S (n + 2) hm hL hεs.le hε4 hsmall hii hH
    hNpos
    hhold hW' hz
  have hold_len_hi : ∀ t ∈ S.Wwin (n + 2), ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 - 1 →
      ‖S.zeta j t‖ ≤ 3 / 2 + L.kZetaLen * εs := by
    intro t ht j hj hjm
    rcases Nat.lt_or_ge j 2 with hj1 | hj2
    · have : j = 1 := by omega
      subst this
      rw [hbase t ht]
      have : 0 ≤ L.kZetaLen * εs := mul_nonneg hL.kZetaLen_pos.le hεs.le
      linarith
    obtain ⟨-, hrho, -, -⟩ := hii
    obtain ⟨-, hρt⟩ := hrho j hj hjm
    obtain ⟨-, hincr, -, -, -, -, -, -, -, -⟩ := hρt t ht
    obtain ⟨-, hanc⟩ := hHH.rho_anchor j hj (by omega)
    change S.rho j (S.tB j) ≤ Real.log (3 / 2) + L.kRhoLand * εs at hanc
    have hsj := (hS3.1 j hj2 (by omega)).2.1
    have hρ : S.rho j t ≤ Real.log (3 / 2) + (L.kRhoLand + L.kRhoIncr) * εs := by
      have h1 : L.kRhoIncr * S.sTilt P N1 k j ≤ L.kRhoIncr * εs :=
        mul_le_mul_of_nonneg_left hsj hL.kRhoIncr_pos.le
      linarith
    have hz0 : 0 < ‖S.zeta j t‖ := norm_pos_iff.2 (hz t ht j hj hjm)
    have h2 : ‖S.zeta j t‖ = Real.exp (S.rho j t) := by
      change ‖S.zeta j t‖ = Real.exp (Real.log ‖S.zeta j t‖); rw [Real.exp_log hz0]
    rw [h2]
    have hx0 : 0 ≤ (L.kRhoLand + L.kRhoIncr) * εs :=
      mul_nonneg (add_pos hL.kRhoLand_pos hL.kRhoIncr_pos).le hεs.le
    have h3 : Real.exp (S.rho j t) ≤ (3 / 2) * Real.exp ((L.kRhoLand + L.kRhoIncr) * εs) := by
      calc Real.exp (S.rho j t) ≤ Real.exp (Real.log (3 / 2) + (L.kRhoLand + L.kRhoIncr) * εs) :=
            Real.exp_le_exp.2 hρ
        _ = (3 / 2) * Real.exp ((L.kRhoLand + L.kRhoIncr) * εs) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
    have h4 : Real.exp ((L.kRhoLand + L.kRhoIncr) * εs) ≤ 1 + 2 * ((L.kRhoLand + L.kRhoIncr) *
        εs) := by
      have hx : (L.kRhoLand + L.kRhoIncr) * εs ≤ 1 / 2 := by
        have h1 := hsmall.zetaLen_small
        have h2 : L.kRhoIncr ≤ max L.kRhoIncr (L.kRhoRate * W.CS) := le_max_left _ _
        nlinarith [hεs.le]
      have := Real.add_one_le_exp (-((L.kRhoLand + L.kRhoIncr) * εs))
      have hmul : Real.exp ((L.kRhoLand + L.kRhoIncr) * εs) *
          Real.exp (-((L.kRhoLand + L.kRhoIncr) * εs)) = 1 := by cas
      nlinarith
    have hdom' : 3 * (L.kRhoLand + L.kRhoIncr) ≤ L.kZetaLen := by
      have h1 := (le_max_right _ _).trans hD.kZetaLen_dom2
      have h2 : L.kRhoIncr ≤ max L.kRhoIncr (L.kRhoRate * W.CS) := le_max_left _ _
      linarith
    have h6 : 3 * (L.kRhoLand + L.kRhoIncr) * εs ≤ L.kZetaLen * εs :=
      mul_le_mul_of_nonneg_right hdom' hεs.le
    linarith
  refine ⟨hbase, fun t ht j hj hjm ↦ ?_⟩
  exact ⟨hold t ht j hj hjm, hold_zeta2 t ht j hj hjm, hold_len_hi t ht j hj hjm⟩

/-- The vertical component `1 - kZeta2 εs ≤ ζ_{m,1}` of the newest layer on the stage window. Before
`t₁` it comes from `|ζ_m| cos δ ≤ ζ_{m,1}` with `|φ_m| ≤ δ = (kTheta0 + kPsi) εs s*` and the length
floor `hlen`; on the steer from the reduction (R0) under the narrow band `bootBS_rec`. -/
private theorem new_zeta2 (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (h : Inputs W L P ε εs N1 k n)
    (hlen : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 2))
      ((Protocol.readout W P N1 k).tOne (n + 2)),
        1 - L.kZetaLen * εs ≤ ‖(Protocol.readout W P N1 k).zeta (n + 2) t‖) :
    ∀ t ∈ (Protocol.readout W P N1 k).Wwin (n + 2),
      1 - L.kZeta2 * εs ≤ ((Protocol.readout W P N1 k).zeta (n + 2) t) 1 := by
  obtain ⟨hHR, hJ⟩ := family_hypH_bootBJ W L P ε εs N1 k n h
  obtain ⟨hW, hL, hD, hP, -, -, hεle, hεs, hsmall, hsched, hm, hND, hH, -, -, -, hB, -,
      hS, h13, h14, hclo, hroot, -, hv⟩ := h
  set S := Protocol.readout W P N1 k
  obtain ⟨hσ, _, hs, _, _, hord⟩ :=
    Skeleton.StageAux.ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  have hord3 : S.tIn (n + 2) ≤ S.tA (n + 2) ∧ S.tA (n + 2) ≤ S.tOne (n + 2) ∧
      S.tOne (n + 2) ≤ S.tB (n + 2) := ⟨hord.1, hord.2.1, (hord.2.2.1.trans hord.2.2.2).le⟩
  have hε4 : ε ≤ 1 / 4 := (hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  obtain ⟨H, _, _, _, _, hN⟩ :=
    Skeleton.StageAux.ClosureGlue.stage_setup_kit W L P ε εs N1 k n hW hP hsmall hsched hH
  have hlam : S.lam (n + 2) ∈ Icc 0 (S.lamMax P N1 k (n + 2)) := hroot.2.2.2.2.1.1
  have hsol := Skeleton.StageAux.FamilyWindow.solvesOn_family_protocolData W hP N1 k (n + 1) hN
    H.Gam_nonneg H.Lam_nonneg H.blend_nonneg hND (lam_mem_stageSetup W P N1 k n hlam)
  have hAt : FamilyAtLam W P N1 k (n + 2) := hroot.2.2.2.2.2.2
  intro t ht
  set Rm := Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2))
  rcases lt_or_ge t (S.tOne (n + 2)) with hte | hts
  · obtain ⟨-, hθ0, hψ, -⟩ := hv
    obtain ⟨h0lo, h0hi⟩ := hθ0 (n + 2) (by omega) le_rfl t ht
    obtain ⟨hψlo, hψhi⟩ := hψ t ht
    have hφ : S.phi (n + 2) t = S.thetaPair 0 (n + 2) t - S.psi t := by
      change S.phi (n + 2) t = (if n + 2 = 0 then -S.psi t else S.phi (n + 2) t) -
        (if (0 : ℕ) = 0 then -S.psi t else S.phi 0 t) - S.psi t
      rw [ite_eq_right (by omega), ite_eq_left rfl]; ring
    set δ := (L.kTheta0 + L.kPsi) * εs * P.sStar with hδ
    have habs : |S.phi (n + 2) t| ≤ δ := by
      rw [hφ, abs_le]
      constructor <;> linarith
    have hδ1 : δ ≤ 1 := by
      have h1 : L.kTheta0 * εs ≤ ε := hsmall.theta0_eps
      have h2 : L.kPsi * εs ≤ ε := hsmall.psi_eps
      have : δ = (L.kTheta0 * εs + L.kPsi * εs) * P.sStar := by rw [hδ]; ring
      rw [this]
      have hsum : L.kTheta0 * εs + L.kPsi * εs ≤ 1 := by linarith
      have : (L.kTheta0 * εs + L.kPsi * εs) * P.sStar ≤ 1 * 1 :=
        mul_le_mul hsum hP.sStar_lt_one.le hP.sStar_pos.le zero_le_one
      linarith
    have hδπ : δ ≤ Real.pi := by linarith [Real.pi_gt_three]
    have htW : t ∈ Icc (S.tIn (n + 2)) (S.tB (n + 2)) := ht
    have hz := Skeleton.StageAux.Bridge.familyReadout_zeta_eq W P N1 k (S.lam (n + 2))
      (by rw [← Skeleton.StageAux.Bridge.readout_tIn_succ W P N1 k (n + 1),
        ← Skeleton.StageAux.Bridge.readout_tB_succ W P N1 k (n + 1)]; exact ⟨htW.1, htW.2⟩)
      (Fin.last (n + 1))
    have hφR := Skeleton.StageAux.Bridge.familyReadout_phi_eq W P N1 k (S.lam (n + 2))
      (by rw [← Skeleton.StageAux.Bridge.readout_tIn_succ W P N1 k (n + 1),
        ← Skeleton.StageAux.Bridge.readout_tB_succ W P N1 k (n + 1)]; exact ⟨htW.1, htW.2⟩)
      (Fin.last (n + 1))
    simp only [Fin.val_last] at hz hφR
    have hmem := hsol.mem t (by
      obtain ⟨e0, -, -, e3, -⟩ := Skeleton.StageAux.Bridge.stage_times_eq
        (Protocol.protocolData W.CS P N1 k) (n + 1)
      rw [← e0, ← e3, ← Skeleton.StageAux.Bridge.readout_tIn_succ W P N1 k (n + 1),
        ← Skeleton.StageAux.Bridge.readout_tB_succ W P N1 k (n + 1)]
      exact ⟨htW.1, htW.2⟩)
    have hz2 : 0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1
        k) (n + 1)).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th (S.lam
              (n + 2)) t)
        (Fin.last (n + 1))) 1 :=
      lt_of_le_of_lt H.thresholds.z2 ((hmem (Fin.last (n + 1))).2.2 (by simp))
    have hφ' : |Real.arcsin ((Readings.ehat (Protocol.Readout.stageOut (Protocol.protocolData
        W.CS P N1 k) (n + 1)).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th (S.lam
              (n + 2)) t)
        (Fin.last (n + 1))) 0)| ≤ δ := by
      rw [← hφR, Skeleton.StageAux.FamilyAtLam.atLam_phi_eq hAt htW (by omega) le_rfl]; exact habs
    have hineq := Skeleton.StageAux.Angles.norm_mul_cos_le_zeta_two _ _ (Fin.last (n + 1)) hz2
        hφ' hδπ
    rw [← hz] at hineq hz2
    rw [Skeleton.StageAux.FamilyAtLam.atLam_zeta_eq hAt htW (by omega) le_rfl] at hineq
    have hlen := hlen t ⟨ht.1, hte.le⟩
    have hcosδ : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
    have hc0 : 0 ≤ 1 - δ ^ 2 / 2 := by
      have : δ ^ 2 ≤ 1 := by nlinarith
      linarith
    calc 1 - L.kZeta2 * εs ≤ (1 - L.kZetaLen * εs) * (1 - δ ^ 2 / 2) := by rw [hδ]; exact
        (letters_chart W L P ε εs hW hL hD hεs.le hsmall)
      _ ≤ ‖S.zeta (n + 2) t‖ * Real.cos δ := mul_le_mul hlen hcosδ hc0 (norm_nonneg _)
      _ ≤ _ := hineq
  obtain ⟨hctrlR, -⟩ := Skeleton.StageAux.ClosureGlue.controls_of_head_family W L P ε εs N1 k
    n hW hP hsmall hsched hND hH hclo hroot
  have hhyp := Skeleton.StageAux.ClosureGlue.steerReductionHyp_selected W L P ε εs N1 k (n + 2)
    (S.tB (n + 2)) hroot ⟨hsmall, hε4, hm, hHR, hclo, hB (S.lam (n + 2)) hlam, hS (S.lam (n + 2)),
      h13 (S.lam (n + 2)) hlam, hJ, hctrlR, hord3, hs.1.le, hσ, ⟨hord3.2.2, le_rfl⟩⟩
  have hrec : bootBS_rec L εs Rm (n + 2) (S.tB (n + 2)) := by
    intro s hs'
    obtain ⟨-, -, hsteer⟩ := hclo (S.lam (n + 2)) hlam
    obtain ⟨-, hrel, -, -, -, -, -, -, -, hOm, -⟩ := hsteer s hs'
    have hχ1 : 0 ≤ chiOne Rm (n + 2) := norm_nonneg _
    have hK : 0 ≤ L.kChi * εs := mul_nonneg hL.kChi_pos.le hεs.le
    have hKO : 0 ≤ L.kOmegaPrev * εs := mul_nonneg hL.kOmegaPrev_pos.le hεs.le
    have hKχ : 0 ≤ L.kChi * εs * chiOne Rm (n + 2) := mul_nonneg hK hχ1
    have hKσ : 0 ≤ L.kOmegaPrev * εs * (Protocol.readout W P N1 k).sigma (n + 1) :=
      mul_nonneg hKO hσ.le
    refine ⟨?_, ?_, ?_⟩
    · change _ ≤ ‖_‖
      have h1 := hrel.1
      change (1 - L.kChi * εs) * chiOne Rm (n + 2) ≤ ‖_‖ at h1
      have e : (1 - 2 * L.kChi * εs) * chiOne Rm (n + 2) =
          (1 - L.kChi * εs) * chiOne Rm (n + 2) - L.kChi * εs * chiOne Rm (n + 2) := by ring
      rw [e]; linarith
    · change ‖_‖ ≤ _
      have h1 := hrel.2
      change ‖_‖ ≤ (3 / 2 + L.kChi * εs) * chiOne Rm (n + 2) at h1
      have e : (3 / 2 + 2 * L.kChi * εs) * chiOne Rm (n + 2) =
          (3 / 2 + L.kChi * εs) * chiOne Rm (n + 2) + L.kChi * εs * chiOne Rm (n + 2) := by ring
      rw [e]; linarith
    · change -(2 * L.kOmegaPrev * εs) ≤ Rm.Omega (n + 1) s / (Protocol.readout W P N1 k).sigma
        (n + 1)
      rw [le_div_iff₀ hσ]
      have h1 := hOm.1
      change -(L.kOmegaPrev * εs) * (Protocol.readout W P N1 k).sigma (n + 1) ≤ Rm.Omega (n +
          1) s at h1
      have e : -(2 * L.kOmegaPrev * εs) * (Protocol.readout W P N1 k).sigma (n + 1) =
          -(L.kOmegaPrev * εs) * (Protocol.readout W P N1 k).sigma (n + 1) -
            L.kOmegaPrev * εs * (Protocol.readout W P N1 k).sigma (n + 1) := by ring
      rw [e]; linarith
  have hR0 := (h14 (S.lam (n + 2)) (S.tB (n + 2))).1 hhyp hrec t ⟨hts, ht.2⟩
  have h := hR0.2.2.2.2.1
  rwa [Skeleton.StageAux.FamilyAtLam.atLam_zeta_eq hAt ht (by omega) le_rfl] at h

/-- The part of Step H (vi) for the newest layer `m` on the window of the stage: the length band and
vertical component of `ζ_m`, `Θ_m < 0`, the upper bound on `P_m`, and after `t_a` the lower bounds
on `P_m` and `A_m`. Growth and blend come from the boxes along the member at the root, and the steer
from `new_steer`. -/
private theorem part_new (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (h : Inputs W L P ε εs N1 k n) :
    ∀ t ∈ (Protocol.readout W P N1 k).Wwin (n + 2),
      (1 - L.kZetaLen * εs ≤ ‖(Protocol.readout W P N1 k).zeta (n + 2) t‖ ∧
        ‖(Protocol.readout W P N1 k).zeta (n + 2) t‖ ≤ 3 / 2 + L.kZetaLen * εs) ∧
      1 - L.kZeta2 * εs ≤ ((Protocol.readout W P N1 k).zeta (n + 2) t) 1 ∧
      (Protocol.readout W P N1 k).Theta (n + 2) t < 0 ∧
      (Protocol.readout W P N1 k).Pamp (n + 2) t ≤
        Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) *
          N P N1 (n + 2) ^ (-(7 : ℝ) / 8) ∧
      ((Protocol.readout W P N1 k).tA (n + 2) ≤ t →
        N P N1 (n + 2) ^ (-(7 : ℝ) / 8) ≤ (Protocol.readout W P N1 k).Pamp (n + 2) t ∧
        (1 - L.kZetaLen * εs) * N P N1 (n + 2) ^ beta ≤ (Protocol.readout W P N1 k).Aamp P N1 (n
            + 2) t) := by
  have hz2 := new_zeta2 W L P ε εs N1 k n h
  obtain ⟨hHR, hJ⟩ := family_hypH_bootBJ W L P ε εs N1 k n h
  obtain ⟨hW, hL, hD, hP, -, hε, -, hεs, hsmall, hsched, hm, hND, hH, hidx, hG, -, hB, hBg,
      -, -, -, hclo, hroot, -, -⟩ := h
  set S := Protocol.readout W P N1 k
  obtain ⟨hσ, _, hs, _, _, hord⟩ :=
    Skeleton.StageAux.ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  have hord3 : S.tIn (n + 2) ≤ S.tA (n + 2) ∧ S.tA (n + 2) ≤ S.tOne (n + 2) ∧
      S.tOne (n + 2) ≤ S.tB (n + 2) := ⟨hord.1, hord.2.1, (hord.2.2.1.trans hord.2.2.2).le⟩
  have hHH := hH.1
  have hclkl : SchedClockLaw W P N1 S.sigma (n + 2 - 1) :=
    Skeleton.StageAux.GenSchedGlue.clockLaw_of_hypH W L P εs N1 k hHH
  obtain ⟨-, -, hS3, -, hS5, -, -, -, -, -, -, -, -, -, hS15⟩ := hsched (n + 2) hclkl
  have hNpos : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 → 0 < N P N1 j := fun j hj hjm ↦
    lt_trans zero_lt_one (sched_S15.one_lt_N hS15 hj hjm)
  obtain ⟨H, hΓinp, h1b, htinthor, hHor, hN⟩ :=
    Skeleton.StageAux.ClosureGlue.stage_setup_kit W L P ε εs N1 k n hW hP hsmall hsched hH
  have hlam : S.lam (n + 2) ∈ Icc 0 (S.lamMax P N1 k (n + 2)) := hroot.2.2.2.2.1.1
  have hlam' : S.lam (n + 2) ∈
      Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax :=
    lam_mem_stageSetup W P N1 k n hlam
  have hsol := Skeleton.StageAux.FamilyWindow.solvesOn_family_protocolData W hP N1 k (n + 1) hN
    H.Gam_nonneg H.Lam_nonneg H.blend_nonneg hND hlam'
  have hPa : S.Pamp (n + 2) (S.tA (n + 2)) = N P N1 (n + 2) ^ (-(7 : ℝ) / 8) := by
    have hNgt : 1 < N P N1 (n + 2) := sched_S15.one_lt_N hS15 (by omega) le_rfl
    have hlow := Skeleton.StageAux.SelectedSteer.growthAmp_tin_lt_target W P N1 k (n := n + 1)
      (by omega) hNgt
    have hmax : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n +
        1)).inp.lamMax := by grind
    have hAB : S.tA (n + 2) < S.tB (n + 2) := lt_of_le_of_lt hord.2.1 (hord.2.2.1.trans hord.2.2.2)
    have hidx' : ∀ t ∈ Icc (S.tIn (n + 2)) (S.tA (n + 2)),
        Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n + 1 :=
      fun t ht ↦ hidx t ⟨ht.1, lt_of_le_of_lt ht.2 hAB⟩
    have h := (Skeleton.StageAux.SelectedSteer.Pamp_hits W P N1 k (n + 1) H hND h1b hmax hlow
        hidx').1
    rw [h]
    change (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).target = _
    rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
    change N P N1 (n + 1 + 1) ^ (beta - 1) = _
    rw [show beta - 1 = -(7 : ℝ) / 8 by delta beta; norm_num]
  have hAt : FamilyAtLam W P N1 k (n + 2) := hroot.2.2.2.2.2.2
  have hbootR := (hclo (S.lam (n + 2)) hlam).1
  have hAamp : ∀ t, S.Aamp P N1 (n + 2) t = N P N1 (n + 2) * ‖S.zeta (n + 2) t‖ * S.Pamp (n + 2)
      t := by
    intro t
    change (if n + 2 = 0 then P.A0 else _) = _
    rw [ite_eq_right (by omega)]
  have hsteer := new_steer W L P ε εs N1 k (n + 2) hm hL hD hε.le hεs.le
    hsmall.gainAll_small hclo hroot hord3 (hNpos _ (by omega) le_rfl)
    hPa hAamp
  have hearly : ∀ t ∈ Icc (S.tIn (n + 2)) (S.tOne (n + 2)),
      (S.Theta (n + 2) t < 0 ∧
      S.Pamp (n + 2) t ≤ Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) *
        N P N1 (n + 2) ^ (-(7 : ℝ) / 8) ∧
      (S.tA (n + 2) ≤ t → N P N1 (n + 2) ^ (-(7 : ℝ) / 8) ≤ S.Pamp (n + 2) t)) ∧
      (1 - L.kZetaLen * εs ≤ ‖S.zeta (n + 2) t‖ ∧ ‖S.zeta (n + 2) t‖ ≤ 3 / 2 + L.kZetaLen * εs)
          := by
    set Rm := Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2)) with hRm
    obtain ⟨hctrlR, hgctrlR⟩ := Skeleton.StageAux.ClosureGlue.controls_of_head_family W L P ε εs
        N1 k
      n hW hP hsmall hsched hND hH hclo hroot
    have hAB : S.tA (n + 2) ≤ S.tB (n + 2) := hord3.2.1.trans hord3.2.2
    have h1B : S.tOne (n + 2) ≤ S.tB (n + 2) := hord3.2.2
    have hJa := Skeleton.StageAux.ClosureGlue.bootB_J_mono W S (n + 2) hJ hord3.1 hAB
    have hJ1 := Skeleton.StageAux.ClosureGlue.bootB_J_mono W S (n + 2) hJ (hord3.1.trans
        hord3.2.1) h1B
    have hGbox := (hG (S.lam (n + 2)) hlam (S.tA (n + 2))).2 hm hJa hHR
      (Skeleton.StageAux.HypHTransport.bootB_mono hbootR hAB) hgctrlR
    have hsub : ∀ t ∈ Icc (S.tA (n + 2)) (S.tOne (n + 2)),
        |Rm.phi (n + 2 - 1) t| ≤ blendScale W * S.sTilt P N1 k (n + 2) ∧
          |Rm.Omega (n + 2 - 1) t| ≤ blendScale W * S.sigma (n + 2 - 1) := by
      intro t ht
      obtain ⟨hφ, hΩ, -⟩ := (hclo (S.lam (n + 2)) hlam).2.1 t ht
      have hstrict := hsmall.blend_strict
      exact ⟨hφ.trans (mul_le_mul_of_nonneg_right hstrict.le hs.1.le),
        hΩ.trans (mul_le_mul_of_nonneg_right hstrict.le hσ.le)⟩
    have htrack := (hB (S.lam (n + 2)) hlam (S.tOne (n + 2))).2.2.1 hm hJ1 hHR
      (Skeleton.StageAux.HypHTransport.bootB_mono hbootR h1B) hord3.2.1
          le_rfl hsub
    have hchartAll : ∀ t ∈ Icc (S.tIn (n + 2)) (S.tB (n + 2)), ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
        0 < (Rm.zeta j t) 1 := by
      intro t ht j hj1 hjn
      have h := ((hbootR.2 t ht).2.1 j hj1 (by omega)).2.2
      exact lt_trans (by norm_num) h
    have hmonoG : MonotoneOn (Rm.Pamp (n + 2)) (Icc (S.tIn (n + 2)) (S.tA (n + 2))) := by
      refine new_Pamp_monotone W P N1 k (S.lam (n + 2)) hsol
        (le_of_eq (Skeleton.StageAux.Bridge.readout_tIn_succ W P N1 k (n + 1)).symm)
        (by rw [← Skeleton.StageAux.Bridge.readout_tB_succ W P N1 k (n + 1)]; exact hAB) ?_ ?_
      · intro t ht i hi
        exact hchartAll t ⟨ht.1.le, ht.2.le.trans hAB⟩ (i.val + 1) (by omega) (by omega)
      · intro t ht
        obtain ⟨-, -, -, -, -, -, -, -, -, ha, -, -, -, -, -, -, -, -, -, -, -, hΩ⟩ :=
          hGbox.1 t ⟨ht.1.le, ht.2.le⟩
        exact ⟨ha, hΩ.le⟩
    have hmonoB : MonotoneOn (Rm.Pamp (n + 2)) (Icc (S.tA (n + 2)) (S.tOne (n + 2))) := by
      refine new_Pamp_monotone W P N1 k (S.lam (n + 2)) hsol
        (by rw [Skeleton.StageAux.Bridge.readout_tIn_succ W P N1 k (n + 1)] at hord3; exact hord3.1)
        (by rw [← Skeleton.StageAux.Bridge.readout_tB_succ W P N1 k (n + 1)]; exact h1B) ?_ ?_
      · intro t ht i hi
        exact hchartAll t ⟨hord3.1.trans ht.1.le, ht.2.le.trans h1B⟩ (i.val + 1) (by omega) (by
            linarith)
      · intro t ht
        obtain ⟨ha, -, -, hΩ, -⟩ := htrack t ⟨ht.1.le, ht.2.le⟩
        exact ⟨ha, hΩ.le⟩
    have hPaR : Rm.Pamp (n + 2) (S.tA (n + 2)) = N P N1 (n + 2) ^ (-(7 : ℝ) / 8) := by
      rw [Skeleton.StageAux.FamilyAtLam.atLam_Pamp_eq hAt ⟨hord3.1, hAB⟩ (by omega) le_rfl]
      exact hPa
    have hgain : Real.log (Rm.Pamp (n + 2) (S.tOne (n + 2)) / Rm.Pamp (n + 2) (S.tA (n + 2))) ≤
        1 + L.kBlendGain * εs :=
      ((hBg (S.lam (n + 2)) hlam (S.tOne (n + 2))) hm hJ1 hHR
        (Skeleton.StageAux.HypHTransport.bootB_mono hbootR h1B) hord3.2.1 le_rfl
        hsub rfl).2
    have hearlyR := new_early W L P ε εs N1 Rm (n + 2) hL hε.le hεs.le (by linarith
        [hW.vbar_gt])
      ⟨hord3.1, hord3.2.1⟩ (fun t ht ↦ (hGbox.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun t ht ↦ (htrack t ht).2.2.1) hmonoG hmonoB hPaR (hNpos _ (by omega) le_rfl) hgain
    have hdriftB := (hB (S.lam (n + 2)) hlam (S.tOne (n + 2))).2.1 hm hJ1 hHR
      (Skeleton.StageAux.HypHTransport.bootB_mono hbootR h1B) hord3.2.1
          le_rfl hsub
    have hρ : ∀ t ∈ Icc (S.tIn (n + 2)) (S.tOne (n + 2)),
        (1 - L.kGrowthDrift * εs) * Real.exp (-(L.kBlendDrift * εs)) ≤ Real.exp (Rm.rho (n + 2) t) ∧
        Real.exp (Rm.rho (n + 2) t) ≤
          (1 + 2 * (L.kGrowthDrift * εs)) * Real.exp (L.kBlendDrift * εs) := by
      intro t ht
      have hKB : 0 ≤ L.kBlendDrift * εs := mul_nonneg hL.kBlendDrift_pos.le hεs.le
      have hKG : 0 ≤ L.kGrowthDrift * εs := mul_nonneg hL.kGrowthDrift_pos.le hεs.le
      have heB1 : Real.exp (-(L.kBlendDrift * εs)) ≤ 1 := by cas
      have heB2 : 1 ≤ Real.exp (L.kBlendDrift * εs) := Real.one_le_exp hKB
      have hlo0 : 0 ≤ 1 - L.kGrowthDrift * εs := by linarith [hsmall.blend_chi1]
      rcases le_or_gt t (S.tA (n + 2)) with hta | hta
      · obtain ⟨-, -, -, -, -, -, -, hr1, hr2, -⟩ := hGbox.1 t ⟨ht.1, hta⟩
        constructor
        · exact (mul_le_of_le_one_right hlo0 heB1).trans hr1
        · exact hr2.trans (le_mul_of_one_le_right (by linarith) heB2)
      · obtain ⟨-, -, -, -, -, -, -, hr1, hr2, -⟩ := hGbox.1 (S.tA (n + 2)) ⟨hord3.1, le_rfl⟩
        have h2 := (hdriftB t ⟨hta.le, ht.2⟩).1
        change |Rm.rho (n + 2) t - Rm.rho (n + 2) (S.tA (n + 2))| ≤ _ at h2
        obtain ⟨h2a, h2b⟩ := abs_le.1 h2
        have e : Rm.rho (n + 2) t = Rm.rho (n + 2) (S.tA (n + 2)) +
            (Rm.rho (n + 2) t - Rm.rho (n + 2) (S.tA (n + 2))) := by ring
        rw [e, Real.exp_add]
        constructor
        · exact mul_le_mul hr1 (Real.exp_le_exp.2 h2a) (Real.exp_pos _).le (by linarith)
        · exact mul_le_mul hr2 (Real.exp_le_exp.2 h2b) (Real.exp_pos _).le (by linarith)
    intro t ht
    have htW : t ∈ Icc (S.tIn (n + 2)) (S.tB (n + 2)) := ⟨ht.1, ht.2.trans h1B⟩
    obtain ⟨hΘ, hP, hfl⟩ := hearlyR t ht
    rw [Skeleton.StageAux.FamilyAtLam.atLam_Theta_eq hAt htW (by omega) le_rfl] at hΘ
    rw [Skeleton.StageAux.FamilyAtLam.atLam_Pamp_eq hAt htW (by omega) le_rfl] at hP hfl
    refine ⟨⟨hΘ, hP, hfl⟩, ?_⟩
    have hz := Skeleton.StageAux.Bridge.familyReadout_zeta_eq W P N1 k (S.lam (n + 2))
      (by rw [← Skeleton.StageAux.Bridge.readout_tIn_succ W P N1 k (n + 1),
        ← Skeleton.StageAux.Bridge.readout_tB_succ W P N1 k (n + 1)]; exact ⟨htW.1, htW.2⟩)
            (Fin.last (n + 1))
    simp only [Fin.val_last] at hz
    have hmem := hsol.mem t (by
      obtain ⟨e0, -, -, e3, -⟩ := Skeleton.StageAux.Bridge.stage_times_eq
        (Protocol.protocolData W.CS P N1 k) (n + 1)
      rw [← e0, ← e3, ← Skeleton.StageAux.Bridge.readout_tIn_succ W P N1 k (n + 1),
        ← Skeleton.StageAux.Bridge.readout_tB_succ W P N1 k (n + 1)]
      exact ⟨htW.1, htW.2⟩)
    have hpos : 0 < ‖Rm.zeta (n + 2) t‖ := by
      rw [hz]
      exact lt_of_le_of_lt H.thresholds.len (hmem (Fin.last (n + 1))).2.1
    have hexp : ‖Rm.zeta (n + 2) t‖ = Real.exp (Rm.rho (n + 2) t) := by
      change ‖Rm.zeta (n + 2) t‖ = Real.exp (Real.log ‖Rm.zeta (n + 2) t‖); rw [Real.exp_log hpos]
    rw [← Skeleton.StageAux.FamilyAtLam.atLam_zeta_eq hAt htW (by omega) le_rfl, hexp]
    obtain ⟨hlo, hhi⟩ := hρ t ht
    have hld := letters_len W L P ε εs hL hD hεs.le hsmall
    exact ⟨hld.1.trans hlo, hhi.trans hld.2⟩
  have hnew_zeta2 := hz2 (fun t ht ↦ (hearly t ht).2.1)
  intro t ht
  rcases le_or_gt t (S.tOne (n + 2)) with hte | hts
  · obtain ⟨⟨hΘ, hP', hfl⟩, hlen⟩ := hearly t ⟨ht.1, hte⟩
    refine ⟨hlen, hnew_zeta2 t ht, hΘ, hP', fun hta ↦ ?_⟩
    have hPt := hfl hta
    exact ⟨hPt, Aamp_floor L P εs N1 S (by omega) (hNpos _ (by omega) le_rfl)
      hlen.1 hPt (by have := hΘ; change 0 ≤ -S.Theta (n+2) t; linarith)⟩
  · obtain ⟨hlen, hΘ, hP', hfl⟩ := hsteer t ⟨hts.le, ht.2⟩
    exact ⟨hlen, hnew_zeta2 t ht, hΘ, hP', fun _ ↦ hfl⟩

/-- The growth coefficient of the first layer: with `ϑ_1 = s*` and `σ_0 = √A0`, `𝒢_1 = σ_0 Γ_1`,
which is positive and inside the band `(1 + kCalGsharp εs) σ_0 Γ_1`. -/
private theorem calG_first {L : StageLetters} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {t : ℝ} (hL : L.Valid) (hP : P.Admissible) (hεs : 0 < εs)
    (hϑ1 : S.vartheta 1 t = P.sStar) (hσ0 : S.sigma 0 = P.sigma0) :
    0 < S.calG P N1 k 1 t ∧
      S.calG P N1 k 1 t ≤ (1 + L.kCalGsharp * εs) * (S.sigma (1 - 1) * S.Gam P N1 k 1) ∧
      (1 = 1 → S.calG P N1 k 1 t = S.sigma 0 * S.Gam P N1 k 1) := by
  have hθ : S.thetaPair 0 1 t = P.sStar := by cas
  have hcalG : S.calG P N1 k 1 t = S.ramp P N1 k 0 t * S.Aamp P N1 0 t * Real.sin (S.thetaPair
      0 1 t) := by
    change (∑ i ∈ Finset.range 1, _) = _
    simp
  have hramp0 : S.ramp P N1 k 0 t = 1 := by rfl
  have hA0 : S.Aamp P N1 0 t = P.A0 := by rfl
  have hGam1 : S.Gam P N1 k 1 = S.sigma 0 * Real.sin P.sStar := by rfl
  have heq : S.calG P N1 k 1 t = S.sigma 0 * S.Gam P N1 k 1 := by
    rw [hcalG, hramp0, hA0, hθ, hGam1, hσ0, one_mul, ← mul_assoc]
    congr 1
    unfold DesignParams.sigma0
    rw [← Real.sqrt_mul_self (le_trans zero_le_one hP.one_le_A0), Real.sqrt_mul_self
      (le_trans zero_le_one hP.one_le_A0)]
    exact (Real.mul_self_sqrt (le_trans zero_le_one hP.one_le_A0)).symm
  have hpos : 0 < S.sigma 0 * S.Gam P N1 k 1 := by
    rw [hGam1, hσ0]
    have hσ0p : 0 < P.sigma0 := by
      unfold DesignParams.sigma0; exact Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hP.one_le_A0)
    have hsin1 : 0 < Real.sin P.sStar :=
      Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (by linarith [hP.sStar_lt_one, Real.pi_gt_three])
    positivity
  refine ⟨by rw [heq]; exact hpos, ?_, fun _ ↦ heq⟩
  rw [heq]
  have : 0 ≤ L.kCalGsharp * εs := mul_nonneg hL.kCalGsharp_pos.le hεs.le
  nlinarith

/-- The older amplitudes below layer `q` on the stage window: `|A0| + Σ_{1 ≤ i < q-1} |A_i|` is at
most `(1 + 2 εs (1 + kAmpHold εs) CSig/cSig) εs σ_{q-1}² sin s_q`, by `old_tail` with the tail bound
of the schedule. -/
private theorem old_tail_window (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (h : Inputs W L P ε εs N1 k n) (q : ℕ) (hq2 : 2 ≤ q)
    (hqm : q ≤ n + 2) (t : ℝ) (ht : t ∈ (Protocol.readout W P N1 k).Wwin (n + 2)) :
    |P.A0| + ∑ i ∈ Finset.Ico 1 (q - 1), |(Protocol.readout W P N1 k).Aamp P N1 i t| ≤
      (1 + 2 * εs * (1 + L.kAmpHold * εs) * (W.CSig / W.cSig)) * εs *
        (Protocol.readout W P N1 k).sigma (q - 1) ^ 2 *
          Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k q) := by
  obtain ⟨-, hL, -, hP, -, -, hεle, hεs, hsmall, hsched, -, -, hH, -, -, -, -, -,
      -, -, -, -, -, hii, -⟩ := h
  set S := Protocol.readout W P N1 k
  have hε4 : ε ≤ 1 / 4 := (hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hHH := hH.1
  have hclkl : SchedClockLaw W P N1 S.sigma (n + 2 - 1) :=
    Skeleton.StageAux.GenSchedGlue.clockLaw_of_hypH W L P εs N1 k hHH
  obtain ⟨-, -, -, -, -, -, hS7, -, -, -, -, -, -, -, hS15⟩ := hsched (n + 2) hclkl
  have hNpos : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 → 0 < N P N1 j := fun j hj hjm ↦
    lt_trans zero_lt_one (sched_S15.one_lt_N hS15 hj hjm)
  obtain ⟨-, hrho, -⟩ := hii
  have hεs4 : εs ≤ 1 / 4 := hsmall.epss_le_eps.trans hε4
  have htail0 := ScheduleFacts.oldAmp_tail_le_two_eps_sq hsched hclkl hεs4 hq2 hqm
  have hA0U : P.A0 ≤ εs * (S.sigma (q - 1) * S.Gam P N1 k q) := hS7.2.2.1 q hq2 hqm
  have htail := old_tail W P N1 S (t := t) (q := q) (K := L.kAmpHold) (εs := εs)
    (mul_nonneg hL.kAmpHold_pos.le hεs.le) (Real.exp_pos _)
    (le_trans zero_le_one hP.one_le_A0) hA0U
    (fun i hi1 hiq ↦ ?_) (fun i hi1 hiq ↦ ?_) (fun i hi1 hiq ↦ (hHH.clock_all i hi1 (by
        omega)).2)
    htail0
  rotate_left
  · obtain ⟨-, hρi⟩ := hrho i hi1 (by omega)
    obtain ⟨-, -, -, hPi, -⟩ := hρi t ht
    change 0 ≤ (if i = 0 then P.A0 else N P N1 i * ‖S.zeta i t‖ * S.Pamp i t)
    rw [ite_eq_right (by omega)]
    exact mul_nonneg (mul_nonneg (hNpos i hi1 (by omega)).le (norm_nonneg _)) hPi.le
  · obtain ⟨-, hρi⟩ := hrho i hi1 (by omega)
    obtain ⟨-, -, -, -, -, -, -, -, -, hAi⟩ := hρi t ht
    have hσi : 0 < S.sigma i ^ 2 := pow_pos (hHH.sigma_pos i (by omega)) 2
    have := (hAi (by omega)).2
    rwa [div_le_iff₀ hσi] at this
  have hGam : S.Gam P N1 k q = S.sigma (q - 1) * Real.sin (S.sTilt P N1 k q) := rfl
  rw [hGam, show εs * (S.sigma (q - 1) * (S.sigma (q - 1) * Real.sin (S.sTilt P N1 k q))) =
    εs * S.sigma (q - 1) ^ 2 * Real.sin (S.sTilt P N1 k q) by ring] at htail
  linarith

/-- The part of Step H (vi) for the growth coefficients: `0 < 𝒢_q ≤ (1 + kCalGsharp εs) σ_{q-1} Γ_q`
for every `q ≤ m` on the stage window, with `𝒢_1 = σ_0 Γ_1`. -/
theorem part_sharp (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (h : Inputs W L P ε εs N1 k n) :
    ∀ q : ℕ, 1 ≤ q → q ≤ n + 2 → ∀ t ∈ (Protocol.readout W P N1 k).Wwin (n + 2),
      0 < (Protocol.readout W P N1 k).calG P N1 k q t ∧
      (Protocol.readout W P N1 k).calG P N1 k q t ≤
        (1 + L.kCalGsharp * εs) * ((Protocol.readout W P N1 k).sigma (q - 1) *
          (Protocol.readout W P N1 k).Gam P N1 k q) ∧
      (q = 1 → (Protocol.readout W P N1 k).calG P N1 k 1 t =
        (Protocol.readout W P N1 k).sigma 0 * (Protocol.readout W P N1 k).Gam P N1 k 1) := by
  have htailW := old_tail_window W L P ε εs N1 k n h
  obtain ⟨hHR, hJ⟩ := family_hypH_bootBJ W L P ε εs N1 k n h
  obtain ⟨hW, hL, hD, hP, hPW, hε, hεle, hεs, hsmall, hsched, hm, hND, hH, -, hG, -, hB, -,
      -, h13, -, hclo, hroot, hii, -⟩ := h
  set S := Protocol.readout W P N1 k
  obtain ⟨hσ, _, hs, _, _, hord⟩ :=
    Skeleton.StageAux.ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  have hord3 : S.tIn (n + 2) ≤ S.tA (n + 2) ∧ S.tA (n + 2) ≤ S.tOne (n + 2) ∧
      S.tOne (n + 2) ≤ S.tB (n + 2) := ⟨hord.1, hord.2.1, (hord.2.2.1.trans hord.2.2.2).le⟩
  have hε4 : ε ≤ 1 / 4 := (hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hHH := hH.1
  have hclkl : SchedClockLaw W P N1 S.sigma (n + 2 - 1) :=
    Skeleton.StageAux.GenSchedGlue.clockLaw_of_hypH W L P εs N1 k hHH
  obtain ⟨-, -, hS3, -, _, -, -, -, -, -, -, -, -, -, hS15⟩ := hsched (n + 2) hclkl
  have hNpos : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 → 0 < N P N1 j := fun j hj hjm ↦
    lt_trans zero_lt_one (sched_S15.one_lt_N hS15 hj hjm)
  obtain ⟨_, _, _, _, _, _⟩ :=
    Skeleton.StageAux.ClosureGlue.stage_setup_kit W L P ε εs N1 k n hW hP hsmall hsched hH
  have hlam : S.lam (n + 2) ∈ Icc 0 (S.lamMax P N1 k (n + 2)) := hroot.2.2.2.2.1.1
  have hAt : FamilyAtLam W P N1 k (n + 2) := hroot.2.2.2.2.2.2
  have hbootR := (hclo (S.lam (n + 2)) hlam).1
  have h13d := (h13 (S.lam (n + 2)) hlam (S.tB (n + 2))).2.2.2 hm hJ hHR hbootR
  intro q hq1 hqm t ht
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · obtain rfl : q = 1 := by omega
    obtain ⟨-, -, -, -, hone⟩ := hii
    exact calG_first hL hP hεs (hone t ht) hHH.sigma_zero
  rcases Nat.lt_or_ge q (n + 2) with hqm' | hqm'
  · have hq' : q ≤ n + 2 - 1 := by omega
    have hramps := ramps_one W L P ε εs N1 k S (n + 2) hP hH ht.1
    obtain ⟨-, hrho, hvth, -⟩ := hii
    obtain ⟨-, hρq⟩ := hrho (q - 1) (by omega) (by omega)
    obtain ⟨-, -, -, _, -, -, -, -, -, hAq⟩ := hρq t ht
    obtain ⟨hAlo, hAhi⟩ := hAq (by omega)
    obtain ⟨-, -, -, hfloor, -⟩ := h13d t ht
    have hϑlo := hfloor q hq2 hq'
    rw [Skeleton.StageAux.FamilyAtLam.atLam_vartheta_eq hAt ht (by omega : q ≤ n + 2)] at hϑlo
    have hϑhi := (hvth q hq2 hq').1 t ht
    have hsq := hS3.1 q hq2 hqm
    have hσq : 0 < S.sigma (q - 1) := hHH.sigma_pos (q - 1) (by omega)
    have hGam : S.Gam P N1 k q = S.sigma (q - 1) * Real.sin (S.sTilt P N1 k q) := rfl
    have htail' := htailW q hq2 hqm t ht
    have hlet := letters_calG W L P ε εs hW hL hD hP hPW hεs hε4 hsmall
      (kA := L.kAmpHold) (ϑ0 := 2 / 3 - L.kVarthetaFloor * εs) (s := S.sTilt P N1 k q)
      hL.kAmpHold_pos.le le_rfl
      (by have := hsmall.vartheta_eps
          have h0 : L.kVarthetaFloor * εs ≤ ε := le_trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hεs.le) this
          linarith)
      hsq.1.le hsq.2.1
    have h := old_calG L P εs N1 k S (n + 2) hq2 hq' hεs hsmall.epss_le_half hramps
      ((hsmall.ampHold_eps.trans hε4).trans (by norm_num)) hAlo hAhi hϑlo
      (by have := hsmall.vartheta_eps; have h0 : L.kVarthetaFloor * εs ≤ ε := le_trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hεs.le) this; linarith)
      hϑhi
      (by have := hsmall.vartheta_eps; have h0 : L.kVarthetaHi * εs ≤ ε := le_trans
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hεs.le) this
          linarith)
      hsq.1 hsq.2.1 hσq hGam htail' hlet.1 hlet.2
    exact ⟨h.1, by linarith [h.2], fun h1 ↦ absurd h1 (by omega)⟩
  · have : q = n + 2 := le_antisymm hqm hqm'
    subst this
    have hramps := ramps_one W L P ε εs N1 k S (n + 2) hP hH ht.1
    set Rm := Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2))
    obtain ⟨-, -, -, -, -, -, hepsA, -⟩ := h13d t ht
    have hεA : |S.Aamp P N1 (n + 2 - 1) t / S.sigma (n + 2 - 1) ^ 2 - 1| ≤ L.kEpsA * εs := by
      have := hepsA
      change |Rm.Aamp P N1 (n + 2 - 1) t / Rm.sigma (n + 2 - 1) ^ 2 - 1| ≤ L.kEpsA * εs at this
      rwa [Skeleton.StageAux.FamilyAtLam.atLam_Aamp_eq hAt ht (by omega)] at this
    obtain ⟨hAlo', hAhi'⟩ := abs_le.1 hεA
    have hAlo : 1 - L.kEpsA * εs ≤ S.Aamp P N1 (n + 2 - 1) t / S.sigma (n + 2 - 1) ^ 2 := by
        linarith
    have hAhi : S.Aamp P N1 (n + 2 - 1) t / S.sigma (n + 2 - 1) ^ 2 ≤ 1 + L.kEpsA * εs := by
        linarith
    have hσ2 : 0 < S.sigma (n + 2 - 1) ^ 2 := pow_pos hσ 2
    rw [le_div_iff₀ hσ2] at hAlo
    rw [div_le_iff₀ hσ2] at hAhi
    obtain ⟨_, hgctrlR⟩ := Skeleton.StageAux.ClosureGlue.controls_of_head_family W L P ε
      εs N1 k n hW hP hsmall hsched hND hH hclo hroot
    have hAB : S.tA (n + 2) ≤ S.tB (n + 2) := hord3.2.1.trans hord3.2.2
    have h1B : S.tOne (n + 2) ≤ S.tB (n + 2) := hord3.2.2
    have hJa := Skeleton.StageAux.ClosureGlue.bootB_J_mono W S (n + 2) hJ hord3.1 hAB
    have hJ1 := Skeleton.StageAux.ClosureGlue.bootB_J_mono W S (n + 2) hJ (hord3.1.trans
        hord3.2.1) h1B
    have hGbox := (hG (S.lam (n + 2)) hlam (S.tA (n + 2))).2 hm hJa hHR
      (Skeleton.StageAux.HypHTransport.bootB_mono hbootR hAB) hgctrlR
    have hsub : ∀ t ∈ Icc (S.tA (n + 2)) (S.tOne (n + 2)),
        |Rm.phi (n + 2 - 1) t| ≤ blendScale W * S.sTilt P N1 k (n + 2) ∧
          |Rm.Omega (n + 2 - 1) t| ≤ blendScale W * S.sigma (n + 2 - 1) := by
      intro t ht
      obtain ⟨hφ, hΩ, -⟩ := (hclo (S.lam (n + 2)) hlam).2.1 t ht
      have hstrict := hsmall.blend_strict
      exact ⟨hφ.trans (mul_le_mul_of_nonneg_right hstrict.le hs.1.le),
        hΩ.trans (mul_le_mul_of_nonneg_right hstrict.le hσ.le)⟩
    have hdriftB := (hB (S.lam (n + 2)) hlam (S.tOne (n + 2))).2.1 hm hJ1 hHR
      (Skeleton.StageAux.HypHTransport.bootB_mono hbootR h1B) hord3.2.1
          le_rfl hsub
    have hGd : ∀ s ∈ Icc (S.tIn (n + 2)) (S.tA (n + 2)),
        0 ≤ S.sTilt P N1 k (n + 2) - S.vartheta (n + 2) s ∧
        S.sTilt P N1 k (n + 2) - S.vartheta (n + 2) s ≤
          L.kGrowthDrift * εs * S.sTilt P N1 k (n + 2) := by
      intro s hs'
      obtain ⟨-, -, -, -, -, hg1, hg2, -⟩ := hGbox.1 s hs'
      rw [Skeleton.StageAux.FamilyAtLam.atLam_vartheta_eq hAt ⟨hs'.1, hs'.2.trans hAB⟩ le_rfl]
        at hg1 hg2
      exact ⟨hg1, hg2⟩
    have hBd : ∀ s ∈ Icc (S.tA (n + 2)) (S.tOne (n + 2)),
        |S.vartheta (n + 2) s - S.vartheta (n + 2) (S.tA (n + 2))| ≤
          L.kBlendDrift * εs * S.sTilt P N1 k (n + 2) := by
      intro s hs'
      have hb := (hdriftB s hs').2.1
      rw [Skeleton.StageAux.FamilyAtLam.atLam_vartheta_eq hAt ⟨hord3.1.trans hs'.1, hs'.2.trans
          h1B⟩ le_rfl]
        at hb
      have e : Rm.vartheta (n + 2) (Rm.tA (n + 2)) = S.vartheta (n + 2) (S.tA (n + 2)) :=
        Skeleton.StageAux.FamilyAtLam.atLam_vartheta_eq hAt ⟨hord3.1, hAB⟩ le_rfl
      rw [e] at hb
      exact hb
    have hSt : ∀ s ∈ Icc (S.tOne (n + 2)) (S.tB (n + 2)),
        (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k (n + 2) ≤ S.vartheta (n + 2) s ∧
        S.vartheta (n + 2) s ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k (n + 2) := by
      intro s hs'
      obtain ⟨-, -, hsteer⟩ := hclo (S.lam (n + 2)) hlam
      obtain ⟨-, -, -, -, hϑ, -⟩ := hsteer s hs'
      obtain ⟨-, hlo, hhi⟩ := hϑ
      rw [Skeleton.StageAux.FamilyAtLam.atLam_vartheta_eq hAt ⟨(hord3.1.trans hord3.2.1).trans
          hs'.1, hs'.2⟩
        le_rfl] at hlo hhi
      exact ⟨hlo, hhi⟩
    have hcone := top_cone L εs S P N1 k (n + 2) hεs.le hL hs.1.le hsmall.blend_chi1
      hord3
      hGd hBd hSt t ht
    obtain ⟨-, -, -, hvm', -⟩ := hii
    have hGam : S.Gam P N1 k (n + 2) = S.sigma (n + 2 - 1) * Real.sin (S.sTilt P N1 k (n + 2)) :=
        rfl
    have htail' := htailW (n + 2) hq2 hqm t ht
    have hεs4 : εs ≤ 1 / 4 := hsmall.epss_le_eps.trans hε4
    have hsπ : S.sTilt P N1 k (n + 2) ≤ Real.pi / 2 := by linarith [hs.2, Real.pi_gt_three]
    have hsinc := Skeleton.StageAux.ScheduleItemsS1.schedB1_le_sin_mul _ _ hs.1
        (hS3.1 (n + 2) (by omega) le_rfl).2.1 (by linarith)
    have hvmax : S.vartheta (n + 2) t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k (n + 2) :=
      hvm' t ht
    have hKV : L.kVarthetaHi * εs ≤ 1 / 4 := by
      have := hsmall.vartheta_eps
      have h0 : L.kVarthetaHi * εs ≤ ε := le_trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hεs.le) this
      linarith
    have hcπ : (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k (n + 2) ≤ Real.pi / 2 :=
      calc (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k (n + 2) ≤ (3 / 2) * (1 / 2) :=
            mul_le_mul (by linarith) hs.2 hs.1.le (by norm_num)
        _ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hϑlo0 : 0 ≤ 1 / 2 - L.kVarthetaFloor * εs := by
      have := hsmall.vartheta_eps
      have h0 : L.kVarthetaFloor * εs ≤ ε := le_trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hεs.le) this
      linarith
    have hlet := letters_calG W L P ε εs hW hL hD hP hPW hεs hε4 hsmall
      (kA := L.kEpsA) (ϑ0 := 1 / 2 - L.kVarthetaFloor * εs) (s := S.sTilt P N1 k (n + 2))
      hL.kEpsA_pos.le hD.kAmpHold_dom3
      (by have := hsmall.vartheta_eps
          have h0 : L.kVarthetaFloor * εs ≤ ε := le_trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hεs.le) this
          linarith)
      hs.1.le (hS3.1 (n + 2) (by omega) le_rfl).2.1
    have hKA : L.kEpsA * εs ≤ 1 := by linarith [hsmall.epsA_half, mul_nonneg hL.kEpsA_pos.le hεs.le]
    have h := Skeleton.StageAux.SteerAcoefWindow.calG_pos_and_le (by omega : 1 ≤ n + 2)
      (fun i hi1 hiq ↦ hramps i hi1 hiq) hKA hϑlo0 hs.1 hsπ hsinc hσ hGam hAlo hAhi hcone.1 hvmax
      hcπ htail' hlet.1 hlet.2
    exact ⟨h.1, by linarith [h.2], fun h1 ↦ absurd h1 (by omega)⟩

end HoldLengthsStatement

open StageAnalysis.HoldLengthsStatement in
/-- Step H (vi) holds at every later stage under the standing hypotheses, the model links, the stage
index facts, the family facts, the gain of Step B, the landing conclusions and Steps H (ii) and (v).
The three parts and `part_cos` are put together layer by layer. -/
theorem HoldLengthsStatement.proof : HoldLengthsStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hεle hεs hsmall _ _ hsched m hm hND _ _ hH hidx hidxB
    hG hGhit hB hS h13 h14 h14m h14s hBg hclo hroot hmass hland hwit hclk hii hv
  set S := Protocol.readout W P N1 k
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hin : Inputs W L P ε εs N1 k n :=
    ⟨hW, hL, hD, hP, hPW, hε, hεle, hεs, hsmall, hsched, hm,
    hND, hH, hidx, hG, hGhit, hB, hBg, hS, h13, h14, hclo, hroot, hii, hv⟩
  have hold := part_old W L P ε εs N1 k n hin
  have hnew := part_new W L P ε εs N1 k n hin
  have hsharp := part_sharp W L P ε εs N1 k n hin
  have hcos := part_cos W L P ε εs N1 k n hW hL hD hεs hsmall hv
  refine ⟨hold.1, fun j hj hjm t ht ↦ ?_, hsharp⟩
  rcases Nat.lt_or_ge j (n + 2) with hlt | hge
  · have hjm' : j ≤ n + 2 - 1 := by omega
    obtain ⟨⟨hΘ, hP', hlen, hA⟩, hz2, hlenhi⟩ := hold.2 t ht j hj hjm'
    exact ⟨⟨hlen, hlenhi⟩, ⟨hz2, hcos t ht j hj hjm⟩, hΘ, hP'.2, fun _ ↦ ⟨hP'.1, hA⟩⟩
  · have hjm2 : j = n + 2 := le_antisymm hjm hge
    subst hjm2
    obtain ⟨hlen, hz2, hΘ, hP', hfl⟩ := hnew t ht
    exact ⟨hlen, ⟨hz2, hcos t ht _ hj hjm⟩, hΘ, hP', hfl⟩

end StageAnalysis
end AffineCore
