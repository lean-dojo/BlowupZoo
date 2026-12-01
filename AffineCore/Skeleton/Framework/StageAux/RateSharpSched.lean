/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.BlendTrackLetters
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
import AffineCore.Skeleton.Framework.StageAux.InitBSFactsBOfStanding.BlendTilts
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.OldTerms.Windows

/-!
# Schedule facts for the sharp blend rates

We read the schedule facts of a later stage, in standing, in the form the sharp blend rates need:
the tilt scales are the tilts `tiltAlong` along the readout scales and lie in `(0, εs]`,
`frakSAt = sTilt j · sigma (j - 1)`, the older tilt sums `oldTiltSumB` are small, sums of older
scales are dominated by the last one (`sum_sig_prev_le`, `sig_pp_le_eps_sig`), and
`1 / Gam ≤ 5/4 / (sigma (j - 1) tiltScale)`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RateSharpSched

open Protocol BoxesGeneric

/-- The tilt scale of stage `i` is the tilt `tiltAlong` of layer `i + 1` along the readout
scales. -/
theorem tiltScaleAt_eq_tiltAlong (d : Leaves.LeafData) (i : ℕ) :
    tiltScaleAt d.pd i = tiltAlong d.P d.N1 d.k d.S.sigma (i + 1) :=
  (ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k i).symm

/-- For `j ≥ 2`, `frakSAt j = sTilt j · sigma (j - 1)`. -/
private theorem frakSAt_eq (d : Leaves.LeafData) (hj2 : 2 ≤ d.j) :
    BlendTrackReadback.frakSAt d.pd d.j = d.S.sTilt d.P d.N1 d.k d.j * d.S.sigma (d.j - 1) := by
  unfold BlendTrackReadback.frakSAt
  rw [ite_eq_right (by omega), GrowthFactsBRatesOfLetters.tiltScaleAt_eq,
      Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, show d.j - 1 +
          1 = d.j by omega,
    show d.j - 2 + 1 = d.j - 1 by omega]

/-- In standing, the tilts of the layers `2 ≤ i ≤ j + 1` lie in `(0, εs]`. -/
theorem tilt_window (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (i : ℕ) (hi : 2 ≤ i)
    (him : i ≤ d.j + 1) :
    0 < tiltAlong d.P d.N1 d.k d.S.sigma i ∧ tiltAlong d.P d.N1 d.k d.S.sigma i ≤ d.epsS := by
  have hall := hst.hschedF (d.j + 1) (RecoverGTop.clockLaw_of d hst hst.hCdef)
  have h := (hall.2.2.1).1 i hi him
  exact ⟨h.1, h.2.1⟩

/-- In standing at `j ≥ 2`, `frakSAt j` is positive. -/
theorem frakSAt_pos (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    0 < BlendTrackReadback.frakSAt d.pd d.j := by
  rw [frakSAt_eq d hj2]
  have hall := hst.hschedF (d.j + 1) (RecoverGTop.clockLaw_of d hst hst.hCdef)
  have hσ : 1 ≤ d.S.sigma (d.j - 1) := hall.1.2.1 (d.j - 1) (by omega)
  exact mul_pos (tilt_window d hst d.j hj2 (Nat.le_succ _)).1 (by linarith)

/-- In standing, the older tilt sum from layer `q` is `2 Cvth` times the sum of the tilts of layers
`q + 2` to `j`. -/
private theorem oldTiltSumB_eq_Icc (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (q : Fin (d.j + 1)) :
    BlendRates.oldTiltSumB d.cB d.pd d.j q =
      2 * d.W.Cvth * ∑ i ∈ Finset.Icc (q.val + 2) d.j, tiltAlong d.P d.N1 d.k d.S.sigma i := by
  have hvth : d.cB.carried.vthOldHiA = 2 * d.W.Cvth := by rw [hst.hcBeq]; rfl
  unfold BlendRates.oldTiltSumB
  rw [hvth, Finset.mul_sum]
  have hg : ∀ l : Fin (d.j + 1), (if q < l ∧ l ≤ prevIdx d.j then
      2 * d.W.Cvth * tiltScaleAt d.pd l else 0) =
      (fun n : ℕ ↦ if q.val < n ∧ n ≤ d.j - 1 then
        2 * d.W.Cvth * tiltAlong d.P d.N1 d.k d.S.sigma (n + 1) else 0) l.val := by
    intro l
    have h1 : (q < l) = (q.val < l.val) := by rw [Fin.lt_def]
    have h2 : (l ≤ prevIdx d.j) = (l.val ≤ d.j - 1) := by rw [Fin.le_def]; rfl
    simp only [h1, h2, tiltScaleAt_eq_tiltAlong]
  rw [Finset.sum_congr rfl (fun l _ ↦ hg l)]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
    if q.val < n ∧ n ≤ d.j - 1 then 2 * d.W.Cvth * tiltAlong d.P d.N1 d.k d.S.sigma (n
        + 1) else 0) (d.j + 1)]
  rw [← Finset.sum_filter]
  have hset : (Finset.range (d.j + 1)).filter (fun n ↦ q.val < n ∧ n ≤ d.j - 1) =
      Finset.Ico (q.val + 1) d.j := by grind
  rw [hset, show Finset.Icc (q.val + 2) d.j = Finset.Ico (q.val + 1 + 1) (d.j + 1) by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  rw [← Finset.sum_Ico_add' (fun i ↦ 2 * d.W.Cvth * tiltAlong d.P d.N1 d.k d.S.sigma i) (q.val
      + 1) d.j 1]

/-- In standing, for `q < j - 1` the older tilt sum is nonnegative and at most `5/2 Cvth` times the
tilt of layer `q + 2`, which is at most `εs`. -/
theorem oldTiltSumB_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (q : Fin (d.j + 1))
    (hq : q.val < d.j - 1) :
    0 ≤ BlendRates.oldTiltSumB d.cB d.pd d.j q ∧
    BlendRates.oldTiltSumB d.cB d.pd d.j q
        ≤ 5 / 2 * d.W.Cvth * tiltAlong d.P d.N1 d.k d.S.sigma (q.val + 2) ∧
    tiltAlong d.P d.N1 d.k d.S.sigma (q.val + 2) ≤ d.epsS := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hall := hst.hschedF (d.j + 1) (RecoverGTop.clockLaw_of d hst hst.hCdef)
  obtain ⟨-, -, hε4⟩ := RecoverGTop.sAngG_window d hst
  have hS4 := hall.2.2.2.1
  have hCv := hst.hW.Cvth_gt
  have hconv := oldTiltSumB_eq_Icc d hst q
  have hsplit : ∑ i ∈ Finset.Icc (q.val + 2) d.j, tiltAlong d.P d.N1 d.k d.S.sigma i =
      tiltAlong d.P d.N1 d.k d.S.sigma (q.val + 2) +
        ∑ i ∈ Finset.Ioc (q.val + 2) d.j, tiltAlong d.P d.N1 d.k d.S.sigma i := by
    rw [Finset.Icc_eq_cons_Ioc (show q.val + 2 ≤ d.j by omega), Finset.sum_cons]
  have h4 : (∑ i ∈ Finset.Ioc (q.val + 2) d.j, tiltAlong d.P d.N1 d.k d.S.sigma i) ≤
      d.epsS * tiltAlong d.P d.N1 d.k d.S.sigma (q.val + 2) :=
    hS4 (q.val + 2) d.j (by omega) (by omega) (Nat.le_succ _)
  obtain ⟨hs0, hsε⟩ := tilt_window d hst (q.val + 2) (by omega) (by omega)
  have hsum0 : 0 ≤ ∑ i ∈ Finset.Icc (q.val + 2) d.j, tiltAlong d.P d.N1 d.k d.S.sigma i :=
    Finset.sum_nonneg fun i hi ↦ (tilt_window d hst i (by
      grind) (by have := (Finset.mem_Icc.1 hi).2; omega)).1.le
  rw [hconv]
  refine ⟨by positivity, ?_, hsε⟩
  rw [hsplit]
  have hIoc : ∑ i ∈ Finset.Ioc (q.val + 2) d.j, tiltAlong d.P d.N1 d.k d.S.sigma i ≤
      1 / 4 * tiltAlong d.P d.N1 d.k d.S.sigma (q.val + 2) := h4.trans (by nlinarith)
  have hCv0 : 0 ≤ 2 * d.W.Cvth := by linarith
  have := mul_le_mul_of_nonneg_left
    (add_le_add_left hIoc (tiltAlong d.P d.N1 d.k d.S.sigma (q.val + 2))) hCv0
  nlinarith

/-- In standing, `(1 - εs)` times the sum of `tiltScale l · sigma l` over the layers up to the one
below the newest is at most `(1 + εs) Gam j`. -/
private theorem sum_tilt_sigma_le_Gam_prev (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    (1 - d.epsS) * (∑ l : Fin (d.j + 1), if 0 < l.val ∧ l ≤ prevIdx d.j then
        tiltScaleAt d.pd l * d.S.sigma l.val else 0) ≤
      (1 + d.epsS) * d.S.Gam d.P d.N1 d.k d.j := by
  have hj := hst.one_le
  have hall := hst.hschedF (d.j + 1) (RecoverGTop.clockLaw_of d hst hst.hCdef)
  have h10 := hall.2.2.2.2.2.2.2.2.2.1
  rw [InitBSFactsBOfStanding.sum_prev_tiltScaleAt_sigma_eq d]
  exact (h10.2 d.j hj (Nat.le_succ _)).2.2.2

/-- In standing at `j ≥ 2`, the sum of `sigAt q · oldTiltSumB q` over the older layers is at most
`5 Cvth frakSAt j`. -/
theorem sum_sig_oldTiltSumB_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) ≤
      5 * d.W.Cvth * BlendTrackReadback.frakSAt d.pd d.j := by
  have hεs := hst.hεs
  have hall := hst.hschedF (d.j + 1) (RecoverGTop.clockLaw_of d hst hst.hCdef)
  obtain ⟨-, -, hε4⟩ := RecoverGTop.sAngG_window d hst
  have hvth : d.cB.carried.vthOldHiA = 2 * d.W.Cvth := by rw [hst.hcBeq]; rfl
  have hCv := hst.hW.Cvth_gt
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hB : ∀ l : Fin (d.j + 1), 0 ≤ tiltScaleAt d.pd l := by
    intro l
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq]
    rcases Nat.lt_or_ge (l.val + 1) 2 with hlt | hge
    · have : l.val + 1 = 1 := by omega
      rw [this]
      change 0 ≤ stageTilt d.P 1 (logGain d.P d.N1 d.k 1) (d.S.sigma (1 - 2)) (d.S.sigma (1 - 1))
      unfold stageTilt; rw [ite_eq_left le_rfl]; exact hst.hP.sStar_pos.le
    · exact (tilt_window d hst (l.val + 1) hge (by omega)).1.le
  have hex := InitBSFactsBOfStanding.sum_sig_oldTilt_le d hst.toSubStanding
    (by rw [hvth]; linarith) hB
  rw [hvth] at hex
  have hT := sum_tilt_sigma_le_Gam_prev d hst
  have hG : d.S.Gam d.P d.N1 d.k d.j ≤ BlendTrackReadback.frakSAt d.pd d.j := by
    rw [frakSAt_eq d hj2]
    exact (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (d.j + 1) (by omega) le_rfl).1
  have hfr := frakSAt_pos d hst hj2
  have hTle : (∑ l : Fin (d.j + 1), if 0 < l.val ∧ l ≤ prevIdx d.j then
      tiltScaleAt d.pd l * d.S.sigma l.val else 0) ≤
      (1 + d.epsS) * BlendTrackReadback.frakSAt d.pd d.j / (1 - d.epsS) := by
    rw [le_div_iff₀ h1ε]; nlinarith
  have hcoef : 2 * d.W.Cvth / (1 - d.epsS) * ((1 + d.epsS) * BlendTrackReadback.frakSAt d.pd d.j /
      (1 - d.epsS)) ≤ 5 * d.W.Cvth * BlendTrackReadback.frakSAt d.pd d.j := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos h1ε h1ε)]
    have : 2 * (1 + d.epsS) ≤ 5 * ((1 - d.epsS) * (1 - d.epsS)) := by nlinarith
    have hpos : 0 ≤ d.W.Cvth * BlendTrackReadback.frakSAt d.pd d.j := by positivity
    nlinarith
  calc (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
          sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
      = (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
          sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) := by rfl
    _ ≤ 2 * d.W.Cvth / (1 - d.epsS) * ∑ l : Fin (d.j + 1),
          (if 0 < l.val ∧ l ≤ prevIdx d.j then tiltScaleAt d.pd l * d.S.sigma l.val else 0) := hex
    _ ≤ 2 * d.W.Cvth / (1 - d.epsS) * ((1 + d.epsS) * BlendTrackReadback.frakSAt d.pd d.j /
          (1 - d.epsS)) := mul_le_mul_of_nonneg_left hTle (by positivity)
    _ ≤ 5 * d.W.Cvth * BlendTrackReadback.frakSAt d.pd d.j := hcoef

/-- In standing at `j ≥ 2`, the scales of the older layers sum to at most `4/3 sigma (j - 2)`. -/
theorem sum_sig_prev_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) ≤
      4 / 3 * sigAt d.pd (d.j - 2) := by
  have hεs := hst.hεs
  obtain ⟨-, -, hε4⟩ := RecoverGTop.sAngG_window d hst
  have h := InitBSFactsBOfStanding.sum_sig_prev_le d hst.toSubStanding
  rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq,
      show d.j - 2 + 1 = d.j - 1 by omega]
  have hσ : 0 ≤ d.S.sigma (d.j - 1) := (hst.hH.sigma_pos _ (by omega)).le
  nlinarith

/-- In standing at `j ≥ 2`, `sigma (j - 2) tiltScale j ≤ εs frakSAt j`. -/
theorem sig_pp_mul_s_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    sigAt d.pd (d.j - 2) * tiltScaleAt d.pd d.j ≤ d.epsS * BlendTrackReadback.frakSAt d.pd d.j := by
  have hj := hst.one_le
  have hall := hst.hschedF (d.j + 1) (RecoverGTop.clockLaw_of d hst hst.hCdef)
  have hS4 := hall.2.2.2.1
  have h4 : (∑ i ∈ Finset.Ioc d.j (d.j + 1), d.S.sTilt d.P d.N1 d.k i) ≤
      d.epsS * d.S.sTilt d.P d.N1 d.k d.j := hS4 d.j (d.j + 1) hj (Nat.le_succ _) le_rfl
  rw [show Finset.Ioc d.j (d.j + 1) = {d.j + 1} by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega, Finset.sum_singleton] at h4
  rw [frakSAt_eq d hj2, Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq,
      GrowthFactsBRatesOfLetters.tiltScaleAt_eq, show d.j - 2 + 1 = d.j - 1 by omega]
  have hσ : 0 ≤ d.S.sigma (d.j - 1) := (hst.hH.sigma_pos _ (by omega)).le
  nlinarith

/-- In standing, `1 / Gam ≤ 5/4 / (sigma (j - 1) tiltScale j)`. -/
theorem inv_Gam_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    1 / (setupAt d.pd d.j).inp.Gam ≤ 5 / 4 / (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) := by
  have hj := hst.one_le
  obtain ⟨-, -, hε4⟩ := RecoverGTop.sAngG_window d hst
  have hsg := InitBSFactsBOfStanding.s_sigma_le_Gam d hst.toSubStanding
  have hG : 0 < (setupAt d.pd d.j).inp.Gam := by
    rw [InitBSFactsBOfStanding.Gam_eq]; exact hst.sched.Gam_pos
  have hσ : 0 < sigAt d.pd (d.j - 1) := InitBSFactsBOfStanding.sigAt_prev_pos d
    hst.toSubStanding
  have hs : 0 < tiltScaleAt d.pd d.j := by
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq];
        exact (tilt_window d hst (d.j + 1) (by omega) le_rfl).1
  rw [div_le_div_iff₀ hG (mul_pos hσ hs)]
  nlinarith

/-- In standing at `j ≥ 2`, `frakSAt j ≤ εs tiltScale j sigma (j - 1)`. -/
theorem frakSAt_le_eps_s_sig (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    BlendTrackReadback.frakSAt d.pd d.j ≤
      d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1)) := by
  have hall := hst.hschedF (d.j + 1) (RecoverGTop.clockLaw_of d hst hst.hCdef)
  have h := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 d.j hj2 le_rfl
  rw [frakSAt_eq d hj2, tiltScaleAt_eq_tiltAlong,
      Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, show d.j - 1 +
          1 = d.j by omega]
  change tiltAlong d.P d.N1 d.k d.S.sigma d.j * d.S.sigma (d.j - 1) ≤
    d.epsS * (tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) * d.S.sigma d.j)
  nlinarith [h]

/-- In standing at `j ≥ 2`, `sigma (j - 2) ≤ εs sigma (j - 1)`. -/
theorem sig_pp_le_eps_sig (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    sigAt d.pd (d.j - 2) ≤ d.epsS * sigAt d.pd (d.j - 1) := by
  have hall := hst.hschedF (d.j + 1) (RecoverGTop.clockLaw_of d hst hst.hCdef)
  have h := (hall.1.1 d.j (by omega) le_rfl).2
  rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq,
      Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, show d.j - 2 + 1 =
      d.j - 1 by omega, show d.j - 1 + 1 = d.j by omega]
  exact h

/-- In standing, `65536 CW Cvth^2 εs ≤ 1`. -/
theorem CW_Cvth_sq_eps_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    65536 * d.W.CW * d.W.Cvth ^ 2 * d.epsS ≤ 1 := by
  have h1 := hst.hDom.kLogCoef_dom
  have h2 := hst.hsmall.ramp_small
  have hεs := hst.hεs
  have := hst.hL.kClock_pos; have := hst.hL.kRhoIncr_pos; have := hst.hL.kEigen_pos
  have := hst.hL.kGrowthDrift_pos
  have h3 : d.L.kLogCoef * d.epsS ≤ 1 / 4 := by nlinarith
  nlinarith

end AffineCore.Skeleton.StageAux.RateSharpSched
