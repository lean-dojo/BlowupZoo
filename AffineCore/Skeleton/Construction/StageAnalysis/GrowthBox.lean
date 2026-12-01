/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GenStandingOf
import AffineCore.Skeleton.Framework.Step
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthExact
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthHit
public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRun
import AffineCore.Skeleton.Statement.StageAnalysis.Steps

/-!
# Step G in box form

We prove Step G of Lemma S in box form (`StageAnalysis.GrowthBoxStatement`), the growth phase of a
later stage stated with the box constants: the exact part, the slope and growing-mode windows, the
logarithmic derivatives of `a` and `b`, negative amplitudes, a decreasing relative tilt and an
increasing amplitude, along every member of the kick family.

`standing_of_pre` turns the pre-standing hypotheses at stage `n + 1` into a leaf datum in standing
with its stage conclusions, `preStanding_of_heads` builds the pre-standing hypotheses from the
letters and Hypothesis (H), and `growthBox_of_standing` assembles the box form. The caps on the
coefficient rates are the hypothesis `RateCapsDom`, discharged in
`AffineCore.Construction.StageAnalysis.GrowthBoxCaps`.
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.StageAnalysis.GrowthBox

open AffineCore AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Leaves
open Protocol Protocol.StageSetup AffineCore.StageAnalysis GenStandingOf

/-- From the pre-standing hypotheses at stage `n + 1` and the leaf slots, the generic leaf datum is
in standing and its stage satisfies the conclusions of the stage schema. -/
private theorem standing_of_pre (hGH : GenHeads recordOf) (hBF : BoxFactsSlot) (hGS : GenSchedSlot)
    (hCF : ConstsFactsOfLetters)
    {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    ∃ _ : GenStanding (genLeafData W L P ε εs N1 k n),
      StageSetup.StageConclusions (genLeafData W L P ε εs N1 k n).pd.pr
        (genLeafData W L P ε εs N1 k n).pd.th
        (GrowthRun.su (genLeafData W L P ε εs N1 k n))
        ((recordOf (genLeafData W L P ε εs N1 k n)).runData (genLeafData W L P ε εs N1 k n).pd
          (genLeafData W L P ε εs N1 k n).j) := by
  have hst := genStanding_of_pre hBF hGS hCF s
  exact ⟨hst, Step.conclusions_at recordOf hGH (genLeafData W L P ε εs N1 k n) hst⟩

section BoxAssembly
open GrowthRun

/-- Step G in box form for every member of the kick family, from the stage conclusions and the caps
on the logarithmic rates of `a` and `b` (each at most `kLogCoef` times the tilt scale, together at
most `2 kLogCoef εs Γ / L`). -/
theorem growthBox_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    (hraG : ∀ lam : ℝ, RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) ≤
      d.L.kLogCoef * (frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) +
        d.epsS * (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1) /
          logGain d.P d.N1 d.k (d.j + 1)))
    (hrbG : ∀ lam : ℝ, RecoverGTop.rbG d ≤
      d.L.kLogCoef * frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1))
    (hsum : ∀ lam : ℝ, RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) + RecoverGTop.rbG d ≤
      2 * d.L.kLogCoef * d.epsS * (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1
        d.k (d.j + 1) /
        logGain d.P d.N1 d.k (d.j + 1)) :
    ∀ lam ∈ Icc (0 : ℝ) ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)),
      ∀ t' : ℝ,
      GrowthBox d.W d.L d.P d.eps d.epsS d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam)
        (d.j + 1) t' := by
  intro lam hl t' h2 hBJ hH hB hctrl
  have hE := GrowthExact.goalExact_of_standing d hst hC lam hl t' h2 hBJ hH hB hctrl
  have hl' : lam ∈ Icc 0 (su d).inp.lamMax := by rw [lamDom_eq] at hl; exact hl
  have hctrl' : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t := by
    simpa only [Nat.add_sub_cancel] using hctrl
  refine ⟨fun t ht ↦ ?_, hE.1, GrowthHit.pamp_strictMonoOn_of_control d hst hC hl hBJ hB hctrl'⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := hE.2 t ht
  obtain ⟨v1, v2⟩ := vartheta_box_of_standing d hst hC hl' hBJ hB hctrl' ht
  obtain ⟨r1, r2⟩ := exp_rho_box_of_standing d hst hC hl' hBJ hB hctrl' ht
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := coeff_printed_of_standing d hst hC hl' hBJ hB hctrl' ht
  obtain ⟨s1, s2⟩ := slopeRatio_printed_of_standing d hst hC hl' hBJ hB hctrl' ht
  obtain ⟨g1, g2⟩ := top_signs_of_standing d hst hC hl' hBJ hB hctrl' ht
  simp only [Nat.add_sub_cancel] at c3 c4 c7 c8 ⊢
  exact ⟨e1, e2, e3, e4, e5, v1, v2, r1, r2, c1, c2, c3, c4, c5, c6, c7, c8, s1, s2,
    fun hto ↦ rates_printed_of_standing d hst hC hl' hBJ hB hctrl' (hraG lam) (hrbG lam)
      (hsum lam) hto, g1, g2⟩

end BoxAssembly

section Closed

/-- Domination of the coefficient rate caps: for every datum in standing, the growth caps `raG` and
`rbG` on the logarithmic derivatives of `a` and `b` are within the letters `kLogCoef 𝔰` and their
sum within `2 kLogCoef εs Γ / L`. -/
@[expose] def RateCapsDom : Prop :=
  ∀ (d : LeafData), GenStanding d →
    RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) ≤
        d.L.kLogCoef * (RecoverGTop.frakSG d +
          d.epsS * RecoverGTop.GamTopG d / RecoverGTop.LTopG d) ∧
      RecoverGTop.rbG d ≤ d.L.kLogCoef * RecoverGTop.frakSG d ∧
      RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) + RecoverGTop.rbG d ≤
        2 * d.L.kLogCoef * d.epsS * RecoverGTop.GamTopG d / RecoverGTop.LTopG d ∧
      (d.j = 1 → RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) = 0 ∧ RecoverGTop.rbG d = 0)

/-- The pre-standing hypotheses at stage `n + 1` from valid letters, the domination, an admissible
compatible design, `ε` and `εs` in range with `SmallEnough`, the model links, an admissible order
sequence, the schedule facts, Hypothesis (H) at the earlier stages and at `n + 1`, and no default at
the earlier stages. -/
theorem preStanding_of_heads {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ}
    (hW : W.Valid) (hL : L.Valid) (hLD : L.Dominates W P) (hP : P.Admissible) (hPW : P.Compatible W)
    (hε : 0 < ε) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs)
    (hSE : SmallEnough W L P ε εs)
    (hML : ModelLinks W L P εs) (hk : KAdmissible P k)
    (hSF : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) {n : ℕ} (hn : 1 ≤ n)
    (hHb : ∀ j : ℕ, 2 ≤ j → j ≤ n + 1 - 1 → hypH W L P ε εs N1 k (Protocol.readout W P N1 k) j)
    (hNDb : ∀ j : ℕ, j < n + 1 - 1 →
      Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1)) :
    GenSlots.GenPreStanding W L P ε εs N1 k n :=
  ⟨hW, hL, hLD, hP, hPW, hε, hεle, hεs, hSE, hML, hk, hSF, hn,
    fun j h2 hj ↦ hHb j h2 (by omega), fun j hj ↦ hNDb j (by omega), hH⟩

/-- Step G in box form along every member of the kick family, from the leaf slots and the rate-cap
domination. -/
theorem growthBoxClosed_of_rateCaps (hGH : GenHeads recordOf) (hBF : BoxFactsSlot)
    (hGS : GenSchedSlot)
    (hCF : ConstsFactsOfLetters) (hcaps : RateCapsDom) : GrowthBoxStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw m hm hND hHb
      hNDb hH lam hlam t'
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have s := preStanding_of_heads hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw (by omega) hHb hNDb hH
  obtain ⟨hst, hC⟩ := standing_of_pre hGH hBF hGS hCF s
  obtain ⟨hra, hrb, hsum, hzero⟩ := hcaps _ hst
  have hc := fun l : ℝ ↦ GrowthRun.rate_letters_of_caps _ hst l hra hrb hsum hzero
  exact growthBox_of_standing _ hst hC (fun l ↦ (hc l).1) (fun l ↦ (hc l).2.1)
      (fun l ↦ (hc l).2.2) lam hlam t'

end Closed

end AffineCore.Construction.StageAnalysis.GrowthBox
