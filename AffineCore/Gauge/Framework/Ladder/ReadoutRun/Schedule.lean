/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Gauge.Framework.Ladder.MasterRows
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Statement.StdHypS
public import AffineCore.Gauge.Statement.TimeRegularity.AngleForm
public import AffineCore.Gauge.Statement.TimeRegularity.Table
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Gauge.Proofs.TimeRegularity.CovectorLengthSizes
import BoussinesqBlowup.ReducedSystem.Prufer
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore

/-!
# The readout run and its schedule

`ofReadout` builds a `MasterRun` from the skeleton readout `S` of the protocol: clocks `X = Λ Γ`,
the scales, tilts, rates and times of the stages, and the readings of `S` (angle gaps, log lengths,
amplitudes, tilts, pair angles, the effective gradients `calG`, the top pair `Ytop`, the stirring
angle). `rowsHold_iff` unfolds the rows of the run into the rows of Proposition 4.11 for the
readout.

The `sched_...` lemmas read the schedule families off the standing hypotheses and derive the sums
and smallness bounds the facts of the run ask for, such as `sched_sig_sum_le` and
`sched_s_sig_sq_sum_le_Gam`. The `readout_...` lemmas read the Lemma S facts: stage times, windows,
landing amplitudes and the blend bounds.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup Ladders TimeRegularity

namespace MasterRun

/-- The base constants of the run: `max 1 (1 + etaN (j+1) + eta2N (j+1))` from the profile
bounds. -/
@[expose]
def nuOf (B : ProfileBounds) : CSeq := CSeq.ofBounds fun j ↦ 1 + B.etaN (j + 1) + B.eta2N (j + 1)

/-- Values of `nuOf`. -/
@[simp] theorem nuOf_apply (B : ProfileBounds) (j : ℕ) :
    nuOf B j = max 1 (1 + B.etaN (j + 1) + B.eta2N (j + 1)) := by rfl

/-- The master run of the protocol readout. -/
@[expose] def ofReadout (W : StageWindows) (A : Letters) (P : DesignParams) (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : MasterRun where
  W := W
  A := A
  X := rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)
  sig := S.sigma
  s := S.sTilt P N1 k
  Gam := S.Gam P N1 k
  varpi := S.varpi P N1 k
  P := P
  eps := ε
  tIn := S.tIn
  tA := S.tA
  t1 := S.tOne
  tB := S.tB
  vartheta := S.vartheta
  rho := S.rho
  zetaAbs := fun q t ↦ ‖S.zeta q t‖
  Pamp := S.Pamp
  Omega := S.Omega
  phi := S.tilt
  theta := S.thetaPair
  Aamp := S.Aamp P N1
  G := S.calG P N1 k
  Y := S.Ytop P N1
  psi := S.psi
  Ninv := fun q ↦ (N P N1 q)⁻¹
  lam := S.lam
  L := SkeletonReadout.Lam P N1 k
  Nsch := N P N1
  zeta1T1 := fun l ↦ (S.zeta l (S.tOne l)) 0
  nu := nuOf B

/-- The rows of the readout run are the rows of Proposition 4.11 for the readout, at every stage. -/
theorem rowsHold_iff {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (H : (ofReadout W A P B ε N1 k S).Facts) (C : CSeq) (n : ℕ) :
    RowsHold ((ofReadout W A P B ε N1 k S).rowSystem H) C n ↔
      ∀ l : ℕ, 1 ≤ l →
        RowE1 W C n l (S.tIn l) (S.tB l)
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.sTilt P N1 k)
            S.vartheta ∧
          RowE2rho W C n l (S.tIn l) (S.tB l)
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.Gam P N1 k) S.rho ∧
          RowE2zeta W C n l (S.tIn l) (S.tB l)
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.Gam P N1 k)
            (fun q t ↦ ‖S.zeta q t‖) ∧
          RowE3 ε C n l (S.tIn l) (S.tB l)
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma S.tB S.Pamp ∧
          RowE4 W C n l (S.tIn l) (S.tB l)
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma S.Omega ∧
          RowE5 W P ε C n l S.tIn S.tA S.tOne S.tB
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) (S.sTilt P N1 k)
            (S.varpi P N1 k) S.tilt ∧
          RowE6 W C n l (S.tIn l) (S.tB l)
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Pamp (S.Ytop P N1) ∧
          RowE7theta W P ε C n l (S.tIn l) (S.tB l)
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.sTilt P N1 k)
            S.thetaPair ∧
          RowE7A W ε C n l (S.tIn l) (S.tB l)
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.Gam P N1 k)
            (S.Aamp P N1) ∧
          RowE7G W ε C n l (S.tIn l) (S.tB l)
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.sigma (S.Gam P N1 k)
            (S.calG P N1 k) ∧
          RowE7psi P C n l (S.tIn l) (S.tB l)
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) (S.varpi P N1 k) S.psi := by
  constructor
  · intro h l hl
    exact ⟨h .E1 l hl, h .E2rho l hl, h .E2zeta l hl, h .E3 l hl, h .E4 l hl, h .E5 l hl,
      h .E6 l hl, h .E7theta l hl, h .E7A l hl, h .E7G l hl, h .E7psi l hl⟩
  · intro h r
    cases r with
    | E1 => exact fun l hl ↦ (h l hl).1
    | E2rho => exact fun l hl ↦ (h l hl).2.1
    | E2zeta => exact fun l hl ↦ (h l hl).2.2.1
    | E3 => exact fun l hl ↦ (h l hl).2.2.2.1
    | E4 => exact fun l hl ↦ (h l hl).2.2.2.2.1
    | E5 => exact fun l hl ↦ (h l hl).2.2.2.2.2.1
    | E6 => exact fun l hl ↦ (h l hl).2.2.2.2.2.2.1
    | E7theta => exact fun l hl ↦ (h l hl).2.2.2.2.2.2.2.1
    | E7A => exact fun l hl ↦ (h l hl).2.2.2.2.2.2.2.2.1
    | E7G => exact fun l hl ↦ (h l hl).2.2.2.2.2.2.2.2.2.1
    | E7psi => exact fun l hl ↦ (h l hl).2.2.2.2.2.2.2.2.2.2

/-- The rows of the readout run are `RowsAt` at every stage. -/
theorem rowsHold_iff_rowsAt {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (H : (ofReadout W A P B ε N1 k S).Facts) (C : CSeq) (n : ℕ) :
    RowsHold ((ofReadout W A P B ε N1 k S).rowSystem H) C n ↔
      ∀ l : ℕ, 1 ≤ l → RowsAt W P ε N1 k S C n l :=
  rowsHold_iff H C n

section SchedBlock

/-- The standing hypotheses give the clock law of the scales up to every `n`. -/
private theorem sched_clockLaw_of_std {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) (n : ℕ) :
    SchedClockLaw W P N1 S.sigma n := by
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  exact ⟨hS.sigma_zero, fun j hj _ ↦ ⟨hS.sigma_pos j, hS.clock_window hj⟩⟩

/-- All fifteen schedule families at stage `m` for the readout, from the standing hypotheses and the
schedule facts. -/
private theorem sched_at {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) :
    SchedS1 εs S.sigma m ∧
    SchedS2 W P N1 S.sigma m ∧
    SchedS3 W P εs N1 k (S.sTilt P N1 k) (S.varpi P N1 k) m ∧
    SchedS4 εs (S.sTilt P N1 k) m ∧
    SchedS5 W P εs N1 k m ∧
    SchedS6 P εs N1 k S.sigma m ∧
    SchedS7 W P εs N1 S.sigma (S.Gam P N1 k) m ∧
    SchedS8 W P εs N1 S.sigma (S.sTilt P N1 k) (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ∧
    SchedS9 P εs N1 k S.sigma (S.sTilt P N1 k) (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)
      (S.varpi P N1 k) m ∧
    sched_S10 εs S.sigma (S.sTilt P N1 k) (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ∧
    sched_S11 P εs (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (S.varpi P N1 k) m ∧
    sched_S12 εs S.sigma (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ∧
    sched_S13 P εs N1 k S.sigma (S.varpi P N1 k) m ∧
    sched_S14 P εs N1 k S.sigma (S.sTilt P N1 k) (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ∧
    sched_S15 P εs N1 m :=
  hsched m (sched_clockLaw_of_std h (m - 1))

/-- The standing hypotheses give `0 < ε ≤ 1/4`. -/
private theorem sched_eps_range {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) :
    0 < ε ∧ ε ≤ 1 / 4 :=
  ⟨h.eps_pos, h.eps_le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩

/-- The planting tilts of the readout are nonnegative for `N_1 ≥ 1`. -/
theorem sched_sTilt_nonneg {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) (hN1 : 1 ≤ N1)
    (j : ℕ) : 0 ≤ S.sTilt P N1 k j := by
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  change 0 ≤ stageTilt P j (logGain P N1 k j) (S.sigma (j - 2)) (S.sigma (j - 1))
  rw [stageTilt]
  split_ifs with hj
  · exact h.admissible.sStar_pos.le
  · have hj2 : 1 ≤ j := by omega
    have hL : 0 ≤ logGain P N1 k j := by
      rw [logGain, beta]
      exact mul_nonneg (by positivity)
          (Real.log_nonneg (Construction.Cascade.OrderChoice.one_le_N P hN1 j hj2))
    exact div_nonneg (mul_nonneg hL (hS.sigma_pos _).le) (hS.sigma_pos _).le

/-- The family `SchedS1` at stage `m`. -/
private theorem sched_item1 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) : SchedS1 εs S.sigma m :=
  (sched_at h hsched m).1

/-- The family `SchedS3` at stage `m`. -/
private theorem sched_item3 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) :
    SchedS3 W P εs N1 k (S.sTilt P N1 k) (S.varpi P N1 k) m :=
  (sched_at h hsched m).2.2.1

/-- The family `SchedS4` at stage `m`. -/
private theorem sched_item4 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) : SchedS4 εs (S.sTilt P N1 k) m :=
  (sched_at h hsched m).2.2.2.1

/-- The family `SchedS5` at stage `m`. -/
private theorem sched_item5 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) : SchedS5 W P εs N1 k m :=
  (sched_at h hsched m).2.2.2.2.1

/-- The family `SchedS7` at stage `m`. -/
private theorem sched_item7 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) :
    SchedS7 W P εs N1 S.sigma (S.Gam P N1 k) m :=
  (sched_at h hsched m).2.2.2.2.2.2.1

/-- The family `SchedS8` at stage `m`. -/
private theorem sched_item8 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) :
    SchedS8 W P εs N1 S.sigma (S.sTilt P N1 k) (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m :=
  (sched_at h hsched m).2.2.2.2.2.2.2.1

/-- The family `SchedS9` at stage `m`. -/
private theorem sched_item9 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) :
    SchedS9 P εs N1 k S.sigma (S.sTilt P N1 k) (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)
      (S.varpi P N1 k) m :=
  (sched_at h hsched m).2.2.2.2.2.2.2.2.1

/-- The family `sched_S10` at stage `m`. -/
private theorem sched_item10 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) :
    sched_S10 εs S.sigma (S.sTilt P N1 k) (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m :=
  (sched_at h hsched m).2.2.2.2.2.2.2.2.2.1

/-- The family `sched_S11` at stage `m`. -/
private theorem sched_item11 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) :
    sched_S11 P εs (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (S.varpi P N1 k) m :=
  (sched_at h hsched m).2.2.2.2.2.2.2.2.2.2.1

/-- The family `sched_S13` at stage `m`. -/
private theorem sched_item13 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) :
    sched_S13 P εs N1 k S.sigma (S.varpi P N1 k) m :=
  (sched_at h hsched m).2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The family `sched_S14` at stage `m`. -/
private theorem sched_item14 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) :
    sched_S14 P εs N1 k S.sigma (S.sTilt P N1 k) (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m :=
  (sched_at h hsched m).2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The standing hypotheses give `Λ_1 ≥ 1`. -/
private theorem readout_one_le_Lambda1 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) :
    1 ≤ P.Lambda1 := by
  have h1 := h.valid.vbar_gt
  have h2 := h.compatible.vbar_lt_cLam
  have h3 := h.compatible.Lambda1_ge
  have h4 := h.admissible.one_le_H2
  nlinarith

/-- From `SchedS1`: `(1 - εs) Σ_{p < q-1} σ_p / σ_{q-1} ≤ εs`. -/
private theorem sched_S1_prev {εs : ℝ} {sig : ℕ → ℝ} {m : ℕ} (h : SchedS1 εs sig m) :
    ∀ q : ℕ, 2 ≤ q → q ≤ m → (1 - εs) * (∑ p ∈ Finset.range (q - 1), clockQuot sig p q) ≤ εs :=
  h.2.2.2.2.2

/-- From `SchedS3`: `s_j ≤ εs` and `ϖ_j ≤ εs` for `j ≥ 2`. -/
private theorem sched_S3_small {W : StageWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {s varpi : ℕ → ℝ} {m : ℕ} (h : SchedS3 W P εs N1 k s varpi m) :
    ∀ j : ℕ, 2 ≤ j → j ≤ m → s j ≤ εs ∧ varpi j ≤ εs :=
  fun j hj hjm ↦ ⟨(h.1 j hj hjm).2.1, (h.1 j hj hjm).2.2.2.1⟩

/-- From `SchedS5`: `L_l > 0` and `εs L_l ≥ 1`. -/
private theorem sched_S5_gain {W : StageWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : SchedS5 W P εs N1 k m) :
    ∀ l : ℕ, 1 ≤ l → l ≤ m → 0 < logGain P N1 k l ∧ 1 ≤ εs * logGain P N1 k l :=
  fun l hl hlm ↦ ⟨(h.1 l hl hlm).1, (h.1 l hl hlm).2.1⟩

/-- From `SchedS7`: `A_0 ≤ εs σ_{l-1} Γ_l` for `l ≥ 2`. -/
private theorem sched_S7_A0 {W : StageWindows} {P : DesignParams} {εs N1 : ℝ} {sig Gam : ℕ → ℝ}
    {m : ℕ} (h : SchedS7 W P εs N1 sig Gam m) :
    ∀ l : ℕ, 2 ≤ l → l ≤ m → P.A0 ≤ εs * unitU sig Gam l :=
  h.2.2.1

/-- From `SchedS8`: `Γ_j ≤ Λ_j Γ_j` for `j ≥ 2`. -/
private theorem sched_S8_GamX {W : StageWindows} {P : DesignParams} {εs N1 : ℝ}
    {sig s Gam Lam : ℕ → ℝ} {m : ℕ} (h : SchedS8 W P εs N1 sig s Gam Lam m) :
    ∀ j : ℕ, 2 ≤ j → j ≤ m → Gam j ≤ rateX Gam Lam j :=
  h.2.2.2.2.1

/-- From `SchedS8`: `Γ_1 ≤ Λ_1 Γ_1` when `Λ_1 ≥ 1`. -/
private theorem sched_S8_GamX_one {W : StageWindows} {P : DesignParams} {εs N1 : ℝ}
    {sig s Gam Lam : ℕ → ℝ} {m : ℕ} (h : SchedS8 W P εs N1 sig s Gam Lam m) :
    1 ≤ m → 1 ≤ P.Lambda1 → Gam 1 ≤ rateX Gam Lam 1 :=
  h.2.2.2.2.2.1

/-- From `SchedS8`: the clocks `Λ_j Γ_j` increase. -/
private theorem sched_S8_Xstep {W : StageWindows} {P : DesignParams} {εs N1 : ℝ}
    {sig s Gam Lam : ℕ → ℝ} {m : ℕ} (h : SchedS8 W P εs N1 sig s Gam Lam m) :
    ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → rateX Gam Lam j ≤ rateX Gam Lam (j + 1) :=
  fun j hj hjm ↦ (h.2.2.2.2.2.2.1 j hj hjm).1

/-- From `SchedS9`: `s_j σ_{j-1} ≤ (1 + εs) Γ_j`, `Γ_j ≤ εs Λ_j Γ_j`, the steer weight bound and
`s_j ≤ εs ϖ_j`. -/
private theorem sched_S9_rel {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig s Gam Lam varpi : ℕ → ℝ} {m : ℕ} (h : SchedS9 P εs N1 k sig s Gam Lam varpi m) :
    ∀ j : ℕ, 2 ≤ j → j ≤ m →
      s j * sig (j - 1) ≤ (1 + εs) * Gam j ∧ Gam j ≤ εs * rateX Gam Lam j ∧
      steerWeight P.cLam P.sStar varpi j * sig (j - 1) ≤ (1 + εs) * rateX Gam Lam j ∧
      s j ≤ εs * steerWeight P.cLam P.sStar varpi j := by
  intro j hj hjm
  obtain ⟨-, -, -, -, h5, -, -, -, h9, -, -, h12, -, h14, -⟩ := h.1 j hj hjm
  exact ⟨h5, h9, h12, h14⟩

/-- From `sched_S10`: `Γ_j ≤ εs Γ_{j+1}` and the same for the clocks. -/
private theorem sched_S10_step {εs : ℝ} {sig s Gam Lam : ℕ → ℝ} {m : ℕ}
    (h : sched_S10 εs sig s Gam Lam m) :
    ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
      Gam j ≤ εs * Gam (j + 1) ∧ rateX Gam Lam j ≤ εs * rateX Gam Lam (j + 1) :=
  h.1

/-- From `sched_S10`: `Γ_j > 0` and the clocks are positive. -/
private theorem sched_S10_pos {εs : ℝ} {sig s Gam Lam : ℕ → ℝ} {m : ℕ}
    (h : sched_S10 εs sig s Gam Lam m) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 < Gam j ∧ 0 < rateX Gam Lam j :=
  fun j hj hjm ↦ ⟨(h.2 j hj hjm).1, (h.2 j hj hjm).2.1⟩

/-- From `sched_S11`: `ϖ_{j+1} ≤ εs ϖ_j`. -/
private theorem sched_S11_step {P : DesignParams} {εs : ℝ} {Gam Lam varpi : ℕ → ℝ} {m : ℕ}
    (h : sched_S11 P εs Gam Lam varpi m) :
    ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
      steerWeight P.cLam P.sStar varpi (j + 1) ≤ εs * steerWeight P.cLam P.sStar varpi j :=
  h.1

/-- From `sched_S11`: `0 < ϖ_j ≤ εs` for `j ≥ 2`. -/
private theorem sched_S11_small {P : DesignParams} {εs : ℝ} {Gam Lam varpi : ℕ → ℝ} {m : ℕ}
    (h : sched_S11 P εs Gam Lam varpi m) :
    ∀ j : ℕ, 2 ≤ j → j ≤ m →
      0 < steerWeight P.cLam P.sStar varpi j ∧ steerWeight P.cLam P.sStar varpi j ≤ εs :=
  h.2.1

/-- From `sched_S14`: the three bounds on `s_{l-1} σ_{l-2}`. -/
private theorem sched_S14_frak {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig s Gam Lam : ℕ → ℝ}
    {m : ℕ} (h : sched_S14 P εs N1 k sig s Gam Lam m) :
    ∀ l : ℕ, 3 ≤ l → l ≤ m →
      s (l - 1) * sig (l - 2) ≤ (1 + εs) * Gam (l - 1) ∧
      logGain P N1 k l * (s (l - 1) * sig (l - 2)) ≤ εs * Gam l ∧
      (1 - εs) * (∑ i ∈ Finset.Icc 1 (l - 2), sig i * s (i + 1)) ≤ s (l - 1) * sig (l - 2) := by
  intro l hl hlm
  obtain ⟨-, h2, h3, -, h5, -⟩ := h.1 l hl hlm
  exact ⟨h2, h3, h5⟩

/-- For the readout, `σ_i ≤ ε σ_{i+1}`. -/
theorem sched_sig_le_eps_sig_succ {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ i : ℕ, S.sigma i ≤ ε * S.sigma (i + 1) := by
  intro i
  have h1 := (sched_item1 h hsched (i + 2)).ratio (Nat.le_add_left 1 i) le_rfl
  rwa [Nat.add_sub_cancel] at h1

/-- For the readout, `Γ_j ≤ ε Γ_{j+1}`. -/
theorem sched_Gam_le_eps_Gam_succ {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ j : ℕ, 1 ≤ j → S.Gam P N1 k j ≤ ε * S.Gam P N1 k (j + 1) := fun j hj ↦
  (sched_S10_step (sched_item10 h hsched (j + 1)) j hj le_rfl).1

/-- For the readout, `X_j ≤ ε X_{j+1}`. -/
theorem sched_X_le_eps_X_succ {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ j : ℕ, 1 ≤ j →
      rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j
        ≤ ε * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (j + 1) := fun j hj ↦
  (sched_S10_step (sched_item10 h hsched (j + 1)) j hj le_rfl).2

/-- For the readout, `Σ_{j < i ≤ m} s_i ≤ ε s_j`. -/
theorem sched_s_tail_le {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) (hN1 : 1 ≤ N1)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ j m : ℕ, 1 ≤ j →
      ∑ i ∈ Finset.Icc (j + 1) m, S.sTilt P N1 k i ≤ ε * S.sTilt P N1 k j := by
  intro j m hj
  rcases le_or_gt j m with hjm | hmj
  · have h4 := sched_item4 h hsched m j m hj hjm le_rfl
    rwa [← Finset.Icc_add_one_left_eq_Ioc] at h4
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (sched_eps_range h).1.le (sched_sTilt_nonneg h hN1 j)

/-- For the readout, `s_j ≤ ε` for `j ≥ 2`. -/
theorem sched_s_le_eps {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ j : ℕ, 2 ≤ j → S.sTilt P N1 k j ≤ ε := fun j hj ↦
  (sched_S3_small (sched_item3 h hsched j) j hj le_rfl).1

/-- For the readout, `ϖ_j ≤ ε` for `j ≥ 2`. -/
theorem sched_varpi_le_eps {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ j : ℕ, 2 ≤ j → S.varpi P N1 k j ≤ ε := fun j hj ↦
  (sched_S3_small (sched_item3 h hsched j) j hj le_rfl).2

/-- For the readout, `s_j ≤ ε ϖ_j` for `j ≥ 2`. -/
theorem sched_s_le_eps_steer {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ j : ℕ, 2 ≤ j →
      S.sTilt P N1 k j ≤ ε * steerWeight P.cLam P.sStar (S.varpi P N1 k) j := fun j hj ↦
  (sched_S9_rel (sched_item9 h hsched j) j hj le_rfl).2.2.2

/-- For the readout, `s_j σ_{j-1} ≤ (1 + 2ε) Γ_j` for `j ≥ 2`. -/
theorem sched_s_sig_le_Gam {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ j : ℕ, 2 ≤ j →
      S.sTilt P N1 k j * S.sigma (j - 1) ≤ (1 + 2 * ε) * S.Gam P N1 k j := by
  intro j hj
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  have hε0 := (sched_eps_range h).1
  have hΓ : 0 ≤ S.Gam P N1 k j := (hS.Gam_pos (by omega)).le
  exact (sched_S9_rel (sched_item9 h hsched j) j hj le_rfl).1.trans
    (mul_le_mul_of_nonneg_right (by linarith) hΓ)

/-- For the readout, `Γ_j ≤ ε X_j` for `j ≥ 2`. -/
theorem sched_Gam_le_eps_X {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ j : ℕ, 2 ≤ j →
      S.Gam P N1 k j ≤ ε * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j := fun j hj ↦
  (sched_S9_rel (sched_item9 h hsched j) j hj le_rfl).2.1

/-- For the readout, the steer weights are at most `ε` for `j ≥ 2`. -/
theorem sched_steer_le_eps {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ j : ℕ, 2 ≤ j → steerWeight P.cLam P.sStar (S.varpi P N1 k) j ≤ ε := fun j hj ↦
  (sched_S11_small (sched_item11 h hsched j) j hj le_rfl).2

/-- For the readout, `σ_p / σ_{j-1} ≤ ε ϖ_j` for `p + 2 ≤ j`. -/
theorem sched_clockQuot_le_eps_steer {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ p j : ℕ, 2 ≤ j → p + 2 ≤ j →
      clockQuot S.sigma p j ≤ ε * steerWeight P.cLam P.sStar (S.varpi P N1 k) j :=
  fun p j hj hpj ↦
    sched_S13.clockQuot_le_steerWeight (sched_item13 h hsched j) (j := j) hj le_rfl (p := p) hpj

/-- For the readout, `A_0 ≤ ε σ_{l-1} Γ_l` for `l ≥ 2`. -/
theorem sched_A0_small {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ l : ℕ, 2 ≤ l → P.A0 ≤ ε * S.sigma (l - 1) * S.Gam P N1 k l := by
  intro l hl
  have h7 := sched_S7_A0 (sched_item7 h hsched l) l hl le_rfl
  rw [unitU] at h7
  rwa [mul_assoc]

/-- For the readout, `Γ_j ≤ X_j` for `j ≥ 1`. -/
theorem sched_Gam_le_X {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) (hΛ : 1 ≤ P.Lambda1) :
    ∀ j : ℕ, 1 ≤ j → S.Gam P N1 k j ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j := by
  intro j hj
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · obtain rfl : j = 1 := by omega
    exact sched_S8_GamX_one (sched_item8 h hsched 1) le_rfl hΛ
  · exact sched_S8_GamX (sched_item8 h hsched j) j hj2 le_rfl

/-- For the readout, the clocks are monotone. -/
theorem sched_X_mono {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ i j : ℕ, i ≤ j →
      rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) i
        ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j := by
  have hstep : ∀ j : ℕ, rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j
      ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (j + 1) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · apply le_of_eq
      simp [rateX, SkeletonReadout.Lam, SkeletonReadout.Gam, steerRate, stageRate, stageTilt]
    · exact sched_S8_Xstep (sched_item8 h hsched (j + 1)) j hj le_rfl
  intro i j hij
  exact monotone_nat_of_le_succ hstep hij

/-- For the readout, `s_{l-1} σ_{l-2} ≤ ε Γ_l` for `l ≥ 3`. -/
theorem sched_frak_s_le {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) (hN1 : 1 ≤ N1)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ l : ℕ, 3 ≤ l → S.sTilt P N1 k (l - 1) * S.sigma (l - 2) ≤ ε * S.Gam P N1 k l := by
  intro l hl
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  have hε := sched_eps_range h
  have h14 := (sched_S14_frak (sched_item14 h hsched l) l hl le_rfl).2.1
  have h5 := sched_S5_gain (sched_item5 h hsched l) l (by omega) le_rfl
  have hL1 : 1 ≤ logGain P N1 k l := by nlinarith [h5.2, hε.1, hε.2]
  have hfs : 0 ≤ S.sTilt P N1 k (l - 1) * S.sigma (l - 2) :=
    mul_nonneg (sched_sTilt_nonneg h hN1 _) (hS.sigma_pos _).le
  calc S.sTilt P N1 k (l - 1) * S.sigma (l - 2)
      = 1 * (S.sTilt P N1 k (l - 1) * S.sigma (l - 2)) := (one_mul _).symm
    _ ≤ logGain P N1 k l * (S.sTilt P N1 k (l - 1) * S.sigma (l - 2)) :=
        mul_le_mul_of_nonneg_right hL1 hfs
    _ ≤ ε * S.Gam P N1 k l := h14

/-- For the readout, the steer weights are nonnegative. -/
private theorem sched_steerWeight_nonneg {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P εs N1 k S.sigma) :
    ∀ j : ℕ, 1 ≤ j → 0 ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j := by
  intro j hj
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · obtain rfl : j = 1 := by omega
    change 0 ≤ S.varpi P N1 k 1
    unfold SkeletonReadout.varpi tiltAmplitude
    rw [ite_eq_left (le_refl 1)]
    have hΛ := readout_one_le_Lambda1 h
    exact (mul_pos (mul_pos h.admissible.cLam_pos (by linarith)) h.admissible.sStar_pos).le
  · exact (sched_S11_small (sched_item11 h hsched j) j hj2 le_rfl).1.le

/-- For the readout, the steer weights decrease along the stages. -/
private theorem sched_steerWeight_anti {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) {j i : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) :
    steerWeight P.cLam P.sStar (S.varpi P N1 k) i
      ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j := by
  have hε := sched_eps_range h
  induction i, hji using Nat.le_induction with
  | base => exact le_rfl
  | succ i hji ih =>
    have h11 := sched_S11_step (sched_item11 h hsched (i + 1)) i (hj.trans hji) le_rfl
    have h0 := sched_steerWeight_nonneg h hsched i (hj.trans hji)
    calc steerWeight P.cLam P.sStar (S.varpi P N1 k) (i + 1)
        ≤ ε * steerWeight P.cLam P.sStar (S.varpi P N1 k) i := h11
      _ ≤ 1 * steerWeight P.cLam P.sStar (S.varpi P N1 k) i :=
          mul_le_mul_of_nonneg_right (by linarith [hε.2]) h0
      _ ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j := by rw [one_mul]; exact ih

/-- For the readout, `σ_p ϖ_l ≤ (1 + 2ε) X_{p+1}` for `1 ≤ p < l`. -/
theorem sched_sig_steer_le_X {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ l p : ℕ, 2 ≤ l → 1 ≤ p → p + 1 ≤ l →
      S.sigma p * steerWeight P.cLam P.sStar (S.varpi P N1 k) l
        ≤ (1 + 2 * ε) * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (p + 1) := by
  intro l p _ hp hpl
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  have hε0 := (sched_eps_range h).1
  have hX0 : 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (p + 1) :=
    (sched_S10_pos (sched_item10 h hsched (p + 1)) (p + 1) (by omega) le_rfl).2.le
  have h9 := (sched_S9_rel (sched_item9 h hsched (p + 1)) (p + 1) (by omega) le_rfl).2.2.1
  rw [Nat.add_sub_cancel] at h9
  calc S.sigma p * steerWeight P.cLam P.sStar (S.varpi P N1 k) l
      ≤ S.sigma p * steerWeight P.cLam P.sStar (S.varpi P N1 k) (p + 1) :=
        mul_le_mul_of_nonneg_left (sched_steerWeight_anti h hsched (by omega) hpl)
          (hS.sigma_pos p).le
    _ = steerWeight P.cLam P.sStar (S.varpi P N1 k) (p + 1) * S.sigma p := mul_comm _ _
    _ ≤ (1 + ε) * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (p + 1) := h9
    _ ≤ (1 + 2 * ε) * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (p + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hX0

/-- `(1 - ε) x ≤ b` gives `x ≤ (1 + 2ε) b` for `0 < ε ≤ 1/4` and `b ≥ 0`. -/
private theorem sched_le_of_shrink {ε x b : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 4) (hb : 0 ≤ b)
    (hx : (1 - ε) * x ≤ b) : x ≤ (1 + 2 * ε) * b := by
  have hpos : 0 < 1 - ε := by linarith
  have hkey : 1 ≤ (1 + 2 * ε) * (1 - ε) := by nlinarith
  have h1 : x ≤ b / (1 - ε) := by
    rw [le_div_iff₀ hpos]; linarith
  have h2 : b / (1 - ε) ≤ (1 + 2 * ε) * b := by
    rw [div_le_iff₀ hpos, mul_assoc]
    calc b = b * 1 := (mul_one b).symm
      _ ≤ b * ((1 + 2 * ε) * (1 - ε)) := mul_le_mul_of_nonneg_left hkey hb
      _ = (1 + 2 * ε) * ((1 - ε) * b) := by ring
      _ = (1 + 2 * ε) * (b * (1 - ε)) := by ring
  linarith

/-- For the readout, `Σ_{1 ≤ p ≤ m} σ_p ≤ (1 + 2ε) σ_m`. -/
theorem sched_sig_sum_le {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ m : ℕ, ∑ p ∈ Finset.Icc 1 m, S.sigma p ≤ (1 + 2 * ε) * S.sigma m := by
  intro m
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  have hε := sched_eps_range h
  have hv := SchedS1.sum_sigma (sched_item1 h hsched (m + 1)) (q := m) le_rfl
  have hsub : ∑ p ∈ Finset.Icc 1 m, S.sigma p ≤ ∑ p ∈ Finset.range (m + 1), S.sigma p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦ (hS.sigma_pos p).le
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hp).2)
  refine sched_le_of_shrink hε (hS.sigma_pos m).le ?_
  calc (1 - ε) * ∑ p ∈ Finset.Icc 1 m, S.sigma p
      ≤ (1 - ε) * ∑ p ∈ Finset.range (m + 1), S.sigma p :=
        mul_le_mul_of_nonneg_left hsub (by linarith [hε.2])
    _ ≤ S.sigma m := hv

/-- For the readout, `Σ_{1 ≤ p ≤ q-2} σ_p ≤ ε σ_{q-1}`. -/
theorem sched_sig_sum_prev_le_quarter {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched4 : ScheduleFacts W P (ε / 4) N1 k S.sigma) :
    ∀ q : ℕ, 2 ≤ q → ∑ p ∈ Finset.Icc 1 (q - 2), S.sigma p ≤ ε * S.sigma (q - 1) := by
  intro q hq
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  have hε := sched_eps_range h
  have hσ : 0 < S.sigma (q - 1) := hS.sigma_pos _
  have h6 := sched_S1_prev (sched_item1 h hsched4 q) q hq le_rfl
  have hsum : ∑ p ∈ Finset.range (q - 1), clockQuot S.sigma p q
      = (∑ p ∈ Finset.range (q - 1), S.sigma p) / S.sigma (q - 1) := by
    simp only [clockQuot, Finset.sum_div]
  rw [hsum, ← mul_div_assoc, div_le_iff₀ hσ] at h6
  have hsub : ∑ p ∈ Finset.Icc 1 (q - 2), S.sigma p ≤ ∑ p ∈ Finset.range (q - 1), S.sigma p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦ (hS.sigma_pos p).le
    have := (Finset.mem_Icc.1 hp).2
    exact Finset.mem_range.2 (by omega)
  have hnn : 0 ≤ ∑ p ∈ Finset.range (q - 1), S.sigma p :=
    Finset.sum_nonneg fun p _ ↦ (hS.sigma_pos p).le
  nlinarith [hε.1, hε.2, hσ]

/-- For the readout, the clock quotients from `p` sum to at most `1 + 2ε`. -/
theorem sched_kap_sum_le {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ p m : ℕ,
      ∑ j ∈ Finset.range (m + 1), (if p + 1 ≤ j then clockQuot S.sigma p j else 0)
        ≤ 1 + 2 * ε := by
  intro p m
  have hε := sched_eps_range h
  have h4 := SchedS1.sum_clockQuot (sched_item1 h hsched m) p (n := m) le_rfl
  have hEq : ∑ j ∈ Finset.range (m + 1), (if p + 1 ≤ j then clockQuot S.sigma p j else 0)
      = ∑ j ∈ Finset.Ioc p m, clockQuot S.sigma p j := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  rw [hEq]
  have := sched_le_of_shrink hε zero_le_one h4
  linarith

/-- For the readout, `Σ σ_p s_{p+1} ≤ (1 + 2ε) s_{q-1} σ_{q-2}`. -/
theorem sched_sig_s_sum_le {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) (hN1 : 1 ≤ N1)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ q : ℕ, 3 ≤ q →
      ∑ p ∈ Finset.Icc 1 (q - 2), S.sigma p * S.sTilt P N1 k (p + 1)
        ≤ (1 + 2 * ε) * (S.sTilt P N1 k (q - 1) * S.sigma (q - 2)) := by
  intro q hq
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  have h14 := (sched_S14_frak (sched_item14 h hsched q) q hq le_rfl).2.2
  exact sched_le_of_shrink (sched_eps_range h)
    (mul_nonneg (sched_sTilt_nonneg h hN1 _) (hS.sigma_pos _).le) h14

/-- For the readout, `Σ s_{p+1} σ_p² ≤ (1 + 2ε) s_{q-1} σ_{q-2}²`. -/
theorem sched_s_sig_sq_sum_le {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) (hN1 : 1 ≤ N1)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ q : ℕ, 3 ≤ q →
      ∑ p ∈ Finset.Icc 1 (q - 2), S.sTilt P N1 k (p + 1) * S.sigma p ^ 2 ≤
        (1 + 2 * ε) * (S.sTilt P N1 k (q - 1) * S.sigma (q - 2) ^ 2) := by
  intro q hq
  have h14 := sched_S14.sum_s_sigma_sq (sched_item14 h hsched (q - 1)) (j := q - 2) (by omega)
    (by omega)
  have e : q - 2 + 1 = q - 1 := by omega
  rw [e] at h14
  exact sched_le_of_shrink (sched_eps_range h)
    (mul_nonneg (sched_sTilt_nonneg h hN1 _) (sq_nonneg _)) h14

/-- For the readout, `Σ s_{p+1} σ_p² ≤ ε σ_{q-1} Γ_q`. -/
theorem sched_s_sig_sq_sum_le_Gam {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) (hN1 : 1 ≤ N1)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ q : ℕ, 2 ≤ q →
      ∑ p ∈ Finset.Icc 1 (q - 2), S.sTilt P N1 k (p + 1) * S.sigma p ^ 2 ≤
        ε * (S.sigma (q - 1) * S.Gam P N1 k q) := by
  intro q hq
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  have hε := sched_eps_range h
  have hΓ : 0 < S.Gam P N1 k q := hS.Gam_pos (by omega)
  have hσ : 0 < S.sigma (q - 1) := hS.sigma_pos _
  have hε0 := hε.1
  rcases Nat.lt_or_ge q 3 with hq3 | hq3
  · obtain rfl : q = 2 := by omega
    rw [show (2 : ℕ) - 2 = 0 from rfl, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg hε0.le (mul_nonneg hσ.le hΓ.le)
  · have hA := sched_S14.sum_s_sigma_sq (sched_item14 h hsched (q - 1)) (j := q - 2) (by omega)
      (by omega)
    have e : q - 2 + 1 = q - 1 := by omega
    rw [e] at hA
    have hB := (sched_S14_frak (sched_item14 h hsched q) q hq3 le_rfl).1
    have hC := (sched_S10_step (sched_item10 h hsched q) (q - 1) (by omega) (by omega)).1
    have e2 : q - 1 + 1 = q := by omega
    rw [e2] at hC
    have hD := (sched_item1 h hsched q).ratio (j := q - 1) (by omega) (by omega)
    have e3 : q - 1 - 1 = q - 2 := by omega
    rw [e3] at hD
    have hσ2 : 0 ≤ S.sigma (q - 2) := (hS.sigma_pos _).le
    have hΓ1 : 0 ≤ S.Gam P N1 k (q - 1) := (hS.Gam_pos (by omega)).le
    have hsum0 : 0 ≤ ∑ p ∈ Finset.Icc 1 (q - 2), S.sTilt P N1 k (p + 1) * S.sigma p ^ 2 :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (sched_sTilt_nonneg h hN1 _) (sq_nonneg _)
    have h1 : S.sTilt P N1 k (q - 1) * S.sigma (q - 2) ^ 2
        ≤ (1 + ε) * ε * ε * (S.sigma (q - 1) * S.Gam P N1 k q) := by
      calc S.sTilt P N1 k (q - 1) * S.sigma (q - 2) ^ 2
          = (S.sTilt P N1 k (q - 1) * S.sigma (q - 2)) * S.sigma (q - 2) := by ring
        _ ≤ ((1 + ε) * S.Gam P N1 k (q - 1)) * (ε * S.sigma (q - 1)) :=
            mul_le_mul hB hD hσ2 (mul_nonneg (by linarith) hΓ1)
        _ ≤ ((1 + ε) * (ε * S.Gam P N1 k q)) * (ε * S.sigma (q - 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by linarith))
              (mul_nonneg hε0.le hσ.le)
        _ = (1 + ε) * ε * ε * (S.sigma (q - 1) * S.Gam P N1 k q) := by ring
    have hT : 0 ≤ S.sigma (q - 1) * S.Gam P N1 k q := mul_nonneg hσ.le hΓ.le
    have h2 : (1 + ε) * ε * ε * (S.sigma (q - 1) * S.Gam P N1 k q)
        ≤ (5 / 16) * (ε * (S.sigma (q - 1) * S.Gam P N1 k q)) := by
      have hεε : ε * ε ≤ 1 / 4 * ε := by nlinarith [hε.2, hε0]
      have h54 : (1 + ε) * ε * ε ≤ 5 / 16 * ε := by nlinarith [hεε, hε.2, hε0]
      calc (1 + ε) * ε * ε * (S.sigma (q - 1) * S.Gam P N1 k q)
          ≤ 5 / 16 * ε * (S.sigma (q - 1) * S.Gam P N1 k q) := mul_le_mul_of_nonneg_right h54 hT
        _ = (5 / 16) * (ε * (S.sigma (q - 1) * S.Gam P N1 k q)) := by ring
    have h3 : (3 / 4) * ∑ p ∈ Finset.Icc 1 (q - 2), S.sTilt P N1 k (p + 1) * S.sigma p ^ 2
        ≤ (1 - ε) * ∑ p ∈ Finset.Icc 1 (q - 2), S.sTilt P N1 k (p + 1) * S.sigma p ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hε.2]) hsum0
    linarith

/-- For the readout, twice the summed `E2` amplitudes is at most one. -/
theorem sched_ampE2_sum_small {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ l q : ℕ, 2 ≤ q → q ≤ l →
      2 * ∑ j ∈ Finset.range (l + 1),
        (if q ≤ j then S.Gam P N1 k q / rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j
          * clockQuot S.sigma (q - 1) j else 0) ≤ 1 := by
  intro l q hq _
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  have hε := sched_eps_range h
  have hXpos : ∀ j : ℕ, 1 ≤ j → 0 < rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j :=
    fun j hj ↦ (sched_S10_pos (sched_item10 h hsched j) j hj le_rfl).2
  have hΓ0 : 0 ≤ S.Gam P N1 k q := (hS.Gam_pos (by omega)).le
  have hΓX := sched_Gam_le_eps_X h hsched q hq
  have hkap0 : ∀ j : ℕ, 0 ≤ clockQuot S.sigma (q - 1) j := fun j ↦
    div_nonneg (hS.sigma_pos _).le (hS.sigma_pos _).le
  have hterm : ∀ j ∈ Finset.Icc q l,
      S.Gam P N1 k q / rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j
          * clockQuot S.sigma (q - 1) j ≤ ε * clockQuot S.sigma (q - 1) j := by
    intro j hj
    have hqj := (Finset.mem_Icc.1 hj).1
    have hXq := hXpos q (by omega)
    refine mul_le_mul_of_nonneg_right ?_ (hkap0 j)
    calc S.Gam P N1 k q / rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j
        ≤ S.Gam P N1 k q / rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) q :=
          div_le_div_of_nonneg_left hΓ0 hXq (sched_X_mono h hsched q j hqj)
      _ ≤ ε := by rw [div_le_iff₀ hXq]; exact hΓX
  have hEq : ∑ j ∈ Finset.range (l + 1),
      (if q ≤ j then S.Gam P N1 k q / rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j
          * clockQuot S.sigma (q - 1) j else 0)
      = ∑ j ∈ Finset.Icc q l, S.Gam P N1 k q / rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j
          * clockQuot S.sigma (q - 1) j := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hEq]
  have h4 := SchedS1.sum_clockQuot (sched_item1 h hsched l) (q - 1) (n := l) le_rfl
  have e : Finset.Ioc (q - 1) l = Finset.Icc q l := by grind
  rw [e] at h4
  have hsum : ∑ j ∈ Finset.Icc q l, S.Gam P N1 k q
      / rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j * clockQuot S.sigma (q - 1) j
      ≤ ε * ∑ j ∈ Finset.Icc q l, clockQuot S.sigma (q - 1) j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hK0 : 0 ≤ ∑ j ∈ Finset.Icc q l, clockQuot S.sigma (q - 1) j :=
    Finset.sum_nonneg fun j _ ↦ hkap0 j
  have hK1 : (3 / 4) * ∑ j ∈ Finset.Icc q l, clockQuot S.sigma (q - 1) j
      ≤ (1 - ε) * ∑ j ∈ Finset.Icc q l, clockQuot S.sigma (q - 1) j :=
    mul_le_mul_of_nonneg_right (by linarith [hε.2]) hK0
  linarith

/-- For the readout, the weights `ŝ` sum to at most `(1 + 2ε) s_{p+1}`. -/
theorem sched_sHat_sum_le {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) (hN1 : 1 ≤ N1)
    (hsched : ScheduleFacts W P ε N1 k S.sigma) :
    ∀ p kk l : ℕ, p < kk →
      ∑ j ∈ Finset.range (l + 1),
        (if p + 1 ≤ j then sHat (S.sTilt P N1 k) S.sigma kk j else 0)
        ≤ (1 + 2 * ε) * S.sTilt P N1 k (p + 1) := by
  intro p kk l hpk
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  have hε := sched_eps_range h
  have hε0 := hε.1
  have hs0 : ∀ j, 0 ≤ S.sTilt P N1 k j := sched_sTilt_nonneg h hN1
  have hσ : ∀ j, 0 < S.sigma j := hS.sigma_pos
  have hkk1 : ∀ j : ℕ, 1 ≤ j → clockQuot S.sigma (j - 1) j = 1 := fun j _ ↦
    div_self (hσ _).ne'
  have hdec : ∀ j : ℕ, (if p + 1 ≤ j then sHat (S.sTilt P N1 k) S.sigma kk j else 0)
      = (if p + 1 ≤ j ∧ j ≤ kk then S.sTilt P N1 k j else 0)
        + (if kk + 1 ≤ j then S.sTilt P N1 k kk * clockQuot S.sigma (kk - 1) j else 0) := by
    intro j
    by_cases hpj : p + 1 ≤ j
    · rw [ite_eq_left hpj]
      by_cases hjk : j ≤ kk
      · rw [ite_eq_left ⟨hpj, hjk⟩, ite_eq_right (by omega), add_zero, sHat, min_eq_left hjk,
          hkk1 j (by omega), mul_one]
      · rw [ite_eq_right (fun h' ↦ hjk h'.2), ite_eq_left (by omega), zero_add, sHat,
          min_eq_right (by omega)]
    · rw [ite_eq_right hpj, ite_eq_right (fun h' ↦ hpj h'.1), ite_eq_right (by omega), add_zero]
  rw [Finset.sum_congr rfl (fun j _ ↦ hdec j), Finset.sum_add_distrib]
  have hA : ∑ j ∈ Finset.range (l + 1), (if p + 1 ≤ j ∧ j ≤ kk then S.sTilt P N1 k j else 0)
      ≤ ∑ j ∈ Finset.Icc (p + 1) kk, S.sTilt P N1 k j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hs0 j
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact Finset.mem_Icc.2 hj.2
  have hB : ∑ j ∈ Finset.range (l + 1),
      (if kk + 1 ≤ j then S.sTilt P N1 k kk * clockQuot S.sigma (kk - 1) j else 0)
      = S.sTilt P N1 k kk * ∑ j ∈ Finset.Icc (kk + 1) l, clockQuot S.sigma (kk - 1) j := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  have hB' : ∑ j ∈ Finset.Icc (kk + 1) l, clockQuot S.sigma (kk - 1) j ≤ 4 / 3 * ε := by
    rcases Nat.lt_or_ge l kk with hlk | hlk
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      positivity
    · have h4 := SchedS1.sum_clockQuot (sched_item1 h hsched l) (kk - 1) (n := l) le_rfl
      have e : Finset.Ioc (kk - 1) l = insert kk (Finset.Icc (kk + 1) l) := by grind
      rw [e, Finset.sum_insert (by simp), hkk1 kk (by omega)] at h4
      have h0 : 0 ≤ ∑ j ∈ Finset.Icc (kk + 1) l, clockQuot S.sigma (kk - 1) j :=
        Finset.sum_nonneg fun j _ ↦ div_nonneg (hσ _).le (hσ _).le
      nlinarith [hε.2, h0, h4]
  rw [hB]
  have hAk : ∑ j ∈ Finset.Icc (p + 1) kk, S.sTilt P N1 k j
      = S.sTilt P N1 k (p + 1) + ∑ j ∈ Finset.Icc (p + 1 + 1) kk, S.sTilt P N1 k j := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : p + 1 ≤ kk),
        Finset.sum_insert (by simp)]
  have hT : ∑ j ∈ Finset.Icc (p + 1 + 1) kk, S.sTilt P N1 k j ≤ ε * S.sTilt P N1 k (p + 1) :=
    sched_s_tail_le h hN1 hsched (p + 1) kk (by omega)
  have hsp : 0 ≤ S.sTilt P N1 k (p + 1) := hs0 _
  have hsk : 0 ≤ S.sTilt P N1 k kk := hs0 _
  have hBk : S.sTilt P N1 k kk * ∑ j ∈ Finset.Icc (kk + 1) l, clockQuot S.sigma (kk - 1) j
      ≤ S.sTilt P N1 k kk * (4 / 3 * ε) := mul_le_mul_of_nonneg_left hB' hsk
  rcases Nat.lt_or_ge kk (p + 2) with hk2 | hk2
  · obtain rfl : kk = p + 1 := by omega
    have hT0 : ∑ j ∈ Finset.Icc (p + 1 + 1) (p + 1), S.sTilt P N1 k j = 0 := by norm_num
    rw [hT0, add_zero] at hAk
    nlinarith [hA, hAk, hBk, hsp, hε0]
  · have hkT : S.sTilt P N1 k kk ≤ ∑ j ∈ Finset.Icc (p + 1 + 1) kk, S.sTilt P N1 k j :=
      Finset.single_le_sum (fun j _ ↦ hs0 j) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    have hBk' : S.sTilt P N1 k kk * (4 / 3 * ε) ≤ (ε * S.sTilt P N1 k (p + 1)) * (4 / 3 * ε) :=
      mul_le_mul_of_nonneg_right (hkT.trans hT) (by positivity)
    nlinarith [hA, hAk, hBk, hBk', hT, hsp, hε0, hε.2]

end SchedBlock

section SteerData
open Real

/-- From the Lemma S facts: the angle gaps `ϑ_l` with `l ≥ 2` are positive on the window. -/
theorem readout_acc_vartheta_pos {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {l : ℕ} (hl : 2 ≤ l)
    {t : ℝ}
    (ht : t ∈ S.Iwin l) : 0 < S.vartheta l t :=
  (hS.e.2.1 l hl t ht).2.2.2.2.1

/-- From the Lemma S facts: the previous tilt is at most `ε s_m` during the blend. -/
private theorem readout_acc_blend_tilt {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 2 ≤ m)
    {t : ℝ}
    (ht : t ∈ S.Blwin m) : |S.phi (m - 1) t| ≤ ε * S.sTilt P N1 k m :=
  ((hS.plus m (by omega)).2.2.2.1 hm t ht).1

/-- From the Lemma S facts: the first kick satisfies `(Λ_1/2 - 1/4) sin s_* ≤ λ_1 ≤ Λ_1 sin s_*`. -/
theorem readout_acc_lam_one {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) :
    (P.Lambda1 / 2 - 1 / 4) * Real.sin P.sStar ≤ S.lam 1 ∧
      S.lam 1 ≤ P.Lambda1 * Real.sin P.sStar :=
  (hS.plus 1 le_rfl).2.2.2.2.2.2.1 rfl

/-- From the Lemma S facts: the stirring angle is smooth on `[0, T_*)`. -/
theorem readout_acc_psi_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) :
    ContDiffOn ℝ ∞ S.psi (Ico 0 S.Tstar) :=
  hS.a.1

/-- The tilt reading of a layer is its tilt `φ_j`. -/
private theorem steer2_tilt_of_ne_zero (S : SkeletonReadout) {j : ℕ} (hj : j ≠ 0) (t : ℝ) :
    S.tilt j t = S.phi j t := by
  simp [SkeletonReadout.tilt, hj]

/-- The horizontal covector component at the blend end is at most `ζ_hi (C_ϑ + ε) s_l`. -/
theorem readout_zeta1T1_le' {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {l : ℕ}
    (hl : 2 ≤ l) : |(S.zeta l (S.tOne l)) 0| ≤ W.zetaHi * (W.Cvth + ε) * S.sTilt P N1 k l := by
  have hl1 : 1 ≤ l := by omega
  obtain ⟨h1, h2, h3, -, h5, -⟩ := hS.times_chain hl1
  have htI : S.tOne l ∈ S.Iwin l := ⟨(h1.trans h2).le, h3.trans h5⟩
  have htBl : S.tOne l ∈ S.Blwin l := ⟨h2.le, le_rfl⟩
  have hpolar := (hS.zeta_polar hl1 htI).1
  have hhi := (hS.zeta_window hl1 htI).2
  have hphi_old : |S.phi (l - 1) (S.tOne l)| ≤ ε * S.sTilt P N1 k l :=
    readout_acc_blend_tilt hS hl htBl
  have hvth_le := (hS.vartheta_window hl htI).2
  have hvth_pos := readout_acc_vartheta_pos hS hl htI
  have hvth : S.vartheta l (S.tOne l) = S.phi l (S.tOne l) - S.phi (l - 1) (S.tOne l) := by
    unfold SkeletonReadout.vartheta
    rw [steer2_tilt_of_ne_zero S (by omega), steer2_tilt_of_ne_zero S (by omega)]
  have hphi : |S.phi l (S.tOne l)| ≤ (W.Cvth + ε) * S.sTilt P N1 k l := by grind
  have hcoord : (S.zeta l (S.tOne l)) 0 =
      ‖S.zeta l (S.tOne l)‖ * Real.sin (S.phi l (S.tOne l)) := by
    conv_lhs => rw [hpolar]
    rw [PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord _).1]
  have hnn : 0 ≤ ‖S.zeta l (S.tOne l)‖ := norm_nonneg _
  rw [hcoord, abs_mul, abs_of_nonneg hnn, mul_assoc]
  exact mul_le_mul hhi (Real.abs_sin_le_abs.trans hphi) (abs_nonneg _) (hnn.trans hhi)

/-- The first steer prescription is bounded by `z_+`. -/
theorem readout_Z1_size {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hW : W.Valid)
    (hP : P.Admissible) (hC : P.Compatible W) :
    ∀ t ∈ Icc (S.tOne 1) (S.tB 1),
      |Real.sin P.sStar * (1 - P.eta (S.Gam P N1 k 1 * (t - S.tOne 1))) -
          S.lam 1 * P.eta2 (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) 1 * (t - S.tOne 1) -
            SkeletonReadout.Lam P N1 k 1)| ≤ P.zPlus := by
  intro t _
  have hsin : 0 ≤ Real.sin P.sStar :=
    Real.sin_nonneg_of_nonneg_of_le_pi hP.sStar_pos.le
      (hP.sStar_lt_one.le.trans (by linarith [Real.pi_gt_three]))
  obtain ⟨hη0, hη1⟩ := Skeleton.StageAux.RecoverGParentCore.eta_mem_unit hP
      (S.Gam P N1 k 1 * (t - S.tOne 1))
  have hlam0 : 0 ≤ S.lam 1 := (hS.lam_range le_rfl).1
  have hone := (readout_acc_lam_one hS).2
  have hH2 := hP.one_le_H2
  have hΛ : 2 * P.cLam * P.H2 ≤ P.Lambda1 := hC.Lambda1_ge
  have hcLam : 3 / 2 < P.cLam := hW.vbar_gt.trans hC.vbar_lt_cLam
  set y := rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) 1 * (t - S.tOne 1) -
    SkeletonReadout.Lam P N1 k 1
  have h1 : |Real.sin P.sStar * (1 - P.eta (S.Gam P N1 k 1 * (t - S.tOne 1)))| ≤
      Real.sin P.sStar := by
    rw [abs_mul, abs_of_nonneg hsin, abs_of_nonneg (by linarith)]
    nlinarith
  have h2 : |S.lam 1 * P.eta2 y| ≤ P.Lambda1 * P.H2 * Real.sin P.sStar := by
    rw [abs_mul, abs_of_nonneg hlam0]
    calc S.lam 1 * |P.eta2 y| ≤ P.Lambda1 * Real.sin P.sStar * P.H2 :=
          mul_le_mul hone (hP.eta2_bound y) (abs_nonneg _) (mul_nonneg hP.Lambda1_pos.le hsin)
      _ = P.Lambda1 * P.H2 * Real.sin P.sStar := by ring
  have h2c : 2 * P.cLam ≤ 2 * P.cLam * P.H2 := le_mul_of_one_le_right (by linarith) hH2
  have hΛ3 : 3 ≤ P.Lambda1 := by linarith
  have hΛH : 3 ≤ P.Lambda1 * P.H2 := hΛ3.trans (le_mul_of_one_le_right hP.Lambda1_pos.le hH2)
  have hLH0 : 0 ≤ P.Lambda1 * P.H2 := mul_nonneg hP.Lambda1_pos.le (zero_le_one.trans hH2)
  have h32 : 3 / 2 * (P.Lambda1 * P.H2) ≤ P.cLam * (P.Lambda1 * P.H2) :=
    mul_le_mul_of_nonneg_right hcLam.le hLH0
  have hcoef : 1 + P.Lambda1 * P.H2 ≤ P.cLam * P.Lambda1 * P.H2 := by linarith
  calc |Real.sin P.sStar * (1 - P.eta (S.Gam P N1 k 1 * (t - S.tOne 1))) - S.lam 1 * P.eta2 y|
      ≤ |Real.sin P.sStar * (1 - P.eta (S.Gam P N1 k 1 * (t - S.tOne 1)))| + |S.lam 1 * P.eta2 y| :=
        abs_sub _ _
    _ ≤ Real.sin P.sStar + P.Lambda1 * P.H2 * Real.sin P.sStar := add_le_add h1 h2
    _ = (1 + P.Lambda1 * P.H2) * Real.sin P.sStar := by ring
    _ ≤ P.cLam * P.Lambda1 * P.H2 * Real.sin P.sStar := mul_le_mul_of_nonneg_right hcoef hsin
    _ = P.zPlus := rfl

end SteerData

/-- Frequencies are nonnegative for `N_1 ≥ 0`. -/
theorem readout_N_nonneg (P : DesignParams) {N1 : ℝ} (hN1 : 0 ≤ N1) : ∀ m : ℕ, 0 ≤ N P N1 m
  | 0 => by rw [N]; exact Nat.cast_nonneg _
  | 1 => by rw [N]; exact hN1
  | (m + 2) => by rw [N]; exact pow_nonneg (readout_N_nonneg P hN1 (m + 1)) _

/-- Telescoping: `Σ_{p < q ≤ k} (f q - f (q - 1)) = f k - f p`. -/
theorem readout_sum_telescope (f : ℕ → ℝ) {p k : ℕ} (hpk : p < k) :
    ∑ q ∈ Finset.Icc (p + 1) k, (f q - f (q - 1)) = f k - f p := by
  induction k with
  | zero => exact absurd hpk (Nat.not_lt_zero p)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hpk with h | h
    · rw [Finset.sum_Icc_succ_top (Nat.succ_le_of_lt h |>.trans (Nat.le_succ k)), ih h,
        Nat.succ_sub_one]
      ring
    · subst h
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.succ_sub_one]

/-- The right-hand side of the blend equation of the previous tilt, rewritten with the readout's
tilts and pair angles. -/
theorem readout_blend_value_eq (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (l : ℕ) (t : ℝ) (hl : 3 ≤ l) (hramp : ∀ i : ℕ, 1 ≤ i → i + 2 ≤ l → S.ramp P N1 k i t = 1) :
    -(S.etaBlend P N1 k l t) * S.Omega (l - 1) t *
          (Real.sin (S.vartheta l t) / Real.cos (S.phi l t)) * Real.sin (S.phi (l - 1) t) +
        S.Fblend P N1 k l t
      = -(P.eta (S.Gam P N1 k l * (t - S.tA l)) * S.Omega (l - 1) t * Real.sin (S.vartheta l t) *
            (Real.cos (S.tilt l t))⁻¹ * Real.sin (S.tilt (l - 1) t)) +
          P.eta (S.Gam P N1 k l * (t - S.tA l)) *
            (Real.sin (S.vartheta l t) * ∑ i ∈ Finset.Icc 1 (l - 2),
              S.Omega i t * Real.sin (S.thetaPair i l t + S.thetaPair i (l - 1) t)) -
          P.eta (S.Gam P N1 k l * (t - S.tA l)) *
            ((1 / 2) * ∑ i ∈ Finset.Icc 1 (l - 2), S.Omega i t * Real.sin (2 * S.thetaPair i l t)) *
              Real.tan (S.tilt l t) -
          (1 - P.eta (S.Gam P N1 k l * (t - S.tA l))) *
            ((1 / 2) * ∑ i ∈ Finset.Icc 1 (l - 2),
              S.Omega i t * Real.sin (2 * S.thetaPair i (l - 1) t)) *
              Real.tan (S.tilt (l - 1) t) := by
  have ht1 : S.tilt l t = S.phi l t := by
    simp [SkeletonReadout.tilt, show l ≠ 0 by omega]
  have ht2 : S.tilt (l - 1) t = S.phi (l - 1) t := by
    simp [SkeletonReadout.tilt, show l - 1 ≠ 0 by omega]
  have hE1 : S.E1 l t = Real.sin (S.vartheta l t) *
      ∑ i ∈ Finset.Icc 1 (l - 2),
        S.Omega i t * Real.sin (S.thetaPair i l t + S.thetaPair i (l - 1) t) := by
    unfold SkeletonReadout.E1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : S.thetaPair i l t - S.thetaPair i (l - 1) t = S.vartheta l t := by
      unfold SkeletonReadout.thetaPair SkeletonReadout.vartheta
      ring
    rw [ReducedSystem.prufer_unique_aux2, hsub]
    ring
  have hE2 : S.E2 l t =
      (1 / 2) * ∑ i ∈ Finset.Icc 1 (l - 2), S.Omega i t * Real.sin (2 * S.thetaPair i l t) := by
    unfold SkeletonReadout.E2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.sin_two_mul]
    ring
  have hE3 : S.E3 P N1 k l t =
      (1 / 2) * ∑ i ∈ Finset.Icc 1 (l - 2),
        S.Omega i t * Real.sin (2 * S.thetaPair i (l - 1) t) := by
    unfold SkeletonReadout.E3 SkeletonReadout.rhoDotExpr
    have hidx : Finset.Ico 1 (l - 1) = Finset.Icc 1 (l - 2) := by rfl
    rw [hidx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    rw [hramp i hi1 (by omega), Real.sin_two_mul]
    ring
  unfold SkeletonReadout.Fblend
  rw [hE1, hE2, hE3, ht1, ht2]
  unfold SkeletonReadout.etaBlend
  rw [div_eq_mul_inv]
  ring

/-- The time chain of stage `m` from the Lemma S facts. -/
theorem readout_stage_times {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1) ∧
      S.tB m < S.Tstar ∧ 0 < S.Gam P N1 k m ∧ 0 < SkeletonReadout.Lam P N1 k m := by
  have h := hS.times_chain hm
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- Every planting time is at least one. -/
theorem readout_one_le_tIn {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {l : ℕ} (hl : 1 ≤ l) :
    1 ≤ S.tIn l := by
  rw [← hS.tIn_one]
  exact TimeRegularity.SizesZ2Closed.tIn_mono hS le_rfl hl

/-- The window of stage `l` lies in the tail `Iwin j` for `j ≤ l`. -/
theorem readout_window_subset_Iwin {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {j l : ℕ}
    (hj : 1 ≤ j) (hjl : j ≤ l) : Icc (S.tIn l) (S.tB l) ⊆ S.Iwin j := by
  intro t ht
  rw [SkeletonReadout.Iwin]
  exact ⟨(TimeRegularity.SizesZ2Closed.tIn_mono hS hj hjl).trans ht.1,
    ht.2.trans_lt (readout_stage_times hS (hj.trans hjl)).2.2.2.2.1⟩

/-- The window of stage `l` lies in `[0, T_*)`. -/
theorem readout_window_subset_Ico {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {l : ℕ}
    (hl : 1 ≤ l) : Icc (S.tIn l) (S.tB l) ⊆ Ico 0 S.Tstar := fun _ ht ↦
  ⟨le_trans (le_trans zero_le_one (readout_one_le_tIn hS hl)) ht.1,
    ht.2.trans_lt (readout_stage_times hS hl).2.2.2.2.1⟩

/-- At landing the gradient amplitude lies in `[(1 - ε) σ_j², σ_j²]`. -/
theorem readout_acc_A_tB {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) :
    (1 - ε) * S.sigma j ^ 2 ≤ S.Aamp P N1 j (S.tB j) ∧ S.Aamp P N1 j (S.tB j) ≤ S.sigma j ^ 2 :=
  ⟨(hS.d.2.2.2.1 j hj).2.2.1, (hS.d.2.2.2.1 j hj).2.2.2.1⟩

/-- During the blend the previous tilt and vorticity are at most `ε s_m` and `ε σ_{m-1}`. -/
theorem readout_acc_blend_small {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 2 ≤ m)
    {t : ℝ} (ht : t ∈ S.Blwin m) :
    |S.phi (m - 1) t| ≤ ε * S.sTilt P N1 k m ∧ |S.Omega (m - 1) t| ≤ ε * S.sigma (m - 1) :=
  (hS.plus m (le_trans one_le_two hm)).2.2.2.1 hm t ht

end MasterRun
end AffineCore
