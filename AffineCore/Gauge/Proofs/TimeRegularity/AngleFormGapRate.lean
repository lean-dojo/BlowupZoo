/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.AngleForm
import AffineCore.Skeleton.Statement.StageAnalysis.Identities
import AffineCore.Gauge.Construction.TimeRegularity.TransferWindows
import AffineCore.Skeleton.Proofs.StageAnalysis.CovectorTransport
import AffineCore.Skeleton.Proofs.StageAnalysis.TiltRates
import AffineCore.Skeleton.Proofs.StageAnalysis.PolarLaws
import AffineCore.Skeleton.Proofs.StageAnalysis.FeedbackForms
import AffineCore.Skeleton.Proofs.StageAnalysis.WedgeConservation
import AffineCore.Skeleton.Proofs.StageAnalysis.RelTiltLaws

/-!
# Lemma 4.17 (ii): the equation of the gaps

The gap `ϑ_q` between consecutive layers has derivative `-Ω_{q-1} sin² ϑ_q - sin ϑ_q ∑_p Ω_p
sin(θ_{p,q} + θ_{p,q-1})` on the window (`AngleFormGapRateStatement.proof`). It is part (vi) of
Lemma 4.1 restricted to the windows.
-/

public section

noncomputable section
open Set

open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

open SkeletonReadout

namespace AngleFormGapRateStatement

/-- Part (ii) at stage `l`, from Lemma 4.1 (vi) and the inclusion of the window of `l` in the
windows of the earlier layers. -/
private theorem core {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {l : ℕ}
    (h6 : RelTiltLaws P N1 k S) (hW : ∀ q : ℕ, 1 ≤ q → q ≤ l → S.Wwin l ⊆ S.Iwin q) :
    AngleFormGapRate S l := by
  intro q hq hql t ht
  have htI : t ∈ S.Iwin q := hW q (by omega) hql ht
  obtain ⟨hder, -, hE1⟩ := (h6 q hq).1 t htI
  have hset : Finset.Ico 1 (q - 1) = Finset.Icc 1 (q - 2) := by rfl
  rw [hset]
  have hval : -(S.Omega (q - 1) t) * Real.sin (S.vartheta q t) ^ 2 -
      Real.sin (S.vartheta q t) * ∑ p ∈ Finset.Icc 1 (q - 2),
        S.Omega p t * Real.sin (S.thetaPair p q t + S.thetaPair p (q - 1) t) =
      -S.E1 q t - S.Omega (q - 1) t * Real.sin (S.vartheta q t) ^ 2 := by linarith
  rw [hval]
  exact hder.mono (hW q (by omega) hql)

/-- Lemma 4.1 (vi) for a readout with the facts of Lemma S. -/
private theorem vi {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hW : W.Valid) (hP : P.Admissible) (hS : ReadoutFacts W P ε N1 k S) :
    RelTiltLaws P N1 k S :=
  RelTiltLawsStatement.proof W P ε N1 k S hW hP hS
    (CovectorTransportStatement.proof W P ε N1 k S hW hP hS)
    (TiltRatesStatement.proof W P ε N1 k S hW hP hS)
    (PolarLawsStatement.proof W P ε N1 k S hW hP hS)
    (FeedbackFormsStatement.proof W P ε N1 k S hW hP hS)
    (WedgeConservationStatement.proof W P ε N1 k S hW hP hS)

end AngleFormGapRateStatement

/-- Lemma 4.17 (ii) for every readout in standing: on the window of each landed layer the gap
satisfies its equation. -/
theorem AngleFormGapRateStatement.proof : AngleFormGapRateStatement :=
  fun _ _ _ _ _ _ _ h _ _ ↦
    TimeRegularity.AngleFormGapRateStatement.core
      (TimeRegularity.AngleFormGapRateStatement.vi h.valid h.admissible h.facts)
      fun _ hq hql ↦ TransferAux.transfer_Wwin_subset_Iwin h.facts hq hql

end AffineCore.TimeRegularity

end
