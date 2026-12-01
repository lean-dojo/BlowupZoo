/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along

public import AffineCore.Gauge.Statement.TimeRegularity.AngleForm
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Gauge.Proofs.TimeRegularity.EffectiveGradientSizes
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Proofs.StageAnalysis.TiltRates

/-!
# Lemma 4.17 (iv): the amplitude equation

The amplitude `-Θ_q` has derivative `-a_q Ω_q` on the window, and the coefficient is
`a_q = calG_q / (N_q |ζ_q|)` (`AngleFormAmplitudeRateStatement.proof`). It is the loop equation of
Lemma S with the covector in polar form.
-/

public section

noncomputable section
open Real Set
open scoped BigOperators

namespace AffineCore

namespace TimeRegularity


open AffineCore.StageAnalysis

namespace AngleFormAmplitudeRateStatement

/-- In polar form `ζ_q = |ζ_q| (cos φ_q, sin φ_q)`, the coefficient `acoef` is
`calG_q / (N_q |ζ_q|)`. -/
theorem acoef_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (q : ℕ) (hq : 1 ≤ q) (t : ℝ)
    (hpolar : S.zeta q t = ‖S.zeta q t‖ • Mat2.unitAt (S.phi q t)) :
    S.acoef P N1 k q t = S.calG P N1 k q t / (N P N1 q * ‖S.zeta q t‖) := by
  have hperp : Mat2.perp (S.zeta q t) = ‖S.zeta q t‖ • Mat2.perp (Mat2.unitAt (S.phi q t)) := by
    conv_lhs => rw [hpolar]
    exact Mat2.perp_smul _ _
  have hnum : -(inner ℝ (Mat2.perp (S.zeta q t)) (S.Gbelow P N1 k q t)) =
      ‖S.zeta q t‖ * S.calG P N1 k q t := by
    rw [hperp, real_inner_smul_left]
    unfold SkeletonReadout.Gbelow SkeletonReadout.calG
    simp only [inner_neg_right, mul_neg, neg_neg, inner_sum, Finset.mul_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [AffineCore.SkeletonReadout.ehat_eq_unitAt_tilt,
        Skeleton.StageAux.ReadoutAlong.inner_perp_unitAt_unitAt_eq_sin,
        ← @TiltRatesStatement.tilt_eq S q hq t]
    unfold SkeletonReadout.thetaPair
    ring
  unfold SkeletonReadout.acoef
  rw [hnum]
  by_cases hz : ‖S.zeta q t‖ = 0
  · rw [hz]; simp
  · field_simp

/-- If the stages are ordered, a time in the window of stage `l` lies in the window of every layer
`q ≤ l`. -/
private theorem mem_Iwin (S : SkeletonReadout)
    (hstages : ∀ m : ℕ, 1 ≤ m → S.tIn m < S.tIn (m + 1) ∧ S.tB m < S.Tstar)
    (q l : ℕ) (hq : 1 ≤ q) (hql : q ≤ l) (t : ℝ) (ht : t ∈ S.Wwin l) : t ∈ S.Iwin q := by
  have hle := TimeRegularity.SizesZ9Closed.tIn_le S
      (fun m hm ↦ (hstages m hm).1.le) q l hq hql
  unfold SkeletonReadout.Wwin at ht
  unfold SkeletonReadout.Iwin
  exact ⟨hle.trans ht.1, ht.2.trans_lt (hstages l (hq.trans hql)).2⟩

end AngleFormAmplitudeRateStatement

namespace AngleFormAmplitudeRateStatement

/-- Part (iv) at stage `l`, from the loop equations and Lemma S (b), (c). -/
private theorem core (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hloop : LoopEquations P N1 k S) (hb : Timeline W P ε N1 k S)
    (hc : CovectorAmplitudeBounds W P ε N1 k S) (l : ℕ) : AngleFormAmplitudeRate P N1 k S l := by
  intro q hq hql t ht
  obtain ⟨-, -, hstages, -⟩ := hb
  have hord : ∀ m : ℕ, 1 ≤ m → S.tIn m < S.tIn (m + 1) ∧ S.tB m < S.Tstar := by
    intro m hm
    obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := hstages m hm
    exact ⟨by rw [← h₄]; exact h₁.trans (h₂.trans h₃), h₅⟩
  have hsub : S.Wwin l ⊆ S.Iwin q := fun τ hτ ↦ mem_Iwin S hord q l hq hql τ hτ
  have htI : t ∈ S.Iwin q := hsub ht
  have hΘ := ((hloop.1 q hq).2.1 t htI).2.2.1
  have hpolar := ((hc q hq).2 t htI).1
  refine ⟨?_, acoef_eq P N1 k S q hq t hpolar⟩
  exact ((hΘ.mono hsub).neg).congr_deriv (neg_mul _ _).symm

end AngleFormAmplitudeRateStatement

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
open TimeRegularity.AngleFormAmplitudeRateStatement in
/-- Lemma 4.17 (iv) for every readout in standing. -/
theorem AngleFormAmplitudeRateStatement.proof : AngleFormAmplitudeRateStatement := by
  unfold AngleFormAmplitudeRateStatement
  intros
  first
    | exact core _ _ _ _ _ _ (ReadoutFacts.loop ‹_›) (ReadoutFacts.b ‹_›)
        (ReadoutFacts.c ‹_›) _
    | exact core _ _ _ _ _ _ (ReadoutFacts.loop (StdHypS.facts ‹_›))
        (ReadoutFacts.b (StdHypS.facts ‹_›)) (ReadoutFacts.c (StdHypS.facts ‹_›)) _

end TimeRegularity

end AffineCore

end
