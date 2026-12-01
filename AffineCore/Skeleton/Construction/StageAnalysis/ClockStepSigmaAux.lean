/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.PlantBridge
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init

/-!
# The gradient scale at landing and the next clock law

Helpers of `ClockStepClosed.proof` for the fifth and sixth clauses of the clock
step. The readout scale is `σ_{n+1} = sqrt |G_below|` of the stage state at landing
(`css_readout_sigma_eq_sqrt`), and `css_sigma_sq_eq'` identifies `σ_m²` with the core gradient of
the readout when all covectors point upward (`css_hsign_of` provides this). `css_clock_window` and
`css_clockLaw_succ` extend the clock law `c_Σ N^β ≤ σ² ≤ C_Σ N^β` by one stage, and `css_k5` reads
off the separation of consecutive scales.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Construction
namespace StageAnalysis
namespace ClockStepSigmaAux

open AffineCore.StageAnalysis Protocol Skeleton Skeleton.StageAux

/-- The readout scale of stage `n + 1` is the square root of the size of the gradient below the next
layer, at the landing time of the stage, by definition. -/
private theorem css_readout_sigma_eq_sqrt (pd : ProtocolData) (n : ℕ) :
    Readout.sigma pd n =
      Real.sqrt ‖Readings.Gbelow pd.pr.eta (Readout.stageSetup pd n).P
        ((Readout.stageSetup pd n).tb pd.pr pd.th)
        ((Readout.stageSetup pd n).traj pd.pr pd.th ((Readout.stageSetup pd n).tb pd.pr pd.th))
        (n + 2)‖ := rfl

/-- Readout scales are nonnegative. -/
theorem css_sigma_succ_nonneg (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) : 0 ≤ (Protocol.readout W P N1 k).sigma (n + 1) := by
  rw [Bridge.readout_sigma_succ, css_readout_sigma_eq_sqrt]
  exact Real.sqrt_nonneg _

/-- `σ_{n+1}²` is the size of the gradient below the next layer in the stage state at landing. -/
private theorem css_sigma_succ_sq_eq_state (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) :
    (Protocol.readout W P N1 k).sigma (n + 1) ^ 2 =
      ‖Readings.Gbelow (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) n).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th))
        (n + 2)‖ := by
  rw [Bridge.readout_sigma_succ, css_readout_sigma_eq_sqrt, Real.sq_sqrt (norm_nonneg _)]

/-- At the landing time of stage `m`, if the readout is still on stage `m` and the covectors of the
earlier layers point upward, then `σ_m²` equals the size `|G_below(m + 1)|` of the readout's core
gradient. -/
private theorem css_sigma_sq_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hm : 1 ≤ m) (ht : (protocolData W.CS P N1 k).H0.tin ≤ (Protocol.readout W P N1 k).tB m)
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k) ((Protocol.readout W P N1 k).tB m) = m)
    (hsign : ∀ i : Fin (m + 1), i.val + 1 < m + 1 →
      0 < (Readings.zeta (Readout.stageOut (protocolData W.CS P N1 k) m).P
        ((Readout.stageOut (protocolData W.CS P N1 k) m).traj ((Protocol.readout W P N1 k).tB m))
        i) 1) :
    (Protocol.readout W P N1 k).sigma m ^ 2 =
      ‖(Protocol.readout W P N1 k).Gbelow P N1 k (m + 1) ((Protocol.readout W P N1 k).tB m)‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [ReadoutDict.readout_Gbelow_eq W P N1 k ht hidx (jn := n + 1 + 1) (by omega) (by omega)
    hsign, css_sigma_succ_sq_eq_state]
  have htB : (Protocol.readout W P N1 k).tB (n + 1) =
      Readout.tIn (protocolData W.CS P N1 k) (n + 1) := by rfl
  have htraj : (Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).traj =
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := (Bridge.stage_times_eq _ _).2.2.2.2.2.1
  have hP : (Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).P =
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P :=
    (Bridge.stage_times_eq _ _).2.2.2.2.2.2
  rw [htB, htraj, hP, ← Protocol.stageSetup_tin, Protocol.traj_tin]
  exact congrArg (fun v ↦ ‖v‖)
    (ReadoutDict.Gbelow_junction (protocolData W.CS P N1 k) n (jn := n + 1 + 1) (by omega)).symm

/-- The identification `σ_m² = |G_below(m + 1)|` of `css_sigma_sq_eq`, with the upward condition
stated on the readout covectors `ζ_j (t_b m)` for `1 ≤ j ≤ m`. -/
theorem css_sigma_sq_eq' (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hm : 1 ≤ m) (ht : (protocolData W.CS P N1 k).H0.tin ≤ (Protocol.readout W P N1 k).tB m)
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k) ((Protocol.readout W P N1 k).tB m) = m)
    (hsign : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      0 < ((Protocol.readout W P N1 k).zeta j ((Protocol.readout W P N1 k).tB m)) 1) :
    (Protocol.readout W P N1 k).sigma m ^ 2 =
      ‖(Protocol.readout W P N1 k).Gbelow P N1 k (m + 1) ((Protocol.readout W P N1 k).tB m)‖ := by
  refine css_sigma_sq_eq W P N1 k hm ht hidx (fun i hi ↦ ?_)
  rw [← Bridge.readout_zeta_eq W P N1 k hidx i]
  exact hsign (i.val + 1) (by omega) (by omega)

/-- The root item gives a kick strength in `[0, λ_max]`. -/
theorem css_rootItem_lam_mem {W : StageWindows} {L : StageLetters} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (hroot : Root W L P εs N1 k m) :
    (Protocol.readout W P N1 k).lam m ∈
      Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) := hroot.2.2.2.2.1.1

/-- The root item contains `FamilyAtLam`: the family readout at the root agrees with the protocol
readout on stage `m`. -/
theorem css_rootItem_familyAtLam {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {εs N1 : ℝ} {k : ℕ → ℕ} {m : ℕ} (hroot : Root W L P εs N1 k m) :
    FamilyAtLam W P N1 k m := hroot.2.2.2.2.2.2

/-- The closure item gives the bootstrap boxes `BootB` of the family readout at every kick strength
in `[0, λ_max]`. -/
theorem css_closure_bootB {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {m : ℕ} (hcl : Closure W L P ε εs N1 k m) {lam : ℝ}
    (hl : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m)) :
    BootB W P ε N1 k (Protocol.familyReadout W P N1 k m lam) m ((Protocol.readout W P N1 k).tB m) :=
  (hcl lam hl).1

/-- The landing values give `ζ_m 1 ≥ 1 - k_ζ2 εs` on the stage window. -/
private theorem css_landing_zeta2 {W : StageWindows} {L : StageLetters}
    {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hLV : LandingValues W L P εs N1 k S m) :
    ∀ t ∈ S.Wwin m, 1 - L.kZeta2 * εs ≤ (S.zeta m t) 1 :=
  fun t ht ↦ (hLV.2.2.2.1.2.2 t ht).2.2

/-- All covectors point upward at landing: `ζ_j 1 > 0` at `t_b m` for `1 ≤ j ≤ m`, from the
bootstrap boxes at the root and the landing value of the newest layer. -/
theorem css_hsign_of {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m) (hz : L.kZeta2 * εs < 1)
    (htin : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tB m)
    (hcl : Closure W L P ε εs N1 k m) (hroot : Root W L P εs N1 k m)
    (hLV : LandingValues W L P εs N1 k (Protocol.readout W P N1 k) m) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m →
      0 < ((Protocol.readout W P N1 k).zeta j ((Protocol.readout W P N1 k).tB m)) 1 := by
  intro j hj hjm
  have htb : (Protocol.readout W P N1 k).tB m ∈
      Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m) := ⟨htin, le_rfl⟩
  rcases Nat.lt_or_ge j m with hlt | hge
  · have hB2 := ((css_closure_bootB hcl (css_rootItem_lam_mem hroot)).2 _ htb).2.1 j hj (by omega)
    have heq := (((css_rootItem_familyAtLam hroot).2 _ htb).2 j hj hjm).2.2.1
    rw [← heq]
    linarith
  · obtain rfl : j = m := le_antisymm hjm hge
    have h := css_landing_zeta2 hLV _ htb
    linarith

/-- The clock law extends by one stage when the new scale is positive and inside its window. -/
theorem css_clockLaw_succ {W : StageWindows} {P : DesignParams} {N1 : ℝ} {sig : ℕ → ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hcl : SchedClockLaw W P N1 sig (m - 1)) (hpos : 0 < sig m)
    (hlo : W.cSig * N P N1 m ^ beta ≤ sig m ^ 2) (hhi : sig m ^ 2 ≤ W.CSig * N P N1 m ^ beta) :
    SchedClockLaw W P N1 sig m := by
  refine ⟨hcl.1, fun j hj hjm ↦ ?_⟩
  rcases Nat.lt_or_ge j m with hlt | hge
  · exact hcl.2 j hj (by omega)
  · obtain rfl : j = m := le_antisymm hjm hge
    exact ⟨hpos, hlo, hhi⟩

/-- Clock window from the landing window: if `A` lies in the landing window for the amplitude and
`A ≤ σ² ≤ (1 + K εs) A`, and the window letters `c_Σ`, `C_Σ` are below and above the window edges,
then `c_Σ N^β ≤ σ² ≤ C_Σ N^β`. -/
theorem css_clock_window {cSig CSig KA Kcl εs I v A σsq Nb : ℝ} (hNb : 0 ≤ Nb)
    (hAlo : (1 - KA * εs) * Real.exp (1 + I) * Nb ≤ A)
    (hAhi : A ≤ (3 / 2 + KA * εs) * Real.exp (1 + v + KA * εs) * Nb)
    (hσlo : A ≤ σsq) (hσhi : σsq ≤ (1 + Kcl * εs) * A) (hKcl : 0 ≤ Kcl * εs)
    (hc : cSig ≤ (1 - KA * εs) * Real.exp (1 + I))
    (hC : (1 + Kcl * εs) * ((3 / 2 + KA * εs) * Real.exp (1 + v + KA * εs)) ≤ CSig) :
    cSig * Nb ≤ σsq ∧ σsq ≤ CSig * Nb := by
  constructor
  · exact (mul_le_mul_of_nonneg_right hc hNb).trans (hAlo.trans hσlo)
  · have h1 : (1 + Kcl * εs) * A ≤
        (1 + Kcl * εs) * ((3 / 2 + KA * εs) * Real.exp (1 + v + KA * εs) * Nb) :=
      mul_le_mul_of_nonneg_left hAhi (by linarith)
    calc σsq ≤ (1 + Kcl * εs) * A := hσhi
      _ ≤ (1 + Kcl * εs) * ((3 / 2 + KA * εs) * Real.exp (1 + v + KA * εs) * Nb) := h1
      _ = (1 + Kcl * εs) * ((3 / 2 + KA * εs) * Real.exp (1 + v + KA * εs)) * Nb := by ring
      _ ≤ CSig * Nb := mul_le_mul_of_nonneg_right hC hNb

/-- Separation of the new scale: `σ_{m-1} ≤ εs σ_m`, `σ_{m-1} ≤ ε σ_m` and `σ_{m-1}³ ≤ σ_m`, from
the schedule facts once the clock law holds up to `m`. -/
theorem css_k5 {W : StageWindows} {P : DesignParams} {εs ε N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hsched : ScheduleFacts W P εs N1 k sig)
    (hcl : SchedClockLaw W P N1 sig m) (hεε : εs ≤ ε) :
    sig (m - 1) ≤ εs * sig m ∧ sig (m - 1) ≤ ε * sig m ∧ sig (m - 1) ^ 3 ≤ sig m := by
  have hS1 := (hsched (m + 1) (by rw [Nat.add_sub_cancel]; exact hcl)).1
  obtain ⟨hcube, hsep⟩ := hS1.1 m hm le_rfl
  have hpos : 0 ≤ sig m := (hcl.2 m hm le_rfl).1.le
  exact ⟨hsep, hsep.trans (mul_le_mul_of_nonneg_right hεε hpos), hcube⟩

end ClockStepSigmaAux
end StageAnalysis
end Construction
end AffineCore
