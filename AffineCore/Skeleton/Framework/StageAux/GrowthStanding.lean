/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantFacts

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Growth box facts for leaf data in standing

For leaf data in standing: positive log gains and tilts, positive frozen scales, well-formed growth
boxes (`growthBoxes_wellFormed_of_standing`), the fit of the growth time `taMaxG` and the phase
lengths in `CS / σ''` (`fit_of_rate_window`, `fit_taMaxG`), and bounds on sums of tilts.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace BoxesGrowth

open Protocol Protocol.StageSetup Protocol.StageSetup.Boxes Leaves

/-- For leaf data in standing, the log gain of every stage is positive. -/
theorem logGain_pos_of_standing {d : LeafData} (hst : GenStanding d) (m : ℕ) (hm : 1 ≤ m) :
    0 < logGain d.P d.N1 d.k m := by
  have h0 : 1 ≤ d.P.N0 := ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0
  have h1 : 1 ≤ d.N1 := hst.hN1.le
  have hβ : 0 < beta := by unfold beta; norm_num
  have hcoef : ∀ i, 0 < (d.k i : ℝ) + 5 + beta := fun i ↦ by positivity
  have hlog1 : 0 < Real.log d.N1 := Real.log_pos hst.hN1
  have hlogm : 0 < Real.log (N d.P d.N1 m) :=
    lt_of_lt_of_le hlog1 (ScheduleAux.log_N1_le_log_N d.P d.N1 h0 h1 m hm)
  unfold logGain
  exact mul_pos (hcoef m) hlogm

/-- For leaf data in standing, the tilts of the stages up to `j + 1` are positive. -/
theorem sTilt_pos_of_standing {d : LeafData} (hst : GenStanding d) (i : ℕ) (hi : i ≤ d.j) :
    0 < d.S.sTilt d.P d.N1 d.k (i + 1) := by
  unfold SkeletonReadout.sTilt stageTilt
  split_ifs with h
  · exact hst.hP.sStar_pos
  · have hL := logGain_pos_of_standing hst (i + 1) (by omega)
    have hσ1 : 0 < d.S.sigma (i + 1 - 2) := hst.hH.sigma_pos _ (by omega)
    have hσ2 : 0 < d.S.sigma (i + 1 - 1) := hst.hH.sigma_pos _ (by omega)
    exact div_pos (mul_pos hL hσ1) hσ2

/-- For leaf data in standing, the frozen scales of stage `j` are positive. -/
theorem frozen_pos_of_standing {d : LeafData} (hst : GenStanding d) (cap : CapConsts) :
    (Frozen.ofStage cap d.pd d.j).Pos where
  varpi_pos := by
    change 0 < (Readout.inputs d.pd d.j).Lam * (Readout.inputs d.pd d.j).sAngle
    unfold LeafData.pd
    rw [← ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j,
        ← ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k d.j]
    exact mul_pos hst.sched.Lam_pos (sTilt_pos_of_standing hst d.j le_rfl)
  s_pos := fun i ↦ by
    change 0 < Readout.tiltS d.pd i.val
    unfold Readout.tiltS LeafData.pd
    rw [← ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k i.val]
    exact sTilt_pos_of_standing hst i.val (by omega)
  sig_pos := fun i hi ↦ by
    change 0 < Readout.sigma d.pd i.val
    unfold LeafData.pd
    rw [← Bridge.readout_sigma_succ d.W d.P d.N1 d.k i.val]
    exact hst.hH.sigma_pos _ (by omega)
  ustar0_pos := hst.growthFacts.ustar0_pos
  seedAmp_pos := by
    obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
    have hseed : (Readout.stageSetup d.pd d.j).inp.seed < 0 := hst.growthFacts.seed_neg
    change 0 < Readings.Pamp (Readout.stageSetup d.pd d.j).x0 (Fin.last d.j)
    rw [hn] at hseed ⊢
    unfold Readings.Pamp
    rw [Protocol.stageSetup_succ_x0, Protocol.plantState_eq, StageState.Theta_plant_last]
    change 0 < -(Readout.stageSetup d.pd (n + 1)).inp.seed
    linarith

/-- For leaf data in standing with strict growth constants and thresholds inside `confining`, the
growth boxes of stage `j` are well formed on its open set. -/
theorem growthBoxes_wellFormed_of_standing {d : LeafData} (hst : GenStanding d)
    (c : GrowthBoxConsts)
    (hc : c.box.Strict) (hth : d.pd.th.Nonneg) (hdet : d.pd.th.detLo < 1)
    (hlen : d.pd.th.lenLo < c.box.lenLoC)
    (hz2 : d.pd.th.z2Lo < c.box.z2C) :
    (Boxes.ofList (growthList c d.pd d.j) (growthC c d.pd d.j)).WellFormed
      ((Readout.stageSetup d.pd d.j).U d.pd.th) := by
  rw [← growthBoxes_ofStage]
  exact growthBoxes_wellFormed_of c.box _ _ _ hst.one_le hc (frozen_pos_of_standing hst c.cap)
      hth hdet hlen hz2

/-- If `Γ ≥ (1 - ε) L σ''` and `τ L + 2 + 1/L ≤ CS (1 - ε) L`, the growth time `τ L / Γ` is positive
and together with the blend and steer lengths at most `CS / σ''`. -/
theorem fit_of_rate_window {τ L Γ σpp ε CS : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    (hΓ : 0 < Γ) (hσ : 0 < σpp)
    (hε : ε < 1) (hrate : (1 - ε) * (L * σpp) ≤ Γ) (hcoef : τ * L + 2 + 1 / L ≤ CS * (1 - ε) * L) :
    0 < τ * L / Γ ∧ τ * L / Γ + 1 / Γ + (1 + 1 / L) / Γ ≤ CS / σpp := by
  refine ⟨by positivity, ?_⟩
  have h1ε : 0 < 1 - ε := by linarith
  have hsum : τ * L / Γ + 1 / Γ + (1 + 1 / L) / Γ = (τ * L + 2 + 1 / L) / Γ := by ring
  rw [hsum, div_le_div_iff₀ hΓ hσ]
  calc (τ * L + 2 + 1 / L) * σpp ≤ CS * (1 - ε) * L * σpp :=
        mul_le_mul_of_nonneg_right hcoef hσ.le
    _ = CS * ((1 - ε) * (L * σpp)) := by ring
    _ ≤ CS * Γ := by
        have hCS : 0 ≤ CS := by
          have h0 : 0 < τ * L + 2 + 1 / L := by positivity
          have : 0 < CS * (1 - ε) * L := lt_of_lt_of_le h0 hcoef
          have : 0 < CS * ((1 - ε) * L) := by linarith [this]
          exact le_of_lt ((pos_iff_pos_of_mul_pos this).2 (mul_pos h1ε hL))
        exact mul_le_mul_of_nonneg_left hrate hCS

/-- The fit of `taMaxG` and the phase lengths in the horizon for stage `j ≥ 1` under the rate
window. -/
theorem fit_taMaxG {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {j : ℕ} (hj : 1 ≤ j)
    (c : GrowthBoxConsts) {ε : ℝ} (hτ : 0 < c.cap.taMaxCoef) (hε : ε < 1)
    (hL : 0 < logGain P N1 k (j + 1)) (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k (j + 1))
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (j - 1))
    (hrate : (1 - ε) * (logGain P N1 k (j + 1) * (Protocol.readout W P N1 k).sigma (j - 1)) ≤
      (Protocol.readout W P N1 k).Gam P N1 k (j + 1))
    (hcoef : c.cap.taMaxCoef * logGain P N1 k (j + 1) + 2 + 1 / logGain P N1 k (j + 1) ≤
      W.CS * (1 - ε) * logGain P N1 k (j + 1)) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd j
    0 < taMaxG c pd j ∧
      taMaxG c pd j + Sset.inp.blendLen / Sset.inp.Gam + Sset.inp.steerLen / Sset.inp.Gam ≤
        Sset.inp.horizon := by
  intro pd Sset
  have hinp : Sset.inp = Readout.inputs pd j := rfl
  have hLam : (Readout.inputs pd j).Lam = logGain P N1 k (j + 1) := by
    rw [← ReadoutDict.readout_Lam_succ W P N1 k j]
    change (if j + 1 ≤ 1 then P.Lambda1 else logGain P N1 k (j + 1)) = _
    rw [ite_eq_right (by omega)]
  have hGam : (Readout.inputs pd j).Gam = (Protocol.readout W P N1 k).Gam P N1 k (j + 1) :=
    (ReadoutDict.readout_Gam_succ W P N1 k j).symm
  have hhor : (Readout.inputs pd j).horizon = W.CS / (Protocol.readout W P N1 k).sigma (j - 1) := by
    rw [ReadoutDict.inputs_eq_scheduleOf]
    change (if j + 1 ≤ 1 then _ else W.CS / (Protocol.readout W P N1 k).sigma (j - 1)) = _
    rw [ite_eq_right (by omega)]
  have hbl : (Readout.inputs pd j).blendLen = 1 := ReadoutDict.inputs_blendLen W P N1 k j
  have hst : (Readout.inputs pd j).steerLen = 1 + 1 / (Readout.inputs pd j).Lam :=
    ReadoutDict.inputs_steerLen W P N1 k j
  have key := fit_of_rate_window hτ hL hΓ hσ hε hrate hcoef
  unfold taMaxG
  rw [hinp, hbl, hst, hLam, hGam, hhor]
  simpa [mul_div_assoc] using key

/-- A guarded sum over the layers `k < l ≤ prev` is the sum over `Finset.Ioc k (j - 1)`. -/
private theorem sum_fin_ioc_eq (j : ℕ) (k : Fin (j + 1)) (f : ℕ → ℝ) :
    (∑ l : Fin (j + 1), if k < l ∧ l ≤ prevIdx j then f l.val else 0) =
      ∑ l ∈ Finset.Ioc k.val (j - 1), f l := by
  have hpt : (∑ l : Fin (j + 1), if k < l ∧ l ≤ prevIdx j then f l.val else 0) =
      ∑ l : Fin (j + 1), (fun n : ℕ ↦ if k.val < n ∧ n ≤ j - 1 then f n else 0) l.val := by rfl
  rw [hpt, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ if k.val < n ∧ n ≤ j - 1 then f n else 0)
    (j + 1),
    ← Finset.sum_filter]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  omega

/-- An old-tilt sum with weight `v ≥ 0` is at most `v * ((1 + εs) * s (k + 2))` when the tilts
follow `s` shifted by one and `s` obeys the S4 schedule. -/
theorem sum_ite_tiltS_le_of_S4 {pd : ProtocolData} {j : ℕ} (k : Fin (j + 1)) (hk : k.val + 2 ≤ j)
    {εs v : ℝ} {m : ℕ} (hjm : j ≤ m) (hv : 0 ≤ v) {s : ℕ → ℝ}
    (hs : ∀ l : ℕ, l < j → Readout.tiltS pd l = s (l + 1)) (hS4 : SchedS4 εs s m) :
    (∑ l : Fin (j + 1), if k < l ∧ l ≤ prevIdx j then v * Readout.tiltS pd l.val else 0) ≤
      v * ((1 + εs) * s (k.val + 2)) := by
  rw [sum_fin_ioc_eq j k (fun l ↦ v * Readout.tiltS pd l), ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hv
  have hshift : (∑ l ∈ Finset.Ioc k.val (j - 1), Readout.tiltS pd l) =
      ∑ q ∈ Finset.Icc (k.val + 2) j, s q := by
    have : Finset.Icc (k.val + 2) j = (Finset.Ioc k.val (j - 1)).map ⟨(· + 1),
      add_left_injective 1⟩ := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_Ioc, Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨q - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [this, Finset.sum_map]
    refine Finset.sum_congr rfl (fun l hl ↦ ?_)
    have hl' : l < j := by have := (Finset.mem_Ioc.1 hl).2; omega
    simpa using hs l hl'
  rw [hshift]
  have hsplit : Finset.Icc (k.val + 2) j = insert (k.val + 2) (Finset.Ioc (k.val + 2) j) := by grind
  rw [hsplit, Finset.sum_insert (by simp)]
  have := hS4 (k.val + 2) j (by omega) hk hjm
  linarith

/-- The tilt of protocol stage `l` is `tiltAlong` of readout stage `l + 1`. -/
theorem tiltS_eq_tiltAlong (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℕ) :
    Readout.tiltS (protocolData W.CS P N1 k) l =
      tiltAlong P N1 k (Protocol.readout W P N1 k).sigma (l + 1) := by
  unfold Readout.tiltS
  rw [← ReadoutDict.readout_sTilt_succ]; rfl

/-- On a standing stage the old tilts above layer `kk` with weight `2 Cvth` sum to at most
`(1 + εs) εs sStar`. -/
theorem sum_ite_oldTilt_le_of_standing {d : LeafData} (hst : GenStanding d) (kk : Fin (d.j + 1))
    (hkk : kk.val ≤ d.j - 1) :
    (∑ l : Fin (d.j + 1), if kk < l ∧ l ≤ prevIdx d.j then 2 * d.W.Cvth * Readout.tiltS d.pd l.val
      else 0) ≤ (1 + d.epsS) * (d.epsS * d.P.sStar) := by
  have hεs := hst.hεs
  have hH := hst.hH
  rw [hst.hCdef] at hH
  obtain ⟨_, _, hS3, hS4, _⟩ := hst.hschedF (d.j + 1) (by
    rw [Nat.add_sub_cancel]
    exact ⟨hH.sigma_zero, fun n hn hnj ↦ ⟨hH.sigma_pos n (by omega), hH.clock_all n hn (by omega)⟩⟩)
  dsimp only [LeafData.S] at hS3 hS4
  rcases Nat.lt_or_ge (kk.val + 1) d.j with hlt | hge
  · have hb := sum_ite_tiltS_le_of_S4 kk (by omega) (m := d.j + 1) (by omega)
      (by linarith [hst.hW.Cvth_gt] : (0 : ℝ) ≤ 2 * d.W.Cvth)
      (s := tiltAlong d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k).sigma)
      (fun l _ ↦ tiltS_eq_tiltAlong d.W d.P d.N1 d.k l) hS4
    have hsq := (hS3.1 (kk.val + 2) (by omega) (by omega)).2.2.2.2.2.1
    refine hb.trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  · rw [Finset.sum_eq_zero (fun l _ ↦ ?_)]
    · have := hst.hP.sStar_pos
      positivity
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    have := Fin.lt_def.1 h1; have := Fin.le_def.1 h2
    have : (prevIdx d.j).val = d.j - 1 := rfl
    omega

end BoxesGrowth
end StageAux
end Skeleton
end AffineCore
