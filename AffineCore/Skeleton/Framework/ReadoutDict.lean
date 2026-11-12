/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.PlantBridge

import AffineCore.Framework.ODE.Solution
import AffineCore.Framework.ODE.Linear
public import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.PlantFacts
public import AffineCore.Skeleton.Framework.StageAux.Bridge
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The readout dictionary

We translate the readout of the whole protocol, a `SkeletonReadout` of functions of time, into the
readings of the current stage. At a time whose stage index is `m`, the readout's ramp, unit covector
`ehat`, coefficients `acoef` and `bcoef`, gradient `Gbelow`, strain `Dbelow`, feedback and stirring
rate `psidot` equal the corresponding readings `Readings.*` of the trajectory of stage `m`, provided
the covectors involved point upward (`0 < zeta 1`). For an admissible design every ramp is
nonnegative (`ramp_nonneg`). The inputs of stage `n` are the schedule `scheduleOf` at layer `n + 1`
and the two previous scales.

We also evaluate the steer at its end: the phase lengths `tb - ta` and `tb - t1` in units of
`1 / Gam`, the vanishing of the blend weight `omega1`, the prescribed horizontal covector `Zsteer`
and its rate `Zdot` at `tb`, the control there and at the next planting, and the junction identities
`zeta_junction` and `Gbelow_junction` that glue a stage to the next.
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace ReadoutDict

/-- A nonzero vector normalised by `unitVec` has norm `1`. -/
theorem norm_unitVec_of_ne_zero {v : R2} (hv : v ≠ 0) : ‖Mat2.unitVec v‖ = 1 := by
  unfold Mat2.unitVec
  rw [norm_smul, norm_div, norm_one, norm_norm, one_div_mul_eq_div,
      div_self (norm_ne_zero_iff.mpr hv)]

/-- Every vector is its norm times its unit vector. -/
theorem norm_smul_unitVec (v : R2) : ‖v‖ • Mat2.unitVec v = v := by
  unfold Mat2.unitVec
  by_cases hv : v = 0
  · rw [hv, smul_zero, smul_zero]
  · rw [smul_smul, mul_one_div, div_self (norm_ne_zero_iff.mpr hv), one_smul]

/-- The coordinates of the unit vector of `v` are `v i / ‖v‖`. -/
theorem unitVec_apply (v : R2) (i : Fin 2) : Mat2.unitVec v i = v i / ‖v‖ := by
  unfold Mat2.unitVec
  rw [PiLp.smul_apply, smul_eq_mul, one_div_mul_eq_div]

/-- A unit vector with nonnegative vertical coordinate is `unitAt` of the arcsine of its horizontal
coordinate. -/
private theorem unitAt_arcsin_of_norm_eq_one {v : R2} (hv : ‖v‖ = 1) (h : 0 ≤ v 1) :
    Mat2.unitAt (Real.arcsin (v 0)) = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← normSq_coord, hv, one_pow]
  have h0 : -1 ≤ v 0 ∧ v 0 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 0 + 1), sq_nonneg (v 0 - 1)]
  obtain ⟨c0, c1⟩ := Mat2.unitAt_coord (Real.arcsin (v 0))
  apply Mat2.ext_coord
  · rw [c0, Real.sin_arcsin h0.1 h0.2]
  · rw [c1, Real.cos_arcsin]
    have : 1 - v 0 ^ 2 = v 1 ^ 2 := by linarith
    rw [this, Real.sqrt_sq h]

/-- For `v` with positive vertical coordinate, its unit vector is `unitAt` of the arcsine of its
horizontal coordinate. -/
theorem unitAt_arcsin_unitVec {v : R2} (h : 0 < v 1) :
    Mat2.unitAt (Real.arcsin ((Mat2.unitVec v) 0)) = Mat2.unitVec v := by
  have hv : v ≠ 0 := fun h0 ↦ by rw [h0] at h; exact absurd h (lt_irrefl _)
  refine unitAt_arcsin_of_norm_eq_one (norm_unitVec_of_ne_zero hv) ?_
  rw [unitVec_apply]
  exact div_nonneg h.le (norm_nonneg _)

/-- The fixed covector `p_i` of every layer `i ≥ 1` of the protocol readout is a unit vector. -/
theorem norm_readout_p (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {i : ℕ}
    (hi : 1 ≤ i) : ‖(Protocol.readout W P N1 k).p i‖ = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Skeleton.StageAux.Bridge.readout_p_succ]
  change ‖(Fin.snoc (Protocol.Readout.hist (Protocol.protocolData W.CS P N1 k) j).P.p
      (Mat2.unitAt (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).sAngle) :
        Fin (j + 1) → R2) (Fin.last j)‖ = 1
  rw [Fin.snoc_last]
  exact Skeleton.StageAux.Stage1Basics.norm_unitAt _

/-- The last scale in the history before stage `n` is the readout scale `sigma n`. -/
private theorem hist_sigmaLast_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) :
    (Protocol.Readout.hist (Protocol.protocolData W.CS P N1 k) n).sigmaLast =
      (Protocol.readout W P N1 k).sigma n := by
  cases n with
  | zero => exact (StageAux.Bridge.readout_sigma_zero W P N1 k).symm
  | succ n => rw [Protocol.hist_succ_sigmaLast, StageAux.Bridge.readout_sigma_succ]

/-- The previous scale in the history before stage `n` is the readout scale `sigma (n - 1)`. -/
private theorem hist_sigmaPrev_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) :
    (Protocol.Readout.hist (Protocol.protocolData W.CS P N1 k) n).sigmaPrev =
      (Protocol.readout W P N1 k).sigma (n - 1) := by
  cases n with
  | zero => exact (StageAux.Bridge.readout_sigma_zero W P N1 k).symm
  | succ n => rw [Protocol.hist_succ_sigmaPrev, Nat.add_sub_cancel, hist_sigmaLast_eq]

/-- The inputs of stage `n` are `scheduleOf` at layer `n + 1`, read at the scales `sigma (n - 1)`
and `sigma n`. -/
theorem inputs_eq_scheduleOf (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n =
      Protocol.scheduleOf W.CS P N1 k (n + 1) ((Protocol.readout W P N1 k).sigma (n - 1))
        ((Protocol.readout W P N1 k).sigma n) := by
  rw [← hist_sigmaLast_eq W P N1 k n, ← hist_sigmaPrev_eq W P N1 k n]
  rfl

/-- The readout rate `Gam` of layer `n + 1` is the rate in the inputs of stage `n`. -/
theorem readout_Gam_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    (Protocol.readout W P N1 k).Gam P N1 k (n + 1) =
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam := by
  rw [inputs_eq_scheduleOf]
  change stageRate P (n + 1) (logGain P N1 k (n + 1))
      ((Protocol.readout W P N1 k).sigma (n + 1 - 2))
      ((Protocol.readout W P N1 k).sigma (n + 1 - 1)) = _
  have h : n + 1 - 2 = n - 1 := by omega
  rw [h, Nat.add_sub_cancel]
  rfl

/-- The steering rate `Lam` of layer `n + 1` is the one in the inputs of stage `n`. -/
theorem readout_Lam_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    SkeletonReadout.Lam P N1 k (n + 1) =
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam := by rfl

/-- The kick range `lamMax` of layer `n + 1` is the one in the inputs of stage `n`. -/
theorem readout_lamMax_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    (Protocol.readout W P N1 k).lamMax P N1 k (n + 1) =
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).lamMax := by
  rw [inputs_eq_scheduleOf]
  change steerRange P (n + 1) (logGain P N1 k (n + 1))
      ((Protocol.readout W P N1 k).sigma (n + 1 - 2))
      ((Protocol.readout W P N1 k).sigma (n + 1 - 1)) = _
  have h : n + 1 - 2 = n - 1 := by omega
  rw [h, Nat.add_sub_cancel]
  rfl

/-- The tilt `sTilt` of layer `n + 1` is the planting angle `sAngle` in the inputs of stage `n`. -/
theorem readout_sTilt_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    (Protocol.readout W P N1 k).sTilt P N1 k (n + 1) =
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).sAngle := by
  rw [inputs_eq_scheduleOf]
  change stageTilt P (n + 1) (logGain P N1 k (n + 1))
      ((Protocol.readout W P N1 k).sigma (n + 1 - 2))
      ((Protocol.readout W P N1 k).sigma (n + 1 - 1)) = _
  have h : n + 1 - 2 = n - 1 := by omega
  rw [h, Nat.add_sub_cancel]
  rfl

/-- Past the first stage, the tilt amplitude of stage `J + 1` is the rate times the tilt of the
inputs of stage `J`. -/
theorem readout_varpi_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {J : ℕ}
    (hJ : 1 ≤ J) :
    (Protocol.readout W P N1 k).varpi P N1 k (J + 1) =
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) J).Lam *
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) J).sAngle := by
  change tiltAmplitude P (J + 1) (logGain P N1 k (J + 1))
      ((Protocol.readout W P N1 k).sigma (J + 1 - 2))
      ((Protocol.readout W P N1 k).sigma (J + 1 - 1)) = _
  rw [inputs_eq_scheduleOf]
  have h : J + 1 - 2 = J - 1 := by omega
  rw [h, Nat.add_sub_cancel]
  change tiltAmplitude P (J + 1) _ _ _ = steerRate P (J + 1) _ * stageTilt P (J + 1) _ _ _
  unfold tiltAmplitude steerRate
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The frequency in the inputs of stage `n` is `N P N1 (n + 1)`. -/
theorem inputs_Nlay (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Nlay = N P N1 (n + 1) := by rfl

/-- Every blend has length `1` on the clock. -/
theorem inputs_blendLen (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).blendLen = 1 := by rfl

/-- Every steer has length `1 + 1 / Lam` on the clock. -/
theorem inputs_steerLen (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).steerLen =
      1 + 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam := by rfl

/-- In the planting after stage `m`, layer `j` is planted at `tIn j`. -/
theorem stageOut_P_tin_eq (pd : Protocol.ProtocolData) (m j : ℕ) (h : j < m + 1) :
    (Protocol.Readout.stageOut pd m).P.tin ⟨j, h⟩ = Protocol.Readout.tIn pd j := by
  obtain ⟨n, rfl⟩ : ∃ n, m = j + n := ⟨m - j, by omega⟩
  exact (StageAux.Bridge.stageOut_P_layer_eq pd j n h).2.2.1

/-- In the planting after stage `m`, layer `j` carries the rate of the inputs of stage `j`. -/
theorem stageOut_P_Gam_eq (pd : Protocol.ProtocolData) (m j : ℕ) (h : j < m + 1) :
    (Protocol.Readout.stageOut pd m).P.Gam ⟨j, h⟩ = (Protocol.Readout.inputs pd j).Gam := by
  obtain ⟨n, rfl⟩ : ∃ n, m = j + n := ⟨m - j, by omega⟩
  exact (StageAux.Bridge.stageOut_P_layer_eq pd j n h).2.2.2

/-- Every planting keeps the amplitude `A0` of the initial history. -/
private theorem stageOut_P_A0 (pd : Protocol.ProtocolData) :
    ∀ m : ℕ, (Protocol.Readout.stageOut pd m).P.A0 = pd.H0.P.A0 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Protocol.Readout.stageSetup pd (m + 1)).P.A0 = _
    rw [Protocol.stageSetup_succ_P]
    exact ih

/-- For the protocol instance every planting carries the design amplitude `P.A0`. -/
theorem stageOut_P_A0_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P.A0 = P.A0 :=
  stageOut_P_A0 _ m

/-- A function continuous on `[a, b]` with derivative `g'` on `(a, b)`, where `g'` is continuous on
`[a, b]`, has derivative `g'` within `[a, b]` at every point of `[a, b]`. -/
theorem hasDerivWithinAt_Icc_of_continuousOn_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g g' : ℝ → E} {a b : ℝ} (hgc : ContinuousOn g (Icc a b))
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a b)) :
    ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t := by
  have hsol : ODE.SolvesOn (fun s (_ : E) ↦ g' s) (univ : Set E) a b g :=
    { cont := hgc, derivAt := hg, mem := fun _ _ ↦ mem_univ _ }
  have hv : ContinuousOn (fun p : ℝ × E ↦ (fun s (_ : E) ↦ g' s) p.1 p.2)
      (Icc a b ×ˢ (univ : Set E)) :=
    hg'.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  exact hsol.hasDerivWithinAt_Icc hv

/-- For `n ≤ N`, a sum over `Fin N` restricted to `i < n` is the sum over `range n`. -/
theorem sum_fin_ite_lt_eq_sum_range {M : Type*} [AddCommMonoid M] {n N : ℕ}
    (h : n ≤ N) (f : ℕ → M) :
    (∑ i : Fin N, if i.val < n then f i.val else 0) = ∑ i ∈ Finset.range n, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < n then f i else 0) N, Finset.range_eq_Ico,
    Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le n) h,
    Finset.sum_eq_zero (s := Finset.Ico n N)
      (fun i hi ↦ ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)), add_zero]
  exact Finset.sum_congr rfl (fun i hi ↦ ite_eq_left (Finset.mem_Ico.mp hi).2)

/-- For `jn ≤ N + 1`, a sum over `Fin N` of `f (i + 1)` restricted to `i + 1 < jn` is the sum of `f`
over `[1, jn)`. -/
theorem sum_fin_ite_succ_lt_eq_sum_Ico {M : Type*} [AddCommMonoid M] {jn N : ℕ} (h : jn ≤ N + 1)
    (f : ℕ → M) :
    (∑ i : Fin N, if i.val + 1 < jn then f (i.val + 1) else 0) = ∑ i ∈ Finset.Ico 1 jn, f i := by
  rw [Finset.sum_Ico_eq_sum_range, ← sum_fin_ite_lt_eq_sum_range (show jn - 1 ≤ N by omega)]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  by_cases hc : i.val + 1 < jn
  · rw [ite_eq_left hc, ite_eq_left (by omega), add_comm]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- For `jn ≤ N`, the sum of `f` over `range (jn + 1)` is `f 0` plus a restricted sum over
`Fin N`. -/
private theorem sum_range_succ_eq_add_sum_fin_ite {M : Type*} [AddCommMonoid M] {jn N : ℕ}
    (h : jn ≤ N) (f : ℕ → M) :
    ∑ i ∈ Finset.range (jn + 1), f i =
      f 0 + ∑ i : Fin N, if i.val + 1 < jn + 1 then f (i.val + 1) else 0 := by
  rw [Finset.sum_range_succ', add_comm, ← sum_fin_ite_lt_eq_sum_range h (fun i ↦ f (i + 1))]
  congr 1
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  by_cases hc : i.val < jn
  · rw [ite_eq_left hc, ite_eq_left (by omega)]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- The ramp of the base, layer `0`, is identically `1`. -/
theorem readout_ramp_zero (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (t : ℝ) :
    S.ramp P N1 k 0 t = 1 := by rfl

/-- The smooth step `η` of an admissible design is nonnegative. -/
private theorem eta_nonneg (P : DesignParams) (hP : P.Admissible) (s : ℝ) :
    0 ≤ P.eta s := by
  rcases le_or_gt s 0 with h | h
  · rw [hP.eta_zero s h]
  · calc (0 : ℝ) = P.eta 0 := (hP.eta_zero 0 le_rfl).symm
      _ ≤ P.eta s := hP.eta_mono h.le

/-- Every ramp `ρ_j` is nonnegative. -/
theorem ramp_nonneg (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (hP : P.Admissible) (j : ℕ) (t : ℝ) : 0 ≤ S.ramp P N1 k j t := by
  unfold SkeletonReadout.ramp
  split_ifs
  · exact zero_le_one
  · exact eta_nonneg P hP _

/-- In the planting after stage `m`, layer `j` has frequency `N P N1 (j + 1)`. -/
theorem stageOut_P_Nlay_eq' (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m j : ℕ)
    (h : j < m + 1) :
    (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P.Nlay ⟨j, h⟩ =
      N P N1 (j + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = j + n := ⟨m - j, by omega⟩
  exact StageAux.Bridge.stageOut_P_Nlay_eq W P N1 k j n h

/-- The readout ramp of layer `j + 1` is the ramp of layer `j` in the planting after stage `m`. -/
theorem readout_ramp_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (j : Fin (m + 1)) (t : ℝ) :
    (Protocol.readout W P N1 k).ramp P N1 k (j.val + 1) t =
      Readings.ramp P.eta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        t j := by
  obtain ⟨jv, hj⟩ := j
  unfold SkeletonReadout.ramp Readings.ramp
  rw [ite_eq_right (Nat.succ_ne_zero jv), readout_Gam_succ, StageAux.Bridge.readout_tIn_succ,
    stageOut_P_Gam_eq _ m jv hj, stageOut_P_tin_eq _ m jv hj]

/-- After the start, the readout direction of the base is the base direction of the current stage
trajectory. -/
private theorem readout_ehat_zero (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} {t : ℝ}
    (ht : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m) :
    (Protocol.readout W P N1 k).ehat 0 t =
      Readings.baseDir
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) := by
  unfold SkeletonReadout.ehat
  rw [ite_eq_left rfl, Readings.baseDir_eq, StageAux.Bridge.readout_psi_eq W P N1 k ht hidx]

/-- At a time of stage index `m`, if the covector of layer `j` of the trajectory points upward, the
readout unit covector of layer `j + 1` is the unit covector of that layer. -/
private theorem readout_ehat_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m) (j : Fin (m + 1))
    (hζ : 0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
      ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j) 1) :
    (Protocol.readout W P N1 k).ehat (j.val + 1) t =
      Readings.ehat (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j := by
  unfold SkeletonReadout.ehat
  rw [ite_eq_right (Nat.succ_ne_zero _), StageAux.Bridge.readout_phi_eq W P N1 k hidx j]
  unfold Readings.ehat
  exact unitAt_arcsin_unitVec hζ

/-- At a time of stage index `m`, the readout coefficient `bcoef` of layer `j + 1` is the
coefficient `bcoef` of layer `j` of the trajectory of stage `m`. -/
theorem readout_bcoef_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).bcoef P N1 (j.val + 1) t =
      Readings.bcoef (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j := by
  obtain ⟨jv, hj⟩ := j
  unfold SkeletonReadout.bcoef Readings.bcoef
  rw [StageAux.Bridge.readout_zeta_eq W P N1 k hidx ⟨jv, hj⟩, stageOut_P_Nlay_eq' W P N1 k m jv hj]

/-- The contribution of layer `j + 1` to the readout gradient, ramp times amplitude `Aamp` times
unit covector, equals its contribution in the stage reading when its covector points upward. -/
private theorem readout_Gbelow_summand (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} {t : ℝ} (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1))
    (hζ : 0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
      ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j) 1) :
    ((Protocol.readout W P N1 k).ramp P N1 k (j.val + 1) t *
        (Protocol.readout W P N1 k).Aamp P N1 (j.val + 1) t) •
      (Protocol.readout W P N1 k).ehat (j.val + 1) t =
      -((Readings.ramp P.eta (Protocol.Readout.stageOut
        (Protocol.protocolData W.CS P N1 k) m).P t j *
          ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t).Theta j *
          (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P.Nlay j) •
        Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
          ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j) := by
  rw [readout_ramp_succ W P N1 k m j t, StageAux.Bridge.readout_Aamp_eq_Aamp W P N1 k hidx j,
    readout_ehat_succ W P N1 k hidx j hζ]
  unfold Readings.Aamp Readings.Pamp Readings.ehat
  rw [← neg_smul,
    ← norm_smul_unitVec (Readings.zeta
      (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
      ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j),
    smul_smul, norm_smul_unitVec]
  congr 1
  ring

/-- At a time of stage index `m` after the start, with the covectors of the layers below `jn`
pointing upward, the readout gradient `Gbelow` below layer `jn` is the gradient reading of the
trajectory. -/
theorem readout_Gbelow_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} {t : ℝ}
    (ht : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m) {jn : ℕ}
    (h1 : 1 ≤ jn) (h2 : jn ≤ m + 2)
    (hsign : ∀ i : Fin (m + 1), i.val + 1 < jn →
      0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) i) 1) :
    (Protocol.readout W P N1 k).Gbelow P N1 k jn t =
      Readings.Gbelow P.eta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P t
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) jn := by
  obtain ⟨jn', rfl⟩ : ∃ jn', jn = jn' + 1 := ⟨jn - 1, by omega⟩
  unfold SkeletonReadout.Gbelow Readings.Gbelow
  rw [sum_range_succ_eq_add_sum_fin_ite (show jn' ≤ m + 1 by omega), readout_ramp_zero, one_mul,
    readout_ehat_zero W P N1 k ht hidx, neg_add, stageOut_P_A0_eq, ← Finset.sum_neg_distrib]
  unfold SkeletonReadout.Aamp
  rw [ite_eq_left rfl]
  congr 1
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  by_cases hc : i.val + 1 < jn' + 1
  · rw [ite_eq_left hc, ite_eq_left hc]
    have := readout_Gbelow_summand W P N1 k hidx i (hsign i hc)
    unfold SkeletonReadout.Aamp at this
    rw [this, neg_neg]
  · rw [ite_eq_right hc, ite_eq_right hc, neg_zero]

/-- At a time of stage index `m` after the start, with the covectors of the layers below `j`
pointing upward, the readout coefficient `acoef` of layer `j + 1` is the stage reading `acoef` of
layer `j`. -/
theorem readout_acoef_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} {t : ℝ}
    (ht : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m) (j : Fin (m + 1))
    (hsign : ∀ i : Fin (m + 1), i < j →
      0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) i) 1) :
    (Protocol.readout W P N1 k).acoef P N1 k (j.val + 1) t =
      Readings.acoef P.eta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P t
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j := by
  have hG := readout_Gbelow_eq W P N1 k ht hidx (jn := j.val + 1) (by omega) (by omega)
    (fun i hi ↦ hsign i (Fin.lt_def.mpr (by omega)))
  obtain ⟨jv, hj⟩ := j
  unfold SkeletonReadout.acoef Readings.acoef
  rw [hG, StageAux.Bridge.readout_zeta_eq W P N1 k hidx ⟨jv, hj⟩,
      stageOut_P_Nlay_eq' W P N1 k m jv hj]

/-- At a time of stage index `m` after the start, the readout stirring rate `psidot` is the control
of stage `m` applied to its trajectory. -/
theorem readout_psidot_eq_control (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {m : ℕ}
    {t : ℝ} (ht : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m) :
    (Protocol.readout W P N1 k).psidot t =
      StageField.control (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).lam
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
        t ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) := by
  rw [StageAux.Bridge.readout_psidot_eq W P N1 k ht hidx]
  rfl

/-- At a time of stage index `m`, with the covectors of the layers below `jn` pointing upward, the
readout strain `Dbelow` below layer `jn` is the strain reading of the trajectory with rate
`psidot`. -/
theorem readout_Dbelow_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m) {jn : ℕ}
    (h2 : jn ≤ m + 2)
    (hsign : ∀ i : Fin (m + 1), i.val + 1 < jn →
      0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) i) 1) :
    (Protocol.readout W P N1 k).Dbelow P N1 k jn t =
      Readings.Dbelow P.eta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P t
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t)
        ((Protocol.readout W P N1 k).psidot t) jn := by
  unfold SkeletonReadout.Dbelow Readings.Dbelow
  congr 1
  rw [← sum_fin_ite_succ_lt_eq_sum_Ico (show jn ≤ m + 1 + 1 by omega)]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  by_cases hc : i.val + 1 < jn
  · rw [ite_eq_left hc, ite_eq_left hc, readout_ramp_succ W P N1 k m i t,
      StageAux.Bridge.readout_Omega_eq W P N1 k hidx i,
        readout_ehat_succ W P N1 k hidx i (hsign i hc)]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- The feedback of the base layer is zero. -/
theorem readout_feedback_zero (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (t : ℝ) :
    S.feedback P N1 k 0 t = 0 := by
  unfold SkeletonReadout.feedback
  rw [Finset.Ico_eq_empty_of_le (Nat.zero_le _), Finset.sum_empty, neg_zero, zero_div]

/-- At a time of stage index `m`, with the covectors of the layers below `j` pointing upward, the
readout feedback of layer `j + 1` is the stage feedback `feedbackIdx` of layer `j`. -/
theorem readout_feedback_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    {t : ℝ} (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1))
    (hsign : ∀ i : Fin (m + 1), i < j →
      0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) i) 1) :
    (Protocol.readout W P N1 k).feedback P N1 k (j.val + 1) t =
        Readings.feedbackIdx P.eta
          (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P t
          ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j ∧
      (Protocol.readout W P N1 k).feedback P N1 k (j.val + 1) t =
        Readings.feedback P.eta (Protocol.Readout.stageOut
          (Protocol.protocolData W.CS P N1 k) m).P t
          ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t)
            (j.val + 1) := by
  have key : (Protocol.readout W P N1 k).feedback P N1 k (j.val + 1) t =
      Readings.feedbackIdx P.eta
        (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P t
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j := by
    unfold SkeletonReadout.feedback Readings.feedbackIdx
    rw [StageAux.Bridge.readout_zeta_eq W P N1 k hidx j]
    congr 2
    rw [← sum_fin_ite_succ_lt_eq_sum_Ico (show j.val + 1 ≤ m + 1 + 1 by omega)]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    by_cases hc : i < j
    · have hc' : i.val + 1 < j.val + 1 := by rw [Fin.lt_def] at hc; omega
      rw [ite_eq_left hc', ite_eq_left hc, readout_ramp_succ W P N1 k m i t,
        StageAux.Bridge.readout_Omega_eq W P N1 k hidx i,
          readout_ehat_succ W P N1 k hidx i (hsign i hc)]
    · have hc' : ¬ (i.val + 1 < j.val + 1) := by rw [Fin.lt_def] at hc; omega
      rw [ite_eq_right hc', ite_eq_right hc]
  refine ⟨key, ?_⟩
  rw [key]
  unfold Readings.feedback
  rw [dite_eq_left ⟨Nat.succ_pos _, by omega⟩]
  congr 1

/-- The end `tOne` of the blend of layer `m + 1` is the time `t1` of stage `m`. -/
theorem readout_tOne_succ_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    (Protocol.readout W P N1 k).tOne (m + 1) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
  StageAux.Bridge.readout_tOne_succ W P N1 k m

/-- The end `tB` of the steer of layer `m + 1` is the time `tb` of stage `m`. -/
theorem readout_tB_succ_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    (Protocol.readout W P N1 k).tB (m + 1) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
  StageAux.Bridge.readout_tB_succ W P N1 k m

/-- The kick strength of layer `m + 1` is the landing root of stage `m`. -/
private theorem readout_lam_succ_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) :
    (Protocol.readout W P N1 k).lam (m + 1) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).lam
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
  StageAux.Bridge.readout_lam_succ W P N1 k m

/-- If stage `m` is current at `t1` and its trajectory there is the run without kick, the horizontal
component and the length of the covector of layer `m + 1` at `tOne` are the frozen values `z1` and
`chi1` of stage `m`. -/
theorem readout_zeta_tOne (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) m) = m)
    (hpre : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).preSteer
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) :
    ((Protocol.readout W P N1 k).zeta (m + 1) ((Protocol.readout W P N1 k).tOne (m + 1))) 0 =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).z1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
      ‖(Protocol.readout W P N1 k).zeta (m + 1) ((Protocol.readout W P N1 k).tOne (m + 1))‖ =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).chi1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
  have hz : (Protocol.readout W P N1 k).zeta (m + 1)
      (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) m) =
      Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
        (Fin.last m) := by
    have := StageAux.Bridge.readout_zeta_eq W P N1 k hidx (Fin.last m)
    rw [Fin.val_last] at this
    exact this
  rw [StageAux.Bridge.readout_tOne_succ, hz, hpre]
  exact ⟨rfl, rfl⟩

/-- Algebra of the kick argument: `Lam Gam (t - t1 - 1/Gam) = Lam (Gam (t - t1) - 1)`. -/
theorem steer_dip_arg {Lam Gam t t1 : ℝ} (hΓ : Gam ≠ 0) :
    Lam * Gam * (t - t1 - Gam⁻¹) = Lam * (Gam * (t - t1) - 1) := by grind

/-- With the frozen values `z1` and `chi1` read off the readout at `tOne`, the readout rate `ZdotAt`
of the prescribed horizontal covector is the rate `Zdot` of the steer of stage `m`. -/
private theorem readout_ZdotAt_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l t : ℝ) (hpr : Regularity.ProfileFacts (Protocol.protocolData W.CS P N1 k).pr)
    (hΓ : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam ≠ 0)
    (hz1 : ((Protocol.readout W P N1 k).zeta (m + 1) ((Protocol.readout W P N1 k).tOne (m + 1))) 0 =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).z1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hchi1 : ‖(Protocol.readout W P N1 k).zeta (m + 1) ((Protocol.readout W P N1 k).tOne (m + 1))‖ =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).chi1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    (Protocol.readout W P N1 k).ZdotAt P N1 k (m + 1) l t =
      StageField.Zdot (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t := by
  rw [Regularity.Zdot_eq hpr]
  unfold SkeletonReadout.ZdotAt
  rw [hz1, hchi1, readout_Gam_succ W P N1 k m, readout_Lam_succ W P N1 k m,
      readout_tOne_succ_eq W P N1 k m,
    steer_dip_arg hΓ]
  have he : (Protocol.protocolData W.CS P N1 k).pr.eta = P.eta := rfl
  have he' : (Protocol.protocolData W.CS P N1 k).pr.eta2 = P.eta2 := rfl
  simp only [Protocol.StageSetup.frozenAt, Protocol.StageSetup.frozenWith,
      Protocol.StageSetup.clock,
    Protocol.Readout.inputs, he, he']
  ring

/-- The same identity at the landing root: the readout `Zdot` of layer `m + 1` is the steer rate
`Zdot` of stage `m`. -/
theorem readout_Zdot_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t : ℝ)
    (hpr : Regularity.ProfileFacts (Protocol.protocolData W.CS P N1 k).pr)
    (hΓ : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam ≠ 0)
    (hz1 : ((Protocol.readout W P N1 k).zeta (m + 1) ((Protocol.readout W P N1 k).tOne (m + 1))) 0 =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).z1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hchi1 : ‖(Protocol.readout W P N1 k).zeta (m + 1) ((Protocol.readout W P N1 k).tOne (m + 1))‖ =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).chi1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    (Protocol.readout W P N1 k).Zdot P N1 k (m + 1) t =
      StageField.Zdot (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).lam
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) t := by
  unfold SkeletonReadout.Zdot
  rw [readout_lam_succ_eq]
  exact readout_ZdotAt_eq W P N1 k m _ t hpr hΓ hz1 hchi1

/-- From the hit to the end of the steer, stage `m` lasts `(1 + (1 + 1/Lam)) / Gam`. -/
theorem tb_sub_ta (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th -
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
      (1 + (1 + 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam)) /
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam := by
  rw [Protocol.StageSetup.tb, Protocol.StageSetup.t1, ← Protocol.Readout.inputs, inputs_blendLen,
    inputs_steerLen]
  ring

/-- The steer of stage `m` lasts `(1 + 1/Lam) / Gam`. -/
theorem tb_sub_t1 (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th -
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
      (1 + 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam) /
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam := by
  rw [Protocol.StageSetup.tb, ← Protocol.Readout.inputs, inputs_steerLen]
  ring

/-- On the clock `Gam t`, the time from hit to landing is `1 + (1 + 1/Lam)`. -/
theorem Gam_mul_tb_sub_ta (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (hΓ : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam ≠ 0) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam *
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th -
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).ta
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
      1 + (1 + 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam) := by
  rw [tb_sub_ta, ← mul_div_assoc, mul_div_right_comm, div_self hΓ, one_mul]

/-- At `tb` the kick argument `Lam (Gam (tb - t1) - 1)` equals `1`, the end of the kick bump. -/
private theorem Lam_mul_at_tb (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (hΓ : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam ≠ 0)
    (hΛ : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam ≠ 0) :
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam *
        ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam *
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th -
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) -
          1) = 1 := by
  rw [tb_sub_t1, ← mul_div_assoc, mul_div_right_comm, div_self hΓ, one_mul, add_sub_cancel_left,
    mul_one_div_cancel hΛ]

/-- A function equal to `1` on `[1, ∞)` has zero derivative at every `y > 1`. -/
private theorem deriv_eq_zero_of_eq_one_of_one_lt {f : ℝ → ℝ} (hf : ∀ y : ℝ, 1 ≤ y → f y = 1)
    {y : ℝ} (hy : 1 < y) : deriv f y = 0 := by
  have h : f =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) (fun z hz ↦ hf z (le_of_lt hz))
  rw [h.deriv_eq, deriv_const]

/-- Off the topological support a function and its derivative vanish. -/
private theorem eq_zero_and_deriv_eq_zero_of_notMem_tsupport {f : ℝ → ℝ} {y : ℝ}
    (hy : y ∉ tsupport f) :
    f y = 0 ∧ deriv f y = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport hy, ?_⟩
  have h : f =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hy
  rw [h.deriv_eq, deriv_const]

/-- At the end `tb` of a stage the blend weight `omega1 = 1 - eta (Gam (t - ta))` is zero, given
`eta = 1` on `[1, ∞)`. -/
private theorem omega1_at_tb (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (hη1 : ∀ y : ℝ, 1 ≤ y → P.eta y = 1)
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam)
    (hΛ : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam) (l : ℝ) :
    StageField.omega1 (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) = 0 := by
  unfold StageField.omega1
  change 1 - P.eta ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam *
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th -
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) = 0
  rw [Gam_mul_tb_sub_ta W P N1 k m hΓ.ne',
    hη1 _ (le_add_of_nonneg_right (add_nonneg zero_le_one (div_nonneg zero_le_one hΛ))), sub_self]

/-- At `tb` the prescribed horizontal covector `Zsteer` of the steer is zero, for every kick
strength. -/
theorem Zsteer_at_tb (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (hη1 : ∀ y : ℝ, 1 ≤ y → P.eta y = 1) (hη2 : tsupport P.eta2 ⊆ Ioo 0 1)
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam)
    (hΛ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam) (l : ℝ) :
    StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) = 0 := by
  have h1 : (1 : ℝ) ∉ tsupport P.eta2 := fun h ↦ absurd (hη2 h).2 (lt_irrefl 1)
  unfold StageField.Zsteer
  change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).z1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th *
      (1 - P.eta ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam *
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th -
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))) -
      l * (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).chi1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th *
      P.eta2 ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam *
        ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam *
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th -
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) -
          1)) = 0
  have hG : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam *
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th -
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
      1 + 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam := by
    rw [tb_sub_t1, ← mul_div_assoc, mul_div_right_comm, div_self hΓ.ne', one_mul]
  rw [Lam_mul_at_tb W P N1 k m hΓ.ne' hΛ.ne', hG,
    hη1 _ (le_add_of_nonneg_right (div_nonneg zero_le_one hΛ.le)),
    (eq_zero_and_deriv_eq_zero_of_notMem_tsupport h1).1]
  ring

/-- At `tb` the prescribed rate `Zdot` of the horizontal covector is zero, for every kick
strength. -/
theorem Zdot_at_tb (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (hpr : Regularity.ProfileFacts (Protocol.protocolData W.CS P N1 k).pr)
    (hη1 : ∀ y : ℝ, 1 ≤ y → P.eta y = 1) (hη2 : tsupport P.eta2 ⊆ Ioo 0 1)
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam)
    (hΛ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam) (l : ℝ) :
    StageField.Zdot (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) = 0 := by
  have h1 : (1 : ℝ) ∉ tsupport P.eta2 := fun h ↦ absurd (hη2 h).2 (lt_irrefl 1)
  rw [Regularity.Zdot_eq hpr]
  change -((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).z1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th *
        (deriv P.eta ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam *
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th -
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) *
          (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam)) -
      l * (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).chi1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th *
        (deriv P.eta2 ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam *
            ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam *
                ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
                    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th -
                  (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
                    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) -
              1)) *
          ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam *
            (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam)) = 0
  have hG : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam *
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th -
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
      1 + 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam := by
    rw [tb_sub_t1, ← mul_div_assoc, mul_div_right_comm, div_self hΓ.ne', one_mul]
  rw [Lam_mul_at_tb W P N1 k m hΓ.ne' hΛ.ne', hG,
    deriv_eq_zero_of_eq_one_of_one_lt hη1 (lt_add_of_pos_right _ (div_pos one_pos hΛ)),
    (eq_zero_and_deriv_eq_zero_of_notMem_tsupport h1).2]
  ring

/-- At `tb` the control of stage `m` reduces to the feedback of layer `m + 1`, for every kick
strength. -/
theorem control_at_tb (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (hpr : Regularity.ProfileFacts (Protocol.protocolData W.CS P N1 k).pr)
    (hη1 : ∀ y : ℝ, 1 ≤ y → P.eta y = 1) (hη2 : tsupport P.eta2 ⊆ Ioo 0 1)
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Gam)
    (hΛ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) m).Lam) (l : ℝ)
    (y : StageState (m + 1)) :
    StageField.control (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) y =
      Readings.feedback P.eta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
            y (m + 1) := by
  unfold StageField.control
  rw [omega1_at_tb W P N1 k m hη1 hΓ hΛ.le l, Zdot_at_tb W P N1 k m hpr hη1 hη2 hΓ hΛ l, zero_mul,
    add_zero, zero_div, sub_zero]
  rfl

/-- At the planting time of stage `m + 1`, its control at the planted state equals the feedback of
stage `m` at its end state. -/
theorem control_at_tin_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (hpr : Regularity.ProfileFacts (Protocol.protocolData W.CS P N1 k).pr)
    (hΓ : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (m + 1)).Gam)
    (hΛ : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (m + 1)).Lam)
    (hh : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (m + 1)).horizon)
    (l : ℝ) :
    StageField.control (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).tin
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).x0 =
      Readings.feedback P.eta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
        (m + 1) := by
  have h1 : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (m + 1)).blendLen /
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (m + 1)).Gam := by
    rw [inputs_blendLen]
    exact div_nonneg zero_le_one hΓ
  have h2 : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (m + 1)).steerLen /
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (m + 1)).Gam := by
    rw [inputs_steerLen]
    exact div_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one hΛ)) hΓ
  have hta : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (m + 1) ≤
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) (m + 1) :=
    (StageAux.Bridge.tIn_le_tB _ (m + 1) hh h1 h2).1
  have hF : ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l).ta ≤
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l).t1 :=
    le_add_of_nonneg_right h1
  have hta' : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).tin ≤
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l).ta := hta
  rw [Regularity.control_eq_growthControl
    (P := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).P)
    (c := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).clock)
    (F := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).frozenAt
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
    (t := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m + 1)).tin)
      hpr hΓ hΛ hF hta']
  unfold StageField.growthControl
  rw [Nat.add_sub_cancel, Protocol.stageSetup_succ_x0, Protocol.stageSetup_succ_P]
  exact Protocol.feedback_plantState le_rfl

/-- The covectors of the older layers in the planted state of stage `m + 1` are those of the final
state of stage `m`. -/
theorem zeta_junction (pd : Protocol.ProtocolData) (m : ℕ) (j : Fin (m + 1)) :
    Readings.zeta (Protocol.Readout.stageSetup pd (m + 1)).P
      (Protocol.Readout.stageSetup pd (m + 1)).x0
        j.castSucc =
      Readings.zeta (Protocol.Readout.stageSetup pd m).P
        ((Protocol.Readout.stageSetup pd m).traj pd.pr pd.th
          ((Protocol.Readout.stageSetup pd m).tb pd.pr pd.th)) j := by
  rw [Protocol.stageSetup_succ_x0, Protocol.stageSetup_succ_P]
  exact Protocol.zeta_plantState_castSucc ..

/-- The gradient below layer `jn ≤ m + 2` at the planted state of stage `m + 1` is the gradient at
the final state of stage `m`. -/
theorem Gbelow_junction (pd : Protocol.ProtocolData) (m : ℕ) {jn : ℕ} (hjn : jn ≤ m + 2) :
    Readings.Gbelow pd.pr.eta (Protocol.Readout.stageSetup pd (m + 1)).P
        (Protocol.Readout.stageSetup pd (m + 1)).tin
          (Protocol.Readout.stageSetup pd (m + 1)).x0 jn =
      Readings.Gbelow pd.pr.eta (Protocol.Readout.stageSetup pd m).P
        ((Protocol.Readout.stageSetup pd m).tb pd.pr pd.th)
        ((Protocol.Readout.stageSetup pd m).traj pd.pr pd.th
          ((Protocol.Readout.stageSetup pd m).tb pd.pr pd.th)) jn := by
  rw [Protocol.stageSetup_succ_x0, Protocol.stageSetup_succ_P]
  exact Protocol.Gbelow_plantState hjn

end ReadoutDict
end Skeleton
end AffineCore
