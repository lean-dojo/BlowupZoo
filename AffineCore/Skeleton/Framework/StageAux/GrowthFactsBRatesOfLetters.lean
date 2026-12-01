/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH
import AffineCore.Skeleton.Framework.StageAux.GrowthRates
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
import AffineCore.Framework.Numerics.Generic
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRestOfStanding
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Rate fields of the stage-side growth facts from the letters

We prove the rate fields of `GrowthAdequate.GrowthFactsB` for leaf data whose box constants are
chosen from the letters (`IsOfLetters`, `IsBlendOfLetters`), under the planting standing
`PreStanding`. The drift rates of the growth boxes (the `ρ` rate of the previous layer
`rhoPrevRate`, the covector length rate `chiRate`, the per-layer `ρ` rates `rhoRateAt`, the relative
tilt rate of the new layer) times the growth horizon fit inside the gaps between the recovered and
assumed edges (`b1_rhoDrift_rate_hi_ofLetters`, `b1_chi_hi_ofLetters`, `b1_zeta_lo_ofLetters`,
`b1_vthTop_drift_ofLetters`), and the tilt bands stay inside the charts. From the schedule facts we
read sums of tilts and clock sizes and `Γ ≈ s σ`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthFactsBRatesOfLetters

open Protocol Leaves BoxesGrowth GrowthAdequate GrowthPlanting GrowthRates

/-- The clock size of protocol stage `i` is the readout `σ (i + 1)`. -/
theorem sigma_eq (d : LeafData) (i : ℕ) : Readout.sigma d.pd i = d.S.sigma (i + 1) := by rfl

/-- The rate `Γ` of protocol stage `j` is the readout rate of stage `j + 1`. -/
theorem inputs_Gam_eq (d : LeafData) :
    (Readout.inputs d.pd d.j).Gam = d.S.Gam d.P d.N1 d.k (d.j + 1) := by
  change (Readout.inputs d.pd d.j).Gam =
    (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1)
  rw [ReadoutDict.readout_Gam_succ]
  rfl

/-- The horizon of stage `j` is `thor - tin`. -/
theorem thor_sub_tin (d : LeafData) :
    (Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin =
      (Readout.inputs d.pd d.j).horizon := by
  change (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon - _ = _
  have : (Readout.stageSetup d.pd d.j).inp = Readout.inputs d.pd d.j := rfl
  rw [this]; ring

/-- The inputs of the stage setup are the readout inputs. -/
theorem setup_inp_eq (d : LeafData) :
    (Readout.stageSetup d.pd d.j).inp = Readout.inputs d.pd d.j := by rfl

/-- The readout tilt is `tiltAlong` of the schedule. -/
theorem sTilt_eq_tiltAlong (d : LeafData) (m : ℕ) :
    d.S.sTilt d.P d.N1 d.k m = tiltAlong d.P d.N1 d.k d.S.sigma m := by rfl

/-- Under the planting standing, the schedule facts `SchedS1` to `sched_S10` at stage `j + 1`. -/
private theorem sched_all {d : LeafData} (hst : PreStanding d) :
    SchedS1 d.epsS d.S.sigma (d.j + 1) ∧
    SchedS3 d.W d.P d.epsS d.N1 d.k (tiltAlong d.P d.N1 d.k d.S.sigma)
      (tiltAmpAlong d.P d.N1 d.k d.S.sigma) (d.j + 1) ∧
    SchedS4 d.epsS (tiltAlong d.P d.N1 d.k d.S.sigma) (d.j + 1) ∧
    SchedS9 d.P d.epsS d.N1 d.k d.S.sigma (tiltAlong d.P d.N1 d.k d.S.sigma)
      (rateAlong d.P d.N1 d.k d.S.sigma) (steerRateAlong d.P d.N1 d.k)
      (tiltAmpAlong d.P d.N1 d.k d.S.sigma) (d.j + 1) ∧
    sched_S10 d.epsS d.S.sigma (tiltAlong d.P d.N1 d.k d.S.sigma) (rateAlong d.P d.N1 d.k d.S.sigma)
      (steerRateAlong d.P d.N1 d.k) (d.j + 1) := by
  have hall := hst.hschedF (d.j + 1) (clockLaw_of_standing hst)
  exact ⟨hall.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.1⟩

/-- Under the planting standing, `CS s_m ≤ εs` for `2 ≤ m ≤ j + 1`. -/
theorem CS_sTilt_le {d : LeafData} (hst : PreStanding d) {m : ℕ} (h2 : 2 ≤ m)
    (hm : m ≤ d.j + 1) :
    d.W.CS * d.S.sTilt d.P d.N1 d.k m ≤ d.epsS :=
  (((sched_all hst).2.1).1 m h2 hm).2.2.2.2.1

/-- Under the planting standing, the tilts after stage `j'` sum to at most `εs s_{j'}`. -/
private theorem sum_sTilt_le {d : LeafData} (hst : PreStanding d) {j' n : ℕ} (h1 : 1 ≤ j')
    (hjn : j' ≤ n) (hn : n ≤ d.j + 1) :
    (∑ l ∈ Finset.Ioc j' n, d.S.sTilt d.P d.N1 d.k l) ≤ d.epsS * d.S.sTilt d.P d.N1 d.k j' :=
  (sched_all hst).2.2.1 j' n h1 hjn hn

/-- Under the planting standing, `(1 - εs) Σ_{p ≤ q} σ_p ≤ σ_q`. -/
theorem sum_sigma_le {d : LeafData} (hst : PreStanding d) {q : ℕ} (hq : q + 1 ≤ d.j + 1) :
    (1 - d.epsS) * (∑ p ∈ Finset.range (q + 1), d.S.sigma p) ≤ d.S.sigma q :=
  ((sched_all hst).1.2.2.2.2.1 q hq).1

/-- Under the planting standing, every clock size up to `j` is at least one. -/
theorem one_le_sigma {d : LeafData} (hst : PreStanding d) {q : ℕ} (hq : q + 1 ≤ d.j + 1) :
    1 ≤ d.S.sigma q :=
  (sched_all hst).1.2.1 q hq

/-- Under the planting standing, `Γ_m ≤ s_m σ_{m-1}`. -/
theorem Gam_le_sTilt_sigma {d : LeafData} (hst : PreStanding d) {m : ℕ} (h2 : 2 ≤ m)
    (hm : m ≤ d.j + 1) :
    d.S.Gam d.P d.N1 d.k m ≤ d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) :=
  (((sched_all hst).2.2.2.1).1 m h2 hm).2.2.2.1

/-- Under the planting standing, `s_m σ_{m-1} ≤ (1 + εs) Γ_m`. -/
theorem sTilt_sigma_le_Gam {d : LeafData} (hst : PreStanding d) {m : ℕ} (h2 : 2 ≤ m)
    (hm : m ≤ d.j + 1) :
    d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) ≤ (1 + d.epsS) * d.S.Gam d.P d.N1 d.k m :=
  (((sched_all hst).2.2.2.1).1 m h2 hm).2.2.2.2.1

/-- Under the planting standing, `(1 - εs) Σ_{2 ≤ i ≤ m} s_i σ_{i-1} ≤ (1 + εs) Γ_m`. -/
theorem sum_sTilt_sigma_le {d : LeafData} (hst : PreStanding d) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m ≤ d.j + 1) :
    (1 - d.epsS) * (∑ i ∈ Finset.Icc 2 m, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1)) ≤
      (1 + d.epsS) * d.S.Gam d.P d.N1 d.k m :=
  (((sched_all hst).2.2.2.2).2 m h1 hm).2.2.2

/-- Under the planting standing, `εs ≤ 1/2`. -/
theorem epsS_le_half {d : LeafData} (hst : PreStanding d) : d.epsS ≤ 1 / 2 :=
  hst.hsmall.epss_le_half

section OfLetters

/-- The growth box constants of the leaf data are those chosen from the letters. -/
@[expose] def IsOfLetters (d : LeafData) : Prop :=
  d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS

/-- The growth box edges are those chosen from the letters. -/
theorem box_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box = Consts.ofLetters d.W d.L d.P d.eps d.epsS := by unfold IsOfLetters at h; rw [h]; rfl

/-- The growth cap coefficients are those chosen from the letters. -/
theorem cap_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.cap = CapConsts.ofLetters d.W d.L d.epsS := by unfold IsOfLetters at h; rw [h]; rfl

/-- With constants from the letters, `OmTopCoef = 3`. -/
theorem OmTopCoef_eq {d : LeafData} (h : IsOfLetters d) : d.cG.cap.OmTopCoef = 3 := by
  rw [cap_eq h]; rfl
/-- With constants from the letters, `ThetaTopCoef = 27 (1 + Cvth)`. -/
theorem ThetaTopCoef_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.cap.ThetaTopCoef = 27 * (1 + d.W.Cvth) := by
  rw [cap_eq h]; rfl
/-- With constants from the letters, `aOldR = kAmpHold εs`. -/
theorem aOldR_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by rw [box_eq h]; rfl
/-- With constants from the letters, `psiTolR = (kPsi + kPsiG εs) εs`. -/
theorem psiTolR_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.psiTolR = (d.L.kPsi + d.L.kPsiG * d.epsS) * d.epsS := by rw [box_eq h]; rfl

/-- With constants from the letters, `aPrevR = (kClock + 4 kRhoIncr) εs`. -/
theorem aPrevR_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.aPrevR = (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS := by rw [box_eq h]; rfl
/-- With constants from the letters, `OmOldHiA = 2 CW`. -/
private theorem OmOldHiA_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.OmOldHiA = 2 * d.W.CW := by rw [box_eq h]; rfl
/-- With constants from the letters, `OmOldLoA = cW / 2`. -/
private theorem OmOldLoA_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.OmOldLoA = d.W.cW / 2 := by rw [box_eq h]; rfl
/-- With constants from the letters, `vthOldHiA = 2 Cvth`. -/
theorem vthOldHiA_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.vthOldHiA = 2 * d.W.Cvth := by rw [box_eq h]; rfl
/-- With constants from the letters, `vthTopHiA = 2 Cvth`. -/
theorem vthTopHiA_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.vthTopHiA = 2 * d.W.Cvth := by rw [box_eq h]; rfl
/-- With constants from the letters, `vthTopLoR = 1 - kGrowthDrift εs`. -/
private theorem vthTopLoR_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [box_eq h]; rfl
/-- With constants from the letters, `chiLoA = 1/2`. -/
private theorem chiLoA_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.chiLoA = 1 / 2 := by rw [box_eq h]; rfl
/-- With constants from the letters, `phiPrevA = 2 (Cphi + Cvth)`. -/
theorem phiPrevA_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.phiPrevA = 2 * (d.W.Cphi + d.W.Cvth) := by rw [box_eq h]; rfl
/-- With constants from the letters, `phiTopA1 = 2 (Cphi + Cvth)`. -/
private theorem phiTopA1_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.phiTopA1 = 2 * (d.W.Cphi + d.W.Cvth) := by rw [box_eq h]; rfl
/-- With constants from the letters, `phiTopA2 = 2 Cvth`. -/
private theorem phiTopA2_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.phiTopA2 = 2 * d.W.Cvth := by rw [box_eq h]; rfl
/-- With constants from the letters, `lenLoC = 1/2`. -/
private theorem lenLoC_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.lenLoC = 1 / 2 := by rw [box_eq h]; rfl
/-- With constants from the letters, `lenHiC = 2`. -/
theorem lenHiC_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.lenHiC = 2 := by rw [box_eq h]; rfl
/-- With constants from the letters, `z2C = 1/4`. -/
private theorem z2C_eq {d : LeafData} (h : IsOfLetters d) :
    d.cG.box.z2C = 1 / 4 := by rw [box_eq h]; rfl

/-- With constants from the letters and valid windows, the absolute old vorticity cap is `2 CW`. -/
theorem omOldAbs_eq {d : LeafData} (hW : d.W.Valid) (h : IsOfLetters d) :
    omOldAbs d.cG = 2 * d.W.CW := by
  unfold omOldAbs
  rw [OmOldLoA_eq h, OmOldHiA_eq h]
  have h1 := hW.cW_pos
  have h2 := hW.cW_lt
  have h3 := hW.CW_gt
  have h4 := hW.vbar_gt
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  exact max_eq_right (by linarith)

end OfLetters

/-- A guarded sum over `Fin (j + 1)` of the indices in `(a, b]` is the sum over `Finset.Ioc a b`. -/
private theorem sum_fin_ite_Ioc {M : Type*} [AddCommMonoid M] (j a b : ℕ) (hb : b ≤ j) (f : ℕ → M) :
    (∑ l : Fin (j + 1), if a < l.val ∧ l.val ≤ b then f l.val else 0) =
      ∑ m ∈ Finset.Ioc a b, f m := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if a < i ∧ i ≤ b then f i else 0) (j + 1),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  omega

/-- The old-tilt sum with weight `v ≥ 0` over the layers above `kk + 1` is at most
`v * ((1 + epsS) * sTilt (kk + 2))`. -/
private theorem sum_ite_tiltS_le {d : LeafData} (hst : PreStanding d) {v : ℝ} (hv : 0 ≤ v)
    (kk : Fin (d.j + 1)) (hk : kk.val + 2 ≤ d.j) :
    (∑ l : Fin (d.j + 1), if kk < l ∧ l ≤ prevIdx d.j then v * Readout.tiltS d.pd l.val else 0) ≤
      v * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (kk.val + 2)) := by
  have hsum : (∑ l : Fin (d.j + 1),
      if kk < l ∧ l ≤ prevIdx d.j then v * Readout.tiltS d.pd l.val else 0) =
      v * ∑ m ∈ Finset.Ioc (kk.val + 1) d.j, d.S.sTilt d.P d.N1 d.k m := by
    have e : Finset.Ioc (kk.val + 1) d.j = (Finset.Ioc kk.val (d.j - 1)).image (· + 1) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_image]; constructor
      · intro h; exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [Finset.mul_sum, e, Finset.sum_image (fun a _ b _ h ↦ by simpa using h),
      ← sum_fin_ite_Ioc d.j kk.val (d.j - 1) (Nat.sub_le _ _)
        (fun m ↦ v * d.S.sTilt d.P d.N1 d.k (m + 1))]
    refine Finset.sum_congr rfl (fun l _ ↦ ?_)
    simp only [Fin.lt_def, Fin.le_def, prevIdx, GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt]
  rw [hsum]
  refine mul_le_mul_of_nonneg_left ?_ hv
  have hsplit : ∑ m ∈ Finset.Ioc (kk.val + 1) d.j, d.S.sTilt d.P d.N1 d.k m =
      d.S.sTilt d.P d.N1 d.k (kk.val + 2) +
        ∑ m ∈ Finset.Ioc (kk.val + 2) d.j, d.S.sTilt d.P d.N1 d.k m := by
    have : Finset.Ioc (kk.val + 1) d.j = insert (kk.val + 2) (Finset.Ioc (kk.val + 2) d.j) := by
      grind
    rw [this, Finset.sum_insert (by simp)]
  rw [hsplit]
  have h4 := sum_sTilt_le hst (j' := kk.val + 2) (n := d.j) (by omega) hk (by omega)
  linarith

/-- Under the planting standing, the old tilt sum from layer `kk` is at most
`vthOldHiA (1 + εs) s_{kk+2}`. -/
theorem oldTiltSum_le {d : LeafData} (hst : PreStanding d) (hv : 0 ≤ d.cG.box.vthOldHiA)
    (kk : Fin (d.j + 1)) (hk : kk.val + 2 ≤ d.j) :
    oldTiltSum d.cG d.pd d.j kk ≤
      d.cG.box.vthOldHiA * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (kk.val + 2)) :=
  sum_ite_tiltS_le hst hv kk hk

/-- Under the planting standing, `rhoPrevRate ≤ omOldAbs vthOldHiA (1 + εs) Σ s_i σ_{i-1}`. -/
private theorem rhoPrevRate_le_sum {d : LeafData} (hst : PreStanding d)
    (hv : 0 ≤ d.cG.box.vthOldHiA) (hom : 0 ≤ omOldAbs d.cG) :
    rhoPrevRate d.cG d.pd d.j ≤ omOldAbs d.cG * d.cG.box.vthOldHiA * (1 + d.epsS) *
      ∑ i ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1) := by
  set A := omOldAbs d.cG * d.cG.box.vthOldHiA * (1 + d.epsS) with hA
  have e : Finset.Icc 2 d.j = (Finset.range (d.j - 1)).image (· + 2) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
    · intro h; exact ⟨m - 2, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  have hR : A * ∑ i ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1) =
      ∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        (fun m ↦ A * (d.S.sTilt d.P d.N1 d.k (m + 2) * d.S.sigma (m + 2 - 1))) kk.val else 0 := by
    rw [Finset.mul_sum, e, Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
    exact (ReadoutDict.sum_fin_ite_lt_eq_sum_range (M := ℝ) (N := d.j + 1) (by omega)
      (fun m ↦ A * (d.S.sTilt d.P d.N1 d.k (m + 2) * d.S.sigma (m + 2 - 1)))).symm
  rw [hR]
  unfold rhoPrevRate
  refine Finset.sum_le_sum fun kk _ ↦ ?_
  by_cases hk : kk.val + 2 ≤ d.j
  · have hlt : kk < prevIdx d.j := by simp [Fin.lt_def, prevIdx]; omega
    rw [ite_eq_left hlt, ite_eq_left (by omega), one_mul, sigma_eq]
    change omOldAbs d.cG * d.S.sigma (kk.val + 1) * oldTiltSum d.cG d.pd d.j kk ≤
      A * (d.S.sTilt d.P d.N1 d.k (kk.val + 2) * d.S.sigma (kk.val + 2 - 1))
    rw [show kk.val + 2 - 1 = kk.val + 1 by omega, hA]
    have hσk : 0 ≤ d.S.sigma (kk.val + 1) :=
      zero_le_one.trans (one_le_sigma hst (q := kk.val + 1) (by omega))
    have := mul_le_mul_of_nonneg_left (oldTiltSum_le hst hv kk hk) (mul_nonneg hom hσk)
    nlinarith [this]
  · have hnlt : ¬ kk < prevIdx d.j := by simp [Fin.lt_def, prevIdx]; omega
    rw [ite_eq_right hnlt, ite_eq_right (by omega)]

/-- Under the planting standing, `rhoPrevRate` times the horizon is at most
`omOldAbs vthOldHiA ((1 + εs)² / (1 - εs)) CS s_{j-1}`. -/
private theorem rhoPrevRate_horizon_le {d : LeafData} (hst : PreStanding d)
    (hv : 0 ≤ d.cG.box.vthOldHiA) (hom : 0 ≤ omOldAbs d.cG) :
    rhoPrevRate d.cG d.pd d.j * (Readout.inputs d.pd d.j).horizon ≤
      omOldAbs d.cG * d.cG.box.vthOldHiA * ((1 + d.epsS) ^ 2 / (1 - d.epsS)) * d.W.CS *
        Readout.tiltS d.pd (d.j - 1) := by
  have hεs := hst.hεs
  have hεh := epsS_le_half hst
  have hj := hst.one_le
  have hCS : 0 < d.W.CS := lt_trans one_pos hst.hW.CS_gt
  have hσ : 0 < d.S.sigma (d.j - 1) := lt_of_lt_of_le one_pos (one_le_sigma hst (by omega))
  have h1ε : 0 < 1 - d.epsS := by linarith
  rw [inputs_horizon_eq hst, GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt,
      show d.j - 1 + 1 = d.j by omega]
  have hrate := rhoPrevRate_le_sum hst hv hom
  have hA : 0 ≤ omOldAbs d.cG * d.cG.box.vthOldHiA * (1 + d.epsS) := by positivity
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hj1' : d.j = 1 := by omega
    have hempty : ∑ i ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1) = 0 := by cas
    have h0 : rhoPrevRate d.cG d.pd d.j ≤ 0 := by simpa [hempty] using hrate
    have hs : 0 ≤ d.S.sTilt d.P d.N1 d.k d.j := by
      rw [hj1']; change 0 ≤ stageTilt d.P 1 _ _ _; simp [stageTilt, hst.hP.sStar_pos.le]
    have : rhoPrevRate d.cG d.pd d.j * (d.W.CS / d.S.sigma (d.j - 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
    have : 0 ≤ omOldAbs d.cG * d.cG.box.vthOldHiA * ((1 + d.epsS) ^ 2 / (1 - d.epsS)) * d.W.CS *
        d.S.sTilt d.P d.N1 d.k d.j := by positivity
    linarith
  · have h10 := sum_sTilt_sigma_le hst (m := d.j) hj (Nat.le_succ _)
    have h9 := Gam_le_sTilt_sigma hst (m := d.j) hj2 (Nat.le_succ _)
    have hS : ∑ i ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1) ≤
        (1 + d.epsS) / (1 - d.epsS) * (d.S.sTilt d.P d.N1 d.k d.j * d.S.sigma (d.j - 1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1ε]
      nlinarith [h10, h9, hεs]
    have h1 := hrate.trans (mul_le_mul_of_nonneg_left hS hA)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ d.W.CS / d.S.sigma (d.j - 1) by positivity)
    refine h2.trans (le_of_eq ?_)
    field_simp

section Fields

/-- Under the planting standing and `Dominates`, the constant of `rhoPrevRate_horizon_le` with the
letter values is at most `kRhoRate CT`. -/
private theorem rho_budget {d : LeafData} (hst : PreStanding d) (hdom : d.L.Dominates d.W d.P) :
    2 * d.W.CW * (2 * d.W.Cvth) * ((1 + d.epsS) ^ 2 / (1 - d.epsS)) * d.W.CS ≤
      d.L.kRhoRate * d.W.CT := by
  have hεs := hst.hεs
  have hεh := epsS_le_half hst
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  have hCS : 0 < d.W.CS := lt_trans one_pos hst.hW.CS_gt
  have hslack : (1 + d.epsS) ^ 2 / (1 - d.epsS) ≤ 5 := by cega
  have hr := hdom.kRhoRate_dom
  have hCT : d.W.CT = 2 * d.W.CS := rfl
  rw [hCT]
  have h0 : 0 ≤ 2 * d.W.CW * (2 * d.W.Cvth) * d.W.CS := by positivity
  calc 2 * d.W.CW * (2 * d.W.Cvth) * ((1 + d.epsS) ^ 2 / (1 - d.epsS)) * d.W.CS
      = 2 * d.W.CW * (2 * d.W.Cvth) * d.W.CS * ((1 + d.epsS) ^ 2 / (1 - d.epsS)) := by ring
    _ ≤ 2 * d.W.CW * (2 * d.W.Cvth) * d.W.CS * 5 := mul_le_mul_of_nonneg_left hslack h0
    _ = 10 * d.W.CW * d.W.Cvth * (2 * d.W.CS) := by ring
    _ ≤ d.L.kRhoRate * (2 * d.W.CS) := by nlinarith

/-- The `ρ` drift of the previous layer over the growth horizon is at most `rhoDriftHiR s_{j-1}`. -/
theorem b1_rhoDrift_rate_hi_ofLetters {d : LeafData} (hst : PreStanding d)
    (hdom : d.L.Dominates d.W d.P) (OmOldHiA_val : d.cG.box.OmOldHiA = 2 * d.W.CW)
    (OmOldLoA_val : d.cG.box.OmOldLoA = d.W.cW / 2)
    (vthOldHiA_val : d.cG.box.vthOldHiA = 2 * d.W.Cvth)
    (rhoDriftHiR_val : d.cG.box.rhoDriftHiR = d.L.kRhoIncr) :
    rhoPrevRate d.cG d.pd d.j * (Readout.stageSetup d.pd d.j).inp.horizon ≤
      d.cG.box.rhoDriftHiR * Readout.tiltS d.pd (d.j - 1) := by
  have hom : omOldAbs d.cG = 2 * d.W.CW := by
    unfold omOldAbs; rw [OmOldLoA_val, OmOldHiA_val]
    have h1 := hst.hW.cW_pos; have h2 := hst.hW.cW_lt; have h3 := hst.hW.CW_gt
    have h4 := hst.hW.vbar_gt
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact max_eq_right (by linarith)
  have hv : 0 ≤ d.cG.box.vthOldHiA := by rw [vthOldHiA_val]; linarith [hst.hW.Cvth_gt]
  have hom0 : 0 ≤ omOldAbs d.cG := by rw [hom]; linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hs : 0 ≤ Readout.tiltS d.pd (d.j - 1) := by
    rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt, show d.j - 1 + 1 =
        d.j from by have := hst.one_le; omega]
    rcases Nat.lt_or_ge d.j 2 with h | h
    · rw [show d.j = 1 by have := hst.one_le; omega]
      change 0 ≤ stageTilt d.P 1 _ _ _; simp [stageTilt, hst.hP.sStar_pos.le]
    · exact (sTilt_pos_le_of_pre hst h (Nat.le_succ _)).1.le
  rw [setup_inp_eq]
  refine (rhoPrevRate_horizon_le hst hv hom0).trans ?_
  rw [hom, vthOldHiA_val, rhoDriftHiR_val]
  exact mul_le_mul_of_nonneg_right ((rho_budget hst hdom).trans hdom.kRhoIncr_dom) hs

/-- `chiRate` written as `rhoPrevRate` plus the old vorticities times the top relative tilt cap. -/
private theorem chiRate_eq {d : LeafData} :
    chiRate d.cG d.pd d.j = rhoPrevRate d.cG d.pd d.j +
      omOldAbs d.cG * vthTopAbs d.cG * Readout.tiltS d.pd d.j *
        ∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0 := by
  unfold chiRate rhoPrevRate
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun kk _ ↦ ?_)
  have hpl : prevIdx d.j ≤ Fin.last d.j := Fin.le_last _
  by_cases hk : kk < prevIdx d.j
  · rw [ite_eq_left (lt_of_lt_of_le hk hpl), ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]; ring
  · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]
    split_ifs <;> simp

/-- Under the planting standing, the clock sizes of the old layers sum to at most
`σ_{j-1} / (1 - εs)`. -/
theorem sum_old_sigma_le {d : LeafData} (hst : PreStanding d) :
    (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0) ≤
      d.S.sigma (d.j - 1) / (1 - d.epsS) := by
  have hj := hst.one_le
  have hεh := epsS_le_half hst
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hconv : (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0) =
      ∑ i ∈ Finset.range (d.j - 1), d.S.sigma (i + 1) := by
    rw [← ReadoutDict.sum_fin_ite_lt_eq_sum_range (N := d.j + 1) (n := d.j - 1) (by omega)
      (fun i ↦ d.S.sigma (i + 1))]
    refine Finset.sum_congr rfl (fun kk _ ↦ ?_)
    simp only [Fin.lt_def, prevIdx, sigma_eq]
  rw [hconv, le_div_iff₀ h1ε]
  have hsub : ∑ i ∈ Finset.range (d.j - 1), d.S.sigma (i + 1) ≤
      ∑ p ∈ Finset.range (d.j - 1 + 1), d.S.sigma p := by
    rw [Finset.sum_range_succ']
    have h0 : 0 ≤ d.S.sigma 0 := zero_le_one.trans (one_le_sigma hst (q := 0) (by omega))
    linarith
  have h1 := sum_sigma_le hst (q := d.j - 1) (by omega)
  nlinarith [hsub, h1, h1ε]

/-- Under the planting standing with the letter edges, `0 ≤ chiRate · horizon ≤ kGrowthDrift εs`. -/
theorem chiRate_horizon_le {d : LeafData} (hst : PreStanding d)
    (OmOldHiA_val : d.cG.box.OmOldHiA = 2 * d.W.CW) (OmOldLoA_val : d.cG.box.OmOldLoA = d.W.cW / 2)
    (vthOldHiA_val : d.cG.box.vthOldHiA = 2 * d.W.Cvth)
    (vthTopHiA_val : d.cG.box.vthTopHiA = 2 * d.W.Cvth)
    (vthTopLoA_val : d.cG.box.vthTopLoA = 0)
    (kGrowthDrift_dom : 64 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kGrowthDrift) :
    0 ≤ chiRate d.cG d.pd d.j * (Readout.inputs d.pd d.j).horizon ∧
    chiRate d.cG d.pd d.j * (Readout.inputs d.pd d.j).horizon ≤ d.L.kGrowthDrift * d.epsS := by
  have hεs := hst.hεs
  have hεh := epsS_le_half hst
  have hj := hst.one_le
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hCS : 1 < d.W.CS := hst.hW.CS_gt
  have hσ : 0 < d.S.sigma (d.j - 1) := lt_of_lt_of_le one_pos (one_le_sigma hst (by omega))
  have hom : omOldAbs d.cG = 2 * d.W.CW := by
    unfold omOldAbs; rw [OmOldLoA_val, OmOldHiA_val]
    have h1 := hst.hW.cW_pos; have h2 := hst.hW.cW_lt; have h3 := hst.hW.CW_gt
    have h4 := hst.hW.vbar_gt
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact max_eq_right (by linarith)
  have hvt : vthTopAbs d.cG = 2 * d.W.Cvth := by
    unfold vthTopAbs; rw [vthTopLoA_val, vthTopHiA_val, abs_zero, abs_of_nonneg (by linarith)]
    exact max_eq_right (by linarith)
  have hv : 0 ≤ d.cG.box.vthOldHiA := by rw [vthOldHiA_val]; linarith
  have hom0 : 0 ≤ omOldAbs d.cG := by rw [hom]; linarith
  have hsum0 :
      0 ≤ ∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0 :=
    Finset.sum_nonneg fun kk _ ↦ by
      split_ifs
      · rw [sigma_eq]; exact zero_le_one.trans (one_le_sigma hst (q := kk.val + 1) (by omega))
      · exact le_rfl
  have hs : ∀ i, i ≤ d.j → 0 ≤ Readout.tiltS d.pd i := fun i hi ↦ by
    rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt];
        exact (GrowthPlanting.sTilt_pos hst i hi).le
  have hrate0 : 0 ≤ rhoPrevRate d.cG d.pd d.j := by
    unfold rhoPrevRate
    refine Finset.sum_nonneg fun kk _ ↦ ?_
    split_ifs with hk
    · rw [one_mul, sigma_eq]
      refine mul_nonneg (mul_nonneg hom0
        (zero_le_one.trans (one_le_sigma hst (q := kk.val + 1) ?_))) ?_
      · simp [Fin.lt_def, prevIdx] at hk; omega
      · exact oldTiltSum_nonneg _ _ _ _ hv (fun l hl ↦ by
          rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt]; exact GrowthPlanting.sTilt_pos hst
              l.val (by omega))
    · exact le_rfl
  have hhor : 0 ≤ (Readout.inputs d.pd d.j).horizon := by
    rw [inputs_horizon_eq hst]; positivity
  have hchi0 : 0 ≤ chiRate d.cG d.pd d.j := by
    rw [chiRate_eq]
    exact add_nonneg hrate0 (mul_nonneg (mul_nonneg (mul_nonneg hom0 (by rw [hvt]; linarith))
      (hs d.j le_rfl)) hsum0)
  refine ⟨mul_nonneg hchi0 hhor, ?_⟩
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hj1' : d.j = 1 := by omega
    have hz : chiRate d.cG d.pd d.j = 0 := by
      unfold chiRate
      refine Finset.sum_eq_zero fun kk _ ↦ ?_
      have : ¬ kk < prevIdx d.j := by simp [prevIdx, hj1']
      simp [this]
    rw [hz, zero_mul]
    exact mul_nonneg (le_trans (by positivity) kGrowthDrift_dom) hεs.le
  · have hρ := rhoPrevRate_horizon_le hst hv hom0
    rw [hom, vthOldHiA_val, GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt,
        show d.j - 1 + 1 = d.j by omega] at hρ
    have hold : omOldAbs d.cG * vthTopAbs d.cG * Readout.tiltS d.pd d.j *
        (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0) *
          (Readout.inputs d.pd d.j).horizon ≤
          2 * d.W.CW * (2 * d.W.Cvth) * d.epsS * (1 / (1 - d.epsS)) := by
      rw [hom, hvt, inputs_horizon_eq hst, GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt]
      have h1 := sum_old_sigma_le hst
      have hx : d.W.CS * d.S.sTilt d.P d.N1 d.k (d.j + 1) ≤ d.epsS :=
        CS_sTilt_le hst (by omega) le_rfl
      have hq : (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0) /
          d.S.sigma (d.j - 1) ≤ 1 / (1 - d.epsS) := by
        rw [div_le_iff₀ hσ]
        calc (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0)
            ≤ d.S.sigma (d.j - 1) / (1 - d.epsS) := h1
          _ = 1 / (1 - d.epsS) * d.S.sigma (d.j - 1) := by ring
      have e : 2 * d.W.CW * (2 * d.W.Cvth) * d.S.sTilt d.P d.N1 d.k (d.j + 1) *
          (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0) *
          (d.W.CS / d.S.sigma (d.j - 1)) =
          2 * d.W.CW * (2 * d.W.Cvth) * ((d.W.CS * d.S.sTilt d.P d.N1 d.k (d.j + 1)) *
            ((∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then Readout.sigma d.pd kk.val else 0) /
              d.S.sigma (d.j - 1))) := by ring
      rw [e, mul_assoc (2 * d.W.CW * (2 * d.W.Cvth)) d.epsS]
      refine mul_le_mul_of_nonneg_left (mul_le_mul hx hq (div_nonneg hsum0 hσ.le) hεs.le) ?_
      positivity
    have hCSs : d.W.CS * d.S.sTilt d.P d.N1 d.k d.j ≤ d.epsS := CS_sTilt_le hst hj2 (Nat.le_succ _)
    have hpar : 2 * d.W.CW * (2 * d.W.Cvth) * ((1 + d.epsS) ^ 2 / (1 - d.epsS)) * d.W.CS *
        d.S.sTilt d.P d.N1 d.k d.j ≤
        2 * d.W.CW * (2 * d.W.Cvth) * ((1 + d.epsS) ^ 2 / (1 - d.epsS)) * d.epsS := by
      have : 0 ≤ 2 * d.W.CW * (2 * d.W.Cvth) * ((1 + d.epsS) ^ 2 / (1 - d.epsS)) := by positivity
      nlinarith
    have htot : chiRate d.cG d.pd d.j * (Readout.inputs d.pd d.j).horizon ≤
        2 * d.W.CW * (2 * d.W.Cvth) * d.epsS * (((1 + d.epsS) ^ 2 + 1) / (1 - d.epsS)) := by
      rw [chiRate_eq, add_mul]
      have := add_le_add (hρ.trans hpar) hold
      refine this.trans (le_of_eq ?_)
      ring
    have hfac : ((1 + d.epsS) ^ 2 + 1) / (1 - d.epsS) ≤ 13 / 2 := by cega
    have h26 : 26 * d.W.CW * d.W.Cvth ≤ d.L.kGrowthDrift := by
      have hp : 0 ≤ d.W.CW * d.W.Cvth := (mul_pos hCW (lt_trans one_pos hCv)).le
      have hc : 0 ≤ d.W.CS * d.W.Cvth - 1 := by
        have := one_le_mul_of_one_le_of_one_le hCS.le hCv.le; linarith
      have key : 0 ≤ d.W.CW * d.W.Cvth * (d.W.CS * d.W.Cvth - 1) := mul_nonneg hp hc
      have : 26 * d.W.CW * d.W.Cvth ≤ 64 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 := by linarith
      exact this.trans kGrowthDrift_dom
    calc chiRate d.cG d.pd d.j * (Readout.inputs d.pd d.j).horizon
        ≤ 2 * d.W.CW * (2 * d.W.Cvth) * d.epsS * (((1 + d.epsS) ^ 2 + 1) / (1 - d.epsS)) := htot
      _ ≤ 2 * d.W.CW * (2 * d.W.Cvth) * d.epsS * (13 / 2) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = 26 * d.W.CW * d.W.Cvth * d.epsS := by ring
      _ ≤ d.L.kGrowthDrift * d.epsS := mul_le_mul_of_nonneg_right h26 hεs.le

/-- `e^{chiRate · horizon} ≤ chiHiR`: the covector length of the new layer stays below the recovered
upper edge over the growth. -/
theorem b1_chi_hi_ofLetters {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (OmOldHiA_val : d.cG.box.OmOldHiA = 2 * d.W.CW) (OmOldLoA_val : d.cG.box.OmOldLoA = d.W.cW / 2)
    (vthOldHiA_val : d.cG.box.vthOldHiA = 2 * d.W.Cvth)
    (vthTopHiA_val : d.cG.box.vthTopHiA = 2 * d.W.Cvth)
    (vthTopLoA_val : d.cG.box.vthTopLoA = 0)
    (chiHiR_val : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS))
    (kGrowthDrift_dom : 64 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kGrowthDrift) :
    Real.exp (chiRate d.cG d.pd d.j * (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      d.cG.box.chiHiR := by
  rw [setup_inp_eq, chiHiR_val]
  obtain ⟨h0, h1⟩ := chiRate_horizon_le hst OmOldHiA_val OmOldLoA_val vthOldHiA_val vthTopHiA_val
    vthTopLoA_val kGrowthDrift_dom
  have hsmall : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have := hst.hsmall.blend_chi1
    nlinarith [hL.kBlendDrift_pos, hst.hεs]
  refine (Numerics.exp_le_one_add_two_mul h0 (by linarith)).trans ?_
  linarith

/-- `chiLoR ≤ e^{-chiRate · horizon}`: the covector length of the new layer stays above the
recovered lower edge over the growth. -/
theorem b1_chi_lo_ofLetters {d : LeafData} (hst : PreStanding d)
    (OmOldHiA_val : d.cG.box.OmOldHiA = 2 * d.W.CW) (OmOldLoA_val : d.cG.box.OmOldLoA = d.W.cW / 2)
    (vthOldHiA_val : d.cG.box.vthOldHiA = 2 * d.W.Cvth)
    (vthTopHiA_val : d.cG.box.vthTopHiA = 2 * d.W.Cvth)
    (vthTopLoA_val : d.cG.box.vthTopLoA = 0)
    (chiLoR_val : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS)
    (kGrowthDrift_dom : 64 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kGrowthDrift) :
    d.cG.box.chiLoR ≤
      Real.exp (-(chiRate d.cG d.pd d.j * (Readout.stageSetup d.pd d.j).inp.horizon)) := by
  rw [setup_inp_eq, chiLoR_val]
  obtain ⟨-, h1⟩ := chiRate_horizon_le hst OmOldHiA_val OmOldLoA_val vthOldHiA_val vthTopHiA_val
    vthTopLoA_val kGrowthDrift_dom
  have := Real.add_one_le_exp (-(chiRate d.cG d.pd d.j * (Readout.inputs d.pd d.j).horizon))
  linarith

/-- For `j ≥ 2`, `e^{rhoDriftHiA s_{j-1}} ≤ 1 + aPrevR`. -/
theorem b1_aratioPrev_hi_ofLetters {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hdom : d.L.Dominates d.W d.P) (hε : d.eps ≤ 1 / 4) (hj : 2 ≤ d.j)
    (rhoDriftHiA_val : d.cG.box.rhoDriftHiA = 2 * d.L.kRhoIncr)
    (aPrevR_val : d.cG.box.aPrevR = (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS) :
    Real.exp (d.cG.box.rhoDriftHiA * Readout.tiltS d.pd (d.j - 1)) ≤ 1 + d.cG.box.aPrevR := by
  have hεs := hst.hεs
  rw [rhoDriftHiA_val, aPrevR_val, GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt,
      show d.j - 1 + 1 = d.j by omega]
  have hsj := sTilt_pos_le_of_pre hst hj (Nat.le_succ _)
  have hCS : 1 < d.W.CS := hst.hW.CS_gt
  have hr0 : 0 ≤ d.L.kRhoIncr := by
    have h1 := hdom.kRhoIncr_dom
    have h2 : 0 ≤ d.L.kRhoRate * d.W.CT := by
      change 0 ≤ d.L.kRhoRate * (2 * d.W.CS); have := hL.kRhoRate_pos; positivity
    linarith
  have h4 : d.L.kRhoIncr * d.epsS ≤ 1 / 4 := (hst.hsmall.rhoIncr_eps).trans hε
  set x := 2 * d.L.kRhoIncr * d.S.sTilt d.P d.N1 d.k d.j with hx
  have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg (by positivity) hsj.1.le
  have hxle : x ≤ 2 * (d.L.kRhoIncr * d.epsS) := by rw [hx]; nlinarith
  have hx1 : x ≤ 1 := by linarith
  refine (Numerics.exp_le_one_add_two_mul hx0 hx1).trans ?_
  have := hL.kClock_pos
  nlinarith

/-- For `j ≥ 2`, `1 - aPrevR ≤ (1 - aTolLand) e^{rhoDriftLoA s_{j-1}}`. -/
theorem b1_aratioPrev_lo_ofLetters {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hdom : d.L.Dominates d.W d.P) (hε : d.eps ≤ 1 / 4) (hj : 2 ≤ d.j)
    (rhoDriftLoA_val : d.cG.box.rhoDriftLoA = -(2 * d.L.kRhoIncr))
    (aPrevR_val : d.cG.box.aPrevR = (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS)
    (aTolLand_nonneg : 0 ≤ d.C.aTolLand) (aTolLand_le : d.C.aTolLand ≤ d.L.kClock * d.epsS) :
    1 - d.cG.box.aPrevR ≤
      (1 - d.C.aTolLand) * Real.exp (d.cG.box.rhoDriftLoA * Readout.tiltS d.pd (d.j - 1)) := by
  rw [rhoDriftLoA_val, aPrevR_val, GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt,
      show d.j - 1 + 1 = d.j by omega]
  have hsj := sTilt_pos_le_of_pre hst hj (Nat.le_succ _)
  have hCS : 1 < d.W.CS := hst.hW.CS_gt
  have hr0 : 0 ≤ d.L.kRhoIncr := by
    have h1 := hdom.kRhoIncr_dom
    have h2 : 0 ≤ d.L.kRhoRate * d.W.CT := by
      change 0 ≤ d.L.kRhoRate * (2 * d.W.CS); have := hL.kRhoRate_pos; positivity
    linarith
  set x := 2 * d.L.kRhoIncr * d.S.sTilt d.P d.N1 d.k d.j with hx
  have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg (by positivity) hsj.1.le
  have hxle : x ≤ 2 * (d.L.kRhoIncr * d.epsS) := by rw [hx]; nlinarith
  have hexp : 1 - x ≤ Real.exp (-(2 * d.L.kRhoIncr) * d.S.sTilt d.P d.N1 d.k d.j) := by
    rw [neg_mul]
    have := Real.add_one_le_exp (-x); rw [hx] at this ⊢; linarith
  have h1a : 0 ≤ 1 - d.C.aTolLand := by
    have := hst.hsmall.clock_eps; linarith
  calc 1 - (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS ≤ (1 - d.C.aTolLand) * (1 - x) := by nlinarith
    _ ≤ (1 - d.C.aTolLand) * Real.exp (-(2 * d.L.kRhoIncr) * d.S.sTilt d.P d.N1 d.k d.j) :=
        mul_le_mul_of_nonneg_left hexp h1a

end Fields

/-- The frozen steering scale is `tiltAmpAlong` of the schedule at stage `j + 1`. -/
theorem frozen_varpi_eq {d : LeafData} (hst : PreStanding d) :
    (Frozen.ofStage d.cG.cap d.pd d.j).varpi = tiltAmpAlong d.P d.N1 d.k d.S.sigma (d.j + 1) := by
  have hj := hst.one_le
  change (Readout.inputs d.pd d.j).Lam * (Readout.inputs d.pd d.j).sAngle = _
  have hL : (Readout.inputs d.pd d.j).Lam = SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := by rfl
  have hs : (Readout.inputs d.pd d.j).sAngle = d.S.sTilt d.P d.N1 d.k (d.j + 1) :=
    GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d d.j
  rw [hL, hs, sTilt_eq_tiltAlong]
  unfold SkeletonReadout.Lam steerRate tiltAmpAlong tiltAmplitude tiltAlong
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Under the planting standing, the frozen steering scale is at most `εs`. -/
private theorem frozen_varpi_le {d : LeafData} (hst : PreStanding d) :
    (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤ d.epsS := by
  rw [frozen_varpi_eq hst]
  exact (((sched_all hst).2.1).1 (d.j + 1) (by have := hst.one_le; omega) le_rfl).2.2.2.1

/-- Under the planting standing, the frozen steering scale is nonnegative. -/
theorem frozen_varpi_nonneg {d : LeafData} (hst : PreStanding d) :
    0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).varpi := by
  have h := ((sched_all hst).2.1).1 (d.j + 1) (by have := hst.one_le; omega) le_rfl
  rw [frozen_varpi_eq hst, h.2.2.1]
  exact mul_nonneg (logGain_pos hst (d.j + 1) (by omega)).le h.1.le

/-- Under the planting standing, the frozen tilt of the new layer lies in `(0, εs]`. -/
private theorem frozen_s_last_le {d : LeafData} (hst : PreStanding d) :
    0 < (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ∧
      (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤ d.epsS := by
  rw [frozen_s_last_eq]
  exact sTilt_pos_le_of_pre hst (by have := hst.one_le; omega) le_rfl

/-- `Cphi ≥ 0` for a compatible design. -/
private theorem Cphi_nonneg {d : LeafData} (hst : PreStanding d) (hPW : d.P.Compatible d.W) :
    0 ≤ d.W.Cphi := by
  have h1 := hPW.Cphi_gt
  have h2 := hst.hP.cLam_pos
  have h3 := hst.hP.one_le_H2
  nlinarith

/-- With constants from the letters, every old tilt sum is at most `2 Cvth (1 + εs) εs`. -/
private theorem oldTiltSum_le_eps {d : LeafData} (hst : PreStanding d)
    (hcG : IsOfLetters d) (kk : Fin (d.j + 1)) :
    oldTiltSum d.cG d.pd d.j kk ≤ 2 * d.W.Cvth * ((1 + d.epsS) * d.epsS) := by
  have hεs := hst.hεs
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  have hv : 0 ≤ d.cG.box.vthOldHiA := by rw [vthOldHiA_eq hcG]; positivity
  by_cases hk : kk.val + 2 ≤ d.j
  · have h := oldTiltSum_le hst hv kk hk
    rw [vthOldHiA_eq hcG] at h
    have hs := (sTilt_pos_le_of_pre hst (m := kk.val + 2) (by omega) (by omega)).2
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by linarith)) ?_)
    positivity
  · have h0 : oldTiltSum d.cG d.pd d.j kk = 0 := by
      unfold oldTiltSum
      refine Finset.sum_eq_zero (fun l _ ↦ ite_eq_right (fun h ↦ ?_))
      have h1 := h.1; have h2 := h.2
      rw [Fin.lt_def] at h1
      simp only [Fin.le_def, prevIdx] at h2
      omega
    rw [h0]; positivity

/-- With constants from the letters, the assumed tilt band of the new layer stays below `π/2`. -/
theorem b1_top_tilt_lt_ofLetters {d : LeafData} (hst : PreStanding d)
    (hcG : IsOfLetters d) (hPW : d.P.Compatible d.W) :
    d.cG.box.phiTopA1 * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
        d.cG.box.phiTopA2 * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) < Real.pi / 2 := by
  have hCphi := Cphi_nonneg hst hPW
  rw [phiTopA1_eq hcG, phiTopA2_eq hcG]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  obtain ⟨_, hs⟩ := frozen_s_last_le hst
  have hw := frozen_varpi_le hst
  have hbc := hst.hsmall.blend_cos
  have hπ := Real.pi_gt_three
  have h1 : 2 * (d.W.Cphi + d.W.Cvth) * (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤
      2 * (d.W.Cphi + d.W.Cvth) * d.epsS := mul_le_mul_of_nonneg_left hw (by positivity)
  have h2 : 2 * d.W.Cvth * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤
      2 * d.W.Cvth * d.epsS := mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith

/-- With constants from the letters, the assumed previous tilt band plus every old tilt sum stays
below `π/2`. -/
theorem b1_tilt_lt_ofLetters {d : LeafData} (hst : PreStanding d)
    (hcG : IsOfLetters d) (hPW : d.P.Compatible d.W) :
    ∀ kk : Fin (d.j + 1), kk ≤ prevIdx d.j →
      d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
        oldTiltSum d.cG d.pd d.j kk < Real.pi / 2 := by
  intro kk _
  have hCphi := Cphi_nonneg hst hPW
  rw [phiPrevA_eq hcG]
  have hεs := hst.hεs
  have hεh := epsS_le_half hst
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  have hw := frozen_varpi_le hst
  have hbc := hst.hsmall.blend_cos
  have hπ := Real.pi_gt_three
  have hoT := oldTiltSum_le_eps hst hcG kk
  have h1 : 2 * (d.W.Cphi + d.W.Cvth) * (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤
      2 * (d.W.Cphi + d.W.Cvth) * d.epsS := mul_le_mul_of_nonneg_left hw (by positivity)
  have h3 : 2 * d.W.Cvth * ((1 + d.epsS) * d.epsS) ≤ 3 * d.W.Cvth * d.epsS := by
    have hεε : d.epsS * d.epsS ≤ 1 / 2 * d.epsS := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hεε hCv.le
    nlinarith [hh]
  nlinarith

/-- With constants from the letters, the assumed relative tilt band of the new layer stays within
`π/2`. -/
theorem b1_chart_top_ofLetters {d : LeafData} (hst : PreStanding d)
    (hcG : IsOfLetters d) (hPW : d.P.Compatible d.W) :
    ∀ kk : Fin (d.j + 1), kk.val < d.j - 1 →
      oldTiltSum d.cG d.pd d.j kk +
          d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤
        Real.pi / 2 := by
  intro kk _
  have hCphi := Cphi_nonneg hst hPW
  rw [vthTopHiA_eq hcG]
  have hεs := hst.hεs
  have hεh := epsS_le_half hst
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  obtain ⟨_, hs⟩ := frozen_s_last_le hst
  have hbc := hst.hsmall.blend_cos
  have hπ := Real.pi_gt_three
  have hoT := oldTiltSum_le_eps hst hcG kk
  have h2 : 2 * d.W.Cvth * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤
      2 * d.W.Cvth * d.epsS := mul_le_mul_of_nonneg_left hs (by positivity)
  have h3 : 2 * d.W.Cvth * ((1 + d.epsS) * d.epsS) ≤ 3 * d.W.Cvth * d.epsS := by
    have hεε : d.epsS * d.epsS ≤ 1 / 2 * d.epsS := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hεε hCv.le
    nlinarith [hh]
  nlinarith

/-- With constants from the letters, the vertical component of the new covector stays above `z2C`
through the cosine of its largest tilt. -/
theorem b1_top_z2_ofLetters {d : LeafData} (hst : PreStanding d)
    (hcG : IsOfLetters d) (hPW : d.P.Compatible d.W) :
    d.cG.box.z2C ≤ d.cG.box.chiLoA *
      Real.cos (d.cG.box.phiTopA1 * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
        d.cG.box.phiTopA2 * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) := by
  have hCphi := Cphi_nonneg hst hPW
  rw [z2C_eq hcG, chiLoA_eq hcG, phiTopA1_eq hcG, phiTopA2_eq hcG]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  obtain ⟨hs0, hs⟩ := frozen_s_last_le hst
  have hw := frozen_varpi_le hst
  have hw0 := frozen_varpi_nonneg hst
  have hbc := hst.hsmall.blend_cos
  have hπ := Real.pi_gt_three
  set x := 2 * (d.W.Cphi + d.W.Cvth) * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
    2 * d.W.Cvth * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h1 : 2 * (d.W.Cphi + d.W.Cvth) * (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤
      2 * (d.W.Cphi + d.W.Cvth) * d.epsS := mul_le_mul_of_nonneg_left hw (by positivity)
  have h2 : 2 * d.W.Cvth * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤
      2 * d.W.Cvth * d.epsS := mul_le_mul_of_nonneg_left hs (by positivity)
  have hx1 : x ≤ (2 * d.W.Cphi + 4 * d.W.Cvth) * d.epsS := by rw [hx]; nlinarith
  have hcos : Real.cos ((2 * d.W.Cphi + 4 * d.W.Cvth) * d.epsS) ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith) hx1
  exact (hst.hsmall.zeta2C_room_top_quarter).le.trans
    (mul_le_mul_of_nonneg_left hcos (by norm_num))

/-- With `v ≥ 0` and `f l` the tilt at `l + 1`, the sum of `v * f l` over the stages `k < l ≤ i`
is at most `v * ((1 + epsS) * sTilt (k + 2))`. -/
theorem sum_ite_tilt_le {d : LeafData} (hst : PreStanding d) {v : ℝ} (hv : 0 ≤ v) {f : ℕ → ℝ}
    (hf : ∀ l, f l = d.S.sTilt d.P d.N1 d.k (l + 1)) (k i : Fin (d.j + 1)) (hki : k < i) :
    (∑ l : Fin (d.j + 1), if k < l ∧ l ≤ i then v * f l.val else 0) ≤
      v * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2)) := by
  have hij : i.val ≤ d.j := Nat.lt_succ_iff.1 i.isLt
  have hsum : (∑ l : Fin (d.j + 1), if k < l ∧ l ≤ i then v * f l.val else 0) =
      v * ∑ m ∈ Finset.Ioc (k.val + 1) (i.val + 1), d.S.sTilt d.P d.N1 d.k m := by
    have e : Finset.Ioc (k.val + 1) (i.val + 1) = (Finset.Ioc k.val i.val).image (· + 1) := by
      norm_num
    rw [Finset.mul_sum, e, Finset.sum_image (fun a _ b _ h ↦ by simpa using h),
      ← sum_fin_ite_Ioc d.j k.val i.val hij (fun m ↦ v * d.S.sTilt d.P d.N1 d.k (m + 1))]
    refine Finset.sum_congr rfl (fun l _ ↦ ?_)
    simp only [Fin.lt_def, Fin.le_def, hf]
  rw [hsum]
  refine mul_le_mul_of_nonneg_left ?_ hv
  have hsplit : ∑ m ∈ Finset.Ioc (k.val + 1) (i.val + 1), d.S.sTilt d.P d.N1 d.k m =
      d.S.sTilt d.P d.N1 d.k (k.val + 2) +
        ∑ m ∈ Finset.Ioc (k.val + 2) (i.val + 1), d.S.sTilt d.P d.N1 d.k m := by
    have : Finset.Ioc (k.val + 1) (i.val + 1) =
        insert (k.val + 2) (Finset.Ioc (k.val + 2) (i.val + 1)) := by grind
    rw [this, Finset.sum_insert (by simp)]
  rw [hsplit]
  have h4 := sum_sTilt_le hst (j' := k.val + 2) (n := i.val + 1) (by omega) (by omega) (by omega)
  linarith

/-- Under the planting standing, the tilt sum between layers `k < i` is at most
`vthOldHiA (1 + εs) s_{k+2}`. -/
theorem tiltSumBetween_le {d : LeafData} (hst : PreStanding d) (hv : 0 ≤ d.cG.box.vthOldHiA)
    (k i : Fin (d.j + 1)) (hki : k < i) :
    tiltSumBetween d.cG d.pd d.j k i ≤
      d.cG.box.vthOldHiA * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2)) :=
  sum_ite_tilt_le hst hv (GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d) k i hki

/-- Under the planting standing, the `ρ` rate of layer `i` is at most
`omOldAbs vthOldHiA (1 + εs) Σ s_m σ_{m-1}`. -/
private theorem rhoRateAt_le_sum {d : LeafData} (hst : PreStanding d) (hv : 0 ≤ d.cG.box.vthOldHiA)
    (hom : 0 ≤ omOldAbs d.cG) (i : Fin (d.j + 1)) :
    rhoRateAt d.cG d.pd d.j i ≤ omOldAbs d.cG * d.cG.box.vthOldHiA * (1 + d.epsS) *
      ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) := by
  have hij : i.val ≤ d.j := Nat.lt_succ_iff.1 i.isLt
  set A := omOldAbs d.cG * d.cG.box.vthOldHiA * (1 + d.epsS) with hA
  have e : Finset.Icc 2 (i.val + 1) = (Finset.range i.val).image (· + 2) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
    · intro h; exact ⟨m - 2, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  have hR : A * ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) =
      ∑ kk : Fin (d.j + 1), if kk.val < i.val then
        (fun m ↦ A * (d.S.sTilt d.P d.N1 d.k (m + 2) * d.S.sigma (m + 2 - 1))) kk.val else 0 := by
    rw [Finset.mul_sum, e, Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
    exact (ReadoutDict.sum_fin_ite_lt_eq_sum_range (M := ℝ) (N := d.j + 1) (by omega)
      (fun m ↦ A * (d.S.sTilt d.P d.N1 d.k (m + 2) * d.S.sigma (m + 2 - 1)))).symm
  rw [hR]
  unfold rhoRateAt
  refine Finset.sum_le_sum fun kk _ ↦ ?_
  by_cases hk : kk.val < i.val
  · have hlt : kk < i := Fin.lt_def.2 hk
    rw [ite_eq_left hlt, ite_eq_left hk, one_mul, sigma_eq]
    change omOldAbs d.cG * d.S.sigma (kk.val + 1) * tiltSumBetween d.cG d.pd d.j kk i ≤
      A * (d.S.sTilt d.P d.N1 d.k (kk.val + 2) * d.S.sigma (kk.val + 2 - 1))
    rw [show kk.val + 2 - 1 = kk.val + 1 by omega, hA]
    have hσk : 0 ≤ d.S.sigma (kk.val + 1) :=
      zero_le_one.trans (one_le_sigma hst (q := kk.val + 1) (by omega))
    have := mul_le_mul_of_nonneg_left (tiltSumBetween_le hst hv kk i hlt)
      (mul_nonneg hom hσk)
    refine this.trans (le_of_eq ?_)
    ring
  · have hlt : ¬ kk < i := fun h ↦ hk (Fin.lt_def.1 h)
    rw [ite_eq_right hlt, ite_eq_right hk]

/-- The rho rate of a layer up to the previous one, times `(1 - εs) ^ 2`, is at most
`4 CW Cvth (1 + εs) ^ 2 εs σ (j - 1)` once the old slot ceilings take their letter values. -/
theorem rhoRateAt_mul_sq_le {d : LeafData} (hst : PreStanding d)
    (hom : omOldAbs d.cG = 2 * d.W.CW) (hv : d.cG.box.vthOldHiA = 2 * d.W.Cvth)
    (i : Fin (d.j + 1)) (hi : i ≤ prevIdx d.j) :
    rhoRateAt d.cG d.pd d.j i * (1 - d.epsS) ^ 2 ≤
      4 * d.W.CW * d.W.Cvth * (1 + d.epsS) ^ 2 * d.epsS * d.S.sigma (d.j - 1) := by
  have hεs := hst.hεs
  have hεh := epsS_le_half hst
  have hj := hst.one_le
  have hi' : i.val ≤ d.j - 1 := by have := Fin.le_def.1 hi; simpa [prevIdx] using this
  have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  have hσ : 0 < d.S.sigma (d.j - 1) := lt_of_lt_of_le one_pos (one_le_sigma hst (by omega))
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hrate := rhoRateAt_le_sum hst (by rw [hv]; positivity) (by rw [hom]; positivity) i
  rw [hom, hv] at hrate
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hempty : ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1)
        = 0 := by rw [hi0]; simp
    rw [hempty, mul_zero] at hrate
    have := mul_nonpos_of_nonpos_of_nonneg hrate (sq_nonneg (1 - d.epsS))
    have : 0 ≤ 4 * d.W.CW * d.W.Cvth * (1 + d.epsS) ^ 2 * d.epsS * d.S.sigma (d.j - 1) := by
      positivity
    linarith
  · have h10 := sum_sTilt_sigma_le hst (m := i.val + 1) (by omega) (by omega)
    have h9 := Gam_le_sTilt_sigma hst (m := i.val + 1) (by omega) (by omega)
    rw [show i.val + 1 - 1 = i.val by omega] at h9
    have hs := (sTilt_pos_le_of_pre hst (m := i.val + 1) (by omega) (by omega)).2
    have hσi0 : 0 ≤ d.S.sigma i.val := zero_le_one.trans (one_le_sigma hst (by omega))
    have hsumσ := sum_sigma_le hst (q := d.j - 1) (by omega)
    have hmem : d.S.sigma i.val ≤ ∑ p ∈ Finset.range (d.j - 1 + 1), d.S.sigma p :=
      Finset.single_le_sum (f := fun p ↦ d.S.sigma p) (fun p hp ↦ zero_le_one.trans
        (one_le_sigma hst (q := p) (by have := Finset.mem_range.1 hp; omega)))
        (Finset.mem_range.2 (by omega))
    have hσi : (1 - d.epsS) * d.S.sigma i.val ≤ d.S.sigma (d.j - 1) :=
      (mul_le_mul_of_nonneg_left hmem h1ε.le).trans hsumσ
    set A := 2 * d.W.CW * (2 * d.W.Cvth) * (1 + d.epsS) with hA
    have hA0 : 0 ≤ A := by rw [hA]; positivity
    set R := rhoRateAt d.cG d.pd d.j i
    set Sg := ∑ m ∈ Finset.Icc 2 (i.val + 1), d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1)
    have hSg2 : (1 - d.epsS) * Sg ≤ (1 + d.epsS) * (d.epsS * d.S.sigma i.val) := by
      refine h10.trans (mul_le_mul_of_nonneg_left (h9.trans ?_) (by linarith))
      exact mul_le_mul_of_nonneg_right hs hσi0
    have step1 : R * (1 - d.epsS) ≤ A * ((1 + d.epsS) * (d.epsS * d.S.sigma i.val)) :=
      calc R * (1 - d.epsS) ≤ (A * Sg) * (1 - d.epsS) := mul_le_mul_of_nonneg_right hrate h1ε.le
        _ = A * ((1 - d.epsS) * Sg) := by ring
        _ ≤ A * ((1 + d.epsS) * (d.epsS * d.S.sigma i.val)) := mul_le_mul_of_nonneg_left hSg2 hA0
    have step2 : R * (1 - d.epsS) ^ 2 ≤ A * (1 + d.epsS) * d.epsS * d.S.sigma (d.j - 1) :=
      calc R * (1 - d.epsS) ^ 2 = (R * (1 - d.epsS)) * (1 - d.epsS) := by ring
        _ ≤ (A * ((1 + d.epsS) * (d.epsS * d.S.sigma i.val))) * (1 - d.epsS) :=
          mul_le_mul_of_nonneg_right step1 h1ε.le
        _ = A * (1 + d.epsS) * d.epsS * ((1 - d.epsS) * d.S.sigma i.val) := by ring
        _ ≤ A * (1 + d.epsS) * d.epsS * d.S.sigma (d.j - 1) :=
          mul_le_mul_of_nonneg_left hσi (by positivity)
    refine step2.trans (le_of_eq ?_)
    rw [hA]; ring

/-- With constants from the letters, the `ρ` rate of an old layer times the horizon is at most
`36 CW Cvth CS εs`. -/
private theorem rhoRateAt_horizon_le {d : LeafData} (hst : PreStanding d)
    (hcG : IsOfLetters d) (i : Fin (d.j + 1)) (hi : i ≤ prevIdx d.j) :
    rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon ≤
      36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS := by
  have hεs := hst.hεs
  have hεh := epsS_le_half hst
  have hj := hst.one_le
  have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  have hCS : 0 < d.W.CS := lt_trans one_pos hst.hW.CS_gt
  have hσ : 0 < d.S.sigma (d.j - 1) := lt_of_lt_of_le one_pos (one_le_sigma hst (by omega))
  have h := rhoRateAt_mul_sq_le hst (omOldAbs_eq hst.hW hcG) (vthOldHiA_eq hcG) i hi
  rw [setup_inp_eq, inputs_horizon_eq hst]
  have h1ε2 : 0 < (1 - d.epsS) ^ 2 := pow_pos (by linarith) 2
  have hslack : (1 + d.epsS) ^ 2 ≤ 9 * (1 - d.epsS) ^ 2 := by nlinarith
  have step3 : rhoRateAt d.cG d.pd d.j i ≤
      36 * d.W.CW * d.W.Cvth * d.epsS * d.S.sigma (d.j - 1) := by
    refine ((le_div_iff₀ h1ε2).2 h).trans ?_
    rw [div_le_iff₀ h1ε2]
    have h0 : 0 ≤ 4 * d.W.CW * d.W.Cvth * d.epsS * d.S.sigma (d.j - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hslack h0]
  calc rhoRateAt d.cG d.pd d.j i * (d.W.CS / d.S.sigma (d.j - 1))
      ≤ (36 * d.W.CW * d.W.Cvth * d.epsS * d.S.sigma (d.j - 1)) *
          (d.W.CS / d.S.sigma (d.j - 1)) :=
        mul_le_mul_of_nonneg_right step3 (by positivity)
    _ = 36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS := by field_simp

/-- With constants from the letters, every old covector length stays above `lenLoC` over the
growth. -/
theorem b1_zeta_lo_ofLetters {d : LeafData} (hst : PreStanding d) (hcG : IsOfLetters d) :
    ∀ i : Fin (d.j + 1), i ≤ prevIdx d.j →
      d.cG.box.lenLoC ≤ d.C.lenLo * Real.exp (-(rhoRateAt d.cG d.pd d.j i *
        (Readout.stageSetup d.pd d.j).inp.horizon)) := by
  intro i hi
  have hlen0 : 0 < d.C.lenLo := hst.hcG.b1_lenLo_pos
  rw [lenLoC_eq hcG]
  rw [hst.hCdef] at hlen0 ⊢
  change (1 / 2 : ℝ) ≤ (1 - d.L.kZetaLen * d.epsS) * _
  refine (hst.hsmall.rbc_len_old_lo).trans (mul_le_mul_of_nonneg_left ?_ hlen0.le)
  exact Real.exp_le_exp.2 (neg_le_neg (rhoRateAt_horizon_le hst hcG i hi))

/-- With constants from the letters, every old covector length stays below `lenHiC` over the
growth. -/
theorem b1_zeta_hi_ofLetters {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hcG : IsOfLetters d) :
    ∀ i : Fin (d.j + 1), i ≤ prevIdx d.j →
      d.C.lenHi * Real.exp (rhoRateAt d.cG d.pd d.j i *
        (Readout.stageSetup d.pd d.j).inp.horizon) ≤ d.cG.box.lenHiC := by
  intro i hi
  have hεs := hst.hεs
  have hk0 : 0 ≤ d.L.kZetaLen * d.epsS := (mul_pos hL.kZetaLen_pos hεs).le
  rw [lenHiC_eq hcG, hst.hCdef]
  change (3 / 2 + d.L.kZetaLen * d.epsS) * _ ≤ (2 : ℝ)
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hst.hsmall.rbc_len_old_hi
  exact Real.exp_le_exp.2 (rhoRateAt_horizon_le hst hcG i hi)

/-- With constants from the letters, every old covector keeps its vertical component above `z2C`
over the growth. -/
theorem b1_zeta_z2_ofLetters {d : LeafData} (hst : PreStanding d)
    (hcG : IsOfLetters d) (hPW : d.P.Compatible d.W) :
    ∀ i : Fin (d.j + 1), i ≤ prevIdx d.j →
      d.cG.box.z2C ≤ d.C.lenLo * Real.exp (-(rhoRateAt d.cG d.pd d.j i *
        (Readout.stageSetup d.pd d.j).inp.horizon)) *
        Real.cos (d.cG.box.phiPrevA * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
          oldTiltSum d.cG d.pd d.j i) := by
  intro i hi
  have hεs := hst.hεs
  have hεh := epsS_le_half hst
  have hCphi := Cphi_nonneg hst hPW
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  have hbc := hst.hsmall.blend_cos
  have hπ := Real.pi_gt_three
  have hlen0 : 0 < d.C.lenLo := hst.hcG.b1_lenLo_pos
  have hw := frozen_varpi_le hst
  have hw0 := frozen_varpi_nonneg hst
  have hoT := oldTiltSum_le_eps hst hcG i
  have hoT0 : 0 ≤ oldTiltSum d.cG d.pd d.j i :=
    oldTiltSum_nonneg d.cG d.pd d.j i (by rw [vthOldHiA_eq hcG]; positivity)
      (fun l hl ↦ by
        rw [GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt]
        rcases Nat.lt_or_ge (l.val + 1) 2 with h | h
        · rw [show l.val + 1 = 1 by omega]
          change 0 < stageTilt d.P 1 _ _ _; simp [stageTilt, hst.hP.sStar_pos]
        · exact (sTilt_pos_le_of_pre hst h (by omega)).1)
  rw [z2C_eq hcG, phiPrevA_eq hcG]
  rw [hst.hCdef] at hlen0 ⊢
  set x := 2 * (d.W.Cphi + d.W.Cvth) * (Frozen.ofStage d.cG.cap d.pd d.j).varpi +
    oldTiltSum d.cG d.pd d.j i with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h1 : 2 * (d.W.Cphi + d.W.Cvth) * (Frozen.ofStage d.cG.cap d.pd d.j).varpi ≤
      2 * (d.W.Cphi + d.W.Cvth) * d.epsS := mul_le_mul_of_nonneg_left hw (by positivity)
  have h3 : 2 * d.W.Cvth * ((1 + d.epsS) * d.epsS) ≤ 3 * d.W.Cvth * d.epsS := by nlinarith
  have hx1 : x ≤ (2 * d.W.Cphi + 5 * d.W.Cvth) * d.epsS := by rw [hx]; nlinarith
  have hB : (2 * d.W.Cphi + 5 * d.W.Cvth) * d.epsS ≤ Real.pi := by nlinarith
  have hcos : Real.cos ((2 * d.W.Cphi + 5 * d.W.Cvth) * d.epsS) ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx0 hB hx1
  have hcos0 : 0 ≤ Real.cos ((2 * d.W.Cphi + 5 * d.W.Cvth) * d.epsS) := by
    refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) ?_
    nlinarith
  have hexp : Real.exp (-(36 * d.W.CW * d.W.Cvth * d.W.CS * d.epsS)) ≤
      Real.exp (-(rhoRateAt d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon)) :=
    Real.exp_le_exp.2 (neg_le_neg (rhoRateAt_horizon_le hst hcG i hi))
  change (1 / 4 : ℝ) ≤ (1 - d.L.kZetaLen * d.epsS) * _ * Real.cos x
  refine (hst.hsmall.zeta2C_room_quarter).le.trans (mul_le_mul ?_ hcos hcos0 ?_)
  · exact mul_le_mul_of_nonneg_left hexp hlen0.le
  · exact mul_nonneg hlen0.le (Real.exp_pos _).le

/-- Under the planting standing, `(1 - εs) Σ_{1 ≤ i < j} σ_i ≤ σ_{j-1}`. -/
private theorem sum_sigma_Ico_le {d : LeafData} (hst : PreStanding d) :
    (1 - d.epsS) * ∑ i ∈ Finset.Ico 1 d.j, d.S.sigma i ≤ d.S.sigma (d.j - 1) := by
  have hj := hst.one_le
  have h1ε : 0 ≤ 1 - d.epsS := by linarith [epsS_le_half hst]
  have hsub : Finset.Ico 1 d.j ⊆ Finset.range (d.j - 1 + 1) := by grind
  have hle : ∑ i ∈ Finset.Ico 1 d.j, d.S.sigma i ≤ ∑ p ∈ Finset.range (d.j - 1 + 1), d.S.sigma p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ ↦ zero_le_one.trans
      (one_le_sigma hst (q := p) (by have := Finset.mem_range.1 hp; omega)))
  exact (mul_le_mul_of_nonneg_left hle h1ε).trans (sum_sigma_le hst (q := d.j - 1) (by omega))

/-- Reindexing `Σ_{1 ≤ i < j} s_{i+1} σ_i = Σ_{2 ≤ m ≤ j} s_m σ_{m-1}`. -/
private theorem sum_sTilt_sigma_Ico_eq (d : LeafData) :
    ∑ i ∈ Finset.Ico 1 d.j, d.S.sTilt d.P d.N1 d.k (i + 1) * d.S.sigma i =
      ∑ m ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) := by
  have e : Finset.Icc 2 d.j = (Finset.Ico 1 d.j).image (· + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]; constructor
    · intro h; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [e, Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Nat.add_sub_cancel]

/-- With constants from the letters and `88 CW Cvth² CS ≤ kGrowthDrift`, the drift of the relative
tilt of the new layer over the growth is at most `(1 - vthTopLoR) s`. -/
theorem b1_vthTop_drift_ofLetters {d : LeafData} (hst : PreStanding d) (hcG : IsOfLetters d)
    (kGrowthDrift_dom : 88 * d.W.CW * d.W.Cvth ^ 2 * d.W.CS ≤ d.L.kGrowthDrift) :
    ((Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin) *
      (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk *
          (2 * oldTiltSum d.cG d.pd d.j kk +
            d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j)) *
          (d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
        else 0) ≤
      (1 - d.cG.box.vthTopLoR) * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := by
  have hεs := hst.hεs
  have hεh := epsS_le_half hst
  have hj := hst.one_le
  have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 0 < d.W.Cvth := lt_trans one_pos hst.hW.Cvth_gt
  have hCS : 0 < d.W.CS := lt_trans one_pos hst.hW.CS_gt
  have hσ : 0 < d.S.sigma (d.j - 1) := lt_of_lt_of_le one_pos (one_le_sigma hst (by omega))
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hv : 0 ≤ d.cG.box.vthOldHiA := by rw [vthOldHiA_eq hcG]; positivity
  rw [thor_sub_tin, inputs_horizon_eq hst, vthTopLoR_eq hcG, frozen_s_last_eq]
  simp only [OmOldHiA_eq hcG, vthTopHiA_eq hcG, frozen_sig_eq]
  set s' := d.S.sTilt d.P d.N1 d.k (d.j + 1)
  obtain ⟨hs'0, hs'ε⟩ : 0 < s' ∧ s' ≤ d.epsS :=
    sTilt_pos_le_of_pre hst (m := d.j + 1) (by omega) le_rfl
  set f : ℕ → ℝ := fun i ↦ 8 * d.W.CW * d.W.Cvth ^ 2 * s' *
    (2 * (1 + d.epsS) * (d.S.sTilt d.P d.N1 d.k (i + 1) * d.S.sigma i) + s' * d.S.sigma i) with hf
  have hterm : ∀ kk ∈ (Finset.univ : Finset (Fin (d.j + 1))),
      (if kk.val < d.j - 1 then
        2 * d.W.CW * d.S.sigma (kk.val + 1) *
          (2 * oldTiltSum d.cG d.pd d.j kk + 2 * d.W.Cvth * s') * (2 * d.W.Cvth * s')
        else 0) ≤ (if kk.val + 1 < d.j then f (kk.val + 1) else 0) := by
    intro kk _
    by_cases hk : kk.val < d.j - 1
    · rw [ite_eq_left hk, ite_eq_left (by omega), hf]
      have hoT := oldTiltSum_le hst hv kk (by omega)
      rw [vthOldHiA_eq hcG] at hoT
      have hσk : 0 ≤ d.S.sigma (kk.val + 1) := zero_le_one.trans (one_le_sigma hst (by omega))
      have hoT' : 2 * oldTiltSum d.cG d.pd d.j kk + 2 * d.W.Cvth * s' ≤
          2 * (2 * d.W.Cvth * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (kk.val + 2))) +
            2 * d.W.Cvth * s' := by linarith
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hoT' (show 0 ≤ 2 * d.W.Cvth * s' by positivity))
        (show 0 ≤ 2 * d.W.CW * d.S.sigma (kk.val + 1) by positivity)
      dsimp only
      rw [show kk.val + 1 + 1 = kk.val + 2 by ring]
      calc 2 * d.W.CW * d.S.sigma (kk.val + 1) *
            (2 * oldTiltSum d.cG d.pd d.j kk + 2 * d.W.Cvth * s') * (2 * d.W.Cvth * s')
          = 2 * d.W.CW * d.S.sigma (kk.val + 1) *
            ((2 * oldTiltSum d.cG d.pd d.j kk + 2 * d.W.Cvth * s') * (2 * d.W.Cvth * s')) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · rw [ite_eq_right hk, ite_eq_right (by omega)]
  have hsum := Finset.sum_le_sum hterm
  rw [ReadoutDict.sum_fin_ite_succ_lt_eq_sum_Ico (N := d.j + 1) (jn := d.j) (by omega) f] at hsum
  have hf_sum : ∑ i ∈ Finset.Ico 1 d.j, f i = 8 * d.W.CW * d.W.Cvth ^ 2 * s' *
      (2 * (1 + d.epsS) * ∑ m ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) +
        s' * ∑ i ∈ Finset.Ico 1 d.j, d.S.sigma i) := by
    rw [hf, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_sTilt_sigma_Ico_eq]
  rw [hf_sum] at hsum
  have hUs := sum_sigma_Ico_le hst
  have hT : (1 - d.epsS) * ∑ m ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) ≤
      (1 + d.epsS) * (d.epsS * d.S.sigma (d.j - 1)) := by
    rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
    · have : ∑ m ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) = 0 := by cas
      rw [this, mul_zero]; positivity
    · have h10 := sum_sTilt_sigma_le hst (m := d.j) hj (Nat.le_succ _)
      have h9 := Gam_le_sTilt_sigma hst (m := d.j) hj2 (Nat.le_succ _)
      have hsj := (sTilt_pos_le_of_pre hst (m := d.j) hj2 (Nat.le_succ _)).2
      refine h10.trans (mul_le_mul_of_nonneg_left (h9.trans ?_) (by linarith))
      exact mul_le_mul_of_nonneg_right hsj hσ.le
  have hS0 : 0 ≤ ∑ m ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1) :=
    Finset.sum_nonneg (fun m hm ↦ by
      have hm' := Finset.mem_Icc.1 hm
      exact mul_nonneg (sTilt_pos_le_of_pre hst hm'.1 (by omega)).1.le
        (zero_le_one.trans (one_le_sigma hst (by omega))))
  have hUs0 : 0 ≤ ∑ i ∈ Finset.Ico 1 d.j, d.S.sigma i :=
    Finset.sum_nonneg (fun p hp ↦ zero_le_one.trans
      (one_le_sigma hst (q := p) (by have := Finset.mem_Ico.1 hp; omega)))
  set T := ∑ m ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k m * d.S.sigma (m - 1)
  set U := ∑ i ∈ Finset.Ico 1 d.j, d.S.sigma i
  have hbr : (1 - d.epsS) * (2 * (1 + d.epsS) * T + s' * U) ≤
      (2 * (1 + d.epsS) ^ 2 + 1) * (d.epsS * d.S.sigma (d.j - 1)) := by
    have a1 : (1 - d.epsS) * (2 * (1 + d.epsS) * T) ≤
        2 * (1 + d.epsS) ^ 2 * (d.epsS * d.S.sigma (d.j - 1)) := by nlinarith
    have a2 : (1 - d.epsS) * (s' * U) ≤ d.epsS * d.S.sigma (d.j - 1) := by
      have := mul_le_mul hs'ε hUs (mul_nonneg h1ε.le hUs0) hεs.le
      nlinarith [this]
    nlinarith [a1, a2]
  have hslack : 2 * (1 + d.epsS) ^ 2 + 1 ≤ 11 * (1 - d.epsS) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hεh) (show 0 ≤ d.epsS + 8 by linarith)]
  have hL : d.W.CS / d.S.sigma (d.j - 1) *
      (8 * d.W.CW * d.W.Cvth ^ 2 * s' * (2 * (1 + d.epsS) * T + s' * U)) ≤
      88 * d.W.CW * d.W.Cvth ^ 2 * d.W.CS * d.epsS * s' := by
    have hεσ : 0 ≤ d.epsS * d.S.sigma (d.j - 1) := by positivity
    have hsl := mul_le_mul_of_nonneg_right hslack hεσ
    have h2 : (1 - d.epsS) * (2 * (1 + d.epsS) * T + s' * U) ≤
        (1 - d.epsS) * (11 * (d.epsS * d.S.sigma (d.j - 1))) :=
      (hbr.trans hsl).trans_eq (by ring)
    have hbr' : 2 * (1 + d.epsS) * T + s' * U ≤ 11 * (d.epsS * d.S.sigma (d.j - 1)) :=
      le_of_mul_le_mul_left h2 h1ε
    calc d.W.CS / d.S.sigma (d.j - 1) *
          (8 * d.W.CW * d.W.Cvth ^ 2 * s' * (2 * (1 + d.epsS) * T + s' * U))
        ≤ d.W.CS / d.S.sigma (d.j - 1) *
          (8 * d.W.CW * d.W.Cvth ^ 2 * s' * (11 * (d.epsS * d.S.sigma (d.j - 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr' (by positivity))
            (by positivity)
      _ = 88 * d.W.CW * d.W.Cvth ^ 2 * d.W.CS * d.epsS * s' := by field_simp; norm_num
  have hfin : d.W.CS / d.S.sigma (d.j - 1) *
      (∑ kk : Fin (d.j + 1), if kk.val < d.j - 1 then
        2 * d.W.CW * d.S.sigma (kk.val + 1) *
          (2 * oldTiltSum d.cG d.pd d.j kk + 2 * d.W.Cvth * s') * (2 * d.W.Cvth * s')
        else 0) ≤ 88 * d.W.CW * d.W.Cvth ^ 2 * d.W.CS * d.epsS * s' :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hL
  refine hfin.trans ?_
  have : 88 * d.W.CW * d.W.Cvth ^ 2 * d.W.CS * d.epsS * s' ≤ d.L.kGrowthDrift * d.epsS * s' :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kGrowthDrift_dom hεs.le) hs'0.le
  linarith

section Blend

open BoxesGeneric BlendRates BlendCaps

/-- The tilt scale of protocol stage `i` is the readout tilt of stage `i + 1`. -/
theorem tiltScaleAt_eq (d : LeafData) (i : ℕ) :
    tiltScaleAt d.pd i = d.S.sTilt d.P d.N1 d.k (i + 1) :=
      GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d i

/-- With the blend old vorticity edges `2 CW` and `cW / 2`, `omOldAbsB = 2 CW`. -/
theorem omOldAbsB_eq {d : LeafData} (hW : d.W.Valid)
    (omOldHiA_val : d.cB.carried.omOldHiA = 2 * d.W.CW)
    (omOldLoA_val : d.cB.carried.omOldLoA = d.W.cW / 2) : omOldAbsB d.cB = 2 * d.W.CW := by
  unfold omOldAbsB; rw [omOldLoA_val, omOldHiA_val]
  have h1 := hW.cW_pos; have h2 := hW.cW_lt; have h3 := hW.CW_gt; have h4 := hW.vbar_gt
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  exact max_eq_right (by linarith)

end Blend

section BlendVth

open BoxesGeneric BlendRates BlendCaps

/-- Under the planting standing, the blend old tilt sum from layer `kk` is at most
`vthOldHiA (1 + εs) s_{kk+2}`. -/
theorem oldTiltSumB_le {d : LeafData} (hst : PreStanding d) (hv : 0 ≤ d.cB.carried.vthOldHiA)
    (kk : Fin (d.j + 1)) (hk : kk.val + 2 ≤ d.j) :
    BlendRates.oldTiltSumB d.cB d.pd d.j kk ≤
      d.cB.carried.vthOldHiA * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (kk.val + 2)) :=
  sum_ite_tiltS_le hst hv kk hk

/-- Under the planting standing, the old-layer part of the blend relative tilt rate is bounded by a
constant times the sum of the old clock sizes. -/
theorem vthTop_oldSum_le {d : LeafData} (hst : PreStanding d) {C : ℝ}
    (vthOldHiA_val : d.cB.carried.vthOldHiA = 2 * d.W.Cvth) (hom : 0 ≤ omOldAbsB d.cB) :
    (∑ kk : Fin (d.j + 1), if kk < BoxesGeneric.prevIdx d.j then
        omOldAbsB d.cB * sigAt d.pd kk.val * (2 * BlendRates.oldTiltSumB d.cB d.pd d.j kk + C)
        else 0) ≤
      omOldAbsB d.cB * (4 * d.W.Cvth * (1 + d.epsS) *
        (∑ i ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1)) +
        C * ∑ kk : Fin (d.j + 1),
          if kk < BoxesGrowth.prevIdx d.j then Readout.sigma d.pd kk.val else 0) := by
  have hCv := hst.hW.Cvth_gt
  have hv : 0 ≤ d.cB.carried.vthOldHiA := by rw [vthOldHiA_val]; linarith
  have e : Finset.Icc 2 d.j = (Finset.range (d.j - 1)).image (· + 2) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
    · intro h; exact ⟨m - 2, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  have hR : omOldAbsB d.cB * (4 * d.W.Cvth * (1 + d.epsS) *
        (∑ i ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1)) +
        C * ∑ kk : Fin (d.j + 1),
          if kk < BoxesGrowth.prevIdx d.j then Readout.sigma d.pd kk.val else 0) =
      ∑ kk : Fin (d.j + 1), (omOldAbsB d.cB * (4 * d.W.Cvth * (1 + d.epsS) *
        (if kk.val < d.j - 1 then
          (fun m ↦ d.S.sTilt d.P d.N1 d.k (m + 2) * d.S.sigma (m + 2 - 1)) kk.val else 0) +
        C * (if kk < BoxesGrowth.prevIdx d.j then Readout.sigma d.pd kk.val else 0))) := by
    rw [e, Finset.sum_image (fun a _ b _ h ↦ by simpa using h),
      ← ReadoutDict.sum_fin_ite_lt_eq_sum_range (N := d.j + 1) (n := d.j - 1) (by omega)
        (fun m ↦ d.S.sTilt d.P d.N1 d.k (m + 2) * d.S.sigma (m + 2 - 1)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [hR]
  refine Finset.sum_le_sum fun kk _ ↦ ?_
  by_cases hk : kk.val + 2 ≤ d.j
  · have hlt : kk < BoxesGeneric.prevIdx d.j := by simp [Fin.lt_def, BoxesGeneric.prevIdx]; omega
    have hlt' : kk < BoxesGrowth.prevIdx d.j := by simp [Fin.lt_def, BoxesGrowth.prevIdx]; omega
    rw [ite_eq_left hlt, ite_eq_left (by omega), ite_eq_left hlt',
        Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, sigma_eq]
    have hσ : 0 ≤ d.S.sigma (kk.val + 1) :=
      zero_le_one.trans (one_le_sigma hst (q := kk.val + 1) (by omega))
    have hT := oldTiltSumB_le hst hv kk hk
    rw [vthOldHiA_val] at hT
    change omOldAbsB d.cB * d.S.sigma (kk.val + 1) *
        (2 * BlendRates.oldTiltSumB d.cB d.pd d.j kk + C) ≤
      omOldAbsB d.cB * (4 * d.W.Cvth * (1 + d.epsS) *
        (d.S.sTilt d.P d.N1 d.k (kk.val + 2) * d.S.sigma (kk.val + 2 - 1)) +
        C * d.S.sigma (kk.val + 1))
    rw [show kk.val + 2 - 1 = kk.val + 1 by omega]
    have h1 := mul_le_mul_of_nonneg_left hT hσ
    have h2 : d.S.sigma (kk.val + 1) * (2 * BlendRates.oldTiltSumB d.cB d.pd d.j kk + C) ≤
        4 * d.W.Cvth * (1 + d.epsS) *
          (d.S.sTilt d.P d.N1 d.k (kk.val + 2) * d.S.sigma (kk.val + 1)) +
          C * d.S.sigma (kk.val + 1) := by nlinarith
    have := mul_le_mul_of_nonneg_left h2 hom
    nlinarith [this]
  · have hn : ¬ kk < BoxesGeneric.prevIdx d.j := by simp [Fin.lt_def, BoxesGeneric.prevIdx]; omega
    have hn' : ¬ kk < BoxesGrowth.prevIdx d.j := by simp [Fin.lt_def, BoxesGrowth.prevIdx]; omega
    rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_right hn']; simp

end BlendVth

section BlendOfLetters

open BoxesGeneric

/-- The blend box constants of the leaf data are those chosen from the letters. -/
@[expose] def IsBlendOfLetters (d : LeafData) : Prop :=
  d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS

/-- With blend constants from the letters, the carried constants are those chosen from the
letters. -/
private theorem carried_eqB {d : LeafData} (h : IsBlendOfLetters d) :
    d.cB.carried = CarriedConsts.ofLetters d.W d.L d.eps d.epsS := by
  unfold IsBlendOfLetters at h; rw [h]; rfl

/-- With blend constants from the letters, `omOldHiA = 2 CW`. -/
theorem omOldHiA_eqB {d : LeafData} (h : IsBlendOfLetters d) :
    d.cB.carried.omOldHiA = 2 * d.W.CW := by
  rw [carried_eqB h]; rfl
/-- With blend constants from the letters, `omOldLoA = cW / 2`. -/
theorem omOldLoA_eqB {d : LeafData} (h : IsBlendOfLetters d) :
    d.cB.carried.omOldLoA = d.W.cW / 2 := by
  rw [carried_eqB h]; rfl
/-- With blend constants from the letters, `vthOldHiA = 2 Cvth`. -/
theorem vthOldHiA_eqB {d : LeafData} (h : IsBlendOfLetters d) :
    d.cB.carried.vthOldHiA = 2 * d.W.Cvth := by
  rw [carried_eqB h]; rfl

end BlendOfLetters

section BlendAPrev

open BoxesGeneric BlendRates BlendCaps

/-- Under the planting standing, `σ_{j-1} ≤ εs σ_j`. -/
theorem sigma_pred_le {d : LeafData} (hst : PreStanding d) :
    d.S.sigma (d.j - 1) ≤ d.epsS * d.S.sigma d.j := by
  have h := ((sched_all hst).1).1 d.j hst.one_le le_rfl
  exact h.2

end BlendAPrev

section TableFields

/-- Under the planting standing and `Dominates`, `64 CS CW Cvth² ≤ kGrowthDrift`. -/
theorem kGrowthDrift_dom64_of {d : LeafData} (hst : PreStanding d) (hdom : d.L.Dominates d.W d.P) :
    64 * d.W.CS * d.W.CW * d.W.Cvth ^ 2 ≤ d.L.kGrowthDrift := by
  have h := hdom.kGrowthDrift_dom
  have hCW : 0 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv := hst.hW.Cvth_gt; have hCS := hst.hW.CS_gt
  have : 0 ≤ d.W.CW * d.W.Cvth ^ 2 * d.W.CS := by positivity
  nlinarith

end TableFields

end GrowthFactsBRatesOfLetters
end StageAux
end Skeleton
end AffineCore
