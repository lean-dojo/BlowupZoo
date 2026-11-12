/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.TheoremR.Rates.CovectorRates
import EulerBlowup.SolutionConstruction.FanRing.ErrVBase.ConjFactor
import EulerBlowup.StageStep.TheoremH.StateNext.Child

import EulerBlowup.Geometry.Objects
import EulerBlowup.TowerData.State
import EulerBlowup.SolutionConstruction.ForceSum
public import EulerBlowup.SolutionConstruction.FanRing.Induction
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.BackgroundRows
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit
import CAS.CEGA
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows
import EulerBlowup.SolutionConstruction.LayerRows.NodeVel.Constants
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.ContDiff.WithLp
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
# Power bounds and the rows of the steering field

Power bounds on `sigmaFlat`, `psi0`, the node envelope and the gauge (`sigmaFlat_le_pow`,
`psi0_succ_le_max_ring`, `envU_gaugeL_le_rpow_ring`), and the motion of the relative node position
on each stage, with bounds on open stages extended to every time. The entries of the steering field
`steerG` are at most `10⁻¹²` and have weighted bounds (`steerG_rows_ring`), from the derivative of
the unit steering velocity and the weighted rows of the relative node position.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- `σ_flat m ≤ Cσ N_m^β` for every layer. -/
theorem sigmaFlat_le_pow (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    ∃ Cσ : ℝ, 1 ≤ Cσ ∧ ∀ m, 1 ≤ m → T.pl.sigmaFlat m ≤ Cσ * T.pl.N m ^ (T.pl.P m).β := by
  refine ⟨8, by norm_num, fun m hm ↦ ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by
    change (if m = 0 then T.pl.base.N0 else (T.pl.P m).N) = _; rw [ite_eq_right hm0]
  have hSR : T.StateRed Cg (m + 1) := (hT.state (m + 1) (by omega)).1
  have htm1 : T.pl.t m < T.pl.t (m + 1) :=
    hSR.t_mono (show m ≤ m + 1 by omega) (show m + 1 ≤ m + 1 from le_rfl) (by omega)
  have htIn : T.pl.tIn m ≤ T.pl.t m :=
    (hSR.t_mono (show m - 1 ≤ m + 1 by omega) (show m ≤ m + 1 by omega) (by omega)).le
  have hβ : 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80 := by
    obtain ⟨h1, h2, -⟩ := hSR.beta_dyadic m m hm le_rfl (by omega); exact ⟨h1, h2⟩
  have hI : T.pl.t m ∈ T.pl.I m := ⟨le_rfl, htm1.le⟩
  have hsz : T.StageSizesAtRing K hK χ₀ hχ Cr m (T.pl.t m) := hT.child m hm
  obtain ⟨-, -, hpde, -, -⟩ := hT.older m hm (T.pl.t m) hI m hm le_rfl
  have h0 := Tower.sigmaFlat_le_of_sizes K hK χ₀ hχ T Cr m (T.pl.t m) hm htIn le_rfl hsz hpde
  obtain ⟨R₁, -, -, Kc, hRH, -⟩ := hpde
  have hNe : Real.exp 1 ≤ (T.pl.P m).N := hRH.gauge.N_ge
  have hN1 : 1 ≤ (T.pl.P m).N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlog1 : 1 ≤ Real.log (T.pl.P m).N := hRH.gauge.one_le_log_N
  have hthr : SolutionConstruction.NthrReg Pr Cg (T.pl.P m).β ≤ (T.pl.P m).N := by
    rw [← hNm]; exact (hΘ.nreg _ hβ.1).trans (hT.thresholds m hm)
  have hreg := (SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P m).β (T.pl.P m).N hβ.1 hthr).2
  have hgauge : T.gaugeL Cr m ≤ T.pl.N m ^ ((T.pl.P m).β / 2) := by
    change Real.log (T.pl.P m).N ^ Cr (T.pl.P m).β ≤ _
    rw [hNm]
    calc Real.log (T.pl.P m).N ^ Cr (T.pl.P m).β ≤ Real.log (T.pl.P m).N ^ Cg (T.pl.P m).β :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (hΘ.crle _ hβ.1 hβ.2)
      _ ≤ (T.pl.P m).N ^ ((T.pl.P m).β / 4) := hreg
      _ ≤ (T.pl.P m).N ^ ((T.pl.P m).β / 2) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.1])
  have hNpos : 0 < T.pl.N m := by rw [hNm]; linarith
  have hG0 : 0 ≤ T.gaugeL Cr m := by
    change 0 ≤ Real.log (T.pl.P m).N ^ Cr (T.pl.P m).β; exact Real.rpow_nonneg (by linarith) _
  have hprod0 : 0 ≤ T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m :=
    mul_nonneg (Real.rpow_nonneg hNpos.le _) hG0
  have hσ4 : T.pl.sigmaFlat m ≤ 8 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m) := by linarith
  calc T.pl.sigmaFlat m ≤ 8 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m) := hσ4
    _ ≤ 8 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.pl.N m ^ ((T.pl.P m).β / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgauge (Real.rpow_nonneg hNpos.le _))
          (by norm_num)
    _ = 8 * T.pl.N m ^ (T.pl.P m).β := by rw [← Real.rpow_add hNpos]; congr 2; ring

/-- Iterated derivatives within `[a, ∞)` of a smooth function on `[a, Tst)` are continuous there. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_iter_cont {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : ℝ → E) {a Tst : ℝ}
    (hx : ContDiffOn ℝ ∞ x (Ico a Tst)) (n : ℕ) :
      ContinuousOn (fun s ↦ iteratedDerivWithin n x (Ici a) s) (Ico a Tst) := by
  have hU : UniqueDiffOn ℝ (Ico a Tst) := uniqueDiffOn_Ico a Tst
  have hc : ContinuousOn (fun s ↦ iteratedDerivWithin n x (Ico a Tst) s) (Ico a Tst) :=
    hx.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) hU
  refine hc.congr fun s hs ↦ ?_
  have hset : (Ici a : Set ℝ) =ᶠ[𝓝 s] (Ico a Tst : Set ℝ) := by
    have hlt : ∀ᶠ y in 𝓝 s, y < Tst := eventually_lt_nhds hs.2
    filter_upwards [hlt] with y hy
    simp only [eq_iff_iff, mem_Ici, mem_Ico]
    exact ⟨fun h ↦ ⟨h, hy⟩, fun h ↦ h.1⟩
  change iteratedDerivWithin n x (Ici a) s = iteratedDerivWithin n x (Ico a Tst) s
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_congr_set hset]

/-- Every time of `[0, Tstar)` lies in a stage `i ≤ k` for some `k ≥ 1`. -/
theorem node_deriv_bound_s_pot_6_aux_locate {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : Tower.TowerData g κc Pr)
    (ht0 : T.pl.t 0 = 0) (hbdd : BddAbove (Set.range T.pl.t)) (t : ℝ) (ht : t ∈ Ico 0 T.pl.Tstar) :
    ∃ i k : ℕ, 1 ≤ k ∧ i ≤ k ∧ t ∈ Ico (T.pl.t i) (T.pl.t (i + 1)) := by
  classical
  have hex : ∃ j, t < T.pl.t j := by
    have := ht.2; unfold Tower.TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
  have hj₀s : t < T.pl.t (Nat.find hex) := Nat.find_spec hex
  have hj1 : 1 ≤ Nat.find hex := by grind
  refine ⟨Nat.find hex - 1, Nat.find hex, hj1, by omega, ?_, ?_⟩
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hmin; exact hmin
  · rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hj₀s

/-- `envU^(m0β + 1) N^(-13β/8) ≤ N^(-3β/2)`, and the gauge is at most `N^(β/4)`. -/
theorem node_deriv_bound_s_asm_6_aux_envRoom (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (j m : ℕ)
    (hβ : 0 < (T.pl.P m).β) (hN : SolutionConstruction.NthrReg Pr Cg (T.pl.P m).β ≤ T.pl.N m)
    (hNm : T.pl.N m = (T.pl.P m).N)
    (hNprev1 : 1 ≤ T.pl.N (m - 1)) (hNprev : T.pl.N (m - 1) ≤ Real.log (T.pl.N m) ^ Cg (T.pl.P m).β)
    (hj : j ≤ Tower.m0β (T.pl.P m).β) :
    envU Cg T j m ^ (Tower.m0β (T.pl.P m).β + 1) * T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) ≤
        T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) ∧
      (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := by
  obtain ⟨h1, h2⟩ := SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P m).β (T.pl.N m) hβ hN
  refine ⟨?_, ?_⟩
  · have h := h1 (T.pl.N (m - 1)) hNprev1 hNprev j hj
    unfold envU
    exact h
  · unfold Layer.LayerParams.gauge
    rw [← hNm]
    exact h2

/-- The weights `psi0 (m + 1)` past the first layer are nonnegative and at most `max 1 (psi0 1)`. -/
theorem psi0_succ_le_max_ring (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    ∀ m, 1 ≤ m → 0 ≤ T.pl.psi0 (m + 1) ∧ T.pl.psi0 (m + 1) ≤ max 1 (T.pl.psi0 1) := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  intro m hm
  refine ⟨(hFS.pos m).1.le, le_trans ?_ (le_max_right _ _)⟩
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hm1
    · subst h0; exact hFS.psi_mono 0
    · exact (hFS.psi_mono m).trans (ih hm1)

/-- On stage `k` the relative node position moves with the node velocity `Vlt` minus the weighted
centre velocities of the layers already born. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_stage_deriv (T : Tower.TowerData g κc Pr) (k m : ℕ)
    (hm : m ≤ k + 1)
    (hNK : T.NodeKinematics k (T.pl.t (k + 1))) (h0 : 0 ≤ T.pl.tIn m)
    {s : ℝ} (hs1 : T.pl.tIn m ≤ s) (hs3 : s < T.pl.t (k + 1)) :
    HasDerivWithinAt (T.nodeRel m)
      (T.Vlt m s (T.nodeRel m s) - ∑ l ∈ Finset.range (k + 2), if T.pl.tIn l ≤
        s then T.cwt l s • T.pl.uL l s 0 else 0)
      (Ici (T.pl.tIn m)) s := by
  have hsI : s ∈ Icc (T.pl.tIn m) (T.pl.t (k + 1)) := ⟨hs1, hs3.le⟩
  have hs0 : 0 ≤ s := h0.trans hs1
  have hn := hNK.nodes m hm s hsI hs0
  have hn' : HasDerivWithinAt (T.node m) (T.Vlt m s (T.nodeRel m s)) (Ici (T.pl.tIn m)) s :=
    hn.mono_of_mem_nhdsWithin (by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (T.pl.tIn m)) (Iio_mem_nhds hs3)) ?_
      exact fun u hu ↦ ⟨hu.1, le_of_lt hu.2⟩)
  have hc := hNK.centre s ⟨hs0, hs3.le⟩
  have hc' : HasDerivWithinAt T.xc (∑ l ∈ Finset.range (k + 2), if T.pl.tIn l ≤
      s then T.cwt l s • T.pl.uL l s 0 else 0)
      (Ici (T.pl.tIn m)) s :=
    hc.mono_of_mem_nhdsWithin (by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (T.pl.tIn m)) (Iio_mem_nhds hs3)) ?_
      exact fun u hu ↦ ⟨h0.trans hu.1, le_of_lt hu.2⟩)
  have h := hn'.sub hc'
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ rfl) rfl

/-- On stage `i` the sum of the born layer centre velocities is the sum over the first `i + 2`
layers. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_centre_split (T : Tower.TowerData g κc Pr) (k i : ℕ)
    (hik : i ≤ k) {s : ℝ}
    (htIn : ∀ l, l ≤ i + 1 → T.pl.tIn l ≤ s) (htIn' : ∀ l, i + 2 ≤ l → ¬ T.pl.tIn l ≤ s) :
    (∑ l ∈ Finset.range (k + 2), if T.pl.tIn l ≤ s then T.cwt l s • T.pl.uL l s 0 else 0) =
      ∑ l ∈ Finset.range (i + 2), T.cwt l s • T.pl.uL l s 0 := by
  rw [← Finset.sum_range_add_sum_Ico _ (show i + 2 ≤ k + 2 by omega)]
  have h2 : ∑ l ∈ Finset.Ico (i + 2) (k + 2),
      (if T.pl.tIn l ≤ s then T.cwt l s • T.pl.uL l s 0 else 0) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by rw [ite_eq_right (htIn' l (Finset.mem_Ico.1 hl).1)]
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun l hl ↦ by
    rw [ite_eq_left (htIn l (by have := Finset.mem_range.1 hl; omega))]

/-- A bound on `(a, b)` extends to the left end `a` for a function continuous on `[a₀, Tst)`. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_left_end {E : Type*} [NormedAddCommGroup E] (G : ℝ → E)
    {a₀ a b Tst : ℝ} {B : ℝ}
    (hG : ContinuousOn G (Ico a₀ Tst)) (ha : a ∈ Ico a₀ Tst) (hab : a < b) (hbT : b ≤ Tst)
    (hB : ∀ s ∈ Ioo a b, ‖G s‖ ≤ B) : ‖G a‖ ≤ B := by
  have hcont : ContinuousWithinAt G (Ico a₀ Tst) a := hG a ha
  have hmono : 𝓝[Ioo a b] a ≤ 𝓝[Ico a₀ Tst] a :=
    nhdsWithin_mono a (fun s hs ↦ ⟨ha.1.trans hs.1.le, hs.2.trans_le hbT⟩)
  have htend : Tendsto (fun s ↦ ‖G s‖) (𝓝[Ioo a b] a) (𝓝 ‖G a‖) := (hcont.mono_left hmono).norm
  have : (𝓝[Ioo a b] a).NeBot := left_nhdsWithin_Ioo_neBot hab
  exact le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hB s hs)

/-- A bound on the open stage `(t_(m-1), t_m)` extends to its left end. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_coverOne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : Tower.TowerData g κc Pr)
    (hsm : StrictMono T.pl.t) (htT : ∀ k, T.pl.t k < T.pl.Tstar)
    (m : ℕ) (hm : 1 ≤ m) (x : ℝ → E) (hx : ContDiffOn ℝ ∞ x (Ico (T.pl.tIn m) T.pl.Tstar))
    (n : ℕ) {B : ℝ}
    (hB : ∀ s ∈ Ioo (T.pl.t (m - 1)) (T.pl.t m),
      ‖iteratedDerivWithin n x (Ici (T.pl.tIn m)) s‖ ≤ B) :
    ∀ s ∈ Ico (T.pl.t (m - 1)) (T.pl.t m), ‖iteratedDerivWithin n x (Ici (T.pl.tIn m)) s‖ ≤ B := by
  intro s hs
  have htIn : T.pl.tIn m = T.pl.t (m - 1) := rfl
  have hmT : T.pl.t m < T.pl.Tstar := htT m
  rcases eq_or_lt_of_le hs.1 with heq | hlt
  · have hlt' : T.pl.t (m - 1) < T.pl.t m := hsm (by omega)
    have hcont := nodeRel_deriv_bound_s_pot_6_aux_iter_cont x hx n
    exact nodeRel_deriv_bound_s_pot_6_aux_left_end (fun s ↦
        iteratedDerivWithin n x (Ici (T.pl.tIn m)) s) hcont
      ⟨by rw [htIn, heq], by rw [← heq]; exact hlt'.trans hmT⟩ (show s < T.pl.t m from hs.2) hmT.le
      (fun u hu ↦ hB u ⟨by rw [← heq] at hu; exact hu.1, hu.2⟩)
  · exact hB s ⟨hlt, hs.2⟩

/-- A bound on every open stage from `k₀` on holds at every time after `t_(k₀)`. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_coverFrom {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : Tower.TowerData g κc Pr)
    (hsm : StrictMono T.pl.t) (ht0 : T.pl.t 0 = 0) (hbdd : BddAbove (Set.range T.pl.t))
    (htT : ∀ k, T.pl.t k < T.pl.Tstar)
    (m k₀ : ℕ) (hm : 1 ≤ m) (hmk₀ : m ≤ k₀ + 1) (x : ℝ → E)
    (hx : ContDiffOn ℝ ∞ x (Ico (T.pl.tIn m) T.pl.Tstar)) (n : ℕ) {B : ℝ}
    (hB : ∀ k, k₀ ≤ k → ∀ s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin n x (Ici (T.pl.tIn m)) s‖ ≤ B) :
    ∀ s ∈ Ico 0 T.pl.Tstar, T.pl.t k₀ ≤ s → ‖iteratedDerivWithin n x (Ici (T.pl.tIn m)) s‖ ≤ B := by
  intro s hs hks
  have htIn : T.pl.tIn m = T.pl.t (m - 1) := rfl
  have hms : T.pl.tIn m ≤ s := by rw [htIn]; exact (hsm.monotone (by omega : m - 1 ≤ k₀)).trans hks
  obtain ⟨i, -, -, -, hi⟩ := node_deriv_bound_s_pot_6_aux_locate T ht0 hbdd s hs
  have hik : k₀ ≤ i := by
    by_contra h
    push Not at h
    have : T.pl.t (i + 1) ≤ T.pl.t k₀ := hsm.monotone (by omega)
    linarith [hi.2]
  rcases eq_or_lt_of_le hi.1 with heq | hlt
  · have hcont := nodeRel_deriv_bound_s_pot_6_aux_iter_cont x hx n
    exact nodeRel_deriv_bound_s_pot_6_aux_left_end (fun s ↦
        iteratedDerivWithin n x (Ici (T.pl.tIn m)) s) hcont
      ⟨hms, hs.2⟩ (show s < T.pl.t (i + 1) from hi.2) (htT (i + 1)).le (fun u hu ↦
        hB i hik u ⟨by rw [← heq] at hu; exact hu.1, hu.2⟩)
  · exact hB i hik s ⟨hlt, hi.2⟩

/-- Once `n ≤ m0β`, the node envelope `envU` and the gauge sit below `N ^ (β / 8)` and
`N ^ (β / 4)`. -/
theorem envU_gaugeL_le_rpow_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (n m : ℕ) (hm : 1 ≤ m)
    (hn : n ≤ Tower.m0β (T.pl.P m).β) :
    envU Cg T n m ≤ T.pl.N m ^ ((T.pl.P m).β / 8) ∧
    T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := by
  have hβ0 := (T.pl.P m).β_pos
  have hNpos : 0 < T.pl.N m := zero_lt_one.trans_le (hone m)
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  have hIl : T.pl.t m ∈ T.pl.I m :=
    ⟨le_rfl, ((staircase_facts_ring NStar Cr Cg T hT).t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, ⟨_, -, -, _, hH, -, -⟩, -, -⟩ := hT.older m hm (T.pl.t m) hIl m hm le_rfl
  have hNpg : T.pl.N (m - 1) ≤ Real.log (T.pl.N m) ^ Cg (T.pl.P m).β := by
    have h := hH.gauge.Nprev.2; unfold LayerParams.gauge at h; rw [← hNm] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (hlog1 m hm) (hCrle _ hβ0 (T.pl.P m).β_le))
  obtain ⟨h, hG⟩ := node_deriv_bound_s_asm_6_aux_envRoom Cg T n m hβ0
      ((hNreg _ hβ0).trans (hT.thresholds m hm)) hNm
    (hone _) hNpg hn
  refine ⟨?_, hG⟩
  have hpow : envU Cg T n m ^ (Tower.m0β (T.pl.P m).β + 1) ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := by
    rw [← le_div_iff₀ (Real.rpow_pos_of_pos hNpos _), ← Real.rpow_sub hNpos] at h
    exact h.trans_eq (by congr 1; ring)
  calc envU Cg T n m = envU Cg T n m ^ 1 := (pow_one _).symm
    _ ≤ envU Cg T n m ^ (Tower.m0β (T.pl.P m).β + 1) :=
      pow_le_pow_right₀ (timeReg_layer_nodeVel_ring_aux_one_le_envU NStar Cr Cg T hT hCg n m hm)
        (by omega)
    _ ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := hpow

/-- Derivative of the model map `x ↦ (ρ / (ρ + x 1)) J x`. -/
private theorem steerG_rows_ring_aux_model (ρ : ℝ) (n : R2) (h : ρ + n 1 ≠ 0) :
    HasFDerivAt (fun x : R2 ↦ (ρ / (ρ + x 1)) • (Jop : R2 →L[ℝ] R2) x)
      ((ρ / (ρ + n 1)) • (Jop : R2 →L[ℝ] R2) +
        ((-(ρ / (ρ + n 1) ^ 2)) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)).smulRight
          ((Jop : R2 →L[ℝ] R2) n)) n := by
  have hP : HasFDerivAt (fun x : R2 ↦ ρ + x 1)
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) n := by
    have h1 : HasFDerivAt (fun x : R2 ↦ x 1) (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) n :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
    exact h1.const_add ρ
  have hinv : HasFDerivAt (fun x : R2 ↦ (ρ + x 1)⁻¹)
      ((-((ρ + n 1) ^ 2)⁻¹) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) n :=
    (hasDerivAt_inv h).comp_hasFDerivAt n hP
  have hφ : HasFDerivAt (fun x : R2 ↦ ρ / (ρ + x 1))
      ((-(ρ / (ρ + n 1) ^ 2)) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) n := by
    have h2 := hinv.const_mul ρ
    have e1 : (fun x : R2 ↦ ρ * (ρ + x 1)⁻¹) = fun x : R2 ↦ ρ / (ρ + x 1) := by
      funext x; rw [div_eq_mul_inv]
    have e2 : ρ • ((-((ρ + n 1) ^ 2)⁻¹) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) =
        (-(ρ / (ρ + n 1) ^ 2)) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) := by
      rw [smul_smul]; congr 1; rw [div_eq_mul_inv]; ring
    rw [e1, e2] at h2; exact h2
  exact hφ.smul (Jop : R2 →L[ℝ] R2).hasFDerivAt

/-- `rad y = r₀ + y 1`. -/
theorem steerG_rows_ring_aux_rad (g : RingGeom) (y : R2) : g.rad y = g.r₀ + y 1 := by rfl

/-- The derivative of the unit steering velocity `vStUnit` at an offset `|n| < R₀/2` is the
derivative of the model map with `ρ = rc`. -/
private theorem steerG_rows_ring_aux_core (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (T : Tower.TowerData g κc Pr) (u : ℝ)
    (hxc : ‖T.xc u‖ ≤ g.r₀ / 2) (n : R2) (hn : ‖n‖ < g.R₀ / 2) :
    0 < g.rc T.xc u + n 1 ∧
    fderiv ℝ (vStUnit η T u) n =
      (g.rc T.xc u / (g.rc T.xc u + n 1)) • (Jop : R2 →L[ℝ] R2) +
        ((-(g.rc T.xc u / (g.rc T.xc u + n 1) ^ 2)) •
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)).smulRight
          ((Jop : R2 →L[ℝ] R2) n) := by
  have hr0 := g.r₀_pos
  have hRle := g.R₀_le
  have hrc : g.r₀ / 2 ≤ g.rc T.xc u := by
    have h1 : |T.xc u 1| ≤ ‖T.xc u‖ := by
      have h := PiLp.norm_apply_le (T.xc u) 1; rwa [Real.norm_eq_abs] at h
    change g.r₀ / 2 ≤ g.rad (T.xc u)
    rw [steerG_rows_ring_aux_rad]
    have := neg_abs_le (T.xc u 1)
    linarith
  have hn1 : -(g.R₀ / 2) < n 1 := by
    have h1 : |n 1| ≤ ‖n‖ := by
      have h := PiLp.norm_apply_le n 1; rwa [Real.norm_eq_abs] at h
    have := neg_abs_le (n 1)
    linarith
  have hpos : 0 < g.rc T.xc u + n 1 := by linarith
  refine ⟨hpos, ?_⟩
  obtain ⟨hcoreF, -, -, -⟩ := ReducedSystem.vSt_eq_rotation_near_node g η hη T.xc (fun s ↦ s) u hxc
  have hid : deriv (fun s : ℝ ↦ s) u = 1 := by simp
  have hev : (vStUnit η T u) =ᶠ[𝓝 n]
      (fun x : R2 ↦ (g.rc T.xc u / (g.rc T.xc u + x 1)) • (Jop : R2 →L[ℝ] R2) x) := by
    have hmem : Metric.ball (0 : R2) (g.R₀ / 2) ∈ 𝓝 n :=
      Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hn)
    filter_upwards [hmem] with x hx
    have hx' : ‖x‖ ≤ g.R₀ / 2 := by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
    have h := hcoreF x hx'
    rw [hid, one_mul] at h
    change ReducedSystem.vSt g η T.xc (fun s ↦ s) u (T.xc u + x) = _
    rw [h, BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, base_nodeline_offset_le_aux_rotJ]
  rw [hev.fderiv_eq]
  exact (steerG_rows_ring_aux_model (g.rc T.xc u) n hpos.ne').fderiv

/-- The entries of the steering field `steerG` in terms of `rc / (rc + nodeRel 1)` and
`perp nodeRel`. -/
theorem steerG_rows_ring_aux_entry (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (T : Tower.TowerData g κc Pr)
    (l : ℕ) (u : ℝ)
    (hxc : ‖T.xc u‖ ≤ g.r₀ / 2) (hn : ‖T.nodeRel l u‖ < g.R₀ / 2) (i j : Fin 2) :
    0 < g.rc T.xc u + T.nodeRel l u 1 ∧
    inner ℝ (e i) ((steerG η T l u) (e j)) =
      (g.rc T.xc u / (g.rc T.xc u + T.nodeRel l u 1) - 1) * inner ℝ (e i) (perp (e j)) +
        (-(g.rc T.xc u / (g.rc T.xc u + T.nodeRel l u 1) ^ 2)) * (e j) 1 *
          (perp (T.nodeRel l u)) i := by
  obtain ⟨hpos, hF⟩ := steerG_rows_ring_aux_core η hη T u hxc (T.nodeRel l u) hn
  refine ⟨hpos, ?_⟩
  change inner ℝ (e i) ((fderiv ℝ (vStUnit η T u) (T.nodeRel l u) - (Jop : R2 →L[ℝ] R2)) (e j)) = _
  rw [hF]
  have hpr : ∀ v : R2, (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) v = v 1 := fun v ↦ rfl
  simp only [FunLike.coe_sub, Pi.sub_apply, add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, inner_sub_right, inner_add_right,
    inner_smul_right, hpr]
  have hpi : inner ℝ (e i) (perp (T.nodeRel l u)) = (perp (T.nodeRel l u)) i := by
    simp [e, EuclideanSpace.inner_single_left]
  rw [hpi, smul_eq_mul]
  ring

/-- `β ≤ 1 / (8 (a + 10))` for `1 ≤ a ≤ m0β β`. -/
private theorem steerG_rows_ring_aux_m0 {β : ℝ} (hβ : 0 < β) {a : ℕ} (ha : 1 ≤ a)
    (h : a ≤ Tower.m0β β) :
    β ≤ 1 / (8 * ((a : ℝ) + 10)) := by
  unfold Tower.m0β at h
  have h1 : a + 10 ≤ Nat.floor (1 / (8 * β)) := by omega
  have h2 : ((a : ℝ) + 10) ≤ 1 / (8 * β) := by
    have := Nat.floor_le (show (0 : ℝ) ≤ 1 / (8 * β) by positivity)
    have h3 : ((a + 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by exact_mod_cast h1
    push_cast at h3; linarith
  rw [le_div_iff₀ (by positivity)] at h2
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The node scales `N^(-2+2β) P`, `σ_flat N^(-2+17β/8) P` and `σ_flat N^(-7/4) P varpiS^i` are at
most `A ψ₀²`. -/
private theorem steerG_rows_ring_aux_amp (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m, 1 ≤ m →
      T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m ≤ A * T.pl.psi0 (m + 1) ^ 2 ∧
      T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 17 / 8 * T.betaL m) * T.gaugeL Cg m ≤
        A * T.pl.psi0 (m + 1) ^ 2 ∧
      ∀ i ≤ j, T.pl.sigmaFlat m * T.pl.N m ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg m * T.pl.varpiS m ^ i ≤
        A * T.pl.psi0 (m + 1) ^ 2 := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨_, _, hpos, ⟨Cσ, hσ⟩, -, -, -, -, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨A₁, hA₁0, hA₁⟩ :=
    fanBridge_conjFactor_rows_s_tr_4_aux_absorbShift NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  have hroom := fun m (hm : 1 ≤ m) ↦
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle m hm
  have hψle : ∀ m, T.pl.psi0 (m + 1) ≤ 1 := fun m ↦
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT m).trans (by norm_num)
  have hσ0 : 0 < T.pl.sigmaFlat 0 := (hpos 0).2.2
  have hσge : ∀ m, T.pl.sigmaFlat 0 ≤ T.pl.sigmaFlat m := by
    intro m
    have hA := staircase_facts_ring_geom_aux NStar Cr Cg T hT m
    have hA0 : 0 < T.pl.Aflat 0 := (staircase_facts_ring NStar Cr Cg T hT).A_pos 0
    have h1 : T.pl.Aflat 0 ≤ T.pl.Aflat m := le_trans (by
      have : (1 : ℝ) ≤ 1e10 ^ m := one_le_pow₀ (by norm_num)
      nlinarith) hA
    change Real.sqrt (κc * T.pl.Aflat 0) ≤ Real.sqrt (κc * T.pl.Aflat m)
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hκ.le)
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional (j + 1)
  set D : ℝ := max 1 (Cσ * Real.sqrt κc * Cs)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hsqA : ∀ m, 1 ≤ m → Real.sqrt (T.pl.Aflat m) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 * T.pl.N m ^
      (3 / 2 * (T.pl.P m).β) := by
    intro m hm
    have h := hsize m hm
    have hN0 : 0 < T.pl.N m := lt_of_lt_of_le (Real.exp_pos 1) (hroom m hm).1
    have hmul : T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * T.pl.N m ^ (3 / 2 * (T.pl.P m).β) = 1 := by
      cas
    calc Real.sqrt (T.pl.Aflat m) =
          (T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * Real.sqrt (T.pl.Aflat m)) * T.pl.N m ^
          (3 / 2 * (T.pl.P m).β) := by
          grind
      _ ≤ (Cs * T.pl.psi0 (m + 1) ^ 2) * T.pl.N m ^ (3 / 2 * (T.pl.P m).β) :=
          mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN0.le _)
      _ = _ := by ring
  have hσle : ∀ m, 1 ≤ m → T.pl.sigmaFlat m ≤ Real.sqrt κc * Cs * T.pl.psi0 (m + 1) ^ 2 * T.pl.N m ^
      (3 / 2 * (T.pl.P m).β) := by
    intro m hm
    change Real.sqrt (κc * T.pl.Aflat m) ≤ _
    rw [Real.sqrt_mul hκ.le]
    have := hsqA m hm
    have hk0 : 0 ≤ Real.sqrt κc := Real.sqrt_nonneg _
    calc Real.sqrt κc * Real.sqrt (T.pl.Aflat m) ≤
          Real.sqrt κc * (Cs * T.pl.psi0 (m + 1) ^ 2 * T.pl.N m ^ (3 / 2 * (T.pl.P m).β)) :=
          mul_le_mul_of_nonneg_left this hk0
      _ = _ := by ring
  have hϖle : ∀ m, 1 ≤ m → T.pl.varpiS m ≤ D * T.pl.N m ^ (3 / 2 * (T.pl.P m).β) := by
    intro m hm
    have hN0 : 0 < T.pl.N m := lt_of_lt_of_le (Real.exp_pos 1) (hroom m hm).1
    have hNp : 0 ≤ T.pl.N m ^ (3 / 2 * (T.pl.P m).β) := Real.rpow_nonneg hN0.le _
    have h1 := (hσ m).2
    have h2 := hσle m hm
    have hψ := hψle m
    have hψ0 := (hpos m).1.le
    have hCσ0 : 0 ≤ Cσ := by
      by_contra hc; push Not at hc
      have : Cσ * (T.pl.sigmaFlat m * T.pl.psi0 (m + 1)) < 0 :=
        mul_neg_of_neg_of_pos hc (mul_pos (hpos m).2.2 (hpos m).1)
      linarith [(hpos m).2.1]
    calc T.pl.varpiS m ≤ Cσ * (T.pl.sigmaFlat m * T.pl.psi0 (m + 1)) := h1
      _ ≤ Cσ *
          ((Real.sqrt κc * Cs * T.pl.psi0 (m + 1) ^ 2 * T.pl.N m ^
            (3 / 2 * (T.pl.P m).β)) * 1) := by
          apply mul_le_mul_of_nonneg_left _ hCσ0
          exact mul_le_mul h2 hψ hψ0 (by positivity)
      _ = (Cσ * Real.sqrt κc * Cs) * T.pl.psi0 (m + 1) ^ 2 * T.pl.N m ^
          (3 / 2 * (T.pl.P m).β) := by ring
      _ ≤ D * 1 * T.pl.N m ^ (3 / 2 * (T.pl.P m).β) := by
          apply mul_le_mul_of_nonneg_right _ hNp
          exact mul_le_mul (le_max_right _ _) (by nlinarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hN1 : ∀ m, 1 ≤ m → 1 ≤ T.pl.N m := fun m hm ↦
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) (hroom m hm).1
  have hG0 : ∀ m, 1 ≤ m → 0 ≤ T.gaugeL Cg m := by
    intro m hm
    have hNP : (T.pl.P m).N = T.pl.N m := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    change 0 ≤ Real.log (T.pl.P m).N ^ Cg (T.pl.P m).β
    rw [hNP]
    exact Real.rpow_nonneg (Real.log_nonneg (hN1 m hm)) _
  have hgi : ∀ m, 1 ≤ m → ∀ i ≤ j, T.pl.sigmaFlat m * T.pl.N m ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg m *
      T.pl.varpiS m ^ i ≤
      T.pl.sigmaFlat m * T.pl.N m ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg m *
        (max 1 (T.pl.varpiS m)) ^ j := by
    intro m hm i hi
    have hE : 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg m :=
      mul_nonneg (mul_nonneg (hpos m).2.2.le (Real.rpow_nonneg (zero_le_one.trans (hN1 m hm)) _))
        (hG0 m hm)
    apply mul_le_mul_of_nonneg_left _ hE
    calc T.pl.varpiS m ^ i ≤ (max 1 (T.pl.varpiS m)) ^ i := pow_le_pow_left₀ (hpos m).2.1.le
          (le_max_right _ _) i
      _ ≤ (max 1 (T.pl.varpiS m)) ^ j := pow_le_pow_right₀ (le_max_left _ _) hi
  obtain ⟨Cf, hCf0, hCf⟩ := SolutionConstruction.fan_kit_aux_finmax
    (fun m C ↦ 1 ≤ m → T.pl.sigmaFlat m * T.pl.N m ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg m *
      (max 1 (T.pl.varpiS m)) ^ j ≤ C * T.pl.psi0 (m + 1) ^ 2)
    (fun m C C' hCC' h hm ↦ (h hm).trans (mul_le_mul_of_nonneg_right hCC' (sq_nonneg _)))
    (fun m ↦ ⟨T.pl.sigmaFlat m * T.pl.N m ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg m *
      (max 1 (T.pl.varpiS m)) ^ j / T.pl.psi0 (m + 1) ^ 2,
      fun _ ↦ by rw [div_mul_cancel₀ _ (pow_ne_zero 2 (hpos m).1.ne')]⟩) l₀
  have htail : ∀ m, 1 ≤ m → l₀ ≤ m → ∀ i ≤ j,
      T.pl.sigmaFlat m * T.pl.N m ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg m * T.pl.varpiS m ^ i ≤
        (Real.sqrt κc * Cs * D ^ j) * T.pl.psi0 (m + 1) ^ 2 := by
    intro m hm hml i hi
    set N : ℝ := T.pl.N m
    set β : ℝ := (T.pl.P m).β
    have hβ0 : 0 < β := (T.pl.P m).β_pos
    have hN1' : 1 ≤ N := hN1 m hm
    have hN0 : 0 < N := by linarith
    have hβsm : β ≤ 1 / (8 * (((j + 1 : ℕ) : ℝ) + 10)) :=
      steerG_rows_ring_aux_m0 hβ0 (by omega) (hl₀ m hml)
    have hgauge : T.gaugeL Cg m ≤ N ^ (β / 4) := (hroom m hm).2.2.2.1
    have hψ0 := (hpos m).1.le
    have hψ2 : 0 ≤ T.pl.psi0 (m + 1) ^ 2 := sq_nonneg _
    have hϖi : T.pl.varpiS m ^ i ≤ D ^ j * N ^ (3 / 2 * β * i) := by
      calc T.pl.varpiS m ^ i ≤ (D * N ^ (3 / 2 * β)) ^ i := pow_le_pow_left₀
            (hpos m).2.1.le (hϖle m hm) i
        _ = D ^ i * N ^ (3 / 2 * β * i) := by
          rw [mul_pow, ← Real.rpow_natCast (N ^ (3 / 2 * β)) i, ← Real.rpow_mul hN0.le]
        _ ≤ D ^ j * N ^ (3 / 2 * β * i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 hi) (Real.rpow_nonneg hN0.le _)
    have hexp : N ^ (3 / 2 * β) * N ^ (-(7 / 4 : ℝ)) * N ^ (β / 4) * N ^ (3 / 2 * β * i) ≤ 1 := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      apply Real.rpow_le_one_of_one_le_of_nonpos hN1'
      have hij : (i : ℝ) ≤ j := by exact_mod_cast hi
      have hj0 : (0 : ℝ) ≤ j := by positivity
      have h1 : β * (8 * (((j + 1 : ℕ) : ℝ) + 10)) ≤ 1 := by
        rwa [le_div_iff₀ (by positivity)] at hβsm
      push_cast at h1
      nlinarith
    calc T.pl.sigmaFlat m * N ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg m * T.pl.varpiS m ^ i
        ≤ (Real.sqrt κc * Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β)) * N ^ (-(7 / 4 : ℝ)) * N ^
          (β / 4) * (D ^ j * N ^ (3 / 2 * β * i)) := by
          apply mul_le_mul _ hϖi (pow_nonneg (hpos m).2.1.le i) (by positivity)
          apply mul_le_mul _ hgauge (hG0 m hm) (by positivity)
          exact mul_le_mul_of_nonneg_right (hσle m hm) (Real.rpow_nonneg hN0.le _)
      _ = (Real.sqrt κc * Cs * D ^ j) * T.pl.psi0 (m + 1) ^ 2 *
          (N ^ (3 / 2 * β) * N ^ (-(7 / 4 : ℝ)) * N ^ (β / 4) * N ^ (3 / 2 * β * i)) := by ring
      _ ≤ (Real.sqrt κc * Cs * D ^ j) * T.pl.psi0 (m + 1) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  refine ⟨A₁ + A₁ / T.pl.sigmaFlat 0 + (Real.sqrt κc * Cs * D ^ j + Cf), by positivity,
      fun m hm ↦ ⟨?_, ?_, ?_⟩⟩
  · have hb : T.betaL m = (T.pl.P m).β := rfl
    have hβ0 : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
    have h1 : T.pl.N m ^ (-2 + 2 * T.betaL m) ≤ T.pl.N m ^ (-2 + 17 / 8 * T.betaL m) :=
      Real.rpow_le_rpow_of_exponent_le (hN1 m hm) (by rw [hb]; linarith)
    have h2 : T.pl.sigmaFlat 0 * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m) ≤
        A₁ * T.pl.psi0 (m + 1) ^ 2 := by
      calc T.pl.sigmaFlat 0 * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m)
          ≤ T.pl.sigmaFlat m * (T.pl.N m ^ (-2 + 17 / 8 * T.betaL m) * T.gaugeL Cg m) :=
            mul_le_mul (hσge m) (mul_le_mul_of_nonneg_right h1 (hG0 m hm))
              (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hN1 m hm)) _) (hG0 m hm))
              (hpos m).2.2.le
        _ = T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 17 / 8 * (T.pl.P m).β) * T.gaugeL Cg m := by
          rw [hb]; ring
        _ ≤ A₁ * T.pl.psi0 (m + 1) ^ 2 := hA₁ m hm
    have h3 : T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m ≤
        A₁ / T.pl.sigmaFlat 0 * T.pl.psi0 (m + 1) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ0, mul_comm]; exact h2
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have : 0 ≤ Real.sqrt κc * Cs * D ^ j + Cf := by positivity
    linarith
  · have hb : T.betaL m = (T.pl.P m).β := rfl
    rw [hb]
    refine (hA₁ m hm).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have : 0 ≤ Real.sqrt κc * Cs * D ^ j + Cf := by positivity
    have : 0 ≤ A₁ / T.pl.sigmaFlat 0 := by positivity
    linarith
  · intro i hi
    have hle : Real.sqrt κc * Cs * D ^ j + Cf ≤ A₁ + A₁ / T.pl.sigmaFlat 0 +
        (Real.sqrt κc * Cs * D ^ j + Cf) := by
      have : 0 ≤ A₁ / T.pl.sigmaFlat 0 := by positivity
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    rcases le_or_gt l₀ m with hml | hml
    · refine (htail m hm hml i hi).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    · refine ((hgi m hm i hi).trans (hCf m hml.le hm)).trans
          (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have : 0 ≤ Real.sqrt κc * Cs * D ^ j := by positivity
      linarith

/-- Rows of a coordinate of `f` within `[a', b']` from rows of `f` within `[t₀, ∞)`. -/
theorem sk_rows_ring_aux_transfer (f : ℝ → R2) (t₀ a' b' b₀ : ℝ) (h0a : t₀ < a')
    (hab : a' < b') (hb : b' < b₀)
    (hf : ContDiffOn ℝ ∞ f (Icc t₀ b₀)) (B : ℕ → ℝ) (n : ℕ)
    (h0 : ∀ x ∈ Icc a' b', ‖f x‖ ≤ B 0)
    (hrow : ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ Icc a' b', ‖iteratedDerivWithin i f (Ici t₀) x‖ ≤ B i)
    (c : Fin 2) :
    ContDiffOn ℝ ∞ (fun s ↦ (f s) c) (Icc a' b') ∧
    ∀ i ≤ n, ∀ x ∈ Icc a' b', |iteratedDerivWithin i (fun s ↦ (f s) c) (Icc a' b') x| ≤ B i := by
  have hf' : ContDiffOn ℝ ∞ f (Icc a' b') := hf.mono (Icc_subset_Icc h0a.le hb.le)
  refine ⟨(EuclideanSpace.proj (c : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      hf', fun i hin x hx ↦ ?_⟩
  obtain ⟨heq, hle⟩ := fanBridge_conjFactor_rows_s_tr_4_aux_comp f hab hf' c i x hx
  refine hle.trans ?_
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi; rw [iteratedDerivWithin_zero]; exact h0 x hx
  have h1 : iteratedDerivWithin i f (Icc a' b') x = iteratedDerivWithin i f (Icc t₀ b₀) x :=
    iteratedDerivWithin_Icc_subset hab h0a.le hb.le hf hx
  have h2 : iteratedDerivWithin i f (Icc t₀ b₀) x = iteratedDerivWithin i f (Ici t₀) x := by
    apply iteratedDerivWithin_congr_set
    have hxb : x < b₀ := lt_of_le_of_lt hx.2 hb
    filter_upwards [Iio_mem_nhds hxb] with u hu
    apply propext
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩⟩
  rw [h1, h2]
  exact hrow i hi hin x hx

/-- Weighted rows `CR ψ₀ varpiS` of the coordinates of the relative node position on each stage. -/
private theorem steerG_rows_ring_aux_relRows (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k j) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') → ∀ c : Fin 2,
        ContDiffOn ℝ ∞ (fun s ↦ T.nodeRel l s c) (Icc a' b') ∧
        Kit.Weight.Bdd (CR * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (j + 1)
          (fun s ↦ T.nodeRel l s c) (Icc a' b') := by
  obtain ⟨C, hC0, hS⟩ := hsiteRows
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨CM, hCM⟩ := hFS.U_mono
  obtain ⟨hψmono, hϖmono, hpos, -, -, -, hcur_eq, -, hshift, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨A, hA0, hA⟩ := steerG_rows_ring_aux_amp NStar Cr Cg K hK χ₀ hχ η T hT hΘ j
  have hψle : ∀ m, T.pl.psi0 (m + 1) ≤ 1 := fun m ↦
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT m).trans (by norm_num)
  have hCM0 : 0 ≤ CM := by
    have h := hCM 0 0 0 0 le_rfl le_rfl
    have hp := hFS.U_pos 0 0 0 le_rfl
    nlinarith
  have hmono : Monotone T.pl.t := hSF.t_strictMono.monotone
  have hϖ0 : 0 < T.pl.varpiS 0 := (hpos 0).2.1
  set w : ℝ := min 1 (T.pl.varpiS 0)
  have hw0 : 0 < w := lt_min one_pos hϖ0
  have hw1 : w ≤ 1 := min_le_left _ _
  have hwϖ : w ≤ T.pl.varpiS 0 := min_le_right _ _
  have hUfloor : ∀ lam k i, lam ≤ k → i ≤ j + 1 → w ^ (j + 1) ≤ T.pl.Ufan lam k i := by
    intro lam k i hlk hi
    calc w ^ (j + 1) ≤ w ^ i := pow_le_pow_of_le_one hw0.le hw1 hi
      _ ≤ T.pl.varpiS lam ^ i :=
        pow_le_pow_left₀ hw0.le (hwϖ.trans (hϖmono 0 lam (Nat.zero_le _))) i
      _ ≤ T.pl.Ufan lam k i := hFS.U_own lam k i hlk
  have hU0 : ∀ lam k, lam ≤ k → 1 ≤ T.pl.Ufan lam k 0 := fun lam k hlk ↦ by
    have := hFS.U_own lam k 0 hlk; rwa [pow_zero] at this
  obtain ⟨CR, hCRdef⟩ : ∃ CR : ℝ, CR = C * A * (CM + 1) / w ^ (j + 3) := ⟨_, rfl⟩
  have hCR0 : 0 ≤ CR := by rw [hCRdef]; positivity
  have hCReq : CR * w ^ (j + 3) = C * A * (CM + 1) := by rw [hCRdef]; field_simp
  refine ⟨CR, hCR0, ?_⟩
  intro k hk lam hlam a' b' ha hab hb l hl1 hlk hman c
  have hb' : b' < T.pl.Tstar := hb.trans (hSF.t_lt (k + 1))
  have htInk : T.pl.tIn l ≤ T.pl.t k := by change T.pl.t (l - 1) ≤ T.pl.t k; exact hmono (by omega)
  have htIn : T.pl.tIn l < a' := lt_of_le_of_lt htInk ha
  have h0le : 0 ≤ T.pl.tIn l := by
    have : T.pl.t 0 ≤ T.pl.t (l - 1) := hmono (Nat.zero_le _)
    rw [hSF.t_zero] at this; exact this
  have hsm : ContDiffOn ℝ ∞ (T.nodeRel l) (Icc (T.pl.tIn l) (T.pl.t (k + 1))) := by
    have h1 : ContDiffOn ℝ ∞ (T.node l) (Icc (T.pl.tIn l) (T.pl.t (k + 1))) :=
      (hΘ.node l).mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (hSF.t_lt (k + 1))⟩
    have h2 : ContDiffOn ℝ ∞ T.xc (Icc (T.pl.tIn l) (T.pl.t (k + 1))) :=
      hΘ.xc.mono fun u hu ↦ ⟨h0le.trans hu.1, lt_of_le_of_lt hu.2 (hSF.t_lt (k + 1))⟩
    exact (h1.sub h2).congr fun s _ ↦ rfl
  have hmem : ∀ x ∈ Icc a' b', x ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) ∧ x < T.pl.Tstar ∧
      T.pl.tIn l ≤ x := fun x hx ↦
    ⟨⟨ha.le.trans hx.1, lt_of_le_of_lt hx.2 hb⟩, lt_of_le_of_lt hx.2 hb', htIn.le.trans hx.1⟩
  have hmax : max l 1 = l := max_eq_left hl1
  obtain ⟨hA1, hA2, _⟩ := hA l hl1
  have hLl : min l k ≤ l := min_le_left _ _
  have hψL : T.pl.psi0 (l + 1) ≤ T.pl.psi0 (min l k + 1) := hψmono _ _ hLl
  have hϖL : w ≤ T.pl.varpiS (min l k) := hwϖ.trans (hϖmono 0 _ (Nat.zero_le _))
  have hψL0 : 0 ≤ T.pl.psi0 (min l k + 1) := (hpos _).1.le
  have hwj3 : w ^ (j + 3) ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1 (by omega)
  have hwj3' : w ^ (j + 3) ≤ w ^ (j + 2) := pow_le_pow_of_le_one hw0.le hw1 (by omega)
  have hw2 : w ^ 2 ≤ w := by nlinarith
  have hCA0 : 0 ≤ C * A := mul_nonneg hC0 hA0
  have hK1 : C * A ≤ CR * w := by
    have : CR * w ^ (j + 3) ≤ CR * w := mul_le_mul_of_nonneg_left (hwj3.trans hw2) hCR0
    nlinarith
  have hK2 : C * A * CM ≤ CR * w ^ 2 := by
    have : CR * w ^ (j + 3) ≤ CR * w ^ 2 := mul_le_mul_of_nonneg_left hwj3 hCR0
    nlinarith
  have hK3 : C * A ≤ CR * w ^ 2 := by nlinarith
  have hK4 : C * A ≤ CR * w ^ (j + 2) := by
    have : CR * w ^ (j + 3) ≤ CR * w ^ (j + 2) := mul_le_mul_of_nonneg_left hwj3' hCR0
    nlinarith
  have hBlow : ∀ i ≤ j + 1, CR * T.pl.psi0 (min l k + 1) * w * T.pl.Ufan lam k i ≤
      CR * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) * T.pl.Ufan lam k i := fun i _ ↦ by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖL (mul_nonneg hCR0 hψL0))
        (hFS.U_pos lam k i hlam).le
  have h0 : ∀ x ∈ Icc a' b', ‖T.nodeRel l x‖ ≤
      CR * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) * T.pl.Ufan lam k 0 := by
    intro x hx
    obtain ⟨hxI, hxT, hxIn⟩ := hmem x hx
    have h := ((hS k hk).nodeRel l hlk x hxI hxT hxIn).1
    rw [hmax] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hA1 hC0).trans
        (le_trans ?_ (hBlow 0 (Nat.zero_le _))))
    have hU := hU0 lam k hlam
    have hψ1 := hψle l
    have hX1 : 0 ≤ CR * w := mul_nonneg hCR0 hw0.le
    calc C * (A * T.pl.psi0 (l + 1) ^ 2) =
          (C * A) * T.pl.psi0 (l + 1) * T.pl.psi0 (l + 1) * 1 := by ring
      _ ≤ (CR * w) * T.pl.psi0 (min l k + 1) * 1 * T.pl.Ufan lam k 0 :=
          mul_le_mul (mul_le_mul (mul_le_mul hK1 hψL (hpos l).1.le hX1) hψ1 (hpos l).1.le
            (mul_nonneg hX1 hψL0)) hU
            zero_le_one (mul_nonneg (mul_nonneg hX1 hψL0) zero_le_one)
      _ = CR * T.pl.psi0 (min l k + 1) * w * T.pl.Ufan lam k 0 := by ring
  have hrow : ∀ i, 1 ≤ i → i ≤ j + 1 →
      ∀ x ∈ Icc a' b', ‖iteratedDerivWithin i (T.nodeRel l) (Ici (T.pl.tIn l)) x‖ ≤
      CR * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) * T.pl.Ufan lam k i := by
    intro i hi hij x hx
    obtain ⟨hxI, hxT, hxIn⟩ := hmem x hx
    have hrec := (hS k hk).nodeRel l hlk x hxI hxT hxIn
    have hUi := (hFS.U_pos lam k i hlam).le
    rcases Nat.lt_or_ge k l with hkl | hkl
    · have hl : l = k + 1 := by omega
      have hmanx : T.pl.manStart (k + 1) ≤ x := (hman hl).trans hx.1
      have h := hrec.2.2 hl hmanx i hi hij
      have hmin : min l k = k := by rw [hl]; simp
      obtain ⟨-, -, hA3'⟩ := hA (k + 1) (by omega)
      have hUkk : T.pl.Ufan (k + 1) (k + 1) (i - 1) = T.pl.varpiS (k + 1) ^ (i - 1) := by
        have he := hcur_eq (k + 1) (k + 1) (i - 1) le_rfl
        rw [Finset.Icc_self, Finset.sum_singleton] at he
        exact mul_left_cancel₀ (hpos (k + 1)).1.ne' he
      rw [hUkk] at h
      have hg := hA3' (i - 1) (by omega)
      refine h.trans (le_trans ?_ (hBlow i hij))
      rw [hmin]
      have hfl := hUfloor lam k i hlam hij
      have hψk1 : T.pl.psi0 (k + 1 + 1) ≤ T.pl.psi0 (k + 1) := hψmono _ _ (by omega)
      have hψk := hψle (k + 1)
      have hX : 0 ≤ CR * w ^ (j + 2) := mul_nonneg hCR0 (pow_nonneg hw0.le _)
      calc C * (T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg (k + 1)) *
            T.pl.varpiS (k + 1) ^ (i - 1)
          = C * (T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg (k + 1) *
            T.pl.varpiS (k + 1) ^ (i - 1)) := by ring
        _ ≤ C * (A * T.pl.psi0 (k + 1 + 1) ^ 2) := mul_le_mul_of_nonneg_left hg hC0
        _ = (C * A) * T.pl.psi0 (k + 1 + 1) * T.pl.psi0 (k + 1 + 1) * 1 := by ring
        _ ≤ (CR * w ^ (j + 2)) * T.pl.psi0 (k + 1) * 1 * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul hK4 hψk1 (hpos _).1.le hX) hψk (hpos _).1.le
              (mul_nonneg hX (hpos _).1.le))
              le_rfl zero_le_one (mul_nonneg (mul_nonneg hX (hpos _).1.le) zero_le_one)
        _ = CR * T.pl.psi0 (k + 1) * w * w ^ (j + 1) := by ring
        _ ≤ CR * T.pl.psi0 (k + 1) * w * T.pl.Ufan lam k i :=
          mul_le_mul_of_nonneg_left hfl (mul_nonneg (mul_nonneg hCR0 (hpos _).1.le) hw0.le)
    · have h := hrec.2.1 hkl i hi hij (fun h ↦ absurd h (by omega))
      rw [hmax, max_eq_right hkl] at h
      have hmin : min l k = l := min_eq_left hkl
      have hshift' : T.pl.varpiS lam * T.pl.Ufan lam k (i - 1) ≤ T.pl.Ufan lam k i := by
        have hs := hshift lam lam k (i - 1) le_rfl hlam
        rwa [show i - 1 + 1 = i by omega] at hs
      have hϖlam : w ≤ T.pl.varpiS lam := hwϖ.trans (hϖmono 0 lam (Nat.zero_le _))
      have hUlam : w * T.pl.Ufan lam k (i - 1) ≤ T.pl.Ufan lam k i :=
        (mul_le_mul_of_nonneg_right hϖlam (hFS.U_pos lam k (i - 1) hlam).le).trans hshift'
      refine h.trans (le_trans ?_ (hBlow i hij))
      rw [hmin]
      have hE : T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l ≤
          A * T.pl.psi0 (l + 1) ^ 2 := hA2
      have hUl0 := (hFS.U_pos l k (i - 1) hkl).le
      rcases le_or_gt l lam with hllam | hllam
      · have hU1 : T.pl.Ufan l k (i - 1) ≤
            CM * T.pl.Ufan lam k (i - 1) := hCM l lam k (i - 1) hllam hlam
        have hU2 : w * (C * A * CM * T.pl.Ufan lam k (i - 1)) ≤ C * A * CM * T.pl.Ufan lam k i := by
          calc w * (C * A * CM * T.pl.Ufan lam k (i - 1)) =
                C * A * CM * (w * T.pl.Ufan lam k (i - 1)) := by ring
            _ ≤ C * A * CM * T.pl.Ufan lam k i :=
              mul_le_mul_of_nonneg_left hUlam (mul_nonneg hCA0 hCM0)
        have hψ1 := hψle l
        have step1 : C * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) *
            T.pl.Ufan l k (i - 1) ≤
            T.pl.psi0 (l + 1) * (C * A * CM * T.pl.Ufan lam k (i - 1)) := by
          calc _ ≤ C * (A * T.pl.psi0 (l + 1) ^ 2) * (CM * T.pl.Ufan lam k (i - 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hE hC0) hU1 hUl0
                  (mul_nonneg hC0 (mul_nonneg hA0 (sq_nonneg _)))
            _ = T.pl.psi0 (l + 1) * (T.pl.psi0 (l + 1) *
                (C * A * CM * T.pl.Ufan lam k (i - 1))) := by ring
            _ ≤ T.pl.psi0 (l + 1) * (1 * (C * A * CM * T.pl.Ufan lam k (i - 1))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hψ1
                    (mul_nonneg (mul_nonneg hCA0 hCM0) (hFS.U_pos lam k _ hlam).le)) (hpos l).1.le
            _ = _ := by ring
        refine step1.trans ?_
        have hfin : C * A * CM * T.pl.Ufan lam k (i - 1) ≤ CR * w * T.pl.Ufan lam k i := by
          have h3 : w * (C * A * CM * T.pl.Ufan lam k (i - 1)) ≤
              w * (CR * w * T.pl.Ufan lam k i) := by
            refine hU2.trans ?_
            calc C * A * CM * T.pl.Ufan lam k i ≤
                  CR * w ^ 2 * T.pl.Ufan lam k i := mul_le_mul_of_nonneg_right hK2 hUi
              _ = w * (CR * w * T.pl.Ufan lam k i) := by ring
          exact le_of_mul_le_mul_left h3 hw0
        calc T.pl.psi0 (l + 1) * (C * A * CM * T.pl.Ufan lam k (i - 1)) ≤
              T.pl.psi0 (l + 1) * (CR * w * T.pl.Ufan lam k i) :=
              mul_le_mul_of_nonneg_left hfin (hpos l).1.le
          _ = CR * T.pl.psi0 (l + 1) * w * T.pl.Ufan lam k i := by ring
      · have hsum : T.pl.psi0 (l + 1) * T.pl.Ufan l k (i - 1) ≤
            T.pl.psi0 (lam + 1) * T.pl.Ufan lam k (i - 1) := by
          rw [hcur_eq l k (i - 1) hkl, hcur_eq lam k (i - 1) hlam]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hllam.le)
            (fun m _ _ ↦ (mul_pos (hpos m).1 (pow_pos (hpos m).2.1 _)).le)
        have hψlam := hψle lam
        have step1 : C * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) *
            T.pl.Ufan l k (i - 1) ≤
            C * A * T.pl.psi0 (l + 1) * T.pl.Ufan lam k (i - 1) := by
          calc _ ≤ C * (A * T.pl.psi0 (l + 1) ^ 2) * T.pl.Ufan l k (i - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hC0) hUl0
            _ = C * A * T.pl.psi0 (l + 1) * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (i - 1)) := by ring
            _ ≤ C * A * T.pl.psi0 (l + 1) * (T.pl.psi0 (lam + 1) * T.pl.Ufan lam k (i - 1)) :=
                mul_le_mul_of_nonneg_left hsum (mul_nonneg hCA0 (hpos l).1.le)
            _ ≤ C * A * T.pl.psi0 (l + 1) * (1 * T.pl.Ufan lam k (i - 1)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hψlam (hFS.U_pos lam k _ hlam).le)
                  (mul_nonneg hCA0 (hpos l).1.le)
            _ = _ := by ring
        refine step1.trans ?_
        have hfin : C * A * T.pl.Ufan lam k (i - 1) ≤ CR * w * T.pl.Ufan lam k i := by
          have h3 : w * (C * A * T.pl.Ufan lam k (i - 1)) ≤ w * (CR * w * T.pl.Ufan lam k i) := by
            calc w * (C * A * T.pl.Ufan lam k (i - 1)) =
                  C * A * (w * T.pl.Ufan lam k (i - 1)) := by ring
              _ ≤ C * A * T.pl.Ufan lam k i := mul_le_mul_of_nonneg_left hUlam hCA0
              _ ≤ CR * w ^ 2 * T.pl.Ufan lam k i := mul_le_mul_of_nonneg_right hK3 hUi
              _ = w * (CR * w * T.pl.Ufan lam k i) := by ring
          exact le_of_mul_le_mul_left h3 hw0
        calc C * A * T.pl.psi0 (l + 1) * T.pl.Ufan lam k (i - 1) =
              T.pl.psi0 (l + 1) * (C * A * T.pl.Ufan lam k (i - 1)) := by ring
          _ ≤ T.pl.psi0 (l + 1) * (CR * w * T.pl.Ufan lam k i) :=
            mul_le_mul_of_nonneg_left hfin (hpos l).1.le
          _ = CR * T.pl.psi0 (l + 1) * w * T.pl.Ufan lam k i := by ring
  obtain ⟨hsc, hrows⟩ := sk_rows_ring_aux_transfer (T.nodeRel l) (T.pl.tIn l) a' b' (T.pl.t (k + 1))
      htIn hab hb hsm
    (fun i ↦ CR * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) * T.pl.Ufan lam k i)
      (j + 1) h0 hrow c
  exact ⟨hsc, fun m hm x hx ↦ by have h := hrows m hm x hx; simpa only [mul_assoc] using h⟩

/-- On each stage the centre radius `rc` is at least `r₀/2`, smooth, and has bounded derivatives. -/
private theorem steerG_rows_ring_aux_rhoRows (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) (X : ℕ → ℝ) (hXmono : Monotone X)
    (hxcRows : ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (k : ℕ) (a' b' : ℝ) (ha : T.pl.t k < a') (hab : a' < b') (hb : b' < T.pl.t (k + 1)) :
    (∀ s ∈ Icc a' b', 0 < s ∧ s < T.pl.Tstar ∧ ‖T.xc s‖ ≤ g.r₀ / 2 ∧ g.r₀ / 2 ≤ g.rc T.xc s) ∧
    ContDiffOn ℝ ∞ (fun s ↦ g.rc T.xc s) (Icc a' b') ∧
    ∀ m ≤ j + 1, ∀ x ∈ Icc a' b', |iteratedDerivWithin m (fun s ↦ g.rc T.xc s) (Icc a' b') x| ≤
      g.r₀ + X (j + 1) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr0 := g.r₀_pos
  have htk0 : 0 ≤ T.pl.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rwa [hSF.t_zero] at this
  have ha0 : 0 < a' := lt_of_le_of_lt htk0 ha
  have htk1 : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hnear := (node_near_ring NStar Cr Cg thr4 Kc hKc hNring hΘ.cg T hT).2
  have hmemT : ∀ s ∈ Icc a' b', s ∈ Ico 0 T.pl.Tstar :=
    fun s hs ↦ ⟨ha0.le.trans hs.1, lt_of_le_of_lt hs.2 (hb.trans htk1)⟩
  have hfacts : ∀ s ∈ Icc a' b', 0 < s ∧ s < T.pl.Tstar ∧ ‖T.xc s‖ ≤ g.r₀ / 2 ∧
      g.r₀ / 2 ≤ g.rc T.xc s := by
    intro s hs
    have h := (hnear s (hmemT s hs)).1
    have hxc : ‖T.xc s‖ ≤ g.r₀ / 2 := h.trans (by nlinarith)
    refine ⟨lt_of_lt_of_le ha0 hs.1, (hmemT s hs).2, hxc, ?_⟩
    have h1 : |T.xc s 1| ≤ ‖T.xc s‖ := by
      have h := PiLp.norm_apply_le (T.xc s) 1; rwa [Real.norm_eq_abs] at h
    change g.r₀ / 2 ≤ g.rad (T.xc s)
    rw [steerG_rows_ring_aux_rad]
    have := neg_abs_le (T.xc s 1)
    linarith
  have hxcS : ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))) := hΘ.xc.mono fun u hu ↦
      ⟨hu.1, lt_of_le_of_lt hu.2 htk1⟩
  obtain ⟨hsc, hrows⟩ := sk_rows_ring_aux_transfer T.xc 0 a' b' (T.pl.t (k + 1)) ha0 hab hb hxcS
      (fun _ ↦ X (j + 1)) (j + 1)
    (fun x hx ↦ by
      have h := hxcRows 0 (Nat.zero_le _) x (hmemT x hx)
      rw [iteratedDerivWithin_zero] at h
      exact h.trans (hXmono (Nat.zero_le _)))
    (fun i _ hin x hx ↦ (hxcRows i hin x (hmemT x hx)).trans (hXmono hin)) 1
  have heq : (fun s ↦ g.rc T.xc s) = fun s ↦ g.r₀ + T.xc s 1 := by
    funext s; exact steerG_rows_ring_aux_rad g (T.xc s)
  rw [heq]
  refine ⟨hfacts, contDiffOn_const.add hsc, fun m hm x hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · subst h0
    rw [iteratedDerivWithin_zero]
    have h := hrows 0 (Nat.zero_le _) x hx
    rw [iteratedDerivWithin_zero] at h
    have := abs_le.1 h
    rw [abs_le]; constructor <;> linarith
  · rw [iteratedDerivWithin_const_add hmpos]
    exact (hrows m hm x hx).trans (by linarith)

/-- The relative node position stays below `10⁻¹³`. -/
private theorem steerG_rows_ring_aux_small (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (l : ℕ) (hl : 1 ≤ l) :
    ∀ s ∈ Ico (T.pl.tIn l) T.pl.Tstar, ‖T.nodeRel l s‖ ≤ 1 / 10000000000000 := by
  intro s hs
  have h := nodeVelW2_prefix_dist1 NStar Cr Cg T hT l hl s hs
  obtain ⟨hNe, -, -, hgauge, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle l hl
  obtain ⟨h100, -, -, hlogmono, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  set N : ℝ := T.pl.N l
  have hβ : T.betaL l = (T.pl.P l).β := rfl
  have hβ0 : 0 < (T.pl.P l).β := (T.pl.P l).β_pos
  have hβle : (T.pl.P l).β ≤ 1 / 80 := (T.pl.P l).β_le
  have he1 : 1 < Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hN1 : 1 ≤ N := le_trans he1.le hNe
  have hN0 : 0 < N := by linarith
  have hlog : 100 ≤ Real.log N := h100.trans (hlogmono 1 l le_rfl hl)
  have hNexp : Real.exp 100 ≤ N := by rwa [← Real.le_log_iff_exp_le hN0]
  have h1 : N ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l ≤ N ^ (-(1 : ℝ)) := by
    calc N ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l ≤
          N ^ (-2 + 2 * T.betaL l) * N ^ ((T.pl.P l).β / 4) :=
          mul_le_mul_of_nonneg_left hgauge (Real.rpow_nonneg hN0.le _)
      _ = N ^ (-2 + 2 * (T.pl.P l).β + (T.pl.P l).β / 4) := by rw [← Real.rpow_add hN0, hβ]
      _ ≤ N ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h2 : N ^ (-(1 : ℝ)) ≤ (Real.exp 100)⁻¹ := by
    rw [Real.rpow_neg hN0.le, Real.rpow_one]
    exact inv_anti₀ (Real.exp_pos 100) hNexp
  have h3 : (Real.exp 100)⁻¹ ≤ 1 / 10000000000000 := by cega
  linarith

/-- `ψ₀(L + 1) varpiS L ≤ ψ₀(2) varpiS 1`. -/
private theorem steerG_rows_ring_aux_seed (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    ∀ L, 1 ≤ L → T.pl.psi0 (L + 1) * T.pl.varpiS L ≤ T.pl.psi0 2 * T.pl.varpiS 1 := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (hFS.xi_decr n hn).trans ih

/-- The entries of the steering field `steerG` are at most `10⁻¹²` and have weighted bound
`C ψ₀ varpiS` for the fan weights `Ufan` on each stage. -/
theorem steerG_rows_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (X : ℕ → ℝ) (hX0 : ∀ i, 0 ≤ X i) (hXmono : Monotone X)
    (hxcRows : ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc a' b') ∧
        (∀ s ∈ Icc a' b', ∀ i₁ j₁ : Fin 2, |inner ℝ (e i₁) ((steerG η T l s) (e j₁))| ≤ 1e-12) ∧
        ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (j + 1)
          (fun s ↦ inner ℝ (e i₁) ((steerG η T l s) (e j₁))) (Icc a' b') := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨_, hϖmono, hpos, -, -, ⟨CU, hCU⟩, -, -, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨CR, hCR0, hR⟩ := steerG_rows_ring_aux_relRows NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hsiteRows
  have hseed := steerG_rows_ring_aux_seed NStar Cr Cg T hT
  have hr0 := g.r₀_pos
  have hr4 := g.four_le_r₀
  have hR1 := g.one_le_R₀
  obtain ⟨hD, hrun⟩ := hT.run 1 le_rfl
  have hst : T.SteerAlongRun η (T.pl.t (1 + 1)) := hrun.steering
  obtain ⟨hcut, -⟩ := hst
  have hKpos : 0 < CU := (hCU 0 0 le_rfl).K_pos
  have hϖ0 : 0 < T.pl.varpiS 0 := (hpos 0).2.1
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = min 1 (T.pl.varpiS 0) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwdef]; exact lt_min one_pos hϖ0
  have hw1 : w ≤ 1 := by rw [hwdef]; exact min_le_left _ _
  have hwϖ : w ≤ T.pl.varpiS 0 := by rw [hwdef]; exact min_le_right _ _
  have hWfl : ∀ lam k m, lam ≤ k → m ≤ j + 1 → w ^ (j + 1) ≤ T.pl.Ufan lam k m := by
    intro lam k m hlk hm
    calc w ^ (j + 1) ≤ w ^ m := pow_le_pow_of_le_one hw0.le hw1 hm
      _ ≤ T.pl.varpiS lam ^ m :=
        pow_le_pow_left₀ hw0.le (hwϖ.trans (hϖmono 0 lam (Nat.zero_le _))) m
      _ ≤ T.pl.Ufan lam k m := hFS.U_own lam k m hlk
  have hW0 : ∀ lam k, lam ≤ k → 1 ≤ T.pl.Ufan lam k 0 := fun lam k hlk ↦ by
    have := hFS.U_own lam k 0 hlk; rwa [pow_zero] at this
  obtain ⟨Fρ, hFρ⟩ : ∃ F : ℝ, F = (g.r₀ + X (j + 1)) / w ^ (j + 1) := ⟨_, rfl⟩
  obtain ⟨Fn, hFn⟩ : ∃ F : ℝ, F = CR * (T.pl.psi0 2 * T.pl.varpiS 1) := ⟨_, rfl⟩
  have hFρ0 : 0 ≤ Fρ := by
    rw [hFρ]; exact div_nonneg (by linarith [hX0 (j + 1)]) (pow_nonneg hw0.le _)
  obtain ⟨Rq, hRq0, hRq⟩ :=
    SolutionConstruction.fan_weight_inv CU (Fρ + Fn) (g.r₀ / 4) (by positivity) (j + 1)
  obtain ⟨F2, hF2⟩ : ∃ F : ℝ, F = 2 ^ (j + 1) * CU * (2 ^ (j + 1) * CU * Fρ * Rq) * Rq := ⟨_, rfl⟩
  have hF20 : 0 ≤ F2 := by rw [hF2]; positivity
  refine ⟨(2 ^ (j + 1) * CU * Rq + 2 ^ (j + 1) * CU * F2) * CR, by positivity, ?_⟩
  intro k hk lam hlam a' b' ha hab hb l hl1 hlk hman
  obtain ⟨hfacts, hρC, hρrows⟩ :=
    steerG_rows_ring_aux_rhoRows NStar Cr Cg K hK χ₀ hχ η T hT hΘ j X hXmono hxcRows k
        a' b' ha hab hb
  have hn := fun c ↦ hR k hk lam hlam a' b' ha hab hb l hl1 hlk hman c
  have hW : Kit.Weight.SubMult CU (fun m ↦ T.pl.Ufan lam k m) := hCU lam k hlam
  have hW0' : 1 ≤ T.pl.Ufan lam k 0 := hW0 lam k hlam
  have htInk : T.pl.tIn l ≤ T.pl.t k := by
    change T.pl.t (l - 1) ≤ T.pl.t k; exact hSF.t_strictMono.monotone (by omega)
  have hsmall0 : ∀ s ∈ Icc a' b', ‖T.nodeRel l s‖ ≤ 1 / 10000000000000 := fun s hs ↦
    steerG_rows_ring_aux_small NStar Cr Cg K hK χ₀ hχ η T hT hΘ l hl1 s
      ⟨htInk.trans (ha.le.trans hs.1), (hfacts s hs).2.1⟩
  have hsmall : ∀ s ∈ Icc a' b', ‖T.nodeRel l s‖ < 1 / 2 := fun s hs ↦ by
    have := hsmall0 s hs; linarith
  have hsmallR : ∀ s ∈ Icc a' b', ‖T.nodeRel l s‖ < g.R₀ / 2 := fun s hs ↦ by
    have := hsmall s hs; linarith
  have hL1 : 1 ≤ min l k := le_min hl1 hk
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = CR * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by
    rw [hεdef]; exact mul_nonneg (mul_nonneg hCR0 (hpos _).1.le) (hpos _).2.1.le
  have hεFn : ε ≤ Fn := by
    rw [hεdef, hFn, mul_assoc]; exact mul_le_mul_of_nonneg_left (hseed _ hL1) hCR0
  have hnC : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ T.nodeRel l s c) (Icc a' b') := fun c ↦ (hn c).1
  have hnB : ∀ c : Fin 2, Kit.Weight.Bdd ε (fun m ↦ T.pl.Ufan lam k m) (j + 1)
      (fun s ↦ T.nodeRel l s c) (Icc a' b') :=
    fun c ↦ by rw [hεdef]; exact (hn c).2
  have hn1B' : Kit.Weight.Bdd Fn (fun m ↦ T.pl.Ufan lam k m) (j + 1)
      (fun s ↦ T.nodeRel l s 1) (Icc a' b') :=
    (hnB 1).mono le_rfl hεFn hW
  have hρB : Kit.Weight.Bdd Fρ (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun s ↦ g.rc T.xc s)
      (Icc a' b') := by
    intro m hm x hx
    refine (hρrows m hm x hx).trans ?_
    rw [hFρ, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hw0 _)]
    exact mul_le_mul_of_nonneg_left (hWfl lam k m hlam hm) (by linarith [hX0 (j + 1)])
  have hofle : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') →
      ContDiffOn ℝ ((j + 1 : ℕ) : ℕ∞) f (Icc a' b') :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  have huC : ContDiffOn ℝ ∞ (fun s ↦ g.rc T.xc s + T.nodeRel l s 1) (Icc a' b') := hρC.add (hnC 1)
  have huB : Kit.Weight.Bdd (Fρ + Fn) (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun s ↦
      g.rc T.xc s + T.nodeRel l s 1) (Icc a' b') :=
    Kit.Weight.Bdd.add hab (hofle hρC) (hofle (hnC 1)) hρB hn1B'
  have hulow : ∀ s ∈ Icc a' b', g.r₀ / 4 ≤ g.rc T.xc s + T.nodeRel l s 1 := by
    intro s hs
    have h1 : |T.nodeRel l s 1| ≤ ‖T.nodeRel l s‖ := by
      have h := PiLp.norm_apply_le (T.nodeRel l s) 1; rwa [Real.norm_eq_abs] at h
    have := neg_abs_le (T.nodeRel l s 1)
    have := hsmall s hs
    have := (hfacts s hs).2.2.2
    linarith
  have hune : ∀ s ∈ Icc a' b', g.rc T.xc s + T.nodeRel l s 1 ≠ 0 := fun s hs ↦ by
    have := hulow s hs; linarith
  have hqC : ContDiffOn ℝ ∞ (fun s ↦ (g.rc T.xc s + T.nodeRel l s 1)⁻¹) (Icc a' b') := huC.inv hune
  have hqB : Kit.Weight.Bdd Rq (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun s ↦
      (g.rc T.xc s + T.nodeRel l s 1)⁻¹) (Icc a' b') :=
    hRq _ hW hW0' a' b' hab _ huC (fun x hx ↦ by
      rw [abs_of_pos (by have := hulow x hx; linarith)]; exact hulow x hx) huB
  have hP1C : ContDiffOn ℝ ∞ (fun s ↦ T.nodeRel l s 1 * (g.rc T.xc s + T.nodeRel l s 1)⁻¹)
      (Icc a' b') := (hnC 1).mul hqC
  have hP1B : Kit.Weight.Bdd (2 ^ (j + 1) * CU * ε * Rq) (fun m ↦ T.pl.Ufan lam k m) (j + 1)
      (fun s ↦ T.nodeRel l s 1 * (g.rc T.xc s + T.nodeRel l s 1)⁻¹) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hofle (hnC 1)) (hofle hqC) (hnB 1) hqB
  have hρqC : ContDiffOn ℝ ∞ (fun s ↦ g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹)
      (Icc a' b') := hρC.mul hqC
  have hρqB : Kit.Weight.Bdd (2 ^ (j + 1) * CU * Fρ * Rq) (fun m ↦ T.pl.Ufan lam k m) (j + 1)
      (fun s ↦ g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hofle hρC) (hofle hqC) hρB hqB
  have hρqqC : ContDiffOn ℝ ∞ (fun s ↦
      g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * (g.rc T.xc s + T.nodeRel l s 1)⁻¹)
      (Icc a' b') :=
    hρqC.mul hqC
  have hρqqB : Kit.Weight.Bdd F2 (fun m ↦ T.pl.Ufan lam k m) (j + 1)
      (fun s ↦ g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * (g.rc T.xc s + T.nodeRel l s 1)⁻¹)
        (Icc a' b') := by
    rw [hF2]; exact Kit.Weight.Bdd.mul hab hW (hofle hρqC) (hofle hqC) hρqB hqB
  have hP2C : ∀ c : Fin 2, ContDiffOn ℝ ∞
      (fun s ↦ g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ *
        (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * T.nodeRel l s c) (Icc a' b') :=
    fun c ↦ hρqqC.mul (hnC c)
  have hP2B : ∀ c : Fin 2, Kit.Weight.Bdd (2 ^ (j + 1) * CU * F2 * ε)
      (fun m ↦ T.pl.Ufan lam k m) (j + 1)
      (fun s ↦ g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ *
        (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * T.nodeRel l s c) (Icc a' b') :=
    fun c ↦ Kit.Weight.Bdd.mul hab hW (hofle hρqqC) (hofle (hnC c)) hρqqB (hnB c)
  have hG : ∀ (c₁ c₂ : ℝ), |c₁| ≤ 1 → |c₂| ≤ 1 → ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦
        (c₁ * (T.nodeRel l s 1 * (g.rc T.xc s + T.nodeRel l s 1)⁻¹) +
          c₂ * (g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ *
            (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * T.nodeRel l s c))) (Icc a' b') ∧
      Kit.Weight.Bdd ((2 ^ (j + 1) * CU * Rq + 2 ^ (j + 1) * CU * F2) * CR *
          T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k)) (fun m ↦ T.pl.Ufan lam k m) (j + 1)
        (fun s ↦
          (c₁ * (T.nodeRel l s 1 * (g.rc T.xc s + T.nodeRel l s 1)⁻¹) +
            c₂ * (g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ *
              (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * T.nodeRel l s c))) (Icc a' b') := by
    intro c₁ c₂ hc₁ hc₂ c
    have hsC : ContDiffOn ℝ ∞ (fun s ↦ c₁ * (T.nodeRel l s 1 * (g.rc T.xc s + T.nodeRel l s 1)⁻¹) +
        c₂ * (g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ *
          (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * T.nodeRel l s c)) (Icc a' b') :=
      (contDiffOn_const.mul hP1C).add (contDiffOn_const.mul (hP2C c))
    have h1 := Kit.Weight.Bdd.const_mul hab c₁ (hofle hP1C) hP1B
    have h2 := Kit.Weight.Bdd.const_mul hab c₂ (hofle (hP2C c)) (hP2B c)
    have hs := Kit.Weight.Bdd.add hab (hofle (contDiffOn_const.mul hP1C))
        (hofle (contDiffOn_const.mul (hP2C c))) h1 h2
    refine ⟨hsC, hs.mono le_rfl ?_ hW⟩
    have hA : |c₁| * (2 ^ (j + 1) * CU * ε * Rq) ≤ 2 ^ (j + 1) * CU * Rq * ε := by
      have : 0 ≤ 2 ^ (j + 1) * CU * Rq * ε := by positivity
      nlinarith [abs_nonneg c₁]
    have hB : |c₂| * (2 ^ (j + 1) * CU * F2 * ε) ≤ 2 ^ (j + 1) * CU * F2 * ε := by
      have : 0 ≤ 2 ^ (j + 1) * CU * F2 * ε := by positivity
      nlinarith [abs_nonneg c₂]
    calc |c₁| * (2 ^ (j + 1) * CU * ε * Rq) + |c₂| * (2 ^ (j + 1) * CU * F2 * ε)
        ≤ 2 ^ (j + 1) * CU * Rq * ε + 2 ^ (j + 1) * CU * F2 * ε := add_le_add hA hB
      _ = (2 ^ (j + 1) * CU * Rq + 2 ^ (j + 1) * CU * F2) * CR *
          T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := by rw [hεdef]; ring
  have hent : ∀ s ∈ Icc a' b', ∀ i₁ j₁ : Fin 2, inner ℝ (e i₁) ((steerG η T l s) (e j₁)) =
      ((g.rc T.xc s / (g.rc T.xc s + T.nodeRel l s 1) - 1) * inner ℝ (e i₁) (perp (e j₁)) +
        (-(g.rc T.xc s / (g.rc T.xc s + T.nodeRel l s 1) ^ 2)) * (e j₁) 1 * (perp (T.nodeRel l s))
          i₁) := fun s hs i₁ j₁ ↦
    (steerG_rows_ring_aux_entry η hcut T l s (hfacts s hs).2.2.1 (hsmallR s hs) i₁ j₁).2
  have hJ : inner ℝ (e 0) (perp (e 0)) = (0 : ℝ) ∧ inner ℝ (e 1) (perp (e 0)) = (1 : ℝ) ∧
      inner ℝ (e 0) (perp (e 1)) = (-1 : ℝ) ∧
      inner ℝ (e 1) (perp (e 1)) = (0 : ℝ) ∧ (e 0 : R2) 1 = 0 ∧ (e 1 : R2) 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [perp, e, EuclideanSpace.inner_single_left]
  have hperp : ∀ v : R2, (perp v) 0 = -v 1 ∧ (perp v) 1 = v 0 := fun v ↦ by
    constructor <;> simp [perp, e]
  obtain ⟨hJ00, hJ10, hJ01, hJ11, he0, he1⟩ := hJ
  have hnV : ContDiffOn ℝ ∞ (T.nodeRel l) (Icc a' b') := by fun_prop
  have hMC : ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc a' b') := by
    have hu2 : ∀ s ∈ Icc a' b', (g.rc T.xc s + T.nodeRel l s 1) ^ 2 ≠ 0 :=
      fun s hs ↦ pow_ne_zero 2 (hune s hs)
    have ha1 : ContDiffOn ℝ ∞ (fun s ↦ g.rc T.xc s / (g.rc T.xc s + T.nodeRel l s 1)) (Icc a' b') :=
      hρC.div huC hune
    have ha2 : ContDiffOn ℝ ∞ (fun s ↦
        -(g.rc T.xc s / (g.rc T.xc s + T.nodeRel l s 1) ^ 2)) (Icc a' b') :=
      (hρC.div (huC.pow 2) hu2).neg
    have hL : ContDiffOn ℝ ∞ (fun s ↦ (-(g.rc T.xc s / (g.rc T.xc s + T.nodeRel l s 1) ^ 2)) •
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) (Icc a' b') := ha2.smul contDiffOn_const
    have hv : ContDiffOn ℝ ∞ (fun s ↦ (Jop : R2 →L[ℝ] R2) (T.nodeRel l s)) (Icc a' b') :=
      (Jop : R2 →L[ℝ] R2).contDiff.comp_contDiffOn hnV
    have hSR : ContDiffOn ℝ ∞ (fun s ↦ ((-(g.rc T.xc s / (g.rc T.xc s + T.nodeRel l s 1) ^ 2)) •
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)).smulRight ((Jop : R2 →L[ℝ] R2)
          (T.nodeRel l s))) (Icc a' b') :=
      (ContinuousLinearMap.smulRightL ℝ R2 R2).isBoundedBilinearMap.contDiff.comp₂_contDiffOn hL hv
    have hform : ContDiffOn ℝ ∞ (fun s ↦
        ((g.rc T.xc s / (g.rc T.xc s + T.nodeRel l s 1)) • (Jop : R2 →L[ℝ] R2) +
          ((-(g.rc T.xc s / (g.rc T.xc s + T.nodeRel l s 1) ^ 2)) •
            (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)).smulRight
            ((Jop : R2 →L[ℝ] R2) (T.nodeRel l s)) - (Jop : R2 →L[ℝ] R2))) (Icc a' b') :=
      ((ha1.smul contDiffOn_const).add hSR).sub contDiffOn_const
    refine hform.congr (fun s hs ↦ ?_)
    change fderiv ℝ (vStUnit η T s) (T.nodeRel l s) - (Jop : R2 →L[ℝ] R2) = _
    rw [(steerG_rows_ring_aux_core η hcut T s (hfacts s hs).2.2.1 _ (hsmallR s hs)).2]
  have hrep : ∀ i₁ j₁ : Fin 2, ∃ (c₁ c₂ : ℝ) (c : Fin 2), |c₁| ≤ 1 ∧ |c₂| ≤ 1 ∧
      EqOn (fun s ↦ inner ℝ (e i₁) ((steerG η T l s) (e j₁)))
        (fun s ↦
          (c₁ * (T.nodeRel l s 1 * (g.rc T.xc s + T.nodeRel l s 1)⁻¹) +
            c₂ * (g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ *
              (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * T.nodeRel l s c)))
        (Icc a' b') := by
    intro i₁ j₁
    obtain rfl | rfl : i₁ = 0 ∨ i₁ = 1 := by fin_cases i₁ <;> simp
    · obtain rfl | rfl : j₁ = 0 ∨ j₁ = 1 := by fin_cases j₁ <;> simp
      · refine ⟨0, 0, 0, by norm_num, by norm_num, fun s hs ↦ ?_⟩
        simp only
        rw [hent s hs, hJ00, he0]; ring
      · refine ⟨1, 1, 1, by norm_num, by norm_num, fun s hs ↦ ?_⟩
        simp only
        rw [hent s hs, hJ01, he1, (hperp _).1]
        have hu := hune s hs
        field_simp
        ring
    · obtain rfl | rfl : j₁ = 0 ∨ j₁ = 1 := by fin_cases j₁ <;> simp
      · refine ⟨-1, 0, 0, by norm_num, by norm_num, fun s hs ↦ ?_⟩
        simp only
        rw [hent s hs, hJ10, he0]
        have hu := hune s hs
        field_simp
        ring
      · refine ⟨0, -1, 0, by norm_num, by norm_num, fun s hs ↦ ?_⟩
        simp only
        rw [hent s hs, hJ11, he1, (hperp _).2]
        have hu := hune s hs
        field_simp
        ring
  have hord0 : ∀ s ∈ Icc a' b', ∀ i₁ j₁ : Fin 2,
      |inner ℝ (e i₁) ((steerG η T l s) (e j₁))| ≤ 1e-12 := by
    intro s hs i₁ j₁
    obtain ⟨c₁, c₂, c, hc₁, hc₂, heq⟩ := hrep i₁ j₁
    have heqs := heq hs
    simp only at heqs
    rw [heqs]
    have hnn := hsmall0 s hs
    have hcomp : ∀ c' : Fin 2, |T.nodeRel l s c'| ≤ ‖T.nodeRel l s‖ := fun c' ↦ by
      have h := PiLp.norm_apply_le (T.nodeRel l s) c'; rwa [Real.norm_eq_abs] at h
    have hn1 := (hcomp 1).trans hnn
    have hnc := (hcomp c).trans hnn
    have hρ2 : 2 ≤ g.rc T.xc s := le_trans (by linarith) (hfacts s hs).2.2.2
    have hu1 : 1 ≤ g.rc T.xc s + T.nodeRel l s 1 := le_trans (by linarith) (hulow s hs)
    have hu0 : 0 < g.rc T.xc s + T.nodeRel l s 1 := by linarith
    have hq0 : 0 < (g.rc T.xc s + T.nodeRel l s 1)⁻¹ := inv_pos.2 hu0
    have hq1 : (g.rc T.xc s + T.nodeRel l s 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
    have hρ0 : 0 < g.rc T.xc s := by linarith
    have hρq : g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hu0]
      have := neg_abs_le (T.nodeRel l s 1)
      linarith
    have e1 : |c₁ * (T.nodeRel l s 1 * (g.rc T.xc s + T.nodeRel l s 1)⁻¹)| ≤
        1 / 10000000000000 := by
      rw [abs_mul, abs_mul, abs_of_pos hq0]
      calc |c₁| * (|T.nodeRel l s 1| * (g.rc T.xc s + T.nodeRel l s 1)⁻¹) ≤
            1 * (1 / 10000000000000 * 1) :=
            mul_le_mul hc₁ (mul_le_mul hn1 hq1 hq0.le (by norm_num))
              (mul_nonneg (abs_nonneg _) hq0.le) zero_le_one
        _ = 1 / 10000000000000 := by ring
    have e2 : |c₂ * (g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ *
        (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * T.nodeRel l s c)| ≤
        2 / 10000000000000 := by
      rw [abs_mul]
      have hin : |g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ *
          (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * T.nodeRel l s c| ≤ 2 * 1 * (1 / 10000000000000) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hρ0.le hq0.le) hq0.le)]
        exact mul_le_mul (mul_le_mul hρq hq1 hq0.le (by norm_num)) hnc (abs_nonneg _) (by norm_num)
      calc |c₂| * |g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ *
            (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * T.nodeRel l s c|
          ≤ 1 * (2 * 1 * (1 / 10000000000000)) := mul_le_mul hc₂ hin (abs_nonneg _) zero_le_one
        _ = 2 / 10000000000000 := by ring
    have := abs_add_le (c₁ * (T.nodeRel l s 1 * (g.rc T.xc s + T.nodeRel l s 1)⁻¹))
      (c₂ * (g.rc T.xc s * (g.rc T.xc s + T.nodeRel l s 1)⁻¹ *
        (g.rc T.xc s + T.nodeRel l s 1)⁻¹ * T.nodeRel l s c))
    have h6 : (1e-12 : ℝ) = 1 / 1000000000000 := by norm_num
    rw [h6]
    linarith
  refine ⟨hMC, hord0, fun i₁ j₁ ↦ ?_⟩
  obtain ⟨c₁, c₂, c, hc₁, hc₂, heq⟩ := hrep i₁ j₁
  obtain ⟨-, hGB⟩ := hG c₁ c₂ hc₁ hc₂ c
  intro m hm x hx
  rw [iteratedDerivWithin_congr heq hx]
  exact hGB m hm x hx

end SolutionConstruction
end Ring
end EulerBlowup
