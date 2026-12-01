/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import EulerBlowup.Evolution.PDE.JetRows
import CAS.CEGA
public import EulerBlowup.Evolution.PDE.ParkedRows
import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.AngleFan
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Rat.Cast.OfScientific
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
import Mathlib.Topology.Sheaves.Init

/-!
# The row context and the child at the end of a stage

We define the threshold `thr4RingOf`, the node row bound `NodeRowsBound` and the row context
`RowCtx` that the later modules use, and prove the linear system by which the child grows in the
free window (`childR_window_kinematics`). From a stage run whose records hold to the end of the
stage, the layers up to the child are built and the child parks with its growth bounds
(`theoremHR_child`). We also bound the lifetime of the layers of the chain step (`sigma_life_le`,
`era_le_two_log_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- Frequency threshold of the ring stage at exponent `β`: the larger of the threshold `NthrRingOf`
and the threshold chosen by `Layer.cnorm_good_forces_le_ring`. -/
@[expose] def thr4RingOf (g : RingGeom) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (Pr : Profiles)
    (Cg : ℝ → ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) : ℝ :=
  max (NthrRingOf g K hK Pr β (Cg β) χ₀ hχ)
    (Classical.choose (Layer.cnorm_good_forces_le_ring g K hK Pr β (max (Cg β) 0)
      (le_max_right (Cg β) 0)))

/-- A frequency `N` above `thr4RingOf β` is above both thresholds that make it up. -/
theorem thr4RingOf_spec (g : RingGeom) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (Pr : Profiles)
    (Cg : ℝ → ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (β N : ℝ) (h : thr4RingOf g K hK Pr Cg χ₀ hχ β ≤ N) :
    NthrRingOf g K hK Pr β (Cg β) χ₀ hχ ≤ N ∧
    Classical.choose (Layer.cnorm_good_forces_le_ring g K hK Pr β (max (Cg β) 0)
      (le_max_right (Cg β) 0)) ≤ N := by
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- The rotation `Frame.rotJ` agrees with `perp` on `R2`. -/
theorem base_nodeline_offset_le_aux_rotJ (x : R2) : Frame.rotJ x = perp x := by
  ext i
  fin_cases i <;> simp [Frame.rotJ, perp, e]

/-- The second coordinate of `perp v` is the first coordinate of `v`. -/
theorem base_nodeline_offset_le_aux_perp_apply1 (v : R2) : (perp v) 1 = v 0 := by
  simp [perp, e]

/-- Points within `R₀ / 2` of the origin have positive ring radius `g.rad x`. -/
theorem conjFactor_eq_exp_imu_s_cyl_7_aux_rad_pos (g : RingGeom) (x : R2) (hx : ‖x‖ ≤ g.R₀ / 2) :
    0 < g.rad x := by
  have h1 : |x 1| ≤ ‖x‖ := by
    have h := PiLp.norm_apply_le x 1
    rwa [Real.norm_eq_abs] at h
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have := (abs_le.mp h1).1
  change 0 < g.r₀ + x 1; linarith

/-- If node `m` moves with the layer velocity and keeps a positive ring radius on `[tIn m, τ]`, then
the conjugation factor equals `exp (imu s)`, the exponential of the accumulated stretching of the
node background. -/
theorem conjFactor_eq_exp_imu_s_cyl_7_aux_core {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (m : ℕ) (τ : ℝ)
    (htIn0 : 0 ≤ T'.pl.tIn m) (hlt : T'.pl.tIn m < τ)
    (hnode : ∀ u ∈ Icc (T'.pl.tIn m) τ,
      HasDerivWithinAt (T'.node m) (T'.Vlt m u (T'.nodeRel m u)) (Icc (T'.pl.tIn m) τ) u)
    (hvcont : ContinuousOn (fun u ↦ T'.Vlt m u (T'.nodeRel m u)) (Icc (T'.pl.tIn m) τ))
    (hrad : ∀ u ∈ Icc (T'.pl.tIn m) τ, 0 < g.rad (T'.node m u)) :
    ∀ s ∈ Icc (T'.pl.tIn m) τ, T'.conjFactor m s = Real.exp ((T'.nbg m τ).imu s) := by
  set Fr : ℝ → ℝ := fun u ↦ (T'.Vlt m u (T'.nodeRel m u)) 1 / g.rad (T'.node m u)
  have hnd : ∀ u ∈ Ioo (T'.pl.tIn m) τ, HasDerivAt (T'.node m) (T'.Vlt m u (T'.nodeRel m u)) u :=
    fun u hu ↦
    (hnode u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hmu : ∀ u ∈ Ioo (T'.pl.tIn m) τ, (T'.nbg m τ).mu u = Fr u := by
    intro u hu
    have hxc : (T'.nbg m τ).xc =ᶠ[𝓝 u] T'.node m := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu'
      change T'.node m (max (min u' τ) (T'.pl.tIn m)) +
          (u' - max (min u' τ) (T'.pl.tIn m)) •
            derivWithin (T'.node m) (Icc (T'.pl.tIn m) τ) (max (min u' τ) (T'.pl.tIn m)) =
              T'.node m u'
      rw [min_eq_left hu'.2.le, max_eq_left hu'.1.le, sub_self, zero_smul, add_zero]
    have hxcu : (T'.nbg m τ).xc u = T'.node m u := hxc.self_of_nhds
    have hdw : derivWithin (T'.nbg m τ).xc (Ici 0) u = T'.Vlt m u (T'.nodeRel m u) := by
      rw [(hxc.filter_mono nhdsWithin_le_nhds).derivWithin_eq hxcu]
      exact (hnd u hu).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 u (htIn0.trans hu.1.le))
    change (derivWithin (T'.nbg m τ).xc (Ici 0) u) 1 / g.rad ((T'.nbg m τ).xc u) = Fr u
    rw [hdw, hxcu]
  set φ : ℝ → ℝ := fun u ↦ Real.log (g.rad (T'.node m u))
  have hφ' : ∀ u ∈ Ioo (T'.pl.tIn m) τ, HasDerivAt φ (Fr u) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun u ↦ g.rad (T'.node m u)) ((T'.Vlt m u (T'.nodeRel m u)) 1) u := by
      change HasDerivAt (fun u ↦ g.r₀ + (T'.node m u) 1) _ u
      exact (((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt u (hnd u hu))).const_add
          g.r₀
    exact h1.log (hrad u ⟨hu.1.le, hu.2.le⟩).ne'
  have hnodec : ContinuousOn (T'.node m) (Icc (T'.pl.tIn m) τ) :=
    fun u hu ↦ (hnode u hu).continuousWithinAt
  have hradc : ContinuousOn (fun u ↦ g.rad (T'.node m u)) (Icc (T'.pl.tIn m) τ) := by
    change ContinuousOn (fun u ↦ g.r₀ + (T'.node m u) 1) _
    exact continuousOn_const.add
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hnodec)
  have hφc : ContinuousOn φ (Icc (T'.pl.tIn m) τ) := hradc.log fun u hu ↦ (hrad u hu).ne'
  have hFrc : ContinuousOn Fr (Icc (T'.pl.tIn m) τ) :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hvcont).div hradc fun u hu ↦
      (hrad u hu).ne'
  have hid : ∀ t ∈ Ioc (T'.pl.tIn m) τ, (T'.nbg m τ).imu t = φ t - φ (T'.pl.tIn m) := by
    intro t ht
    have hint : IntervalIntegrable Fr MeasureTheory.volume (T'.pl.tIn m) t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1.le (hFrc.mono (Icc_subset_Icc_right ht.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
      (hφc.mono (Icc_subset_Icc_right ht.2)) (fun u hu ↦ hφ' u ⟨hu.1, hu.2.trans_le ht.2⟩) hint
    change (∫ s in (T'.nbg m τ).tIn..t, (T'.nbg m τ).mu s) = φ t - φ (T'.pl.tIn m)
    rw [← hftc]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ({τ}ᶜ : Set ℝ) ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [hae] with u hu hmem
    have hu' : u ∈ Ioc (T'.pl.tIn m) t := by
      change u ∈ Set.uIoc (T'.pl.tIn m) t at hmem
      rwa [uIoc_of_le ht.1.le] at hmem
    have huτ : u ≠ τ := hu
    exact hmu u ⟨hu'.1, lt_of_le_of_ne (hu'.2.trans ht.2) huτ⟩
  intro s hs
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · rw [← h0]
    change g.rad (T'.node m (T'.pl.tIn m)) / g.rad (T'.node m (T'.pl.tIn m)) =
        Real.exp (∫ u in (T'.nbg m τ).tIn..(T'.pl.tIn m), (T'.nbg m τ).mu u)
    rw [div_self (hrad _ ⟨le_rfl, hlt.le⟩).ne']
    change (1 : ℝ) = Real.exp (∫ u in (T'.pl.tIn m)..(T'.pl.tIn m), (T'.nbg m τ).mu u)
    rw [intervalIntegral.integral_same, Real.exp_zero]
  · rw [hid s ⟨hpos, hs.2⟩, Real.exp_sub, Real.exp_log (hrad s hs),
        Real.exp_log (hrad _ ⟨le_rfl, hlt.le⟩)]
    rfl

/-- The node-row bound: there are a steering cutoff, a radius `ρ` on which the profile is 1 and
background gauge rows such that `κc > 0`, `Cr β ≥ 8 / β + 4`, the floor `EnFloor` and the thresholds
`NEn`, `NCd` are the ones these rows produce, and the row-13 floor and the census room are below
`Cd`. -/
@[expose] def NodeRowsBound (g : RingGeom) (κc : ℝ) (Pr : Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (Cr Cd En EnFloor NEn NCd Nrow : ℝ → ℝ) : Prop :=
  ∃ (hη : ReducedSystem.SteerCutoff η) (ρ : ℝ) (hρ : 0 < ρ) (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1)
    (hrows : BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Nrow),
    0 < κc ∧ (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β) ∧
    EnFloor = nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd (rowShareExp Cr) Nrow hrows ∧
      NEn = nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr) Nrow hrows En ∧
      ∃ (hCd13 : ∀ β' : ℝ, 0 < β' → β' ≤ 1 / 80 → row13Floor g κc Pr K hK χ₀ hχ Cr β' ≤ Cd β'),
        NCd = row13Thr g κc Pr K hK χ₀ hχ Cr Cd hCd13 ∧
        (∀ β' : ℝ, 0 < β' → β' ≤ 1 / 80 → censusRoom g K hK Pr χ₀ hχ Cr β' ≤ Cd β')

/-- The context of a row estimate at layer `m ≤ k` and time `ts` of the chain step: the stage
hypotheses, the partial run and its base, and the standing facts that hold up to `ts`. The proofs of
the PDE rows of the step take it as their common input. -/
structure RowCtx {g : RingGeom} {κc : ℝ} {Pr : Profiles} (pde : PDEIface g κc Pr) (K : KOp)
    (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow thr4 : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
    (m : ℕ) : Prop where
  /-- The stage hypotheses at stage `k`. -/
  hyps : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext
  /-- `T'` is a partial run of stage `k` up to `t₁`. -/
  run : T.IsPartialRun pde K T' k c βnext Λnext aPrevNext t₁
  /-- The base layer of `T'` satisfies the ring base conditions. -/
  baseRun : T'.BaseOKRing Cn b
  /-- The time `ts` lies in the step window `[t k, t₁]`. -/
  ts_mem : ts ∈ Icc (T.pl.t k) t₁
  /-- The layer index is at most `k`. -/
  hm : m ≤ k
  /-- The carried stage conditions hold on `[t k, ts]`. -/
  carried : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s
  /-- The centre weights of the old layers are 1 on `[t k, ts]`. -/
  cwtOld : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) ts, T'.cwt m u = 1
  /-- The size conditions on the frequency of the new layer. -/
  lamAdm : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
    Real.log ((T'.pl.P (k + 1)).N) ∧
    T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
    Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
    T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)
  /-- The step has lasted at most 2 by time `ts`. -/
  eraLen : ts - T.pl.t k ≤ 2
  /-- After the manoeuvre start the slow time elapsed is at most `3.8`. -/
  elapsed : T'.pl.manStart (k + 1) ≤ ts →
    (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8
  /-- The gauge `En` is at most half of the gauge `Cn` on every layer. -/
  half : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2
  /-- The same halving for the excursion letter of `En` on layer 1. -/
  halfExc : T'.gaugeL (excLetter En) 1 ≤ T'.gaugeL Cn 1 / 2
  /-- `En` lies above the node-row floor. -/
  enFloor : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ En β
  /-- The frequencies of the layers are above the threshold `NEn`. -/
  thrEn : ∀ j, 1 ≤ j → j ≤ k + 1 → NEn (T'.pl.P j).β ≤ T'.pl.N j
  /-- The frequencies of the layers are above the threshold `NCd`. -/
  thrCd : ∀ j, 1 ≤ j → j ≤ k + 1 → NCd (T'.pl.P j).β ≤ T'.pl.N j
  /-- `log N j ≥ 4` for every layer. -/
  logN4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)
  /-- Burn-in facts of layer `m`: its node background has rate `σ = √(κc Aflat4 m)` and the ramp
  time `1 / N (m - 1)` is at most `2 / σ`. -/
  burnin : 1 ≤ m → 0 < T'.pl.N (m - 1) ∧ (T'.nbg m ts).sigma κc = Real.sqrt (κc * T'.pl.Aflat4 m) ∧
    (T'.pl.N (m - 1))⁻¹ ≤ 2 / (T'.nbg m ts).sigma κc
  /-- The ramp of layer `m` ends before the end of its era. -/
  ramp_in_era : 1 ≤ m → T'.pl.tIn m + (T'.pl.N (m - 1))⁻¹ ≤ T'.pl.t m
  /-- The background swirl `GamBar` is flat at the moving centre. -/
  core : ∀ u ∈ Icc 0 ts, HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc u)
  /-- The lower layers satisfy their PDE, force and size rows, their site jet bounds and their node
  and jet bounds at time `ts`, and the base layer its own. -/
  lower : (∀ j, 1 ≤ j → j < m → pde.stagePDE T' Cr j ts ∧ pde.forceOK T' j ts ∧
    pde.sizes T' Cr j ts) ∧
    (∀ j, j < m → SiteJetBoundsRing T' (T'.epsJRing Cε) j ts) ∧
    (∀ j, 1 ≤ j → j < m → T'.Lnode En j (T'.pl.tIn j) ts ∧ T'.Ljets En j (T'.pl.tIn j) ts) ∧
    (0 < m → T'.Lnode0 Cn 0 ts ∧ T'.LjetsBase En 0 ts)

section Rows

/-- The rotation `ReducedSystem.Jclm` of the ring steering is the planar rotation `Tower.Jop`. -/
theorem pdeR_row13_growing_s_unq_3_aux_Jclm_eq : ReducedSystem.Jclm = Tower.Jop := by
  ext v i
  fin_cases i <;>
    simp [ReducedSystem.Jclm, Tower.Jop, e, EuclideanSpace.inner_single_left,
      ContinuousLinearMap.smulRight_apply]

end Rows

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The gauge `p.gauge C` is monotone in `C` once `log p.N ≥ 1`. -/
theorem pdeR_growing_ring_s_asm_4_aux_gauge_mono (p : Layer.LayerParams) {C C' : ℝ}
    (hN : 1 ≤ Real.log p.N) (hC : C ≤ C') :
    p.gauge C ≤ p.gauge C' := by
  unfold Layer.LayerParams.gauge
  exact Real.rpow_le_rpow_of_exponent_le hN hC

/-- Background rows of a layer `m` from the antecedents of the growing-layer argument: the node
background satisfies the global hypotheses of the ring stage, `r₀` and `1 / r₀` are below the gauge,
and the stretching rate `|mu u|` is at most the gauge on the window. -/
theorem pdeR_growing_ring_s_unq_3_aux_rows_of_ante {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (steer : Tower.TowerData g κc Pr → ℝ → Prop)
    (b : RingBaseParams g)
    (Cr Cg Nrow : ℝ → ℝ) (hrows : BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ steer b Cr Nrow)
    (T' : Tower.TowerData g κc Pr) (kS m : ℕ) (w : ℝ)
    (hA : T'.RowAnteRing K hK χ₀ hχ steer Cr Cg Nrow b kS m w)
    (Kc : Layer.S4Const) (hKcP : Kc.P = T'.gaugeL Cr m) :
    (∀ u ∈ Icc (T'.pl.tIn m) w,
      ∀ k ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
        Layer.halfPlaneN g ((T'.nbg m w).xc u)) k
        (fun x ↦ (T'.nbg m w).U u x i) ≤
          ENNReal.ofReal (Kc.P ^ (k + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.nbg m w).Th u) ≤
        ENNReal.ofReal (Kc.P ^ (k + 1)) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m w).xc u)) k
        ((T'.nbg m w).Om u) ≤
        ENNReal.ofReal (Kc.P ^ (k + 1))) ∧
    Layer.S4GlobalHypRing (T'.nbg m w) (T'.pl.P m) Kc ∧
    (g.r₀ ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ∧ g.r₀⁻¹ ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β)) ∧
    (∀ u ∈ Icc (T'.pl.tIn m) w, |(T'.nbg m w).mu u| ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β)) := by
  obtain ⟨hC1, hC2, hr0, hr0i, hmu⟩ := hrows T' Cg kS m w hA
  have hm : 1 ≤ m := hA.1
  have hPm : (T'.pl.P m).N = T'.pl.N m := by simp [Tower.TowerData.N, show m ≠ 0 by omega]
  have hP : Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β = Kc.P := by
    rw [hKcP]; unfold TowerData.gaugeL Layer.LayerParams.gauge; rw [hPm]
  have hPg : Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β = (T'.pl.P m).gauge (Cr (T'.pl.P m).β) := by
    unfold Layer.LayerParams.gauge; rw [hPm]
  refine ⟨fun u hu k hk ↦ ?_, hC2 Kc hP.symm, ⟨hPg ▸ hr0, hPg ▸ hr0i⟩, fun u hu ↦ hPg ▸ hmu u hu⟩
  obtain ⟨hU, hTh, hOm⟩ := hC1 u hu k hk
  rw [hP] at hU hTh hOm
  exact ⟨hU, hTh, hOm⟩

/-- Lifetime bound for the layers of the chain step: if the step ends by
`t k + 1.09 / sigmaFlat (k - 1) + 3.75 / (steering scale)`, then every layer `m ≥ 2` has
`s - tIn m ≤ 2.4 / sigmaFlat (m - 2)` on the step. -/
theorem sigma_life_le
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hlenS : t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)))) :
    ∀ m, 2 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) t₁, s - T'.pl.tIn m ≤
      2.4 / T.pl.sigmaFlat (m - 2) := by
  intro m hm hmk s hs
  have hSR := hD.state.1
  have hκ : 0 < κc := hD.kpos
  have hk : 1 ≤ k := hD.hk
  obtain ⟨hag, -⟩ := hrun
  have htIn : T'.pl.tIn m = T.pl.t (m - 1) := (hag.pl.times (m - 1) (by omega)).1
  rw [htIn]
  have hAfk : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hAfk1 : 0 < T.pl.Aflat (k - 1) := hSR.Aflat_pos (k - 1) (by omega)
  have hAfm2 : 0 < T.pl.Aflat (m - 2) := hSR.Aflat_pos (m - 2) (by omega)
  have hF : 0 < T.pl.frakA k := by unfold Tower.TowerData.frakA; exact mul_pos hκ hAfk
  have hrho : (1e10 : ℝ) ≤ T.pl.rho k := hSR.S7_rho k hk le_rfl
  have hrho0 : 0 < T.pl.rho k := by linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlast⟩ :=
    schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
  obtain ⟨hςk, -, -⟩ := hlast k hk le_rfl
  have hθpos : 0 < T.pl.steerSched (k + 1) := by
    by_cases hk2 : k + 1 ≤ 2
    · unfold Tower.TowerData.steerSched Tower.Schedule.steerR; rw [ite_eq_left hk2]; positivity
    · unfold Tower.TowerData.steerSched Tower.Schedule.steerR;
          rw [ite_eq_right hk2, Nat.add_sub_cancel]
      exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hF _))
          (Real.rpow_pos_of_pos hrho0 _)
  have hσinv : 1.09 / T.pl.sigmaFlat (k - 1) = 1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by
    unfold Tower.TowerData.sigmaFlat Tower.TowerData.frakA
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (mul_nonneg hκ.le hAfk1.le), div_eq_mul_inv]
  have hsix : 0.999 * T.pl.frakA k ^ (1 / 6 : ℝ) ≤ (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^
      (1 / 6 : ℝ) := by
    have e1 : κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k =
        Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k := by
      unfold Tower.TowerData.frakA; ring
    rw [e1, Real.mul_rpow (Real.exp_pos _).le hF.le, ← Real.exp_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hF.le _)
    have := Real.add_one_le_exp (-(1e-6 : ℝ) * (1 / 6)); norm_num at this ⊢; linarith
  have hterm2 :
      3.75 / (T.pl.steerSched (k + 1) *
        (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)) ≤
      3.8 * (T.pl.steerSched (k + 1))⁻¹ * T.pl.frakA k ^ (-(1 / 6 : ℝ)) := by
    have hden : 0 < T.pl.steerSched (k + 1) * (0.999 * T.pl.frakA k ^ (1 / 6 : ℝ)) := by positivity
    have hden2 : 0 < T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ) := by positivity
    have h1 :
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)) ≤
        3.75 / (T.pl.steerSched (k + 1) * (0.999 * T.pl.frakA k ^ (1 / 6 : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num) hden (mul_le_mul_of_nonneg_left hsix hθpos.le)
    refine h1.trans ?_
    have e2 : 3.8 * (T.pl.steerSched (k + 1))⁻¹ * T.pl.frakA k ^ (-(1 / 6 : ℝ)) =
        3.8 / (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ)) := by
      rw [Real.rpow_neg hF.le, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
    rw [e2, div_le_div_iff₀ hden hden2]
    have e3 : 3.8 * (T.pl.steerSched (k + 1) * (0.999 * T.pl.frakA k ^ (1 / 6 : ℝ))) =
        3.7962 * (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ)) := by ring
    rw [e3]; nlinarith
  have hstage0 : s - T.pl.t k ≤ T.pl.varsigma k := by
    have h1 : s - T.pl.t k ≤ 1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)) := by linarith [hs.2]
    unfold Tower.TowerData.varsigma
    rw [hσinv] at h1
    linarith
  have he22 : (1 : ℝ) ≤ Real.exp 0.0022 := Real.one_le_exp (by norm_num)
  have hstage : s - T.pl.t k ≤ Real.exp 0.0022 * T.pl.varsigma k := hstage0.trans (by nlinarith)
  have hera := TowerEstimates.TowerData.era_length T.pl k s hSR.toStateCore hstage m hm hmk
  obtain ⟨hchain, -, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  have hσ0 : 0 < T.pl.sigmaFlat (m - 2) := by
    unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_pos.2 (mul_pos hκ hAfm2)
  have hσstep : ∀ i j, i ≤ j → j ≤ k → T.pl.sigmaFlat i * (1e5 : ℝ) ^ (j - i) ≤
      T.pl.sigmaFlat j := by
    intro i j hij hjk
    have h := hchain i j hij hjk
    unfold Tower.TowerData.sigmaFlat
    rw [show ((1e5 : ℝ)) ^ (j - i) = Real.sqrt ((1e10 : ℝ) ^ (j - i)) by
      rw [show (1e10 : ℝ) = (1e5) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul,
          Real.sqrt_sq (by positivity)],
      ← Real.sqrt_mul (mul_nonneg hκ.le (hSR.Aflat_pos i (by omega)).le)]
    exact Real.sqrt_le_sqrt (by nlinarith [hκ])
  have hterm : ∀ j ∈ Finset.Ico (m - 1) (k + 1),
      T.pl.sigmaFlat (m - 2) * T.pl.varsigma j ≤ 1.2 * ((1e-5 : ℝ)) ^ (j - (m - 1)) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    obtain ⟨hςpos, h12, -⟩ := hlast j (by omega) (by omega)
    have hs' := hσstep (m - 2) (j - 1) (by omega) (by omega)
    have hp : (0 : ℝ) < (1e5 : ℝ) ^ (j - 1 - (m - 2)) := by positivity
    have hinv : ((1e-5 : ℝ)) ^ (j - (m - 1)) = ((1e5 : ℝ) ^ (j - 1 - (m - 2)))⁻¹ := by
      rw [← inv_pow, show j - (m - 1) = j - 1 - (m - 2) by omega]; norm_num
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hp]
    calc T.pl.sigmaFlat (m - 2) * T.pl.varsigma j * (1e5 : ℝ) ^ (j - 1 - (m - 2))
        = (T.pl.sigmaFlat (m - 2) * (1e5 : ℝ) ^ (j - 1 - (m - 2))) * T.pl.varsigma j := by ring
      _ ≤ T.pl.sigmaFlat (j - 1) * T.pl.varsigma j := mul_le_mul_of_nonneg_right hs' hςpos.le
      _ ≤ 1.2 := h12
  have hgeom : ∑ j ∈ Finset.Ico (m - 1) (k + 1), (1.2 : ℝ) * (1e-5 : ℝ) ^ (j - (m - 1)) ≤ 1.21 := by
    rw [← Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.Ico (m - 1) (k + 1), ((1e-5 : ℝ)) ^ (j - (m - 1)) =
        ∑ d ∈ Finset.range (k + 1 - (m - 1)), ((1e-5 : ℝ)) ^ d := by
      rw [Finset.range_eq_Ico]
      apply Finset.sum_bij (fun j _ ↦ j - (m - 1))
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro d hd; refine ⟨d + (m - 1), ?_, by omega⟩; simp only [Finset.mem_Ico] at hd ⊢; omega
      · intro j _; rfl
    rw [h1]
    have h2 := geom_sum_Ico_le_of_lt_one (m := 0)
        (n := k + 1 - (m - 1)) (show (0 : ℝ) ≤ 1e-5 by norm_num) (by norm_num)
    rw [← Finset.range_eq_Ico, pow_zero] at h2
    have h3 : (1 : ℝ) / (1 - 1e-5) ≤ 1.00002 := by norm_num
    nlinarith
  have hsum : T.pl.sigmaFlat (m - 2) * ∑ j ∈ Finset.Ico (m - 1) (k + 1),
      T.pl.varsigma j ≤ 1.21 := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum hterm).trans hgeom
  obtain ⟨-, he42, -⟩ := Tower.chain_drive_man_budget_aux_expnum
  have he : Real.exp 0.0022 ≤ 1.0439 := (Real.exp_le_exp.2 (by norm_num)).trans he42
  have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.pl.varsigma j :=
    Finset.sum_nonneg fun j hj ↦ (hlast j (by simp only [Finset.mem_Ico] at hj; omega)
      (by simp only [Finset.mem_Ico] at hj; omega)).1.le
  have h1 : (s - T.pl.t (m - 1)) * T.pl.sigmaFlat (m - 2) ≤ 1.0439 * 1.21 := by
    have h2 := mul_le_mul_of_nonneg_right hera hσ0.le
    have h3 : Real.exp 0.0022 *
        (T.pl.sigmaFlat (m - 2) * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.pl.varsigma j) ≤
        1.0439 * 1.21 := mul_le_mul he hsum (mul_nonneg hσ0.le hsum0) (by norm_num)
    linarith
  rw [le_div_iff₀ hσ0]; linarith

/-- Linear system for the child in the free window: along a kinematic recipe of layer `k + 1`, the
growth and the coordinate `whatD` are continuous, solve `growth' = σ ac whatD` and
`whatD' = σ bc growth`, and start from `growth = 1`, `whatD = 0` at `t k`. -/
theorem childR_window_kinematics {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T' : TowerData g κc Pr) (k : ℕ)
    (hA : T.AgreesUpTo T' k) (τ' : ℝ) (hτ : T.pl.t k < τ')
    (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'))
    (hK : T'.IsKinOnRing (k + 1) τ' R)
    (hμ : ContinuousOn (T'.nbg (k + 1) τ').mu (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ))
    (w : ℝ) (hw : w ≤ τ') :
    ContinuousOn (T'.pl.growth (k + 1)) (Icc (T.pl.t k) w) ∧
    ContinuousOn (T'.pl.whatD (k + 1)) (Icc (T.pl.t k) w) ∧
    (∀ t' ∈ Ioo (T.pl.t k) w,
      HasDerivAt (T'.pl.growth (k + 1)) ((T'.nbg (k + 1) τ').sigma κc * R.ac t' *
        T'.pl.whatD (k + 1) t') t' ∧
      HasDerivAt (T'.pl.whatD (k + 1)) ((T'.nbg (k + 1) τ').sigma κc * R.bc t' *
        T'.pl.growth (k + 1) t') t') ∧
    T'.pl.growth (k + 1) (T.pl.t k) = 1 ∧ T'.pl.whatD (k + 1) (T.pl.t k) = 0 := by
  have htk : T'.pl.t k = T.pl.t k := (hA.pl.times k le_rfl).1
  have htIn : (T'.nbg (k + 1) τ').tIn = T.pl.t k := by cas
  have hτe : (T'.nbg (k + 1) τ').τ = τ' := rfl
  have htInT : T'.pl.tIn (k + 1) = T.pl.t k := by
    unfold Tower.TowerData.tIn; rw [Nat.add_sub_cancel, htk]
  set J : Set ℝ := Icc (T.pl.t k) τ'
  have hJeq : Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ = J := by rw [htIn, hτe]
  have hJK : Icc (T'.pl.tIn (k + 1)) τ' = J := by rw [htInT]
  have hsJ : T.pl.t k ∈ J := ⟨le_rfl, hτ.le⟩
  have hwinJ : Icc (T.pl.t k) w ⊆ J := Icc_subset_Icc le_rfl hw
  have hprop := Layer.Rtil_prop R hμ
  have heqn : ∀ t' ∈ J, HasDerivWithinAt (fun τ ↦ R.Rtil τ (T.pl.t k))
      ((((T'.nbg (k + 1) τ').sigma κc • Layer.ampGen (R.ac t') (R.bc t')).comp
        (R.Rtil t' (T.pl.t k))))
        J t' := by
    intro t' ht'
    have h := hprop.eqn (T.pl.t k) (by rw [hJeq]; exact hsJ) t' (by rw [hJeq]; exact ht')
    rw [hJeq] at h
    exact h
  have hReq : ∀ t' ∈ J, R.Rtil t' (T.pl.t k) = T'.pl.Rhat (k + 1) t' (T.pl.t k) := by
    intro t' ht'
    exact hK.Rtil_eq (T.pl.t k) (by rw [hJK]; exact hsJ) t' (by rw [hJK]; exact ht')
  have hgrowth_def : T'.pl.growth (k + 1) = fun τ ↦ T'.pl.Rhat (k + 1) τ (T.pl.t k) (e 0) 0 := by
    funext τ; change T'.pl.Rhat (k + 1) τ (T'.pl.tIn (k + 1)) (e 0) 0 = _; rw [htInT]
  have hwhat_def : T'.pl.whatD (k + 1) = fun τ ↦ T'.pl.Rhat (k + 1) τ (T.pl.t k) (e 0) 1 := by
    funext τ; change T'.pl.Rhat (k + 1) τ (T'.pl.tIn (k + 1)) (e 0) 1 = _; rw [htInT]
  have hvec : ∀ t' ∈ J, HasDerivWithinAt (fun τ ↦ T'.pl.Rhat (k + 1) τ (T.pl.t k) (e 0))
      ((((T'.nbg (k + 1) τ').sigma κc • Layer.ampGen (R.ac t') (R.bc t')).comp
        (T'.pl.Rhat (k + 1) t' (T.pl.t k))) (e 0)) J t' := by
    intro t' ht'
    have h1 : HasDerivWithinAt (fun τ ↦ T'.pl.Rhat (k + 1) τ (T.pl.t k))
        ((((T'.nbg (k + 1) τ').sigma κc • Layer.ampGen (R.ac t') (R.bc t')).comp
          (T'.pl.Rhat (k + 1) t' (T.pl.t k)))) J t' := by
      rw [← hReq t' ht']
      exact (heqn t' ht').congr_of_mem (fun τ hτ' ↦ (hReq τ hτ').symm) ht'
    simpa using h1.clm_apply (hasDerivWithinAt_const t' J (e 0))
  have hG : ∀ t' ∈ J, HasDerivWithinAt (T'.pl.growth (k + 1))
      ((T'.nbg (k + 1) τ').sigma κc * R.ac t' * T'.pl.whatD (k + 1) t') J t' := by
    intro t' ht'
    rw [hgrowth_def]
    refine (Tower.hasDerivWithinAt_apply_coord (hvec t' ht') 0).congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).1, hwhat_def, mul_assoc]
  have hW : ∀ t' ∈ J, HasDerivWithinAt (T'.pl.whatD (k + 1))
      ((T'.nbg (k + 1) τ').sigma κc * R.bc t' * T'.pl.growth (k + 1) t') J t' := by
    intro t' ht'
    rw [hwhat_def]
    refine (Tower.hasDerivWithinAt_apply_coord (hvec t' ht') 1).congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).2, hgrowth_def, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun t' ht' ↦ (hG t' (hwinJ ht')).continuousWithinAt.mono hwinJ
  · exact fun t' ht' ↦ (hW t' (hwinJ ht')).continuousWithinAt.mono hwinJ
  · intro t' ht'
    have hmemJ : t' ∈ J := hwinJ (Ioo_subset_Icc_self ht')
    rcases lt_or_eq_of_le (ht'.2.le.trans hw) with hlt | heq
    · have hnhds : J ∈ nhds t' := Icc_mem_nhds ht'.1 hlt
      exact ⟨(hG t' hmemJ).hasDerivAt hnhds, (hW t' hmemJ).hasDerivAt hnhds⟩
    · exact absurd heq (ne_of_lt (lt_of_lt_of_le ht'.2 hw))
  · rw [hgrowth_def]
    change T'.pl.Rhat (k + 1) (T.pl.t k) (T.pl.t k) (e 0) 0 = 1
    rw [← hReq (T.pl.t k) hsJ, hprop.init (T.pl.t k) (by rw [hJeq]; exact hsJ)]
    simp [e]
  · rw [hwhat_def]
    change T'.pl.Rhat (k + 1) (T.pl.t k) (T.pl.t k) (e 0) 1 = 0
    rw [← hReq (T.pl.t k) hsJ, hprop.init (T.pl.t k) (by rw [hJeq]; exact hsJ)]
    simp [e]

/-- Every tower agrees with itself up to any stage. -/
theorem theoremHR_selfRun_aux_refl (T' : TowerData g κc Pr) (k : ℕ) : T'.AgreesUpTo T' k :=
  ⟨⟨rfl, fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl, fun _ _ _ _ ↦
    ⟨rfl, rfl, rfl, rfl⟩,
    fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl, fun _ _ _ _ ↦
      rfl, fun _ _ _ ↦ rfl, rfl⟩

/-- If `log N j ≥ 4` for every layer, then each layer `m ≤ k + 1` has been alive for at most
`2 log N m` at every time of the step. -/
theorem era_le_two_log_ring
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hlen : t₁ - T.pl.t k ≤ Real.exp 0.0022 * T.pl.varsigma k)
    (hς : ∑ j ∈ Finset.Ico 1 (k + 1), T'.pl.varsigma j ≤ 0.0037)
    (hfree : T'.pl.base.firstFreeLength / Real.sqrt (κc * T'.pl.base.A0) ≤ Real.log (T'.pl.N 1))
    (hdur1 : T'.pl.t 1 - T'.pl.manStart 1 ≤ 1.76)
    (hNmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ k + 1 → T'.pl.N i ≤ T'.pl.N j)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)) :
    ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) t₁, s - T'.pl.tIn m ≤
      2 * Real.log (T'.pl.N m) := by
  intro m hm1 hmk s hs
  have hk : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have hA : T.AgreesUpTo T' k := hrun.1
  obtain ⟨hsc, hsched, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have hς' : ∀ j, 1 ≤ j → j ≤ k → T'.pl.varsigma j = T.pl.varsigma j := by
    intro j hj1 hjk
    unfold Tower.TowerData.varsigma
    rw [(hsc (j - 1) (by omega)).2.2.2.2.2.1, (hsc j hjk).2.2.2.2.2.1,
        (hsched (j + 1) (by omega)).1]
  have hc1 : (1 : ℝ) ≤ Real.exp 0.0022 := Real.one_le_exp (by norm_num)
  have htel : ∀ n, 1 ≤ n → n ≤ k → T.pl.t n - T.pl.t 1 ≤ Real.exp 0.0022 * ∑ j ∈ Finset.Ico 1 n,
      T.pl.varsigma j := by
    intro n hn1 hnk
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_ge n 1 with h0 | h1
      · have : n = 0 := by omega
        subst this; simp
      · have hstep := hSR.lengths n h1 (by omega)
        have ih' := ih h1 (by omega)
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n), mul_add]
        linarith
  have ht1 : T'.pl.t 1 = T.pl.t 1 := (hsc 1 hk).1
  have hsum : ∑ j ∈ Finset.Ico 1 (k + 1), T.pl.varsigma j = ∑ j ∈ Finset.Ico 1 (k + 1),
      T'.pl.varsigma j :=
    Finset.sum_congr rfl fun j hj ↦ by grind
  have hstot : s ≤ T.pl.t 1 + Real.exp 0.0022 * ∑ j ∈ Finset.Ico 1 (k + 1), T.pl.varsigma j := by
    have h1 := htel k hk le_rfl
    rw [Finset.sum_Ico_succ_top hk, mul_add]
    linarith [hs.2, hlen]
  have he22 : Real.exp 0.0022 ≤ 1.0023 := by cega
  have hs004 : s ≤ T.pl.t 1 + 0.004 := by nlinarith
  have ht1le : T.pl.t 1 ≤ Real.log (T'.pl.N 1) + 1.76 := by
    rw [← ht1]
    have := hB'.manStart1
    linarith [hdur1, hfree]
  have htIn0 : 0 ≤ T'.pl.tIn m := by
    change 0 ≤ T'.pl.t (m - 1)
    rw [(hsc (m - 1) (by omega)).1]
    have h0 : T.pl.t 0 ≤ T.pl.t (m - 1) :=
      hSR.t_mono.monotoneOn (show 0 ∈ {i | i ≤ k} from Nat.zero_le k) (show m - 1 ∈
        {i | i ≤ k} by change m - 1 ≤ k; omega)
        (Nat.zero_le _)
    rw [hSR.t_zero] at h0
    exact h0
  have hL1 := hlogN4 1 le_rfl (by omega)
  have hN1 : 0 < T'.pl.N 1 := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl 1
  have hlogmono : Real.log (T'.pl.N 1) ≤ Real.log (T'.pl.N m) :=
    Real.log_le_log hN1 (hNmono 1 m le_rfl hm1 hmk)
  linarith

/-- If the steering rate `|ψ'|` is at most 1 on the step up to `w`, then it is at most 1 on all of
`[0, w]`. -/
theorem psiDot_le_one_of_carried
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁)
    (hrate : ∀ s ∈ Ico (T.pl.t k) w, |deriv T'.pl.ψ s| ≤ 1) :
    ∀ v ∈ Icc 0 w, |deriv T'.pl.ψ v| ≤ 1 := by
  have hk : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have htk0 : 0 < T.pl.t k := by
    have h := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp)
        (by omega : 0 < k)
    rw [hSR.t_zero] at h; exact h
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, hsmooth, ⟨-, hdt1, -⟩, -⟩ := id hrun
  have hag : ∀ t' ≤ T.pl.t k, T'.pl.ψ t' = T.pl.ψ t' := hA.pl.control
  have hw0 : 0 < w := htk0.trans_le hw.1
  have ht1 : 0 < t₁ := hw0.trans_le hw.2
  have hlt : ∀ u, 0 ≤ u → u < w → |deriv T'.pl.ψ u| ≤ 1 := by
    intro u hu0 huw
    rcases lt_or_ge u (T.pl.t k) with huk | huk
    · have heq : deriv T'.pl.ψ u = deriv T.pl.ψ u := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [Iio_mem_nhds huk] with x hx using hag x hx.le
      rw [heq]
      by_cases hd : DifferentiableAt ℝ T.pl.ψ u
      · have hud : UniqueDiffWithinAt ℝ (Icc 0 (T.pl.t k)) u :=
          uniqueDiffOn_Icc htk0 u ⟨hu0, huk.le⟩
        rw [← hd.derivWithin hud]
        exact hSR.S9_vel u ⟨hu0, huk.le⟩
      · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact zero_le_one
    · exact hrate u ⟨huk, huw⟩
  intro v hv
  rcases lt_or_eq_of_le hv.2 with hvw | hvw
  · exact hlt v hv.1 hvw
  rw [hvw]
  have hsub : Icc (w / 2) w ⊆ Icc 0 t₁ := Icc_subset_Icc (by linarith) hw.2
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) t₁) := uniqueDiffOn_Icc ht1
  have hdiff : ∀ u ∈ Icc (w / 2) w, DifferentiableAt ℝ T'.pl.ψ u := by
    intro u hu
    rcases eq_or_lt_of_le (hu.2.trans hw.2) with h2 | h2
    · rw [h2]; exact hdt1
    exact ((hsmooth.differentiableOn (by simp)) u (hsub hu)).differentiableAt
        (Icc_mem_nhds (by linarith [hu.1]) h2)
  have hcd : ContinuousOn (derivWithin T'.pl.ψ (Icc 0 t₁)) (Icc 0 t₁) :=
    hsmooth.continuousOn_derivWithin hU (by simp)
  have heq : ∀ u ∈ Icc (w / 2) w, deriv T'.pl.ψ u = derivWithin T'.pl.ψ (Icc 0 t₁) u := fun u hu ↦
    ((hdiff u hu).hasDerivAt.hasDerivWithinAt.derivWithin (hU u (hsub hu))).symm
  have hc : ContinuousWithinAt (fun u ↦ |deriv T'.pl.ψ u|) (Icc (w / 2) w) w := by
    have h1 : ContinuousOn (fun u ↦ |derivWithin T'.pl.ψ (Icc 0 t₁) u|) (Icc (w / 2) w) :=
      (continuous_abs.comp_continuousOn hcd).mono hsub
    have h2 : ContinuousOn (fun u ↦ |deriv T'.pl.ψ u|) (Icc (w / 2) w) :=
      h1.congr fun u hu ↦ by rw [heq u hu]
    exact h2 w ⟨by linarith, le_rfl⟩
  exact Tower.chain_closed_aux_le_of_Ico (f := fun u ↦ |deriv T'.pl.ψ u|)
      (by linarith) hc fun u hu ↦
      hlt u (by linarith [hu.1]) hu.2

/-- In a tower state with the ring base conditions, the stage time `t k` is at most `log N 1 +
2`. -/
theorem chainAt_binders_of_hyps_aux_tk {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (pde : PDEIface g κc Pr)
    (Cn : ℝ → ℝ) (b : RingBaseParams g) (k : ℕ) (hS : T.State pde Cn k)
    (hB : T.BaseOKRing Cn b) (hκ : 0 < κc)
    (hfree : T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1)) :
    T.pl.t k ≤ Real.log (T.pl.N 1) + 2 := by
  have hSR := hS.1
  have hk : 1 ≤ k := hSR.hk
  obtain ⟨hss1, -, -, -, -, -, -, -, -, -, hlast⟩ := schedule_sizes_ring pde T Cn k hS
  have hnorm : κc * T.pl.base.A0 = 1e5 := hB.normalisation
  have hfA0 : T.pl.frakA 0 = 1e5 := by
    unfold Tower.TowerData.frakA;
        rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]; exact hnorm
  have hfrak : ∀ i, i ≤ k → 1e5 * (1e10 : ℝ) ^ i ≤ T.pl.frakA i := by
    intro i hi
    induction i with
    | zero => rw [hfA0]; norm_num
    | succ n ih =>
      have hn := ih (by omega)
      have hρ : (1e10 : ℝ) ≤ T.pl.rho (n + 1) := hSR.S7_rho (n + 1) (by omega) hi
      have hAn : 0 < T.pl.Aflat n := hSR.Aflat_pos n (by omega)
      have hρdef : T.pl.rho (n + 1) = T.pl.Aflat (n + 1) / T.pl.Aflat n := by rfl
      rw [hρdef, le_div_iff₀ hAn] at hρ
      unfold Tower.TowerData.frakA at hn ⊢
      calc 1e5 * (1e10 : ℝ) ^ (n + 1) = 1e10 * (1e5 * 1e10 ^ n) := by ring
        _ ≤ 1e10 * (κc * T.pl.Aflat n) := mul_le_mul_of_nonneg_left hn (by norm_num)
        _ = κc * (1e10 * T.pl.Aflat n) := by ring
        _ ≤ κc * T.pl.Aflat (n + 1) := mul_le_mul_of_nonneg_left hρ hκ.le
  have hσ : ∀ i, i ≤ k → 316 * (1e5 : ℝ) ^ i ≤ T.pl.sigmaFlat i := by
    intro i hi
    have h := hfrak i hi
    unfold Tower.TowerData.frakA at h
    have hsq : (316 * (1e5 : ℝ) ^ i) ^ 2 ≤ κc * T.pl.Aflat i := by
      have e : (316 * (1e5 : ℝ) ^ i) ^ 2 = 99856 * (1e10 : ℝ) ^ i := by
        rw [mul_pow, ← pow_mul, show (1e10 : ℝ) = 1e5 ^ 2 by norm_num, ← pow_mul, mul_comm 2 i]
        norm_num
      rw [e]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) i]
    unfold Tower.TowerData.sigmaFlat
    exact (Real.le_sqrt (by positivity)
        (by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) i])).2 hsq
  have he3 : Real.exp (0.0022 : ℝ) ≤ 3 :=
    (Real.exp_le_exp.2 (by norm_num)).trans (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num)))
  have hlen : ∀ j, 1 ≤ j → j + 1 ≤ k → T.pl.t (j + 1) - T.pl.t j ≤
      0.0114 * (1e-5 : ℝ) ^ (j - 1) := by
    intro j hj hjk
    have h1 := hSR.lengths j hj hjk
    obtain ⟨hςpos, h12, -⟩ := hlast j hj (by omega)
    have hσj := hσ (j - 1) (by omega)
    have hςle : T.pl.varsigma j * (316 * (1e5 : ℝ) ^ (j - 1)) ≤ 1.2 := by nlinarith
    have hinv : (1e-5 : ℝ) ^ (j - 1) * (1e5 : ℝ) ^ (j - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hς : T.pl.varsigma j ≤ 0.0038 * (1e-5 : ℝ) ^ (j - 1) := by
      have : T.pl.varsigma j * (316 * (1e5 : ℝ) ^ (j - 1)) ≤
          (0.0038 * (1e-5 : ℝ) ^ (j - 1)) * (316 * (1e5 : ℝ) ^ (j - 1)) := by
        linarith
      exact le_of_mul_le_mul_right this (by positivity)
    calc T.pl.t (j + 1) - T.pl.t j ≤ Real.exp 0.0022 * T.pl.varsigma j := h1
      _ ≤ 3 * (0.0038 * (1e-5 : ℝ) ^ (j - 1)) := mul_le_mul he3 hς hςpos.le (by norm_num)
      _ = 0.0114 * (1e-5 : ℝ) ^ (j - 1) := by ring
  have hstage : ∀ n, 1 ≤ n → n ≤ k → T.pl.t n - T.pl.t 1 ≤ 0.012 * (1 - (1e-5 : ℝ) ^ (n - 1)) := by
    intro n hn hnk
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with h0 | hm
      · subst h0; norm_num
      · have hprev := ih hm (by omega)
        have hl := hlen m hm hnk
        have hq : (1e-5 : ℝ) ^ (m + 1 - 1) = 1e-5 * (1e-5 : ℝ) ^ (m - 1) := by grind
        have hQ : 0 ≤ (1e-5 : ℝ) ^ (m - 1) := by positivity
        rw [hq]
        linarith
  have ht1 : T.pl.t 1 ≤ Real.log (T.pl.N 1) + 1.86 := by
    have hd := hSR.dur1
    have hms : T.pl.manStart 1 = T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0) :=
      hB.manStart1
    have hψ := (hss1 1 le_rfl hk).2.2.1
    have hψpos := (hss1 1 le_rfl hk).1
    have h0 : T.pl.frakA (1 - 1) = 1e5 := hfA0
    have hSch : T.pl.psi0Sched 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      unfold Tower.TowerData.psi0Sched Tower.TowerData.steerSched Tower.Schedule.steerR
      rw [ite_eq_left (by norm_num), h0]
    have hsq : Real.sqrt (κc * T.pl.base.A0) = (1e5 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hnorm, Real.sqrt_eq_rpow]
    have h2 : Real.sqrt 2 ≤ 1.4143 := by
      rw [show (1.4143 : ℝ) = Real.sqrt (1.4143 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h68 : (6.8 : ℝ) ≤ (1e5 : ℝ) ^ (1 / 6 : ℝ) := by cega
    have e1 : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * (1e5 : ℝ) ^ (1 / 2 : ℝ) = (1e5 : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hθ : (0.3181 : ℝ) ≤ 0.45 / Real.sqrt 2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]; nlinarith [h2, Real.sqrt_nonneg 2]
    have he2 : (0.958 : ℝ) ≤ Real.exp (-0.042 : ℝ) := by
      have h := Real.add_one_le_exp (-0.042 : ℝ); linarith only [h]
    have hSge : 0.3181 * 6.8 ≤ T.pl.psi0Sched 1 * (1e5 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hSch, mul_assoc, e1]
      exact mul_le_mul hθ h68 (by norm_num) (by positivity)
    have hlow : (2.05 : ℝ) ≤ T.pl.psi0 1 * Real.sqrt (κc * T.pl.base.A0) := by
      rw [hsq]
      calc (2.05 : ℝ) ≤ 0.958 * (0.3181 * 6.8) := by norm_num
        _ ≤ Real.exp (-0.042) * (T.pl.psi0Sched 1 * (1e5 : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul he2 hSge (by norm_num) (Real.exp_pos _).le
        _ = (Real.exp (-0.042) * T.pl.psi0Sched 1) * (1e5 : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ ≤ T.pl.psi0 1 * (1e5 : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hψ (by positivity)
    have hpos : 0 < T.pl.psi0 1 * Real.sqrt (κc * T.pl.base.A0) := by linarith
    have hdur : 3.8 / (T.pl.psi0 1 * Real.sqrt (κc * T.pl.base.A0)) ≤ 1.86 := by
      rw [div_le_iff₀ hpos]; linarith
    rw [hms] at hd
    linarith [hfree]
  rcases Nat.lt_or_ge 1 k with _ | hk1
  · have hs := hstage k hk le_rfl
    have hQ : 0 ≤ (1e-5 : ℝ) ^ (k - 1) := by positivity
    linarith
  · have : k = 1 := by omega
    subst this; linarith

end Chain

section Main
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles}

/-- The child at the end of a stage run. If the records hold to the end of the stage, the growing
rows hold with `Cr` and `Cn`, the new frequency is above threshold and the child has the habitat and
dip bounds, then the layers up to `k + 1` are built with their PDE, size and force rows at
`t (k + 1)`. The child growth is monotone, `whatD` positive and then zero at the end, the growth
reaches `exp Λ` with seed times growth at most `31 thetaPark`, and the ramp fits in the era. -/
theorem theoremHR_child (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hCrCn : ∀ β : ℝ, Cr β ≤ Cn β)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hrec : ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    (hgrowCr : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k (T'.pl.t (k + 1)))
    (hgrowCn : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k (T'.pl.t (k + 1)))
    (hsizesCn : ∀ m, 1 ≤ m → m ≤ k →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m (T'.pl.t (k + 1)))
    (hthr : NStar βnext ≤ T'.pl.N (k + 1))
    (hΛ : Real.exp ((T'.pl.P (k + 1)).Λ) ≤ T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      T'.pl.growth (k + 1) (T'.pl.t (k + 1)) * (T'.pl.P (k + 1)).thetaSeed ≤
        31 * (T'.pl.P (k + 1)).thetaPark)
    (hhab : ∃ tv : ℝ, T.pl.t k < tv ∧ tv < T'.pl.t (k + 1) ∧
      ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) (T'.pl.t (k + 1))),
        T'.IsKinOnRing (k + 1) (T'.pl.t (k + 1)) R →
        Layer.HabRing R (T'.pl.psi0 (k + 1)) ((1e4 / T'.pl.psi0 (k + 1)) ^ 2) tv (T'.pl.t (k + 1))
          (T'.pl.t (k + 1)) ∧
        Layer.HabSelDip R tv (T'.pl.t (k + 1)) 0)
    (hpos : ∀ t' ∈ Ioo (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1)), 0 < T'.pl.whatD (k + 1) t')
    (hburnσ : (T'.pl.N k)⁻¹ ≤ 2 / (T'.nbg (k + 1) (T'.pl.t (k + 1))).sigma κc) :
    (∀ m, 1 ≤ m → m ≤ k + 1 → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).childBuilt T' Cr m) ∧
    (∀ m, 1 ≤ m → m ≤ k + 1 →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cn m (T'.pl.t (k + 1)) ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m (T'.pl.t (k + 1)) ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' m (T'.pl.t (k + 1))) ∧
    (∃ tv : ℝ, T'.pl.tIn (k + 1) < tv ∧ tv < T'.pl.t (k + 1) ∧
      (∀ t' ∈ Icc (T'.pl.tIn (k + 1)) (T'.pl.tIn (k + 1) + (T'.pl.N ((k + 1) - 1))⁻¹),
        ‖T'.pl.Rhat (k + 1) t' (T'.pl.tIn (k + 1))‖ ≤ Real.exp 3) ∧
      MonotoneOn (T'.pl.growth (k + 1)) (Icc tv (T'.pl.t (k + 1))) ∧
      (∀ t' ∈ Ico tv (T'.pl.t (k + 1)), 0 < T'.pl.whatD (k + 1) t') ∧
      T'.pl.whatD (k + 1) (T'.pl.t (k + 1)) = 0 ∧ Real.exp ((T'.pl.P (k + 1)).Λ) ≤
        T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      T'.pl.growth (k + 1) (T'.pl.t (k + 1)) * (T'.pl.P (k + 1)).thetaSeed ≤
        31 * (T'.pl.P (k + 1)).thetaPark) ∧
    T'.pl.tIn (k + 1) + (T'.pl.N k)⁻¹ ≤ T'.pl.t (k + 1) := by
  set pde := PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b
  set s1 := T'.pl.t (k + 1)
  have hk : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have hβ : (T'.pl.P (k + 1)).β = βnext := hrun.beta
  have hβ0 : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
  have hβ1 : βnext ≤ 1 / 80 := by rw [← hβ]; exact (T'.pl.P (k + 1)).β_le
  have hCgpos : 0 < Cr (T'.pl.P (k + 1)).β := by
    have h1 := hD.cg βnext hβ0 hβ1
    have h2 : 0 < 8 / βnext := by positivity
    rw [hβ]; linarith
  have hCg : 0 ≤ Cr (T'.pl.P (k + 1)).β := hCgpos.le
  have hNk1 : (T'.pl.P (k + 1)).N = T'.pl.N (k + 1) := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hthr' : NStar (T'.pl.P (k + 1)).β ≤ T'.pl.N (k + 1) := by rw [hβ]; exact hthr
  have hβ0' : 0 < (T'.pl.P (k + 1)).β := by rw [hβ]; exact hβ0
  have hthrN : thr4RingOf g K hK Pr Cr χ₀ hχ (T'.pl.P (k + 1)).β ≤ T'.pl.N (k + 1) :=
    (nstarRing_spec _ Cr Kc _ _ hβ0' (T'.pl.P (k + 1)).β_le hCgpos
      ((hD.ndom _ hβ0' (T'.pl.P (k + 1)).β_le).1.trans hthr')).1
  have hthr48 : ∀ hCg' : 0 ≤ Cr (T'.pl.P (k + 1)).β,
      Classical.choose (Layer.cnorm_good_forces_le_ring g K hK Pr (T'.pl.P (k + 1)).β
        (Cr (T'.pl.P (k + 1)).β) hCg') ≤ (T'.pl.P (k + 1)).N := by
    intro hCg'
    have h2 := (thr4RingOf_spec g K hK Pr Cr χ₀ hχ _ _ hthrN).2
    have hmax : max (Cr (T'.pl.P (k + 1)).β) 0 = Cr (T'.pl.P (k + 1)).β := max_eq_left hCg
    rw [hNk1]
    have key : ∀ (x : ℝ) (hx : 0 ≤ x) (_ : x = max (Cr (T'.pl.P (k + 1)).β) 0),
        Classical.choose (Layer.cnorm_good_forces_le_ring g K hK Pr (T'.pl.P (k + 1)).β x hx) ≤
          T'.pl.N (k + 1) := by
      intro x hx hxe; subst hxe; exact h2
    exact key _ hCg' hmax.symm
  have hCrCn' : ∀ β : ℝ, Cr β ≤ Cn β := hCrCn
  have hmonoT : ∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k := fun i hi ↦
    hSR.t_mono.monotoneOn (by simpa using hi) (by simp) hi
  obtain ⟨hms1, hms2⟩ := hrun.tD_gt
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    unfold Tower.TowerData.tIn; rw [Nat.add_sub_cancel]; exact (hrun.agrees.pl.times k le_rfl).1
  have htk1 : T.pl.t k < s1 := hms1.trans hms2
  have hrec1 := hrec s1 ⟨htk1.le, le_rfl⟩
  have hPDE_Cr : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.StagePDEAtRing Cr m s1 := by
    intro m hm1 hm
    rcases Nat.lt_or_ge m (k + 1) with h | h
    · exact (hrec1.2.2.1 m hm1 (by omega)).1
    · rw [show m = k + 1 by omega]; exact hgrowCr.1
  obtain ⟨tv, htv1, htv2, hhabR⟩ := hhab
  have hburn : ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s1),
      T'.IsKinOnRing (k + 1) s1 R →
      (∀ t ∈ Icc (T'.pl.tIn (k + 1)) s1, t ≤ T'.pl.tIn (k + 1) + (T'.pl.N (k + 1 - 1))⁻¹ →
        ‖R.Rtil t (T'.pl.tIn (k + 1))‖ ≤ Real.exp 3) ∧
        (T'.pl.N (k + 1 - 1))⁻¹ ≤ 2 / (T'.nbg (k + 1) s1).sigma κc := by
    intro R hKin
    obtain ⟨hab, -⟩ := hhabR R hKin
    rw [Nat.add_sub_cancel]
    refine ⟨fun t ht htr ↦ ?_, hburnσ⟩
    have h2σ : t ≤ (T'.nbg (k + 1) s1).tIn + 2 / (T'.nbg (k + 1) s1).sigma κc := by
      have : (T'.nbg (k + 1) s1).tIn = T'.pl.tIn (k + 1) := rfl
      rw [this]; linarith [hburnσ]
    exact Layer.norm_rtil_le_burnin R _ _ _ _ _ hab _ t le_rfl ht.1 h2σ ht.2
  have hramp1 : T'.pl.tIn (k + 1) + (T'.pl.N k)⁻¹ ≤ T'.pl.t (k + 1) := by
    obtain ⟨R₀, hKin₀, -⟩ := hgrowCr.1
    obtain ⟨hab₀, -⟩ := hhabR R₀ hKin₀
    have h2σ := hab₀.burnin_le
    have h4 := hab₀.times
    have h3 : (T'.nbg (k + 1) s1).tIn = T'.pl.tIn (k + 1) := rfl
    rw [h3] at h2σ
    linarith [hburnσ, h4.2.1]
  have hbirth : ∃ tv : ℝ, T'.pl.tIn (k + 1) < tv ∧ tv < s1 ∧
      (∀ t' ∈ Icc (T'.pl.tIn (k + 1)) (T'.pl.tIn (k + 1) + (T'.pl.N ((k + 1) - 1))⁻¹),
        ‖T'.pl.Rhat (k + 1) t' (T'.pl.tIn (k + 1))‖ ≤ Real.exp 3) ∧
      MonotoneOn (T'.pl.growth (k + 1)) (Icc tv (s1)) ∧
      (∀ t' ∈ Ico tv (s1), 0 < T'.pl.whatD (k + 1) t') ∧
      T'.pl.whatD (k + 1) (s1) = 0 ∧ Real.exp ((T'.pl.P (k + 1)).Λ) ≤ T'.pl.growth (k + 1) (s1) ∧
      T'.pl.growth (k + 1) (s1) * (T'.pl.P (k + 1)).thetaSeed ≤
        31 * (T'.pl.P (k + 1)).thetaPark := by
    obtain ⟨R, hKin, -⟩ := hgrowCr.1
    obtain ⟨_, hsel⟩ := hhabR R hKin
    have hgr : ∀ t ∈ Icc (T'.pl.tIn (k + 1)) s1, R.growth t = T'.pl.growth (k + 1) t ∧
        R.whatDc t = T'.pl.whatD (k + 1) t ∧
        R.Rtil t (T'.pl.tIn (k + 1)) = T'.pl.Rhat (k + 1) t (T'.pl.tIn (k + 1)) := by
      intro t ht
      have h := hKin.Rtil_eq (T'.pl.tIn (k + 1)) ⟨le_rfl, ht.1.trans ht.2⟩ t ht
      refine ⟨?_, ?_, h⟩
      · rw [← (Layer.Rtil_design R t).1]
        change R.Rtil t (T'.pl.tIn (k + 1)) (e 0) 0 =
            T'.pl.Rhat (k + 1) t (T'.pl.tIn (k + 1)) (e 0) 0
        rw [h]
      · rw [← (Layer.Rtil_design R t).2]
        change R.Rtil t (T'.pl.tIn (k + 1)) (e 0) 1 =
            T'.pl.Rhat (k + 1) t (T'.pl.tIn (k + 1)) (e 0) 1
        rw [h]
    set tv' := max tv ((T'.pl.manStart (k + 1) + s1) / 2)
    have htv'1 : tv ≤ tv' := le_max_left _ _
    have htv'2 : T'.pl.manStart (k + 1) < tv' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have htv'3 : tv' < s1 := max_lt htv2 (by linarith)
    refine ⟨tv', by rw [htIn]; exact htv1.trans_le htv'1, htv'3, fun t' ht' ↦
        ?_, ?_, fun t' ht' ↦ ?_, ?_, hΛ.1, hΛ.2⟩
    · rw [Nat.add_sub_cancel] at ht'
      have hle : t' ≤ s1 := by grind
      rw [← (hgr t' ⟨ht'.1, hle⟩).2.2]
      exact (hburn R hKin).1 t' ⟨ht'.1, hle⟩ (by rw [Nat.add_sub_cancel]; exact ht'.2)
    · intro s hs t ht hst
      have hsI : s ∈ Icc (T'.pl.tIn (k + 1)) s1 :=
        ⟨by rw [htIn]; linarith [hs.1, htv1, htv'1], hs.2⟩
      have htI : t ∈ Icc (T'.pl.tIn (k + 1)) s1 :=
        ⟨by rw [htIn]; linarith [ht.1, htv1, htv'1], ht.2⟩
      rw [← (hgr s hsI).1, ← (hgr t htI).1]
      have := hsel.dip s t (htv'1.trans hs.1) hst ht.2
      linarith
    · exact hpos t' ⟨htv'2.trans_le ht'.1, ht'.2⟩
    · rw [← (hgr s1 ⟨by rw [htIn]; exact htk1.le, le_rfl⟩).2.1]
      exact hsel.parks
  have hLanded : T'.LandedR (k + 1) := ⟨by simpa only [Nat.add_sub_cancel] using hramp1, hbirth⟩
  refine ⟨fun m hm1 hm ↦ ?_, fun m hm1 hm ↦ ⟨?_, ?_, ?_⟩, hbirth, hramp1⟩
  · rcases Nat.lt_or_ge m (k + 1) with h | h
    · exact PDEIface.ofPDE_childBuilt_transport g κc Pr K hK χ₀ hχ T T' k hrun.agrees hmonoT Cr m
          (by omega) (hD.built m hm1 (by omega))
    · rw [show m = k + 1 by omega]
      change T'.StageSizesAtRing K hK χ₀ hχ Cr (k + 1) (T'.pl.t (k + 1))
      exact hgrowCr.2 hLanded le_rfl
  · change T'.StagePDEAtRing Cn m s1
    exact stagePDEAtRing_mono T' Cr Cn hCrCn' m s1 (hPDE_Cr m hm1 hm)
  · rcases Nat.lt_or_ge m (k + 1) with h | h
    · exact hsizesCn m hm1 (by omega)
    · rw [show m = k + 1 by omega]
      change T'.StageSizesAtRing K hK χ₀ hχ Cn (k + 1) (T'.pl.t (k + 1))
      exact hgrowCn.2 hLanded le_rfl
  · rcases Nat.lt_or_ge m (k + 1) with h | h
    · exact (hrec1.2.2.1 m hm1 (by omega)).2
    · rw [show m = k + 1 by omega]
      change T'.ForceOKAtRing K (k + 1) s1
      exact force_on_era_ring K hK T' Cr (k + 1) s1 hCg (hthr48 hCg) hgrowCr.1 hburn

end Main
end Tower
end EulerBlowup.Ring
