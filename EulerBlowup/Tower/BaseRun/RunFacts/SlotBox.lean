/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.StageStep.StepRecords.RunFacts.History
import BoussinesqBlowup.Tower.BaseRun.Drive.Estimates
import BoussinesqBlowup.TowerEstimates.PDE
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates
import PDE.FDeriv.PartialDeriv.Transforms

import BoussinesqBlowup.ReducedSystem.LandingWindows
public import BoussinesqBlowup.Tower.BaseRun.Exists
import BoussinesqBlowup.TowerData.Escalation
import EulerBlowup.Steering.Flow
public import EulerBlowup.Evolution.StageLaws.InitialRun
import EulerBlowup.TowerData.Base
import EulerBlowup.TowerData.Threshold
import EulerBlowup.TowerData.RunClass
import EulerBlowup.TowerData.ReducedLayer
import EulerBlowup.Evolution.PDE.BackgroundRows
import EulerBlowup.Evolution.PDE.JetRows
import CAS.CEGA
import EulerBlowup.Layer.TimeRates.Weights.Radial
import EulerBlowup.StageStep.NextStage.ChainClosed.Continuity
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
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
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# The base prefix, the run facts and the slot box

We define the base prefix `IsBasePrefixRing`, a tower frozen on the base background up to the start
of the manoeuvre, and the facts `BaseRunFactsPre` and `BaseRunFactsAt` that a partial base run
carries. On a run that agrees with the prefix, layer 1 is frozen up to the manoeuvre start
(`prefix_frozen_transport`), and the steering angle and its derivative vanish there
(`base_drive_window_ring`). With the run facts the realised dressing of a base run lies in the slot
box (`base_slotbox_ring`) and the stage sizes hold at parking (`base_sizes_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring PDE

namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T₀ : TowerData g κc Pr)

/-- A base prefix: a tower `T₀` frozen on the base background up to the start of the first manoeuvre
at `L1free/√(κ_c A₀)`. It has base parameters `p`, the base conditions, `β₁ = 1/80` and gain `Λ₁`,
zero steering angle, no base shear or base flow, a frozen first layer, centre and nodes 0 and 1 at
the origin at time 0, the base schedule, and for every control member it is a partial run of itself
up to the manoeuvre start. -/
structure IsBasePrefixRing (pde : PDEIface g κc Pr) (Kop : KOp) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams) (Λ₁ : ℝ) :
    Prop where
  /-- The base parameters of the planar tower are `p`. -/
  base : T₀.pl.base = p
  /-- The gain of the first layer is `Λ₁`. -/
  lam1 : (T₀.pl.P 1).Λ = Λ₁
  /-- The base conditions `BaseOKRing Cg b` hold. -/
  baseOK : T₀.BaseOKRing Cg b
  /-- The first stage starts at time `t_0 = 0`. -/
  t_zero : T₀.pl.t 0 = 0
  /-- The first manoeuvre starts at `firstFreeLength / √(κc A₀)` of `p`. -/
  manStart : T₀.pl.manStart 1 = p.firstFreeLength / Real.sqrt (κc * p.A0)
  /-- The first manoeuvre starts at a positive time. -/
  manStart_pos : 0 < T₀.pl.manStart 1
  /-- The first manoeuvre starts no later than `t_1`. -/
  manStart_le_t1 : T₀.pl.manStart 1 ≤ T₀.pl.t 1
  /-- The first layer has `β₁ = 1/80`. -/
  beta1 : (T₀.pl.P 1).β = 1 / 80
  /-- On `[0, manStart 1]`, the steering angle `ψ` and its derivative vanish. -/
  psi_zero : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.ψ t' = 0 ∧ deriv T₀.pl.ψ t' = 0
  /-- On `[0, manStart 1]`, the base shear `Om0`, the base velocity `uL 0` and the base
  vorticity `omL 0` vanish. -/
  inert : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.Om0 t' = 0 ∧ (∀ x, T₀.pl.uL 0 t' x = 0) ∧
    (∀ x, T₀.pl.omL 0 t' x = 0)
  /-- On `[0, manStart 1]`, the first layer is frozen: the level `⟪(xiN 1)^⊥, xiN 0⟫` is 1, the
  child slope `childC 0` and the strain `Strue 0` vanish, the phase `X 1` is `x ↦ x 0`, and the
  propagator `Phi 1 t' s` is the identity for `s ∈ [0, manStart 1]`. -/
  frozen : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1),
    inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1 ∧ T₀.pl.childC 0 t' = 0 ∧
    T₀.pl.Strue 0 t' = 0 ∧
    (∀ x, T₀.pl.X 1 t' x = x 0) ∧
    (∀ s ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.Phi 1 t' s = ContinuousLinearMap.id ℝ R2)
  /-- For `u, s ∈ [0, manStart 1]`, the amplitude propagator `Rhat 1 u s` is the hyperbolic
  rotation `hypRot (√(κc A₀) (u - s))`. -/
  rhat_free : ∀ u ∈ Icc 0 (T₀.pl.manStart 1), ∀ s ∈ Icc 0 (T₀.pl.manStart 1),
    T₀.pl.Rhat 1 u s = Tower.hypRot (Real.sqrt (κc * p.A0) * (u - s))
  /-- The free length satisfies `2 ≤ firstFreeLength` of `p`. -/
  two_le : 2 ≤ p.firstFreeLength
  /-- The centre starts at the origin. -/
  xc_zero : T₀.xc 0 = 0
  /-- The nodes 0 and 1 start at the origin. -/
  nodes_zero : T₀.node 0 0 = 0 ∧ T₀.node 1 0 = 0
  /-- For every control member `c`, `T₀` is a partial run of itself for stage 1 with
  `βnext = 1/80`, `Λnext = Λ₁` and `aPrevNext = aPrev` of layer 1, up to `manStart 1`. -/
  prefixRun : ∀ c : ControlMember flatScheme,
    T₀.IsPartialRun pde Kop T₀ 0 c (1 / 80) Λ₁ (T₀.pl.P 1).aPrev (T₀.pl.manStart 1)
  /-- The base layer has the steering factor `0.45 / √2` and `aPrev = κc A₀`. -/
  sched0 : (T₀.pl.P 0).steer = 0.45 / Real.sqrt 2 ∧ (T₀.pl.P 0).aPrev = κc * p.A0

end TowerData

/-- Being a base prefix does not depend on the gauge exponent. -/
theorem isBasePrefixRing_exponent_irrel {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (pde : PDEIface g κc Pr)
    (Kop : KOp) (C C' : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams) (Λ₁ : ℝ)
    (h : T.IsBasePrefixRing pde Kop C b p Λ₁) : T.IsBasePrefixRing pde Kop C' b p Λ₁ :=
  { h with baseOK := { h.baseOK with } }

/-- On a run that agrees with the base prefix up to the manoeuvre start, layer 1 is frozen: its
phase is `x ↦ x₀`, its propagator is the identity, and its amplitude propagator is the hyperbolic
rotation `hypRot(√(κ_c A₀)(t' - s))`. -/
theorem prefix_frozen_transport (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (T' : TowerData g b.kapC Pr) (t₁ : ℝ)
    (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1))) :
    ∀ t' ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)),
      (∀ x, T'.pl.X 1 t' x = x 0) ∧
      (∀ s ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)), T'.pl.Phi 1 t' s = ContinuousLinearMap.id ℝ R2) ∧
      (∀ s ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)), T'.pl.Rhat 1 t' s =
        Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (t' - s))) := by
  intro t' ht'
  obtain ⟨hagpl, -, -⟩ := hag
  have htIn : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact hT₀.t_zero
  have hsub : ∀ {u : ℝ}, u ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)) → u ∈ Icc 0 (T₀.pl.manStart 1) :=
    fun hu ↦ ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  obtain ⟨hX, hPR⟩ := hagpl.2.2.1 1 le_rfl le_rfl t' ⟨by rw [htIn]; exact ht'.1, ht'.2⟩
  obtain ⟨-, -, -, hX0, hPhi0⟩ := hT₀.frozen t' (hsub ht')
  refine ⟨fun x ↦ by rw [← hX x]; exact hX0 x, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [← (hPR s ⟨by rw [htIn]; exact hs.1, hs.2⟩).1]; exact hPhi0 s (hsub hs)
  · rw [← (hPR s ⟨by rw [htIn]; exact hs.1, hs.2⟩).2]; exact hT₀.rhat_free t' (hsub ht') s (hsub hs)

/-- Near the centre the initial base layer is `Θ₀ sin(N₀ x₁)`, since the profile is 1 there. -/
theorem base_prefix_data_ring_aux_Gam0_near {g : RingGeom} (Pr : Profiles) (b : RingBaseParams g)
    (p : Tower.BaseParams) :
    (fun x : R2 ↦ b.Gam0 p Pr.f x) =ᶠ[𝓝 (0 : R2)]
    (fun x : R2 ↦ (0 : ℝ) + p.Theta0 * Real.sin (p.N0 * x 1)) := by
  filter_upwards [Metric.ball_mem_nhds (0 : R2)
      (by linarith [b.ell0_pos] : 0 < b.ell0 / 2)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hf : Pr.f (b.ell0⁻¹ • x) = 1 := by
    apply Pr.hf.eq_one
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr b.ell0_pos)]
    rw [inv_mul_le_iff₀ b.ell0_pos]; linarith
  simp only [Tower.RingBaseParams.Gam0, hf, mul_one, zero_add]

/-- A function equal to `c + Θ₀ sin(N₀ x₁)` near 0 has partial derivatives `Θ₀ N₀ (e_i)₁` at 0. -/
theorem base_prefix_data_ring_aux_pd_core (p : Tower.BaseParams) (F : R2 → ℝ) (c : ℝ)
    (hF : F =ᶠ[𝓝 (0 : R2)] fun x : R2 ↦ c + p.Theta0 * Real.sin (p.N0 * x 1)) (i : Fin 2) :
    pd i F 0 = (p.Theta0 * p.N0) * (e i : R2) 1 := by
  have h1 : HasFDerivAt (fun x : R2 ↦ x 1) (EuclideanSpace.proj (𝕜 := ℝ)
      (1 : Fin 2) : R2 →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
  have hf : HasFDerivAt (fun x : R2 ↦ c + p.Theta0 * Real.sin (p.N0 * x 1))
      (p.Theta0 • Real.cos (p.N0 * (0 : R2) 1) • p.N0 •
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ)) 0 :=
    (((h1.const_mul p.N0).sin).const_mul p.Theta0).const_add c
  unfold pd; rw [hF.fderiv_eq, hf.fderiv]
  simp; ring

/-- On the base window the steering angle and its derivative vanish up to the manoeuvre start, and
after it every reference solution of `ψ' = -Strue 0` started at the manoeuvre start vanishes. -/
theorem base_drive_window_ring {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (βnext t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b) :
    (∀ s ∈ Icc (T₀.pl.t 0) (min t₁ (T'.pl.manStart 1)), T'.pl.ψ s = 0 ∧ deriv T'.pl.ψ s = 0) ∧
    (T'.pl.manStart 1 ≤ t₁ → ∀ ψref : ℝ → ℝ, ψref (T'.pl.manStart 1) = T'.pl.ψ (T'.pl.manStart 1) →
      (∀ t' ∈ Icc (T'.pl.manStart 1) t₁,
        HasDerivWithinAt ψref (-(T'.pl.Strue 0 t')) (Icc (T'.pl.manStart 1) t₁) t') →
      ∀ s ∈ Icc (T'.pl.manStart 1) t₁, ψref s = 0) := by
  obtain ⟨hA, -, -, hkt₁, hkms, -, -, -, -, -, -, hwin, hsmooth,
      ⟨hdiff0, hdifft₁, hder0⟩, -, -, -, -, -, -⟩ := id hrun
  have ht0' : T'.pl.t 0 = T₀.pl.t 0 := (hA.pl.times 0 le_rfl).1
  have ha : T₀.pl.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  rw [ha] at hkt₁ hkms hwin hdiff0 hder0 ⊢
  have hψ0 : T'.pl.ψ 0 = 0 := hB'.rest.1
  set m : ℝ := min t₁ (T'.pl.manStart 1) with hm
  have hψdiff : ∀ u ∈ Icc 0 t₁, DifferentiableAt ℝ T'.pl.ψ u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h1 | h1
    · rw [← h1]; exact hdiff0
    rcases eq_or_lt_of_le hu.2 with h2 | h2
    · rw [h2]; exact hdifft₁
    exact ((hsmooth.differentiableOn (by simp)) u hu).differentiableAt (Icc_mem_nhds h1 h2)
  have hwin' : ∀ s ∈ Icc 0 m, T'.pl.ψ s = 0 ∧ deriv T'.pl.ψ s = 0 := by
    rcases hkt₁.lt_or_eq with h01 | h01
    swap
    · intro s hs
      have hm0 : m = 0 := by rw [hm, ← h01]; exact min_eq_left hkms.le
      rw [hm0] at hs
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      rw [hs0]; refine ⟨hψ0, ?_⟩
      rw [hder0, show ∀ u, T'.StrueR 0 u = T'.pl.Strue 0 u from fun u ↦ rfl,
        Tower.base_drive_Strue_zero, neg_zero]
    have hmpos : 0 < m := lt_min h01 hkms
    have hder : ∀ s ∈ Icc 0 m, deriv T'.pl.ψ s = 0 := by
      intro s hs
      have h1 : HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ s) (Icc 0 m) s :=
        (hψdiff s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).hasDerivAt.hasDerivWithinAt
      have h2 := hwin s hs
      rw [show ∀ u, T'.StrueR 0 u = T'.pl.Strue 0 u from fun u ↦ rfl] at h2
      rw [Tower.base_drive_Strue_zero, neg_zero] at h2
      exact (uniqueDiffOn_Icc hmpos s hs).eq_deriv _ h1 h2
    have hzero : ∀ s ∈ Icc 0 m, HasDerivWithinAt T'.pl.ψ 0 (Icc 0 m) s := by
      intro s hs
      have h :=
        (hψdiff s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).hasDerivAt.hasDerivWithinAt (s := Icc 0 m)
      rw [hder s hs] at h; exact h
    have hcont : ContinuousOn T'.pl.ψ (Icc 0 m) := fun s hs ↦ (hzero s hs).continuousWithinAt
    intro s hs
    refine ⟨?_, hder s hs⟩
    have hc := constant_of_has_deriv_right_zero hcont (fun x hx ↦
      (hzero x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))) s hs
    rw [hc, hψ0]
  refine ⟨hwin', fun hms ψref hinit hrefder s hs ↦ ?_⟩
  have hmsm : T'.pl.manStart 1 ∈ Icc 0 m := ⟨hkms.le, le_min hms le_rfl⟩
  have hrefm : ψref (T'.pl.manStart 1) = 0 := by rw [hinit, (hwin' _ hmsm).1]
  have hzero : ∀ u ∈ Icc (T'.pl.manStart 1) t₁,
      HasDerivWithinAt ψref 0 (Icc (T'.pl.manStart 1) t₁) u := by
    intro u hu; have h := hrefder u hu; rw [Tower.base_drive_Strue_zero, neg_zero] at h; exact h
  have hcont : ContinuousOn ψref (Icc (T'.pl.manStart 1) t₁) :=
    fun u hu ↦ (hzero u hu).continuousWithinAt
  rcases eq_or_lt_of_le hs.1 with h | _
  · rw [← h]; exact hrefm
  have hc := constant_of_has_deriv_right_zero hcont (fun x hx ↦
    (hzero x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))) s hs
  rw [hc, hrefm]

/-- `s ↦ 1/(c + ψ s)` is smooth when `ψ` is smooth and `c + ψ > 0`. -/
theorem base_velocity_siteJets_ring_s_asm_1_aux_inv_smooth {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ)
    (hden : ∀ s, 0 < c + ψ s) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ ((c + ψ s) ^ 1)⁻¹) := by
  refine ContDiff.inv ?_ (fun s ↦ pow_ne_zero _ (hden s).ne')
  exact (contDiff_const.add hψ).pow 1

/-- Derivatives of `c₀ sin⟪ξ, x⟫ + d₀ cos⟪ξ, x⟫` of length `n` are at most `(|c₀| + |d₀|) ‖ξ‖^n`. -/
theorem base_velocity_siteJets_ring_s_asm_1_aux_trig_jet (ξ : R2) (c₀ d₀ : ℝ)
    (w : List (Fin 2)) (y : R2) :
    |iteratedPartialDeriv w (fun x : R2 ↦
        c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) y| ≤
      (|c₀| + |d₀|) * ‖ξ‖ ^ w.length := by
  obtain ⟨c, d, hcd, heq⟩ := TowerEstimates.backgroundRows_above_aux_iter_trig ξ c₀ d₀ w
  rw [heq]
  calc |c * Real.sin (inner ℝ ξ y) + d * Real.cos (inner ℝ ξ y)|
      ≤ |c * Real.sin (inner ℝ ξ y)| + |d * Real.cos (inner ℝ ξ y)| := abs_add_le _ _
    _ ≤ |c| + |d| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    _ ≤ _ := hcd

/-- `y ↦ 1/(c + ψ(y₁))` is smooth on the plane when `ψ` is smooth and `c + ψ > 0`. -/
theorem base_velocity_siteJets_ring_s_asm_1_aux_inv_smooth2 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (c : ℝ) (hden : ∀ s, 0 < c + ψ s) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 ↦ ((c + ψ (y 1)) ^ 1)⁻¹) :=
  (base_velocity_siteJets_ring_s_asm_1_aux_inv_smooth hψ c hden).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff

/-- The axisymmetric velocity of a smooth stream function cut off by the base profile is smooth. -/
theorem base_velocity_siteJets_ring_s_asm_1_aux_v0_smooth (g : RingGeom) (b : RingBaseParams g)
    (Pr : Profiles) (Φ : R2 → ℝ) (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (vOfPsi g (fun y ↦ Φ y * Pr.f (b.ell0⁻¹ • y))) := by
  have hr₀ := g.r₀_pos
  have hℓ := b.ell0_pos
  have hℓR := b.ell0_le
  have hRr := g.R₀_le
  obtain ⟨ψc, hψs, hψeq, hψb, -⟩ :=
    Layer.timeRows_weights_ring_s_asm_1_aux_clamp (g.r₀ / 4) (by positivity)
  have hden : ∀ s, 0 < g.r₀ + ψc s := fun s ↦ by grind
  set Ψ : R2 → ℝ := fun y ↦ Φ y * Pr.f (b.ell0⁻¹ • y) with hΨ
  have hfs : ContDiff ℝ ∞ Pr.f := Pr.hf.smooth.smooth
  have hΨs : ContDiff ℝ ∞ Ψ := hΦ.mul (hfs.comp (contDiff_id.const_smul b.ell0⁻¹))
  have hzero : ∀ y : R2, b.ell0 < ‖y‖ → Ψ y = 0 := by
    intro y hy
    have : Pr.f (b.ell0⁻¹ • y) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have h1 := Pr.hf.smooth.support_subset hmem
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ,
        inv_mul_lt_iff₀ hℓ, mul_one] at h1
      linarith
    simp [hΨ, this]
  have hpd0 : ∀ (i : Fin 2) (y : R2), b.ell0 < ‖y‖ → pd i Ψ y = 0 := by
    intro i y hy
    have hev : Ψ =ᶠ[𝓝 y] fun _ ↦ 0 := by
      have ho : IsOpen {z : R2 | b.ell0 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      exact Filter.eventuallyEq_of_mem (ho.mem_nhds hy) fun z hz ↦ hzero z hz
    change fderiv ℝ Ψ y (e i) = 0
    rw [hev.fderiv_eq]; simp
  have hpds : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i Ψ) := fun i ↦ by
    unfold pd; exact (hΨs.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hW : ContDiff ℝ ∞ (fun y : R2 ↦ ((g.r₀ + ψc (y 1)) ^ 1)⁻¹) :=
    base_velocity_siteJets_ring_s_asm_1_aux_inv_smooth2 hψs g.r₀ hden
  have heq : vOfPsi g Ψ = fun y ↦
      -(((g.r₀ + ψc (y 1)) ^ 1)⁻¹) • (-(pd 1 Ψ y) • e 0 + (pd 0 Ψ y) • e 1) := by
    funext y
    change -((Ring3D.rr g.r₀ y)⁻¹) • perpGrad Ψ y = _
    by_cases hy : |y 1| ≤ g.r₀ / 4
    · simp only [Ring3D.rr, perpGrad, pow_one, hψeq (y 1) hy]
    · push Not at hy
      have hy' : b.ell0 < ‖y‖ := by
        have h1 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this
        linarith
      simp only [perpGrad, hpd0 0 y hy', hpd0 1 y hy', neg_zero, zero_smul, add_zero, smul_zero]
  rw [heq]
  exact hW.neg.smul (((hpds 1).neg.smul contDiff_const).add ((hpds 0).smul contDiff_const))

namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T₀ : TowerData g κc Pr)

/-- Facts carried by a partial base run `T'` up to `t₁`: it is a regular partial run that agrees
with the prefix, stays within the horizon `manStart + 4/ϖ₀`, has the base conditions, and keeps the
stretching rate below `μδ`, the centre, node 0 and the travelled distance within `ρ`, the phase
offset below `Kφ`, the swirl gradient at node 1 within the relative `κδ` of `Θ₀ N₀ ξ₀`, and `|∫μ|`
and `|κ_C/κ_c - 1|` below `10⁻³`, with `0 < ψ₀(1) ≤ 1/100` and positive slow rate. -/
structure BaseRunFactsPre (pde : PDEIface g κc Pr) (Kop : KOp) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (T' : TowerData g κc Pr) (c : ControlMember flatScheme) (t₁ μδ ρ κδ Kφ : ℝ) : Prop where
  /-- `T'` is a partial run of `T₀` for stage 1 with `βnext = 1/80` and the gain and `aPrev` of
  layer 1 of `T₀`, up to `t₁`. -/
  run : T₀.IsPartialRun pde Kop T' 0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁
  /-- The base conditions `BaseOKRing Cg b` hold for `T'`. -/
  baseOK : T'.BaseOKRing Cg b
  /-- The excursion length of the control member satisfies `c.D ≤ rbD2`. -/
  D_le : c.D ≤ rbD2
  /-- The time `t₁` is within the horizon `manStart 1 + 4 / varpiS 0` of `T'`. -/
  horizon : t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0
  /-- `T'` is regular through stage 1 up to `t₁` (`RunRegular 0 t₁`). -/
  regular : T'.RunRegular 0 t₁
  /-- The first manoeuvre of `T₀` starts no later than `t₁`. -/
  manStart_le : T₀.pl.manStart 1 ≤ t₁
  /-- The runs `T₀` and `T'` satisfy `RunsAgreeUpTo` for stage 0 up to `manStart 1` of `T₀`. -/
  agree : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1)
  /-- The time `t₁` is at most `T'.pl.t 1`. -/
  le_t1 : t₁ ≤ T'.pl.t 1
  /-- The constants `μδ`, `ρ`, `κδ` and `Kφ` are nonnegative. -/
  nonneg : 0 ≤ μδ ∧ 0 ≤ ρ ∧ 0 ≤ κδ ∧ 0 ≤ Kφ
  /-- The constants `μδ`, `κδ` and `Kφ` are at most 1. -/
  le_one : μδ ≤ 1 ∧ κδ ≤ 1 ∧ Kφ ≤ 1
  /-- The radius satisfies `ρ ≤ min (ℓ₀ / 4) (R₀ / 2)`, with `ℓ₀ = b.ell0`. -/
  core : ρ ≤ min (b.ell0 / 4) (g.R₀ / 2)
  /-- On `[0, t₁]`: `muBar ≤ μδ`; the centre, the distance `dTot 0`, node 1 and its offset
  `nodeRel 1` are within `ρ`; the rate `mu` of `nbg 1 t₁` is within `μδ` and its integral `imu`
  within `μδ t₁`; `|κ_C / κc - 1| ≤ κδ`; the phase `N₀ (⟪ξ₀, node 1 - xc⟫ + basePhaseOff)` is
  within `κδ`; and `|⟪xi 1, nodeRel 1⟫| ≤ N 1 ^ (1 - betaL 1) · ρ`. -/
  conf : ∀ s ∈ Icc 0 t₁, T'.muBar s ≤ μδ ∧ ‖T'.xc s‖ ≤ ρ ∧ T'.dTot 0 s ≤ ρ ∧
    ‖T'.node 1 s‖ ≤ ρ ∧ ‖T'.nodeRel 1 s‖ ≤ ρ ∧
    |(T'.nbg 1 t₁).mu s| ≤ μδ ∧ |(T'.nbg 1 t₁).imu s| ≤ μδ * t₁ ∧
    |(T'.nbg 1 t₁).kappaC s / κc - 1| ≤ κδ ∧
    |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.node 1 s - T'.xc s) + T'.basePhaseOff s)| ≤ κδ ∧
    |inner ℝ (T'.pl.xi 1 s) (T'.nodeRel 1 s)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ
  /-- For `s ∈ (0, t₁]`, on `[0, s]` the rate `mu` of `nbg 1 s` is within 1, its integral `imu`
  within `s`, and the rate is continuous. -/
  muRows : ∀ s ∈ Ioc 0 t₁, (∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ 1 ∧ |(T'.nbg 1 s).imu u| ≤ 1 * s) ∧
    ContinuousOn (T'.nbg 1 s).mu (Icc 0 s)
  /-- The velocity `xcDot` of the centre is continuous on `[0, t₁]`. -/
  xcDot_cont : ContinuousOn T'.xcDot (Icc 0 t₁)
  /-- The rate `mu` of `nbg 1 t₁` is continuous on `[0, t₁]`. -/
  mu_cont : ContinuousOn (T'.nbg 1 t₁).mu (Icc 0 t₁)
  /-- The buoyancy `kappaC` of `nbg 1 t₁` is `C¹` on `[0, t₁]`. -/
  kapC_C1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁)
  /-- For some `μbar, κbar, εD ≥ 0`, on `[0, t₁]` the rate `mu` of `nbg 1 t₁` is within `μbar`
  and its integral within `μbar t₁`, `|κ_C / κc - 1| ≤ κbar`, and the deformation `D` is within
  `εD` of `ψ' J + Om0 · e₂^⊥⟨e₂, ·⟩` with `e₂ = frameE2 ψ`; moreover `0 ≤ κδ ≤ 1` and the five
  budget inequalities hold, with the bounds `0.0008`, `10⁻⁴`, `0.0002`, `10⁻⁴ ψ₀` and
  `10⁻⁶ ψ₀²`, `ψ₀ = psi0 1`. -/
  budget : ∃ μbar κbar εD : ℝ, (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
        |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁) ∧
    (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / κc - 1| ≤ κbar) ∧
    (∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) ∧
    0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 0 ≤ κδ ∧ κδ ≤ 1 ∧
      4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 ∧
      εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 ∧
      24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) * εD /
        Real.sqrt (κc * T'.pl.base.A0) ≤ 0.0002 ∧
      εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4 ∧
      εD * t₁ * (1 + Real.sqrt (κc * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6
  /-- On `[0, t₁]`, the swirl gradient `G` of `nbg 1 t₁` is `c Θ₀ N₀ ξ₀` with `|c - 1| ≤ κδ`. -/
  gNode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
        (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s
  /-- On `[0, t₁]`, `|imu|` and `|κ_C / κc - 1|` of `nbg 1 t₁` and the phase
  `N₀ (⟪ξ₀, node 1 - xc⟫ + basePhaseOff)` are at most `10⁻³`. -/
  close : ∀ s ∈ Icc 0 t₁, |(T'.nbg 1 t₁).imu s| ≤ 1e-3 ∧ |(T'.nbg 1 t₁).kappaC s / κc - 1| ≤ 1e-3 ∧
    |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.node 1 s - T'.xc s) + T'.basePhaseOff s)| ≤ 1e-3
  /-- The first layer has `0 < psi0 1`. -/
  psi0_pos : 0 < T'.pl.psi0 1
  /-- The first layer has `psi0 1 ≤ 1/100`. -/
  psi0_le : T'.pl.psi0 1 ≤ 1 / 100
  /-- The slow rate `varpiS 0` is positive. -/
  varpi_pos : 0 < T'.pl.varpiS 0
  /-- On `[0, t₁]`, node 0 is within `ρ` of the origin and `|basePhaseOff| ≤ Kφ`. -/
  node0 : ∀ s ∈ Icc 0 t₁, ‖T'.node 0 s‖ ≤ ρ ∧ |T'.basePhaseOff s| ≤ Kφ

/-- Run facts of a partial base run at `t₁`: `BaseRunFactsPre`, the planar base drive, the child
slope at most `5.5`, the landing margins after a crossing, `|ψ'| ≤ 1`, the base shear at most
`3.3 √(κ_c A₀)`, the stretch of `ξ₁` in `[2^(-1/2), 8/ψ₀]`, the level within `10⁻⁴` of 1, positive
growth at the manoeuvre start, and a `C¹` dressing in the realized big box and an additive box with
`ε ≤ 0.0008`, `η ≤ 0.0002`, solved by the reduced run from the planar base state. -/
structure BaseRunFactsAt (pde : PDEIface g κc Pr) (Kop : KOp) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (T' : TowerData g κc Pr) (c : ControlMember flatScheme) (t₁ μδ ρ κδ Kφ : ℝ) : Prop where
  /-- The facts `BaseRunFactsPre` of `T'` at `t₁`. -/
  pre : T₀.BaseRunFactsPre pde Kop Cg b T' c t₁ μδ ρ κδ Kφ
  /-- The planar towers `T₀.pl` and `T'.pl` satisfy `Tower.BaseDrive` at `t₁`. -/
  drive : Tower.BaseDrive T₀.pl T'.pl t₁
  /-- For `u ∈ [0, t₁]` from the manoeuvre start of layer 1 on, the child slope `childC 0 u` is
  at most `5.5`. -/
  childC_le : ∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5
  /-- If `Evolution.Crossed T' 0 sv`, the slow time `slow 0 t₁` is at most `sv + c.D + 1/20`. -/
  crossMargin : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20
  /-- If `Evolution.Crossed T' 0 sv`, the slow time `slow 0 t₁` is at most `sv + c.D`. -/
  slowLand : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D
  /-- On `[0, t₁]`, `ψ` is differentiable and `|ψ'| ≤ 1`. -/
  dpsi_le : ∀ s ∈ Icc 0 t₁, DifferentiableAt ℝ T'.pl.ψ s ∧ |deriv T'.pl.ψ s| ≤ 1
  /-- On `[0, t₁]`, the base shear satisfies `|Om0| ≤ 3.3 √(κc A₀)`. -/
  om0_le : ∀ s ∈ Icc 0 t₁, |T'.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (κc * T'.pl.base.A0)
  /-- On `[0, t₁]`, the norm of `xiN 1` lies in `[2^(-1/2), 8 / psi0 1]`. -/
  stretch : ∀ u ∈ Icc 0 t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 u‖ ∧
    ‖T'.pl.xiN 1 u‖ ≤ 8 / T'.pl.psi0 1
  /-- On `[0, t₁]`, the level `⟪(xiN 1)^⊥, xiN 0⟫` is within `10⁻⁴` of 1. -/
  level : ∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4
  /-- The growth of layer 1 at its manoeuvre start is positive. -/
  growth_manStart : 0 < T'.pl.growth 1 (T'.pl.manStart 1)
  /-- For some `C¹` dressing `dR` in the realized big box and in an additive box with
  `εR ≤ 0.0008` and `ηR ≤ 0.0002`, the reduced run `zOf 0` solves the dressed reduced system
  of `dR` on the slow times `[0, slow 0 t₁]` with the input `ψ / psi0 1`, and starts at the
  state `rsInit` built from the growth `G` of layer 1 at its manoeuvre start and
  `tanh (√(κc A₀) · manStart 1) · G`. -/
  dressed : ∃ (dR : ReducedSystem.Dressing) (εR ηR : ℝ), dR.IsC1 ∧ dR.InRealizedBigBox ∧
    dR.InAdditiveBox εR ηR ∧ εR ≤ 0.0008 ∧ ηR ≤ 0.0002 ∧
    ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
      T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁) ∧
    T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
      (Real.tanh (Real.sqrt (κc * T'.pl.base.A0) * T'.pl.manStart 1) *
        T'.pl.growth 1 (T'.pl.manStart 1))

end TowerData

/-- On the base stage the first multiplicative slot of the realized dressing vanishes. -/
private theorem base_slotbox_ring_s_lit3_1_aux_eps1 {κ : ℝ} {Pr : Profiles}
    (T' : BoussinesqBlowup.Tower.TowerData κ Pr)
    (s : ℝ) : T'.realEps1 0 s = 0 := by
  have hA : 0 < T'.base.A0 := lt_of_lt_of_le one_pos T'.base.A0_ge
  unfold Tower.TowerData.realEps1
  rw [chain_drive_man_budget_aux_Agrad0, chain_drive_man_budget_aux_Agrad0,
      div_self hA.ne', sub_self]

/-- On the base stage the third slot is the ratio of the levels `⟪ξ₁^⊥, ξ₀⟫` at time `s` and at the
manoeuvre start, minus 1. -/
private theorem base_slotbox_ring_s_lit3_1_aux_eps3_id {κ : ℝ} {Pr : Profiles}
    (T' : BoussinesqBlowup.Tower.TowerData κ Pr) (hκ : 0 < κ)
    (hσ1 : 0 < T'.Aflat4 1) (hψ : T'.psi0 1 ≠ 0)
    (hlev0 : inner ℝ (perp (T'.xiN 1 (T'.manStart 1))) (T'.xiN 0 (T'.manStart 1)) ≠ 0) (s : ℝ) :
    T'.realEps3 0 s =
      inner ℝ (perp (T'.xiN 1 (T'.ofSlow 0 s))) (T'.xiN 0 (T'.ofSlow 0 s)) /
        inner ℝ (perp (T'.xiN 1 (T'.manStart 1))) (T'.xiN 0 (T'.manStart 1)) - 1 := by
  have hA : 0 < T'.base.A0 := lt_of_lt_of_le one_pos T'.base.A0_ge
  have hn : ∀ t, ‖T'.xiN 0 t‖ = 1 := fun t ↦ by
    unfold Tower.TowerData.xiN; rw [ite_eq_left rfl];
        exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hσ0 : 0 < Real.sqrt (κ * T'.Agrad 0 (T'.manStart (0 + 1))) := by
    rw [chain_drive_man_budget_aux_Agrad0]; exact Real.sqrt_pos.2 (mul_pos hκ hA)
  unfold Tower.TowerData.realEps3 Tower.TowerData.levelScale Tower.TowerData.varpiS
  simp only [zero_add, hn, inv_one, one_smul] at hlev0 ⊢
  field_simp

/-- Arithmetic: `|L/L_m - 1| ≤ 0.0015` when `L` and `L_m` are within `10⁻⁴` of 1. -/
private theorem base_slotbox_ring_s_lit3_1_aux_eps3_bd {L Lm εL : ℝ} (hεL : εL ≤ 1e-4)
    (hL : |L - 1| ≤ εL)
    (hLm : |Lm - 1| ≤ εL) :
    |L / Lm - 1| ≤ 0.0015 := by
  have h1 := abs_le.mp hL
  have h2 := abs_le.mp hLm
  have hLm0 : 0 < Lm := by linarith
  rw [div_sub_one hLm0.ne', abs_div, abs_of_pos hLm0, div_le_iff₀ hLm0]
  have : |L - Lm| ≤ 2 * εL := by grind
  nlinarith [abs_nonneg (L - Lm)]

/-- On the base stage the second slot is `q` times the level at the manoeuvre start over the level
at time `s`, minus 1. -/
private theorem base_slotbox_ring_s_lit3_1_aux_eps2_id {κ : ℝ} {Pr : Profiles}
    (T' : BoussinesqBlowup.Tower.TowerData κ Pr)
    (hκ : 0 < κ) (s q : ℝ)
    (hψ : T'.psi0 1 ≠ 0)
    (hG : T'.Glt 1 (T'.ofSlow 0 s) = -(T'.base.A0 * q) • T'.xiN 0 (T'.ofSlow 0 s))
    (hA4 : T'.Aflat4 1 = T'.base.A0)
    (hL : inner ℝ (perp (T'.xiN 1 (T'.ofSlow 0 s))) (T'.xiN 0 (T'.ofSlow 0 s)) ≠ 0) :
    T'.realEps2 0 s = q * inner ℝ (perp (T'.xiN 1 (T'.manStart 1))) (T'.xiN 0 (T'.manStart 1)) /
      inner ℝ (perp (T'.xiN 1 (T'.ofSlow 0 s))) (T'.xiN 0 (T'.ofSlow 0 s)) - 1 := by
  have hA : 0 < T'.base.A0 := lt_of_lt_of_le one_pos T'.base.A0_ge
  set u := T'.ofSlow 0 s with hu
  set ξ := T'.xiN 1 u with hξ
  set L := inner ℝ (perp ξ) (T'.xiN 0 u) with hLdef
  set Lm := inner ℝ (perp (T'.xiN 1 (T'.manStart 1))) (T'.xiN 0 (T'.manStart 1)) with hLmdef
  have hw : T'.xiN 0 u = frameE2 (T'.ψ u) := by unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
  have hwm : T'.xiN 0 (T'.manStart (0 + 1)) = frameE2 (T'.ψ (T'.manStart 1)) := by
    unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
  have hn : ‖T'.xiN 0 u‖ = 1 := by
    rw [hw]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hnm : ‖T'.xiN 0 (T'.manStart (0 + 1))‖ = 1 := by
    rw [hwm]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hsq : ‖ξ‖ ^ 2 = inner ℝ ξ (T'.xiN 0 u) ^ 2 + L ^ 2 := by
    have h1 := Tower.flow_shear_aux_norm_sq ξ (T'.ψ u)
    rw [← hw] at h1
    have h2 : inner ℝ (perp (T'.xiN 0 u)) ξ = -L := by
      rw [hLdef, inner_perp_left, real_inner_comm]
    rw [h1, h2, real_inner_comm]; ring
  unfold Tower.TowerData.realEps2 feedDen Tower.TowerData.childC Tower.TowerData.levelScale
      Tower.TowerData.varpiS
  simp only [zero_add]
  rw [hA4, chain_drive_man_budget_aux_Agrad0, hn, hnm, inv_one, one_smul, one_smul, hG]
  simp only [inner_smul_right]
  have hL' : L ≠ 0 := hL
  rw [← hu, ← hξ, ← hLdef, ← hLmdef]
  field_simp
  rw [hsq]
  field_simp
  ring

/-- Arithmetic: `|q L_m/L - 1| ≤ 0.0015` when `q`, `L`, `L_m` are within `10⁻⁴` of 1. -/
private theorem base_slotbox_ring_s_lit3_1_aux_eps2_bd {q L Lm εL δ : ℝ} (hεL : εL ≤ 1e-4)
    (hL : |L - 1| ≤ εL) (hLm : |Lm - 1| ≤ εL)
    (hq : |q - 1| ≤ δ) (hδ : δ ≤ 1e-4) : |q * Lm / L - 1| ≤ 0.0015 := by
  have h1 := abs_le.mp hL
  have h2 := abs_le.mp hLm
  have h3 := abs_le.mp hq
  have hL0 : 0 < L := by linarith
  rw [div_sub_one hL0.ne', abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
  have : q * Lm - L = (q - 1) * Lm + (Lm - L) := by ring
  rw [this]
  have hb : |(q - 1) * Lm + (Lm - L)| ≤ δ * (1 + εL) + 2 * εL := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : |Lm| ≤ 1 + εL := by rw [abs_le]; constructor <;> linarith
    have : |Lm - L| ≤ 2 * εL := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (q - 1), abs_nonneg Lm]
  nlinarith

/-- If `D₁` is a rotation plus a shear along `e₂(ψ)` up to `ε`, its diagonal difference in the frame
`(e₂, e₂^⊥)` is at most `2ε`. -/
private theorem base_slotbox_ring_s_lit3_1_aux_lamAlg (ψ a Ω ε : ℝ) (D₁ : R2 →L[ℝ] R2)
    (hE : ‖D₁ - (a • Evolution.Jop +
      Ω • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 ψ)) (perp (frameE2 ψ)))‖ ≤ ε) :
    |inner ℝ (frameE2 ψ) (D₁ (frameE2 ψ)) - inner ℝ (perp (frameE2 ψ)) (D₁ (perp (frameE2 ψ)))| ≤
        2 * ε := by
  set w : R2 := frameE2 ψ
  set M : R2 →L[ℝ] R2 := a • Evolution.Jop + Ω • ContinuousLinearMap.smulRight (innerSL ℝ w)
      (perp w) with hM
  have hwn : ‖w‖ = 1 := BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hpn : ‖perp w‖ = 1 := by rw [(Evolution.aFun_lipschitz_aux_perp w w).1, hwn]
  have hww : inner ℝ w w = 1 := Tower.flow_shear_aux_frameE2_sq _
  have h0 : inner ℝ w (perp w) = 0 := frame2D_facts_aux_inner_self_perp _
  have h0' : inner ℝ (perp w) (perp (perp w)) = 0 := frame2D_facts_aux_inner_self_perp _
  have hMw : inner ℝ w (M w) = 0 := by
    simp only [hM, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, Evolution.Cof_deriv_along_aux_Jop_apply, inner_add_right,
        real_inner_smul_right, h0, hww]
    ring
  have hMp : inner ℝ (perp w) (M (perp w)) = 0 := by
    have h1 : inner ℝ w (perp w) = 0 := h0
    simp only [hM, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, Evolution.Cof_deriv_along_aux_Jop_apply, inner_add_right,
        real_inner_smul_right, h0', h1]
    ring
  have e : inner ℝ w (D₁ w) - inner ℝ (perp w) (D₁ (perp w)) =
      inner ℝ w ((D₁ - M) w) - inner ℝ (perp w) ((D₁ - M) (perp w)) := by
    simp only [sub_apply, inner_sub_right, hMw, hMp]; ring
  rw [e]
  have b1 : |inner ℝ w ((D₁ - M) w)| ≤ ε := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hwn, one_mul]
    exact ((D₁ - M).le_opNorm w).trans (by rw [hwn, mul_one]; exact hE)
  have b2 : |inner ℝ (perp w) ((D₁ - M) (perp w))| ≤ ε := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hpn, one_mul]
    exact ((D₁ - M).le_opNorm (perp w)).trans (by rw [hpn, mul_one]; exact hE)
  calc |inner ℝ w ((D₁ - M) w) - inner ℝ (perp w) ((D₁ - M) (perp w))|
      ≤ |inner ℝ w ((D₁ - M) w)| + |inner ℝ (perp w) ((D₁ - M) (perp w))| := abs_sub _ _
    _ ≤ 2 * ε := by linarith

/-- On the base stage the linear slot is minus the diagonal difference of `Dlt 1` in the frame of
`ξ₀`, divided by `ϖ₀`. -/
private theorem base_slotbox_ring_s_lit3_1_aux_lamId {κ : ℝ} {Pr : Profiles}
    (T' : BoussinesqBlowup.Tower.TowerData κ Pr) (s : ℝ) :
    T'.realLam 0 s =
      -(inner ℝ (T'.xiN 0 (T'.ofSlow 0 s)) (T'.Dlt 1 (T'.ofSlow 0 s) (T'.xiN 0 (T'.ofSlow 0 s))) -
        inner ℝ (perp (T'.xiN 0 (T'.ofSlow 0 s)))
          (T'.Dlt 1 (T'.ofSlow 0 s) (perp (T'.xiN 0 (T'.ofSlow 0 s))))) / T'.varpiS 0 := by
  have hn : ‖T'.xiN 0 (T'.ofSlow 0 s)‖ = 1 := by
    unfold Tower.TowerData.xiN; rw [ite_eq_left rfl];
        exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  unfold Tower.TowerData.realLam
  simp only [zero_add, hn, one_pow, one_mul, sub_apply, inner_sub_right]
  ring

/-- If `D₁` is a rotation plus a shear up to `ε`, the raw shear read from `D₁` is the shear
amplitude up to `ε (B/ℓ + B²/ℓ²)`. -/
private theorem base_slotbox_ring_s_pot_3_aux_rawAlg (ξ w : R2) (D1 : R2 →L[ℝ] R2) (a Ω ε ℓ B : ℝ)
    (hw : ‖w‖ = 1) (hℓ : 0 < ℓ) (hlev : ℓ ≤ inner ℝ (perp ξ) w) (hB : ‖ξ‖ ≤ B)
    (hE : ‖D1 - (a • Tower.Jop + Ω • ContinuousLinearMap.smulRight (innerSL ℝ w) (perp w))‖ ≤ ε) :
    |((-(inner ℝ ξ (D1 w)) - inner ℝ ((a • Tower.Jop) ξ) w) * inner ℝ (perp ξ) w -
        inner ℝ ξ w * (inner ℝ ξ (D1 (perp w)) - inner ℝ ((a • Tower.Jop) (perp ξ)) w)) /
          inner ℝ (perp ξ) w ^ 2 - Ω| ≤
      ε * (B / ℓ + B ^ 2 / ℓ ^ 2) := by
  obtain ⟨hin, hP, hJ, hS, -⟩ := Tower.base_slotbox_aux_coords
  set M : R2 →L[ℝ] R2 := a • Tower.Jop + Ω • ContinuousLinearMap.smulRight (innerSL ℝ w)
      (perp w) with hM
  set E : R2 →L[ℝ] R2 := D1 - M with hEdef
  have hD1 : ∀ v, D1 v = M v + E v := fun v ↦ by rw [hEdef]; simp
  set L : ℝ := inner ℝ (perp ξ) w with hL
  have hLpos : 0 < L := hℓ.trans_le hlev
  have hL2 : L ^ 2 ≠ 0 := by positivity
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have h := hw
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, hin] at h
    nlinarith [h]
  have hexact : ((-(inner ℝ ξ (M w)) - inner ℝ ((a • Tower.Jop) ξ) w) * L -
      inner ℝ ξ w * (inner ℝ ξ (M (perp w)) - inner ℝ ((a • Tower.Jop) (perp ξ)) w)) =
        Ω * L ^ 2 := by
    cas
  have hsplit : ((-(inner ℝ ξ (D1 w)) - inner ℝ ((a • Tower.Jop) ξ) w) * L -
      inner ℝ ξ w * (inner ℝ ξ (D1 (perp w)) - inner ℝ ((a • Tower.Jop) (perp ξ)) w)) =
      Ω * L ^ 2 + ((-(inner ℝ ξ (E w))) * L - inner ℝ ξ w * inner ℝ ξ (E (perp w))) := by
    rw [hD1 w, hD1 (perp w), inner_add_right, inner_add_right, ← hexact]; ring
  have hEw : |inner ℝ ξ (E w)| ≤ B * ε := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_mul hB ((E.le_opNorm w).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans hB)
    rw [hw, mul_one]; exact hE
  have hEp : |inner ℝ ξ (E (perp w))| ≤ B * ε := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_mul hB ((E.le_opNorm (perp w)).trans ?_) (norm_nonneg _)
        ((norm_nonneg _).trans hB)
    rw [Tower.stepFacts_suppliers_aux_perp_facts.2, hw, mul_one]; exact hE
  have hξw : |inner ℝ ξ w| ≤ B := by
    refine (abs_real_inner_le_norm _ _).trans ?_; rw [hw, mul_one]; exact hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hE
  rw [hsplit, show (Ω * L ^ 2 + ((-(inner ℝ ξ (E w))) * L - inner ℝ ξ w * inner ℝ ξ (E (perp w)))) /
      L ^ 2 - Ω =
    (-(inner ℝ ξ (E w))) / L - (inner ℝ ξ w * inner ℝ ξ (E (perp w))) / L ^ 2 by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_neg, abs_of_pos hLpos,
      abs_of_pos (by positivity : 0 < L ^ 2), abs_mul, mul_add]
  refine add_le_add ?_ ?_
  · rw [div_le_iff₀ hLpos]
    calc |inner ℝ ξ (E w)| ≤ B * ε := hEw
      _ = ε * (B / ℓ) * ℓ := by field_simp
      _ ≤ ε * (B / ℓ) * L := mul_le_mul_of_nonneg_left hlev (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    calc |inner ℝ ξ w| * |inner ℝ ξ (E (perp w))| ≤
          B * (B * ε) := mul_le_mul hξw hEp (abs_nonneg _) hB0
      _ = ε * (B ^ 2 / ℓ ^ 2) * ℓ ^ 2 := by field_simp
      _ ≤ ε * (B ^ 2 / ℓ ^ 2) * L ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ.le hlev 2) (by positivity)

/-- On the base stage the additive slot is at most `ε (B/ℓ + B²/ℓ²)/σ₀ + C_b λ`, from the gradient
error and the linear slot. -/
private theorem base_slotbox_ring_s_pot_3_aux_eta {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (s : ℝ)
    {ε ℓ B lam σ₀ : ℝ} (hσ₀ : σ₀ = Real.sqrt (κc * T.pl.base.A0)) (hσ₀pos : 0 < σ₀)
    (hϖ : T.pl.varpiS 0 = T.pl.psi0 1 * σ₀) (hψ : 0 < T.pl.psi0 1)
    (hD0 : T.pl.Dlt 0 (T.pl.ofSlow 0 s) = deriv T.pl.ψ (T.pl.ofSlow 0 s) • Tower.Jop)
    (hD1 : ‖T.pl.Dlt 1 (T.pl.ofSlow 0 s) - (deriv T.pl.ψ (T.pl.ofSlow 0 s) • Tower.Jop +
        T.pl.Om0 (T.pl.ofSlow 0 s) • ContinuousLinearMap.smulRight
          (innerSL ℝ (T.pl.xiN 0 (T.pl.ofSlow 0 s)))
          (perp (T.pl.xiN 0 (T.pl.ofSlow 0 s))))‖ ≤ ε)
    (hℓ : 0 < ℓ)
    (hlev : ℓ ≤ inner ℝ (perp (T.pl.xiN 1 (T.pl.ofSlow 0 s))) (T.pl.xiN 0 (T.pl.ofSlow 0 s)))
    (hB : ‖T.pl.xiN 1 (T.pl.ofSlow 0 s)‖ ≤ B) (hΩms : T.pl.Om0 (T.pl.manStart 1) = 0)
    (hΛ : |T.pl.realLam 0 s| ≤ lam) {Cb : ℝ} (hC : |T.pl.childC 0 (T.pl.ofSlow 0 s)| ≤ Cb) :
    |T.pl.realEta 0 s| ≤ ε * (B / ℓ + B ^ 2 / ℓ ^ 2) / σ₀ + Cb * lam := by
  have hw : ‖T.pl.xiN 0 (T.pl.ofSlow 0 s)‖ = 1 := by
    unfold Tower.TowerData.xiN; rw [ite_eq_left rfl];
        exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hraw : |T.pl.realRaw 0 s - T.pl.Om0 (T.pl.ofSlow 0 s)| ≤ ε * (B / ℓ + B ^ 2 / ℓ ^ 2) := by
    have h := base_slotbox_ring_s_pot_3_aux_rawAlg (T.pl.xiN 1 (T.pl.ofSlow 0 s))
        (T.pl.xiN 0 (T.pl.ofSlow 0 s))
      (T.pl.Dlt 1 (T.pl.ofSlow 0 s)) (deriv T.pl.ψ (T.pl.ofSlow 0 s)) (T.pl.Om0 (T.pl.ofSlow 0 s)) ε
        ℓ B hw hℓ hlev hB hD1
    have e : T.pl.realRaw 0 s =
        ((-(inner ℝ (T.pl.xiN 1 (T.pl.ofSlow 0 s))
          (T.pl.Dlt 1 (T.pl.ofSlow 0 s) (T.pl.xiN 0 (T.pl.ofSlow 0 s)))) -
        inner ℝ ((deriv T.pl.ψ (T.pl.ofSlow 0 s) • Tower.Jop) (T.pl.xiN 1 (T.pl.ofSlow 0 s)))
          (T.pl.xiN 0 (T.pl.ofSlow 0 s))) *
          inner ℝ (perp (T.pl.xiN 1 (T.pl.ofSlow 0 s))) (T.pl.xiN 0 (T.pl.ofSlow 0 s)) -
        inner ℝ (T.pl.xiN 1 (T.pl.ofSlow 0 s)) (T.pl.xiN 0 (T.pl.ofSlow 0 s)) *
          (inner ℝ (T.pl.xiN 1 (T.pl.ofSlow 0 s))
            (T.pl.Dlt 1 (T.pl.ofSlow 0 s) (perp (T.pl.xiN 0 (T.pl.ofSlow 0 s)))) -
            inner ℝ ((deriv T.pl.ψ (T.pl.ofSlow 0 s) • Tower.Jop)
              (perp (T.pl.xiN 1 (T.pl.ofSlow 0 s)))) (T.pl.xiN 0 (T.pl.ofSlow 0 s)))) /
        inner ℝ (perp (T.pl.xiN 1 (T.pl.ofSlow 0 s))) (T.pl.xiN 0 (T.pl.ofSlow 0 s)) ^ 2 := by
      unfold Tower.TowerData.realRaw; rw [show (0 : ℕ) + 1 = 1 from rfl, hD0]
    rw [e]; exact h
  have hAg0 : T.pl.Agrad 0 (T.pl.manStart (0 + 1)) = T.pl.base.A0 :=
    chain_drive_man_budget_aux_Agrad0 _ _
  have hη : T.pl.realEta 0 s = (T.pl.realRaw 0 s - T.pl.Om0 (T.pl.ofSlow 0 s)) / σ₀ -
      T.pl.realLam 0 s * T.pl.childC 0 (T.pl.ofSlow 0 s) := by
    unfold Tower.TowerData.realEta
    rw [hϖ, hAg0, ← hσ₀]
    unfold Tower.TowerData.Omega; simp only [ite_true, show (0 : ℕ) + 1 = 1 from rfl]
    rw [hΩms, sub_zero]
    field_simp
  rw [hη]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hσ₀pos]; exact div_le_div_of_nonneg_right hraw hσ₀pos.le
  · rw [abs_mul]
    calc |T.pl.realLam 0 s| * |T.pl.childC 0 (T.pl.ofSlow 0 s)| ≤ lam * Cb :=
          mul_le_mul hΛ hC (abs_nonneg _) ((abs_nonneg _).trans hΛ)
      _ = Cb * lam := by ring

/-- Arithmetic: the additive slot bound is at most `10⁻¹⁰` when `200 ε_D ≤ 10⁻¹⁰ ψ₀² σ₀`. -/
private theorem base_slotbox_ring_s_lit3_1_aux_etaArith (εD εL ψ₀ σ₀ ϖ : ℝ) (hεD : 0 ≤ εD)
    (hεL : εL ≤ 1e-4)
    (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1)
    (hσ : 0 < σ₀) (hϖ : ϖ = ψ₀ * σ₀) (hs : εD * 200 ≤ 1e-10 * ψ₀ ^ 2 * σ₀) :
    2 * εD * ((8 / ψ₀) / (1 - εL) + (8 / ψ₀) ^ 2 / (1 - εL) ^ 2) / σ₀ + ψ₀ * (8 / ψ₀) / (1 - εL) *
      (4 * εD / ϖ) ≤ 1e-10 := by
  have hℓ : (0.9999 : ℝ) ≤ 1 - εL := by linarith
  have hℓ0 : 0 < 1 - εL := by linarith
  have hψ2 : 0 < ψ₀ ^ 2 := by positivity
  have a1 : (8 / ψ₀) / (1 - εL) ≤ 8.001 / ψ₀ ^ 2 := by
    rw [div_le_div_iff₀ hℓ0 hψ2]
    have : 8 / ψ₀ * ψ₀ ^ 2 = 8 * ψ₀ := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hψ.ne']
    rw [this]; nlinarith
  have a2 : (8 / ψ₀) ^ 2 / (1 - εL) ^ 2 ≤ 64.02 / ψ₀ ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hψ2]
    have : (8 : ℝ) ^ 2 / ψ₀ ^ 2 * ψ₀ ^ 2 = 64 := by rw [div_mul_cancel₀ _ hψ2.ne']; norm_num
    rw [this]; nlinarith
  have a3 : ψ₀ * (8 / ψ₀) / (1 - εL) ≤ 8.001 := by
    rw [mul_div_cancel₀ _ hψ.ne', div_le_iff₀ hℓ0]; nlinarith
  have a4 : 4 * εD / ϖ ≤ 4 * εD / (ψ₀ ^ 2 * σ₀) := by
    rw [hϖ]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [mul_pos hψ hσ]
  have hsum : (8 / ψ₀) / (1 - εL) + (8 / ψ₀) ^ 2 / (1 - εL) ^ 2 ≤ 72.021 / ψ₀ ^ 2 :=
    (add_le_add a1 a2).trans_eq (by ring)
  have b1 : 2 * εD * ((8 / ψ₀) / (1 - εL) + (8 / ψ₀) ^ 2 / (1 - εL) ^ 2) / σ₀ ≤
      2 * εD * (72.021 / ψ₀ ^ 2) / σ₀ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) hσ.le
  have b2 : ψ₀ * (8 / ψ₀) / (1 - εL) * (4 * εD / ϖ) ≤ 8.001 * (4 * εD / (ψ₀ ^ 2 * σ₀)) :=
    mul_le_mul a3 a4 (by rw [hϖ]; positivity) (by norm_num)
  have e1 : 2 * εD * (72.021 / ψ₀ ^ 2) / σ₀ = 144.042 * (εD / (ψ₀ ^ 2 * σ₀)) := by field_simp; ring
  have e2 : 8.001 * (4 * εD / (ψ₀ ^ 2 * σ₀)) = 32.004 * (εD / (ψ₀ ^ 2 * σ₀)) := by field_simp; ring
  have key : εD / (ψ₀ ^ 2 * σ₀) ≤ 5e-13 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith [b1, b2, e1.le, e1.ge, e2.le, e2.ge, key]

/-- Arithmetic: `4 ε_D/ϖ ≤ 3.2·10⁻⁴` when `200 ε_D ≤ 10⁻¹⁰ ψ₀² σ₀`. -/
private theorem base_slotbox_ring_s_lit3_1_aux_lamArith (εD ψ₀ σ₀ ϖ : ℝ)
    (hεD : 0 ≤ εD) (hψ : 0 < ψ₀)
    (hψ1 : ψ₀ ≤ 1) (hσ : 0 < σ₀)
    (hϖ : ϖ = ψ₀ * σ₀) (hs : εD * 200 ≤ 1e-10 * ψ₀ ^ 2 * σ₀) : 4 * εD / ϖ ≤ 3.2e-4 := by
  rw [hϖ, div_le_iff₀ (mul_pos hψ hσ)]
  have : ψ₀ ^ 2 * σ₀ ≤ ψ₀ * σ₀ := by nlinarith [mul_pos hψ hσ]
  nlinarith

set_option maxHeartbeats 800000 in
-- 274816 heartbeats: 10 `linarith`, 3 `nlinarith`, 6 `simp`; 148-line proof, 29-line statement
/-- The realized dressing of the base stage lies in the slot box: the multiplicative slots are at
most `0.0015`, the linear slot at most `3.2·10⁻⁴` and the additive slot at most `10⁻¹⁰` over the
whole base stage. -/
theorem base_slotbox_ring (g : RingGeom) (Pr : Profiles) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5)
    (T₀ T : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b p Λ₁)
    (c : ControlMember flatScheme)
    (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hB : T.BaseOKRing Cg b) (hbase : T.pl.base = T₀.pl.base)
    (hag : Evolution.RunsAgreeUpTo T₀ T 0 (T₀.pl.manStart 1))
    (hdrive : Tower.BaseDrive T₀.pl T.pl (T.pl.t 1))
    (εD εL cbar : ℝ) (hsmall : 0 ≤ εD ∧ 0 ≤ εL ∧ 0 ≤ cbar ∧ εD * T.pl.t 1 * 8 ≤
      T.pl.psi0 1 * 1e-4 ∧ εL ≤ 1e-4 ∧
      (T.pl.base.N0 * cbar) ^ 2 ≤ 1e-4 ∧
      εD * 200 ≤ 1e-10 * T.pl.psi0 1 ^ 2 * Real.sqrt (b.kapC * p.A0))
    (hE : ∀ s ∈ Icc 0 (T.pl.t 1),
      ‖(T.nbg 1 (T.pl.t 1)).D s - ((deriv T.pl.ψ s) • Evolution.Jop +
        (T.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.pl.ψ s)))
          (perp (frameE2 (T.pl.ψ s))))‖ ≤ εD)
    (hDlt : ∀ t ∈ Icc 0 (T.pl.t 1), ‖T.pl.Dlt 1 t - (T.nbg 1 (T.pl.t 1)).D t‖ ≤ εD)
    (hG : ∀ u ∈ Icc 0 (T.pl.t 1),
      T.pl.Glt 1 u = -(T.pl.base.A0 * Real.cos (T.pl.base.N0 * T.basePhaseOff u)) •
        frameE2 (T.pl.ψ u))
    (hlev : ∀ s ∈ Icc 0 (T.pl.t 1), |inner ℝ (perp (T.pl.xiN 1 s)) (T.pl.xiN 0 s) - 1| ≤ εL)
    (hcoff : ∀ s ∈ Icc 0 (T.pl.t 1), |T.basePhaseOff s| ≤ cbar) :
    ∀ s ∈ Icc 0 (T.pl.slow 0 (T.pl.t 1)), |T.pl.realEps1 0 s| ≤ 0.0015 ∧
    |T.pl.realEps2 0 s| ≤ 0.0015 ∧
      |T.pl.realEps3 0 s| ≤ 0.0015 ∧ |T.pl.realLam 0 s| ≤ 3.2e-4 ∧ |T.pl.realEta 0 s| ≤ 1e-10 := by
  intro s hs
  have hA1 : 1 ≤ T.pl.base.A0 := T.pl.base.A0_ge
  have hA : 0 < T.pl.base.A0 := lt_of_lt_of_le one_pos hA1
  have hpA : T.pl.base = p := by rw [hbase, hT₀.base]
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := by rw [hpA]; exact hnorm
  have hκ : 0 < b.kapC := by nlinarith
  set σ₀ : ℝ := Real.sqrt (b.kapC * T.pl.base.A0) with hσ₀
  have hσ₀p : σ₀ = Real.sqrt (b.kapC * p.A0) := by rw [hσ₀, hpA]
  have hσpos : 0 < σ₀ := Real.sqrt_pos.2 (mul_pos hκ hA)
  set ψ₀ : ℝ := T.pl.psi0 1 with hψ₀
  have hψ0v : ψ₀ = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [hψ₀]; unfold Tower.TowerData.psi0 LayerParams.psi0
    rw [hB.steer1, hB.units1, hB.normalisation]
  have hψpos : 0 < ψ₀ := by rw [hψ0v]; positivity
  have hψle : ψ₀ ≤ 1 := by
    rw [hψ0v]
    have h1 : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have h2 : 0.45 / Real.sqrt 2 ≤ 1 := by cega
    calc 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 * 1 := by cega
      _ = 1 := one_mul _
  have hϖ : T.pl.varpiS 0 = ψ₀ * σ₀ := by
    unfold Tower.TowerData.varpiS; rw [chain_drive_man_budget_aux_Agrad0]
  have hϖpos : 0 < T.pl.varpiS 0 := by rw [hϖ]; exact mul_pos hψpos hσpos
  have ht₀ : T₀.pl.t 0 = 0 := hT₀.t_zero
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht₀] at h; exact h
  set u : ℝ := T.pl.ofSlow 0 s with hu
  have hums : T.pl.manStart 1 ≤ u := by
    rw [hu]; unfold Tower.TowerData.ofSlow
    have : 0 ≤ s / T.pl.varpiS 0 := div_nonneg hs.1 hϖpos.le
    simpa using this
  have hut : u ≤ T.pl.t 1 := by
    rw [hu]; unfold Tower.TowerData.ofSlow
    have h2 : s / T.pl.varpiS 0 ≤ T.pl.t 1 - T.pl.manStart 1 := by
      rw [div_le_iff₀ hϖpos]
      have := hs.2; unfold Tower.TowerData.slow at this
      unfold Tower.TowerData.varpiS; nlinarith [this]
    simpa using by linarith
  have huI : u ∈ Icc 0 (T.pl.t 1) := ⟨hms.1.le.trans hums, hut⟩
  have hmsI : T.pl.manStart (0 + 1) ∈ Icc 0 (T.pl.t 1) := ⟨hms.1.le, hms.2.le⟩
  obtain ⟨hεD, _, _, -, hεL, hNc, hεDs⟩ := hsmall
  have hn0 : ∀ t, T.pl.xiN 0 t = frameE2 (T.pl.ψ t) := fun t ↦ by
    unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
  set L : ℝ := inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u) with hLdef
  set Lm : ℝ := inner ℝ (perp (T.pl.xiN 1 (T.pl.manStart 1))) (T.pl.xiN 0 (T.pl.manStart 1))
  have hLb : |L - 1| ≤ εL := hlev u huI
  have hLmb : |Lm - 1| ≤ εL := hlev _ hmsI
  have hL0 : L ≠ 0 := by have := abs_le.mp hLb; intro h; rw [h] at this; linarith [this.1]
  have hLm0 : Lm ≠ 0 := by have := abs_le.mp hLmb; intro h; rw [h] at this; linarith [this.1]
  have hLge : 1 - εL ≤ L := by have := abs_le.mp hLb; linarith [this.1]
  have hc0 : T.basePhaseOff 0 = 0 := by unfold TowerData.basePhaseOff; simp
  have ht1pos : 0 < T.pl.t 1 := hms.1.trans hms.2
  have hA4 : T.pl.Aflat4 1 = T.pl.base.A0 := by
    unfold Tower.TowerData.Aflat4
    have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact hB.t_zero
    rw [htIn, hG 0 ⟨le_rfl, ht1pos.le⟩, hc0, mul_zero, Real.cos_zero, mul_one, norm_smul, norm_neg,
      Real.norm_of_nonneg hA.le,
        BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2,
        mul_one]
  obtain ⟨-, -, ⟨-, _⟩, -, _, hξhi⟩ := hdrive.1 u huI
  have e1 : T.pl.realEps1 0 s = 0 := base_slotbox_ring_s_lit3_1_aux_eps1 T.pl s
  have e3 := base_slotbox_ring_s_lit3_1_aux_eps3_id T.pl hκ (by rw [hA4]; exact hA) hψpos.ne' hLm0 s
  have b3 := base_slotbox_ring_s_lit3_1_aux_eps3_bd hεL hLb hLmb
  set q : ℝ := Real.cos (T.pl.base.N0 * T.basePhaseOff u)
  have hGu : T.pl.Glt 1 (T.pl.ofSlow 0 s) = -(T.pl.base.A0 * q) • T.pl.xiN 0 (T.pl.ofSlow 0 s) := by
    rw [hn0]; exact hG u huI
  have e2 := base_slotbox_ring_s_lit3_1_aux_eps2_id T.pl hκ s q hψpos.ne' hGu hA4 hL0
  have hq1 : |q - 1| ≤ 1e-4 := by
    have hx : |T.pl.base.N0 * T.basePhaseOff u| ≤ T.pl.base.N0 * cbar := by
      rw [abs_mul, abs_of_pos T.pl.base.N0_pos]
      exact mul_le_mul_of_nonneg_left (hcoff u huI) T.pl.base.N0_pos.le
    have hcos1 : q ≤ 1 := Real.cos_le_one _
    have hcos2 : 1 - (T.pl.base.N0 * T.basePhaseOff u) ^ 2 / 2 ≤ q := Real.one_sub_sq_div_two_le_cos
    have hsq : (T.pl.base.N0 * T.basePhaseOff u) ^ 2 ≤ (T.pl.base.N0 * cbar) ^ 2 := by
      have := sq_le_sq' (by linarith [abs_le.mp hx |>.1]) (abs_le.mp hx).2
      exact this
    rw [abs_le]; constructor <;> nlinarith
  have b2 := base_slotbox_ring_s_lit3_1_aux_eps2_bd (δ := 1e-4) hεL hLb hLmb hq1 le_rfl
  have hM2 : ‖T.pl.Dlt 1 u - ((deriv T.pl.ψ u) • Evolution.Jop +
      (T.pl.Om0 u) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.pl.ψ u)))
        (perp (frameE2 (T.pl.ψ u))))‖ ≤ 2 * εD := by
    have h1 := hDlt u huI
    have h2 := hE u huI
    calc _ = ‖(T.pl.Dlt 1 u - (T.nbg 1 (T.pl.t 1)).D u) + ((T.nbg 1 (T.pl.t 1)).D u -
        ((deriv T.pl.ψ u) • Evolution.Jop +
          (T.pl.Om0 u) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.pl.ψ u)))
            (perp (frameE2 (T.pl.ψ u)))))‖ := by
          norm_num
      _ ≤ _ := norm_add_le _ _
      _ ≤ εD + εD := add_le_add h1 h2
      _ = 2 * εD := by ring
  have hΛid := base_slotbox_ring_s_lit3_1_aux_lamId T.pl s
  have hΛnum := base_slotbox_ring_s_lit3_1_aux_lamAlg (T.pl.ψ u) (deriv T.pl.ψ u) (T.pl.Om0 u)
      (2 * εD) (T.pl.Dlt 1 u) hM2
  have hΛ : |T.pl.realLam 0 s| ≤ 4 * εD / T.pl.varpiS 0 := by
    rw [hΛid, ← hu, hn0 u, abs_div, abs_neg, abs_of_pos hϖpos, div_le_div_iff_of_pos_right hϖpos]
    linarith
  have hεDs' : εD * 200 ≤ 1e-10 * ψ₀ ^ 2 * σ₀ := by rw [hσ₀p]; exact hεDs
  have hΛ' : 4 * εD / T.pl.varpiS 0 ≤ 3.2e-4 :=
    base_slotbox_ring_s_lit3_1_aux_lamArith εD ψ₀ σ₀ _ hεD hψpos hψle hσpos hϖ hεDs'
  have hD0 : T.pl.Dlt 0 (T.pl.ofSlow 0 s) = deriv T.pl.ψ (T.pl.ofSlow 0 s) • Tower.Jop :=
    Tower.base_drive_Strue_zero_aux_Dlt T.pl _
  have hJJ : Tower.Jop = Evolution.Jop := by
    ext v i
    have h1 : Tower.Jop v = perp v := BoussinesqBlowup.TowerEstimates.classM_rates_J_aux v
    rw [h1, Evolution.Cof_deriv_along_aux_Jop_apply]
  have hD1 : ‖T.pl.Dlt 1 (T.pl.ofSlow 0 s) - (deriv T.pl.ψ (T.pl.ofSlow 0 s) • Tower.Jop +
      T.pl.Om0 (T.pl.ofSlow 0 s) • ContinuousLinearMap.smulRight
        (innerSL ℝ (T.pl.xiN 0 (T.pl.ofSlow 0 s)))
        (perp (T.pl.xiN 0 (T.pl.ofSlow 0 s))))‖ ≤ 2 * εD := by
    rw [hJJ, hn0]; exact hM2
  have hΩms : T.pl.Om0 (T.pl.manStart 1) = 0 := by
    have hmsEq : T.pl.manStart 1 = T₀.pl.manStart 1 := by
      rw [hB.manStart1, hT₀.manStart, hpA]
    unfold Tower.TowerData.Om0
    have hint : ∫ τ in (0 : ℝ)..T.pl.manStart 1, Real.sin (T.pl.ψ τ) =
        ∫ _ in (0 : ℝ)..T.pl.manStart 1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hms.1.le] at hτ
      have h1 : T.pl.ψ τ = T₀.pl.ψ τ := (hag.1.1 τ (by rw [← hmsEq]; exact hτ.2)).symm
      have h2 : T₀.pl.ψ τ = 0 := (hT₀.psi_zero τ ⟨hτ.1, by rw [← hmsEq]; exact hτ.2⟩).1
      simp [h1, h2]
    rw [hint]; simp
  have hCb : |T.pl.childC 0 (T.pl.ofSlow 0 s)| ≤ ψ₀ * (8 / ψ₀) / (1 - εL) := by
    rw [← hu]
    unfold Tower.TowerData.childC
    have hn : ‖T.pl.xiN 0 u‖ = 1 := by
      rw [hn0]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    simp only [zero_add, hn, inv_one, one_smul]
    rw [← hLdef, abs_div, abs_mul, abs_of_pos hψpos]
    have hLpos : 0 < L := by linarith
    rw [abs_of_pos hLpos, div_le_div_iff₀ hLpos (by linarith)]
    have h1 : |inner ℝ (T.pl.xiN 1 u) (T.pl.xiN 0 u)| ≤ 8 / ψ₀ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hn, mul_one]; exact hξhi
    have h2 : ψ₀ * |inner ℝ (T.pl.xiN 1 u) (T.pl.xiN 0 u)| ≤ ψ₀ * (8 / ψ₀) :=
      mul_le_mul_of_nonneg_left h1 hψpos.le
    exact mul_le_mul h2 hLge (by linarith) (by positivity)
  have hη := base_slotbox_ring_s_pot_3_aux_eta T s hσ₀ hσpos hϖ hψpos hD0 hD1
      (by linarith : (0 : ℝ) < 1 - εL)
    hLge hξhi hΩms hΛ hCb
  refine ⟨by rw [e1]; norm_num, ?_, ?_, hΛ.trans hΛ', ?_⟩
  · rw [e2, ← hu]; exact b2
  · rw [e3, ← hu]; exact b3
  · exact hη.trans (base_slotbox_ring_s_lit3_1_aux_etaArith εD εL ψ₀ σ₀ _ hεD hεL
        hψpos hψle hσpos hϖ hεDs')

/-- Stage sizes of the first layer at landing, from its growth conditions `HabRing` and the burn-in
bound `‖R̂‖ ≤ e³` early on. -/
theorem base_sizes_ring (g : RingGeom) (Pr : Profiles) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (hL : 2 ≤ p.firstFreeLength)
    (T₀ T : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b p Λ₁)
    (c : ControlMember flatScheme)
    (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hB : T.BaseOKRing Cg b) (hbase : T.pl.base = T₀.pl.base)
    (hag : Evolution.RunsAgreeUpTo T₀ T 0 (T₀.pl.manStart 1))
    (hβ : (T.pl.P 1).β = 1 / 80) (hΛ : Real.exp (T₀.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
      T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 32 * (T.pl.P 1).thetaPark)
    (hIF : (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).stagePDE T Cg 1 (T.pl.t 1))
    (hthr : NthrRingOf g K hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ ≤ T.pl.N 1)
    (tv : ℝ)
    (hab : ∀ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
      T.IsKinOnRing 1 (T.pl.t 1) R →
      Layer.HabRing R (T.pl.psi0 1) ((1e4 / T.pl.psi0 1) ^ 2) tv (T.pl.t 1) (T.pl.t 1) ∧
      Layer.HabSelDip R tv (T.pl.t 1) 0)
    (hburn : ∀ t' ∈ Icc (T.pl.tIn 1) (T.pl.tIn 1 + (T.pl.base.N0)⁻¹),
      ‖T.pl.Rhat 1 t' (T.pl.tIn 1)‖ ≤ Real.exp 3) :
    (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).sizes T Cg 1 (T.pl.t 1) := by
  have ht₀0 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact ht0
  have htIn₀ : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact ht₀0
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht₀0] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  have hagpl := hag.1
  have hmsEq : T₀.pl.manStart 1 = T.pl.manStart 1 := hagpl.2.2.2 (Or.inl le_rfl)
  have hbase' : T.pl.base = p := by rw [hbase, hT₀.base]
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hN0pos : 0 < T.pl.base.N0 := T.pl.base.N0_pos
  set σ₀ := Real.sqrt (b.kapC * T.pl.base.A0) with hσ₀
  have hσ : σ₀ = Real.sqrt 1e5 := by rw [hσ₀, hκA]
  have hσpos : 0 < σ₀ := by rw [hσ]; positivity
  have hmsval : T.pl.manStart 1 = T.pl.base.firstFreeLength / σ₀ := hB.manStart1
  have hL2 : 2 ≤ T.pl.base.firstFreeLength := by rw [hbase']; exact hL
  have hN0ge : σ₀ / 2 ≤ T.pl.base.N0 := by rw [hσ₀]; exact hB.N0_ge
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hN0 : T.pl.N (1 - 1) = T.pl.base.N0 := by unfold Tower.TowerData.N; rw [ite_eq_left rfl]
  obtain ⟨R₀, hKR₀, hθ₀, hω₀, hu₀, hσn₀, hΩ₀, hsm₀⟩ := hrun.kin_realised 1 le_rfl le_rfl
  have hAflat : (T.nbg 1 (T.pl.t 1)).Aflat = T.pl.base.A0 := by
    have hnode1 : T.node 1 0 = 0 := by
      have h := (hag.2.2 0 (by rw [hmsEq]; exact hms.1.le)).2.2.2 1 (by norm_num) (le_of_eq htIn₀)
      rw [← h]; exact hT₀.nodes_zero.2
    have hrel : T.nodeRel 1 0 = 0 := by unfold TowerData.nodeRel; rw [hnode1, hB.xc_zero, sub_zero]
    have hTh : (T.nbg 1 (T.pl.t 1)).Th (T.nbg 1 (T.pl.t 1)).tIn = fun x ↦
        b.GamBar x + b.Gam0 p Pr.f x := by
      funext x
      change T.GamFlat 1 (min (T.pl.tIn 1) (T.pl.t 1))
          (T.nodeRel 1 (max (min (T.pl.tIn 1) (T.pl.t 1)) (T.pl.tIn 1)) + x) = _
      rw [htIn, min_eq_left ht1.le, max_self, hrel, zero_add]
      unfold TowerData.GamFlat TowerData.GamBarS
      rw [Finset.sum_range_one, hB.xc_zero, zero_add, hB.GamBar_eq, hB.gam0_init, hbase']
    have hρ0 : 0 < min (g.R₀ / 2) (b.ell0 / 2) :=
      lt_min (by linarith [g.R₀_pos]) (by linarith [b.ell0_pos])
    have hloc : ∀ x ∈ Metric.ball (0 : R2) (min (g.R₀ / 2) (b.ell0 / 2)),
        b.GamBar x + b.Gam0 p Pr.f x = b.Gbar0 + p.Theta0 * Real.sin (p.N0 * x 1) := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have h1 : b.η ‖x‖ = 1 := b.η_one _ (by linarith [min_le_left (g.R₀ / 2) (b.ell0 / 2)])
      have h2 : Pr.f (b.ell0⁻¹ • x) = 1 := Pr.hf.eq_one _ (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 b.ell0_pos.le), inv_mul_le_iff₀ b.ell0_pos]
        linarith [min_le_right (g.R₀ / 2) (b.ell0 / 2)])
      unfold RingBaseParams.GamBar RingBaseParams.Gam0
      rw [h1, h2]; ring
    have hev : (fun x ↦ b.GamBar x + b.Gam0 p Pr.f x) =ᶠ[𝓝 (0 : R2)]
        fun x ↦ b.Gbar0 + p.Theta0 * Real.sin (p.N0 * x 1) :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hρ0) hloc
    have hproj : HasFDerivAt (fun x : R2 ↦ x 1) (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
    have hmodel : HasFDerivAt (fun x : R2 ↦ b.Gbar0 + p.Theta0 * Real.sin (p.N0 * x 1))
        ((p.Theta0 * p.N0) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) 0 := by
      have h1 := (((hproj.const_mul p.N0).sin).const_mul p.Theta0).const_add b.Gbar0
      refine h1.congr_fderiv ?_
      have h0 : p.N0 * (0 : R2) 1 = 0 := by simp
      rw [h0, Real.cos_zero, one_smul, smul_smul]
    have hfd : fderiv ℝ ((T.nbg 1 (T.pl.t 1)).Th (T.nbg 1 (T.pl.t 1)).tIn) 0 =
        (p.Theta0 * p.N0) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) := by
      rw [hTh, hev.fderiv_eq]; exact hmodel.fderiv
    have hΘ : p.Theta0 * p.N0 = -p.A0 := by
      unfold Tower.BaseParams.Theta0; field_simp [p.N0_pos.ne']
    unfold Layer.Background.Aflat Layer.Background.G pd
    rw [hfd, hbase']
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hΘ]
    have he0 : (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (e 0) = 0 := by simp [e]
    have he1 : (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (e 1) = 1 := by simp [e]
    rw [he0, he1, mul_zero, zero_smul, zero_add, mul_one, norm_smul, norm_neg,
      Real.norm_of_nonneg (zero_le_one.trans p.A0_ge)]
    have : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [this, mul_one]
  have hBσ : (T.nbg 1 (T.pl.t 1)).sigma b.kapC = σ₀ := by
    unfold Layer.Background.sigma; rw [hAflat]
  have hthr' : NthrRingOf g K hK Pr (T.pl.P 1).β (Cg (T.pl.P 1).β) χ₀ hχ ≤ (T.pl.P 1).N := by grind
  refine sizes_on_era_ring K hK χ₀ hχ T Cg 1 (T.pl.t 1) le_rfl hthr' hIF ?_
  intro R hKR
  have hcong := layerR_congr_of_isKinOnRing K T 1 (T.pl.t 1) (T.pl.N (1 - 1)) χ₀ R₀ R hKR₀ hKR
  have ht1mem : T.pl.t 1 ∈ Icc (T.pl.tIn 1) (T.pl.t 1) := ⟨by rw [htIn]; exact ht1.le, le_rfl⟩
  obtain ⟨_, hsel⟩ := hab R hKR
  have hRhat : ∀ s ∈ Icc 0 (T.pl.t 1), ∀ u ∈ Icc 0 (T.pl.t 1), R.Rtil u s = T.pl.Rhat 1 u s :=
    fun s hs u hu ↦
    hKR.Rtil_eq s (by rw [htIn]; exact hs) u (by rw [htIn]; exact hu)
  have hgrowth : ∀ u ∈ Icc 0 (T.pl.t 1), R.growth u = T.pl.growth 1 u := by
    intro u hu
    rw [← (Layer.Rtil_design R u).1]
    change R.Rtil u (T.pl.tIn 1) (e 0) 0 = T.pl.Rhat 1 u (T.pl.tIn 1) (e 0) 0
    rw [hRhat (T.pl.tIn 1) (by rw [htIn]; exact ⟨le_rfl, ht1.le⟩) u hu]
  refine ⟨tv, 0, hsel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Real.exp (T.pl.P 1).Λ ≤ R.growth (T.pl.t 1)
    rw [hrun.lam, hgrowth _ ⟨ht1.le, le_rfl⟩]; exact hΛ.1
  · intro t ht htb
    rw [htIn] at ht
    rw [hRhat (T.pl.tIn 1) (by rw [htIn]; exact ⟨le_rfl, ht1.le⟩) t ht]
    exact hburn t (by rw [htIn, zero_add, ← hN0]; rw [htIn, zero_add] at htb; exact ⟨ht.1, htb⟩)
  · rw [hN0, hBσ, inv_eq_one_div, div_le_div_iff₀ hN0pos hσpos]; linarith
  · rw [hN0, htIn, zero_add]
    have h1 : (T.pl.base.N0)⁻¹ ≤ 2 / σ₀ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hN0pos hσpos]; linarith
    have h2 : 2 / σ₀ ≤ T.pl.manStart 1 := by
      rw [hmsval]; exact div_le_div_of_nonneg_right hL2 hσpos.le
    exact (h1.trans h2).trans hms.2.le
  · intro _
    rw [← (hcong (T.pl.t 1) ht1mem 0).2.2.2.2.2.1 (T.pl.t 1) ht1mem]
    exact hσn₀ le_rfl
  · intro _ t' ht'
    rw [← (hcong t' ht' 0).2.2.2.2.2.2]
    exact hΩ₀ le_rfl t' ht'
  · intro t' ht' x; rw [← (hcong t' ht' _).1]; exact hθ₀ t' ht' x
  · intro t' ht' x; rw [← (hcong t' ht' _).2.1]; exact hω₀ t' ht' x
  · intro t' ht' x; rw [← (hcong t' ht' _).2.2.1]; exact hu₀ t' ht' x
  · intro t' ht'
    obtain ⟨h1, h2, h3⟩ := hsm₀ t' ht'
    have e1 : Layer.gamLayer Pr (T.pl.P 1) R (T.pl.N (1 - 1)) t' =
        Layer.gamLayer Pr (T.pl.P 1) R₀ (T.pl.N (1 - 1)) t' :=
      funext fun x ↦ ((hcong t' ht' x).1).symm
    have e2 : Layer.omegaLayerR Pr (T.pl.P 1) R (T.pl.N (1 - 1)) χ₀ t' =
        Layer.omegaLayerR Pr (T.pl.P 1) R₀ (T.pl.N (1 - 1)) χ₀ t' :=
      funext fun x ↦ ((hcong t' ht' x).2.1).symm
    have e3 : Layer.vLayer K Pr (T.pl.P 1) R (T.pl.N (1 - 1)) χ₀ t' =
        Layer.vLayer K Pr (T.pl.P 1) R₀ (T.pl.N (1 - 1)) χ₀ t' :=
      funext fun x ↦ ((hcong t' ht' x).2.2.1).symm
    rw [e1, e2, e3]; exact ⟨h1, h2, h3⟩

/-- `C^j` norm of a product of a smooth function and a compactly supported one: smooth, compactly
supported, and at most `2^j A B`. -/
theorem baseLayerSiteJets_ring_s_pot_0_aux_mul (j : ℕ) (f g : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g)
    (hfin : Analysis.cnorm j f ≠ ⊤) (hgc : HasCompactSupport g) (A B : ℝ) (hA : Analysis.cn j f ≤ A)
    (hB : Analysis.cn j g ≤ B) :
    ContDiff ℝ ∞ (fun x ↦ f x * g x) ∧ HasCompactSupport (fun x ↦ f x * g x) ∧
    Analysis.cnorm j (fun x ↦ f x * g x) ≠ ⊤ ∧ Analysis.cn j (fun x ↦ f x * g x) ≤
      2 ^ j * A * B := by
  have hle : ∀ {h : R2 → ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ (j : ℕ∞) h :=
    fun hh ↦ hh.of_le (by exact_mod_cast le_top)
  have hs : ContDiff ℝ ∞ (fun x ↦ f x * g x) := hf.mul hg
  have hc : HasCompactSupport (fun x ↦ f x * g x) := hgc.mul_left
  have hgfin : Analysis.cnorm j g ≠ ⊤ := (Analysis.cnorm_lt_top (hle hg) hgc).ne
  refine ⟨hs, hc, (Analysis.cnorm_lt_top (hle hs) hc).ne,
      (Analysis.cn_mul_le (hle hf) (hle hg) hfin hgfin).trans ?_⟩
  have h0 : 0 ≤ Analysis.cn j f := Analysis.cn_nonneg _ _
  have h1 : 0 ≤ Analysis.cn j g := Analysis.cn_nonneg _ _
  have h2 : (0 : ℝ) ≤ 2 ^ j := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA h2) hB h1 (mul_nonneg h2 (h0.trans hA))

/-- `C^j` norm of a sum of compactly supported smooth functions is at most `A + B`. -/
theorem baseLayerSiteJets_ring_s_pot_0_aux_add (j : ℕ) (f g : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (A B : ℝ) (hA : Analysis.cn j f ≤ A)
    (hB : Analysis.cn j g ≤ B) :
    ContDiff ℝ ∞ (fun x ↦ f x + g x) ∧ HasCompactSupport (fun x ↦ f x + g x) ∧
    Analysis.cnorm j (fun x ↦ f x + g x) ≠ ⊤ ∧ Analysis.cn j (fun x ↦ f x + g x) ≤ A + B := by
  have hle : ∀ {h : R2 → ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ (j : ℕ∞) h :=
    fun hh ↦ hh.of_le (by exact_mod_cast le_top)
  have hs : ContDiff ℝ ∞ (fun x ↦ f x + g x) := hf.add hg
  have hc : HasCompactSupport (fun x ↦ f x + g x) := hfc.add hgc
  refine ⟨hs, hc, (Analysis.cnorm_lt_top (hle hs) hc).ne, ?_⟩
  exact (Analysis.cn_add_le (hle hf) (hle hg) (Analysis.cnorm_lt_top (hle hf) hfc).ne
      (Analysis.cnorm_lt_top (hle hg) hgc).ne).trans
    (add_le_add hA hB)

/-- `C^j` norm of a scalar multiple is at most `|s| A`. -/
theorem baseLayerSiteJets_ring_s_pot_0_aux_smul (j : ℕ) (s : ℝ) (f : R2 → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f)
    (A : ℝ) (hA : Analysis.cn j f ≤ A) :
    ContDiff ℝ ∞ (fun x ↦ s * f x) ∧ HasCompactSupport (fun x ↦ s * f x) ∧
    Analysis.cnorm j (fun x ↦ s * f x) ≠ ⊤ ∧ Analysis.cn j (fun x ↦ s * f x) ≤ |s| * A := by
  have hle : ∀ {h : R2 → ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ (j : ℕ∞) h :=
    fun hh ↦ hh.of_le (by exact_mod_cast le_top)
  have hs : ContDiff ℝ ∞ (fun x ↦ s * f x) := contDiff_const.mul hf
  have hc : HasCompactSupport (fun x ↦ s * f x) := hfc.mul_left
  refine ⟨hs, hc, (Analysis.cnorm_lt_top (hle hs) hc).ne, ?_⟩
  rw [Analysis.cn_smul]
  exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)

/-- Partial derivatives commute with translation. -/
theorem baseLayerSiteJets_ring_s_pot_0_aux_pd_shift (Ψ : R2 → ℝ) (a x : R2) (k : Fin 2) :
    pd k Ψ (a + x) = ∂[k] (fun z ↦ Ψ (a + z)) x :=
  (congrFun (PDE.partialDeriv_comp_add_left k Ψ a) x).symm

/-- `cos(N₀(⟪ξ, x⟫ + c))` with `‖ξ‖ = 1` is smooth with `C^j` norm at most `2 max(1, |N₀|)^j`. -/
private theorem baseLayerSiteJets_ring_s_pot_0_aux_trig (N0 : ℝ) (ξ : R2) (hξ : ‖ξ‖ = 1)
    (c : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (fun x : R2 ↦ Real.cos (N0 * (inner ℝ ξ x + c))) ∧
    Analysis.cnorm j (fun x : R2 ↦ Real.cos (N0 * (inner ℝ ξ x + c))) ≠ ⊤ ∧
    Analysis.cn j (fun x : R2 ↦ Real.cos (N0 * (inner ℝ ξ x + c))) ≤ 2 * max 1 |N0| ^ j := by
  have hform : (fun x : R2 ↦ Real.cos (N0 * (inner ℝ ξ x + c))) =
      fun x ↦ (-Real.sin (N0 * c)) * Real.sin (inner ℝ (N0 • ξ) x) + Real.cos (N0 * c) *
        Real.cos (inner ℝ (N0 • ξ) x) := by
    funext x; rw [real_inner_smul_left, mul_add, Real.cos_add]; ring
  have hsm : ContDiff ℝ ∞ (fun x : R2 ↦ Real.cos (N0 * (inner ℝ ξ x + c))) :=
    Real.contDiff_cos.comp (contDiff_const.mul (((innerSL ℝ ξ).contDiff).add contDiff_const))
  have hm1 : 1 ≤ max 1 |N0| := le_max_left _ _
  have hbd : ∀ w : List (Fin 2), w.length ≤ j →
      ∀ x, |iteratedPartialDeriv w (fun x : R2 ↦ Real.cos (N0 * (inner ℝ ξ x + c))) x| ≤
      2 * max 1 |N0| ^ j := by
    intro w hw x
    rw [hform]
    refine (base_velocity_siteJets_ring_s_asm_1_aux_trig_jet (N0 • ξ) _ _ w x).trans ?_
    have hn : ‖N0 • ξ‖ = |N0| := by rw [norm_smul, Real.norm_eq_abs, hξ, mul_one]
    rw [hn]
    have h2 : |(-Real.sin (N0 * c))| + |Real.cos (N0 * c)| ≤ 2 := by
      rw [abs_neg]; linarith [Real.abs_sin_le_one (N0 * c), Real.abs_cos_le_one (N0 * c)]
    have h3 : |N0| ^ w.length ≤ max 1 |N0| ^ j :=
      (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _).trans (pow_le_pow_right₀ hm1 hw)
    exact mul_le_mul h2 h3 (pow_nonneg (abs_nonneg _) _) (by norm_num)
  have hcn := Analysis.cnorm_le_of_forall_le hbd
  exact ⟨hsm, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcn,
      ENNReal.toReal_le_of_le_ofReal (by positivity) hcn⟩

/-- The rescaled base profile `f(x/ℓ₀)` is smooth, compactly supported and zero for `‖x‖ ≥ ℓ₀`. -/
theorem baseLayerSiteJets_ring_s_pot_0_aux_F {g : RingGeom} (Pr : Profiles)
    (b : RingBaseParams g) :
    ContDiff ℝ ∞ (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) ∧
    HasCompactSupport (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) ∧
    ∀ y : R2, b.ell0 ≤ ‖y‖ → Pr.f (b.ell0⁻¹ • y) = 0 := by
  have hℓ := b.ell0_pos
  have hsm : ContDiff ℝ ∞ (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) :=
    Pr.hf.smooth.smooth.comp (contDiff_id.const_smul b.ell0⁻¹)
  have hzero : ∀ y : R2, b.ell0 ≤ ‖y‖ → Pr.f (b.ell0⁻¹ • y) = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := Pr.hf.smooth.support_subset hmem
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ,
      inv_mul_lt_iff₀ hℓ, mul_one] at h1
    linarith
  refine ⟨hsm, ?_, hzero⟩
  refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : R2) b.ell0) fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hy (hzero y (not_le.mp hlt).le)

/-- The base stream function read around a centre is smooth and compactly supported with an explicit
`C^(M+2)` bound, and it and its first two derivatives vanish outside the profile support. -/
theorem baseLayerSiteJets_ring_s_pot_0_aux_Psi {g : RingGeom} (Pr : Profiles)
    (b : RingBaseParams g)
    (M : ℕ) (K N0 c : ℝ)
    (xc ξ : R2) (hξ : ‖ξ‖ = 1) :
    let Ψa : R2 → ℝ := fun x ↦ K * (Real.cos (N0 * (inner ℝ ξ x + c)) * Pr.f (b.ell0⁻¹ • (xc + x)))
    ContDiff ℝ ∞ Ψa ∧ HasCompactSupport Ψa ∧ Analysis.cnorm (M + 2) Ψa ≠ ⊤ ∧
    Analysis.cn (M + 2) Ψa ≤ |K| * (2 ^ (M + 2) * (2 * max 1 |N0| ^ (M + 2)) * Analysis.cn (M + 2)
      (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y))) ∧
    (∀ x : R2, b.ell0 < ‖xc + x‖ → Ψa x = 0) ∧
    (∀ (k : Fin 2) (x : R2), b.ell0 < ‖xc + x‖ → ∂[k] Ψa x = 0) ∧
    (∀ (k l : Fin 2) (x : R2), b.ell0 < ‖xc + x‖ → ∂[k] (∂[l] Ψa) x = 0) := by
  intro Ψa
  obtain ⟨hFs, hFc, hFz⟩ := baseLayerSiteJets_ring_s_pot_0_aux_F Pr b
  obtain ⟨hTs, hTfin, hTcn⟩ := baseLayerSiteJets_ring_s_pot_0_aux_trig N0 ξ hξ c (M + 2)
  have hle2 : ∀ {h : R2 → ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ ((M + 2 : ℕ) : ℕ∞) h :=
    fun hh ↦ hh.of_le (by exact_mod_cast le_top)
  obtain ⟨_, hFa_le⟩ := chainR_pde_layer_aux_stJ_s_for_2_aux_cn_shift xc _ (M + 2) (hle2 hFs) hFc
  have hFa_s : ContDiff ℝ ∞ (fun x : R2 ↦ Pr.f (b.ell0⁻¹ • (xc + x))) :=
    hFs.comp (contDiff_const.add contDiff_id)
  have hFa_c : HasCompactSupport (fun x : R2 ↦ Pr.f (b.ell0⁻¹ • (xc + x))) := by
    refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (-xc) b.ell0) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]
    by_contra hlt
    exact hx (hFz (xc + x) (not_le.mp hlt).le)
  obtain ⟨hPs, hPc, _, hPle⟩ :=
    baseLayerSiteJets_ring_s_pot_0_aux_mul (M + 2) _ _ hTs hFa_s hTfin hFa_c _ _ hTcn hFa_le
  obtain ⟨hs, hc, hfin, hle⟩ := baseLayerSiteJets_ring_s_pot_0_aux_smul (M + 2) K _ hPs hPc _ hPle
  have hz0 : ∀ x : R2, b.ell0 < ‖xc + x‖ → Ψa x = 0 := by grind
  have hz0' : ∀ y : R2, b.ell0 < ‖y‖ → (fun y ↦ Ψa (y - xc)) y = 0 := by
    intro y hy; have := hz0 (y - xc) (by rwa [add_sub_cancel]); exact this
  have hz1' := fun k ↦ backgroundRowsRing_above_s_pot_2_aux_pd_vanish
      (fun y ↦ Ψa (y - xc)) b.ell0 k hz0'
  have hsh : ∀ (h : R2 → ℝ) (k : Fin 2) (x : R2), ∂[k] h x =
      ∂[k] (fun y ↦ h (y - xc)) (xc + x) := by
    intro h k x
    have e1 : (fun z ↦ (fun y ↦ h (y - xc)) (xc + z)) = h := by funext z; simp [add_sub_cancel_left]
    have := baseLayerSiteJets_ring_s_pot_0_aux_pd_shift (fun y ↦ h (y - xc)) xc x k
    rw [e1] at this
    exact this.symm
  have hz1 : ∀ (k : Fin 2) (x : R2), b.ell0 < ‖xc + x‖ → ∂[k] Ψa x = 0 := by grind
  have hz1'' : ∀ (l : Fin 2) (y : R2), b.ell0 < ‖y‖ → (fun y ↦ ∂[l] Ψa (y - xc)) y = 0 := by
    intro l y hy; have := hz1 l (y - xc) (by rwa [add_sub_cancel]); exact this
  have hz2 : ∀ (k l : Fin 2) (x : R2), b.ell0 < ‖xc + x‖ → ∂[k] (∂[l] Ψa) x = 0 := by
    intro k l x hx
    rw [hsh (∂[l] Ψa) k x]
    exact backgroundRowsRing_above_s_pot_2_aux_pd_vanish _ b.ell0 k (hz1'' l) (xc + x) hx
  exact ⟨hs, hc, hfin, hle, hz0, hz1, hz2⟩

end EulerBlowup.Ring.Tower
