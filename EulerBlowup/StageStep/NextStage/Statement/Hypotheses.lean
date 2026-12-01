/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.Drive

public import EulerBlowup.StageStep.NextStage.ChainClosed
public import EulerBlowup.StageStep.NextStage.GrowingJacobianBound
public import EulerBlowup.StageStep.NextStage.ManoeuvreBudget
import CAS.CEGA
public import EulerBlowup.Evolution.PDE.BackgroundRows.Propagators

/-!
# The standing hypotheses of Theorem H on the ring

`ChainAtHyps` and `RingThresholdHyps` collect the standing hypotheses of a chain step and the
thresholds of the construction, and `StageExitRing` and `StageWindowRing` the exit conditions and
the stage window of a ring stage. A landing function positive below `1.47` and nonpositive at some
later hump length has a first zero, which selects the landed member (`theoremHR_select`). The
landed member is a self run of stage `k + 1` (`theoremHR_selfRun`), and the next layer has
`γ* ≤ (log N_{k+1})^(8/β + 4)` (`gammaStar_next_le_logpow`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- A partial run from `T` is a partial run of `T'` itself when the two share `t_k` and the steering
schedule. -/
private theorem theoremHR_selfRun_aux_partial {pde : PDEIface g κc Pr} {K' : KOp}
    (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ a t₁ : ℝ) (htk : T.pl.t k = T'.pl.t k)
    (hss : T.pl.steerSched (k + 1) = T'.pl.steerSched (k + 1))
    (h : T.IsPartialRun pde K' T' k c β Λ a t₁) :
    T'.IsPartialRun pde K' T' k c β Λ a t₁ := by
  have h' := h
  unfold TowerData.IsPartialRun at h' ⊢
  rw [htk, hss] at h'
  obtain ⟨-, rest⟩ := h'
  exact ⟨theoremHR_selfRun_aux_refl T' k, rest⟩

/-- A stage run from `T` is a stage run of `T'` itself when the two share `t_k` and the steering
schedule. -/
theorem theoremHR_selfRun_aux_stage {pde : PDEIface g κc Pr} {K' : KOp}
    (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ a : ℝ) (htk : T.pl.t k = T'.pl.t k)
    (hss : T.pl.steerSched (k + 1) = T'.pl.steerSched (k + 1))
    (h : T.IsStageRun pde K' T' k c β Λ a) :
    T'.IsStageRun pde K' T' k c β Λ a := by
  have a2 := h.tD_gt; have a7 := h.window_law; have a9 := h.slope_in
  have a10 := h.slope_first; have a14 := h.smooth_ends; have a5 := h.sched
  rw [htk] at a2 a7 a9 a10 a14
  rw [hss] at a5
  exact ⟨theoremHR_selfRun_aux_refl T' k, a2, h.beta, h.dsel, a5, h.aman, h.lam, a7, a9,
      a10, h.slope_out,
    h.manoeuvre, h.smooth, a14, h.kin_cont, h.steering, h.kin_realised, h.nodeKin, h.usesK⟩

/-- The landed member is a self run of stage `k + 1`: with the landing facts `e^Λ ≤ growth` and
`growth θ_seed ≤ 31 θ_park`, drive 0 at landing and `ψ₀ ≤ 0.01`, it satisfies `SelfRun` at `k +
1`. -/
theorem theoremHR_selfRun (hk : 1 ≤ k) (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hΛ : Real.exp ((T'.pl.P (k + 1)).Λ) ≤ T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      T'.pl.growth (k + 1) (T'.pl.t (k + 1)) * (T'.pl.P (k + 1)).thetaSeed ≤
        31 * (T'.pl.P (k + 1)).thetaPark)
    (hpark : T'.pl.whatD (k + 1) (T'.pl.t (k + 1)) = 0) (ε : ℝ) (hε : 0 < ε)
    (hover : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1) + ε))
    (hψC : ContDiffOn ℝ ∞ T'.pl.ψ (Icc (T.pl.t k) (T'.pl.t (k + 1) + ε)))
    (hregε : T'.RunRegular k (T'.pl.t (k + 1) + ε))
    (hrecε : ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1) + ε),
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    (hψ₀le : T'.pl.psi0 (k + 1) ≤ 0.01) :
    T'.SelfRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (k + 1) := by
  have htk : T.pl.t k = T'.pl.t k := ((hrun.agrees.pl.times k le_rfl).1).symm
  obtain ⟨-, hsched, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.agrees.pl hSR.t_mono
  have hss : T.pl.steerSched (k + 1) = T'.pl.steerSched (k + 1) := ((hsched (k + 1) le_rfl).1).symm
  have hβ1 : (T'.pl.P (k + 1)).β = βnext := hrun.beta
  have hΛ1 : (T'.pl.P (k + 1)).Λ = Λnext := hrun.lam
  have haP : (T'.pl.P (k + 1)).aPrev = aPrevNext := hrun.sched.2
  obtain ⟨hms1, hms2⟩ := hrun.tD_gt
  have htk1 : T.pl.t k < T'.pl.t (k + 1) := hms1.trans hms2
  set t1 := T'.pl.t (k + 1) + ε with ht1
  have hlt : T'.pl.t (k + 1) < t1 := by rw [ht1]; linarith
  have hrun' : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c (T'.pl.P (k + 1)).β
      (T'.pl.P (k + 1)).Λ
      (T'.pl.P (k + 1)).aPrev := by rw [hβ1, hΛ1, haP]; exact hrun
  have hself := theoremHR_selfRun_aux_stage T T' k c _ _ _ htk hss hrun'
  have hover' : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c (T'.pl.P (k + 1)).β
      (T'.pl.P (k + 1)).Λ
      (T'.pl.P (k + 1)).aPrev t1 := by rw [hβ1, hΛ1, haP]; exact hover
  have hpartS := theoremHR_selfRun_aux_partial T T' k c _ _ _ _ htk hss hover'
  have hCinf : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t1) := by
    intro x hx
    by_cases hxl : x < T'.pl.t (k + 1)
    · exact (hrun.smooth x ⟨hx.1, hxl.le⟩).mono_of_mem_nhdsWithin (by
        refine mem_nhdsWithin.2 ⟨Iio (T'.pl.t (k + 1)), isOpen_Iio, hxl, ?_⟩
        rintro y ⟨hy1, hy2⟩; exact ⟨hy2.1, le_of_lt hy1⟩)
    · push Not at hxl
      exact (hψC x ⟨htk1.le.trans hxl, hx.2⟩).mono_of_mem_nhdsWithin (by
        refine mem_nhdsWithin.2 ⟨Ioi (T.pl.t k), isOpen_Ioi, htk1.trans_le hxl, ?_⟩
        rintro y ⟨hy1, hy2⟩; exact ⟨le_of_lt hy1, hy2.2⟩)
  obtain ⟨-, -, hhold⟩ := holdR_is_window_law K hK χ₀ hχ η Cr Cn Cε En b T k βnext Λnext aPrevNext
      hk c T' t1 hSR hrun hover
    hregε hlt hrecε hψ₀le
  unfold TowerData.SelfRun
  simp only [Nat.add_sub_cancel]
  refine ⟨c, hself, hΛ.1, hΛ.2, ?_, ε, hε, hpartS, hregε, hCinf, hhold⟩
  unfold Tower.TowerData.landingFn
  rw [dite_eq_left ⟨c.lo, c.le⟩]
  exact hpark

/-- Exit conditions of the ring stage up to `ts`: `0 < ψ₀ ≤ 1/800`, the reads at the manoeuvre start
(drive ratio in `[0, 3/2]`, gradient at most `e^(0.0064) A_flat`, `∫|Ω_{k-1}| ≤ 2.03`), and zero
shear of the new layer before the manoeuvre. -/
@[expose] def StageExitRing (T' : TowerData g κc Pr) (ts : ℝ) : Prop :=
  0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 800 ∧
  (T'.pl.manStart (k + 1) ≤ ts →
    0 < T'.pl.varpiS k ∧
    Real.exp (0.634 * T.pl.rho k ^ (1 / 2 : ℝ)) ≤ T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
    0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
    0 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) ∧
    |T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) -
        Real.sqrt 2| ≤ 1 / 50 ∧
    T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ∈ Icc (0 : ℝ) (3 / 2) ∧
    T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤ Real.exp 0.0064 * T.pl.Aflat k ∧
    ∫ u in (T.pl.t k)..(T'.pl.manStart (k + 1)), |T'.pl.Omega (k - 1) u| ≤ 2.03) ∧
  (∀ u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)

/-- Stage window of the ring stage at `ts`: once the manoeuvre has started, every recipe of the
child has positive coefficients with `a_c, |b_c| ≤ 3/2` early on, and before the manoeuvre
`whatD ≤ 0.32 growth/ψ₀` and, after the burn-in, `0.619 growth ≤ whatD`. -/
@[expose] def StageWindowRing (T' : TowerData g κc Pr) (ts : ℝ) : Prop :=
  T'.pl.manStart (k + 1) ≤ ts →
    (0.95 ≤ T'.pl.levelScale k ∧ T'.pl.levelScale k ≤ 1.014) ∧
    (0.9936 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)) ≤ (T'.nbg (k + 1) ts).sigma κc ∧
      (T'.nbg (k + 1) ts).sigma κc ≤ 1.006 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1))) ∧
    T.pl.t k + 2 / (T'.nbg (k + 1) ts).sigma κc ≤ T'.pl.manStart (k + 1) ∧
    (∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) ts),
      T'.IsKinOnRing (k + 1) ts R →
      (ContinuousOn R.ac (Icc (T'.nbg (k + 1) ts).tIn (T'.nbg (k + 1) ts).τ) ∧
        ContinuousOn R.bc (Icc (T'.nbg (k + 1) ts).tIn (T'.nbg (k + 1) ts).τ)) ∧
      ∀ u ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)), 0 < R.ac u ∧ R.ac u ≤ 1.32 ∧ 0 < R.bc u ∧
        (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) ts).sigma κc → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2)) ∧
    (∀ u ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)),
      T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
      (T.pl.t k + 2 / (T'.nbg (k + 1) ts).sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
        T'.pl.whatD (k + 1) u))

/-- The next layer has `γ* ≤ (log N_{k+1})^(8/β + 4)` when its parameters are admissible and its
angle is pinned to the schedule. -/
theorem gammaStar_next_le_logpow
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (T' : TowerData g κc Pr)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ))) :
    (T'.pl.P (k + 1)).gammaStar ≤ Real.log (T'.pl.N (k + 1)) ^ (8 / (T'.pl.P (k + 1)).β + 4) := by
  have hN : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  rw [hN]; unfold Layer.LayerParams.gammaStar
  exact psi0_next_facts_exp (hD := hD) (T' := T') (hlam := hlam) (hpa := hpa)
    (hψpin := hψpin) (e := 8 / (T'.pl.P (k + 1)).β + 4) (he := le_rfl)

/-- The standing hypotheses of one ring chain step on the stage window that ends at `t₁`.

In the field docs, `pde` is `PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b` and `t_k = T.pl.t k`; the
frequencies, exponents, gauges and tilt sizes are those of `T'` unless `T` is named. The carried
stage facts on `[t_k, w]` are `StageCarried Cn T T' k` together with `StagePDE pde Cr`,
`StageSizes pde Cr`, `StageJets Cε` and `Tower.StageH2` at every time of `[t_k, w]`. -/
structure ChainAtHyps (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (t₁ ρ LO LI μB : ℝ) : Prop where
  /-- The stage hypotheses `HStageHyps` of `T` at stage `k` with next exponent `βnext`, for `pde`
  and the planar threshold `thr4RingOf g K hK Pr Cr χ₀ hχ`. -/
  hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
    (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext
  /-- The node-row bound `NodeRowsBound` for the gauges `Cr`, `Cd`, `En`, the floor `EnFloor` and
  the thresholds `NEn`, `NCd`, `Nrow`. -/
  hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow
  /-- `T'` continues `T` by a partial stage `k + 1` up to `t₁` (`IsPartialRun`), with the control
  `c`, the exponent `βnext`, the log-gain `Λnext` and `aPrevNext`. -/
  hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁
  /-- `T'` satisfies `BaseOKRing` for the gauge `Cn` and the base parameters `b`. -/
  hB' : T'.BaseOKRing Cn b
  /-- The run `T'` is regular through stage `k + 1` up to `t₁` (`RunRegular`). -/
  hreg : T'.RunRegular k t₁
  /-- The frequency `N' = N_{k+1}` of the new layer is large: `NStar βnext ≤ N'`,
  `2 log N_k ≤ log N'`, `sigmaFlat k ≤ N'^(β_{k+1}/4)`, `e ≤ N'`,
  `N_k ≤ (log N' / (2 β_{k+1}))^(4/β_k)` and `5.07 β_{k+1} ρ_k^(1/2) ≤ log N'`, with `N_k`, `β_k`
  and `ρ_k` of `T`. -/
  hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
    Real.log ((T'.pl.P (k + 1)).N) ∧
    T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
    Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
    T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
    5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)
  /-- `κc e^(-1e-6) Aflat k ≤ aPrevNext ≤ κc e^0.123 Aflat k`, with `Aflat k` of `T`. -/
  hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
    aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k)
  /-- For `1 ≤ m ≤ k`, the centre weight `cwt m` is `1` on `[t_k, t₁]`. -/
  hcwtOld : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) t₁, T'.cwt m u = 1
  /-- `t₁ - t_k ≤ 2`. -/
  hlen : t₁ - T.pl.t k ≤ 2
  /-- For `w ∈ (t_k, t₁]`: the carried stage facts on `[t_k, w]`, a positive growth of layer `k + 1`
  on `[t_k, w]` and `growth (k + 1) · thetaSeed ≤ 32 thetaPark` there give the layer proposition
  `layerPropOn` of `T'` for the gauge `Cr` at `w`. -/
  hgrowOf : ∀ w ∈ Icc (T.pl.t k) t₁,
    T.pl.t k < w →
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
    (∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
      32 * (T'.pl.P (k + 1)).thetaPark) →
    (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w
  /-- For `w ∈ (t_k, t₁]`: the carried stage facts on `[t_k, w]`, a positive growth of layer `k + 1`
  on `[t_k, w]` and `growth (k + 1) · thetaSeed ≤ 32 thetaPark` there give the layer proposition
  `layerPropOn` of `T'` for the gauge `Cn` at `w`. -/
  hgrowOfCn : ∀ w ∈ Icc (T.pl.t k) t₁,
    T.pl.t k < w →
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
    (∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
      32 * (T'.pl.P (k + 1)).thetaPark) →
    (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k w
  /-- For `w ∈ (t_k, t₁]`, the carried stage facts on `[t_k, w]` give, for every `w' ∈ (t_k, w]`,
  that the stretching rate `μ` of the node background `nbg (k + 1) w'` has `∫ |μ| ≤ 1e-7` over its
  interval `[tIn, τ]`. -/
  hmuS_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    T.pl.t k < w →
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    ∀ w' ∈ Ioc (T.pl.t k) w, ∫ t in (T'.nbg (k + 1) w').tIn..(T'.nbg (k + 1) w').τ,
      |(T'.nbg (k + 1) w').mu t| ≤ 1e-7
  /-- For `w ∈ (t_k, t₁]`: if `T'` is a partial run up to `w` and regular there,
  `0 < psi0 (k + 1) ≤ 1/800`, the growth of layer `k + 1` is positive on `[t_k, w]`,
  `StageWindowRing T k T' w` holds, the stretching rates of the node backgrounds `nbg (k + 1) s` are
  continuous, and the slow time at `w` is at most `sv + c.D + 1/20` for every crossing time `sv`;
  once the manoeuvre has started by `w`, also `0 < varpiS k`, the slow time at `w` is at most `4`,
  `DressedManoeuvreRing T' k w t₁` holds and `0.63 ≤ levelScale k · whatD / growth ≤ 3/2` at
  `manStart (k + 1)`; and before it, the rate of `nbg (k + 1) s`, the recipe coefficients and
  `whatD` have the free-stage bounds on `(t_k, w]`: then layer `k + 1` has the propagator bound
  `H1m` up to `w` with a constant `0 < C' < 1000 / psi0 (k + 1)²`. -/
  hH1strict_of : ∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w →
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext w →
    T'.RunRegular k w →
    (T'.pl.manStart (k + 1) ≤ w → 0 < T'.pl.varpiS k) → 0 < T'.pl.psi0 (k + 1) →
    T'.pl.psi0 (k + 1) ≤ 1 / 800 →
    (T'.pl.manStart (k + 1) ≤ w → T'.pl.slow k w ≤ 4) →
    (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
    (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
    StageWindowRing T k T' w →
    (T'.pl.manStart (k + 1) ≤ w →
      0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
        T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
        T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
    (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
      (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
    (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
    (w < T'.pl.manStart (k + 1) → ∀ s ∈ Ioc (T.pl.t k) w,
      (0.9967 * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) s).sigma κc ∧ (T'.nbg (k + 1) s).sigma κc ≤
        1.0032 * T'.pl.sigmaFlat k) ∧
      (∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
        T'.IsKinOnRing (k + 1) s R →
        (ContinuousOn R.ac (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ) ∧
          ContinuousOn R.bc (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) ∧
        ∀ u ∈ Icc (T.pl.t k) s, 0 < R.ac u ∧ R.ac u ≤ 1.32 ∧ 0 < R.bc u ∧
          (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2)) ∧
      (∀ u ∈ Icc (T.pl.t k) s,
        T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
        (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
          T'.pl.whatD (k + 1) u)) ∧
      (∀ u ∈ Icc (T.pl.t k) s,
        1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u ∧ T'.pl.whatD (k + 1) u ≤
          1.44 * T'.pl.growth (k + 1) u)) →
    ∃ C' : ℝ, 0 < C' ∧ C' < 1000 / T'.pl.psi0 (k + 1) ^ 2 ∧ T'.pl.H1m (k + 1) C' w
  /-- For `w ∈ (t_k, t₁]` with `manStart (k + 1) ≤ w`: if `T'` is a partial run up to `w` and
  regular there, `0 < varpiS k`, `0 < psi0 (k + 1) ≤ 1/800`, the slow time at `w` is at most `4`,
  `DressedManoeuvreRing T' k w t₁` holds, the growth of layer `k + 1` is positive on `[t_k, w]`,
  `StageWindowRing T k T' w` holds, `0.63 ≤ levelScale k · whatD / growth ≤ 3/2` at
  `manStart (k + 1)`, the stretching rates of `nbg (k + 1) s` are continuous and the slow time at
  `w` is at most `sv + c.D + 1/20` for every crossing time `sv`, then on `[manStart (k + 1), w]` the
  growth of layer `k + 1` is positive and at least `(1 - 0.47)` times its value at
  `manStart (k + 1)`. -/
  hGexp_of : ∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w → T'.pl.manStart (k + 1) ≤ w →
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext w →
    T'.RunRegular k w →
    0 < T'.pl.varpiS k → 0 < T'.pl.psi0 (k + 1) → T'.pl.psi0 (k + 1) ≤ 1 / 800 →
    T'.pl.slow k w ≤ 4 →
    DressedManoeuvreRing T' k w t₁ →
    (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
    StageWindowRing T k T' w →
    (0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
      (T'.pl.manStart (k + 1)) ∧
      T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
    (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
      (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
    (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
    ∀ u ∈ Icc (T'.pl.manStart (k + 1)) w, 0 < T'.pl.growth (k + 1) u ∧
    (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u
  /-- For `w ∈ (t_k, t₁]`: if `T'` is a partial run up to `w` and regular there,
  `0 < psi0 (k + 1) ≤ 1/800`, the carried stage facts and the records `StageRecords` hold on
  `[t_k, w]`, the layer proposition for `Cr` holds at `w`, the growth of layer `k + 1` is positive
  on `[t_k, w]`, `StageWindowRing T k T' w` holds, the stretching rates of `nbg (k + 1) s` are
  continuous, on `[t_k, w]` the buoyancy `kappaC` of `nbg (k + 1) w` is at most `2 κc` and within
  `1e-6` of `κc conjFactor (k + 1)` in ratio, and the slow time at `w` is at most `sv + c.D + 1/20`
  for every crossing time `sv`; and once the manoeuvre has started by `w`, also `0 < varpiS k`, the
  slow time at `w` is at most `4`, `DressedManoeuvreRing T' k w t₁` holds and
  `0.63 ≤ levelScale k · whatD / growth ≤ 3/2` at `manStart (k + 1)`: then the growth of layer
  `k + 1` is at most `e^(1/2) e^Λnext` on `[t_k, w]`. -/
  hcapG_of : ∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w →
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext w →
    T'.RunRegular k w →
    (T'.pl.manStart (k + 1) ≤ w → 0 < T'.pl.varpiS k) → 0 < T'.pl.psi0 (k + 1) →
    T'.pl.psi0 (k + 1) ≤ 1 / 800 →
    (T'.pl.manStart (k + 1) ≤ w → T'.pl.slow k w ≤ 4) →
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    (∀ s ∈ Icc (T.pl.t k) w, StageRecords
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) →
    (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
    (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
    (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
    StageWindowRing T k T' w →
    (T'.pl.manStart (k + 1) ≤ w →
      0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
        T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
        T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
    (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
      (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
    (∀ t ∈ Icc (T.pl.t k) w, |(T'.nbg (k + 1) w).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤
      1e-6 ∧ |(T'.nbg (k + 1) w).kappaC t| ≤ 2 * κc) →
    (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
    ∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp Λnext
  /-- For `1 ≤ j ≤ k + 1`, `gaugeL En j ≤ gaugeL Cn j / 2`. -/
  hhalf : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2
  /-- `gaugeL (excLetter En) 1 ≤ gaugeL Cn 1 / 2`. -/
  hhalfExc : T'.gaugeL (excLetter En) 1 ≤ T'.gaugeL Cn 1 / 2
  /-- `EnFloor β ≤ En β` for `0 < β ≤ 1/80`. -/
  henf : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ En β
  /-- For every tower and `1 ≤ j ≤ k + 1`, `NStar β_j ≤ N_j` gives `NEn β_j ≤ N_j`. -/
  hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    NEn (T'.pl.P j).β ≤ T'.pl.N j
  /-- For every tower and `1 ≤ j ≤ k + 1`, `NStar β_j ≤ N_j` gives `NCd β_j ≤ N_j`. -/
  hthrCd : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    NCd (T'.pl.P j).β ≤ T'.pl.N j
  /-- For `1 ≤ j ≤ k + 1`, `4 ≤ log N_j`. -/
  hlogN4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)
  /-- `Cr β ≤ Cn β` for every `β`. -/
  hCrCn : ∀ β : ℝ, Cr β ≤ Cn β
  /-- `8/β + 4 ≤ Cr β` for `0 < β ≤ 1/80`. -/
  hCr : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β
  /-- For every tower and layer `m ≥ 1` with `NStar β_m ≤ N_m`, `N_m` is at least the threshold
  `NthrRingOf` for the gauge exponent `Cn β_m`. -/
  hthrCn : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
    NthrRingOf g K hK Pr (T'.pl.P m).β (Cn (T'.pl.P m).β) χ₀ hχ ≤ T'.pl.N m
  /-- For `s ∈ [t_k, t₁]`: if `aPrevNext = frakAman k` once the manoeuvre has started by `s`, the
  records `StageRecords` and `StageCarried Cn` hold on `[t_k, s]`, and the facts `ClassFacts` of
  stage `k` hold up to `s`, then the ring window evaluations `WindowsEvalRing Cn` hold at `s`. -/
  hR : ∀ s ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ s → aPrevNext = T'.pl.frakAman k) →
    (∀ s' ∈ Icc (T.pl.t k) s, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
      s' ∧ StageCarried Cn T T' k s') →
    TowerEstimates.TowerData.ClassFacts T'.pl k s → WindowsEvalRing Cn T'.pl k s
  /-- `0 < ρ`. -/
  hρ : 0 < ρ
  /-- The profile `Pr.f` is `1` on the closed ball of radius `ρ`. -/
  hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1
  /-- With `D = N₁^(-2+2β₁) gaugeL (excLetter En) 1`, `3 (2 D) ≤ ρ b.ell0` and `2 (2 D) ≤ g.R₀ / 2`.
  -/
  hL0core : 3 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤
    ρ * b.ell0 ∧
    2 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤ g.R₀ / 2
  /-- `16 (1 + N0 + r₀⁻¹) (1 + t₁) ≤ gaugeL Cn 1`, with the base frequency `N0`. -/
  hL0room : 16 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * (1 + t₁) ≤ T'.gaugeL Cn 1
  /-- For `w ∈ [t_k, t₁]`: if `StageCarried Cn` holds on `[t_k, w)`, the stage conditions
  `StageCond` hold at `w`, and once the manoeuvre has started by `w`, `aPrevNext = frakAman k` and
  `DressedManoeuvreRing T' k w t₁` hold, then on `[t_k, w]` the tilt `tauTilt k` is `0` up to
  `manStart (k + 1)` and at most `1.35 psi0 (k + 1)` in absolute value from then on. -/
  hexc_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Ico (T.pl.t k) w, StageCarried Cn T T' k s) → Tower.StageCond T.pl T'.pl k w →
    (T'.pl.manStart (k + 1) ≤ w → aPrevNext = T'.pl.frakAman k) →
    (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
    ∀ t' ∈ Icc (T.pl.t k) w, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| ≤ 1.35 * T'.pl.psi0 (k + 1))
  /-- For `w ∈ [t_k, t₁]`: if the carried stage facts hold on `[t_k, w]`, the vorticity amplitude
  `Omega k` vanishes up to `min w (manStart (k + 1))` and is continuous on `[t_k, w]`, the buoyancy
  ratio `kappaC / (κc conjFactor k)` of the node backgrounds of layer `k` is within `1e-6` of `1` on
  `[t_k, w]`, and once the manoeuvre has started by `w`, `aPrevNext = frakAman k`,
  `DressedManoeuvreRing T' k w t₁` holds and `Omega k` has derivative `κc Agrad k sin (tauTilt k)`
  times that ratio on `(t_k, w)`, then `0 ≤ Omega k ≤ 3 sigmaFlat k` on `[t_k, w]`. -/
  hclock_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    (T'.pl.manStart (k + 1) ≤ w → aPrevNext = T'.pl.frakAman k) →
    (∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0) →
    ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) w) →
    (∀ u ∈ Icc (T.pl.t k) w, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6) →
    (T'.pl.manStart (k + 1) ≤ w → ∀ u ∈ Ioo (T.pl.t k) w, HasDerivAt (T'.pl.Omega k)
      (κc * T'.pl.Agrad k u * Real.sin (T'.pl.tauTilt k u) *
        ((T'.nbg k u).kappaC u / (κc * T'.conjFactor k u))) u) →
    (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
    ∀ t' ∈ Icc (T.pl.t k) w, 0 ≤ T'.pl.Omega k t' ∧ T'.pl.Omega k t' ≤ 3.0 * T'.pl.sigmaFlat k
  /-- `0 ≤ LO`. -/
  hLO0 : 0 ≤ LO
  /-- `0 ≤ LI`. -/
  hLI0 : 0 ≤ LI
  /-- `LO ≤ 4`. -/
  hLO : LO ≤ 4
  /-- `LI ≤ 12 / psi0 (k + 1)`. -/
  hLI : LI ≤ 12 / (T'.pl.P (k + 1)).psi0
  /-- For `w ∈ [t_k, t₁]`, the carried stage facts on `[t_k, w]` give
  `(∑_{j<k} |conjFactor j · Omega j|) (w - t_k) ≤ LO` on `[t_k, w]`. -/
  hΩolder_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    ∀ u ∈ Icc (T.pl.t k) w, (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) *
      (w - T.pl.t k) ≤ LO
  /-- For `w ∈ [t_k, t₁]`: if the carried stage facts hold on `[t_k, w]`, `ClassFacts` of stage `k`
  holds up to `w`, `Omega k` vanishes up to `min w (manStart (k + 1))`, and `Omega k` and
  `conjFactor k` are continuous on `[t_k, w]`, then there is `Λk`, monotone on `[t_k, w]` with
  `Λk t_k = 0` and derivative `|conjFactor k · Omega k|` within `[t_k, w]`, such that `Λk w ≤ LI`.
  -/
  hΛk_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    TowerEstimates.TowerData.ClassFacts T'.pl k w →
    (∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0) →
    ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) w) →
    ContinuousOn (T'.conjFactor k) (Icc (T.pl.t k) w) →
    ∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) w) ∧
      (∀ u ∈ Icc (T.pl.t k) w, HasDerivWithinAt Λk |T'.conjFactor k u *
        T'.pl.Omega k u| (Icc (T.pl.t k) w) u) ∧ Λk w ≤ LI
  /-- `(epsJRing Cε k σ_k + 16 P_k³ N_k^(-2+9β_k/4)) (t₁ - t_k) γ*_k ≤ 1/2`, with
  `σ_k = sigmaFlat k`, `P_k = gaugeL Cr k` and the deformation bound `γ*_k` of layer `k`. -/
  hSt : (T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
    (-2 + 9 / 4 * (T'.pl.P k).β)) *
    (t₁ - T.pl.t k) * (T'.pl.P k).gammaStar ≤ 1 / 2
  /-- `E (t₁ - t_k) (1 + LO + LI) γ*_k ≤ 1/16` for
  `E = 2 N_k^(-(1-6β_k)-5β_k/4) σ_k + 16 P_k³ N_k^(-2+9β_k/4)`, with `σ_k = sigmaFlat k`,
  `P_k = gaugeL Cr k` and the deformation bound `γ*_k` of layer `k`. -/
  hSn : (2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k +
      16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β)) *
    (t₁ - T.pl.t k) * (1 + LO + LI) * (T'.pl.P k).gammaStar ≤ 1 / 16
  /-- For `w ∈ (t_k, t₁]`: if the carried stage facts hold on `[t_k, w]` and the layer proposition
  for `Cr` holds at `w`, then for every recipe `R` on `nbg (k + 1) w` with
  `IsKinOnRing (k + 1) w R`, with `N = N_{k+1}`, `β = β_{k+1}`, `C = NvlCRingOf …` at `Cr β`,
  `L = C log(N)^C` and `A = 6 N^(β/2) gaugeL Cr (k + 1)`, and for `u ∈ [t_k, w]` and
  `‖δ‖ ≤ N^(-2+9β/4)`: the velocity `uL (k + 1) u` is the layer velocity `vLayer u` of `R` read from
  node `k + 1`; `‖vLayer u 0‖ ≤ L A N^(-2+3β/2)`; the component of `vLayer u δ` along the unit wave
  vector of `R` is at most `L A N^(-2+β/2)` in absolute value; and for one function `ωk1` with
  `|ωk1 u| ≤ A N^(β/2) L`,
  `‖vLayer u δ - vLayer u 0 - ωk1 u ⟪ξ̂, δ⟫ ξ̂⊥‖ ≤ A L (N^(-3β/2) ‖δ‖ + N^(1+β/2) ‖δ‖²)`, where `ξ̂`
  is the unit wave vector of layer `k + 1`. -/
  hvlip_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
    ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w),
          T'.IsKinOnRing (k + 1) w R →
      (∀ u ∈ Icc (T.pl.t k) w, ∀ x : R2, T'.pl.uL (k + 1) u x =
        Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u (x - T'.nodeRel (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) w, ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
            (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + 3 / 2 * (T'.pl.P (k + 1)).β)) ∧
        (∀ u ∈ Icc (T.pl.t k) w, ∀ δ : R2, ‖δ‖ ≤
          T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
          |inner ℝ ((‖R.xi (T'.pl.P (k + 1)).N u‖)⁻¹ • R.xi (T'.pl.P (k + 1)).N u)
            (Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + (T'.pl.P (k + 1)).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) w, |ωk1 u| ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) *
            (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.t k) w, ∀ δ : R2, ‖δ‖ ≤
              T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
            ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ -
              Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight
                  (innerSL ℝ (Tower.unitVec (T'.pl.xi (k + 1) u)))
                  (Layer.perp (Tower.unitVec (T'.pl.xi (k + 1) u))) δ‖ ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
                (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
                  Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
                  (Cr (T'.pl.P (k + 1)).β) χ₀ hχ) *
                (T'.pl.N (k + 1) ^ (-(3 / 2 * (T'.pl.P (k + 1)).β)) * ‖δ‖ +
                  T'.pl.N (k + 1) ^ (1 + (T'.pl.P (k + 1)).β / 2) * ‖δ‖ ^ 2)))
  /-- For `w ∈ (t_k, t₁]`, the carried stage facts on `[t_k, w]` give, for every `ts' ∈ [t_k, w]`,
  that on `[t_k, ts']` the wave vector `ξ_{k+1}` has derivative `-(D)* ξ_{k+1}` within `[t_k, ts']`,
  where `D` is the derivative of `Vlt (k + 1) u` at `nodeRel (k + 1) u`. -/
  hxiT_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
              StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
              Tower.StageH2 T'.pl k u) →
    T.pl.t k < w →
    ∀ ts' ∈ Icc (T.pl.t k) w, ∀ u ∈ Icc (T.pl.t k) ts', HasDerivWithinAt (T'.pl.xi (k + 1))
      (-(ContinuousLinearMap.adjoint (fderiv ℝ (T'.Vlt (k + 1) u) (T'.nodeRel (k + 1) u)))
              (T'.pl.xi (k + 1) u)) (Icc (T.pl.t k) ts') u
  /-- For `w ∈ [t_k, t₁]`: if the carried stage facts hold on `[t_k, w]` and on `[t_k, w]` the cross
  component `⟪ξ̂_k, (DuL_k - conjFactor k · Omega k · S_k) v⟫` is at most
  `2 N_k^(-(1-6β_k)-5β_k/4) σ_k ‖v‖`, then for every `ts' ∈ [t_k, w]` there are `Dk`, `Ek` and
  `trk = 0` on `[t_k, ts']` such that `ξ_k` has derivative `-(Dk)* ξ_k` within `[t_k, ts']`,
  `Dk = ψ' J + trk id + ∑_{j<k} conjFactor j · Omega j · S_j + Ek` with `‖Ek‖ (ts' - t_k) ≤ 1/2`,
  and `E = DVlt_{k+1} - Dk - conjFactor k · Omega k · S_k` has
  `‖E‖ ≤ epsJRing Cε k σ_k + 16 P_k³ N_k^(-2+9β_k/4)` and
  `|⟪ξ̂_k, E ξ̂_k⊥⟫| ≤ 2 N_k^(-(1-6β_k)-5β_k/4) σ_k + 16 P_k³ N_k^(-2+9β_k/4)`. Here `DuL_k` and
  `DVlt_{k+1}` are the derivatives at `0` of `uL k u` and `Vlt (k + 1) u`, `S_j = ⟪ξ̂_j, ·⟫ ξ̂_j⊥`
  for the unit wave vector `ξ̂_j` of layer `j`, `σ_k = sigmaFlat k` and `P_k = gaugeL Cr k`. -/
  hT12_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
              StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
              Tower.StageH2 T'.pl k u) →
    (∀ u ∈ Icc (T.pl.t k) w, ∀ v : R2,
      |inner ℝ (Tower.unitVec (T'.pl.xi k u))
        ((fderiv ℝ (T'.pl.uL k u) 0 -
          (T'.conjFactor k u * T'.pl.Omega k u) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
              (perp (Tower.unitVec (T'.pl.xi k u)))) v)| ≤
      2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) *
          T'.pl.sigmaFlat k * ‖v‖) →
    ∀ ts' ∈ Icc (T.pl.t k) w, ∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
      (∀ u ∈ Icc (T.pl.t k) ts',
          HasDerivWithinAt (T'.pl.xi k) (-(ContinuousLinearMap.adjoint (Dk u)) (T'.pl.xi k u))
          (Icc (T.pl.t k) ts') u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', Dk u = (deriv T'.pl.ψ u) • Tower.Jop +
          (trk u) • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, (T'.conjFactor j u * T'.pl.Omega j u) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi j u)))
            (perp (Tower.unitVec (T'.pl.xi j u)))) + Ek u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', ‖Ek u‖ * (ts' - T.pl.t k) ≤ 1 / 2) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', ‖fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
          (T'.conjFactor k u * T'.pl.Omega k u) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
              (perp (Tower.unitVec (T'.pl.xi k u)))‖ ≤
        (T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
          (-2 + 9 / 4 * (T'.pl.P k).β))) ∧
      (∀ u ∈ Icc (T.pl.t k) ts',
          |inner ℝ (Tower.unitVec (T'.pl.xi k u)) ((fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
          (T'.conjFactor k u * T'.pl.Omega k u) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
              (perp (Tower.unitVec (T'.pl.xi k u))))
          (perp (Tower.unitVec (T'.pl.xi k u))))| ≤
        (2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k +
          16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β))) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', trk u = 0)
  /-- For `w ∈ [t_k, t₁]`, the carried stage facts on `[t_k, w]` give
  `(∑_{j<k} |conjFactor j · Omega j| |⟪ξ̂_j, ξ̂_k⊥⟫|) (w - t_k) ≤ 1/4` on `[t_k, w]`, for the unit
  wave vectors `ξ̂_j`. -/
  hT3_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
    ∀ u ∈ Icc (T.pl.t k) w, (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| *
        |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))|) * (w -
            T.pl.t k) ≤ 1 / 4
  /-- For `w ∈ [t_k, t₁]`, the carried stage facts on `[t_k, w]` give
  `2^(-1/2) ≤ ‖xiN k‖ ≤ 6.5 / psi0 k` on `[t_k, w]`, for the unit-frequency wave vector `xiN k` of
  layer `k`. -/
  hstretch_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
            StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
            Tower.StageH2 T'.pl k u) →
    ∀ u ∈ Icc (T.pl.t k) w, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k u‖ ∧
            ‖T'.pl.xiN k u‖ ≤ 6.5 / (T'.pl.P k).psi0
  /-- The tilt sizes do not increase: `psi0 (k + 1) ≤ psi0 k`. -/
  hψmono : (T'.pl.P (k + 1)).psi0 ≤ (T'.pl.P k).psi0
  /-- For `1 ≤ j ≤ k + 1`, `10 / psi0 j ≤ gaugeL Cr j`. -/
  hγ : ∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j
  /-- For `w ∈ [t_k, t₁]` and `1 ≤ j ≤ k`, `w - tIn j ≤ 2 log N_j`. -/
  hlife : ∀ w ∈ Icc (T.pl.t k) t₁, ∀ j, 1 ≤ j → j ≤ k → w - T'.pl.tIn j ≤ 2 * Real.log (T'.pl.N j)
  /-- For every tower and layer `j ≥ 1` with `NStar β_j ≤ N_j`, `N_j` is at least the threshold
  `NvlNthrRingOf` for `Cr β_j`. -/
  hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j
  /-- For every tower and layer `j ≥ 1` with `NStar β_j ≤ N_j`, `C log(N_j)^C ≤ N_j^(β_j/2)` for
  `C = NvlCRingOf …` at `Cr β_j`. -/
  hvlCR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
        Real.log (T'.pl.N j) ^ NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
            T'.pl.N j ^ ((T'.pl.P j).β / 2)
  /-- `N₁^(-2+2β₁) gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2)`. -/
  hcoreCn : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2)
  /-- `steerSiteJetsConstR g η M₁ + b.Gbar0 + 1 ≤ gaugeL En 1`, for the jet order `M₁` of layer `1`.
  -/
  hstJ : steerSiteJetsConstR g η (T'.pl.P 1).M + b.Gbar0 + 1 ≤ T'.gaugeL En 1
  /-- `t₁ - t_k ≤ varsigma k`, the stage time of `T`. -/
  hera : t₁ - T.pl.t k ≤ T.pl.varsigma k
  /-- For `w ∈ [t_k, t₁]`, the carried stage facts on `[t_k, w]` give
  `|⟪ξ̂_j, ξ̂_k⊥⟫| ≤ 0.7 psi0 (j + 1)` on `[t_k, w]` for every `j < k`, for the unit wave vectors
  `ξ̂_j`. -/
  hfanAng_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
            StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
            Tower.StageH2 T'.pl k u) →
    ∀ u ∈ Icc (T.pl.t k) w, ∀ j, j < k →
      |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))| ≤
          0.7 * T'.pl.psi0 (j + 1)
  /-- On `[t_k, t₁]`, the steering velocity `vStS u` seen from the centre has derivative `ψ'(u) J`
  at `0`. -/
  hsteer : ∀ u ∈ Icc (T.pl.t k) t₁, HasFDerivAt (T'.vStS u) ((deriv T'.pl.ψ u) • Tower.Jop) 0
  /-- The growth of layer `k + 1` is continuous on `[t_k, t₁]`. -/
  hcontG : ContinuousOn (T'.pl.growth (k + 1)) (Icc (T.pl.t k) t₁)
  /-- `‖ξ_{k+1}‖` is continuous on `[t_k, t₁]`. -/
  hcontXi : ContinuousOn (fun u ↦ ‖T'.pl.xi (k + 1) u‖) (Icc (T.pl.t k) t₁)
  /-- For `w ∈ (t_k, t₁]`, the carried stage facts on `[t_k, w]` give, for `u ∈ [t_k, w]` and `x` on
  the segment from `0` to `nodeRel (k + 1) u`, that `Vlt (k + 1) u` and its derivative are
  differentiable at `x`, with second derivative of norm at most `gaugeL Cn (k + 1)`. -/
  hhess1_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
    T.pl.t k < w →
    ∀ u ∈ Icc (T.pl.t k) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel (k + 1) u),
      DifferentiableAt ℝ (T'.Vlt (k + 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x‖ ≤ T'.gaugeL Cn (k + 1)
  /-- For `w ∈ (t_k, t₁]`: if the carried stage facts hold on `[t_k, w]`, the layer proposition for
  `Cr` holds at `w`, the size predicate of `pde` for `Cr` holds for every layer `1 ≤ j ≤ k` on
  `[t_k, w]`, and the base node bounds `Lnode0 Cn` hold on `[0, u]` for `u ∈ [t_k, w]`, then for
  `ts' ∈ (t_k, w]` the stretching rates of `nbg k ts'` and `nbg (k + 1) ts'` are at most `μB` in
  absolute value on `[t_k, ts']`. -/
  hmu_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
    T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
    (∀ u ∈ Icc (T.pl.t k) w, ∀ j, 1 ≤ j → j ≤ k →
          (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j u) →
    (∀ u ∈ Icc (T.pl.t k) w, T'.Lnode0 Cn 0 u) →
    ∀ ts' ∈ Ioc (T.pl.t k) w, ∀ u ∈ Icc (T.pl.t k) ts', |(T'.nbg k ts').mu u| ≤ μB ∧
          |(T'.nbg (k + 1) ts').mu u| ≤ μB
  /-- If `1 ≤ k`:
  `P_k (N_k^(-2+2β_k) P_k) + P_{k+1} (N_{k+1}^(-2+2β_{k+1}) P_{k+1}) + μB ≤ 1e-8 sigmaFlat (k - 1)`,
  with `P_j = gaugeL Cn j` and `sigmaFlat (k - 1)` of `T`. -/
  hthrE : 1 ≤ k → T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
    T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) + μB ≤ 1e-8 * T.pl.sigmaFlat (k - 1)
  /-- `P_k (N_k^(-2+2β_k) P_k) + P_{k+1} (N_{k+1}^(-2+2β_{k+1}) P_{k+1}) ≤ 1e-12 psi0 (k + 1)`, with
  `P_j = gaugeL Cn j`. -/
  hthrM' : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
    T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ 1e-12 * T'.pl.psi0 (k + 1)
  /-- `8 (N_k^(-2+2β_k) P_k + N₁^(-2+2β₁) P₁) r₀⁻¹ ≤ 1e-11`, with `P_j = gaugeL Cn j`. -/
  hthrConj : 8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
    T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤ 1e-11
  /-- With `D_j = N_j^(-2+2β_j) gaugeL Cn j`, `C_i = CszRingOf … 0` at `Cr β_i` and the parked
  amplitudes `θ_i`: `12 (D₁ + D_k + D_{k+1}) / r₀ + (A0 (2 D₁ + D_k + D_{k+1}) + ∑_{1≤i≤k} |C_i|
  log(N_i)^|C_i| θ_i) / b.Gbar0 ≤ 5e-7`. -/
  hthrκ : 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
          T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
      T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) / g.r₀ +
    (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
        T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) +
      ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
        Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
          (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7
  /-- For `1 ≤ m ≤ k`, with `D_j`, `C_i` and `θ_i` as in `hthrκ`:
  `12 (D₁ + D_m) / r₀ + (A0 (2 D₁ + D_m) + ∑_{1≤i≤k} |C_i| log(N_i)^|C_i| θ_i) / b.Gbar0 ≤ 5e-7`. -/
  hthrκP : ∀ m, 1 ≤ m → m ≤ k →
    12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
      (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
        ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
          Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7
  /-- For every tower and layer `j ≥ 1` with `NStar β_j ≤ N_j`, with `C = CshRingOf …` at `Cr β_j`
  and `P_j = gaugeL Cr j`:
  `log N_j · N_j^(1/4) · C log(N_j)^C · 6 N_j^(β_j/2) P_j · N_j^(-2+11β_j/4) ≤ 1e-9`,
  `log N_j · (4 P_j² + 2) N_j^(-2+2β_j) gaugeL Cn j ≤ 1e-9` and
  `log(N_j)² N_j^(-4+4β_j) (gaugeL Cn j)³ ≤ 1e-9`. -/
  hμthrP : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    Real.log (T'.pl.N j) * T'.pl.N j ^ (1 / 4 : ℝ) *
        (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          (6 * (T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j)) * (T'.pl.P j).N ^
            (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-9 ∧
      Real.log (T'.pl.N j) * ((4 * T'.gaugeL Cr j ^ 2 + 2) *
          (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-9 ∧
      Real.log (T'.pl.N j) ^ 2 * (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-9
  /-- `N_k` is at least the threshold `NcrNthrRingOf` for `Cr β_k`. -/
  hthrNcr : NcrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ T'.pl.N k
  /-- `C log(N_k)^C E ≤ N_k^(-3β_k/2) gaugeL Cε k σ_k N_k^(-1/2)` for `C = NcrCRingOf …` at
  `Cr β_k`, where `σ_k = sigmaFlat k` and
  `E = 3.4 σ_k N_k^(-1+4β_k) + N_k^(β_k) G (N_k^(-1+2β_k) + N_k^(-1+9β_k/4))` with the layer's gauge
  `G` at `max (Cr β_k) 0`; and `gaugeL En k ≤ N_k^(β_k/4)`. -/
  hthrNcrAbs : NcrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        Real.log (T'.pl.N k) ^ NcrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
          T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
            (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
      T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^
          (-(1 / 2 : ℝ)) ∧
    T'.gaugeL En k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)
  /-- `N_k` is at least the threshold `NnrNthrRingOf` for `Cr β_k`. -/
  hthrNnr : NnrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ T'.pl.N k
  /-- `C log(N_k)^C E ≤ epsJRing Cε k N_k^(-(1-6β_k)) σ_k` for `C = NnrCRingOf …` at `Cr β_k`, with
  `σ_k` and `E` as in `hthrNcrAbs`; and `gaugeL En k ≤ N_k^(β_k/4)`. -/
  hthrNnrAbs : NnrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        Real.log (T'.pl.N k) ^ NnrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
          T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
            (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
      T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k ∧
    T'.gaugeL En k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)
  /-- `gaugeL Cε k ≤ N_k^(β_k/4)`. -/
  hslackCε : T'.gaugeL Cε k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)
  /-- `gaugeL Cn k ≤ N_k^(β_k/4)`. -/
  hslackCn : T'.gaugeL Cn k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)
  /-- For `w ∈ (t_k, t₁]`: if the carried stage facts hold on `[t_k, w]` and the layer proposition
  for `Cr` holds at `w`, then for every recipe `R` on `nbg (k + 1) w` with
  `IsKinOnRing (k + 1) w R`, the rate `sigmaNext` of the next stage is at most
  `N_{k+1}^(β_{k+1}/2) gaugeL Cr (k + 1)`. -/
  hσw_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
    T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
    ∀ (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w)),
          T'.IsKinOnRing (k + 1) w R →
      Layer.sigmaNext κc Pr (T'.pl.P (k + 1)) R (T'.pl.N k) w ≤
          T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)
  /-- On `[0, t_k]` the centre moves with speed at most `16 N₁^(-2+2β₁) P²`, where
  `P = gaugeL (speedLetter En) 1`. -/
  hspeed0 : ∀ u ∈ Icc 0 (T.pl.t k), ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) *
          T'.gaugeL (speedLetter En) 1 ^ 2
  /-- For `u ∈ [0, t_k]`, the phase offset `basePhaseOff u` of the base layer is at most
  `u N₁^(-2+2β₁) gaugeL (phaseLetter En) 1` in absolute value. -/
  hphase0 : ∀ u ∈ Icc 0 (T.pl.t k),
    |T'.basePhaseOff u| ≤ u * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1)
  /-- For `w ∈ [t_k, t₁]`, `StageCarried Cn` on `[t_k, w]` gives the ring site jet bounds of the
  base layer with tolerance `epsJRing Cε 0` on `[t_k, w]`. -/
  hbase0_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    ∀ s ∈ Icc (T.pl.t k) w, SiteJetBoundsRing T' (T'.epsJRing Cε) 0 s
  /-- `N_{k+1}^(-2+2β_{k+1}) gaugeL Cn (k + 1) ≤ g.R₀ / 10`. -/
  habsNew : (T'.pl.P (k + 1)).N ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) ≤ g.R₀ / 10
  /-- For `w ∈ [t_k, t₁]`: if `StageRecords` and `StageCarried Cn` hold on `[t_k, w]`, then the
  stretching rates `μ_m` of the node backgrounds `nbg m w` are within their budgets:
  `∫_{tIn 1}^w |μ_1| ≤ 2 DmuR Cn T' 1 w` when `1 ≤ k`, and
  `∫_{tIn m}^w |μ_m - μ_{m-1}| ≤ 2 DmuR Cn T' m w` for `2 ≤ m ≤ k`. -/
  hmuDiff_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ u ∈ Icc (T.pl.t k) w, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        u ∧ StageCarried Cn T T' k u) →
    (1 ≤ k → (∫ u in T'.pl.tIn 1..w, |(T'.nbg 1 w).mu u|) ≤ 2 * DmuR Cn T' 1 w) ∧
    ∀ m, 2 ≤ m → m ≤ k → (∫ u in T'.pl.tIn m..w, |(T'.nbg m w).mu u - (T'.nbg (m - 1) w).mu u|) ≤
        2 * DmuR Cn T' m w
  /-- For `w ∈ [t_k, t₁]`, the carried stage facts on `[t_k, w]` give, for `1 ≤ m ≤ k`,
  `u ∈ [tIn m, w]` and `x` on the segment from `0` to `nodeRel m u`, that `GamFlat m u` and
  `Vlt m u` and their derivatives are differentiable at `x`, with second derivatives of norm at most
  `gaugeL Cn m`. -/
  hhess_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
    ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      (DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cn m) ∧
      (DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ T'.gaugeL Cn m)
  /-- For `w ∈ (t_k, t₁]`: if the carried stage facts hold on `[t_k, w]` and the layer proposition
  for `Cr` holds at `w`, then for `u ∈ [t_k, w]` and `x` on the segment from `0` to
  `nodeRel (k + 1) u`, `GamFlat (k + 1) u` and its derivative are differentiable at `x`, with second
  derivative of norm at most `gaugeL Cn (k + 1)`. -/
  hhessC_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
    T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
    ∀ u ∈ Icc (T.pl.t k) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel (k + 1) u),
      DifferentiableAt ℝ (T'.GamFlat (k + 1) u) x ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x‖ ≤ T'.gaugeL Cn (k + 1)
  /-- For `w ∈ [t_k, t₁]`, the carried stage facts on `[t_k, w]` give, for `2 ≤ m ≤ k` and
  `u ∈ [tIn m, w]`: on the segment from `nodeRel (m - 1) u` to `nodeRel m u`, `Vlt (m - 1) u` and
  its derivative are differentiable with second derivative of norm at most `gaugeL Cn (m - 1)`; and
  on the segment from `0` to `nodeRel m u`, `uL (m - 1) u` and its derivative are differentiable
  with second derivative of norm at most `gaugeL Cn m`. -/
  hhessPar_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
    ∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w,
      (∀ x ∈ segment ℝ (T'.nodeRel (m - 1) u) (T'.nodeRel m u),
        DifferentiableAt ℝ (T'.Vlt (m - 1) u) x ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x‖ ≤ T'.gaugeL Cn (m - 1)) ∧
      (∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
        DifferentiableAt ℝ (T'.pl.uL (m - 1) u) x ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x‖ ≤ T'.gaugeL Cn m)

end Chain

section Main
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles}

/-- The threshold conditions on the constants of the ring construction that every stage of the tower
uses. -/
structure RingThresholdHyps (κc : ℝ) (Pr : Profiles) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (NStar Cr Cn Cε En EnFloor : ℝ → ℝ) (b : RingBaseParams g) (CM : ℕ → ℝ) : Prop where
  /-- `CM M` is nonnegative and bounds the first derivatives of every polynomial `G : Poly M` on the
  unit ball: `|∂_j G x - ∂_j G 0| ≤ 2 CM M ‖G‖ ‖x‖`. -/
  hCM : ∀ (M : ℕ), 0 ≤ CM M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2), ∀ x ∈ Metric.ball (0 : R2) 1,
    |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖
  /-- `EnFloor β ≤ En β` for `0 < β ≤ 1/80`. -/
  henf : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ En β
  /-- For every tower with `NStar β_1 ≤ N_1`, `gaugeL (excLetter En) 1 ≤ gaugeL Cn 1 / 2`. -/
  hhalfExc : ∀ (T' : TowerData g κc Pr), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
        T'.gaugeL (excLetter En) 1 ≤ T'.gaugeL Cn 1 / 2
  /-- For every tower and layer `m ≥ 1` with `NStar β_m ≤ N_m` and `N_m^(-β_m/2) ≤ psi0 m`: `1 ≤ M`,
  `8 γ*² ℓ ≤ 1` and `G² (2 CM M G² (8 γ*² ℓ)) ≤ 1/32` for the layer's gauge `G` at `Cr β_m`. -/
  hnondeg : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
    T'.pl.N m ^ (-((T'.pl.P m).β / 2)) ≤ T'.pl.psi0 m →
    1 ≤ (T'.pl.P m).M ∧ 8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell ≤ 1 ∧
    (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
      (2 * CM (T'.pl.P m).M * (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
        (8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell)) ≤ 1 / 32
  /-- For every tower and layer `m ≥ 1` with `NStar β_m ≤ N_m`, `32 log (1/β_m) + 80 ≤ β_m log N_m`.
  -/
  habs14 : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
    32 * Real.log (1 / (T'.pl.P m).β) + 80 ≤ (T'.pl.P m).β * Real.log (T'.pl.N m)
  /-- `Cr β ≤ Cn β` for every `β`. -/
  hCrCn : ∀ β : ℝ, Cr β ≤ Cn β
  /-- `3 Cr β + 4 ≤ Cn β` for every `β`. -/
  hCn3 : ∀ β : ℝ, 3 * Cr β + 4 ≤ Cn β
  /-- `8/β + 5 ≤ Cr β` for `0 < β ≤ 1/80`. -/
  hCr5 : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 5 ≤ Cr β
  /-- The base swirl level `Gbar0` is at least `1`. -/
  hGb1 : 1 ≤ b.Gbar0
  /-- For every tower and layer `m ≥ 1` with `NStar β_m ≤ N_m`, `N_m` is at least the threshold
  `NthrRingOf` for the gauge exponent `Cn β_m`. -/
  hthrCn : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
    NthrRingOf g K hK Pr (T'.pl.P m).β (Cn (T'.pl.P m).β) χ₀ hχ ≤ T'.pl.N m
  /-- For every tower and layer `k ≥ 1` with `NStar β_k ≤ N_k`, `N_k` is at least the threshold
  `NcrNthrRingOf` for `Cr β_k`. -/
  hthrNcrR : ∀ (T' : TowerData g κc Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
    NcrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ T'.pl.N k
  /-- For every tower and layer `k ≥ 1` with `NStar β_k ≤ N_k` and `1 ≤ σ_k = sigmaFlat k`:
  `C log(N_k)^C E ≤ N_k^(-3β_k/2) gaugeL Cε k σ_k N_k^(-1/2)` for `C = NcrCRingOf …`, where
  `E = 3.4 σ_k N_k^(-1+4β_k) + N_k^(β_k) G (N_k^(-1+2β_k) + N_k^(-1+9β_k/4))` with the layer's gauge
  `G` at `max (Cr β_k) 0`; and `gaugeL En k ≤ N_k^(β_k/4)`. -/
  hthrNcrAbsR : ∀ (T' : TowerData g κc Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
        1 ≤ T'.pl.sigmaFlat k →
    (NcrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        Real.log (T'.pl.N k) ^ NcrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
          T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
            (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
      T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^
        (-(1 / 2 : ℝ))) ∧
    T'.gaugeL En k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)
  /-- For every tower and layer `k ≥ 1` with `NStar β ≤ N` for layers `k` and `k + 1`,
  `N_k² ≤ N_{k+1}`, `N_k^(-β_k/2) ≤ psi0 (k + 1) gaugeJ Cn k` and
  `10⁵ e^(-10⁻⁶) ≤ κc Agrad k (manStart (k + 1))`: `a_k + a_{k+1} ≤ 10⁻¹⁴ psi0 (k + 1) varpiS k` and
  `a_k + a_{k+1} ≤ 10⁻¹² psi0 (k + 1)`, where `a_j = (gaugeL Cn j)² N_j^(-2+2β_j)`. -/
  hthrMR : ∀ (T' : TowerData g κc Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
        NStar (T'.pl.P (k + 1)).β ≤ T'.pl.N (k + 1) →
    T'.pl.N k ^ 2 ≤ T'.pl.N (k + 1) →
    T'.pl.N k ^ (-((T'.pl.P k).β / 2)) ≤ T'.pl.psi0 (k + 1) * T'.pl.gaugeJ Cn k →
    (1e5 : ℝ) * Real.exp (-(1e-6 : ℝ)) ≤ κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) →
    T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤
      1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k ∧
    T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ 1e-12 * T'.pl.psi0 (k + 1)
  /-- For every tower and layer `k ≥ 1` with `NStar β ≤ N` for layers `k` and `k + 1`,
  `N_k² ≤ N_{k+1}` and `N_k^(-β_k/2) ≤ psi0 (k + 1) gaugeJ Cn k`:
  `a_k + a_{k+1} ≤ 10⁻¹² psi0 (k + 1)`, where `a_j = (gaugeL Cn j)² N_j^(-2+2β_j)`. -/
  hthrMpR : ∀ (T' : TowerData g κc Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
        NStar (T'.pl.P (k + 1)).β ≤ T'.pl.N (k + 1) →
    T'.pl.N k ^ 2 ≤ T'.pl.N (k + 1) →
    T'.pl.N k ^ (-((T'.pl.P k).β / 2)) ≤ T'.pl.psi0 (k + 1) * T'.pl.gaugeJ Cn k →
    T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ 1e-12 * T'.pl.psi0 (k + 1)
  /-- For every tower and layer `k ≥ 1` with `NStar β ≤ N` for layers `1` and `k`, `r₀⁻¹ ≤ log N_1`
  and `N_1 ≤ N_k`: `8 (o_k + o_1) / r₀ ≤ 10⁻¹¹`, where `o_j = N_j^(-2+2β_j) gaugeL Cn j`. -/
  hthrConjR : ∀ (T' : TowerData g κc Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
        NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
    g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) → T'.pl.N 1 ≤ T'.pl.N k →
    8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤ 1e-11
  /-- For every tower and stage `k ≥ 1` with `NStar β_j ≤ N_j` for `1 ≤ j ≤ k + 1`, `N_j² ≤ N_{j+1}`
  for `1 ≤ j ≤ k`, `r₀⁻¹ ≤ log N_1`, `A0 ≤ log N_1` and `1 ≤ Gbar0`:
  `12 (o_1 + o_k + o_{k+1}) / r₀ + (A0 (2 o_1 + o_k + o_{k+1}) + S) / Gbar0 ≤ 5·10⁻⁷`, where
  `o_j = N_j^(-2+2β_j) gaugeL Cn j`, `S = ∑_{i=1}^k |C_i| log(N_i)^|C_i| thetaPark_i` and
  `C_i = CszRingOf … 0` for layer `i`. -/
  hthrκR : ∀ (T' : TowerData g κc Pr) (k : ℕ), 1 ≤ k →
        (∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j) →
    (∀ j, 1 ≤ j → j ≤ k → T'.pl.N j ^ 2 ≤ T'.pl.N (j + 1)) →
    g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) → T'.pl.base.A0 ≤ Real.log (T'.pl.N 1) → 1 ≤ b.Gbar0 →
    12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 + T'.pl.N k ^ (-2 + 2 * T'.betaL k) *
        T'.gaugeL Cn k +
        T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) / g.r₀ +
      (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
        T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
          T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) +
        ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
          Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7
  /-- For every tower, stage `k` and layer `1 ≤ m ≤ k` with `NStar β_j ≤ N_j` for `1 ≤ j ≤ k + 1`,
  `N_j² ≤ N_{j+1}` for `1 ≤ j ≤ k`, `r₀⁻¹ ≤ log N_1`, `A0 ≤ log N_1` and `1 ≤ Gbar0`:
  `12 (o_1 + o_m) / r₀ + (A0 (2 o_1 + o_m) + S) / Gbar0 ≤ 5·10⁻⁷`, where
  `o_j = N_j^(-2+2β_j) gaugeL Cn j`, `S = ∑_{i=1}^k |C_i| log(N_i)^|C_i| thetaPark_i` and
  `C_i = CszRingOf … 0` for layer `i`. -/
  hthrκPR : ∀ (T' : TowerData g κc Pr) (k m : ℕ), 1 ≤ m → m ≤ k →
        (∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j) →
    (∀ j, 1 ≤ j → j ≤ k → T'.pl.N j ^ 2 ≤ T'.pl.N (j + 1)) →
    g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) → T'.pl.base.A0 ≤ Real.log (T'.pl.N 1) → 1 ≤ b.Gbar0 →
    12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
        T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
      (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
        T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
        ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
          Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7
  /-- For every tower and layer `j ≥ 1` with `NStar β_j ≤ N_j`, `gaugeL Cn j ≤ N_j^(β_j/4)`. -/
  hslackCn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    T'.gaugeL Cn j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4)
  /-- For every tower and layer `j ≥ 1` with `NStar β_j ≤ N_j`, `gaugeL Cε j ≤ N_j^(β_j/4)`. -/
  hslackCεR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    T'.gaugeL Cε j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4)
  /-- For `0 < β ≤ 1/80`, every `N ≥ NStar β` is at least the threshold `thr4RingOf` for `Cn` at
  `β`. -/
  hthr4n : ∀ (β N : ℝ), 0 < β → β ≤ 1 / 80 → NStar β ≤ N → thr4RingOf g K hK Pr Cn χ₀ hχ β ≤ N
  /-- For every tower and layer `k ≥ 1` with `NStar β_k ≤ N_k`, `N_k` is at least the threshold
  `NnrNthrRingOf` for `Cr β_k`. -/
  hthrNnrR : ∀ (T' : TowerData g κc Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
    NnrNthrRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ T'.pl.N k
  /-- For every tower and layer `k ≥ 1` with `NStar β_k ≤ N_k` and `1 ≤ σ_k = sigmaFlat k`:
  `C log(N_k)^C E ≤ epsJRing Cε k N_k^(-(1-6β_k)) σ_k` for `C = NnrCRingOf …`, where
  `E = 3.4 σ_k N_k^(-1+4β_k) + N_k^(β_k) G (N_k^(-1+2β_k) + N_k^(-1+9β_k/4))` with the layer's gauge
  `G` at `max (Cr β_k) 0`; and `gaugeL En k ≤ N_k^(β_k/4)`. -/
  hthrNnrAbsR : ∀ (T' : TowerData g κc Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
        1 ≤ T'.pl.sigmaFlat k →
    (NnrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        Real.log (T'.pl.N k) ^ NnrCRingOf g K hK Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
          T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
            (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
      T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k) ∧
    T'.gaugeL En k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)
  /-- For every tower, layer `k ≥ 1` and time `t` with `NStar β_k ≤ N_k`, `1 ≤ σ_k = sigmaFlat k`,
  `0 < psi0 k`, `ρ_k ≤ 364.8 N_k^(β_k) / psi0 k`, `10 / psi0 k ≤ gaugeL Cn k`, `0 ≤ t - t_k` and
  `σ_k (t - t_k) ≤ 1.2 √ρ_k`:
  `(epsJRing Cε k σ_k + 16 (gaugeL Cr k)³ N_k^(-2+9β_k/4)) (t - t_k) γ*_k ≤ 1/2`. -/
  hStR : ∀ (T' : TowerData g κc Pr) (k : ℕ) (t : ℝ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
    1 ≤ T'.pl.sigmaFlat k → 0 < T'.pl.psi0 k →
    T'.pl.rho k ≤ 364.8 * T'.pl.N k ^ (T'.pl.P k).β / T'.pl.psi0 k → 10 / T'.pl.psi0 k ≤
        T'.gaugeL Cn k →
    0 ≤ t - T'.pl.t k → T'.pl.sigmaFlat k * (t - T'.pl.t k) ≤ 1.2 * Real.sqrt (T'.pl.rho k) →
    (T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
        (-2 + 9 / 4 * (T'.pl.P k).β)) *
      (t - T'.pl.t k) * (T'.pl.P k).gammaStar ≤ 1 / 2
  /-- For every tower, layer `k ≥ 1`, time `t` and `LO`, `LI` under the conditions of `hStR` with
  `0 ≤ LO ≤ 4` and `0 ≤ LI ≤ 12 N_k^(β_k/2) gaugeJ Cn k`:
  `(a + b) (t - t_k) (1 + LO + LI) γ*_k ≤ 1/16` with `a = 2 N_k^(-(1-6β_k)-5β_k/4) σ_k` and
  `b = 16 (gaugeL Cr k)³ N_k^(-2+9β_k/4)`. -/
  hSnR : ∀ (T' : TowerData g κc Pr) (k : ℕ) (t LO LI : ℝ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
    1 ≤ T'.pl.sigmaFlat k → 0 < T'.pl.psi0 k →
    T'.pl.rho k ≤ 364.8 * T'.pl.N k ^ (T'.pl.P k).β / T'.pl.psi0 k → 10 / T'.pl.psi0 k ≤
        T'.gaugeL Cn k →
    0 ≤ t - T'.pl.t k → T'.pl.sigmaFlat k * (t - T'.pl.t k) ≤ 1.2 * Real.sqrt (T'.pl.rho k) →
    0 ≤ LO → LO ≤ 4 → 0 ≤ LI → LI ≤ 12 * (T'.pl.N k ^ ((T'.pl.P k).β / 2) * T'.pl.gaugeJ Cn k) →
    (2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k +
        16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β)) *
      (t - T'.pl.t k) * (1 + LO + LI) * (T'.pl.P k).gammaStar ≤ 1 / 16
  /-- For every tower, layer `m ≥ 1` with `NStar β_m ≤ N_m` and `0 ≤ e ≤ 2 log N_m + 2.4`:
  `(gaugeL Cn m)² N_m^(-2+2β_m) e ≤ 10⁻⁵`. -/
  habsH2R : ∀ (T' : TowerData g κc Pr) (m : ℕ) (e : ℝ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
    0 ≤ e → e ≤ 2 * Real.log (T'.pl.N m) + 2.4 →
    T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * e ≤ 1e-5
  /-- For every tower and layer `m ≥ 1` with `NStar β ≤ N` for layers `m` and `m + 1`,
  `N_m² ≤ N_{m+1}`, `N_m^(-β_m/2) ≤ psi0 (m + 1) gaugeJ Cn m` and `0 ≤ e ≤ 2.4`:
  `(a_m + a_{m+1}) e ≤ 5·10⁻⁸ psi0 (m + 1)`, where `a_j = (gaugeL Cn j)² N_j^(-2+2β_j)`. -/
  habsAngR : ∀ (T' : TowerData g κc Pr) (m : ℕ) (e : ℝ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
    NStar (T'.pl.P (m + 1)).β ≤ T'.pl.N (m + 1) → T'.pl.N m ^ 2 ≤ T'.pl.N (m + 1) →
    T'.pl.N m ^ (-((T'.pl.P m).β / 2)) ≤ T'.pl.psi0 (m + 1) * T'.pl.gaugeJ Cn m → 0 ≤ e → e ≤ 2.4 →
    (T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) +
        T'.gaugeL Cn (m + 1) ^ 2 * T'.pl.N (m + 1) ^ (-2 + 2 * (T'.pl.P (m + 1)).β)) * e ≤
          5e-8 * T'.pl.psi0 (m + 1)
  /-- For every tower with `NStar β_1 ≤ N_1` and `0.0068 ≤ psi0 1`, and `0 ≤ e ≤ 2.4`:
  `(gaugeL Cn 1)² N_1^(-2+2β_1) e ≤ 5·10⁻⁸ psi0 1`. -/
  habsAng0R : ∀ (T' : TowerData g κc Pr) (e : ℝ), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
        (0.0068 : ℝ) ≤ T'.pl.psi0 1 →
    0 ≤ e → e ≤ 2.4 → T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * e ≤
        5e-8 * T'.pl.psi0 1
  /-- For every tower and layer `m ≥ 2` with `NStar β ≤ N` for layers `m - 1` and `m`,
  `N_{m-1}² ≤ N_m`, `1 ≤ σ_{m-2}`, `0 < psi0 (m - 1)`,
  `ρ_{m-1} ≤ 364.8 N_{m-1}^(β_{m-1}) / psi0 (m - 1)`, `10 / psi0 (m - 1) ≤ gaugeL Cn (m - 1)`,
  `σ_{m-1} ≤ σ_{m-2} √ρ_{m-1}` and `r₀⁻¹ ≤ log N_{m-1}`: the budget of `RInputsRing.linH2R` for
  layer `m`, with the gauge `Cn`, an elapsed time `e ≥ 0` with `e σ_{m-2} ≤ 2.4` and a stretching
  term `0 ≤ d ≤ DmuR Cn T' m _` in place of `DmuR`, is at most `2·10⁻³`, where `σ_j = sigmaFlat j`.
  -/
  habsLinR : ∀ (T' : TowerData g κc Pr) (m : ℕ) (e d : ℝ), 2 ≤ m → NStar (T'.pl.P (m - 1)).β ≤
        T'.pl.N (m - 1) →
    NStar (T'.pl.P m).β ≤ T'.pl.N m → T'.pl.N (m - 1) ^ 2 ≤ T'.pl.N m →
        1 ≤ T'.pl.sigmaFlat (m - 2) → 0 < T'.pl.psi0 (m - 1) →
    T'.pl.rho (m - 1) ≤ 364.8 * T'.pl.N (m - 1) ^ (T'.pl.P (m - 1)).β / T'.pl.psi0 (m - 1) →
    10 / T'.pl.psi0 (m - 1) ≤ T'.gaugeL Cn (m - 1) →
    T'.pl.sigmaFlat (m - 1) ≤ T'.pl.sigmaFlat (m - 2) * Real.sqrt (T'.pl.rho (m - 1)) →
    0 ≤ e → e * T'.pl.sigmaFlat (m - 2) ≤ 2.4 →
    0 ≤ d → d ≤ (2.4 / T'.pl.sigmaFlat (m - 2)) * (60 / g.r₀) *
        (T'.pl.sigmaFlat (m - 1) + T'.gaugeL Cn (m - 1)) *
      T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * T'.gaugeL Cn (m - 1) ^ 2 →
    g.r₀⁻¹ ≤ Real.log (T'.pl.N (m - 1)) →
    (e * (T'.epsJRing Cε (m - 1) * T'.pl.sigmaFlat (m - 1) +
        (max (T'.gaugeL Cn (m - 1)) 0 *
          (T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * max (T'.gaugeL Cn (m - 1)) 0) +
          T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m))) + d) *
      (2 +
        3 * (e * (1 + 6.7 * T'.pl.sigmaFlat (m - 1) + T'.gaugeL Cn m ^ 2 * T'.pl.N m ^
          (-2 + 2 * (T'.pl.P m).β)) + 1e-7)) ≤ 2e-3
  /-- For every tower with `NStar β_1 ≤ N_1` and `sigmaFlat 0 ≤ log N_1`: the budget of
  `RInputsRing.linH2R` for layer `1`, with the gauge `Cn`, an elapsed time `0 ≤ e ≤ 2 log N_1` and a
  stretching term `0 ≤ d ≤ DmuR Cn T' 1 _` in place of `DmuR`, is at most `2·10⁻³`. -/
  habsLin1R : ∀ (T' : TowerData g κc Pr) (e d : ℝ), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
    T'.pl.sigmaFlat 0 ≤ Real.log (T'.pl.N 1) →
    0 ≤ e → e ≤ 2 * Real.log (T'.pl.N 1) →
    0 ≤ d → d ≤ 50 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 *
        Real.log (T'.pl.N 1) ^ 2 →
    (e * (T'.epsJRing Cε 0 * T'.pl.sigmaFlat 0 +
        T'.gaugeL Cn 1 * (T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cn 1)) + d) *
      (2 +
        3 * (e * (1 + 6.7 * T'.pl.sigmaFlat 0 + T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^
          (-2 + 2 * (T'.pl.P 1).β)) + 1e-7)) ≤ 2e-3
  /-- For every tower with `NStar β_1 ≤ N_1`, `N_1^(-2+2β_1) gaugeL Cn 1 ≤ min (ell0 / 4) (R₀ / 2)`.
  -/
  hcoreL0R : ∀ (T' : TowerData g κc Pr), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
    T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2)
  /-- For every tower with `NStar β_1 ≤ N_1`, `N0 ≤ log N_1` and `r₀⁻¹ ≤ log N_1`:
  `8 (1 + N0² + r₀⁻²) gaugeL Cn 1 ≤ gaugeL Cε 1`. -/
  hroomR : ∀ (T' : TowerData g κc Pr), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
    T'.pl.base.N0 ≤ Real.log (T'.pl.N 1) → g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) →
    8 * (1 + T'.pl.base.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T'.gaugeL Cn 1 ≤ T'.gaugeL Cε 1
  /-- For every tower with `NStar β_1 ≤ N_1`, with `o = 2 N_1^(-2+2β_1) gaugeL (excLetter En) 1`:
  `3 o ≤ ell0 / 2` and `2 o ≤ R₀ / 2`. -/
  hL0coreR : ∀ (T' : TowerData g κc Pr), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
    3 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤ 1 / 2 * b.ell0 ∧
      2 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤ g.R₀ / 2
  /-- For every tower with `NStar β_1 ≤ N_1`, `N0 ≤ log N_1` and `r₀⁻¹ ≤ log N_1`, and
  `0 ≤ t₁ ≤ 2 log N_1`: `16 (1 + N0 + r₀⁻¹) (1 + t₁) ≤ gaugeL Cn 1`. -/
  hL0roomR : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
    T'.pl.base.N0 ≤ Real.log (T'.pl.N 1) → g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) → 0 ≤ t₁ →
        t₁ ≤ 2 * Real.log (T'.pl.N 1) →
    16 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * (1 + t₁) ≤ T'.gaugeL Cn 1
  /-- For every tower and layer `j ≥ 1` with `NStar β_j ≤ N_j`, with `w = log(N_j)⁶ N_j^(3β_j/4)`,
  `P = gaugeL Cn j` and `P_r = gaugeL Cr j`: `w C log(N_j)^C N_j^(-2+11β_j/4) ≤ 10⁻¹²` for
  `C = CshRingOf …`, `w (P_r⁴ + 4 P_r² + P + 2) N_j^(-2+2β_j) P ≤ 10⁻¹²` and
  `w N_j^(-4+4β_j) P³ ≤ 10⁻¹²`. -/
  hμthrR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
        (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          (T'.pl.P j).N ^ (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-12 ∧
      Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
        ((T'.gaugeL Cr j ^ 4 + 4 * T'.gaugeL Cr j ^ 2 + T'.gaugeL Cn j + 2) *
          (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-12 ∧
      Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
        (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-12
  /-- For every tower and layer `j ≥ 1` with `NStar β_j ≤ N_j`, with `P = gaugeL Cn j` and
  `P_r = gaugeL Cr j`:
  `log N_j · N_j^(1/4) · C log(N_j)^C · 6 N_j^(β_j/2) P_r · N_j^(-2+11β_j/4) ≤ 10⁻⁹` for
  `C = CshRingOf …`, `log N_j (4 P_r² + 2) N_j^(-2+2β_j) P ≤ 10⁻⁹` and
  `log(N_j)² N_j^(-4+4β_j) P³ ≤ 10⁻⁹`. -/
  hμthrP : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    Real.log (T'.pl.N j) * T'.pl.N j ^ (1 / 4 : ℝ) *
        (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          (6 * (T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j)) * (T'.pl.P j).N ^
            (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-9 ∧
      Real.log (T'.pl.N j) * ((4 * T'.gaugeL Cr j ^ 2 + 2) *
        (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-9 ∧
      Real.log (T'.pl.N j) ^ 2 * (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-9
  /-- For every tower and layer `j ≥ 1` with `NStar β_j ≤ N_j`, `N_j` is at least the threshold
  `NvlNthrRingOf` for `Cr β_j`. -/
  hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j
  /-- For every tower and layer `j ≥ 1` with `NStar β_j ≤ N_j`, `C log(N_j)^C ≤ N_j^(β_j/2)` for
  `C = NvlCRingOf …`. -/
  hvlCR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
        Real.log (T'.pl.N j) ^ NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
          T'.pl.N j ^ ((T'.pl.P j).β / 2)
  /-- For every tower with `NStar β_1 ≤ N_1`, `steerSiteJetsConstR η M_1 + Gbar0 + 1 ≤ gaugeL En 1`.
  -/
  hstJR : ∀ (T' : TowerData g κc Pr), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
    steerSiteJetsConstR g η (T'.pl.P 1).M + b.Gbar0 + 1 ≤ T'.gaugeL En 1

/-- Selection of the landed member: for a landing function `f` positive below `1.47` and nonpositive
at some `D₁ ∈ [1.47, D_top]`, there is a first zero `D* ∈ [1.47, D₁]` with `f > 0` on `[u₀, D*)`. -/
theorem theoremHR_select (f : ℝ → ℝ) (Dtop : ℝ) (hDtop : Dtop ≤ Tower.flatScheme.Dhi)
    (hcont : ContinuousOn (f) (Icc Tower.flatScheme.u0 Dtop))
    (D₁ : ℝ) (hD₁ : D₁ ∈ Icc (1.47 : ℝ) Dtop) (hf₁ : f D₁ ≤ 0)
    (hpos : ∀ D ∈ Ico Tower.flatScheme.u0 (1.47 : ℝ), 0 < f D) :
    ∃ cstar : Tower.ControlMember Tower.flatScheme, cstar.D ∈ Icc (1.47 : ℝ) Dtop ∧ cstar.D ≤ D₁ ∧
      f cstar.D = 0 ∧
      ∀ D, Tower.flatScheme.u0 ≤ D → D < cstar.D → 0 < f D := by
  have hu0 : Tower.flatScheme.u0 = 0.2 := Tower.flatScheme.u0_eq
  obtain ⟨Ds, hDs, hzero, hbefore⟩ := Kit.first_root_of_sign_change f 1 D₁
    (a := Tower.flatScheme.u0) (by rw [hu0]; norm_num)
    (hcont.mono (Icc_subset_Icc (by rw [hu0]; norm_num) hD₁.2))
    (fun D hD hD1 ↦ hpos D ⟨hD.le, by linarith⟩) ⟨D₁, ⟨by linarith [hD₁.1], le_rfl⟩, hf₁⟩
  have h147 : (1.47 : ℝ) ≤ Ds :=
    not_lt.1 fun hlt ↦ (hpos Ds ⟨by rw [hu0]; linarith [hDs.1], hlt⟩).ne' hzero
  refine ⟨⟨Ds, by rw [hu0]; linarith [hDs.1], hDs.2.trans (hD₁.2.trans hDtop)⟩,
    ⟨h147, hDs.2.trans hD₁.2⟩, hDs.2, hzero, fun D hD hlt ↦ ?_⟩
  rcases hD.lt_or_eq with hD | rfl
  · exact hbefore D hD hlt
  · exact hpos _ ⟨le_rfl, by rw [hu0]; norm_num⟩

end Main
end Tower
end EulerBlowup.Ring
