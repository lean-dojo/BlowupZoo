/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.StageStep.WindowKit
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.NextStage.StateNext
import CAS.CEGA

/-!
# Estimates on the free window

The free-window estimates behind `chainR_drive_window`: along a regular run the normalized wave
vector of each layer solves `xiN' = -(D)^T xiN` (`chainR_drive_window_aux_xi`), the rate of change
of the child slope before the manoeuvre start is controlled (`chainR_drive_window_aux_core`), and
over `[t k, τ]` the child coordinate grows at least like `2.0987 sigmaFlat (k - 1) (t - t k)`
(`chainR_drive_window_aux_interval`). We also define the facts `DressedManoeuvreRing` of the dressed
manoeuvre of layer `k + 1`, the hypothesis that `chainR_drive` takes after the manoeuvre start, and
`classFactsRing_of_run` gives the class facts `ClassFacts` of the planar tower along a partial run.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- The facts of the dressed manoeuvre of layer `k + 1` up to time `ts`, the hypothesis that
`chainR_drive` takes after the manoeuvre start. The steering splits as a reference angle that
follows `-StrueR k` plus a small excursion `pe` of the slow clock, the over-tilt and child
coordinate `childC` obey the window law with `childC ts ≤ 7`, the parent and child stay transverse,
`Agrad k` and `khat k` stay near their values at the start, a `C¹` dressing solves the dressed slow
system, and `childC` follows its linear law up to errors `Λf`, `ηf`. -/
@[expose]
def DressedManoeuvreRing {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : TowerData g κc Pr) (k : ℕ)
    (ts t₁ : ℝ) : Prop :=
  (∃ ψref pe : ℝ → ℝ,
    ψref (T'.pl.manStart (k + 1)) = T'.pl.ψ (T'.pl.manStart (k + 1)) ∧
    (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁,
      HasDerivWithinAt ψref (-(T'.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) t₁) t') ∧
    (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) ts, T'.pl.ψ t' = ψref t' + pe (T'.pl.slow k t')) ∧
    (∀ s ∈ Icc 0 (T'.pl.slow k ts), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.pl.psi0 (k + 1)) ∧
    (∀ s ∈ Icc 0 (T'.pl.slow k ts), DifferentiableAt ℝ pe s ∧
      |deriv pe s| ≤ 50 * T'.pl.psi0 (k + 1)) ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
      T'.pl.Omega k u ≤ 2.8 * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))))) ∧
  ((∀ s' ∈ Icc 0 (T'.pl.slow k ts),
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) →
      T'.pl.slow k ts ≤ 2.1) ∧
  (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
    (∃ s' ∈ Icc 0 (T'.pl.slow k u),
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
    T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u) ∧
  T'.pl.childC k ts ≤ 7 ∧
  (∀ s ∈ Icc (T'.pl.manStart (k + 1)) ts, 0 <
    inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s)) ∧
  (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
    |T'.pl.Agrad k u / T'.pl.Agrad k (T'.pl.manStart (k + 1)) - 1| ≤ 0.0014) ∧
  (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts, 0.991 ≤ T'.pl.khat k u ∧ T'.pl.khat k u ≤ 1.002) ∧
  (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts, T'.pl.slow k u ≤ 1 → T'.pl.childC k u ≤ 3 / 5) ∧
  (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts, -1 ≤ T'.pl.childC k u) ∧
  (∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
        (2 ≤ k → d.InRealizedSmallBox) ∧
    ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k) 0 (T'.pl.slow k ts) ∧
    (∀ s ∈ Ioc 0 (T'.pl.slow k ts), 1 + d.ε₂ s =
      Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) (T'.pl.ofSlow k s) *
        (-(inner ℝ (perp (T'.pl.xiN (k + 1) (T'.pl.ofSlow k s)))
          ((T'.nbg (k + 1) (T'.pl.ofSlow k s)).G (T'.pl.ofSlow k s))) /
          (‖T'.pl.xiN (k + 1) (T'.pl.ofSlow k s)‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
        feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k (T'.pl.ofSlow k s)) /
          (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k))) ∧
  (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts, (∃ s' ∈ Icc 0 (T'.pl.slow k u),
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
    1 ≤ (T'.pl.zOf k (T'.pl.slow k u)).Φ) ∧
  (T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0 ∧
    ∃ Λf ηf : ℝ → ℝ, ContDiffOn ℝ 1 Λf (Icc (T'.pl.manStart (k + 1)) ts) ∧
    ContDiffOn ℝ 1 ηf (Icc (T'.pl.manStart (k + 1)) ts) ∧
      (∀ u ∈ Ioo (T'.pl.manStart (k + 1)) ts, DifferentiableAt ℝ (T'.pl.childC k) u ∧
        deriv (T'.pl.childC k) u / T'.pl.varpiS k -
            (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) /
              Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) =
          Λf u * T'.pl.childC k u + ηf u) ∧
      (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
        (k = 1 → |Λf u| ≤ 3.2e-4 ∧ |ηf u| ≤ 1e-10) ∧ (2 ≤ k → |Λf u| ≤ 4e-12 ∧ |ηf u| ≤ 1e-10)))

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- Along a partial run whose tilt is zero before the manoeuvre start and at most
`1.35 psi0 (k + 1)` after it, and whose steering rate is at most 1, the class facts `ClassFacts` of
the planar tower hold up to `ts`. -/
theorem classFactsRing_of_run
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| ≤ 1.35 * T'.pl.psi0 (k + 1)))
    (hclock : ∀ t' ∈ Icc (T.pl.t k) ts, 0 ≤ T'.pl.Omega k t' ∧
      T'.pl.Omega k t' ≤ 3.0 * T'.pl.sigmaFlat k)
    (hwin : min ts (T'.pl.manStart (k + 1)) - T.pl.t k ≤ 1.09 / T.pl.sigmaFlat (k - 1))
    (hψ1 : ∀ t' ∈ Icc (T.pl.t k) ts, |deriv T'.pl.ψ t'| ≤ 1) :
    TowerEstimates.TowerData.ClassFacts T'.pl k ts := by
  obtain ⟨hagree, -, -, _, _, -, -, -, -, -, -, _, hψs, ⟨hdk, hdt1, -⟩, -⟩ := hrun
  have htks : T.pl.t k ≤ ts := hts.1
  have htst : ts ≤ t₁ := hts.2
  have htk' : T'.pl.t k = T.pl.t k := (hagree.pl.times k le_rfl).1
  have hσeq : T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) :=
    ((BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k
      hagree.pl hD.state.1.t_mono).1
      (k - 1) (by omega)).2.2.2.2.2.2.2.1
  refine ⟨?_, ⟨by rw [htk']; exact htks, helapsed⟩, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro t' ht'; rw [htk'] at ht'; exact hexc t' ht'
  · rw [htk', hσeq]; exact hwin
  · intro t' ht'; rw [htk'] at ht'; exact hclock t' ht'
  · intro t' ht'; rw [htk'] at ht'; exact hψ1 t' ht'
  · rw [htk']; exact hdk
  · rcases eq_or_lt_of_le htks with h0 | hpos
    · rw [← h0]; exact hdk
    rcases eq_or_lt_of_le htst with h1 | hlt1
    · rw [h1]; exact hdt1
    have ht0 : 0 ≤ T.pl.t k := by
      have hSR := hD.state.1
      have hm : T.pl.t 0 ≤ T.pl.t k := hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le _)
      rw [hSR.t_zero] at hm; exact hm
    have hnhds : Icc (0 : ℝ) t₁ ∈ 𝓝 ts := Icc_mem_nhds (lt_of_le_of_lt ht0 hpos) hlt1
    exact ((hψs.differentiableOn (by simp)).differentiableAt hnhds)

/-- The derivative field of the node background at time `u` does not depend on the end time of the
background, as long as `u` lies inside it. -/
theorem chainR_drive_window_aux_nbgD (Tr : TowerData g κc Pr) (m : ℕ) (τ' u : ℝ)
    (hl : Tr.pl.tIn m ≤ u) (hu : u ≤ τ') :
    (Tr.nbg m τ').D u = (Tr.nbg m u).D u := by
  change fderiv ℝ ((Tr.nbg m τ').U u) 0 = fderiv ℝ ((Tr.nbg m u).U u) 0
  unfold TowerData.nbg
  simp only [min_eq_left hu, min_self, max_eq_left hl, fderiv_sub_const]

/-- The four entries of the class matrix `Tower.classMGradient a A (Tower.unitVec ∘ v) i` on the
basis vectors, written with `a` and sums of `A i'` times products of the components of the unit
vectors; the two diagonal entries add up to zero. -/
private theorem chainR_drive_window_aux_cm_entries (a : ℝ) (A : ℕ → ℝ) (v : ℕ → R2) (i : ℕ) :
    (Tower.classMGradient a A (fun i' ↦ Tower.unitVec (v i')) i (e 1)) 1 =
        ∑ i' ∈ Finset.range i, A i' * ((Tower.unitVec (v i')) 0 * (Tower.unitVec (v i')) 1) ∧
    (Tower.classMGradient a A (fun i' ↦ Tower.unitVec (v i')) i (e 0)) 0 +
        (Tower.classMGradient a A (fun i' ↦ Tower.unitVec (v i')) i (e 1)) 1 = 0 ∧
    (Tower.classMGradient a A (fun i' ↦ Tower.unitVec (v i')) i (e 1)) 0 =
        -a - ∑ i' ∈ Finset.range i, A i' * (Tower.unitVec (v i')) 1 ^ 2 ∧
    (Tower.classMGradient a A (fun i' ↦ Tower.unitVec (v i')) i (e 0)) 0 =
        -∑ i' ∈ Finset.range i, A i' * ((Tower.unitVec (v i')) 0 * (Tower.unitVec (v i')) 1) ∧
    (Tower.classMGradient a A (fun i' ↦ Tower.unitVec (v i')) i (e 0)) 1 =
        a + ∑ i' ∈ Finset.range i, A i' * (Tower.unitVec (v i')) 0 ^ 2 := by
  have hJ0 : Tower.Jop (e 0) = (e 1 : R2) := by
    ext j; fin_cases j <;> simp [Tower.Jop, e, EuclideanSpace.inner_single_left]
  have hJ1 : Tower.Jop (e 1) = -(e 0 : R2) := by
    ext j; fin_cases j <;> simp [Tower.Jop, e, EuclideanSpace.inner_single_left]
  have hP : ∀ (w : R2) (j : Fin 2), (ContinuousLinearMap.smulRight (innerSL ℝ w) (perp w)) (e j) =
      (w j) • perp w := by
    intro w j
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    simp [e, EuclideanSpace.inner_single_right]
  have hDM : ∀ j l : Fin 2, (Tower.classMGradient a A (fun i' ↦ Tower.unitVec (v i')) i (e j)) l =
      a * (Tower.Jop (e j) : R2) l +
        ∑ i' ∈ Finset.range i, A i' *
          ((Tower.unitVec (v i')) j * (perp (Tower.unitVec (v i'))) l) := by
    intro j l
    simp only [Tower.classMGradient, add_apply, smul_apply,
      sum_apply, hP, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    simp
  have hperp0 : ∀ w : R2, (perp w) 0 = -(w 1) := fun w ↦ by simp [perp, e]
  have hperp1 : ∀ w : R2, (perp w) 1 = w 0 := fun w ↦ by simp [perp, e]
  have h00 : (Tower.Jop (e 0) : R2) 0 = 0 := by rw [hJ0]; simp [e]
  have h01 : (Tower.Jop (e 0) : R2) 1 = 1 := by rw [hJ0]; simp [e]
  have h10 : (Tower.Jop (e 1) : R2) 0 = -1 := by rw [hJ1]; simp [e]
  have h11 : (Tower.Jop (e 1) : R2) 1 = 0 := by rw [hJ1]; simp [e]
  simp only [hDM, h00, h01, h10, h11, hperp0, hperp1, mul_zero, zero_add, mul_one, mul_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_congr rfl fun i' _ ↦ by ring
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i' _ ↦ by ring
  · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i' _ ↦ by ring)
  · rw [← Finset.sum_neg_distrib]
  · exact congrArg _ (Finset.sum_congr rfl fun i' _ ↦ by ring)

/-- If the older layers satisfy their site jet bounds, the layer gradient `Dlt i t` is within
`∑_{i' < i} eps i' sigmaFlat i'` of the class matrix built from the steering rate and the conjugated
shears. -/
theorem chainR_drive_window_aux_site (Tr : TowerData g κc Pr) (eps : ℕ → ℝ) (i : ℕ)
    (t : ℝ) (h : ∀ i' < i, SiteJetBoundsRing Tr eps i' t) :
    ‖Tr.pl.Dlt i t - Tower.classMGradient (deriv Tr.pl.ψ t) (fun i' ↦
      Tr.conjFactor i' t * Tr.pl.Omega i' t)
        (fun i' ↦ Tower.unitVec (Tr.pl.xi i' t)) i‖ ≤ ∑ i' ∈ Finset.range i,
          eps i' * Tr.pl.sigmaFlat i' := by
  have hmem : ∀ i' ∈ Finset.range i, i' < i := fun i' hi' ↦ Finset.mem_range.mp hi'
  have hfSt : fderiv ℝ (Tr.pl.uSt t) 0 = (deriv Tr.pl.ψ t) • Tower.Jop :=
    TowerEstimates.TowerData.steering_site_gradient Tr.pl t
  have hdSt : DifferentiableAt ℝ (Tr.pl.uSt t) 0 := by
    have hev : Tr.pl.uSt t =ᶠ[nhds 0] ⇑((deriv Tr.pl.ψ t) • Tower.Jop) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
      rw [smul_apply, Tower.TowerData.uSt,
        TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
    exact ((deriv Tr.pl.ψ t) • Tower.Jop).differentiableAt.congr_of_eventuallyEq hev
  have hdu : ∀ i' ∈ Finset.range i, DifferentiableAt ℝ (Tr.pl.uL i' t) 0 :=
    fun i' hi' ↦ (h i' (hmem i' hi')).diffu
  have hU : (Tr.pl.bg i t).U t = fun x ↦ Tr.pl.uSt t x + ∑ i' ∈ Finset.range i,
      Tr.pl.uL i' t x := by
    funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
  have hD : Tr.pl.Dlt i t = fderiv ℝ (Tr.pl.uSt t) 0 + ∑ i' ∈ Finset.range i,
      fderiv ℝ (Tr.pl.uL i' t) 0 := by
    rw [Tower.TowerData.Dlt, Layer.Background.D, hU,
        fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu), fderiv_fun_sum hdu]
  rw [hD, hfSt, Tower.classMGradient, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' hi' ↦ ?_)
  have := (h i' (hmem i' hi')).vel
  simpa [Tower.unitVec, one_div] using this

/-- Arithmetic step of the free window: for `A ∈ [2.1198 σ, 2.641 σ]`, `br ∈ [0.9937, 1.00624]` and
`|R| ≤ 9.9·10⁻⁵ σ`, the rate `A br + R` lies in `[2.0987 σ, 2.6664 σ]` and is at least `0.99 A`. -/
theorem chainR_drive_window_aux_arith (σ A br R : ℝ) (hA1 : 2.1198 * σ ≤ A)
    (hA2 : A ≤ 2.641 * σ)
    (hbr1 : 0.9937 ≤ br) (hbr2 : br ≤ 1.00624) (hR : |R| ≤ 9.9e-5 * σ) :
    2.0987 * σ ≤ A * br + R ∧ A * br + R ≤ 2.6664 * σ ∧ 0.99 * A ≤ A * br + R := by
  have hσ : 0 ≤ σ := by linarith
  obtain ⟨hR1, hR2⟩ := abs_le.1 hR
  have hA0 : 0 ≤ A := le_trans (by positivity) hA1
  have p1 : 0 ≤ (A - 2.1198 * σ) * br := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ σ * (br - 0.9937) := mul_nonneg hσ (by linarith)
  have p3 : 0 ≤ (2.641 * σ - A) * br := mul_nonneg (by linarith) (by linarith)
  have p4 : 0 ≤ σ * (1.00624 - br) := mul_nonneg hσ (by linarith)
  have p5 : 0 ≤ A * (br - 0.9937) := mul_nonneg hA0 (by linarith)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [p1, p2, p3, p4, p5]

/-- Positivity step of the free window: `A ≥ 2.1198 σ`, `br ≥ 0.98` and `|R| ≤ 1.8·10⁻⁴ σ` give
`A br + R ≥ 0`. -/
theorem chainR_drive_window_aux_arith2 (σ A br R : ℝ) (hσ : 0 ≤ σ) (hA1 : 2.1198 * σ ≤ A)
    (hbr1 : 0.98 ≤ br) (hR : |R| ≤ 1.8e-4 * σ) : 0 ≤ A * br + R := by
  obtain ⟨hR1, -⟩ := abs_le.1 hR
  have hA0 : 0 ≤ A := le_trans (by positivity) hA1
  have p5 : 0 ≤ A * (br - 0.98) := mul_nonneg hA0 (by linarith)
  nlinarith [p5]

/-- Along a regular run the normalized wave vector of a layer `1 ≤ j ≤ k + 1` solves
`xiN' = -(D)^T xiN` with `D` the derivative field of its node background. -/
theorem chainR_drive_window_aux_xi (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) (hlt : T'.pl.tIn j < t₁) :
    ∀ u ∈ Icc (T'.pl.tIn j) t₁, HasDerivWithinAt (T'.pl.xiN j)
      (-(ContinuousLinearMap.adjoint ((T'.nbg j t₁).D u) (T'.pl.xiN j u)))
        (Icc (T'.pl.tIn j) t₁) u := by
  obtain ⟨hwf, -⟩ := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁
      hrun hreg j hj1 hjk hlt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := hrun
  obtain ⟨R, hKR, -⟩ := hreal j hj1 hjk
  have hM : 1 ≤ (T'.pl.P j).M := by
    unfold Layer.LayerParams.M
    exact Nat.one_le_ceil_iff.2 (by have := (T'.pl.P j).β_pos; positivity)
  have h := Layer.hasDerivWithinAt_xiN (T'.nbg j t₁) hwf _ hM R.Xt R.phase
  intro u hu
  have h' := h u hu
  have heq : ∀ s ∈ Icc (T'.pl.tIn j) t₁, T'.pl.xiN j s = Layer.xiN R.Xt s :=
    fun s hs ↦ hKR.xiN_eq s hs
  rw [heq u hu]
  exact h'.congr_of_mem heq hu

set_option maxHeartbeats 400000 in
-- 220745 heartbeats: 20 `omega`, 6 `nlinarith`, 3 `field_simp`; 147-line proof, 17-line statement
/-- The constants of the free window: `κc > 0`, `k ≥ 1`, the stage times of the run agree with the
tower, the manoeuvre starts after `t k`, the old layers have the same positive amplitudes and wave
vectors before `t k`, the lower rates sum to at most `1.1·10⁻⁵ sigmaFlat (k - 1)`, and the jet
errors of the old layers are at most `2.7·10⁻⁸`. -/
theorem chainR_drive_window_aux_consts (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁) :
    0 < κc ∧ 1 ≤ k ∧ T'.pl.t k = T.pl.t k ∧ T.pl.t k < T'.pl.manStart (k + 1) ∧
    T.pl.t k ≤ ts ∧ ts ≤ t₁ ∧
    T'.pl.tIn (k + 1) = T.pl.t k ∧ T'.pl.tIn k = T.pl.t (k - 1) ∧ T.pl.t (k - 1) < T.pl.t k ∧
    (∀ i ≤ k, 0 < T'.pl.Aflat i ∧ T'.pl.Aflat i = T.pl.Aflat i ∧ T'.pl.t i = T.pl.t i ∧
      T'.pl.sigmaFlat i = T.pl.sigmaFlat i ∧
      ∀ t' ≤ T.pl.t k, T'.pl.xiN i t' = T.pl.xiN i t') ∧
    (∑ i ∈ Finset.range (k - 1), T'.pl.sigmaFlat i ≤ 1.1e-5 * T'.pl.sigmaFlat (k - 1)) ∧
    T'.epsJRing Cε k * T'.pl.sigmaFlat k ≤ 1e-5 * T'.pl.sigmaFlat (k - 1) ∧
    0 < T'.pl.psi0 (k + 1) ∧ 0 < T'.pl.sigmaFlat (k - 1) ∧
    (∀ i < k, 0 ≤ T'.epsJRing Cε i ∧ T'.epsJRing Cε i ≤ 2.7e-8) ∧ T.pl.Aflat 0 = T.pl.base.A0 := by
  have hk := hD.hk
  have hSR := hD.state.1
  have hκ := hD.kpos
  obtain ⟨hag, -, hsteer, -, ht0D, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hrun
  have hagree := Tower.WindowKit.child_sweep_band_aux_agree T.pl T'.pl k hag.pl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hagree k le_rfl).2.2.2.2.2
  have htkm1 : T.pl.t (k - 1) < T.pl.t k :=
    hSR.t_mono (show k - 1 ∈ {i : ℕ | i ≤ k} by change k - 1 ≤ k; omega) (show k ∈
      {i : ℕ | i ≤ k} by
      change k ≤ k; exact le_rfl) (by omega)
  have htInk : T'.pl.tIn k = T.pl.t (k - 1) := by
    change T'.pl.t (k - 1) = _; exact (hagree (k - 1) (by omega)).2.2.2.2.2
  have htInk1 : T'.pl.tIn (k + 1) = T.pl.t k := by cas
  have hAflat_pos : ∀ i ≤ k, 0 < T'.pl.Aflat i := by
    intro i hi; rw [(hagree i hi).2.2.1]; exact hSR.Aflat_pos i hi
  have hfr : 0 < T.pl.frakA k := by
    unfold Tower.TowerData.frakA; exact mul_pos hκ (hSR.Aflat_pos k le_rfl)
  have hρ : 0 < T.pl.rho k := by
    unfold Tower.TowerData.rho; exact div_pos (hSR.Aflat_pos k le_rfl)
        (hSR.Aflat_pos (k - 1) (by omega))
  have hψ0 : 0 < T'.pl.psi0 (k + 1) :=
    (Tower.steerSched_pos T.pl k hfr hρ (T'.pl.P (k + 1)) hsteer).2
  have hσpos : 0 < T'.pl.sigmaFlat (k - 1) :=
    Real.sqrt_pos.2 (mul_pos hκ (hAflat_pos (k - 1) (by omega)))
  have hsqσ : ∀ i, T'.pl.sigmaFlat i = Real.sqrt κc * Real.sqrt (T'.pl.Aflat i) :=
    fun i ↦ Real.sqrt_mul hκ.le _
  have hladder := Tower.WindowKit.geometric_ladder_sums (fun i ↦ T'.pl.Aflat i) k hk
      (fun i hi ↦ hAflat_pos i hi)
    (fun i h1 h2 ↦ by
      have hρ' := hSR.S7_rho i h1 h2
      change (1e10 : ℝ) * T'.pl.Aflat (i - 1) ≤ T'.pl.Aflat i
      rw [(hagree i h2).2.2.1, (hagree (i - 1) (by omega)).2.2.1]
      unfold Tower.TowerData.rho at hρ'
      rw [le_div_iff₀ (hSR.Aflat_pos (i - 1) (by omega))] at hρ'
      exact hρ')
  have hsumσ : ∑ i ∈ Finset.range (k - 1), T'.pl.sigmaFlat i ≤
      1.1e-5 * T'.pl.sigmaFlat (k - 1) := by
    have h := mul_le_mul_of_nonneg_left hladder.2 (Real.sqrt_nonneg κc)
    rw [Finset.mul_sum] at h
    simp_rw [hsqσ]
    calc ∑ i ∈ Finset.range (k - 1), Real.sqrt κc * Real.sqrt (T'.pl.Aflat i)
        ≤ Real.sqrt κc * (1.1e-5 * Real.sqrt (T'.pl.Aflat (k - 1))) := h
      _ = 1.1e-5 * (Real.sqrt κc * Real.sqrt (T'.pl.Aflat (k - 1))) := by ring
  have hepsJ : ∀ i, 1 ≤ i → i ≤ k → T'.epsJRing Cε i = T.pl.epsJ Cε i := by
    intro i hi1 hi
    rw [K0i_epsJRing_succ T' Cε i hi1]
    unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ Tower.TowerData.N
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), (hag.pl.params i hi).1]
  have heps0 : T'.epsJRing Cε 0 = T.epsJRing Cε 0 := by
    unfold TowerData.epsJRing TowerData.gaugeL TowerData.betaL
    rw [ite_eq_left rfl, ite_eq_left rfl, (hagree 1 hk).2.1, (hag.pl.params 1 hk).1]
  obtain ⟨hab1, hab2⟩ := hD.abs10
  have hAflat0 : T.pl.Aflat 0 = T.pl.base.A0 := by
    have hA0 := T.pl.base.A0_ge
    have hN0 := T.pl.base.N0_pos
    have hf : ‖frameE2 (T.pl.ψ (T.pl.t 0))‖ = 1 := by
      have h5 := (Tower.WindowKit.child_sweep_band_aux_frame (frameE2 (T.pl.ψ (T.pl.t 0)))).2.2.2.2
      have h2 : ‖frameE2 (T.pl.ψ (T.pl.t 0))‖ ^ 2 = 1 := by
        rw [h5]; simp [frameE2, e]
      nlinarith [norm_nonneg (frameE2 (T.pl.ψ (T.pl.t 0)))]
    have hT : T.pl.Theta 0 (T.pl.t 0) = -(T.pl.base.A0 / T.pl.base.N0) := by rfl
    have hx : T.pl.xi 0 (T.pl.t 0) = T.pl.base.N0 • frameE2 (T.pl.ψ (T.pl.t 0)) := by rfl
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad
    rw [hT, hx, norm_smul, hf, mul_one, Real.norm_eq_abs, abs_of_pos hN0, abs_neg, abs_div,
        abs_of_pos (by linarith),
      abs_of_pos hN0]
    field_simp
  have hεold : ∀ i < k, 0 ≤ T'.epsJRing Cε i ∧ T'.epsJRing Cε i ≤ 2.7e-8 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [heps0]
      obtain ⟨h1, h2, -⟩ := hD.eps0
      exact ⟨h1, h2.trans (by norm_num)⟩
    · rw [hepsJ i hpos hi.le]
      refine ⟨(hab1 i (by omega)).1, (hab2 i (by omega)).trans ?_⟩
      have h2 : (2 : ℝ) ^ (-((i : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      nlinarith
  have hεk : T'.epsJRing Cε k * T'.pl.sigmaFlat k ≤ 1e-5 * T'.pl.sigmaFlat (k - 1) := by
    obtain ⟨hε0, hε⟩ := hab1 k le_rfl
    rw [hepsJ k hk le_rfl]
    have hρ10 : (1e10 : ℝ) ≤ T.pl.rho k := hSR.S7_rho k hk le_rfl
    have hσk : T'.pl.sigmaFlat k = T'.pl.sigmaFlat (k - 1) * Real.sqrt (T.pl.rho k) := by
      rw [hsqσ, hsqσ, mul_assoc, ← Real.sqrt_mul (hAflat_pos (k - 1) (by omega)).le]
      congr 2
      rw [(hagree k le_rfl).2.2.1, (hagree (k - 1) (by omega)).2.2.1]
      unfold Tower.TowerData.rho
      field_simp [(hSR.Aflat_pos (k - 1) (by omega)).ne']
    have hε' : T.pl.epsJ Cε k ≤ 2.7e-4 * T.pl.psi0Sched (k + 1) ^ 2 := by
      refine hε.trans ?_
      have he : Real.exp (-0.05) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have he0 : 0 < Real.exp (-0.05) := Real.exp_pos _
      have : (Real.exp (-0.05) * T.pl.psi0Sched (k + 1)) ^ 2 ≤ T.pl.psi0Sched (k + 1) ^ 2 := by
        rw [mul_pow]; nlinarith [pow_le_one₀ he0.le he (n := 2), sq_nonneg (T.pl.psi0Sched (k + 1))]
      nlinarith
    have hψeq : T.pl.psi0Sched (k + 1) = T.pl.steerSched (k + 1) * T.pl.frakA (k + 1 - 1) ^
        (-(1 / 3 : ℝ)) := rfl
    rw [Nat.add_sub_cancel] at hψeq
    have hκA0 : (1e5 : ℝ) ≤ κc * T.pl.Aflat 0 := by rw [hAflat0]; exact hSR.S7_base
    have hbudget : T.pl.epsJ Cε k * Real.sqrt (T.pl.rho k) ≤ 1e-5 := by
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · have hk1' : k = 1 := by omega
        have hsteer' : T.pl.steerSched (k + 1) = 0.45 / Real.sqrt 2 := by
          unfold Tower.TowerData.steerSched Tower.Schedule.steerR; rw [ite_eq_left (by omega)]
        rw [hsteer'] at hψeq
        have hρ1 := hSR.S7_rho1
        have hA1 : Real.exp (-1e-6) * 1e5 * T.pl.rho k ≤ T.pl.frakA k := by
          have hfr' : T.pl.frakA k = κc * T.pl.Aflat 0 * T.pl.rho k := by
            unfold Tower.TowerData.frakA Tower.TowerData.rho; rw [hk1']
            field_simp [(hSR.Aflat_pos 0 (by omega)).ne']
          rw [hfr']
          have h1 := Real.exp_pos (-1e-6)
          have h2 : Real.exp (-1e-6) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_left hκA0 (mul_nonneg h1.le hρ.le),
            mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1e5 * T.pl.rho k)]
        have hρbig : (2.8e23 : ℝ) ≤ T.pl.rho k := by
          rw [hk1']
          refine le_trans ?_ hρ1
          have h5 : (1 : ℝ) ≤ κc * T.pl.base.A0 / 1e5 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1e5), one_mul]
            simpa only [hAflat0] using hκA0
          nlinarith [one_le_pow₀ (n := 2) h5]
        exact (Tower.WindowKit.window_jet_budget (T.pl.epsJ Cε k)
            (T.pl.psi0Sched (k + 1)) (T.pl.rho k)
            (T.pl.frakA k) (T.pl.frakA k)
          hε' (Or.inr ⟨hA1, hρbig, hψeq⟩)).1
      · have hsteer' : T.pl.steerSched (k + 1) = 55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.rho k ^
            (-(1 / 2 : ℝ)) := by
          unfold Tower.TowerData.steerSched Tower.Schedule.steerR;
              rw [ite_eq_right (by omega)]; simp
        rw [hsteer'] at hψeq
        have hAm : Real.exp (-1e-6) * T.pl.frakA k ≤ T.pl.frakA k := by cas
        exact (Tower.WindowKit.window_jet_budget (T.pl.epsJ Cε k)
            (T.pl.psi0Sched (k + 1)) (T.pl.rho k)
            (T.pl.frakA k) (T.pl.frakA k)
          hε' (Or.inl ⟨hfr, hAm, hρ10, by rw [hψeq]⟩)).1
    rw [hσk]
    calc T.pl.epsJ Cε k * (T'.pl.sigmaFlat (k - 1) * Real.sqrt (T.pl.rho k))
        = (T.pl.epsJ Cε k * Real.sqrt (T.pl.rho k)) * T'.pl.sigmaFlat (k - 1) := by ring
      _ ≤ 1e-5 * T'.pl.sigmaFlat (k - 1) := mul_le_mul_of_nonneg_right hbudget hσpos.le
  exact ⟨hκ, hk, htk, ht0D, hts.1, hts.2, htInk1, htInk, htkm1,
    fun i hi ↦ ⟨hAflat_pos i hi, (hagree i hi).2.2.1, (hagree i hi).2.2.2.2.2,
      (hagree i hi).2.2.2.1,
      fun t' ht' ↦ ((hagree i hi).1 t' ht').1⟩,
    hsumσ, hεk, hψ0, hσpos, hεold, hAflat0⟩

/-- Facts at a time of the free window where the tilt of layer `k` is zero: `xiN k` is vertical with
positive height, the parent rate `Omega (k - 1)` lies in `[2.1199, 2.64] sigmaFlat (k - 1)`, the
tilt of the parent is in `[0, 0.00312]`, the child coordinate `childZ k` starts at `-1` and stays
below 1, and it equals the slope of `xiN (k + 1)` when that has positive first component. -/
theorem chainR_drive_window_aux_facts (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (t : ℝ) (ht : t ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))))
    (hSCt : Tower.StageCond T.pl T'.pl k t) (hτ0 : T'.pl.tauTilt k t = 0) :
    T'.pl.xiN k t = (T'.pl.xiN k t 1) • e 1 ∧ 0 < T'.pl.xiN k t 1 ∧
    (|T'.pl.Omega (k - 1) t| ≤ 2.64 * T'.pl.sigmaFlat (k - 1) ∧ 2.1199 * T'.pl.sigmaFlat (k - 1) ≤
      T'.pl.Omega (k - 1) t) ∧
    (∀ i, i + 2 ≤ k → |T'.pl.Omega i t| ≤ 2.64 * T'.pl.sigmaFlat i) ∧
    ((0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01) → 0 ≤ T'.pl.tauTilt (k - 1) t ∧
      T'.pl.tauTilt (k - 1) t ≤ 0.00312) ∧
    ((Tower.unitVec (T'.pl.xi (k - 1) t)) 1 = Real.cos (T'.pl.tauTilt (k - 1) t) ∧
      (Tower.unitVec (T'.pl.xi (k - 1) t)) 0 = -Real.sin (T'.pl.tauTilt (k - 1) t)) ∧
    (t < T'.pl.manStart (k + 1) → T'.pl.childZ k t < 1) ∧ T'.pl.childZ k (T.pl.t k) = -1 ∧
    (0 < T'.pl.xiN (k + 1) t 0 →
      T'.pl.childZ k t = T'.pl.xiN (k + 1) t 1 / T'.pl.xiN (k + 1) t 0) := by
  obtain ⟨hκ, hk, htk, _, _, htst, _, _, _, hlay, -, -, hψ0, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hSR := hD.state.1
  obtain ⟨-, -, -, -, -, -, -, -, hslope_in, hslope_first, -, -, -, -, -, -, -, -, -, -⟩ := hrun
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have htts : t ≤ ts := le_trans ht.2 (min_le_left _ _)
  have hmono : ∀ i j, i ≤ j → j ≤ k → T'.pl.t i ≤ T'.pl.t j := by
    intro i j hij hjk
    rw [(hlay i (hij.trans hjk)).2.2.1, (hlay j hjk).2.2.1]
    exact hSR.t_mono.monotoneOn (show i ∈ {l : ℕ | l ≤ k} from show i ≤ k from hij.trans hjk)
      (show j ∈ {l : ℕ | l ≤ k} from show j ≤ k from hjk) hij
  have hAk := (hSCt.2.2.2.2.1 t ⟨ht.1, le_rfl⟩).1
  have hxi_ne : T'.pl.xiN k t ≠ 0 := by
    intro hzero
    have h2 : T'.pl.Agrad k t = 0 := by
      unfold Tower.TowerData.Agrad Tower.TowerData.xi; rw [hzero, smul_zero, norm_zero, mul_zero]
    rw [h2, zero_div] at hAk
    linarith [Real.exp_pos (-(1e-6 : ℝ))]
  obtain ⟨hx0, hy⟩ := Tower.WindowKit.child_sweep_band_aux_vertical (T'.pl.xiN k t) hxi_ne hτ0
  have hvert : T'.pl.xiN k t = (T'.pl.xiN k t 1) • e 1 := by ext i; fin_cases i <;> simp [e, hx0]
  have hWB : T'.pl.WindowsBcore (k - 1) (T'.pl.tIn (k - 1)) t := hSCt.2.1 (k - 1) (by omega)
  have htIn_le : T'.pl.tIn (k - 1) ≤ T'.pl.t k := by
    change T'.pl.t (k - 1 - 1) ≤ T'.pl.t k; exact hmono _ _ (by omega) le_rfl
  have htk_le : T'.pl.t k ≤ t := by rw [htk]; exact ht.1
  have hclock : T'.pl.clock (k - 1) t ∈ Icc (2.12 : ℝ) 2.467 :=
    hWB.clock t ⟨htIn_le.trans htk_le, le_rfl⟩ (by rw [hk1]; exact htk_le)
  have hgradk : Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad (k - 1) (T'.pl.t (k - 1 + 1)) /
      T'.pl.Aflat (k - 1) ∧
      T'.pl.Agrad (k - 1) (T'.pl.t (k - 1 + 1)) / T'.pl.Aflat (k - 1) ≤ Real.exp 0.123 := by
    rw [hk1]
    exact hWB.grad (T'.pl.t k) ⟨htIn_le, htk_le⟩ (hmono _ _ (by omega) le_rfl)
  have hΩlever := Tower.WindowKit.child_sweep_band_aux_Omega T'.pl hκ (k - 1) t
      (hlay (k - 1) (by omega)).1 hclock hgradk
  have hΩold : ∀ i, i + 2 ≤ k → |T'.pl.Omega i t| ≤ 2.64 * T'.pl.sigmaFlat i := by
    intro i hi
    have hW := (hSCt.1 i hi).toWindowsBcore
    have hti1 : T'.pl.t (i + 1) ≤ t := (hmono _ _ (by omega) le_rfl).trans htk_le
    have htIni : T'.pl.tIn i ≤ T'.pl.t (i + 1) := by
      change T'.pl.t (i - 1) ≤ _; exact hmono _ _ (by omega) (by omega)
    exact (Tower.WindowKit.child_sweep_band_aux_Omega T'.pl hκ i t (hlay i (by omega)).1
      (hW.clock t ⟨htIni.trans hti1, le_rfl⟩ hti1)
      (hW.grad (T'.pl.t (i + 1)) ⟨htIni, hti1⟩ (hmono _ _ (by omega) (by omega)))).1
  have hδ : T'.pl.delta (k - 1) t = T'.pl.tauTilt (k - 1) t := by
    have := Tower.WindowKit.child_sweep_band_aux_delta T'.pl (k - 1) t _ hy
        (by rw [hk1]; exact hvert)
    exact this
  have hτ : (0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01) → 0 ≤ T'.pl.tauTilt (k - 1) t ∧
      T'.pl.tauTilt (k - 1) t ≤ 0.00312 := by
    intro hψk
    have ha := hWB.angle t ⟨htIn_le.trans htk_le, le_rfl⟩ (by rw [hk1]; exact htk_le)
    rw [hk1, hδ] at ha
    obtain ⟨h1, h2⟩ := ha
    constructor
    · nlinarith [hψk.1]
    · nlinarith [hψk.1, hψk.2]
  have hxik_ne : T'.pl.xi (k - 1) t ≠ 0 := by
    intro hzero
    have h1 :=
      (hWB.grad t ⟨htIn_le.trans htk_le, le_rfl⟩ ((hmono _ _ (by omega) le_rfl).trans htk_le)).1
    have h2 : T'.pl.Agrad (k - 1) t = 0 := by
      unfold Tower.TowerData.Agrad; rw [hzero, norm_zero, mul_zero]
    rw [h2, zero_div] at h1
    linarith [Real.exp_pos (-(1e-6 : ℝ))]
  have hunit : ‖Tower.unitVec (T'.pl.xi (k - 1) t)‖ = 1 := by
    unfold Tower.unitVec; rw [norm_smul, one_div, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hxik_ne)]
  have htrig := Tower.WindowKit.child_sweep_band_aux_trig (Tower.unitVec (T'.pl.xi (k - 1) t)) hunit
  have harg :
      Complex.arg
      ((⟨(Tower.unitVec (T'.pl.xi (k - 1) t)) 0, (Tower.unitVec (T'.pl.xi (k - 1) t)) 1⟩ : ℂ) *
      (starRingEnd ℂ) Complex.I) = T'.pl.tauTilt (k - 1) t := by
    have hN : 0 < T'.pl.N (k - 1) := by
      unfold Tower.TowerData.N
      split_ifs with h0
      · exact T'.pl.base.N0_pos
      · exact Real.exp_pos _
    have hc : 0 < T'.pl.N (k - 1) / ‖T'.pl.xi (k - 1) t‖ := div_pos hN (norm_pos_iff.2 hxik_ne)
    have hv : Tower.unitVec (T'.pl.xi (k - 1) t) = (T'.pl.N (k - 1) / ‖T'.pl.xi (k - 1) t‖) •
        T'.pl.xiN (k - 1) t := by
      unfold Tower.unitVec Tower.TowerData.xi; rw [smul_smul]; congr 1; field_simp
    unfold Tower.TowerData.tauTilt Tower.TowerData.zc
    rw [hv]
    have hce : (⟨((T'.pl.N (k - 1) / ‖T'.pl.xi (k - 1) t‖) • T'.pl.xiN (k - 1) t) 0,
        ((T'.pl.N (k - 1) / ‖T'.pl.xi (k - 1) t‖) • T'.pl.xiN (k - 1) t) 1⟩ : ℂ) =
        ((T'.pl.N (k - 1) / ‖T'.pl.xi (k - 1) t‖ : ℝ) : ℂ) *
          (⟨T'.pl.xiN (k - 1) t 0, T'.pl.xiN (k - 1) t 1⟩ : ℂ) := by
      apply Complex.ext <;> simp
    rw [hce, mul_assoc]
    exact Complex.arg_ofReal_mul hc _
  rw [harg] at htrig
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hz1 : t < T'.pl.manStart (k + 1) → T'.pl.childZ k t < 1 := by
    intro hlt
    have h := hslope_first hk t ⟨ht.1, htts.trans htst⟩ hlt
    rw [hX, one_mul] at h
    unfold Tower.TowerData.childZ
    rwa [div_lt_one hψ0]
  have hz0 : T'.pl.childZ k (T.pl.t k) = -1 := by
    have h := hslope_in
    rw [hX, one_mul] at h
    unfold Tower.TowerData.childZ; rw [h, neg_div, div_self hψ0.ne']
  have hz : 0 < T'.pl.xiN (k + 1) t 0 →
      T'.pl.childZ k t = T'.pl.xiN (k + 1) t 1 / T'.pl.xiN (k + 1) t 0 := fun _ ↦
    Tower.child_sweep_band_aux_childZ T'.pl k t _ hy hvert hψ0.ne'
  exact ⟨hvert, hy, hΩlever, hΩold, hτ, htrig, hz1, hz0, hz⟩

/-- At the start of the stage, if `xiN k` is vertical with positive height, the first component of
the child wave vector `xiN (k + 1)` is 1. -/
theorem chainR_drive_window_aux_entry (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hvert0 : T'.pl.xiN k (T.pl.t k) = (T'.pl.xiN k (T.pl.t k) 1) • e 1)
    (hy0 : 0 < T'.pl.xiN k (T.pl.t k) 1) :
    T'.pl.xiN (k + 1) (T.pl.t k) 0 = 1 := by
  obtain ⟨_, hk, _, _, htks, htst, htInk1, -, -, -, -, -, -, -, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := hrun
  obtain ⟨R, hKR, -⟩ := hreal (k + 1) (by omega) le_rfl
  have hM : 1 ≤ (T'.pl.P (k + 1)).M := by
    unfold Layer.LayerParams.M
    exact Nat.one_le_ceil_iff.2 (by have := (T'.pl.P (k + 1)).β_pos; positivity)
  have hx : T'.pl.xiN (k + 1) (T.pl.t k) = Layer.xiN R.Xt (T.pl.t k) :=
    hKR.xiN_eq (T.pl.t k) ⟨by rw [htInk1], htks.trans htst⟩
  have hinit := xiN_tIn_eq_seedDir (T'.nbg (k + 1) t₁).toBackground (T'.pl.P (k + 1)).M
      hM R.Xt R.phase
  have htIn' : (T'.nbg (k + 1) t₁).toBackground.tIn = T.pl.t k := by rw [← htInk1]; rfl
  rw [htIn'] at hinit
  rw [hx, hinit]
  have hframe : T'.pl.frameAt (k + 1) = 0 := by
    unfold Tower.TowerData.frameAt
    rw [ite_eq_right (by omega), show k + 1 - 1 = k from rfl, htInk1]
    have hxk : T'.pl.xiN k (T.pl.t k) = (pd 0 (T'.pl.X k (T.pl.t k)) 0) • e 0 +
        (pd 1 (T'.pl.X k (T.pl.t k)) 0) • e 1 := by
      unfold Tower.TowerData.xiN; rw [ite_eq_right (by omega)]
    have h0 : pd 0 (T'.pl.X k (T.pl.t k)) 0 = 0 := by
      have := congrArg (fun v : R2 ↦ v 0) hxk; simp [e] at this
      have h2 := congrArg (fun v : R2 ↦ v 0) hvert0; simp [e] at h2
      linarith
    have h1 : pd 1 (T'.pl.X k (T.pl.t k)) 0 = T'.pl.xiN k (T.pl.t k) 1 := by
      have := congrArg (fun v : R2 ↦ v 1) hxk; simp [e] at this; linarith
    rw [h0, h1]
    have : (⟨0, T'.pl.xiN k (T.pl.t k) 1⟩ : ℂ) =
        ((T'.pl.xiN k (T.pl.t k) 1 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [this, Complex.arg_ofReal_mul hy0 _, Complex.arg_I]; ring
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  change (Layer.Background.seedDir (T'.nbg (k + 1) t₁).toBackground) 0 = 1
  unfold Layer.Background.seedDir Layer.Background.e1' Layer.Background.e2'
  change (frameE1 (T'.pl.frameAt (k + 1)) - Tower.TowerData.entryXOf (k + 1) •
      frameE2 (T'.pl.frameAt (k + 1))) 0 = 1
  rw [hframe, hX]; simp [frameE1, frameE2, e]

set_option maxHeartbeats 800000 in
-- 282279 heartbeats: 10 `linarith`, 6 `omega`, 5 `norm_num`; 215-line proof, 36-line statement
/-- The core estimate of the free window at a time `t` before the manoeuvre start: the rate of
change of the child slope splits as `A br + R` with `A = conjFactor (k - 1) · Omega (k - 1)` in
`[2.1198, 2.641] sigmaFlat (k - 1)`, `br` close to 1 and `R` small in terms of `|childZ| ≤ Z`, and
the derivative fields of the two node backgrounds are within `4·10⁻⁸` and `1.002·10⁻⁵` times
`sigmaFlat (k - 1)` of the class matrix and of each other. -/
theorem chainR_drive_window_aux_core (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hψk : 0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01)
    (δE : ℝ) (hδE : 0 ≤ δE ∧ δE ≤ 1e-8 * T.pl.sigmaFlat (k - 1))
    (hEsep : ∀ u ∈ Ioo (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δE)
    (hEk : ∀ u ∈ Ioo (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δE)
    (hSC : ∀ u ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k u)
    (hSJ : ∀ u ∈ Ico (T.pl.t k) ts, StageJets Cε T' k u)
    (hτk0 : ∀ u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0)
    (hΩk0 : ∀ u ∈ Ico (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (t : ℝ) (ht : t ∈ Ioo (T.pl.t k) (min ts (T'.pl.manStart (k + 1))))
    (hξ0 : 0 < T'.pl.xiN (k + 1) t 0)
    (Z : ℝ) (hZ1 : 1 ≤ Z) (hzZ : |T'.pl.childZ k t| ≤ Z) :
    ∃ A br R : ℝ,
      ((-(ContinuousLinearMap.adjoint ((T'.nbg (k + 1) t).D t) (T'.pl.xiN (k + 1) t))) 1 *
        T'.pl.xiN (k + 1) t 0 -
        T'.pl.xiN (k + 1) t 1 *
          (-(ContinuousLinearMap.adjoint ((T'.nbg (k + 1) t).D t) (T'.pl.xiN (k + 1) t))) 0) /
        (T'.pl.xiN (k + 1) t 0) ^ 2 = A * br + R ∧
      1 - 2 * (0.00312 : ℝ) ^ 2 - 2 * 0.00312 * Z ≤ br ∧ br ≤ 1 + 2 * 0.00312 ∧
      |R| ≤ ((1 + Z) * 2.91e-5 + (2 + 2 * Z) * 4e-8 + (1 + Z) ^ 2 * 1.002e-5) *
          T'.pl.sigmaFlat (k - 1) ∧
      2.1198 * T'.pl.sigmaFlat (k - 1) ≤ A ∧ A ≤ 2.641 * T'.pl.sigmaFlat (k - 1) ∧
          0 ≤ T'.pl.sigmaFlat (k - 1) ∧
      A = T'.conjFactor (k - 1) t * T'.pl.Omega (k - 1) t ∧
      (((T'.nbg k t).D t) (e 0)) 1 = 0 ∧
      ‖(T'.nbg k t).D t - Tower.classMGradient (deriv T'.pl.ψ t) (fun i' ↦
          T'.conjFactor i' t * T'.pl.Omega i' t)
        (fun i' ↦ Tower.unitVec (T'.pl.xi i' t)) k‖ ≤ 4e-8 * T'.pl.sigmaFlat (k - 1) ∧
      ‖(T'.nbg (k + 1) t).D t - (T'.nbg k t).D t‖ ≤ 1.002e-5 * T'.pl.sigmaFlat (k - 1) := by
  obtain ⟨_, hk, _, _, _, htst, _, htInk, htkm1, hlay, hsumσ, hεk, _, hσpos, hεold, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have htts : t < ts := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have htI : t ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))) := Ioo_subset_Icc_self ht
  have hfacts := fun u (hu : u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1)))) ↦
    chainR_drive_window_aux_facts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
      u hu (hSC u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩) (hτk0 u hu)
  obtain ⟨hvert, hy, hΩlever, hΩold, hτ', ⟨hv1, hv0⟩, hz1, -, hz'⟩ := hfacts t htI
  have hτ := hτ' hψk
  have hz := hz' hξ0
  have hZ0 : 0 ≤ Z := le_trans zero_le_one hZ1
  have hσ0 : 0 ≤ T'.pl.sigmaFlat (k - 1) := hσpos.le
  obtain ⟨Dc, hDcdef⟩ : ∃ Dc : R2 →L[ℝ] R2, Dc = (T'.nbg (k + 1) t).D t := ⟨_, rfl⟩
  obtain ⟨B0, hB0def⟩ : ∃ B0 : R2 →L[ℝ] R2, B0 = (T'.nbg k t).D t := ⟨_, rfl⟩
  obtain ⟨DM, hDMdef⟩ : ∃ DM : R2 →L[ℝ] R2, DM = Tower.classMGradient (deriv T'.pl.ψ t)
    (fun i' ↦ T'.conjFactor i' t * T'.pl.Omega i' t) (fun i' ↦ Tower.unitVec (T'.pl.xi i' t)) k :=
      ⟨_, rfl⟩
  rw [← hDcdef, ← hB0def, ← hDMdef]
  have hSJt := hSJ t ⟨ht.1.le, htts⟩
  have hΩk0t : T'.pl.Omega k t = 0 := hΩk0 t ⟨ht.1.le, ht.2⟩
  have hErsite : ‖T'.pl.Dlt k t - DM‖ ≤ ∑ i' ∈ Finset.range k,
      T'.epsJRing Cε i' * T'.pl.sigmaFlat i' := by
    rw [hDMdef]; exact chainR_drive_window_aux_site T' (T'.epsJRing Cε) k t fun i' hi' ↦
        hSJt i' hi'.le
  have hsplit_sum : ∀ f : ℕ → ℝ, ∑ i' ∈ Finset.range k, f i' = (∑ i' ∈ Finset.range (k - 1), f i') +
      f (k - 1) := by
    intro f; conv_lhs => rw [← hk1]; exact Finset.sum_range_succ _ _
  have hErsum : ∑ i' ∈ Finset.range k, T'.epsJRing Cε i' * T'.pl.sigmaFlat i' ≤
      2.71e-8 * T'.pl.sigmaFlat (k - 1) := by
    calc ∑ i' ∈ Finset.range k, T'.epsJRing Cε i' * T'.pl.sigmaFlat i'
        ≤ ∑ i' ∈ Finset.range k, 2.7e-8 * T'.pl.sigmaFlat i' :=
          Finset.sum_le_sum fun i' hi' ↦
            mul_le_mul_of_nonneg_right (hεold i' (Finset.mem_range.1 hi')).2 (Real.sqrt_nonneg _)
      _ = 2.7e-8 * ((∑ i' ∈ Finset.range (k - 1), T'.pl.sigmaFlat i') +
          T'.pl.sigmaFlat (k - 1)) := by
          rw [← Finset.mul_sum, hsplit_sum]
      _ ≤ 2.7e-8 * (1.1e-5 * T'.pl.sigmaFlat (k - 1) + T'.pl.sigmaFlat (k - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsumσ le_rfl) (by norm_num)
      _ ≤ 2.71e-8 * T'.pl.sigmaFlat (k - 1) := by linarith
  have hσT : T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) := (hlay (k - 1) (by omega)).2.2.2.1
  have hEr : ‖B0 - DM‖ ≤ 4e-8 * T'.pl.sigmaFlat (k - 1) := by
    have h1 : B0 - DM = (B0 - T'.pl.Dlt k t) + (T'.pl.Dlt k t - DM) := by abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 := hEk t ⟨ht.1, htts⟩
    rw [← hB0def] at h2
    linarith [hErsite.trans hErsum]
  have huk : ‖fderiv ℝ (T'.pl.uL k t) 0‖ ≤ 1e-5 * T'.pl.sigmaFlat (k - 1) := by
    have h := (hSJt k le_rfl).vel
    rw [hΩk0t, mul_zero, zero_smul, sub_zero] at h
    exact h.trans hεk
  have hEkB : ‖Dc - B0‖ ≤ 1.002e-5 * T'.pl.sigmaFlat (k - 1) := by
    have h1 : Dc - B0 = (Dc - B0 - fderiv ℝ (T'.pl.uL k t) 0) + fderiv ℝ (T'.pl.uL k t) 0 := by abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 := hEsep t ⟨ht.1, htts⟩
    rw [← hDcdef, ← hB0def] at h2
    linarith
  have hhold : (B0 (e 0)) 1 = 0 := by
    have htIn_lt : T'.pl.tIn k < t₁ := by
      rw [htInk]; exact lt_of_lt_of_le (htkm1.trans ht.1) (htts.le.trans htst)
    have hξd := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun
        hreg k hk (by omega) htIn_lt
    have htmem : t ∈ Icc (T'.pl.tIn k) t₁ :=
      ⟨by rw [htInk]; exact (htkm1.trans ht.1).le, htts.le.trans htst⟩
    have hat : HasDerivAt (T'.pl.xiN k)
        (-(ContinuousLinearMap.adjoint ((T'.nbg k t₁).D t) (T'.pl.xiN k t))) t :=
      (hξd t htmem).hasDerivAt (Icc_mem_nhds (by rw [htInk]; exact htkm1.trans ht.1)
        (lt_of_lt_of_le htts htst))
    rw [chainR_drive_window_aux_nbgD T' k t₁ t (by rw [htInk]; exact (htkm1.trans ht.1).le)
        (htts.le.trans htst), ← hB0def] at hat
    have h0 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt).comp_hasDerivAt t hat
    have hev : (fun u ↦ T'.pl.xiN k u 0) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
      have hvu := (hfacts u hu).1
      have := congrArg (fun v : R2 ↦ v 0) hvu; simp only [Fin.isValue, e, PiLp.smul_apply, ne_eq,
          zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne,
          smul_eq_mul, mul_zero] at this; exact this
    have hzero : HasDerivAt (fun u ↦ T'.pl.xiN k u 0) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    have huniq := h0.unique hzero
    have hval : (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0)
        (-(ContinuousLinearMap.adjoint B0 (T'.pl.xiN k t))) =
        -((B0 (e 0)) 0 * T'.pl.xiN k t 0 + (B0 (e 0)) 1 * T'.pl.xiN k t 1) := by
      change (-(ContinuousLinearMap.adjoint B0 (T'.pl.xiN k t))) 0 = _
      rw [PiLp.neg_apply, Tower.WindowKit.child_sweep_band_aux_adj,
          BoussinesqBlowup.inner_coord]
    rw [hval] at huniq
    have hx0 : T'.pl.xiN k t 0 = 0 := by
      have := congrArg (fun v : R2 ↦ v 0) hvert; simp only [Fin.isValue, e, PiLp.smul_apply, ne_eq,
          zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne,
          smul_eq_mul, mul_zero] at this; exact this
    rw [hx0, mul_zero, zero_add] at huniq
    have := mul_eq_zero.1 (neg_eq_zero.1 huniq)
    rcases this with h | h
    · exact h
    · exact absurd h hy.ne'
  have hDc : Dc = DM + (B0 - DM) + (Dc - B0) := by abel
  have hhold' : ((DM + (B0 - DM)) (e 0)) 1 = 0 := by rw [add_sub_cancel]; exact hhold
  obtain ⟨hm11, -, hm01, hm00, hm10⟩ := chainR_drive_window_aux_cm_entries (deriv T'.pl.ψ t)
    (fun i' ↦ T'.conjFactor i' t * T'.pl.Omega i' t) (fun i' ↦ T'.pl.xi i' t) k
  rw [← hDMdef] at hm11 hm01 hm00 hm10
  obtain ⟨Rest, hq, hRest⟩ :=
    Tower.WindowKit.child_sweep_band_aux_abstract _ _ _ _ (T'.pl.xiN (k + 1) t) (T'.pl.childZ k t) Z
    (deriv T'.pl.ψ t) _ _ _ _ _ hDc hhold' hz.symm hξ0.ne' hm11 hm01 hm00 hm10 hEr hEkB hzZ hZ0
  set A : ℕ → ℝ := fun i' ↦ T'.conjFactor i' t * T'.pl.Omega i' t
  have hconj : ∀ i' < k, Real.exp (-1e-7) ≤ T'.conjFactor i' t ∧ T'.conjFactor i' t ≤
      Real.exp 1e-7 :=
    fun i' hi' ↦ (hSJt i' hi'.le).conj
  have hexp1 : Real.exp (1e-7 : ℝ) ≤ 1.0000002 := by cega
  have hexp2 : (0.9999999 : ℝ) ≤ Real.exp (-(1e-7 : ℝ)) := by cega
  have hAbd : ∀ i' < k, |A i'| ≤ 1.0000002 * |T'.pl.Omega i' t| := by
    intro i' hi'
    obtain ⟨c1, c2⟩ := hconj i' hi'
    have hc0 : 0 ≤ T'.conjFactor i' t := le_trans (Real.exp_pos _).le c1
    change |T'.conjFactor i' t * T'.pl.Omega i' t| ≤ _
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_right (c2.trans hexp1) (abs_nonneg _)
  have hmain : (∑ i' ∈ Finset.range k, A i' * (Tower.unitVec (T'.pl.xi i' t)) 1 ^ 2) -
      (∑ i' ∈ Finset.range k, A i' * (Tower.unitVec (T'.pl.xi i' t)) 0 ^ 2) -
      2 * T'.pl.childZ k t * (∑ i' ∈ Finset.range k,
        A i' * ((Tower.unitVec (T'.pl.xi i' t)) 0 * (Tower.unitVec (T'.pl.xi i' t)) 1)) =
      ∑ i' ∈ Finset.range k, A i' *
        ((Tower.unitVec (T'.pl.xi i' t)) 1 ^ 2 - (Tower.unitVec (T'.pl.xi i' t)) 0 ^ 2 -
        2 * T'.pl.childZ k t * ((Tower.unitVec (T'.pl.xi i' t)) 0 *
          (Tower.unitVec (T'.pl.xi i' t)) 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i' _ ↦ by ring
  have hdeep : |∑ i' ∈ Finset.range (k - 1), A i' * ((Tower.unitVec (T'.pl.xi i' t)) 1 ^ 2 -
      (Tower.unitVec (T'.pl.xi i' t)) 0 ^ 2 - 2 * T'.pl.childZ k t *
        ((Tower.unitVec (T'.pl.xi i' t)) 0 * (Tower.unitVec (T'.pl.xi i' t)) 1))| ≤
      (1 + Z) * 2.91e-5 * T'.pl.sigmaFlat (k - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i' ∈ Finset.range (k - 1), |A i' * ((Tower.unitVec (T'.pl.xi i' t)) 1 ^ 2 -
        (Tower.unitVec (T'.pl.xi i' t)) 0 ^ 2 - 2 * T'.pl.childZ k t *
          ((Tower.unitVec (T'.pl.xi i' t)) 0 * (Tower.unitVec (T'.pl.xi i' t)) 1))| ≤
        2.641 * (1 + Z) * T'.pl.sigmaFlat i' := by
      intro i' hi'
      have hi2 : i' + 2 ≤ k := by have := Finset.mem_range.1 hi'; omega
      rw [abs_mul]
      have hA' : |A i'| ≤ 2.641 * T'.pl.sigmaFlat i' := by
        have hs0 : 0 ≤ T'.pl.sigmaFlat i' := Real.sqrt_nonneg _
        calc |A i'| ≤ 1.0000002 * |T'.pl.Omega i' t| := hAbd i' (by omega)
          _ ≤ 1.0000002 * (2.64 * T'.pl.sigmaFlat i') :=
            mul_le_mul_of_nonneg_left (hΩold i' hi2) (by norm_num)
          _ ≤ 2.641 * T'.pl.sigmaFlat i' := by linarith
      calc |A i'| * _ ≤ (2.641 * T'.pl.sigmaFlat i') * (1 + Z) :=
            mul_le_mul hA' (Tower.WindowKit.child_sweep_band_aux_brbound _ _ _ Z
              (Tower.WindowKit.child_sweep_band_aux_unit_le _) hzZ) (abs_nonneg _)
              (mul_nonneg (by norm_num) (Real.sqrt_nonneg _ : 0 ≤ T'.pl.sigmaFlat i'))
        _ = 2.641 * (1 + Z) * T'.pl.sigmaFlat i' := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    calc 2.641 * (1 + Z) * ∑ i' ∈ Finset.range (k - 1), T'.pl.sigmaFlat i'
        ≤ 2.641 * (1 + Z) * (1.1e-5 * T'.pl.sigmaFlat (k - 1)) :=
          mul_le_mul_of_nonneg_left hsumσ (by positivity)
      _ ≤ (1 + Z) * 2.91e-5 * T'.pl.sigmaFlat (k - 1) := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + Z by linarith) hσ0]
  have hzle1 : T'.pl.childZ k t ≤ 1 := (hz1 (lt_of_lt_of_le ht.2 (min_le_right _ _))).le
  have hzge : -Z ≤ T'.pl.childZ k t := by have := (abs_le.1 hzZ).1; linarith
  obtain ⟨hbr1, hbr2⟩ := Tower.WindowKit.child_sweep_band_aux_bracket (T'.pl.tauTilt (k - 1) t)
      (T'.pl.childZ k t) Z _ _ hτ.1 hτ.2 hZ0
    hzge hzle1 hv1 hv0
  obtain ⟨cl1, _⟩ := hconj (k - 1) (by omega)
  have hAlev1 : 2.1198 * T'.pl.sigmaFlat (k - 1) ≤ A (k - 1) := by
    change 2.1198 * T'.pl.sigmaFlat (k - 1) ≤ T'.conjFactor (k - 1) t * T'.pl.Omega (k - 1) t
    have hΩ := hΩlever.2
    calc 2.1198 * T'.pl.sigmaFlat (k - 1) ≤
          0.9999999 * (2.1199 * T'.pl.sigmaFlat (k - 1)) := by linarith
      _ ≤ T'.conjFactor (k - 1) t * T'.pl.Omega (k - 1) t :=
          mul_le_mul (hexp2.trans cl1) hΩ (by positivity) (le_trans (by norm_num) (hexp2.trans cl1))
  have hAlev2 : A (k - 1) ≤ 2.641 * T'.pl.sigmaFlat (k - 1) :=
    calc A (k - 1) ≤ |A (k - 1)| := le_abs_self _
      _ ≤ 1.0000002 * |T'.pl.Omega (k - 1) t| := hAbd (k - 1) (by omega)
      _ ≤ 1.0000002 * (2.64 * T'.pl.sigmaFlat (k - 1)) :=
        mul_le_mul_of_nonneg_left hΩlever.1 (by norm_num)
      _ ≤ 2.641 * T'.pl.sigmaFlat (k - 1) := by linarith
  refine ⟨A (k - 1), (Tower.unitVec (T'.pl.xi (k - 1) t)) 1 ^ 2 -
      (Tower.unitVec (T'.pl.xi (k - 1) t)) 0 ^ 2 -
      2 * T'.pl.childZ k t * ((Tower.unitVec (T'.pl.xi (k - 1) t)) 0 *
        (Tower.unitVec (T'.pl.xi (k - 1) t)) 1),
    (∑ i' ∈ Finset.range (k - 1), A i' * ((Tower.unitVec (T'.pl.xi i' t)) 1 ^ 2 -
      (Tower.unitVec (T'.pl.xi i' t)) 0 ^ 2 - 2 * T'.pl.childZ k t *
        ((Tower.unitVec (T'.pl.xi i' t)) 0 * (Tower.unitVec (T'.pl.xi i' t)) 1))) + Rest,
    ?_, ?_, ?_, ?_, hAlev1, hAlev2, hσ0, rfl, hhold, hEr, hEkB⟩
  · rw [hq]
    have e1 : ∑ i' ∈ Finset.range k, A i' * (Tower.unitVec (T'.pl.xi i' t)) 1 ^ 2 -
        ∑ i' ∈ Finset.range k, A i' * (Tower.unitVec (T'.pl.xi i' t)) 0 ^ 2 -
        2 * T'.pl.childZ k t * ∑ i' ∈ Finset.range k,
          A i' * ((Tower.unitVec (T'.pl.xi i' t)) 0 * (Tower.unitVec (T'.pl.xi i' t)) 1) + Rest =
        (∑ i' ∈ Finset.range k, A i' *
          ((Tower.unitVec (T'.pl.xi i' t)) 1 ^ 2 - (Tower.unitVec (T'.pl.xi i' t)) 0 ^ 2 -
          2 * T'.pl.childZ k t * ((Tower.unitVec (T'.pl.xi i' t)) 0 *
            (Tower.unitVec (T'.pl.xi i' t)) 1))) + Rest := by rw [hmain]
    rw [e1, hsplit_sum]; ring
  · have h1 : T'.pl.tauTilt (k - 1) t ^ 2 ≤ (0.00312 : ℝ) ^ 2 := pow_le_pow_left₀ hτ.1 hτ.2 2
    have h2 : T'.pl.tauTilt (k - 1) t * Z ≤ 0.00312 * Z := mul_le_mul_of_nonneg_right hτ.2 hZ0
    linarith
  · linarith [hτ.2]
  · have h1 := abs_add_le (∑ i' ∈ Finset.range (k - 1),
        A i' * ((Tower.unitVec (T'.pl.xi i' t)) 1 ^ 2 -
      (Tower.unitVec (T'.pl.xi i' t)) 0 ^ 2 - 2 * T'.pl.childZ k t *
        ((Tower.unitVec (T'.pl.xi i' t)) 0 * (Tower.unitVec (T'.pl.xi i' t)) 1))) Rest
    refine h1.trans ?_
    have hR' : |Rest| ≤ (2 + 2 * Z) * (4e-8 * T'.pl.sigmaFlat (k - 1)) + (1 + 2 * Z + Z ^ 2) *
        (1.002e-5 * T'.pl.sigmaFlat (k - 1)) := hRest
    calc _ ≤ (1 + Z) * 2.91e-5 * T'.pl.sigmaFlat (k - 1) +
          ((2 + 2 * Z) * (4e-8 * T'.pl.sigmaFlat (k - 1)) + (1 + 2 * Z + Z ^ 2) *
            (1.002e-5 * T'.pl.sigmaFlat (k - 1))) :=
          add_le_add hdeep hR'
      _ = _ := by ring

set_option maxHeartbeats 400000 in
-- 236079 heartbeats: 3 `nlinarith`, 6 `linarith`, 4 `norm_num`; 102-line proof, 18-line statement
/-- Bounds the rate term `-(B0 (e 1)) 1` of the free window between `-1.457·10⁻⁵ sigmaFlat (k - 1)`
and `0.00316 ζt + 1.457·10⁻⁵ sigmaFlat (k - 1)`. -/
private theorem chainR_drive_window_aux_rate (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁) (hψk : 0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01)
    (hSC : ∀ u ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k u)
    (hSJ : ∀ u ∈ Ico (T.pl.t k) ts, StageJets Cε T' k u)
    (hτk0 : ∀ u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0)
    (t : ℝ) (ht : t ∈ Ioo (T.pl.t k) (min ts (T'.pl.manStart (k + 1))))
    (B0 : R2 →L[ℝ] R2)
    (hEr : ‖B0 - Tower.classMGradient (deriv T'.pl.ψ t) (fun i' ↦
      T'.conjFactor i' t * T'.pl.Omega i' t)
        (fun i' ↦ Tower.unitVec (T'.pl.xi i' t)) k‖ ≤ 4e-8 * T'.pl.sigmaFlat (k - 1))
    (ζt : ℝ) (hζ : 0.99 * (T'.conjFactor (k - 1) t * T'.pl.Omega (k - 1) t) ≤ ζt) :
    -(1.457e-5 * T'.pl.sigmaFlat (k - 1)) ≤ -((B0 (e 1)) 1) ∧
      -((B0 (e 1)) 1) ≤ 0.00316 * ζt + 1.457e-5 * T'.pl.sigmaFlat (k - 1) := by
  obtain ⟨_, hk, _, _, _, _, _, _, _, _, hsumσ, _, _, hσpos, _, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have htts : t < ts := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have htI : t ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))) := Ioo_subset_Icc_self ht
  obtain ⟨_, _, ⟨_, hΩlo⟩, hΩold, hτ', ⟨hv1, hv0⟩, -, -, -⟩ :=
    chainR_drive_window_aux_facts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
      t htI (hSC t ⟨ht.1.le, htts.le⟩) (hτk0 t htI)
  have hτ := hτ' hψk
  have hSJt := hSJ t ⟨ht.1.le, htts⟩
  set A : ℕ → ℝ := fun i' ↦ T'.conjFactor i' t * T'.pl.Omega i' t
  set DM := Tower.classMGradient (deriv T'.pl.ψ t) A (fun i' ↦ Tower.unitVec (T'.pl.xi i' t)) k
  obtain ⟨hm11, -, -, -, -⟩ :=
    chainR_drive_window_aux_cm_entries (deriv T'.pl.ψ t) A (fun i' ↦ T'.pl.xi i' t) k
  have hsplit_sum : ∀ f : ℕ → ℝ, ∑ i' ∈ Finset.range k, f i' = (∑ i' ∈ Finset.range (k - 1), f i') +
      f (k - 1) := by
    intro f; conv_lhs => rw [← hk1]; exact Finset.sum_range_succ _ _
  have hconj : ∀ i' < k, Real.exp (-1e-7) ≤ T'.conjFactor i' t ∧ T'.conjFactor i' t ≤
      Real.exp 1e-7 :=
    fun i' hi' ↦ (hSJt i' hi'.le).conj
  have hexp1 : Real.exp (1e-7 : ℝ) ≤ 1.0000002 := by cega
  have hAbd : ∀ i' < k, |A i'| ≤ 1.0000002 * |T'.pl.Omega i' t| := by
    intro i' hi'
    obtain ⟨c1, c2⟩ := hconj i' hi'
    have hc0 : 0 ≤ T'.conjFactor i' t := le_trans (Real.exp_pos _).le c1
    change |T'.conjFactor i' t * T'.pl.Omega i' t| ≤ _
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_right (c2.trans hexp1) (abs_nonneg _)
  have hE1 : |((B0 - DM) (e 1)) 1| ≤ 4e-8 * T'.pl.sigmaFlat (k - 1) :=
    (abs_apply_e_le_opNorm (B0 - DM) 1 1).trans hEr
  have hentry : (B0 (e 1)) 1 = (DM (e 1)) 1 + ((B0 - DM) (e 1)) 1 := by norm_num
  have hdeep : |∑ i' ∈ Finset.range (k - 1),
      A i' * ((Tower.unitVec (T'.pl.xi i' t)) 0 * (Tower.unitVec (T'.pl.xi i' t)) 1)|
      ≤ 1.453e-5 * T'.pl.sigmaFlat (k - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i' ∈ Finset.range (k - 1),
        |A i' * ((Tower.unitVec (T'.pl.xi i' t)) 0 * (Tower.unitVec (T'.pl.xi i' t)) 1)| ≤
            1.3201 * T'.pl.sigmaFlat i' := by
      intro i' hi'
      have hi2 : i' + 2 ≤ k := by have := Finset.mem_range.1 hi'; omega
      have hvv : |(Tower.unitVec (T'.pl.xi i' t)) 0 * (Tower.unitVec (T'.pl.xi i' t)) 1| ≤
          1 / 2 := by
        have hu := Tower.WindowKit.child_sweep_band_aux_unit_le (T'.pl.xi i' t)
        rw [abs_le]; constructor <;>
          nlinarith [sq_nonneg ((Tower.unitVec (T'.pl.xi i' t)) 0 +
            (Tower.unitVec (T'.pl.xi i' t)) 1),
            sq_nonneg ((Tower.unitVec (T'.pl.xi i' t)) 0 - (Tower.unitVec (T'.pl.xi i' t)) 1)]
      have hA' : |A i'| ≤ 2.6402 * T'.pl.sigmaFlat i' := by
        have hs0 : 0 ≤ T'.pl.sigmaFlat i' := Real.sqrt_nonneg _
        calc |A i'| ≤ 1.0000002 * |T'.pl.Omega i' t| := hAbd i' (by omega)
          _ ≤ 1.0000002 * (2.64 * T'.pl.sigmaFlat i') :=
            mul_le_mul_of_nonneg_left (hΩold i' hi2) (by norm_num)
          _ ≤ 2.6402 * T'.pl.sigmaFlat i' := by linarith
      rw [abs_mul]
      calc |A i'| * |(Tower.unitVec (T'.pl.xi i' t)) 0 * (Tower.unitVec (T'.pl.xi i' t)) 1|
          ≤ (2.6402 * T'.pl.sigmaFlat i') * (1 / 2) :=
            mul_le_mul hA' hvv (abs_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        _ = 1.3201 * T'.pl.sigmaFlat i' := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    calc 1.3201 * ∑ i' ∈ Finset.range (k - 1), T'.pl.sigmaFlat i' ≤
          1.3201 * (1.1e-5 * T'.pl.sigmaFlat (k - 1)) :=
          mul_le_mul_of_nonneg_left hsumσ (by norm_num)
      _ ≤ 1.453e-5 * T'.pl.sigmaFlat (k - 1) := by nlinarith [hσpos]
  have hs0 : 0 ≤ Real.sin (T'.pl.tauTilt (k - 1) t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hτ.1 (by linarith [Real.pi_gt_three, hτ.2])
  have hc0 : 0 ≤ Real.cos (T'.pl.tauTilt (k - 1) t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three, hτ.1],
      by linarith [Real.pi_gt_three, hτ.2]⟩
  have hsc : Real.sin (T'.pl.tauTilt (k - 1) t) * Real.cos (T'.pl.tauTilt (k - 1) t) ≤ 0.00312 := by
    nlinarith [Real.sin_le hτ.1, Real.cos_le_one (T'.pl.tauTilt (k - 1) t)]
  have hsc0 : 0 ≤ Real.sin (T'.pl.tauTilt (k - 1) t) * Real.cos (T'.pl.tauTilt (k - 1) t) :=
    mul_nonneg hs0 hc0
  obtain ⟨cl1, -⟩ := hconj (k - 1) (by omega)
  have hApos : 0 ≤ A (k - 1) := by
    change 0 ≤ T'.conjFactor (k - 1) t * T'.pl.Omega (k - 1) t
    exact mul_nonneg (le_trans (Real.exp_pos _).le cl1) (le_trans (by positivity) hΩlo)
  have hlever :
      -(A (k - 1) * ((Tower.unitVec (T'.pl.xi (k - 1) t)) 0 *
        (Tower.unitVec (T'.pl.xi (k - 1) t)) 1)) =
      A (k - 1) * (Real.sin (T'.pl.tauTilt (k - 1) t) * Real.cos (T'.pl.tauTilt (k - 1) t)) := by
    cas
  have hexpr : -((B0 (e 1)) 1) =
      A (k - 1) * (Real.sin (T'.pl.tauTilt (k - 1) t) * Real.cos (T'.pl.tauTilt (k - 1) t)) -
      (∑ i' ∈ Finset.range (k - 1),
        A i' * ((Tower.unitVec (T'.pl.xi i' t)) 0 * (Tower.unitVec (T'.pl.xi i' t)) 1)) -
      ((B0 - DM) (e 1)) 1 := by
    rw [hentry, hm11, hsplit_sum, ← hlever]; ring
  obtain ⟨hd1, hd2⟩ := abs_le.1 hdeep
  obtain ⟨he1, he2⟩ := abs_le.1 hE1
  rw [hexpr]
  have hΩsc := mul_nonneg hApos hsc0
  constructor
  · linarith
  · have h1 :
        A (k - 1) * (Real.sin (T'.pl.tauTilt (k - 1) t) * Real.cos (T'.pl.tauTilt (k - 1) t)) ≤
        A (k - 1) * 0.00312 :=
      mul_le_mul_of_nonneg_left hsc hApos
    linarith

set_option maxHeartbeats 400000 in
-- 238003 heartbeats: 18 `linarith`, 3 `nlinarith`, 7 `norm_num`; 219-line proof, 26-line statement
/-- Integrates the free-window estimates over `[t k, τ]`: the child coordinate grows at least like
`2.0987 sigmaFlat (k - 1) (t - t k)`, the logarithm of the product of the child and parent heights
moves by at most `1.4·10⁻⁵`, and `log (xiN k τ 1 / xiN k (t k) 1)` lies in `[-1.4·10⁻⁵,
0.00634]`. -/
theorem chainR_drive_window_aux_interval (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (hts : ts ∈ Icc (T.pl.t k) t₁) (htklt : T.pl.t k < ts)
    (hψk : 0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01)
    (δE : ℝ) (hδE : 0 ≤ δE ∧ δE ≤ 1e-8 * T.pl.sigmaFlat (k - 1))
    (hEsep : ∀ u ∈ Ioo (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δE)
    (hEk : ∀ u ∈ Ioo (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δE)
    (hSC : ∀ u ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k u)
    (hSJ : ∀ u ∈ Ico (T.pl.t k) ts, StageJets Cε T' k u)
    (hτk0 : ∀ u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0)
    (hΩk0 : ∀ u ∈ Ico (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (htr : ∀ u ∈ Ioo (T.pl.t k) ts, |Tower.tr2 ((T'.nbg k u).D u)| ≤ δE ∧
      |Tower.tr2 ((T'.nbg (k + 1) u).D u)| ≤ δE)
    (τ : ℝ) (hτ : τ ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))))
    (hpos : ∀ t ∈ Icc (T.pl.t k) τ, 0 < T'.pl.xiN (k + 1) t 0) :
    (∀ t ∈ Icc (T.pl.t k) τ, -1 ≤ T'.pl.childZ k t ∧ T'.pl.childZ k t ≤ 1 ∧
      2.0987 * T'.pl.sigmaFlat (k - 1) * (t - T.pl.t k) ≤ T'.pl.childZ k t + 1) ∧
    |Real.log ((T'.pl.xiN (k + 1) τ 0 * T'.pl.xiN k τ 1) /
        (T'.pl.xiN (k + 1) (T.pl.t k) 0 * T'.pl.xiN k (T.pl.t k) 1))| ≤ 1.4e-5 ∧
    (-(1.4e-5 : ℝ) ≤ Real.log (T'.pl.xiN k τ 1 / T'.pl.xiN k (T.pl.t k) 1) ∧
      Real.log (T'.pl.xiN k τ 1 / T'.pl.xiN k (T.pl.t k) 1) ≤ 0.00634) := by
  obtain ⟨_, hk, _, ht0D, htks, htst, htInk1, htInk, htkm1, hlay, _, _, hψ0, hσpos, _, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hrun' := hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hslope_out, -, -, -, -, -, -, -, -, -⟩ := hrun'
  have hσeq : T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) := (hlay (k - 1) (by omega)).2.2.2.1
  have hδσ : δE ≤ 1e-8 * T'.pl.sigmaFlat (k - 1) := by rw [hσeq]; exact hδE.2
  set S := min ts (T'.pl.manStart (k + 1))
  have hSge : T.pl.t k ≤ S := le_min htks ht0D.le
  have hSts : S ≤ ts := min_le_left _ _
  have hSms : S ≤ T'.pl.manStart (k + 1) := min_le_right _ _
  have hSt1 : S ≤ t₁ := hSts.trans htst
  have hfacts := fun u (hu : u ∈ Icc (T.pl.t k) S) ↦
    chainR_drive_window_aux_facts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
      u hu (hSC u ⟨hu.1, hu.2.trans hSts⟩) (hτk0 u hu)
  obtain ⟨_, hy0, -, -, -, -, -, hz0, -⟩ := hfacts (T.pl.t k) ⟨le_rfl, hSge⟩
  have htIn1_lt : T'.pl.tIn (k + 1) < t₁ := by rw [htInk1]; exact htklt.trans_le htst
  have hξd := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun hreg
      (k + 1) (by omega) le_rfl htIn1_lt
  rw [htInk1] at hξd
  have hξc : ContinuousOn (T'.pl.xiN (k + 1)) (Icc (T.pl.t k) S) :=
    fun t ht ↦ ((hξd t ⟨ht.1, ht.2.trans hSt1⟩).continuousWithinAt).mono
      (Icc_subset_Icc le_rfl hSt1)
  have htInk_lt : T'.pl.tIn k < t₁ := by rw [htInk]; exact htkm1.trans_le (htks.trans htst)
  have hηd := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun hreg
      k hk (by omega) htInk_lt
  rw [htInk] at hηd
  have hyc : ContinuousOn (fun s ↦ T'.pl.xiN k s 1) (Icc (T.pl.t k) S) := by
    have h : ContinuousOn (T'.pl.xiN k) (Icc (T.pl.t k) S) :=
      fun t ht ↦ ((hηd t ⟨htkm1.le.trans ht.1, ht.2.trans hSt1⟩).continuousWithinAt).mono
        (Icc_subset_Icc htkm1.le hSt1)
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous).comp_continuousOn h
  set Dc : ℝ → (R2 →L[ℝ] R2) := fun t ↦ (T'.nbg (k + 1) t).D t
  set B0 : ℝ → (R2 →L[ℝ] R2) := fun t ↦ (T'.nbg k t).D t
  set ξ : ℝ → R2 := T'.pl.xiN (k + 1)
  set ζ : ℝ → ℝ := fun t ↦
    ((-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) 1 * ξ t 0 -
      ξ t 1 * (-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) 0) /
      (ξ t 0) ^ 2
  have hξat : ∀ t ∈ Ioo (T.pl.t k) S,
      HasDerivAt ξ (-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) t := by
    intro t ht
    have htlt : t < t₁ := lt_of_lt_of_le ht.2 hSt1
    have h := (hξd t ⟨ht.1.le, htlt.le⟩).hasDerivAt (Icc_mem_nhds ht.1 htlt)
    rw [chainR_drive_window_aux_nbgD T' (k + 1) t₁ t (by rw [htInk1]; exact ht.1.le) htlt.le] at h
    exact h
  have hηat : ∀ t ∈ Ioo (T.pl.t k) S,
      HasDerivAt (T'.pl.xiN k) (-(ContinuousLinearMap.adjoint (B0 t) (T'.pl.xiN k t))) t := by
    intro t ht
    have htlt : t < t₁ := lt_of_lt_of_le ht.2 hSt1
    have h := (hηd t ⟨htkm1.le.trans ht.1.le, htlt.le⟩).hasDerivAt
        (Icc_mem_nhds (htkm1.trans ht.1) htlt)
    rw [chainR_drive_window_aux_nbgD T' k t₁ t
        (by rw [htInk]; exact (htkm1.trans ht.1).le) htlt.le] at h
    exact h
  have hcoord : ∀ {u : ℝ → R2} {u' : R2} {x : ℝ} (_ : HasDerivAt u u' x) (i : Fin 2),
      HasDerivAt (fun τ ↦ u τ i) (u' i) x := fun hu i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt).comp_hasDerivAt _ hu
  have hcore := fun t (ht : t ∈ Ioo (T.pl.t k) S) hξ0 Z hZ1 hzZ ↦
    chainR_drive_window_aux_core K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hreg hts hψk
      δE hδE hEsep hEk hSC hSJ hτk0 hΩk0 t ht hξ0 Z hZ1 hzZ
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hτS : τ ≤ S := hτ.2
  have hfτ := fun t (ht : t ∈ Icc (T.pl.t k) τ) ↦ hfacts t ⟨ht.1, ht.2.trans hτS⟩
  have hz : ∀ t ∈ Icc (T.pl.t k) τ, T'.pl.childZ k t =
      T'.pl.xiN (k + 1) t 1 / T'.pl.xiN (k + 1) t 0 :=
    fun t ht ↦ (hfτ t ht).2.2.2.2.2.2.2.2 (hpos t ht)
  have hξcτ : ContinuousOn ξ (Icc (T.pl.t k) τ) := hξc.mono (Icc_subset_Icc le_rfl hτS)
  have hycτ : ContinuousOn (fun s ↦ T'.pl.xiN k s 1) (Icc (T.pl.t k) τ) :=
    hyc.mono (Icc_subset_Icc le_rfl hτS)
  have hzc : ContinuousOn (T'.pl.childZ k) (Icc (T.pl.t k) τ) := by
    refine ContinuousOn.congr (f := fun t ↦ T'.pl.xiN (k + 1) t 1 / T'.pl.xiN (k + 1) t 0) ?_
        (fun t ht ↦ hz t ht)
    refine ContinuousOn.div ?_ ?_ (fun t ht ↦ (hpos t ht).ne')
    · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous).comp_continuousOn hξcτ
    · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous).comp_continuousOn hξcτ
  have hζd : ∀ t ∈ Ioo (T.pl.t k) τ, HasDerivAt (T'.pl.childZ k) (ζ t) t := by
    intro t ht
    have ht' : t ∈ Ioo (T.pl.t k) S := ⟨ht.1, lt_of_lt_of_le ht.2 hτS⟩
    have h1 := hcoord (hξat t ht') 1
    have h0 := hcoord (hξat t ht') 0
    have hq := h1.div h0 (hpos t (Ioo_subset_Icc_self ht)).ne'
    have hev : T'.pl.childZ k =ᶠ[nhds t] ((fun τ ↦ ξ τ 1) / fun τ ↦ ξ τ 0) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      change _ = ξ s 1 / ξ s 0
      exact hz s hs
    exact hq.congr_of_eventuallyEq hev
  have hzm1 : ∀ t ∈ Icc (T.pl.t k) τ, -1 - T'.pl.childZ k t ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux (P := fun s ↦ -1 - T'.pl.childZ k s)
      (P' := fun s ↦ -ζ s) (ε := 1) one_pos (continuousOn_const.sub hzc)
      (by show -1 - T'.pl.childZ k (T.pl.t k) ≤ 0; rw [hz0]; norm_num) ?_
    intro t ht hlo hhi
    refine ⟨(hζd t ht).const_sub (-1), ?_⟩
    have habs : |T'.pl.childZ k t| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    obtain ⟨A, br, Rr, hζeq, hbr1, -, hR, hAlo, _, hσ0, -⟩ :=
      hcore t ⟨ht.1, lt_of_lt_of_le ht.2 hτS⟩ (hpos t (Ioo_subset_Icc_self ht)) 2 (by norm_num) habs
    have hζt : ζ t = A * br + Rr := hζeq
    change -ζ t ≤ 0
    rw [hζt, neg_nonpos]
    norm_num at hbr1 hR
    exact chainR_drive_window_aux_arith2 _ A br Rr hσ0 hAlo (by linarith)
        (hR.trans (by nlinarith [hσ0]))
  have hzle1 : ∀ t ∈ Icc (T.pl.t k) τ, T'.pl.childZ k t ≤ 1 := by
    intro t ht
    rcases lt_or_ge t (T'.pl.manStart (k + 1)) with hlt | hge
    · exact ((hfτ t ht).2.2.2.2.2.2.1 hlt).le
    · have hteq : t = T'.pl.manStart (k + 1) := le_antisymm ((ht.2.trans hτS).trans hSms) hge
      have hms : T'.pl.manStart (k + 1) ≤ t₁ := by rw [← hteq]; exact (ht.2.trans hτS).trans hSt1
      have h := hslope_out hms
      rw [hX, one_mul] at h
      rw [hteq]; unfold Tower.TowerData.childZ; rw [h, div_self hψ0.ne']
  have hband : ∀ t ∈ Ioo (T.pl.t k) τ, 2.0987 * T'.pl.sigmaFlat (k - 1) ≤ ζ t ∧
      ζ t ≤ 2.6664 * T'.pl.sigmaFlat (k - 1) ∧
      0.99 * (T'.conjFactor (k - 1) t * T'.pl.Omega (k - 1) t) ≤ ζ t := by
    intro t ht
    have habs : |T'.pl.childZ k t| ≤ 1 := by
      have h1 := hzle1 t (Ioo_subset_Icc_self ht)
      have h2 := hzm1 t (Ioo_subset_Icc_self ht)
      rw [abs_le]; constructor <;> linarith
    obtain ⟨A, br, Rr, hζeq, hbr1, hbr2, hR, hAlo, hAhi, hσ0, hAeq, -⟩ :=
      hcore t ⟨ht.1, lt_of_lt_of_le ht.2 hτS⟩ (hpos t (Ioo_subset_Icc_self ht)) 1 le_rfl habs
    have hζt : ζ t = A * br + Rr := hζeq
    rw [hζt, ← hAeq]
    norm_num at hbr1 hbr2 hR
    exact chainR_drive_window_aux_arith _ A br Rr hAlo hAhi (by linarith) (by linarith)
        (hR.trans (by nlinarith [hσ0]))
  have hlin : ∀ c s : ℝ, HasDerivAt (fun x : ℝ ↦ c * x) c s := fun c s ↦ by cas
  have hlow := fun t ht ↦ Tower.WindowKit.window_transport_estimates_aux_mono
    (fun s ↦ T'.pl.childZ k s - 2.0987 * T'.pl.sigmaFlat (k - 1) * s) (fun s ↦
      ζ s - 2.0987 * T'.pl.sigmaFlat (k - 1)) (T.pl.t k) τ
    (hzc.sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ (hζd s hs).sub (hlin (2.0987 * T'.pl.sigmaFlat (k - 1)) s))
    (fun s hs ↦ by linarith [(hband s hs).1]) t ht
  have hzfacts : ∀ t ∈ Icc (T.pl.t k) τ, -1 ≤ T'.pl.childZ k t ∧ T'.pl.childZ k t ≤ 1 ∧
      2.0987 * T'.pl.sigmaFlat (k - 1) * (t - T.pl.t k) ≤ T'.pl.childZ k t + 1 := by
    intro t ht
    have h1 := hlow t ht
    simp only [hz0] at h1
    exact ⟨by linarith [hzm1 t ht], hzle1 t ht, by linarith⟩
  refine ⟨hzfacts, ?_⟩
  rcases eq_or_lt_of_le hτ.1 with hτeq | hτlt
  · rw [← hτeq, div_self (mul_pos (hpos _ ⟨le_rfl, hτ.1⟩) hy0).ne', Real.log_one, abs_zero,
      div_self hy0.ne', Real.log_one]; norm_num
  have hDhyp : ∀ t ∈ Ioo (T.pl.t k) τ,
      HasDerivAt (T'.pl.xiN (k + 1))
        (-(ContinuousLinearMap.adjoint (B0 t + (Dc t - B0 t))) (T'.pl.xiN (k + 1) t)) t ∧
      HasDerivAt (fun s ↦ T'.pl.xiN k s 1) (-((B0 t) (e 1)) 1 * T'.pl.xiN k t 1) t := by
    intro t ht
    have ht' : t ∈ Ioo (T.pl.t k) S := ⟨ht.1, lt_of_lt_of_le ht.2 hτS⟩
    obtain ⟨hvert, _, -⟩ := hfτ t (Ioo_subset_Icc_self ht)
    refine ⟨(hξat t ht').congr_deriv (by rw [add_sub_cancel]), ?_⟩
    have h1 := hcoord (hηat t ht') 1
    refine h1.congr_deriv ?_
    show (-(ContinuousLinearMap.adjoint (B0 t) (T'.pl.xiN k t))) 1 = _
    rw [PiLp.neg_apply, Tower.WindowKit.child_sweep_band_aux_adj,
        BoussinesqBlowup.inner_coord]
    have h0 : T'.pl.xiN k t 0 = 0 := by
      have := congrArg (fun v : R2 ↦ v 0) hvert; simp only [Fin.isValue, e, PiLp.smul_apply, ne_eq,
          zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne,
          smul_eq_mul, mul_zero] at this; exact this
    rw [h0]; ring
  have hKξ : ∀ t ∈ Icc (T.pl.t k) τ, ‖T'.pl.xiN (k + 1) t‖ ≤ 1.4143 * |T'.pl.xiN (k + 1) t 0| := by
    intro t ht
    have hξ0 := hpos t ht
    have hz1 := hzm1 t ht
    have hz2 := hzle1 t ht
    rw [hz t ht] at hz1 hz2
    have hξ1 : |T'.pl.xiN (k + 1) t 1| ≤ T'.pl.xiN (k + 1) t 0 := by
      rw [abs_le]; constructor
      · have := (le_div_iff₀ hξ0).1
            (by linarith : -1 ≤ T'.pl.xiN (k + 1) t 1 / T'.pl.xiN (k + 1) t 0); linarith
      · have := (div_le_iff₀ hξ0).1 hz2; linarith
    have hn := (Tower.WindowKit.child_sweep_band_aux_frame (T'.pl.xiN (k + 1) t)).2.2.2.2
    rw [abs_of_pos hξ0]
    have h1 : T'.pl.xiN (k + 1) t 1 ^ 2 ≤ T'.pl.xiN (k + 1) t 0 ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hξ1 2; rwa [sq_abs] at this
    have hsq : ‖T'.pl.xiN (k + 1) t‖ ^ 2 ≤ (1.4143 * T'.pl.xiN (k + 1) t 0) ^ 2 := by
      rw [hn, show (1.4143 * T'.pl.xiN (k + 1) t 0) ^ 2 =
          2.00024449 * T'.pl.xiN (k + 1) t 0 ^ 2 by ring]
      nlinarith [sq_nonneg (T'.pl.xiN (k + 1) t 0)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by norm_num) hξ0.le) two_ne_zero).1 hsq
  have hξ0' : 0 < T'.pl.xiN (k + 1) (T.pl.t k) 0 := hpos _ ⟨le_rfl, hτ.1⟩
  have hper : ∀ s ∈ Ioo (T.pl.t k) τ, ((B0 s) (e 0)) 1 = 0 ∧
      (-(1.457e-5 * T'.pl.sigmaFlat (k - 1)) ≤ -((B0 s) (e 1)) 1 ∧ -((B0 s) (e 1)) 1 ≤
        0.00316 * ζ s + 1.457e-5 * T'.pl.sigmaFlat (k - 1)) ∧
      |((B0 s) (e 0)) 0 + ((B0 s) (e 1)) 1| + ‖Dc s - B0 s‖ ≤
          1.003e-5 * T'.pl.sigmaFlat (k - 1) := by
    intro s hs
    have hs' : s ∈ Ioo (T.pl.t k) S := ⟨hs.1, lt_of_lt_of_le hs.2 hτS⟩
    have habs : |T'.pl.childZ k s| ≤ 1 := by
      have h1 := hzle1 s (Ioo_subset_Icc_self hs)
      have h2 := hzm1 s (Ioo_subset_Icc_self hs)
      rw [abs_le]; constructor <;> linarith
    obtain ⟨A, br, Rr, -, -, -, -, -, -, -, -, hhold, hEr, hEkB⟩ :=
      hcore s hs' (hpos s (Ioo_subset_Icc_self hs)) 1 le_rfl habs
    have hrate := chainR_drive_window_aux_rate K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
        Λnext aPrevNext c T' t₁ ts hD hrun
      hts hψk hSC hSJ hτk0 s hs' (B0 s) hEr (ζ s) (hband s hs).2.2
    refine ⟨hhold, hrate, ?_⟩
    have htr0 := (htr s ⟨hs.1, lt_of_lt_of_le hs'.2 hSts⟩).1
    have htr0' : |((B0 s) (e 0)) 0 + ((B0 s) (e 1)) 1| ≤ δE := htr0
    linarith [hδσ, hσpos]
  have hI5 := Tower.WindowKit.window_transport_estimates B0 (fun s ↦ Dc s - B0 s)
      (T'.pl.xiN (k + 1))
    (fun s ↦ T'.pl.xiN k s 1) (T'.pl.childZ k) ζ (T.pl.t k) τ 0.00316
      (1.457e-5 * T'.pl.sigmaFlat (k - 1)) (1.003e-5 * T'.pl.sigmaFlat (k - 1))
    1.4143 hξcτ hycτ hzc (fun s hs ↦ (hDhyp s hs).1) (fun s hs ↦ (hDhyp s hs).2) hζd
    (fun s hs ↦ (hper s hs).1) (fun s hs ↦ (hper s hs).2.1) (fun s hs ↦ (hper s hs).2.2) hKξ
    (by positivity) (by positivity) (by norm_num) hy0 hξ0'
  obtain ⟨-, -, hylo, hyhi, hprod⟩ := hI5 τ ⟨hτ.1, le_rfl⟩
  obtain ⟨-, hz2, hdur⟩ := hzfacts τ ⟨hτ.1, le_rfl⟩
  have hdur' : T'.pl.sigmaFlat (k - 1) * (τ - T.pl.t k) ≤ 0.953 := by linarith
  have hσdt := mul_nonneg hσpos.le (by linarith : (0 : ℝ) ≤ τ - T.pl.t k)
  rw [hz0] at hyhi
  refine ⟨hprod.trans (by linarith), by linarith, by linarith⟩

end Chain
end Tower
end EulerBlowup.Ring
