/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.HistoryDict

public import BoussinesqBlowup.Original.Evolution.MemberRuns
public import BoussinesqBlowup.Original.Evolution.TowerTimeSmooth
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The past of a local step

Collects what the local step needs from the history of a partial run of stage `k`. The history
satisfies the equations of `stage_path_smooth` on `[0, t₀]` (`local_step_aux_histRows`), and on
`[T.t k, t₀]` the stirrer angle has derivative `Fψ` with the stage law `lawU`, also at the phase
switches (`local_step_aux_lawIdent`). At the start of a stage the new solution follows the stored
stirrer angle for a short while (`local_step_aux_join`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer ReducedSystem

/-- The base vorticity of a tower obeys `Ω₀' = κ A₀ sin ψ` within `[0, b]` when the stirrer angle is
continuous there. -/
private theorem local_step_aux_histRows_aux_Om0W {κ : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData κ Pr) (b t : ℝ)
    (hψ : ContinuousOn T'.ψ (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt T'.Om0 (κ * T'.base.A0 * Real.sin (T'.ψ t)) (Icc 0 b) t := by
  unfold Tower.TowerData.Om0
  have hc : ContinuousOn (fun τ ↦ Real.sin (T'.ψ τ)) (Icc 0 b) :=
    Real.continuous_sin.comp_continuousOn hψ
  have : Fact (t ∈ Icc 0 b) := ⟨ht⟩
  have h := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := t)
    ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (s := Icc 0 b) (t := Icc 0 b)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc.continuousWithinAt ht)
  exact h.const_mul _

/-- A stirrer angle that is smooth on `[0, t₀]` and differentiable at `t₀` has derivative `deriv ψ`
within `[0, t₀]` at every point. -/
private theorem local_step_aux_histRows_aux_psi {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr)
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hcd : ContDiffOn ℝ ∞ T'.ψ (Icc 0 t₀)) (hend : DifferentiableAt ℝ T'.ψ t₀) (hB : T'.BaseOK) :
    ∀ t ∈ Icc 0 t₀, HasDerivWithinAt T'.ψ (deriv T'.ψ t) (Icc 0 t₀) t := by
  intro t ht
  have hU : UniqueDiffOn ℝ (Icc 0 t₀) := uniqueDiffOn_Icc ht₀
  have hdw : HasDerivWithinAt T'.ψ (derivWithin T'.ψ (Icc 0 t₀) t) (Icc 0 t₀) t :=
    ((hcd.differentiableOn (by simp)) t ht).hasDerivWithinAt
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    set w : ℝ := T'.base.firstFreeLength / Real.sqrt (κ * T'.base.A0) with hw
    have hwpos : 0 < w := by
      rw [hw]; refine div_pos T'.base.firstFreeLength_pos (Real.sqrt_pos.2 ?_);
          rw [hB.normalisation]; norm_num
    have hzero : ∀ s ∈ Icc 0 (min t₀ w), T'.ψ s = 0 :=
      fun s hs ↦ hB.free_window s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    have hev : T'.ψ =ᶠ[𝓝[Icc 0 t₀] 0] fun _ ↦ (0 : ℝ) := by
      have hmem : Icc 0 (min t₀ w) ∈ 𝓝[Icc 0 t₀] (0 : ℝ) :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Icc 0 t₀) (Iio_mem_nhds (lt_min ht₀ hwpos)))
          fun y hy ↦ ⟨hy.1.1, (le_min hy.1.2 (le_of_lt (lt_of_lt_of_le hy.2 (min_le_right _ _))))⟩
      exact Filter.eventually_of_mem hmem fun s hs ↦ hzero s hs
    have h0 : HasDerivWithinAt T'.ψ 0 (Icc 0 t₀) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Icc 0 t₀) (0 : ℝ)).congr_of_eventuallyEq hev
        (hzero 0 ⟨le_rfl, le_min ht₀.le hwpos.le⟩)
    have hd0 : deriv T'.ψ 0 = 0 := by
      by_cases hd : DifferentiableAt ℝ T'.ψ 0
      · exact (hU.uniqueDiffWithinAt (x := 0) ⟨le_rfl, ht₀.le⟩).eq_deriv _
            hd.hasDerivAt.hasDerivWithinAt h0
      · exact deriv_zero_of_not_differentiableAt hd
    rw [hd0]; exact h0
  · rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1
      rw [← hend.derivWithin (hU.uniqueDiffWithinAt ht)]; exact hdw
    · have hda : DifferentiableAt ℝ T'.ψ t :=
        (hcd.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds h0 h1)
      rw [← hda.derivWithin (hU.uniqueDiffWithinAt ht)]; exact hdw

/-- Under `StepFacts` the stage starts at a positive time. -/
theorem local_step_aux_histRows_aux_tkpos {κ : ℝ} {Pr : Profiles}
    {T T' : Tower.TowerData κ Pr}
    {k : ℕ} {βnext : ℝ}
    {c : Tower.ControlMember Tower.flatScheme} {Γ : StepConsts k} {t₀ : ℝ}
    (hSF : StepFacts T T' k βnext c t₀ Γ) :
    0 < T.t k := by
  have hFOK := hSF.frameOK
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Γ.box.Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have h1 := hSF.rampEnded
  have hN : 0 < T.N (k - 1) := by
    unfold Tower.TowerData.N
    split_ifs
    · exact hFOK.N0_pos
    · unfold LayerParams.N; exact Real.exp_pos _
  have hpos : 0 < T.t k - T.t (k - 1) := by nlinarith
  have h0 : 0 ≤ T.t (k - 1) := by
    have := (hFOK.tIn_mem k (by change k ≤ k + 1; omega)).1
    rw [hFtIn k (by omega)] at this
    exact this
  linarith

/-- The history of a partial run satisfies the equations of `stage_path_smooth` on `[0, t₀]`: the
stirrer angle has derivative `deriv ψ`, the base vorticity follows `κ A₀ sin ψ`, and each layer's
phase, flow and propagator follow their equations with the velocity `Unat`. -/
theorem local_step_aux_histRows {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ : ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₀) (hB' : T'.BaseOK)
    (hSF : StepFactsCore T T' k βnext c t₀ Γ)
    (ht₀0 : 0 < t₀) :
    (∀ t ∈ Icc 0 t₀, HasDerivWithinAt T'.ψ (deriv T'.ψ t) (Icc 0 t₀) t) ∧
    (∀ t ∈ Icc 0 t₀, HasDerivWithinAt
      (Om0Of (frameOf T k βnext Γ.box.Tera) (historyOf T T' k βnext Γ.box.Tera))
      (κ * (frameOf T k βnext Γ.box.Tera).base.A0 *
        Real.sin (ψOf (frameOf T k βnext Γ.box.Tera) (historyOf T T' k βnext Γ.box.Tera) t))
          (Icc 0 t₀) t) ∧
    (∀ i : Fin ((frameOf T k βnext Γ.box.Tera).k + 1),
      ∀ t ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀,
      HasDerivWithinAt (XtOf (frameOf T k βnext Γ.box.Tera) (historyOf T T' k βnext Γ.box.Tera) i)
        (Analysis.truncField ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
          ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
          (Unat (frameOf T k βnext Γ.box.Tera) κ Pr (deriv T'.ψ)
            (historyOf T T' k βnext Γ.box.Tera) (i.val + 1)) t
          (XtOf (frameOf T k βnext Γ.box.Tera) (historyOf T T' k βnext Γ.box.Tera) i t))
        (Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀) t ∧
      HasDerivWithinAt (YOf (frameOf T k βnext Γ.box.Tera) (historyOf T T' k βnext Γ.box.Tera) i)
        ((fderiv ℝ (Unat (frameOf T k βnext Γ.box.Tera) κ Pr (deriv T'.ψ)
          (historyOf T T' k βnext Γ.box.Tera) (i.val + 1) t) 0).comp
          (YOf (frameOf T k βnext Γ.box.Tera) (historyOf T T' k βnext Γ.box.Tera) i t))
        (Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀) t ∧
      HasDerivWithinAt (YROf (frameOf T k βnext Γ.box.Tera) (historyOf T T' k βnext Γ.box.Tera) i)
        (((bg0 (frameOf T k βnext Γ.box.Tera) κ Pr
          (historyOf T T' k βnext Γ.box.Tera) (i.val + 1)).sigma κ •
            ampGen
              (aCoef (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr
                (historyOf T T' k βnext Γ.box.Tera) (i.val + 1))
                (XtOf (frameOf T k βnext Γ.box.Tera) (historyOf T T' k βnext Γ.box.Tera) i) t)
              (bCoef (XtOf (frameOf T k βnext Γ.box.Tera)
                (historyOf T T' k βnext Γ.box.Tera) i) t)).comp
          (YROf (frameOf T k βnext Γ.box.Tera) (historyOf T T' k βnext Γ.box.Tera) i t))
        (Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀) t) := by
  set Z : ℝ → E (frameOf T k βnext Γ.box.Tera) := historyOf T T' k βnext Γ.box.Tera
  have hmem : ∀ s ∈ Icc 0 t₀, (historyOf T T' k βnext Γ.box.Tera) s ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ := fun s hs ↦
    hSF.mem s hs (mem_closedBall_self hSF.r_pos.le)
  have hT : t₀ ≤ Γ.box.Tera := by linarith [hSF.room, hSF.r_pos]
  have fields := run_solvesStage_aux_fields T T' k βnext Γ.box.Tera c t₀ Γ.R Γ.γ Γ.c Γ.r₀ hrun
      hB' hSF.frameOK hT
    hSF.tk_nonneg hSF.cont hmem hSF.histOK
  have hFOK := hSF.frameOK
  obtain ⟨hA, hβ, -, _, -, -, -, -, -, hcd, hends, -, -, hlayers⟩ := hrun
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Γ.box.Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  refine ⟨local_step_aux_histRows_aux_psi T' t₀ ht₀0 hcd hends.2.1 hB',
      fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · change HasDerivWithinAt T'.Om0 (κ * T.base.A0 * Real.sin (T'.ψ t)) (Icc 0 t₀) t
    rw [← hA.base]
    exact local_step_aux_histRows_aux_Om0W T' t₀ t hcd.continuousOn ht
  · have hik : i.val < k + 1 := i.isLt
    have him : i.val + 1 ≤ k + 1 := by omega
    -- Polynomial transport uses the degree equality, independently of its proof.
    refine (fun hM : (T'.P (i.val + 1)).M =
        ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M ↦ ?_)
      (run_solvesStage_aux_M T T' k βnext hA hβ _ him)
    · obtain ⟨Rk, hKin, -⟩ := hlayers (i.val + 1) (by omega) him
      have htIn : T'.tIn (i.val + 1) = T.tIn (i.val + 1) := by
        change T'.t (i.val + 1 - 1) = T.t (i.val + 1 - 1)
        exact (hA.times (i.val + 1 - 1) (by omega)).1
      have hFt : (frameOf T k βnext Γ.box.Tera).tIn (i.val + 1) = T.tIn (i.val + 1) := hFtIn _ him
      rw [hFt] at ht ⊢
      have hera : Icc (T'.bg (i.val + 1) t₀).tIn (T'.bg (i.val + 1) t₀).τ =
          Icc (T.tIn (i.val + 1)) t₀ := by
        change Icc (T'.tIn (i.val + 1)) t₀ = _; rw [htIn]
      have htera : t ∈ Icc (T'.tIn (i.val + 1)) t₀ := by rw [htIn]; exact ht
      have htin_era : T'.tIn (i.val + 1) ∈ Icc (T'.tIn (i.val + 1)) t₀ :=
        ⟨le_rfl, by rw [htIn]; exact ht.1.trans ht.2⟩
      have holder : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₀, ∀ x,
          T'.Thlt (i.val + 1) s' x =
            (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1)).Th s' x ∧
          (∑ j ∈ Finset.range (i.val + 1), T'.uL j s' x) =
            (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1)).U s' x := by
        intro s' hs' x
        obtain ⟨-, -, hThZ, hUZ, -⟩ :=
          fieldOf_succ (frameOf T k βnext Γ.box.Tera) κ Pr Z i.val i.isLt
        have hj : ∀ j ∈ Finset.range (i.val + 1), s' ∈ Icc (T.tIn j) t₀ := fun j hj ↦ by
          have hj' := Finset.mem_range.1 hj
          have := hFOK.tIn_mono j (i.val + 1) hj'.le
          rw [hFtIn j (by omega), hFt] at this
          exact ⟨this.trans hs'.1, hs'.2⟩
        refine ⟨?_, ?_⟩
        · rw [hThZ]
          exact Finset.sum_congr rfl fun j hjm ↦ by grind
        · rw [hUZ]
          exact Finset.sum_congr rfl fun j hjm ↦ by grind
      have hU : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₀, (T'.bg (i.val + 1) t₀).U s' =
          Unat (frameOf T k βnext Γ.box.Tera) κ Pr (deriv T'.ψ) Z (i.val + 1) s' := by
        intro s' hs'
        funext x
        change T'.Ult (i.val + 1) (min s' t₀) x = deriv T'.ψ s' • perpGrad Pr.H x +
            (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1)).U s' x
        rw [min_eq_left hs'.2, ← (holder s' hs' x).2]
        rfl
      have hXeq : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₀, XtOf (frameOf T k βnext Γ.box.Tera) Z i s' =
          hM ▸ Rk.Xt s' := by
        intro s' hs'
        have hsT : s' ∈ Icc (T'.tIn (i.val + 1)) t₀ := by rw [htIn]; exact hs'
        have hev : Analysis.Poly.eval (hM ▸ Rk.Xt s') = T'.X (i.val + 1) s' := by
          rw [(run_solvesStage_aux_castLinVec hM (Rk.Xt s')).2]; funext x; exact hKin.X_eq s' hsT x
        change Analysis.jet ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
            (T'.X (i.val + 1) (max s' (T.tIn (i.val + 1)))) = _
        rw [max_eq_left hs'.1, ← hev, Analysis.D3_1_jet_eval]
      have hX : HasDerivWithinAt (XtOf (frameOf T k βnext Γ.box.Tera) Z i)
          (Analysis.truncField ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
            ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
            (Unat (frameOf T k βnext Γ.box.Tera) κ Pr (deriv T'.ψ) Z (i.val + 1)) t
            (XtOf (frameOf T k βnext Γ.box.Tera) Z i t)) (Icc (T.tIn (i.val + 1)) t₀) t := by
        have h1 := (run_solvesStage_aux_castSolves hM _ _ Rk.Xt Rk.phase.solves) t (hera ▸ ht)
        rw [hera] at h1
        rw [hXeq t ht]
        have hval : Analysis.truncField ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
            ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M (T'.bg (i.val + 1) t₀).U t
            (hM ▸ Rk.Xt t) =
            Analysis.truncField ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
              ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
              (Unat (frameOf T k βnext Γ.box.Tera) κ Pr (deriv T'.ψ) Z (i.val + 1)) t
              (hM ▸ Rk.Xt t) := by
          unfold Analysis.truncField; rw [hU t ht]
        rw [← hval]
        exact h1.congr (fun s' hs' ↦ hXeq s' hs') (hXeq t ht)
      have hYeq : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₀, YOf (frameOf T k βnext Γ.box.Tera) Z i s' =
          Rk.Phi s' (T'.tIn (i.val + 1)) := by
        intro s' hs'
        have hsT : s' ∈ Icc (T'.tIn (i.val + 1)) t₀ := by rw [htIn]; exact hs'
        change T'.Phi (i.val + 1) (max s' (T.tIn (i.val + 1))) (T.tIn (i.val + 1)) = _
        rw [max_eq_left hs'.1, ← htIn, hKin.Phi_eq _ htin_era s' hsT]
      have hY : HasDerivWithinAt (YOf (frameOf T k βnext Γ.box.Tera) Z i)
          ((fderiv ℝ (Unat (frameOf T k βnext Γ.box.Tera) κ Pr (deriv T'.ψ) Z (i.val + 1) t) 0).comp
            (YOf (frameOf T k βnext Γ.box.Tera) Z i t)) (Icc (T.tIn (i.val + 1)) t₀) t := by
        have h1 := Rk.flow.eqn (T'.tIn (i.val + 1)) htin_era t htera
        rw [hera] at h1
        rw [hYeq t ht]
        have hval : ((T'.bg (i.val + 1) t₀).D t).comp (Rk.Phi t (T'.tIn (i.val + 1))) =
            (fderiv ℝ
              (Unat (frameOf T k βnext Γ.box.Tera) κ Pr (deriv T'.ψ) Z (i.val + 1) t) 0).comp
              (Rk.Phi t (T'.tIn (i.val + 1))) := by
          unfold Layer.Background.D; rw [hU t ht]
        rw [← hval]
        exact h1.congr (fun s' hs' ↦ hYeq s' hs') (hYeq t ht)
      have hYReq : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₀, YROf (frameOf T k βnext Γ.box.Tera) Z i s' =
          Rk.Rhat s' (T'.tIn (i.val + 1)) := by
        intro s' hs'
        have hsT : s' ∈ Icc (T'.tIn (i.val + 1)) t₀ := by rw [htIn]; exact hs'
        change T'.Rhat (i.val + 1) (max s' (T.tIn (i.val + 1))) (T.tIn (i.val + 1)) = _
        rw [max_eq_left hs'.1, ← htIn, hKin.Rhat_eq _ htin_era s' hsT]
      have hYR : HasDerivWithinAt (YROf (frameOf T k βnext Γ.box.Tera) Z i)
          (((bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1)).sigma κ •
            ampGen (aCoef (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1))
              (XtOf (frameOf T k βnext Γ.box.Tera) Z i) t)
              (bCoef (XtOf (frameOf T k βnext Γ.box.Tera) Z i) t)).comp (YROf
              (frameOf T k βnext Γ.box.Tera) Z i t))
          (Icc (T.tIn (i.val + 1)) t₀) t := by
        have h1 := Rk.prop.eqn (T'.tIn (i.val + 1)) htin_era t htera
        rw [hera] at h1
        rw [hYReq t ht]
        have hThs : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₀, (T'.bg (i.val + 1) t₀).Th s' =
            (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1)).Th s' :=
          fun s' hs' ↦ funext fun x ↦ by
            change T'.Thlt (i.val + 1) (min s' t₀) x =
                _; rw [min_eq_left hs'.2]; exact (holder s' hs' x).1
        have hG : ∀ s' ∈ Icc (T.tIn (i.val + 1)) t₀, (T'.bg (i.val + 1) t₀).G s' =
            (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1)).G s' :=
          fun s' hs' ↦ by unfold Layer.Background.G; rw [hThs s' hs']
        have hAf : (T'.bg (i.val + 1) t₀).Aflat =
            (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1)).Aflat := by
          change ‖(T'.bg (i.val + 1) t₀).G (T'.tIn (i.val + 1))‖ =
              ‖(bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1)).G
              ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1))‖
          rw [htIn, hFt, hG _ ⟨le_rfl, ht.1.trans ht.2⟩]
        have hxi : Layer.xiN Rk.Xt t = Layer.xiN (XtOf (frameOf T k βnext Γ.box.Tera) Z i) t := by
          change Analysis.Poly.linVec (Rk.Xt t) =
              Analysis.Poly.linVec (XtOf (frameOf T k βnext Γ.box.Tera) Z i t)
          rw [hXeq t ht, (run_solvesStage_aux_castLinVec hM (Rk.Xt t)).1]
        have hval :
            ((T'.bg (i.val + 1) t₀).sigma κ •
              ampGen (aCoef (T'.bg (i.val + 1) t₀) Rk.Xt t) (bCoef Rk.Xt t)).comp
            (Rk.Rhat t (T'.tIn (i.val + 1))) =
            ((bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1)).sigma κ •
              ampGen (aCoef (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1))
                (XtOf (frameOf T k βnext Γ.box.Tera) Z i) t)
                (bCoef (XtOf (frameOf T k βnext Γ.box.Tera) Z i) t)).comp
            (Rk.Rhat t (T'.tIn (i.val + 1))) := by
          unfold Layer.Background.sigma Layer.aCoef Layer.bCoef
          rw [hAf, hxi, hG t ht]
        rw [← hval]
        exact h1.congr (fun s' hs' ↦ hYReq s' hs') (hYReq t ht)
      exact ⟨hX, hY, hYR⟩

/-- The complement of three points is dense in `ℝ`. -/
private theorem local_step_aux_lawIdent_aux_dense3 (a b c : ℝ) :
    Dense ({a}ᶜ ∩ {b}ᶜ ∩ {c}ᶜ : Set ℝ) :=
  ((dense_compl_singleton a).inter_of_isOpen_right (dense_compl_singleton b)
    isOpen_compl_singleton).inter_of_isOpen_right
    (dense_compl_singleton c) isOpen_compl_singleton

/-- `[lo, hi]` lies in the closure of `(lo, hi)` minus three points. -/
private theorem local_step_aux_lawIdent_aux_closure {lo hi : ℝ} (hlt : lo < hi) (a b c : ℝ) :
    Icc lo hi ⊆ closure (Ioo lo hi ∩ ({a}ᶜ ∩ {b}ᶜ ∩ {c}ᶜ)) := by
  rw [← closure_Ioo hlt.ne]
  exact closure_minimal
      ((local_step_aux_lawIdent_aux_dense3 a b c).open_subset_closure_inter isOpen_Ioo)
      isClosed_closure

/-- If a path solves the tower equation at `t` and its first coordinate is the stirrer angle, then
`ψ'(t) = Fψ`. -/
private theorem local_step_aux_lawIdent_aux_fst {F : Frame} {κ : ℝ} {Pr : Profiles}
    {T' : Tower.TowerData κ Pr} (Z : ℝ → E F)
    (hZ : ∀ s, (Z s).1 = T'.ψ s) (φ : SteeringLaw F) {t : ℝ} (h : HasDerivAt Z (G F κ Pr φ t Z) t) :
    deriv T'.ψ t = Fψ F κ Pr φ Z t := by
  have h1 := h.hasFDerivAt.fst.hasDerivAt
  have heq : (fun s ↦ (Z s).1) = T'.ψ := funext hZ
  rw [heq] at h1
  rw [h1.deriv]
  simp [G]

/-- On `[T.t k, t₀]` the stirrer angle of a run that solves the stage equations has derivative `Fψ`
with the stage law `lawU`, at every time including the phase switches. -/
theorem local_step_aux_lawIdent {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k)
    (t₀ η : ℝ) (hη : 0 < η)
    (ht₀ : T.t k ≤ t₀)
    (hroom : t₀ + η ≤ Γ.box.Tera) (hrun : Tower.IsPartialRun T T' k c βnext t₀) (hB' : T'.BaseOK)
    (hSF : StepFactsCore T T' k βnext c t₀ Γ) (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd)
    (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (hpre : SolvesStagePre T T' k βnext c t₀ Γ) (hpost : SolvesStagePost T T' k βnext c t₀ Γ) :
    ∀ t ∈ Icc (T.t k) t₀, deriv T'.ψ t =
      Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd)
      (historyOf T T' k βnext Γ.box.Tera) t := by
  set F := frameOf T k βnext Γ.box.Tera
  set Z := historyOf T T' k βnext Γ.box.Tera
  have hZ1 : ∀ s, (Z s).1 = T'.ψ s := fun s ↦ rfl
  have hFOK := hSF.frameOK
  have hOK := hSF.boxOK
  have htk0 := hSF.tk_nonneg
  have ht₀era : t₀ ≤ Γ.box.Tera := by linarith [hSF.room, hSF.r_pos]
  have hmemZ : ∀ s ∈ Icc 0 t₀, Z s ∈ Region F Γ.R Γ.γ Γ.c Γ.r₀ := fun s hs ↦
    hSF.mem s hs (mem_closedBall_self hSF.r_pos.le)
  have hman_tk : T.t k < T'.manStart (k + 1) := hrun.2.2.2.2.1
  have hψC : ContDiffOn ℝ ∞ T'.ψ (Icc 0 t₀) := hrun.2.2.2.2.2.2.2.2.2.1
  have hends : DifferentiableAt ℝ T'.ψ (T.t k) ∧ DifferentiableAt ℝ T'.ψ t₀ ∧ deriv T'.ψ (T.t k) =
      -(T'.Strue k (T.t k)) :=
    hrun.2.2.2.2.2.2.2.2.2.2.1
  have hϖpd : 0 < pd.varpi := hOK.varpi.trans_le hpd.varpi.1
  have hDpd : ReducedSystem.u0 ≤ pd.D := by
    rw [hcons.D]
    have h1 : Tower.flatScheme.u0 ≤ c.D := c.lo
    rw [Tower.flatScheme.u0_eq] at h1
    change (1 / 5 : ℝ) ≤ c.D
    linarith
  have hphases := fun t z J ↦ lawU_eq_on_phases F pd hϖpd hsv hDpd t z J
  have hUW : ∀ t, t < pd.manStart → ∀ z J, lawU F pd t z J = lawW F t z J :=
    fun t ht z J ↦ (hphases t z J).1 ht
  rcases eq_or_lt_of_le ht₀ with heq0 | hlt0
  · intro t ht
    have htt : t = T.t k := le_antisymm (heq0 ▸ ht.2) ht.1
    subst htt
    have hfut : T.t k < pd.manStart := by
      have h := hcons.man_future (by rw [← heq0]; exact hman_tk)
      linarith
    rw [hends.2.2, run_solvesStage_aux_windowLawIcc T T' k βnext Γ.box.Tera c t₀ Γ.R Γ.γ Γ.c
        Γ.r₀ hrun hB' hFOK
      ht₀era htk0 hpre.cont hmemZ hSF.histOK (T.t k) ⟨le_rfl, ht₀⟩]
    unfold Fψ
    rw [hUW _ hfut]
  obtain ⟨RJ, hRJ0, -, hLM⟩ := tower_field F κ Pr Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFOK
  obtain ⟨Lφ, Mφ, -, -, hUreg⟩ :=
    lawU_reg F Γ.box hOK Γ.R Γ.γ Γ.c Γ.r₀ hFOK.R_nonneg hFOK.c_pos hRJ0
  obtain ⟨L, M, -, -, hfield⟩ := hLM Lφ Mφ
  have hFtIn : ∀ j, j ≤ k + 1 → F.tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ F.k + 1 → F.tIn j ≤ T.t k := fun j hj ↦ by
    have h := hFOK.tIn_mono j (k + 1) hj
    rw [hFtIn (k + 1) le_rfl] at h
    simpa [Tower.TowerData.tIn] using h
  have hHist : HistOK F κ Pr Z (T.t k) Γ.R := members_close_overTilt_aux_histOK F hSF.histOK htInk
  have hVF := hfield (lawU F pd) (hUreg pd hpd hsv) (T.t k) t₀ Z htk0 ht₀ ht₀era
    (hpre.cont.mono (Icc_subset_Icc_right ht₀)) (fun s hs ↦ hmemZ s ⟨hs.1, hs.2.trans ht₀⟩) hHist
  have hadm : Kit.VolterraAdm 0 (T.t k) t₀ Z (Region F Γ.R Γ.γ Γ.c Γ.r₀) Z :=
    ⟨fun _ _ ↦ rfl, hpre.cont, fun s hs ↦ hmemZ s ⟨htk0.trans hs.1, hs.2⟩⟩
  have hRcont : ContinuousOn (fun t ↦ Fψ F κ Pr (lawU F pd) Z t) (Icc (T.t k) t₀) :=
    continuous_fst.comp_continuousOn (hVF.cont Z hadm)
  have hdiff : ∀ t ∈ Icc (T.t k) t₀, DifferentiableAt ℝ T'.ψ t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact hends.1
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h']; exact hends.2.1
    exact (hψC.differentiableOn (by simp) t ⟨htk0.trans ht.1, ht.2⟩).differentiableAt
      (Icc_mem_nhds (htk0.trans_lt h) h')
  have hUD : UniqueDiffOn ℝ (Icc (0 : ℝ) t₀) := uniqueDiffOn_Icc (htk0.trans_lt hlt0)
  have hLcont : ContinuousOn (deriv T'.ψ) (Icc (T.t k) t₀) := by
    have h := hψC.continuousOn_derivWithin hUD (by simp)
    refine (h.mono (Icc_subset_Icc_left htk0)).congr fun t ht ↦ ?_
    exact ((hdiff t ht).hasDerivAt.hasDerivWithinAt.derivWithin
        (hUD t ⟨htk0.trans ht.1, ht.2⟩)).symm
  suffices key : ∃ a b d : ℝ, EqOn (deriv T'.ψ) (fun t ↦ Fψ F κ Pr (lawU F pd) Z t)
      (Ioo (T.t k) t₀ ∩ ({a}ᶜ ∩ {b}ᶜ ∩ {d}ᶜ)) by
    obtain ⟨a, b, d, hS⟩ := key
    exact hS.of_subset_closure hLcont hRcont (inter_subset_left.trans Ioo_subset_Icc_self)
      (local_step_aux_lawIdent_aux_closure hlt0 a b d)
  by_cases hms : T'.manStart (k + 1) ≤ t₀
  swap
  · push Not at hms
    refine ⟨t₀ + 1, t₀ + 1, t₀ + 1, fun t ht ↦ ?_⟩
    have ht' := ht.1
    have hrow := hpre.window t ⟨ht'.1, lt_min ht'.2 (ht'.2.trans hms)⟩
    rw [local_step_aux_lawIdent_aux_fst Z hZ1 _ hrow]
    have hfut : t < pd.manStart := by have := hcons.man_future hms; linarith [ht'.2]
    change Fψ F κ Pr (lawW F) Z t = Fψ F κ Pr (lawU F pd) Z t
    unfold Fψ; rw [hUW _ hfut]
  obtain ⟨-, ψref, pe, C, SD, -, -, hexc, hCψ⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 hms
  obtain ⟨sv', σv', hsv', hβlt, hβeq, hβder, -, -⟩ := hexc
  have hϖ : 0 < T'.varpiS k := hOK.varpi.trans_le (hSF.varpi hms).1
  have hne : T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≠ 0 := hϖ.ne'
  have hslow_of : ∀ s, T'.slow k (T'.ofSlow k s) = s := fun s ↦ by
    unfold Tower.TowerData.slow Tower.TowerData.ofSlow Tower.TowerData.varpiS
    rw [add_sub_cancel_left, mul_div_assoc', mul_div_cancel_left₀ _ hne]
  have hof_slow : ∀ t, T'.ofSlow k (T'.slow k t) = t := fun t ↦ by
    unfold Tower.TowerData.slow Tower.TowerData.ofSlow Tower.TowerData.varpiS
    rw [mul_div_cancel_left₀ _ hne]; ring
  have hslow_smono : ∀ a b, a < b → T'.slow k a < T'.slow k b := fun a b hab ↦ by
    unfold Tower.TowerData.slow; exact mul_lt_mul_of_pos_left (by linarith) hϖ
  have hofs_mono : ∀ a b, a ≤ b → T'.ofSlow k a ≤ T'.ofSlow k b := fun a b hab ↦ by
    unfold Tower.TowerData.ofSlow; have := div_le_div_of_nonneg_right hab hϖ.le; linarith
  have hslow_mono : ∀ a b, a ≤ b → T'.slow k a ≤ T'.slow k b := fun a b hab ↦ by
    unfold Tower.TowerData.slow; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hofs0 : T'.ofSlow k 0 = T'.manStart (k + 1) := by unfold Tower.TowerData.ofSlow; simp
  have hC : ∀ s ∈ Icc 0 (T'.slow k t₀), C s = T'.childC k (T'.ofSlow k s) := by grind
  set x' := T'.ofSlow k sv' with hx'
  set l' := T'.ofSlow k (sv' + c.D) with hl'
  have hmx : T'.manStart (k + 1) ≤ x' := by rw [hx', ← hofs0]; exact hofs_mono _ _ hsv'.le
  have hCrossed : x' ≤ t₀ → Crossed T' k sv' := fun hx ↦ by
    have hsvle : sv' ≤ T'.slow k t₀ := by rw [← hslow_of sv']; exact hslow_mono _ _ hx
    refine ⟨hsv', fun s hs ↦ ?_, ?_⟩
    · rw [← hC s ⟨hs.1, hs.2.le.trans hsvle⟩]; exact hβlt s hs
    · rw [← hC sv' ⟨hsv'.le, hsvle⟩]; exact hβeq
  have hSlope : x' ≤ t₀ → CrossSlope T' k sv' σv' := fun hx ↦ by
    have hsvle : sv' ≤ T'.slow k t₀ := by rw [← hslow_of sv']; exact hslow_mono _ _ hx
    unfold CrossSlope
    refine hβder.congr_of_eventuallyEq ?_ (by rw [hC sv' ⟨hsv'.le, hsvle⟩])
    have hmem : {s : ℝ | 0 < s} ∈ 𝓝[Iic sv'] sv' := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hsv')
    filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs'
    rw [hC s ⟨le_of_lt hs, (show s ≤ sv' from hs').trans hsvle⟩]
  have huncr : t₀ < x' → ∀ sv, Crossed T' k sv → t₀ < T'.ofSlow k sv := fun hx sv hcr ↦ by
    by_contra hle
    push Not at hle
    have hsvle : sv ≤ T'.slow k t₀ := by rw [← hslow_of sv]; exact hslow_mono _ _ hle
    have hlt : T'.slow k t₀ < sv' := by grind
    have h1 := hβlt sv ⟨hcr.1.le, hsvle.trans_lt hlt⟩
    rw [hC sv ⟨hcr.1.le, hsvle⟩] at h1
    exact absurd hcr.2.2 (ne_of_lt h1)
  have hpsi := hcons.psi0 hms
  have hvarpi := hcons.varpi hms
  have hmanb := hcons.man_begun hms
  refine ⟨T'.manStart (k + 1), x', l', fun t ht ↦ ?_⟩
  obtain ⟨ht', ⟨h1, h2⟩, h3⟩ := ht
  have h1 : t ≠ T'.manStart (k + 1) := h1
  have h2 : t ≠ x' := h2
  have h3 : t ≠ l' := h3
  rcases lt_or_gt_of_ne h1 with hw | hm
  · have hrow := hpre.window t ⟨ht'.1, lt_min ht'.2 hw⟩
    rw [local_step_aux_lawIdent_aux_fst Z hZ1 _ hrow]
    change Fψ F κ Pr (lawW F) Z t = Fψ F κ Pr (lawU F pd) Z t
    unfold Fψ; rw [hUW t (by rw [hmanb]; exact hw)]
  rcases lt_or_gt_of_ne h2 with hx | hx
  · have hte1 : T'.manStart (k + 1) ≤ min x' t₀ := le_min hmx hms
    have hnc : ∀ s ∈ Ico 0 (T'.slow k (min x' t₀)),
        overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) < 1 := by
      intro s hs
      have hs1 : s < sv' := by
        have h := hslow_mono _ _ (min_le_left x' t₀); rw [hslow_of] at h; exact hs.2.trans_le h
      have hs2 : s ≤ T'.slow k t₀ := (hs.2.trans_le (hslow_mono _ _ (min_le_right x' t₀))).le
      rw [← hC s ⟨hs.1, hs2⟩]; exact hβlt s ⟨hs.1, hs1⟩
    have hrow := hpre.openLoop sv' σv' (min x' t₀) hte1 (min_le_right _ _) hnc t
        ⟨hm, lt_min hx ht'.2⟩
    rw [local_step_aux_lawIdent_aux_fst Z hZ1 _ hrow]
    change Fψ F κ Pr (lawO F _) Z t = Fψ F κ Pr (lawU F pd) Z t
    have htc : t < pd.tCross := by
      rcases le_or_gt x' t₀ with hxle | hxgt
      · rw [(hcons.crossed sv' σv' (hCrossed hxle) hxle (hSlope hxle)).1]; exact hx
      · have := hcons.uncrossed (huncr hxgt); linarith [ht'.2]
    unfold Fψ
    rw [(hphases t _ _).2.1 (by rw [hmanb]; exact hm) htc]
    simp only [lawO, phaseDataOf, hpsi, hvarpi, hmanb]
  have hxle : x' ≤ t₀ := (hx.trans ht'.2).le
  have hX := hCrossed hxle
  have hSl := hSlope hxle
  obtain ⟨htc, hsg⟩ := hcons.crossed sv' σv' hX hxle hSl
  have hD := hcons.D
  obtain ⟨hc1, hc2, hc3⟩ := hcons.clamps
  have hl'eq : pd.tCross + pd.D / pd.varpi = l' := by
    rw [htc, hD, hvarpi, hl']; unfold Tower.TowerData.ofSlow; ring
  rcases lt_or_gt_of_ne h3 with hl | hl
  · have hrow := hpost.overTilt sv' σv' hms hX hSl t ⟨hx, lt_min ht'.2 hl⟩
    rw [local_step_aux_lawIdent_aux_fst Z hZ1 _ hrow]
    change Fψ F κ Pr (lawV F _) Z t = Fψ F κ Pr (lawU F pd) Z t
    unfold Fψ
    rw [(hphases t _ _).2.2.1 (by rw [htc]; exact hx) (by rw [hl'eq]; exact hl)]
    simp only [lawV, dPu, dPC, clampC, Cdot, phaseDataOf, hpsi, hvarpi, htc, hsg, hD, hc1, hc2, hc3]
  · have hrow := hpost.hold sv' σv' hms hX hSl t ⟨hl, ht'.2⟩
    rw [local_step_aux_lawIdent_aux_fst Z hZ1 _ hrow]
    change Fψ F κ Pr (lawH F _) Z t = Fψ F κ Pr (lawU F pd) Z t
    unfold Fψ
    rw [(hphases t _ _).2.2.2 (by rw [hl'eq]; exact hl)]
    simp only [lawH, dHold, clampC, Cdot, phaseDataOf, hpsi, hc1, hc2, hc3]

/-- Two steering laws that agree at time `t` give the same tower field at `t`. -/
private theorem local_step_aux_join_aux_Gcongr (F : Frame) {κ : ℝ} {Pr : Profiles}
    (φ₁ φ₂ : SteeringLaw F)
    (t : ℝ) (Z : ℝ → E F)
    (h : ∀ z J, φ₁ t z J = φ₂ t z J) : G F κ Pr φ₁ t Z = G F κ Pr φ₂ t Z := by
  have hF : Fψ F κ Pr φ₁ Z t = Fψ F κ Pr φ₂ Z t := h _ _
  have hU : ∀ n, Ufull F κ Pr φ₁ Z n t = Ufull F κ Pr φ₂ Z n t := fun n ↦ by
    funext x; change Fψ F κ Pr φ₁ Z t • perpGrad Pr.H x + _ =
        Fψ F κ Pr φ₂ Z t • perpGrad Pr.H x + _; rw [hF]
  unfold G
  refine Prod.ext hF (Prod.ext rfl (funext fun i ↦ Prod.ext ?_ (Prod.ext ?_ rfl)))
  · change Analysis.truncField _ _ (Ufull F κ Pr φ₁ Z (i.val + 1)) t _ =
        Analysis.truncField _ _ (Ufull F κ Pr φ₂ Z (i.val + 1)) t _
    unfold Analysis.truncField; rw [hU]
  · change (fderiv ℝ (Ufull F κ Pr φ₁ Z (i.val + 1) t) 0).comp _ =
        (fderiv ℝ (Ufull F κ Pr φ₂ Z (i.val + 1) t) 0).comp _
    rw [hU]

/-- At the start of stage `k`, a path pinned to the stored stirrer angle, base and lower layers of
the previous stage solves the lower rows of the tower equation with the window law. -/
private theorem local_step_aux_join_aux_selfRows {κ : ℝ} {Pr : Profiles}
    (T : Tower.TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (βnext Tera : ℝ) (c₀ : Tower.ControlMember Tower.flatScheme) (β₀ εs T₁ R γ cc : ℝ)
    (r₀ : Fin (k + 1) → ℝ)
    (hrun0 : Tower.IsPartialRun T T (k - 1) c₀ β₀ (T.t k + εs)) (hB : T.BaseOK)
    (hwin : ∀ t' ∈ Icc (T.t k) (T.t k + εs),
      HasDerivWithinAt T.ψ (-(T.Strue k t')) (Icc (T.t k) (T.t k + εs)) t')
    (hcd : ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t k + εs)))
    (hFOK : FrameOK (frameOf T k βnext Tera) κ Tera R γ cc r₀) (hT₁ : T.t k < T₁)
    (hT₁' : T₁ ≤ T.t k + εs)
    (hTera : T₁ ≤ Tera) (htk : 0 ≤ T.t k)
    (h V : ℝ → E (frameOf T k βnext Tera)) (hh : ContinuousOn h (Icc 0 (T.t k)))
    (hhR : ∀ s ∈ Icc 0 (T.t k), h s ∈ Region (frameOf T k βnext Tera) R γ cc r₀)
    (hH : HistOK (frameOf T k βnext Tera) κ Pr h (T.t k) R)
    (hV : Kit.VolterraAdm 0 (T.t k) T₁ h (Region (frameOf T k βnext Tera) R γ cc r₀) V)
    (hpin : ∀ s ∈ Icc 0 T₁, (V s).1 = T.ψ s ∧ (V s).2.1 = T.Om0 s ∧
      ∀ i : Fin ((frameOf T k βnext Tera).k + 1), i.val + 1 ≤ (frameOf T k βnext Tera).k →
        (V s).2.2 i =
          (Analysis.jet ((frameOf T k βnext Tera).P (i.val + 1)).M
            (T.X (i.val + 1) (max s (T.tIn (i.val + 1)))),
          T.Phi (i.val + 1) (max s (T.tIn (i.val + 1))) (T.tIn (i.val + 1)),
          T.Rhat (i.val + 1) (max s (T.tIn (i.val + 1))) (T.tIn (i.val + 1)))) :
    ∀ t ∈ Ioo (T.t k) T₁,
      HasDerivAt (fun s ↦ (V s).1)
        (G (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera)) t V).1 t ∧
      HasDerivAt (fun s ↦ (V s).2.1)
        (G (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera)) t V).2.1 t ∧
      ∀ i : Fin ((frameOf T k βnext Tera).k + 1), i.val + 1 ≤ (frameOf T k βnext Tera).k →
        HasDerivAt (fun s ↦ (V s).2.2 i)
          ((G (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera)) t V).2.2 i) t := by
  have hFk : (frameOf T k βnext Tera).k = k := rfl
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have hFP : ∀ m, 1 ≤ m → m ≤ (frameOf T k βnext Tera).k → (frameOf T k βnext Tera).P m = T.P m :=
    fun m _ hm ↦ by
    change Pnorm T k βnext m = T.P m; unfold Pnorm; rw [ite_eq_left (show m ≤ k from hm)]
  have htkk : T.tIn (k + 1) = T.t k := by change T.t (k + 1 - 1) = T.t k; rw [Nat.add_sub_cancel]
  have hTle : ∀ j, j ≤ k + 1 → T.tIn j ≤ T.t k := fun j hj ↦ by
    have := hFOK.tIn_mono j (k + 1) hj; rwa [hFtIn j hj, hFtIn (k + 1) le_rfl, htkk] at this
  have hT0 : ∀ j, j ≤ k + 1 → 0 ≤ T.tIn j := fun j hj ↦ by
    have := (hFOK.tIn_mem j hj).1; rwa [hFtIn j hj] at this
  have hT₁0 : 0 < T₁ := htk.trans_lt hT₁
  have hmonoT : MonotoneOn T.t {i | i ≤ k - 1} := by
    intro i hi j hj hij
    have h := hFOK.tIn_mono (i + 1) (j + 1) (by omega)
    rw [hFtIn (i + 1) (by simp at hi; omega), hFtIn (j + 1) (by simp at hj; omega)] at h
    have h' := h; simp only [Tower.TowerData.tIn, Nat.add_sub_cancel] at h'; exact h'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hends0, -, -, -⟩ := id hrun0
  have hdiff : DifferentiableAt ℝ T.ψ T₁ := by
    rcases eq_or_lt_of_le hT₁' with h | h
    · exact h ▸ hends0.2.1
    · exact ((hcd.differentiableOn (by simp)) T₁ ⟨hT₁0.le, hT₁'⟩).differentiableAt
          (Icc_mem_nhds hT₁0 h)
  have hrun1 := isPartialRun_restrict T T (k - 1) c₀ β₀ (T.t k + εs) T₁ hrun0 hmonoT
    ⟨show T.t (k - 1) ≤ T₁ from (hTle k (by omega)).trans hT₁.le, hT₁'⟩ hdiff
  obtain ⟨_, -, -, -, -, -, -, -, -, -, -, hkc1, -, hkin1⟩ := hrun1
  obtain ⟨Rb, -, hreg⟩ := tower_layers_reg (frameOf T k βnext Tera) κ Pr Tera R γ cc r₀ hFOK
  obtain ⟨-, -, -, hsmf, -, _⟩ := hreg (T.t k) T₁ h V htk hT₁.le hTera hh hhR hH hV
  have hHF := history_fields_upTo (frameOf T k βnext Tera) κ Pr T T₁ V k (Nat.le_succ k) hB rfl hFP
    (fun m _ hm ↦ by rw [hFtIn m (by omega)])
    (fun m _ hm ↦ by change T.frameAt (min m (k + 1)) = T.frameAt m; rw [min_eq_left (by omega)])
    (by rw [hFtIn 1 (by omega)]; exact hT0 1 (by omega)) hFOK.tIn_mono
    (fun m hm ↦ by rw [hFtIn m (by omega)]; exact (hTle m (by omega)).trans hT₁.le)
    (fun s hs ↦ (hpin s hs).1) (fun s hs ↦ (hpin s hs).2.1)
    (fun i hi s hs ↦ by rw [(hpin s hs).2.2 i hi, hFtIn (i.val + 1) (by omega)])
    (fun i hi s hs ↦ by rw [(hpin s hs).2.2 i hi, hFtIn (i.val + 1) (by omega)])
    (fun i hi s hs ↦ by rw [(hpin s hs).2.2 i hi, hFtIn (i.val + 1) (by omega)])
    (fun m hm1 hm _ ↦ hkin1 m hm1 (by omega))
    (fun m hm1 hm _ s hs t' ht' ↦ (hkc1 m hm1 (by omega)).2.2 s hs t' ht')
    (fun i _ _ s hs ↦ ⟨(hsmf i s hs).2.1, (hsmf i s hs).2.2⟩)
  have hfld : ∀ i, i < k → ∀ s ∈ Icc (T.t k) T₁,
      (fieldOf (frameOf T k βnext Tera) κ Pr V i).u s = T.uL i s := by
    intro i hi s hs
    have hs0 : 0 ≤ s := htk.trans hs.1
    rcases i with _ | j
    · exact (baseLF_eq_base (frameOf T k βnext Tera) κ Pr T V hB rfl s hs0 (hpin s ⟨hs0, hs.2⟩).1
          (hpin s ⟨hs0, hs.2⟩).2.1).2.2
    · exact ((hHF j (by omega)).2 (by change j + 1 ≤ k; omega) s
        ⟨by rw [hFtIn (j + 1) (by omega)]; exact (hTle (j + 1) (by omega)).trans hs.1, hs.2⟩).2.2
  have hM1 : ∀ m, 1 ≤ (Pnorm T k βnext m).M := fun m ↦ reg_solOp_size_aux_M _
  have hparent : ∀ t ∈ Icc (T.t k) T₁, parentXi (frameOf T k βnext Tera) (V t) = T.xiN k t := by
    intro t ht
    have ht0 : 0 ≤ t := htk.trans ht.1
    have hi : (⟨k - 1, by omega⟩ : Fin (k + 1)).val + 1 ≤ (frameOf T k βnext Tera).k := by
      change k - 1 + 1 ≤ k; omega
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    unfold parentXi
    rw [dite_eq_right (show ¬ (frameOf T k βnext Tera).k = 0 by change ¬ k = 0; omega)]
    have hcomp := congrArg Prod.fst ((hpin t ⟨ht0, ht.2⟩).2.2 ⟨k - 1, by omega⟩ hi)
    simp only [hk1] at hcomp
    rw [show (⟨(frameOf T k βnext Tera).k - 1, _⟩ : Fin ((frameOf T k βnext Tera).k + 1)) =
        ⟨k - 1, by omega⟩ from rfl, hcomp,
      max_eq_left ((hTle k (by omega)).trans ht.1)]
    change Analysis.Poly.linVec (Analysis.jet (Pnorm T k βnext (k - 1 + 1)).M (T.X k t)) = T.xiN k t
    rw [historyOf_reads_aux_linVec_jet (hM1 (k - 1 + 1))]
    unfold Tower.TowerData.xiN; rw [ite_eq_right (by omega)]
  have hdψ : ∀ t ∈ Ioo (T.t k) T₁, HasDerivAt T.ψ (-(T.Strue k t)) t := fun t ht ↦
    (hwin t ⟨ht.1.le, ht.2.le.trans hT₁'⟩).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hT₁'))
  have hwinId : ∀ t ∈ Ioo (T.t k) T₁,
      Fψ (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera)) V t = -(T.Strue k t) ∧
      deriv T.ψ t = -(T.Strue k t) := by
    intro t ht
    have htc : t ∈ Icc (T.t k) T₁ := ⟨ht.1.le, ht.2.le⟩
    refine ⟨?_, (hdψ t ht).deriv⟩
    have hdiffu : ∀ i, i < k →
        DifferentiableAt ℝ ((fieldOf (frameOf T k βnext Tera) κ Pr V i).u t) 0 := by
      intro i hi
      have hUsm : ∀ n, n + 1 ≤ k + 1 →
          ContDiff ℝ ∞ ((bg0 (frameOf T k βnext Tera) κ Pr V (n + 1)).U t) := fun n hn ↦
        contDiff_euclidean.2 (hsmf ⟨n, by omega⟩ t
          ⟨by rw [hFtIn (n + 1) hn]; exact (hTle _ hn).trans htc.1, htc.2⟩).2.1
      have hcd : ContDiff ℝ ∞ ((fieldOf (frameOf T k βnext Tera) κ Pr V i).u t) := by
        have hUi1 := (fieldOf_succ (frameOf T k βnext Tera) κ Pr V i (by omega)).2.2.2.1
        rcases i with _ | j
        · have : (fieldOf (frameOf T k βnext Tera) κ Pr V 0).u t =
              (bg0 (frameOf T k βnext Tera) κ Pr V 1).U t := by
            funext x; rw [hUi1 t x, Finset.sum_range_one]
          rw [this]; exact hUsm 0 (by omega)
        · have hUj := (fieldOf_succ (frameOf T k βnext Tera) κ Pr V j (by omega)).2.2.2.1
          have : (fieldOf (frameOf T k βnext Tera) κ Pr V (j + 1)).u t =
              fun x ↦ (bg0 (frameOf T k βnext Tera) κ Pr V (j + 1 + 1)).U t x -
                (bg0 (frameOf T k βnext Tera) κ Pr V (j + 1)).U t x := by
            funext x; rw [hUi1 t x, hUj t x, Finset.sum_range_succ];
                exact (add_sub_cancel_left _ _).symm
          rw [this]; exact (hUsm (j + 1) (by omega)).sub (hUsm j (by omega))
      exact (hcd.differentiable (by simp)).differentiableAt
    have hD : ∀ v, (T.bg k t).D t v =
        deriv T.ψ t • perp v + ∑ i ∈ Finset.range k,
          fderiv ℝ ((fieldOf (frameOf T k βnext Tera) κ Pr V i).u t) 0 v := by
      intro v
      simp only [Background.D, Tower.TowerData.bg, min_self]
      have hUeq : T.Ult k t = fun x ↦ deriv T.ψ t • perpGrad Pr.H x +
          ∑ i ∈ Finset.range k, (fieldOf (frameOf T k βnext Tera) κ Pr V i).u t x := by
        funext x
        change T.uSt t x + ∑ i ∈ Finset.range k, T.uL i t x = _
        unfold Tower.TowerData.uSt
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hfld i (Finset.mem_range.1 hi) t htc]
      rw [hUeq]
      exact local_step_repack_core_aux_fderivU Pr (deriv T.ψ t) k (fun i ↦
          (fieldOf (frameOf T k βnext Tera) κ Pr V i).u t)
        (fun i hi ↦ hdiffu i (Finset.mem_range.1 hi)) v
    have hsum := local_step_repack_core_aux_sumOlder (frameOf T k βnext Tera)
        (siteGrads (frameOf T k βnext Tera) κ Pr V t)
      (fun i ↦ fderiv ℝ ((fieldOf (frameOf T k βnext Tera) κ Pr V i).u t) 0) (fun j _ ↦ rfl)
    unfold Fψ lawW lawWdir
    rw [hparent t htc, hsum, sum_apply]
    unfold Tower.TowerData.Strue Tower.TowerData.Dlt
    rw [hD, add_sub_cancel_left, neg_div, neg_neg]
    rfl
  intro t ht
  have htc : t ∈ Icc (T.t k) T₁ := ⟨ht.1.le, ht.2.le⟩
  have ht0 : 0 < t := htk.trans_lt ht.1
  have hnhds : Icc 0 T₁ ∈ 𝓝 t := Icc_mem_nhds ht0 ht.2
  obtain ⟨hFψv, hdv⟩ := hwinId t ht
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · have hev : (fun s ↦ (V s).1) =ᶠ[𝓝 t] T.ψ := Filter.eventually_of_mem hnhds fun s hs ↦
        (hpin s hs).1
    change HasDerivAt (fun s ↦ (V s).1)
        (Fψ (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera)) V t) t
    rw [hFψv]; exact (hdψ t ht).congr_of_eventuallyEq hev
  · have hev : (fun s ↦ (V s).2.1) =ᶠ[𝓝 t] T.Om0 := Filter.eventually_of_mem hnhds fun s hs ↦
        (hpin s hs).2.1
    change HasDerivAt (fun s ↦ (V s).2.1)
        (κ * (frameOf T k βnext Tera).base.A0 * Real.sin ((V t).1)) t
    rw [(hpin t ⟨ht0.le, ht.2.le⟩).1]
    have hW := local_step_aux_histRows_aux_Om0W T (T.t k + εs) t hcd.continuousOn
      ⟨ht0.le, ht.2.le.trans hT₁'⟩
    exact (hW.hasDerivAt (Icc_mem_nhds ht0 (ht.2.trans_le hT₁'))).congr_of_eventuallyEq hev
  · have hik : i.val + 1 ≤ k := hi
    have him : i.val + 1 ≤ k + 1 := by omega
    obtain ⟨Rk0, hKin0, -⟩ := hkin1 (i.val + 1) (by omega) (by omega)
    obtain ⟨Rk, hXe, hPhie, hRhate⟩ :=
      local_step_repack_core_aux_kinM T (i.val + 1) T₁ ((frameOf T k βnext Tera).P (i.val + 1)).M
      (congrArg LayerParams.M (hFP (i.val + 1) (by omega) hik).symm) Rk0 hKin0
    have htIn1 : T.tIn (i.val + 1) ≤ T.t k := hTle _ him
    have hera : ∀ s ∈ Icc (T.t k) T₁, s ∈ Icc (T.tIn (i.val + 1)) T₁ :=
      fun s hs ↦ ⟨htIn1.trans hs.1, hs.2⟩
    have htin_era : T.tIn (i.val + 1) ∈ Icc (T.tIn (i.val + 1)) T₁ := ⟨le_rfl, htIn1.trans hT₁.le⟩
    have hXfun : ∀ s ∈ Icc (T.tIn (i.val + 1)) T₁, T.X (i.val + 1) s =
        Analysis.Poly.eval (Rk.Xt s) :=
      fun s hs ↦ funext fun x ↦ (hXe s hs x).symm
    have hpin' : ∀ s ∈ Icc (T.t k) T₁, (V s).2.2 i =
        (Rk.Xt s, Rk.Phi s (T.tIn (i.val + 1)), Rk.Rhat s (T.tIn (i.val + 1))) := by
      intro s hs
      rw [(hpin s ⟨htk.trans hs.1, hs.2⟩).2.2 i hi, max_eq_left (htIn1.trans hs.1),
          hXfun s (hera s hs),
        Analysis.D3_1_jet_eval, ← hPhie _ htin_era s (hera s hs), ← hRhate _ htin_era s (hera s hs)]
    have hev : (fun s ↦ (V s).2.2 i) =ᶠ[𝓝 t]
        fun s ↦ (Rk.Xt s, Rk.Phi s (T.tIn (i.val + 1)), Rk.Rhat s (T.tIn (i.val + 1))) :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ hpin' s hs
    have hnh : Icc (T.bg (i.val + 1) T₁).tIn (T.bg (i.val + 1) T₁).τ ∈ 𝓝 t :=
      Icc_mem_nhds (htIn1.trans_lt ht.1) ht.2
    have htera : t ∈ Icc (T.bg (i.val + 1) T₁).tIn (T.bg (i.val + 1) T₁).τ := hera t htc
    have htF : t ∈ Icc ((frameOf T k βnext Tera).tIn (i.val + 1)) T₁ :=
      ⟨by rw [hFtIn _ him]; exact htIn1.trans htc.1, htc.2⟩
    have hbgt : (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1)).Th t = T.Thlt (i.val + 1) t ∧
        (fun x ↦ (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1)).U t x +
          deriv T.ψ t • perpGrad Pr.H x) = T.Ult (i.val + 1) t ∧
        (fun x ↦ (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1)).Om t x +
          deriv T.ψ t * lap Pr.H x) = T.Omlt (i.val + 1) t :=
      (hHF i.val hik).1 t htF
    have hUfull : Ufull (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera)) V (i.val + 1)
        t = (T.bg (i.val + 1) T₁).U t := by
      funext x
      change Fψ (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera)) V t •
          perpGrad Pr.H x +
          (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1)).U t x = T.Ult (i.val + 1) (min t T₁) x
      rw [min_eq_left ht.2.le, ← hbgt.2.1, hFψv, hdv, add_comm]
    have hj : HasDerivAt (fun s ↦ Rk.Xt s)
        (Analysis.truncField ((frameOf T k βnext Tera).P (i.val + 1)).M
          ((frameOf T k βnext Tera).P (i.val + 1)).M
        (Ufull (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera)) V (i.val + 1)) t
          (XtOf (frameOf T k βnext Tera) V i t)) t := by
      have h1 := (Rk.phase.solves t htera).hasDerivAt hnh
      rw [show XtOf (frameOf T k βnext Tera) V i t = Rk.Xt t from congrArg Prod.fst (hpin' t htc),
        local_step_repack_core_aux_truncField _ _ _ _ t _ hUfull]
      exact h1
    have hy : HasDerivAt (fun s ↦ Rk.Phi s (T.tIn (i.val + 1)))
        ((fderiv ℝ (Ufull (frameOf T k βnext Tera) κ Pr
          (lawW (frameOf T k βnext Tera)) V (i.val + 1) t) 0).comp
          (YOf (frameOf T k βnext Tera) V i t)) t := by
      have h1 := (Rk.flow.eqn (T.tIn (i.val + 1)) htin_era t htera).hasDerivAt hnh
      rw [show YOf (frameOf T k βnext Tera) V i t =
          Rk.Phi t (T.tIn (i.val + 1)) from congrArg (fun z ↦ z.2.1) (hpin' t htc), hUfull]
      exact h1
    have hr : HasDerivAt (fun s ↦ Rk.Rhat s (T.tIn (i.val + 1)))
        (((bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1))
            (XtOf (frameOf T k βnext Tera) V i) t)
            (bCoef (XtOf (frameOf T k βnext Tera) V i) t)).comp
          (YROf (frameOf T k βnext Tera) V i t)) t := by
      have h1 := (Rk.prop.eqn (T.tIn (i.val + 1)) htin_era t htera).hasDerivAt hnh
      have hTh0 : (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1)).Th
          (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1)).tIn =
          (T.bg (i.val + 1) T₁).Th (T.bg (i.val + 1) T₁).tIn := by
        have h0 := ((hHF i.val hik).1 (T.tIn (i.val + 1))
          ⟨by rw [hFtIn _ him], htIn1.trans hT₁.le⟩).1
        change (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1)).Th
            ((frameOf T k βnext Tera).tIn (i.val + 1)) =
            T.Thlt (i.val + 1) (min (T.tIn (i.val + 1)) T₁)
        rw [hFtIn _ him, h0, min_eq_left (htIn1.trans hT₁.le)]
      obtain ⟨hAf, hσ⟩ :=
        (local_step_repack_core_aux_bgG κ (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1))
            (T.bg (i.val + 1) T₁)).2 hTh0
      have hGt : (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1)).G t =
          (T.bg (i.val + 1) T₁).G t :=
        (local_step_repack_core_aux_bgG κ _ _).1 t (by
          rw [hbgt.1]; change _ = T.Thlt (i.val + 1) (min t T₁); rw [min_eq_left ht.2.le])
      obtain ⟨ha, hb⟩ :=
        local_step_repack_core_aux_coef (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1))
            (T.bg (i.val + 1) T₁)
        (XtOf (frameOf T k βnext Tera) V i) Rk.Xt t (congrArg Prod.fst (hpin' t htc)) hGt hAf
      rw [show YROf (frameOf T k βnext Tera) V i t =
          Rk.Rhat t (T.tIn (i.val + 1)) from congrArg (fun z ↦ z.2.2) (hpin' t htc), hσ, ha, hb]
      exact h1
    have hG : (G (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera)) t V).2.2 i =
        (Analysis.truncField ((frameOf T k βnext Tera).P (i.val + 1)).M
          ((frameOf T k βnext Tera).P (i.val + 1)).M
          (Ufull (frameOf T k βnext Tera) κ Pr (lawW (frameOf T k βnext Tera)) V (i.val + 1)) t
            (XtOf (frameOf T k βnext Tera) V i t),
        (fderiv ℝ (Ufull (frameOf T k βnext Tera) κ Pr
          (lawW (frameOf T k βnext Tera)) V (i.val + 1) t) 0).comp
          (YOf (frameOf T k βnext Tera) V i t),
        ((bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 (frameOf T k βnext Tera) κ Pr V (i.val + 1))
            (XtOf (frameOf T k βnext Tera) V i) t)
            (bCoef (XtOf (frameOf T k βnext Tera) V i) t)).comp
          (YROf (frameOf T k βnext Tera) V i t)) := rfl
    rw [hG]
    have hprod : HasDerivAt (fun s ↦
        (Rk.Xt s, Rk.Phi s (T.tIn (i.val + 1)), Rk.Rhat s (T.tIn (i.val + 1)))) _ t :=
      hj.prodMk (hy.prodMk hr)
    exact hprod.congr_of_eventuallyEq hev

/-- At the start of a stage the new solution follows the stored stirrer angle for a short while:
there is `ε > 0` with `(f t).1 = T.ψ t` on `[0, T.t k + ε]`. -/
theorem local_step_aux_join {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k)
    (t₀ η : ℝ) (hη : 0 < η)
    (ht₀ : t₀ = T.t k)
    (hroom : t₀ + η ≤ Γ.box.Tera) (hrun : Tower.IsPartialRun T T' k c βnext t₀)
    (hSF : StepFacts T T' k βnext c t₀ Γ) (hself : T.SelfRun k) (hB : T.BaseOK) (pd : PhaseData)
    (hpd : pd.InBox Γ.box) (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T k βnext Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + η) (historyOf T T' k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hode : ∀ t ∈ Icc t₀ (t₀ + η),
      HasDerivWithinAt f (G (frameOf T k βnext Γ.box.Tera) κ Pr
        (lawU (frameOf T k βnext Γ.box.Tera) pd) t f) (Icc t₀ (t₀ + η)) t) :
    ∃ ε > 0, T.t k + ε ≤ t₀ + η ∧ ∀ t ∈ Icc 0 (T.t k + ε), (f t).1 = T.ψ t := by
  subst ht₀
  have hk : 1 ≤ k := hSF.hk
  have hFOK := hSF.frameOK
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Γ.box.Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ k + 1 → T.tIn j ≤ T.t k := fun j hj ↦ by
    have := hFOK.tIn_mono j (k + 1) hj
    rw [hFtIn j hj, hFtIn (k + 1) le_rfl] at this
    exact this
  have htk0 : 0 ≤ T.t k := hSF.tk_nonneg
  obtain ⟨c₀, -, -, εs, hεs, hrun0, hcd0, hwin0⟩ := hself
  have hrun0' := hrun0
  have hA : T.AgreesUpTo T' k := hrun.1
  have htkm : T.t k < T'.manStart (k + 1) := hrun.2.2.2.2.1
  have hlow : ∀ s ∈ Icc 0 (T.t k),
      LowerEq (frameOf T k βnext Γ.box.Tera) ((historyOf T T k βnext Γ.box.Tera) s)
      ((historyOf T T' k βnext Γ.box.Tera) s) := by
    intro s hs
    have hψ : ∀ s' ≤ T.t k, T.ψ s' = T'.ψ s' := fun s' hs' ↦ (hA.control s' hs').symm
    refine ⟨hψ s hs.2, ?_, fun i hi ↦ ?_⟩
    · change T.Om0 s = T'.Om0 s
      unfold Tower.TowerData.Om0
      rw [hA.base, intervalIntegral.integral_congr fun τ hτ ↦ ?_]
      rw [uIcc_of_le hs.1] at hτ
      show Real.sin (T.ψ τ) = Real.sin (T'.ψ τ); rw [hψ τ (hτ.2.trans hs.2)]
    · have hik : i.val + 1 ≤ k := hi
      set s' : ℝ := max s (T.tIn (i.val + 1))
      have hs'le : s' ≤ T.t k := max_le hs.2 (htInk _ (by omega))
      obtain ⟨-, -, -, hX⟩ := hA.fields (i.val + 1) hik s' hs'le
      obtain ⟨hPh, hRh⟩ := hA.kin (i.val + 1) hik (T.tIn (i.val + 1)) (htInk _ (by omega)) s' hs'le
      change (Analysis.jet (Pnorm T k βnext (i.val + 1)).M (T.X (i.val + 1) s'),
          T.Phi (i.val + 1) s' (T.tIn (i.val + 1)),
          T.Rhat (i.val + 1) s' (T.tIn (i.val + 1))) =
        (Analysis.jet (Pnorm T k βnext (i.val + 1)).M (T'.X (i.val + 1) s'),
          T'.Phi (i.val + 1) s' (T.tIn (i.val + 1)),
          T'.Rhat (i.val + 1) s' (T.tIn (i.val + 1)))
      rw [hX, hPh, hRh]
  obtain ⟨-, -, -, _, -, -, -, -, -, -, -, hkin0, -, hlay0⟩ := hrun0'
  have hcψ : ContinuousOn T.ψ (Icc 0 (T.t k + εs)) := hcd0.continuousOn
  have hcOm : ContinuousOn T.Om0 (Icc 0 (T.t k + εs)) := fun s hs ↦
    (local_step_aux_histRows_aux_Om0W T _ s hcψ hs).continuousWithinAt
  have hcL : ∀ i : Fin ((frameOf T k βnext Γ.box.Tera).k + 1), i.val + 1 ≤
      (frameOf T k βnext Γ.box.Tera).k →
      ContinuousOn (fun s ↦ ((historyOf T T k βnext Γ.box.Tera) s).2.2 i) (Icc 0 (T.t k + εs)) := by
    intro i hi
    have hik : i.val + 1 ≤ k := hi
    have hM : (T.P (i.val + 1)).M = ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M := by
      change (T.P (i.val + 1)).M = (Pnorm T k βnext (i.val + 1)).M
      unfold Pnorm
      rw [ite_eq_left hik]
    obtain ⟨R, hK, -⟩ := hlay0 (i.val + 1) (by omega) (by omega)
    obtain ⟨hcP, hcR, -⟩ := hkin0 (i.val + 1) (by omega) (by omega)
    have htI : T.tIn (i.val + 1) ≤ T.t k + εs := (htInk _ (by omega)).trans (by linarith)
    have hmx : ContinuousOn (fun s : ℝ ↦ max s (T.tIn (i.val + 1))) (Icc 0 (T.t k + εs)) :=
      (continuous_id.max continuous_const).continuousOn
    have hmxI : MapsTo (fun s : ℝ ↦ max s (T.tIn (i.val + 1))) (Icc 0 (T.t k + εs))
        (Icc (T.tIn (i.val + 1)) (T.t k + εs)) := fun s hs ↦ ⟨le_max_right _ _, max_le hs.2 htI⟩
    have hXc : ContinuousOn (fun s' ↦ hM ▸ R.Xt s') (Icc (T.tIn (i.val + 1)) (T.t k + εs)) :=
      fun s' hs' ↦
      ((run_solvesStage_aux_castSolves hM _ _ R.Xt R.phase.solves) s' hs').continuousWithinAt
    have hXeq : ∀ s' ∈ Icc (T.tIn (i.val + 1)) (T.t k + εs),
        Analysis.jet ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M (T.X (i.val + 1) s') =
          hM ▸ R.Xt s' := by
      intro s' hs'
      have hev : Analysis.Poly.eval (hM ▸ R.Xt s') = T.X (i.val + 1) s' := by
        rw [(run_solvesStage_aux_castLinVec hM (R.Xt s')).2]; funext x; exact hK.X_eq s' hs' x
      rw [← hev, Analysis.D3_1_jet_eval]
    have h1 : ContinuousOn (fun s ↦
        Analysis.jet ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
        (T.X (i.val + 1) (max s (T.tIn (i.val + 1)))))
        (Icc 0 (T.t k + εs)) :=
      (hXc.comp hmx hmxI).congr fun s hs ↦ hXeq _ (hmxI hs)
    have hpair : ContinuousOn (fun s : ℝ ↦ ((max s (T.tIn (i.val + 1)), T.tIn (i.val + 1)) : ℝ × ℝ))
        (Icc 0 (T.t k + εs)) :=
      hmx.prodMk continuousOn_const
    have hpairI : MapsTo (fun s : ℝ ↦ ((max s (T.tIn (i.val + 1)), T.tIn (i.val + 1)) : ℝ × ℝ))
        (Icc 0 (T.t k + εs))
        (Icc (T.tIn (i.val + 1)) (T.t k + εs) ×ˢ Icc (T.tIn (i.val + 1)) (T.t k + εs)) :=
      fun s hs ↦ ⟨hmxI hs, ⟨le_rfl, htI⟩⟩
    have h2 := hcP.comp hpair hpairI
    have h3 := hcR.comp hpair hpairI
    exact h1.prodMk (h2.prodMk h3)
  set V : ℝ → E (frameOf T k βnext Γ.box.Tera) :=
    fun s ↦ lowerMerge (frameOf T k βnext Γ.box.Tera) ((historyOf T T k βnext Γ.box.Tera) s) (f s)
  have hVeq : ∀ s ∈ Icc 0 (T.t k), V s = (historyOf T T' k βnext Γ.box.Tera) s := by
    intro s hs
    obtain ⟨l1, l2, l3⟩ := hlow s hs
    have hf := hadm.hist s hs
    refine Prod.ext l1 (Prod.ext l2 (funext fun i ↦ ?_))
    change (if i.val + 1 ≤ (frameOf T k βnext Γ.box.Tera).k then
        ((historyOf T T k βnext Γ.box.Tera) s).2.2 i else (f s).2.2 i) = _
    split_ifs with hi
    · exact l3 i hi
    · rw [hf]
  have hT' : min εs η > 0 := lt_min hεs hη
  have hVc : ContinuousOn V (Icc 0 (T.t k + min εs η)) := by
    have hsub : Icc 0 (T.t k + min εs η) ⊆ Icc 0 (T.t k + εs) :=
      Icc_subset_Icc_right (by linarith [min_le_left εs η])
    have hsub' : Icc 0 (T.t k + min εs η) ⊆ Icc 0 (T.t k + η) :=
      Icc_subset_Icc_right (by linarith [min_le_right εs η])
    refine (hcψ.mono hsub).prodMk ((hcOm.mono hsub).prodMk (continuousOn_pi.2 fun i ↦ ?_))
    by_cases hi : i.val + 1 ≤ (frameOf T k βnext Γ.box.Tera).k
    · refine ((hcL i hi).mono hsub).congr fun s _ ↦ ?_
      show (if i.val + 1 ≤ (frameOf T k βnext Γ.box.Tera).k then
          ((historyOf T T k βnext Γ.box.Tera) s).2.2 i else (f s).2.2 i) = _; rw [ite_eq_left hi]
    · have hfc : ContinuousOn (fun s ↦ (f s).2.2 i) (Icc 0 (T.t k + η)) :=
        ((continuous_apply i).comp_continuousOn
          ((continuous_snd.comp continuous_snd).comp_continuousOn hadm.cont))
      refine (hfc.mono hsub').congr fun s _ ↦ ?_
      show (if i.val + 1 ≤ (frameOf T k βnext Γ.box.Tera).k then
          ((historyOf T T k βnext Γ.box.Tera) s).2.2 i else (f s).2.2 i) = _; rw [ite_eq_right hi]
  have hV0 : V (T.t k) = (historyOf T T' k βnext Γ.box.Tera) (T.t k) := hVeq _ ⟨htk0, le_rfl⟩
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ s ∈ Icc 0 (T.t k + min εs η), dist s (T.t k) < δ →
      dist (V s) (V (T.t k)) < Γ.r :=
    Metric.continuousWithinAt_iff.1 (hVc (T.t k) ⟨htk0, by linarith⟩) Γ.r hSF.r_pos
  set ε : ℝ := min (min εs η) δ / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεle : ε ≤ min εs η / 2 := by
    rw [hεdef]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεδ : ε < δ := by
    rw [hεdef]; linarith [min_le_right (min εs η) δ]
  have hεs : T.t k + ε ≤ T.t k + εs := by linarith [min_le_left εs η]
  have hεη : T.t k + ε ≤ T.t k + η := by linarith [min_le_right εs η]
  have hVadm : Kit.VolterraAdm 0 (T.t k) (T.t k + ε) (historyOf T T' k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) V := by
    refine ⟨hVeq, hVc.mono (Icc_subset_Icc_right (by linarith)), fun s hs ↦ ?_⟩
    have hd : dist (V s) (V (T.t k)) < Γ.r := hball s ⟨htk0.trans hs.1, by linarith [hs.2]⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])
    rw [hV0] at hd
    exact hSF.mem (T.t k) ⟨htk0, le_rfl⟩ (Metric.mem_closedBall.2 hd.le)
  have hϖ : 0 < pd.varpi := hSF.boxOK.varpi.trans_le hpd.varpi.1
  have hDu : ReducedSystem.u0 ≤ pd.D := by
    rw [hcons.D]
    have h1 := c.lo
    rw [Tower.flatScheme.u0_eq] at h1
    unfold ReducedSystem.u0; norm_num at h1 ⊢; linarith
  have hman : T.t k + η ≤ pd.manStart := hcons.man_future htkm
  have hZ' : ∀ t ∈ Ioo (T.t k) (T.t k + ε),
      HasDerivAt f (G (frameOf T k βnext Γ.box.Tera) κ Pr
        (lawW (frameOf T k βnext Γ.box.Tera)) t f) t := by
    intro t ht
    have ht' : t ∈ Icc (T.t k) (T.t k + η) := ⟨ht.1.le, ht.2.le.trans hεη⟩
    have h1 := (hode t ht').hasDerivAt (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hεη))
    rw [local_step_aux_join_aux_Gcongr (frameOf T k βnext Γ.box.Tera)
        (lawU (frameOf T k βnext Γ.box.Tera) pd) (lawW (frameOf T k βnext Γ.box.Tera)) t f
      (fun z J ↦ (lawU_eq_on_phases (frameOf T k βnext Γ.box.Tera) pd hϖ hsv hDu t z J).1
        (by linarith [ht.2, hman]))] at h1
    exact h1
  have hpin : ∀ s ∈ Icc 0 (T.t k + ε), (V s).1 = T.ψ s ∧ (V s).2.1 = T.Om0 s ∧
      ∀ i : Fin ((frameOf T k βnext Γ.box.Tera).k + 1), i.val + 1 ≤
        (frameOf T k βnext Γ.box.Tera).k →
        (V s).2.2 i =
          (Analysis.jet ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
            (T.X (i.val + 1) (max s (T.tIn (i.val + 1)))),
          T.Phi (i.val + 1) (max s (T.tIn (i.val + 1))) (T.tIn (i.val + 1)),
          T.Rhat (i.val + 1) (max s (T.tIn (i.val + 1))) (T.tIn (i.val + 1))) := by
    intro s _
    refine ⟨rfl, rfl, fun i hi ↦ ?_⟩
    change (if i.val + 1 ≤ (frameOf T k βnext Γ.box.Tera).k then
        ((historyOf T T k βnext Γ.box.Tera) s).2.2 i else (f s).2.2 i) = _
    rw [ite_eq_left hi]; rfl
  have hmem0 : ∀ s ∈ Icc 0 (T.t k), (historyOf T T' k βnext Γ.box.Tera) s ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ := fun s hs ↦
    hSF.mem s hs (mem_closedBall_self hSF.r_pos.le)
  have hrows := local_step_aux_join_aux_selfRows T k hk βnext Γ.box.Tera c₀ _ εs (T.t k + ε)
      Γ.R Γ.γ Γ.c Γ.r₀
    hrun0 hB hwin0 hcd0 hFOK (by linarith) hεs (hεη.trans hroom) htk0 _ V hSF.cont hmem0
      hSF.histOK hVadm hpin
  have hmerge : (fun s ↦ lowerMerge (frameOf T k βnext Γ.box.Tera) (V s) (f s)) = V := by
    funext s
    refine Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_))
    change (if i.val + 1 ≤ (frameOf T k βnext Γ.box.Tera).k then (V s).2.2 i else (f s).2.2 i) =
      (if i.val + 1 ≤ (frameOf T k βnext Γ.box.Tera).k then
        ((historyOf T T k βnext Γ.box.Tera) s).2.2 i else (f s).2.2 i)
    split_ifs with hi
    · change (if i.val + 1 ≤ (frameOf T k βnext Γ.box.Tera).k then
          ((historyOf T T k βnext Γ.box.Tera) s).2.2 i else (f s).2.2 i) = _; rw [ite_eq_left hi]
    · rfl
  have hfadm : Kit.VolterraAdm 0 (T.t k) (T.t k + ε) (historyOf T T' k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f :=
    hadm.mono hεη subset_rfl
  have hjoin := window_join (frameOf T k βnext Γ.box.Tera) κ Pr Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFOK
      (T.t k) (T.t k + ε) (historyOf T T' k βnext Γ.box.Tera) f V htk0
    (by linarith) (hεη.trans hroom) hSF.cont hmem0 hSF.histOK hfadm
      (by rw [hmerge]; exact hVadm) hZ'
    (fun t ht ↦ (hrows t ht).1) (fun t ht ↦ (hrows t ht).2.1) (fun i hi t ht ↦
      (hrows t ht).2.2 i hi)
  refine ⟨ε, hε, hεη, fun t ht ↦ ?_⟩
  exact (hjoin t ht).1.trans (hpin t ht).1

end Tower
end Evolution
end BoussinesqBlowup
