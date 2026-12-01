/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.Parity
import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.Evolution.LocalStep.History

/-!
# The local step of a stage

`local_step` continues a partial run of stage `k` for a short time. There is `δ > 0` such that a
partial run up to `t₀` whose history solves the stage equations (`SolvesStagePre`,
`SolvesStagePost`) extends to a partial run up to `t₀ + δ'` with `0 < δ' ≤ η ≤ δ`, agreeing with
the old run up to `t₀`. The step has the full length `η` or stops where the stage law changes
phase (`SwitchAt`).

The proof solves the tower equation with the stage law `lawU`, shows the stirrer angle of the
solution is smooth (`local_step_aux_smooth`, through `stage_path_smooth`), and uses the continuity
of the wave vectors, the coefficient `Cof` and the over-tilt along the path
(`local_step_aux_overTilt_cont`). The history rows, the law identification and the join with the
previous stage are in `BoussinesqBlowup.Evolution.LocalStep.History`.

## The step: the evolution

The sixth step of the construction writes the motion of a whole tower during a stage as one
Volterra equation for the state of all layers, and solves it for a short time. A state lists the
stirrer angle, the base vorticity and the phase, Jacobian and propagator of every layer; the
layers are rebuilt from the path of states by the recipe, and the tower field reads the
velocity gradients that drive the state.

### Main results of the step

* `BoussinesqBlowup.Evolution.Tower.tower_field`: for a frame passing `FrameOK` and every steering
  law satisfying `LawReg`, the tower field is a Volterra field with explicit constants on the
  region of states.
* `BoussinesqBlowup.Evolution.Tower.local_step`: there is `δ > 0` such that every partial run of a
  stage up to `t₀` with `BoussinesqBlowup.Evolution.Tower.StepFacts`, whose history solves the stage
  equations, extends to a partial run up to `t₀ + δ'` for any `0 < η ≤ δ` with `0 < δ' ≤ η`; the
  new run agrees with the old one up to `t₀`, and `δ' = η` or the stage law changes phase at
  `t₀ + δ'`.
* `BoussinesqBlowup.Evolution.Tower.cross_dichotomy`: up to any time after the manoeuvre start,
  either the over-tilt stays below `1` or the crossing has happened.
* `BoussinesqBlowup.Evolution.Tower.members_agree_preCrossing` and
  `BoussinesqBlowup.Evolution.Tower.members_close_overTilt`: two members of the family of stage
  runs agree up to the crossing, and after it their distance is at most a constant times the
  difference of their hump lengths.
* `BoussinesqBlowup.Evolution.layer_parity` and
  `BoussinesqBlowup.Evolution.Tower.solution_site_stagnation`: every layer is odd in temperature,
  even in vorticity and odd in velocity, so along a solution of the tower equation the full
  velocity vanishes at the origin.
* `BoussinesqBlowup.Evolution.Tower.history_fields` and
  `BoussinesqBlowup.Evolution.Tower.tower_timeSmooth`: the tower field reads back the layers of a
  recorded run, and it is `C^n` in time along a `C^n` path when the steering law is smooth.

### How the step works

The layers depend on the path of states only through the past (the raw recipe of
`BoussinesqBlowup.Layer.Regularity`), and they move by at most a constant times the distance of two
admissible paths, so the field is Lipschitz in the Volterra sense and the Volterra kit
`BoussinesqBlowup.Kit.Volterra` gives local solutions. The stage law
`BoussinesqBlowup.Evolution.Tower.lawU` steers the stirrer by phases: before the manoeuvre, during
it before the crossing, at the crossing when the over-tilt reaches `1`, and after it; the local step
is proved phase by phase (`BoussinesqBlowup.Evolution.Tower.local_step_repack`). Parity is proved
piece by piece through the Duhamel construction.

### Place in the proof

The step uses the layers (`BoussinesqBlowup/Layer/`), the tower data
(`BoussinesqBlowup/TowerData/`), the tower estimates (`BoussinesqBlowup/TowerEstimates/`) for the
reduced equations of a tower, and the reduced system (`BoussinesqBlowup/ReducedSystem/`). The stage
step iterates the local step to build the stage runs and compares its members, and the solution
uses the parity of the layers.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer ReducedSystem

/-- The stirrer angle of the local solution is smooth on `[0, t₀ + η]`, given the stage equations on
the past, smoothness across the start of the stage, and a trajectory that stays where `lawU` is
smooth. -/
theorem local_step_aux_smooth {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k)
    (t₀ η : ℝ) (hη : 0 < η)
    (ht₀ : T.t k ≤ t₀)
    (hroom : t₀ + η ≤ Γ.box.Tera) (hrun : Tower.IsPartialRun T T' k c βnext t₀) (hB' : T'.BaseOK)
    (hSF : StepFactsCore T T' k βnext c t₀ Γ) (ht₀0 : 0 < t₀)
    (hpre : SolvesStagePre T T' k βnext c t₀ Γ) (hpost : SolvesStagePost T T' k βnext c t₀ Γ)
    (pd : PhaseData)
    (hpd : pd.InBox Γ.box) (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T k βnext Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + η) (historyOf T T' k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hode : ∀ t ∈ Icc t₀ (t₀ + η),
      HasDerivWithinAt f (G (frameOf T k βnext Γ.box.Tera) κ Pr
        (lawU (frameOf T k βnext Γ.box.Tera) pd) t f) (Icc t₀ (t₀ + η)) t)
    (hjoin : t₀ = T.t k → ∃ ε > 0, T.t k + ε ≤ t₀ + η ∧
      ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (T.t k + ε)))
    (htraj : ∀ t ∈ Icc (T.t k) (t₀ + η),
      (slowOf pd t < svOf pd ∧ parentXi (frameOf T k βnext Γ.box.Tera) (f t) ≠ 0) ∨
      (pd.levFloor < level (frameOf T k βnext Γ.box.Tera) (f t) ∧
        pd.Cfloor < Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t) ∧
        Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t) < pd.Chi)) :
    ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + η)) := by
  set Z : ℝ → E (frameOf T k βnext Γ.box.Tera) := historyOf T T' k βnext Γ.box.Tera
  set tk := T.t k
  set T1 := t₀ + η with hT1
  have htk0 : 0 ≤ tk := hSF.tk_nonneg
  have hFOK : FrameOK (frameOf T k βnext Γ.box.Tera) κ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ := hSF.frameOK
  have hfZ : ∀ s ∈ Icc 0 t₀, f s = Z s := hadm.hist
  have hT1t : t₀ < T1 := by simp only [hT1]; linarith
  have hFtIn : ∀ m, m ≤ k + 1 → (frameOf T k βnext Γ.box.Tera).tIn m = T.tIn m := fun m hm ↦ by
    change T.tIn (min m (k + 1)) = T.tIn m; rw [min_eq_left hm]
  have htInle : ∀ m, m ≤ (frameOf T k βnext Γ.box.Tera).k + 1 →
      (frameOf T k βnext Γ.box.Tera).tIn m ≤ tk := fun m hm ↦ by
    have h := hFOK.tIn_mono m (k + 1) hm
    have e : (frameOf T k βnext Γ.box.Tera).tIn (k + 1) = tk := by rw [hFtIn (k + 1) le_rfl]; rfl
    rwa [e] at h
  have htIn0 : ∀ m, m ≤ (frameOf T k βnext Γ.box.Tera).k + 1 →
      0 ≤ (frameOf T k βnext Γ.box.Tera).tIn m := fun m hm ↦ (hFOK.tIn_mem m hm).1
  obtain ⟨hψH, hOmH, hrowsH⟩ := local_step_aux_histRows T T' k βnext c Γ t₀ hrun hB' hSF ht₀0
  have htrajZ : ∀ t ∈ Icc (T.t k) t₀,
      (slowOf pd t < svOf pd ∧ parentXi (frameOf T k βnext Γ.box.Tera) (Z t) ≠ 0) ∨
      (pd.levFloor < level (frameOf T k βnext Γ.box.Tera) (Z t) ∧
        pd.Cfloor < Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (Z t) ∧
        Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (Z t) < pd.Chi) := by
    intro t ht
    rw [← hfZ t ⟨htk0.trans ht.1, ht.2⟩]
    exact htraj t ⟨ht.1, ht.2.trans hT1t.le⟩
  have hlaw := local_step_aux_lawIdent T T' k βnext c Γ t₀ η hη ht₀ hroom hrun hB' hSF pd hpd hsv
      hcons hpre hpost
  have hψrun : ContDiffOn ℝ ∞ T'.ψ (Icc 0 t₀) := hrun.2.2.2.2.2.2.2.2.2.1
  have hprefix : ∃ ε > 0, tk + ε ≤ T1 ∧ ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (tk + ε)) := by
    rcases lt_or_eq_of_le ht₀ with hlt | heq
    · refine ⟨t₀ - tk, by linarith, by linarith, ?_⟩
      rw [show tk + (t₀ - tk) = t₀ by ring]
      exact hψrun.congr fun t ht ↦ by rw [hfZ t ht]; rfl
    · exact hjoin heq.symm
  obtain ⟨ε, hε, hεT, hψ0⟩ := hprefix
  have hlowEq : ∀ t ∈ Icc 0 t₀, ∀ s ∈ Icc 0 t, LowerEq (frameOf T k βnext Γ.box.Tera) (f s) (Z s) :=
    fun t ht s hs ↦ by
    rw [hfZ s ⟨hs.1, hs.2.trans ht.2⟩]; exact ⟨rfl, rfl, fun _ _ ↦ rfl⟩
  have hfields : ∀ n, n ≤ (frameOf T k βnext Γ.box.Tera).k →
      ∀ s ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn n) t₀,
      (fieldOf (frameOf T k βnext Γ.box.Tera) κ Pr f n).th s =
        (fieldOf (frameOf T k βnext Γ.box.Tera) κ Pr Z n).th s ∧
        (fieldOf (frameOf T k βnext Γ.box.Tera) κ Pr f n).om s =
        (fieldOf (frameOf T k βnext Γ.box.Tera) κ Pr Z n).om s ∧
      (fieldOf (frameOf T k βnext Γ.box.Tera) κ Pr f n).u s =
        (fieldOf (frameOf T k βnext Γ.box.Tera) κ Pr Z n).u s :=
    G_lower_congr_aux_fields (frameOf T k βnext Γ.box.Tera) κ Pr t₀ f Z htIn0 hFOK.tIn_mono
      (hlowEq t₀ ⟨htk0.trans ht₀, le_rfl⟩)
  have hJeq : ∀ t ∈ Icc tk t₀, siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t =
      siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr Z t := by
    intro t ht; funext i
    change fderiv ℝ ((fieldOf (frameOf T k βnext Γ.box.Tera) κ Pr f i.val).u t) 0 =
        fderiv ℝ ((fieldOf (frameOf T k βnext Γ.box.Tera) κ Pr Z i.val).u t) 0
    rw [(hfields i.val (Nat.lt_succ_iff.mp i.isLt) t
        ⟨(htInle i.val (by omega)).trans ht.1, ht.2⟩).2.2]
  have hFψeq : ∀ t ∈ Icc tk t₀,
      Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) Z t =
      Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f t := by
    intro t ht
    change lawU (frameOf T k βnext Γ.box.Tera) pd t (Z t)
        (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr Z t) =
        lawU (frameOf T k βnext Γ.box.Tera) pd t (f t)
        (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t)
    rw [hJeq t ht, hfZ t ⟨htk0.trans ht.1, ht.2⟩]
  have hkey : deriv T'.ψ t₀ =
      Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f t₀ := by
    rw [hlaw t₀ ⟨ht₀, le_rfl⟩, hFψeq t₀ ⟨ht₀, le_rfl⟩]
  set ψdot : ℝ → ℝ := fun t ↦
      if t ≤
      t₀ then
      deriv T'.ψ t else
       Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU
         (frameOf T k βnext Γ.box.Tera) pd) f t with hψdot
  have hUnatH : ∀ n, n ≤ (frameOf T k βnext Γ.box.Tera).k + 1 →
      ∀ s ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn n) t₀,
      Unat (frameOf T k βnext Γ.box.Tera) κ Pr ψdot f n s =
        Unat (frameOf T k βnext Γ.box.Tera) κ Pr (deriv T'.ψ) Z n s := by
    intro n hn s hs
    funext x
    simp only [Unat, hψdot, ite_eq_left hs.2]
    congr 1
    rcases n with _ | n
    · rfl
    · obtain ⟨-, -, -, hUf, -⟩ := fieldOf_succ (frameOf T k βnext Γ.box.Tera) κ Pr f n (by omega)
      obtain ⟨-, -, -, hUZ, -⟩ := fieldOf_succ (frameOf T k βnext Γ.box.Tera) κ Pr Z n (by omega)
      rw [hUf, hUZ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      exact congrFun
          ((hfields j (by omega) s ⟨(hFOK.tIn_mono j (n + 1) hj'.le).trans hs.1, hs.2⟩).2.2) x
  have hUfull : ∀ n, ∀ s ∈ Icc t₀ T1,
      Ufull (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f n s =
      Unat (frameOf T k βnext Γ.box.Tera) κ Pr ψdot f n s := by
    intro n s hs
    funext x
    change Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f s •
        perpGrad Pr.H x + _ = ψdot s • perpGrad Pr.H x + _
    congr 1
    simp only [hψdot]
    split_ifs with h
    · obtain rfl : s = t₀ := le_antisymm h hs.1
      rw [hkey]
    · rfl
  have hglue :
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : ℝ → V) (g' : ℝ → V) (a b d : ℝ),
      a ≤ b → b ≤ d → (∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t) →
      (∀ t ∈ Icc b d, HasDerivWithinAt g (g' t) (Icc b d) t) →
      ∀ t ∈ Icc a d, HasDerivWithinAt g (g' t) (Icc a d) t := by
    intro V _ _ g g' a b d hab hbd h1 h2 t ht
    rcases lt_trichotomy t b with hlt | rfl | hgt
    · have hmem : Icc a b ∈ 𝓝[Icc a d] t :=
        mem_of_superset (inter_mem_nhdsWithin (Icc a d) (Iio_mem_nhds hlt)) fun y hy ↦
          ⟨hy.1.1, hy.2.le⟩
      exact (h1 t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem
    · rw [← Icc_union_Icc_eq_Icc hab hbd]
      exact (h1 t ⟨hab, le_rfl⟩).union (h2 t ⟨le_rfl, hbd⟩)
    · have hmem : Icc b d ∈ 𝓝[Icc a d] t :=
        mem_of_superset (inter_mem_nhdsWithin (Icc a d) (Ioi_mem_nhds hgt)) fun y hy ↦
          ⟨hy.2.le, hy.1.2⟩
      exact (h2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hmem
  have hodeψ : ∀ t ∈ Icc t₀ T1,
      HasDerivWithinAt (fun s ↦ (f s).1)
      (Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f t)
      (Icc t₀ T1) t :=
    fun t ht ↦
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ((i : Fin ((frameOf T k βnext Γ.box.Tera).k + 1)) →
        Analysis.Poly (((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M) ×
        (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)))).hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)
  have hodeΩ : ∀ t ∈ Icc t₀ T1, HasDerivWithinAt (fun s ↦ (f s).2.1)
      (κ * (frameOf T k βnext Γ.box.Tera).base.A0 * Real.sin ((f t).1)) (Icc t₀ T1) t :=
    fun t ht ↦
      ((ContinuousLinearMap.fst ℝ ℝ ((i : Fin ((frameOf T k βnext Γ.box.Tera).k + 1)) →
        Analysis.Poly (((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M) ×
        (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ((i : Fin ((frameOf T k βnext Γ.box.Tera).k + 1)) →
        Analysis.Poly (((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M) ×
        (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))))).hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)
  have hψleft : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt (fun s ↦ (f s).1) (ψdot t) (Icc 0 t₀) t := by
    intro t ht
    have h := (hψH t ht).congr (fun s hs ↦ (by rw [hfZ s hs]; rfl : (f s).1 = T'.ψ s))
      (by show (f t).1 = T'.ψ t; rw [hfZ t ht]; rfl)
    simp only [hψdot, ite_eq_left ht.2]
    exact h
  have hψright : ∀ t ∈ Icc t₀ T1, HasDerivWithinAt (fun s ↦ (f s).1) (ψdot t) (Icc t₀ T1) t := by
    intro t ht
    simp only [hψdot]
    split_ifs with h
    · obtain rfl : t = t₀ := le_antisymm h ht.1
      rw [hkey]; exact hodeψ t ht
    · exact hodeψ t ht
  have hψdot' : ∀ t ∈ Icc 0 T1, HasDerivWithinAt (ψOf (frameOf T k βnext Γ.box.Tera) f) (ψdot t)
      (Icc 0 T1) t :=
    hglue (fun s ↦ (f s).1) ψdot 0 t₀ T1 (htk0.trans ht₀) hT1t.le hψleft hψright
  have hΩleft : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt (fun s ↦ (f s).2.1)
      (κ * (frameOf T k βnext Γ.box.Tera).base.A0 * Real.sin ((f t).1)) (Icc 0 t₀) t := by
    intro t ht
    have h := (hOmH t ht).congr (fun s hs ↦ by change (f s).2.1 = (Z s).2.1; rw [hfZ s hs])
      (by change (f t).2.1 = (Z t).2.1; rw [hfZ t ht])
    have e : ψOf (frameOf T k βnext Γ.box.Tera) Z t = (f t).1 := by
      change (Z t).1 = (f t).1; rw [hfZ t ht]
    rw [e] at h
    exact h
  have hOm' : ∀ t ∈ Icc 0 T1, HasDerivWithinAt (Om0Of (frameOf T k βnext Γ.box.Tera) f)
      (κ * (frameOf T k βnext Γ.box.Tera).base.A0 *
        Real.sin (ψOf (frameOf T k βnext Γ.box.Tera) f t)) (Icc 0 T1) t :=
    hglue (fun s ↦ (f s).2.1) (fun t ↦
      κ * (frameOf T k βnext Γ.box.Tera).base.A0 * Real.sin ((f t).1)) 0 t₀ T1
      (htk0.trans ht₀) hT1t.le
      hΩleft hodeΩ
  have hThEq : ∀ n, n ≤ (frameOf T k βnext Γ.box.Tera).k + 1 →
      ∀ s ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn n) t₀,
      (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f n).Th s =
        (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z n).Th s := by
    intro n hn s hs
    rcases n with _ | n
    · rfl
    · obtain ⟨-, -, hTf, -, -⟩ := fieldOf_succ (frameOf T k βnext Γ.box.Tera) κ Pr f n (by omega)
      obtain ⟨-, -, hTZ, -, -⟩ := fieldOf_succ (frameOf T k βnext Γ.box.Tera) κ Pr Z n (by omega)
      funext x
      rw [hTf, hTZ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      exact congrFun
          ((hfields j (by omega) s ⟨(hFOK.tIn_mono j (n + 1) hj'.le).trans hs.1, hs.2⟩).1) x
  have hGEq : ∀ n, n ≤ (frameOf T k βnext Γ.box.Tera).k + 1 →
      ∀ s ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn n) t₀,
      (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f n).G s =
      (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z n).G s :=
    fun n hn s hs ↦ by simp only [Layer.Background.G, hThEq n hn s hs]
  have hAfEq : ∀ n, n ≤ (frameOf T k βnext Γ.box.Tera).k + 1 →
      (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f n).Aflat =
      (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z n).Aflat := fun n hn ↦ by
    change ‖(bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f n).G
        ((frameOf T k βnext Γ.box.Tera).tIn n)‖ =
        ‖(bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z n).G ((frameOf T k βnext Γ.box.Tera).tIn n)‖
    rw [hGEq n hn ((frameOf T k βnext Γ.box.Tera).tIn n) ⟨le_rfl, (htInle n hn).trans ht₀⟩]
  have hodeL : ∀ i : Fin ((frameOf T k βnext Γ.box.Tera).k + 1), ∀ t ∈ Icc t₀ T1,
      HasDerivWithinAt (XtOf (frameOf T k βnext Γ.box.Tera) f i)
        (Analysis.truncField ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
          ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
          (Unat (frameOf T k βnext Γ.box.Tera) κ Pr ψdot f (i.val + 1)) t
            (XtOf (frameOf T k βnext Γ.box.Tera) f i t)) (Icc t₀ T1) t ∧
      HasDerivWithinAt (YOf (frameOf T k βnext Γ.box.Tera) f i)
        ((fderiv ℝ (Unat (frameOf T k βnext Γ.box.Tera) κ Pr ψdot f (i.val + 1) t) 0).comp
          (YOf (frameOf T k βnext Γ.box.Tera) f i t))
          (Icc t₀ T1) t ∧
      HasDerivWithinAt (YROf (frameOf T k βnext Γ.box.Tera) f i)
          (((bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f (i.val + 1)).sigma κ •
              ampGen (aCoef (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f (i.val + 1))
                (XtOf (frameOf T k βnext Γ.box.Tera) f i) t)
                (bCoef (XtOf (frameOf T k βnext Γ.box.Tera) f i) t)).comp (YROf
                (frameOf T k βnext Γ.box.Tera) f i t))
          (Icc t₀ T1) t := by
    intro i t ht
    set Pi : E (frameOf T k βnext Γ.box.Tera) →L[ℝ]
        (Analysis.Poly (((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M) ×
          (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)) :=
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun j : Fin ((frameOf T k βnext Γ.box.Tera).k + 1) ↦
          Analysis.Poly (((frameOf T k βnext Γ.box.Tera).P (j.val + 1)).M) ×
          (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)) i).comp
      ((ContinuousLinearMap.snd ℝ ℝ ((i : Fin ((frameOf T k βnext Γ.box.Tera).k + 1)) →
        Analysis.Poly (((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M) ×
        (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ((i : Fin ((frameOf T k βnext Γ.box.Tera).k + 1)) →
          Analysis.Poly (((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M) ×
          (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)))))
    have hrow := Pi.hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)
    have h1 :=
      (ContinuousLinearMap.fst ℝ (Analysis.Poly (((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M))
          ((R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))).hasFDerivAt.comp_hasDerivWithinAt t hrow
    have h2 := ((ContinuousLinearMap.fst ℝ (R2 →L[ℝ] R2) (R2 →L[ℝ] R2)).comp
      (ContinuousLinearMap.snd ℝ (Analysis.Poly (((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M))
        ((R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)))).hasFDerivAt.comp_hasDerivWithinAt t hrow
    have h3 := ((ContinuousLinearMap.snd ℝ (R2 →L[ℝ] R2) (R2 →L[ℝ] R2)).comp
      (ContinuousLinearMap.snd ℝ (Analysis.Poly (((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M))
        ((R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)))).hasFDerivAt.comp_hasDerivWithinAt t hrow
    have hU := hUfull (i.val + 1) t ht
    refine ⟨?_, ?_, ?_⟩
    · have e : Analysis.truncField ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
          ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
          (Ufull (frameOf T k βnext Γ.box.Tera) κ Pr
            (lawU (frameOf T k βnext Γ.box.Tera) pd) f (i.val + 1)) t
            (XtOf (frameOf T k βnext Γ.box.Tera) f i t) =
        Analysis.truncField ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
          ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
          (Unat (frameOf T k βnext Γ.box.Tera) κ Pr ψdot f (i.val + 1)) t
          (XtOf (frameOf T k βnext Γ.box.Tera) f i t) :=
            local_step_repack_core_aux_truncField _ _ _ _ t _ hU
      rw [← e]; exact h1
    · rw [← hU]; exact h2
    · exact h3
  have hLrows : ∀ i : Fin ((frameOf T k βnext Γ.box.Tera).k + 1),
      ∀ t ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) T1,
      HasDerivWithinAt (XtOf (frameOf T k βnext Γ.box.Tera) f i)
        (Analysis.truncField ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
          ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
          (Unat (frameOf T k βnext Γ.box.Tera) κ Pr ψdot f (i.val + 1)) t
            (XtOf (frameOf T k βnext Γ.box.Tera) f i t)) (Icc
            ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) T1) t ∧
      HasDerivWithinAt (YOf (frameOf T k βnext Γ.box.Tera) f i)
        ((fderiv ℝ (Unat (frameOf T k βnext Γ.box.Tera) κ Pr ψdot f (i.val + 1) t) 0).comp
          (YOf (frameOf T k βnext Γ.box.Tera) f i t))
          (Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) T1) t ∧
      HasDerivWithinAt (YROf (frameOf T k βnext Γ.box.Tera) f i)
          (((bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f (i.val + 1)).sigma κ •
              ampGen (aCoef (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f (i.val + 1))
                (XtOf (frameOf T k βnext Γ.box.Tera) f i) t)
                (bCoef (XtOf (frameOf T k βnext Γ.box.Tera) f i) t)).comp (YROf
                (frameOf T k βnext Γ.box.Tera) f i t))
          (Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) T1) t := by
    intro i
    have hn : i.val + 1 ≤ (frameOf T k βnext Γ.box.Tera).k + 1 := by have := i.isLt; omega
    have hab : (frameOf T k βnext Γ.box.Tera).tIn (i.val + 1) ≤ t₀ := (htInle _ hn).trans ht₀
    have h0n : 0 ≤ (frameOf T k βnext Γ.box.Tera).tIn (i.val + 1) := htIn0 _ hn
    have hcomp : ∀ s ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀, (f s).2.2 i =
        (Z s).2.2 i := fun s hs ↦ by
      rw [hfZ s ⟨h0n.trans hs.1, hs.2⟩]
    have hleft : ∀ t ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀,
        HasDerivWithinAt (XtOf (frameOf T k βnext Γ.box.Tera) f i)
          (Analysis.truncField ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
            ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
            (Unat (frameOf T k βnext Γ.box.Tera) κ Pr ψdot f (i.val + 1)) t
              (XtOf (frameOf T k βnext Γ.box.Tera) f i t)) (Icc
              ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀) t ∧
        HasDerivWithinAt (YOf (frameOf T k βnext Γ.box.Tera) f i)
          ((fderiv ℝ (Unat (frameOf T k βnext Γ.box.Tera) κ Pr ψdot f (i.val + 1) t) 0).comp
            (YOf (frameOf T k βnext Γ.box.Tera) f i t))
            (Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀) t ∧
        HasDerivWithinAt (YROf (frameOf T k βnext Γ.box.Tera) f i)
            (((bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f (i.val + 1)).sigma κ •
                ampGen (aCoef (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f (i.val + 1))
                  (XtOf (frameOf T k βnext Γ.box.Tera) f i) t)
                  (bCoef (XtOf (frameOf T k βnext Γ.box.Tera) f i) t)).comp
              (YROf (frameOf T k βnext Γ.box.Tera) f i t)) (Icc
                ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀) t := by
      intro t ht
      obtain ⟨hXZ, hYZ, hRZ⟩ := hrowsH i t ht
      have hU := hUnatH (i.val + 1) hn t ht
      have eX : ∀ s ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀,
          XtOf (frameOf T k βnext Γ.box.Tera) f i s = XtOf (frameOf T k βnext Γ.box.Tera) Z i s :=
        fun s hs ↦ by
        change ((f s).2.2 i).1 = ((Z s).2.2 i).1; rw [hcomp s hs]
      have eY : ∀ s ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀,
          YOf (frameOf T k βnext Γ.box.Tera) f i s = YOf (frameOf T k βnext Γ.box.Tera) Z i s :=
        fun s hs ↦ by
        change ((f s).2.2 i).2.1 = ((Z s).2.2 i).2.1; rw [hcomp s hs]
      have eR : ∀ s ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀,
          YROf (frameOf T k βnext Γ.box.Tera) f i s = YROf (frameOf T k βnext Γ.box.Tera) Z i s :=
        fun s hs ↦ by
        change ((f s).2.2 i).2.2 = ((Z s).2.2 i).2.2; rw [hcomp s hs]
      have eXfun : ∀ s ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀,
          Layer.xiN (XtOf (frameOf T k βnext Γ.box.Tera) f i) s =
          Layer.xiN (XtOf (frameOf T k βnext Γ.box.Tera) Z i) s :=
        fun s hs ↦ by simp only [Layer.xiN, eX s hs]
      refine ⟨?_, ?_, ?_⟩
      · have h := hXZ.congr (fun s hs ↦ eX s hs) (eX t ht)
        rw [← eX t ht, ← local_step_repack_core_aux_truncField _ _ _ _ t _ hU] at h
        exact h
      · have h := hYZ.congr (fun s hs ↦ eY s hs) (eY t ht)
        rw [← eY t ht, ← hU] at h
        exact h
      · have h := hRZ.congr (fun s hs ↦ eR s hs) (eR t ht)
        have ev : (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1)).sigma κ •
              ampGen (aCoef (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr Z (i.val + 1))
                (XtOf (frameOf T k βnext Γ.box.Tera) Z i) t)
                (bCoef (XtOf (frameOf T k βnext Γ.box.Tera) Z i) t) =
            (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f (i.val + 1)).sigma κ •
              ampGen (aCoef (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f (i.val + 1))
                (XtOf (frameOf T k βnext Γ.box.Tera) f i) t)
                (bCoef (XtOf (frameOf T k βnext Γ.box.Tera) f i) t) := by
          simp only [Layer.Background.sigma, Layer.aCoef, Layer.bCoef, hAfEq _ hn,
              hGEq _ hn t ht, eXfun t ht]
        rw [ev, ← eR t ht] at h
        exact h
    refine fun t ht ↦ ⟨?_, ?_, ?_⟩
    · exact hglue (XtOf (frameOf T k βnext Γ.box.Tera) f i) _ _ _ _ hab hT1t.le
          (fun t ht ↦ (hleft t ht).1) (fun t ht ↦ (hodeL i t ht).1) t ht
    · exact hglue (YOf (frameOf T k βnext Γ.box.Tera) f i) (fun t ↦
          (fderiv ℝ (Unat (frameOf T k βnext Γ.box.Tera) κ Pr ψdot f (i.val + 1) t) 0).comp
          (YOf (frameOf T k βnext Γ.box.Tera) f i t))
        _ _ _ hab hT1t.le (fun t ht ↦ (hleft t ht).2.1) (fun t ht ↦ (hodeL i t ht).2.1) t ht
    · exact hglue (YROf (frameOf T k βnext Γ.box.Tera) f i) (fun t ↦
          ((bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f (i.val + 1))
            (XtOf (frameOf T k βnext Γ.box.Tera) f i) t)
            (bCoef (XtOf (frameOf T k βnext Γ.box.Tera) f i) t)).comp (YROf
            (frameOf T k βnext Γ.box.Tera) f i t))
        _ _ _ hab hT1t.le (fun t ht ↦ (hleft t ht).2.2) (fun t ht ↦ (hodeL i t ht).2.2) t ht
  have hψlaw : ∀ t ∈ Icc tk T1,
      HasDerivWithinAt (ψOf (frameOf T k βnext Γ.box.Tera) f)
      (Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f t)
      (Icc tk T1) t := by
    have hleft : ∀ t ∈ Icc tk t₀,
        HasDerivWithinAt (fun s ↦ (f s).1)
        (Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f t)
        (Icc tk t₀) t := by
      intro t ht
      have h := ((hψH t ⟨htk0.trans ht.1, ht.2⟩).mono (Icc_subset_Icc_left htk0)).congr
        (fun s hs ↦ (by rw [hfZ s ⟨htk0.trans hs.1, hs.2⟩]; rfl : (f s).1 = T'.ψ s))
        (by show (f t).1 = T'.ψ t; rw [hfZ t ⟨htk0.trans ht.1, ht.2⟩]; rfl)
      rw [hlaw t ht, hFψeq t ht] at h
      exact h
    exact hglue (fun s ↦ (f s).1) _ tk t₀ T1 ht₀ hT1t.le hleft hodeψ
  have hBOK : Γ.box.Valid := hSF.boxOK
  have hCfl : 0 < pd.Cfloor := by rw [hpd.Cfloor]; exact hBOK.C
  have hψ0p : 0 < pd.psi0 := hBOK.psi.trans_le hpd.psi.1
  have hψ0' : pd.psi0 < Real.pi / 2 := by
    have := hpd.psi.2; have := hBOK.psiHi; have := Real.pi_gt_three; linarith
  have hDne : pd.D ≠ 0 := ne_of_gt (hBOK.D.trans_le hpd.D.1)
  have hφ := lawU_smooth (frameOf T k βnext Γ.box.Tera) pd hψ0p hψ0' hsv hDne hCfl
  have htraj' : ∀ t ∈ Icc tk T1, (t, f t, siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t) ∈
      {w : ℝ × E (frameOf T k βnext Γ.box.Tera) ×
        (Fin ((frameOf T k βnext Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) |
        (slowOf pd w.1 < svOf pd ∧ parentXi (frameOf T k βnext Γ.box.Tera) w.2.1 ≠ 0) ∨
        (pd.levFloor < level (frameOf T k βnext Γ.box.Tera) w.2.1 ∧
          pd.Cfloor < Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 w.2.1 ∧
          Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 w.2.1 < pd.Chi)} :=
    fun t ht ↦ htraj t ht
  have hhist : Kit.VolterraAdm 0 tk T1 Z
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f := by
    refine ⟨fun s hs ↦ hfZ s ⟨hs.1, hs.2.trans ht₀⟩, hadm.cont, fun s hs ↦ ?_⟩
    by_cases hst : s ≤ t₀
    · rw [hfZ s ⟨htk0.trans hs.1, hst⟩]
      exact hSF.mem s ⟨htk0.trans hs.1, hst⟩ (mem_closedBall_self hSF.r_pos.le)
    · exact hadm.mem s ⟨le_of_not_ge hst, hs.2⟩
  have hH : HistOK (frameOf T k βnext Γ.box.Tera) κ Pr Z tk Γ.R := ⟨htInle, hSF.histOK.Aflat⟩
  have hPC := stage_path_smooth (frameOf T k βnext Γ.box.Tera) κ Pr Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀
      hFOK (lawU (frameOf T k βnext Γ.box.Tera) pd) tk tk ε T1 Z f htk0
    (lt_of_le_of_lt ht₀ hT1t) hroom le_rfl hε htInle (fun m hm ↦
      lt_of_le_of_lt ((htInle m hm).trans ht₀) hT1t)
    (hSF.cont.mono (Icc_subset_Icc_right ht₀))
    (fun s hs ↦ hSF.mem s ⟨hs.1, hs.2.trans ht₀⟩ (mem_closedBall_self hSF.r_pos.le)) hH hhist
      hψ0 ψdot hψdot'
    _ hφ htraj' hψlaw hOm' (fun i t ht ↦ (hLrows i t ht).1) (fun i t ht ↦ (hLrows i t ht).2.1)
    (fun i t ht ↦ (hLrows i t ht).2.2)
  exact hPC.ψ

/-- The child and parent wave vectors and the level are continuous functions of the state. -/
theorem local_step_aux_cont_reads (F : Frame) :
    Continuous (fun z : E F ↦ childXi F z) ∧ Continuous (fun z : E F ↦ parentXi F z) ∧
    Continuous (fun z : E F ↦ level F z) := by
  have hlin : ∀ M : ℕ, Continuous (fun G : Analysis.Poly M ↦ Analysis.Poly.linVec G) := fun M ↦ by
    refine continuous_iff_continuousAt.2 fun G ↦ ?_
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun G₁ G₂ ↦ ?_).continuous.continuousAt
    rw [dist_eq_norm, dist_eq_norm]
    simpa using (linVec_sub_le G₁ G₂).1
  have hperp : Continuous (fun v : R2 ↦ perp v) := by
    change Continuous fun v : R2 ↦ (-(v 1)) • (e 0 : R2) + (v 0) • e 1
    exact (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.neg).smul
        continuous_const).add
      (((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous).smul continuous_const)
  have hproj : ∀ i : Fin (F.k + 1), Continuous (fun z : E F ↦ (z.2.2 i).1) := fun i ↦
    continuous_fst.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hchild : Continuous (fun z : E F ↦ childXi F z) := (hlin _).comp (hproj _)
  have hpar : Continuous (fun z : E F ↦ parentXi F z) := by
    unfold parentXi
    split_ifs with h
    · have h1 : Continuous (fun ψ : ℝ ↦ frameE2 ψ) := by
        unfold frameE2
        exact ((Real.continuous_sin.neg).smul continuous_const).add
            (Real.continuous_cos.smul continuous_const)
      exact h1.comp continuous_fst
    · exact (hlin _).comp (hproj _)
  refine ⟨hchild, hpar, ?_⟩
  unfold level
  exact (hperp.comp hchild).inner hpar

/-- The coefficient `Cof` is continuous on states with nonzero level. -/
theorem local_step_aux_Cof_continuousOn (F : Frame) (ψ₀ : ℝ) :
    ContinuousOn (fun z : E F ↦ Cof F ψ₀ z) {z | level F z ≠ 0} := by
  obtain ⟨hc, hp, hl⟩ := local_step_aux_cont_reads F
  unfold Cof
  exact ((continuous_const.mul (hc.inner hp)).continuousOn).div hl.continuousOn fun z hz ↦ hz

/-- Along a continuous path with nonzero level, the over-tilt of the flat control is continuous in
time. -/
theorem local_step_aux_overTilt_cont (F : Frame) (pd : PhaseData) (hψ : 0 < pd.psi0)
    (hψ' : pd.psi0 < Real.pi / 2)
    (f : ℝ → E F) (S : Set ℝ) (hf : ContinuousOn f S) (hlev : ∀ t ∈ S, level F (f t) ≠ 0) :
    ContinuousOn (fun t ↦ overTilt pd.psi0 (flatControl (slowOf pd t))
      (pd.psi0 * Cof F 1 (f t))) S := by
  have hC : ContinuousOn (fun t ↦ Cof F 1 (f t)) S :=
    (local_step_aux_Cof_continuousOn F 1).comp hf fun t ht ↦ hlev t ht
  have hslow : Continuous (fun t ↦ slowOf pd t) := by unfold slowOf; fun_prop
  have hp : Continuous (fun t ↦ flatControl (slowOf pd t)) := by
    unfold flatControl; exact flatStep_contDiff.continuous.comp hslow
  have htan : ContinuousOn (fun t ↦ Real.tan (pd.psi0 * flatControl (slowOf pd t))) S := by
    refine fun t _ ↦ (Real.continuousAt_tan.mpr ?_).comp_continuousWithinAt
      ((continuous_const.mul hp).continuousWithinAt)
    have hm := ReducedSystem.flatRealizedControl_smooth_step_aux (slowOf pd t)
    have hnn : 0 ≤ pd.psi0 * flatControl (slowOf pd t) := mul_nonneg hψ.le hm.1
    have hub : pd.psi0 * flatControl (slowOf pd t) < Real.pi / 2 :=
      calc pd.psi0 * flatControl (slowOf pd t) ≤ pd.psi0 * 1 := by
            unfold flatControl; exact mul_le_mul_of_nonneg_left hm.2 hψ.le
        _ < Real.pi / 2 := by linarith
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hub⟩).ne'
  unfold overTilt
  exact ((continuousOn_const.mul hC).mul htan).div_const _

/-- On the region the parent wave vector is nonzero. -/
theorem local_step_aux_parentXi_ne (F : Frame) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hc : 0 < c) (z : E F)
    (hz : z ∈ Region F R γ c r₀) : parentXi F z ≠ 0 := by
  unfold parentXi
  split_ifs with h
  · intro h0
    have := congrArg (fun v : R2 ↦ v 1 ^ 2 + v 0 ^ 2) h0
    simp [frameE2, e] at this
  · intro h0
    have hcl := (hz.2.2 ⟨F.k - 1, by omega⟩).2.2.2.2.2.2.2.2.1
    rw [h0, norm_zero] at hcl
    exact absurd hcl (not_le.mpr hc)

/-- The local step. There is `δ > 0` such that every partial run up to `t₀` with `StepFacts` that
solves the stage equations extends, for any `0 < η ≤ δ`, to a partial run up to `t₀ + δ'` with
`0 < δ' ≤ η`. The new run agrees with the old one up to `t₀`, and `δ' = η` or `t₀ + δ'` is a phase
switch. -/
theorem local_step {κ : ℝ} {Pr : Profiles} (T : Tower.TowerData κ Pr)
    (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) :
    ∃ δ > 0, ∀ (T' : Tower.TowerData κ Pr) (t₀ η : ℝ), 0 < η → η ≤ δ → T.t k ≤ t₀ →
    Tower.IsPartialRun T T' k c βnext t₀ →
      T'.BaseOK → T.BaseOK → StepFacts T T' k βnext c t₀ Γ → (t₀ = T.t k → T.SelfRun k) →
      SolvesStagePre T T' k βnext c t₀ Γ → SolvesStagePost T T' k βnext c t₀ Γ →
      ∃ (T'' : Tower.TowerData κ Pr) (δ' : ℝ), 0 < δ' ∧ δ' ≤ η ∧
      Tower.IsPartialRun T T'' k c βnext (t₀ + δ') ∧
        T''.BaseOK ∧ Tower.RunsAgreeUpTo T'' T' k t₀ ∧ (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) := by
  by_cases hOK : FrameOK (frameOf T k βnext Γ.box.Tera) κ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ ∧
      Γ.box.Valid ∧ 0 < Γ.r
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro T' t₀ η _ _ _ _ _ _ hSF _ _ _
    exact absurd ⟨hSF.frameOK, hSF.boxOK, hSF.r_pos⟩ hOK
  obtain ⟨hFr, hbox, hr⟩ := hOK
  obtain ⟨L, M, hL, hM, hfield⟩ :=
    local_step_aux_field T k βnext Γ hFr hbox hFr.R_nonneg hFr.c_pos
  refine ⟨min (Γ.r / (M + 1)) (min (1 / (2 * (L + 1))) (Γ.r / 2)), by positivity, ?_⟩
  intro T' t₀ η hη hηδ ht₀ hrun hB' hBT hSF hfirst hpre hpost
  have hη1 : η ≤ Γ.r / (M + 1) := hηδ.trans (min_le_left _ _)
  have hη2 : η ≤ 1 / (2 * (L + 1)) := hηδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 : η ≤ Γ.r / 2 := hηδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηM : M * η ≤ Γ.r := by
    have h1 : M * η ≤ M * (Γ.r / (M + 1)) := mul_le_mul_of_nonneg_left hη1 hM
    have h2 : M * (Γ.r / (M + 1)) ≤ Γ.r := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    exact h1.trans h2
  have hηL : L * η < 1 := by
    have h1 : L * η ≤ L * (1 / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hη2 hL
    have h2 : L * (1 / (2 * (L + 1))) < 1 := by grind
    exact h1.trans_lt h2
  have hroom : t₀ + η < Γ.box.Tera := by linarith [hSF.room]
  have hroom' : t₀ + η ≤ Γ.box.Tera := hroom.le
  have ht0 : 0 ≤ t₀ := hSF.tk_nonneg.trans ht₀
  obtain ⟨pd, hpd, hsv, hcons, hϖ, hψ0, hψ1, hmc, hcrossW, hcase⟩ :=
    local_step_aux_phase T T' k βnext c Γ t₀ η hη ht₀ hroom hrun hSF
  have hVF := hfield pd hpd hsv t₀ (t₀ + η) (historyOf T T' k βnext Γ.box.Tera) ht0
      (by linarith) hroom'
    hSF.cont (fun s hs ↦ hSF.mem s hs (mem_closedBall_self hr.le)) hSF.histOK
  obtain ⟨f, hadm, hball, hode⟩ :=
    local_step_aux_solve T T' k βnext c Γ t₀ η L M hL hM hη hηM hηL ht₀ hSF.toStepFactsCore pd hVF
  have hlevf : ∀ t ∈ Icc t₀ (t₀ + η), Γ.box.levFloor < level (frameOf T k βnext Γ.box.Tera) (f t) :=
    fun t ht ↦
    hSF.level t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht)
  have hlevne : ∀ t ∈ Icc t₀ (t₀ + η), level (frameOf T k βnext Γ.box.Tera) (f t) ≠ 0 := fun t ht ↦
    (hbox.lev.trans (hlevf t ht)).ne'
  have hfcont : ContinuousOn f (Icc t₀ (t₀ + η)) := hadm.cont.mono (Icc_subset_Icc_left ht0)
  have hregion : ∀ t ∈ Icc (T.t k) (t₀ + η), f t ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ := by
    intro t ht
    rcases le_or_gt t t₀ with h | h
    · rw [hadm.hist t ⟨hSF.tk_nonneg.trans ht.1, h⟩]
      exact hSF.mem t ⟨hSF.tk_nonneg.trans ht.1, h⟩ (mem_closedBall_self hr.le)
    · exact hadm.mem t ⟨h.le, ht.2⟩
  have hmanb : pd.tCross ≤ t₀ → T'.manStart (k + 1) ≤ t₀ := fun htc ↦ by
    by_contra hcon
    have := hcons.man_future (not_le.mp hcon)
    linarith [hmc]
  have htraj : ∀ t ∈ Icc (T.t k) (t₀ + η),
      (slowOf pd t < svOf pd ∧ parentXi (frameOf T k βnext Γ.box.Tera) (f t) ≠ 0) ∨
      (pd.levFloor < level (frameOf T k βnext Γ.box.Tera) (f t) ∧
        pd.Cfloor < Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t) ∧
        Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t) < pd.Chi) := by
    intro t ht
    rcases lt_or_ge t pd.tCross with hlt | hge
    · left
      refine ⟨?_, local_step_aux_parentXi_ne _ _ _ _ _ hFr.c_pos _ (hregion t ht)⟩
      unfold slowOf svOf
      exact mul_lt_mul_of_pos_left (by linarith) hϖ
    · right
      have htc0 : pd.tCross ≤ t₀ := by
        rcases hcase with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h3, -⟩ | h4
        · linarith [ht.2, hmc]
        · linarith [ht.2]
        · exact h3
        · have hD : 0 ≤ pd.D / pd.varpi := div_nonneg (by rw [hcons.D]; exact (c.pos).le) hϖ.le
          linarith
      obtain ⟨sv, hcr, htceq, -⟩ := hcrossW htc0
      have hms := hmanb htc0
      rw [hcons.psi0 hms, hcons.clamps.1, hcons.clamps.2.1, hcons.clamps.2.2]
      rcases le_or_gt t t₀ with h | h
      · have hs : t ∈ Icc (T'.ofSlow k sv) t₀ := ⟨htceq ▸ hge, h⟩
        have hz : f t ∈ closedBall (historyOf T T' k βnext Γ.box.Tera t) Γ.r := by
          rw [hadm.hist t ⟨hSF.tk_nonneg.trans ht.1, h⟩]; exact mem_closedBall_self hr.le
        exact ⟨hSF.level t ⟨ht.1, h⟩ _ hz, hSF.reads sv hcr (htceq ▸ htc0) t hs _ hz⟩
      · have hs : t₀ ∈ Icc (T'.ofSlow k sv) t₀ := ⟨htceq ▸ htc0, le_rfl⟩
        have hz := hball t ⟨h.le, ht.2⟩
        exact ⟨hSF.level t₀ ⟨ht₀, le_rfl⟩ _ hz, hSF.reads sv hcr (htceq ▸ htc0) t₀ hs _ hz⟩
  have ht₀pos : 0 < t₀ := (local_step_aux_histRows_aux_tkpos hSF).trans_le ht₀
  have hjoin : t₀ = T.t k → ∃ ε > 0, T.t k + ε ≤ t₀ + η ∧
      ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (T.t k + ε)) := by
    intro heq
    obtain ⟨ε, hε, hεT, hfeq⟩ := local_step_aux_join T T' k βnext c Γ t₀ η hη heq hroom' hrun hSF
      (hfirst heq) hBT pd hpd hsv hcons f hadm hode
    obtain ⟨c', -, -, ε₀, hε₀, -, hsm, -⟩ := hfirst heq
    refine ⟨min ε ε₀, lt_min hε hε₀, by linarith [min_le_left ε ε₀], ?_⟩
    refine (hsm.mono (Icc_subset_Icc_right (by linarith [min_le_right ε ε₀]))).congr fun t ht ↦ ?_
    exact hfeq t ⟨ht.1, ht.2.trans (by linarith [min_le_left ε ε₀])⟩
  have hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + η)) :=
    local_step_aux_smooth T T' k βnext c Γ t₀ η hη ht₀ hroom' hrun hB' hSF ht₀pos hpre hpost pd
      hpd hsv hcons f hadm hode
      hjoin htraj
  have hread0 : Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f t₀) = T'.childC k t₀ := by
    rw [hadm.hist t₀ ⟨ht0, le_rfl⟩]
    have hs : T.tIn (k + 1) ≤ t₀ := by change T.t (k + 1 - 1) ≤ t₀; simpa using ht₀
    have hs' : T.tIn k ≤ t₀ := by change T.t (k - 1) ≤ t₀; exact hSF.tmono.trans ht₀
    exact (historyOf_reads T T' k βnext Γ.box.Tera t₀ hs hs').2.2.2
  have hrestr : ∀ δ' : ℝ, 0 < δ' → δ' ≤ η →
      Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' k βnext Γ.box.Tera)
        (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall (historyOf T T' k βnext Γ.box.Tera t₀) Γ.r) ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivWithinAt f
        (G (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) t f)
        (Icc t₀ (t₀ + δ')) t) ∧
      ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')) := by
    intro δ' _ hδ'η
    have hsub : Icc t₀ (t₀ + δ') ⊆ Icc t₀ (t₀ + η) := Icc_subset_Icc_right (by linarith)
    exact ⟨⟨hadm.hist, hadm.cont.mono (Icc_subset_Icc_right (by linarith)), fun t ht ↦
        hadm.mem t (hsub ht)⟩,
      fun t ht ↦ hball t (hsub ht), fun t ht ↦ (hode t (hsub ht)).mono hsub,
      hψC.mono (Icc_subset_Icc_right (by linarith))⟩
  have hwrap : ∀ δ' : ℝ, 0 < δ' → δ' ≤ η →
      (t₀ < pd.manStart → ∀ t ∈ Ico t₀ (t₀ + δ'),
        T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t) <
          Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) →
      (pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
        overTilt pd.psi0 (flatControl (slowOf pd t))
          (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t)) < 1) →
      (t₀ < pd.manStart →
        T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) ≤
          Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) →
      (pd.manStart ≤ t₀ → t₀ < pd.tCross →
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) ≤ 1) →
      (pd.tCross ≤ t₀ → t₀ < pd.tCross + pd.D / pd.varpi → t₀ + δ' ≤ pd.tCross + pd.D / pd.varpi) →
      (δ' = η ∨
        (t₀ < pd.manStart ∧ T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) =
          Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ∨
        (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
          overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
            (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
        (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi)) →
      ∃ (T'' : Tower.TowerData κ Pr), Tower.IsPartialRun T T'' k c βnext (t₀ + δ') ∧ T''.BaseOK ∧
        Tower.RunsAgreeUpTo T'' T' k t₀ ∧ (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) := by
    intro δ' hδ' hδ'η hwin hnocross hwinEnd hnocrossEnd _ hend
    obtain ⟨hadm', hball', hode', hψC'⟩ := hrestr δ' hδ' hδ'η
    have hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
        HasDerivWithinAt (fun t ↦ Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t))
          (Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
            (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t)) (Icc t₀ (t₀ + δ')) t := by
      intro t ht _
      have hlevlam : ∀ s ∈ Icc t₀ (t₀ + δ'), pd.levFloor ≤
          level (frameOf T k βnext Γ.box.Tera) (f s) := fun s hs ↦ by
        rw [hcons.clamps.2.2]; exact (hlevf s ⟨hs.1, hs.2.trans (by linarith)⟩).le
      obtain ⟨Rb, hRb0, hlayers⟩ :=
        tower_layers_reg (frameOf T k βnext Γ.box.Tera) κ Pr Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr
      have hδT : t₀ + δ' ≤ Γ.box.Tera := by linarith
      obtain ⟨-, hjet, hsg, hsl, -, hsgc⟩ :=
        hlayers t₀ (t₀ + δ') (historyOf T T' k βnext Γ.box.Tera) f ht0 (by linarith)
        hδT hSF.cont (fun s hs ↦ hSF.mem s hs (mem_closedBall_self hr.le)) hSF.histOK hadm'
      have hFψ : ContinuousOn (fun s ↦
          Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f s)
          (Icc t₀ (t₀ + δ')) := by
        obtain ⟨Lφ, Mφ, -, -, hregU⟩ :=
          lawU_reg (frameOf T k βnext Γ.box.Tera) Γ.box hbox Γ.R Γ.γ Γ.c Γ.r₀
              hFr.R_nonneg hFr.c_pos hRb0
        have hreg := (hregU pd hpd hsv).cont
        have hpath : ContinuousOn (fun s ↦
            (s, f s, siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f s)) (Icc t₀ (t₀ + δ')) :=
          continuousOn_id.prodMk ((hadm'.cont.mono (Icc_subset_Icc_left ht0)).prodMk
            (continuousOn_pi.2 fun i ↦ hsgc i))
        have hmaps : MapsTo (fun s ↦ (s, f s, siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f s))
            (Icc t₀ (t₀ + δ'))
            (Icc 0 Γ.box.Tera ×ˢ Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c
              Γ.r₀ ×ˢ closedBall 0 Rb) := by
          intro s hs
          refine ⟨⟨ht0.trans hs.1, hs.2.trans hδT⟩, hadm'.mem s hs, ?_⟩
          rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRb0]
          exact fun i ↦ hsg i s hs
        have hcomp :
            ContinuousOn
            ((fun w : ℝ × E (frameOf T k βnext Γ.box.Tera) × (Fin
              ((frameOf T k βnext Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) ↦
            lawU (frameOf T k βnext Γ.box.Tera) pd w.1 w.2.1 w.2.2) ∘ (fun s ↦
              (s, f s, siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f s))) (Icc t₀ (t₀ + δ')) :=
          hreg.comp hpath hmaps
        exact hcomp.congr fun s _ ↦ rfl
      have htInF : ∀ m, m ≤ (frameOf T k βnext Γ.box.Tera).k + 1 →
          (frameOf T k βnext Γ.box.Tera).tIn m ≤ t₀ := by
        intro m hm
        have h1 : (frameOf T k βnext Γ.box.Tera).tIn m ≤
            (frameOf T k βnext Γ.box.Tera).tIn (k + 1) := hFr.tIn_mono m (k + 1) hm
        have h2 : (frameOf T k βnext Γ.box.Tera).tIn (k + 1) = T.t k := by
          change T.tIn (min (k + 1) (k + 1)) = T.t k
          simp [Tower.TowerData.tIn]
        linarith
      have htIn0 : ∀ m, m ≤ (frameOf T k βnext Γ.box.Tera).k + 1 →
          0 ≤ (frameOf T k βnext Γ.box.Tera).tIn m := fun m hm ↦ (hFr.tIn_mem m hm).1
      have hslice : ∀ i : Fin (k + 1), ∀ s ∈ Icc t₀ (t₀ + δ'), ∀ q : Fin 2,
          ContDiff ℝ ∞ (fun x ↦ (bg0 (frameOf T k βnext Γ.box.Tera) κ Pr f (i.val + 1)).U s x q) :=
            fun i s hs q ↦
        ((hsl i s
          ⟨(htInF (i.val + 1) (by change i.val + 1 ≤ k + 1; have := i.isLt; omega)).trans hs.1,
            hs.2⟩).2.1 q)
      have hXrow : ∀ i : Fin (k + 1), ∀ s ∈ Icc t₀ (t₀ + δ'),
          HasDerivWithinAt (XtOf (frameOf T k βnext Γ.box.Tera) f i)
            (Analysis.truncField ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
              ((frameOf T k βnext Γ.box.Tera).P (i.val + 1)).M
              (Ufull (frameOf T k βnext Γ.box.Tera) κ Pr
                (lawU (frameOf T k βnext Γ.box.Tera) pd) f (i.val + 1)) s
                (XtOf (frameOf T k βnext Γ.box.Tera) f i s))
            (Icc t₀ (t₀ + δ')) s := by
        intro i s hs
        have h4 :=
          ((hasFDerivWithinAt_pi'.1 (hode' s hs).hasFDerivWithinAt.snd.snd) i).fst.hasDerivWithinAt
        refine h4.congr_deriv ?_
        simp [G, XtOf]
        rfl
      have hhist : ∀ i : Fin (k + 1), ∀ s ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn (i.val + 1)) t₀,
          Analysis.IsOdd (Analysis.Poly.eval (XtOf (frameOf T k βnext Γ.box.Tera) f i s)) := by
        intro i s hs
        have hs0 : 0 ≤ s :=
          (htIn0 (i.val + 1) (by change i.val + 1 ≤ k + 1; have := i.isLt; omega)).trans hs.1
        change Analysis.IsOdd (Analysis.Poly.eval ((f s).2.2 i).1)
        rw [hadm.hist s ⟨hs0, hs.2⟩]
        exact hSF.histOdd s ⟨hs0, hs.2⟩ i
      have hstag : ∀ s ∈ Icc t₀ (t₀ + δ'), ∀ n : ℕ, n ≤ (frameOf T k βnext Γ.box.Tera).k + 1 →
          Ufull (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f n s
            0 = 0 := fun s hs n hn ↦
        (solution_site_stagnation (frameOf T k βnext Γ.box.Tera) κ Pr
          (lawU (frameOf T k βnext Γ.box.Tera) pd) t₀ (t₀ + δ') f (by linarith) htInF hFr.tIn_mono
          (fun i s hs q ↦ (hsl i s hs).2.1 q) hFψ (fun i q a b hab ↦ (hjet i a b hab).2.1 q) hhist
          hXrow).2.1 n hn s hs
      exact Cof_deriv_along (frameOf T k βnext Γ.box.Tera) κ Pr
          (lawU (frameOf T k βnext Γ.box.Tera) pd) f t₀ (t₀ + δ') pd.psi0 pd.levFloor
        (by rw [hcons.clamps.2.2]; exact hbox.lev) hode' hlevlam hslice hstag t ht
    exact local_step_repack T T' k βnext c Γ t₀ η δ' hδ' hδ'η ht₀ hroom' hrun hB' hSF hfirst pd
        hpd hsv hcons f
      hadm' hball' hode' hψC' hCdot hwin hnocross hwinEnd hnocrossEnd hend
  have hC1 : ContinuousOn (fun t ↦ Cof (frameOf T k βnext Γ.box.Tera) 1 (f t)) (Icc t₀ (t₀ + η)) :=
    (local_step_aux_Cof_continuousOn (frameOf T k βnext Γ.box.Tera) 1).comp hfcont fun t ht ↦
      hlevne t ht
  rcases hcase with ⟨hW1, _, hW3⟩ | ⟨hO1, hO2, hO3, hO4⟩ | ⟨hV1, hV2⟩ | hH
  · obtain ⟨δ', hδ', hδ'η, hneg, hend⟩ := local_step_aux_cut t₀ η hη
      (fun t ↦ T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t) -
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
      ((continuousOn_const.mul hC1).sub continuousOn_const)
      (by rw [← local_step_repack_man_crossed_aux_Cof_one, hread0]; linarith)
    obtain ⟨T'', h1, h2, h3, h4⟩ := hwrap δ' hδ' hδ'η
      (fun _ t ht ↦ by linarith [hneg t ht])
      (fun h ↦ absurd h (by linarith))
      (fun _ ↦ by
        rcases hend with ⟨heq, h⟩ | h
        · subst heq; exact (sub_neg.mp h).le
        · exact (sub_eq_zero.mp h).le)
      (fun h ↦ absurd h (by linarith)) (fun h ↦ absurd h (by linarith [hmc]))
      (hend.elim (fun h ↦ Or.inl h.1) fun h ↦ Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    exact ⟨T'', δ', hδ', hδ'η, h1, h2, h3, h4⟩
  · have hψeq : pd.psi0 = T'.psi0 (k + 1) := hcons.psi0 hO3
    obtain ⟨δ', hδ', hδ'η, hneg, hend⟩ := local_step_aux_cut t₀ η hη
      (fun t ↦ overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t)) - 1)
      ((local_step_aux_overTilt_cont (frameOf T k βnext Γ.box.Tera) pd hψ0
        hψ1 f _ hfcont hlevne).sub continuousOn_const)
      (by rw [← local_step_repack_man_crossed_aux_Cof_one, hψeq, hread0, ← hψeq]; linarith)
    obtain ⟨T'', h1, h2, h3, h4⟩ := hwrap δ' hδ' hδ'η
      (fun h ↦ absurd h (by linarith))
      (fun _ _ t ht ↦ by linarith [hneg t ht])
      (fun h ↦ absurd h (by linarith))
      (fun _ _ ↦ by
        rcases hend with ⟨heq, h⟩ | h
        · subst heq; exact (sub_neg.mp h).le
        · exact (sub_eq_zero.mp h).le)
      (fun h ↦ absurd h (by linarith))
      (hend.elim (fun h ↦ Or.inl h.1) fun h ↦
              Or.inr (Or.inr (Or.inl ⟨hO1, by linarith, by linarith⟩)))
    exact ⟨T'', δ', hδ', hδ'η, h1, h2, h3, h4⟩
  · obtain ⟨δ', hδ', hδ'η, _, hend⟩ := local_step_aux_cut t₀ η hη
      (fun t ↦ t - (pd.tCross + pd.D / pd.varpi)) (by fun_prop) (by linarith)
    obtain ⟨T'', h1, h2, h3, h4⟩ := hwrap δ' hδ' hδ'η
      (fun h ↦ absurd h (by linarith [hmc])) (fun _ h ↦ absurd h (by linarith))
      (fun h ↦ absurd h (by linarith [hmc])) (fun _ h ↦ absurd h (by linarith))
      (fun _ _ ↦ by
        rcases hend with ⟨-, h⟩ | h
        · linarith
        · linarith)
      (hend.elim (fun h ↦ Or.inl h.1) fun h ↦ Or.inr (Or.inr (Or.inr ⟨hV1, by linarith⟩)))
    exact ⟨T'', δ', hδ', hδ'η, h1, h2, h3, h4⟩
  · obtain ⟨T'', h1, h2, h3, h4⟩ := hwrap η hη le_rfl
      (fun h ↦ absurd h (by
        have hD : 0 ≤ pd.D / pd.varpi := div_nonneg (by rw [hcons.D]; exact (c.pos).le) hϖ.le
        linarith [hmc]))
      (fun _ h ↦ absurd h (by
        have hD : 0 ≤ pd.D / pd.varpi := div_nonneg (by rw [hcons.D]; exact (c.pos).le) hϖ.le
        linarith))
      (fun h ↦ absurd h (by
        have hD : 0 ≤ pd.D / pd.varpi := div_nonneg (by rw [hcons.D]; exact (c.pos).le) hϖ.le
        linarith [hmc]))
      (fun _ h ↦ absurd h (by
        have hD : 0 ≤ pd.D / pd.varpi := div_nonneg (by rw [hcons.D]; exact (c.pos).le) hϖ.le
        linarith))
      (fun _ h ↦ absurd h (by linarith)) (Or.inl rfl)
    exact ⟨T'', η, hη, le_rfl, h1, h2, h3, h4⟩

end Tower
end Evolution
end BoussinesqBlowup
