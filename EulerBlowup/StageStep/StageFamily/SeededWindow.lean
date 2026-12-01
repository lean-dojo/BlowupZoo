/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Prufer
import BoussinesqBlowup.StageStep.NextStage.StageFamily
import EulerBlowup.StageStep.GrowthTailRing.GrowthTail.FlatManoeuvre
import EulerBlowup.StageStep.NextStage.RunDressed.Manoeuvre
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.StageFamily.StageSystem
import CAS.CEGA

/-!
# The seeded window of a ring stage

The stage-family facts about a single seeded window. Every stage starts with a regular partial run
of length zero (`initial_partialRun_regular`); the landing time depends continuously on the control
(`landingR_continuous`); and the selected run satisfies the growth and birth conditions of the next
stage (`habR_of_selected_run`, `birth31_of_selected_run`). The stage family built from these facts
is in `EulerBlowup.StageStep.StageFamily.SeededFamily`.

## Main results

* `EulerBlowup.Ring.Tower.initial_partialRun_regular`: a tower with the base conditions and the
  velocity law up to `t_k` is a regular partial run of itself up to `t_k`.
* `EulerBlowup.Ring.Tower.landingR_continuous`: the landing function of the ring stage is continuous
  in the excursion length on its certified range.
* `EulerBlowup.Ring.Tower.habR_of_selected_run`: there is a time `tv` inside the stage after which
  the kinematic recipes of layer `k + 1` satisfy the ring growth condition `HabRing` and the
  selected dip condition.
* `EulerBlowup.Ring.Tower.birth31_of_selected_run`: the selected run of stage `k + 1` has
  `growth(t_{k+1}) θ_seed ≤ 31 θ_park`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- Every stage starts with a regular partial run of length zero: a tower with the base conditions
and the velocity law up to `t_k` is a partial run of itself up to `t_k`, with manoeuvre start and
stage end placed at `t_k + 1` for `k ≥ 1`. -/
theorem initial_partialRun_regular {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ)
    (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (hB : T.BaseOKRing Cg b)
    (hk0 : k = 0 → pn = T.pl.P 1)
    (hsteer : pn.steer = T.pl.steerSched (k + 1)) (hsteer_pos : 0 < T.pl.steerSched (k + 1))
    (hk : 1 ≤ k → T.pl.xiN k (T.pl.t k) ≠ 0)
    (hψs : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t k)))
    (hψd : DifferentiableAt ℝ T.pl.ψ (T.pl.t k))
    (hψ' : deriv T.pl.ψ (T.pl.t k) = -(T.StrueR k (T.pl.t k)))
    (hkc : ∀ m, 1 ≤ m → m ≤ k →
      ContinuousOn (fun p : ℝ × ℝ ↦ T.pl.Phi m p.1 p.2)
        (Icc (T.pl.tIn m) (T.pl.t k) ×ˢ Icc (T.pl.tIn m) (T.pl.t k)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T.pl.Rhat m p.1 p.2)
        (Icc (T.pl.tIn m) (T.pl.t k) ×ˢ Icc (T.pl.tIn m) (T.pl.t k)) ∧
      ∀ s ∈ Icc (T.pl.tIn m) (T.pl.t k), ∀ t' ∈ Icc (T.pl.tIn m) (T.pl.t k),
        IsUnit (T.pl.Phi m s (T.pl.tIn m)) ∧
        T.pl.Phi m t' s = (T.pl.Phi m t' (T.pl.tIn m)).comp
          (Ring.inverse (T.pl.Phi m s (T.pl.tIn m))) ∧
        IsUnit (T.pl.Rhat m s (T.pl.tIn m)) ∧
        T.pl.Rhat m t' s = (T.pl.Rhat m t' (T.pl.tIn m)).comp
          (Ring.inverse (T.pl.Rhat m s (T.pl.tIn m))))
    (hkin : ∀ m, 1 ≤ m → m ≤ k →
      (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b).realised T m (T.pl.t k))
      (hst : (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b).steering T (T.pl.t k))
    (hnk : k = 0 ∨ T.NodeKinematics (k - 1) (T.pl.t k))
    (huK : (∀ m, m ≤ k → ∀ t ∈ Icc 0 (T.pl.t k), T.pl.tIn m ≤ t → ∀ y ∈ g.halfPlane,
        T.pl.uL m t (y - T.xc t) = Kop (fun y' ↦ T.pl.omL m t (y' - T.xc t)) y) ∧
      (∀ t ∈ Icc 0 (T.pl.t k), ∀ y ∈ g.halfPlane, T.vSt t y = Kop (T.omSt t) y))
    (hnode : T.node (k + 1) (T.pl.t k) = T.xc (T.pl.t k))
    (hnk0 : k = 0 → HasDerivWithinAt T.xc 0 (Ici 0) 0)
    (hreg : T.RunRegular (k - 1) (T.pl.t k)) :
    ∃ T' : Tower.TowerData g κc Pr,
      T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop
      T' k c pn.β pn.Λ pn.aPrev (T.pl.t k) ∧ T'.BaseOKRing Cg b ∧
      (1 ≤ k → T'.pl.manStart (k + 1) = T.pl.t k + 1) ∧
      (k = 0 → T'.pl.manStart 1 = T.pl.manStart 1) ∧
      T'.pl.t (k + 1) = T.pl.t k + 1 ∧ T'.RunRegular k (T.pl.t k) := by
  obtain ⟨T', hrun, hB0, hms1, hms0, ht1⟩ := Evolution.initial_partialRun Kop hK χ₀ hχ ηc Cg T b k
    pn c hB hk0 hsteer hsteer_pos hk hψs hψd hψ' hkc hkin hst hnk huK hnode hnk0
  refine ⟨T', hrun, hB0, hms1, hms0, ht1, ?_⟩
  obtain ⟨hagr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal', hnode', -⟩ := hrun
  set tk := T.pl.t k with htk
  have hA := hagr.pl
  have htIn' : ∀ m, m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := fun m _ ↦
    (hA.times (m - 1) (by omega)).1
  have htIn1 : T'.pl.tIn (k + 1) = tk := htIn' (k + 1) le_rfl
  have htInle : ∀ m, m ≤ k → 0 ≤ T.pl.tIn m ∧ T.pl.tIn m ≤ tk := fun m hm ↦ by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · obtain rfl : m = 0 := by omega
      simp [Tower.TowerData.tIn, htk, h0, hB.t_zero]
    · have h := hreg.t_next
      rw [Nat.sub_add_cancel hpos] at h
      exact ⟨hreg.tIn_nonneg m (by omega), (hreg.tIn_mono m k hm (by omega)).trans h.le⟩
  have htk0 : 0 ≤ tk := (htInle 0 (Nat.zero_le _)).1.trans (htInle 0 (Nat.zero_le _)).2
  obtain ⟨R, hKR, hθ, hom, hu, -, -, hsm⟩ := hreal' (k + 1) (by omega) le_rfl
  have hera1 : ∀ t ∈ Icc (T'.pl.tIn (k + 1)) tk, t = tk := fun t ht ↦ by
    rw [htIn1] at ht; exact le_antisymm ht.2 ht.1
  have hmem1 : tk ∈ Icc (T'.pl.tIn (k + 1)) tk := by rw [htIn1]; exact ⟨le_rfl, le_rfl⟩
  have hins : T'.node (k + 1) tk = T'.xc tk := by
    simpa [htIn1] using hnode'.insert (k + 1) (by omega) le_rfl (by rw [htIn1])
  have hrel0 : T'.nodeRel (k + 1) tk = 0 := sub_eq_zero.2 hins
  obtain ⟨-, -, -, hom0, -⟩ :=
    Layer.layer_vanishes_at_insertion_ring Kop hK Pr (T'.pl.P (k + 1)) R (T'.pl.N (k + 1 - 1)) χ₀
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, hreg.vSt.congr fun z hz ↦ ?_,
    hreg.omSt.congr fun z hz ↦ ?_, hagr.gamBar ▸ hreg.gamBar,
    hreg.site.congr fun t ht ↦ hagr.site t ht.2, fun t ht ↦ hagr.site t ht.2 ▸ hreg.siteOK t ht,
    fun m hm ↦ ?_, fun m hm t ht ↦ ?_, fun m hm1 hm ↦ ?_, fun i hi ↦ ?_, fun i j hij hj ↦ ?_, ?_,
    fun m hm t ht ↦ ?_, fun t ht ↦ ?_, fun m hm1 hm ↦ ?_⟩
  · rcases (by omega : m ≤ k ∨ m = k + 1) with hmk | rfl
    · refine ((hreg.uL m (by omega)).mono fun z hz ↦ ⟨htIn' m hm ▸ And.left hz, ?_⟩).congr
        fun z hz ↦ congrFun (hA.fields m hmk z.1 hz.1.2).2.2.1 z.2
      simpa [hagr.site z.1 hz.1.2] using hz.2
    · obtain ⟨-, -, hV⟩ := hsm tk hmem1
      have hxcB : (T'.nbg (k + 1) tk).xc tk = T'.xc tk := by
        change T'.node (k + 1) (max (min tk tk) (T'.pl.tIn (k + 1))) +
            (tk - max (min tk tk) (T'.pl.tIn (k + 1))) • _ = _
        rw [min_self, htIn1, max_self, sub_self, zero_smul, add_zero, hins]
      rw [hxcB] at hV
      refine (hV.comp contDiffOn_snd fun z hz ↦ ?_).congr fun z hz ↦ ?_
      · simpa [hera1 z.1 hz.1] using hz.2
      · rw [hera1 z.1 hz.1, hu tk hmem1 z.2, hrel0, sub_zero]; rfl
  · rcases (by omega : m ≤ k ∨ m = k + 1) with hmk | rfl
    · exact ((hreg.omL m (by omega)).mono fun z hz ↦ ⟨htIn' m hm ▸ And.left hz, mem_univ _⟩).congr
        fun z hz ↦ congrFun (hA.fields m hmk z.1 hz.1.2).2.1 z.2
    · obtain ⟨-, hO, -⟩ := hsm tk hmem1
      refine ((hO.comp contDiff_snd).contDiffOn).congr fun z hz ↦ ?_
      rw [hera1 z.1 hz.1, hom tk hmem1 z.2, hrel0, sub_zero]; rfl
  · rcases (by omega : m ≤ k ∨ m = k + 1) with hmk | rfl
    · exact ((hreg.thL m (by omega)).mono fun z hz ↦ ⟨htIn' m hm ▸ And.left hz, mem_univ _⟩).congr
        fun z hz ↦ congrFun (hA.fields m hmk z.1 hz.1.2).1 z.2
    · obtain ⟨hG, -, -⟩ := hsm tk hmem1
      refine ((hG.comp contDiff_snd).contDiffOn).congr fun z hz ↦ ?_
      rw [hera1 z.1 hz.1, hθ tk hmem1 z.2, hrel0, sub_zero]; rfl
  · exact congrFun (hagr.steer z.1 hz.1.2).1 z.2
  · exact congrFun (hagr.steer z.1 hz.1.2).2 z.2
  · rcases (by omega : m ≤ k ∨ m = k + 1) with hmk | rfl
    · rw [htIn' m hm]
      exact (hreg.nodes m (by omega)).congr fun t ht ↦ hagr.nodes m hmk t ht.2
    · exact contDiffOn_const.congr fun t ht ↦ by rw [hera1 t ht]
  · rcases (by omega : m ≤ k ∨ m = k + 1) with hmk | rfl
    · rw [htIn' m hm] at ht
      rw [hagr.nodes m hmk t ht.2]; exact hreg.nodesOK m (by omega) t ht
    · rw [hera1 t ht, hins, hagr.site tk le_rfl]; exact hreg.siteOK tk ⟨htk0, le_rfl⟩
  · rcases (by omega : m ≤ k ∨ m = k + 1) with hmk | rfl
    · rw [htIn' m hm]
      refine (hreg.xi m hm1 (by omega)).congr fun t ht ↦ ?_
      simp only [Tower.TowerData.xi, Tower.TowerData.xiN, Tower.TowerData.N,
        ite_eq_right (show m ≠ 0 by omega), (hA.fields m hmk t ht.2).2.2.2, (hA.params m hmk).1]
    · rw [htIn1, Icc_self]; exact continuousOn_singleton _ _
  · rw [htIn' i hi]
    rcases (by omega : i ≤ k ∨ i = k + 1) with hik | rfl
    · exact (htInle i hik).1
    · exact htk0
  · rw [htIn' i (hij.trans hj), htIn' j hj]
    rcases (by omega : j ≤ k ∨ j = k + 1) with hjk | rfl
    · rcases Nat.eq_zero_or_pos k with h0 | _
      · obtain rfl : i = j := by omega
        exact le_rfl
      · exact hreg.tIn_mono i j hij (by omega)
    · rcases (by omega : i ≤ k ∨ i = k + 1) with hik | rfl
      · exact (htInle i hik).2
      · exact le_rfl
  · rw [(hA.times k le_rfl).1, ht1]; linarith
  · rcases (by omega : m ≤ k ∨ m = k + 1) with hmk | rfl
    · rw [htIn' m hm] at ht
      have e : (fun y ↦ T'.pl.omL m t (y - T'.xc t)) = fun y ↦ T.pl.omL m t (y - T.xc t) := by
        funext y; rw [(hA.fields m hmk t ht.2).2.1, hagr.site t ht.2]
      rw [e]; exact hreg.adm m (by omega) t ht
    · obtain rfl := hera1 t ht
      have hom0' : Layer.omegaLayerR Pr (T'.pl.P (k + 1)) R (T'.pl.N (k + 1 - 1)) χ₀ tk = 0 := by
        rwa [show (T'.nbg (k + 1) tk).tIn = tk from htIn1] at hom0
      have e : (fun y ↦ T'.pl.omL (k + 1) tk (y - T'.xc tk)) = fun _ ↦ (0 : ℝ) := by
        funext y; rw [hom _ hmem1 (y - T'.xc _), hom0']; rfl
      rw [e]; exact Layer.admSrc_const_zero g.r₀
  · rw [(hagr.steer t ht.2).2]; exact hreg.admSt t ht
  · rcases (by omega : m ≤ k ∨ m = k + 1) with hmk | rfl
    · rw [htIn' m hm]
      exact (hreg.X2 m hm1 (by omega)).congr fun z hz ↦
        congrFun (hA.fields m hmk z.1 hz.2).2.2.2 z.2
    · have hpoly : ContDiff ℝ ∞ (fun x : R2 ↦ Analysis.Poly.eval (R.Xt tk) x) := by
        unfold Analysis.Poly.eval
        exact ContDiff.sum fun ij _ ↦ ((contDiff_const.mul
          (((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).pow _)).mul
          (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).pow _)).div_const _
      refine ((hpoly.of_le (WithTop.coe_le_coe.2 le_top)).comp contDiff_snd).contDiffOn.congr
        fun z hz ↦ ?_
      rw [hera1 z.1 hz, ← hKR.X_eq tk hmem1 z.2]; rfl

section SlowClock
variable {κc : ℝ} {Pr : Profiles} {P : BoussinesqBlowup.Tower.TowerData κc Pr} {k : ℕ}

/-- With nonzero slow rate `ϖ_k`, the slow clock inverts `ofSlow`: `slow (ofSlow s) = s`. -/
theorem slow_ofSlow (hϖ : P.varpiS k ≠ 0) (s : ℝ) : P.slow k (P.ofSlow k s) = s := by
  change P.varpiS k * (P.manStart (k + 1) + s / P.varpiS k - P.manStart (k + 1)) = s
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hϖ]

/-- The slow clock starts at the manoeuvre start: `ofSlow 0 = manStart`. -/
theorem ofSlow_zero : P.ofSlow k 0 = P.manStart (k + 1) := by
  simp [BoussinesqBlowup.Tower.TowerData.ofSlow]

/-- With positive slow rate, `ofSlow` is strictly increasing. -/
theorem ofSlow_strictMono (hϖ : 0 < P.varpiS k) : StrictMono (P.ofSlow k) :=
  fun _ _ h ↦ add_lt_add_right (div_lt_div_of_pos_right h hϖ) _

/-- With positive slow rate, the slow clock is strictly increasing. -/
theorem slow_strictMono (hϖ : 0 < P.varpiS k) : StrictMono (P.slow k) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_left (sub_lt_sub_right h _) hϖ

end SlowClock

/-- The landing function of the flat scheme at excursion length `c.D` is the drive of layer `k + 1`
at the end of the run of `c`. -/
theorem landingFn_flatScheme_eq {g : RingGeom} {κc : ℝ} {Pr : Profiles} (k : ℕ)
    (run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr)
    (c : Tower.ControlMember Tower.flatScheme) :
    Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl) c.D =
      (run c).pl.whatD (k + 1) ((run c).pl.t (k + 1)) := by
  unfold Tower.TowerData.landingFn
  rw [dite_eq_left ⟨c.lo, c.le⟩]

/-- The landing function of the ring stage is continuous in the excursion length on its certified
range, when every member run carries the local step facts and the clamps of its phase data are
inactive. -/
theorem landingR_continuous {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cn Cr Cε En : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T : TowerData g κc Pr) (b : RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr)
    (hsr : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      T.IsStageRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop (run c) k c pn.β pn.Λ pn.aPrev)
    (hprun : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop (run c) k c pn.β pn.Λ pn.aPrev
      ((run c).pl.t (k + 1)))
    (hB : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → (run c).BaseOKRing Cn b)
    (hreg : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → (run c).RunRegular k ((run c).pl.t (k + 1)))
    (hψ1 : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ v ∈ Icc 0 ((run c).pl.t (k + 1)),
      |deriv (run c).pl.ψ v| ≤ 1)
    (hcwt : ∀ c c' : Tower.ControlMember Tower.flatScheme, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      c'.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ m : ℕ, m ≤ k →
      ∀ t ∈ Icc 0 (min ((run c).pl.t (k + 1)) ((run c').pl.t (k + 1))),
        Tower.TowerData.cwt (run c) m t = Tower.TowerData.cwt (run c') m t)
    (hrec : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
      StageRecords (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Cr Cε En T (run c) k s ∧
      StageCarried Cn T (run c) k s)
    (hwf : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ s ∈ Ioo (T.pl.t k) ((run c).pl.t (k + 1)),
      ((run c).nbg (k + 1) s).WellFormed ∧ (1 ≤ k → ((run c).nbg k s).WellFormed))
    (hκC : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → T.pl.t k < (run c).pl.t (k + 1) →
      ∀ t ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
        |((run c).nbg (k + 1) ((run c).pl.t (k + 1))).kappaC t| ≤ 2 * κc)
    (hϖ : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → 0 < (run c).pl.varpiS k)
    (ΓOf : ℝ → Evolution.StepConsts k) (hr1 : ∀ Te : ℝ, (ΓOf Te).r ≤ 1)
    (hA : ∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ Te : ℝ),
      Tower.flatScheme.u0 ≤ c.D → c.D ≤ Tower.flatScheme.Dhi →
      T.pl.t k < t₁ → T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c pn.β pn.Λ
        pn.aPrev t₁ → T'.BaseOKRing Cn b →
      T'.RunRegular k t₁ → (∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1) →
      (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Cr Cε En T
        T' k s ∧ StageCarried Cn T T' k s) →
      (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ 2 * κc) →
      Evolution.NotLandedBefore T' k c t₁ → t₁ + (ΓOf Te).r ≤ Te →
      Evolution.StepFacts Kop χ₀ hχ T T' b k pn c t₁ (ΓOf Te) ∧
      Evolution.SolvesStagePre Kop χ₀ hχ T T' b k pn c t₁ (ΓOf Te) ∧
      Evolution.SolvesStagePost Kop χ₀ hχ T T' b k pn c t₁ (ΓOf Te))
    (hCI : ∀ (c : Tower.ControlMember Tower.flatScheme) (Te : ℝ), c.D ≤
            (if k = 1 then rbD2 else rsD2) →
      (run c).pl.t (k + 1) + (ΓOf Te).r ≤ Te →
      ∀ sv' σv' : ℝ, Evolution.Crossed (run c) k sv' → Evolution.CrossSlope (run c) k sv' σv' →
      (run c).pl.ofSlow k sv' ≤ (run c).pl.t (k + 1) →
        Evolution.ClampsInactive (Evolution.frameOf T b k pn (ΓOf Te).box.Tera) Kop Pr κc
          (Evolution.recipeOps g Pr κc χ₀ hχ)
          (Evolution.phaseDataOf (run c) k sv' σv' c.D (ΓOf Te).box.Cfloor (ΓOf Te).box.Chi
            (ΓOf Te).box.levFloor) (ΓOf Te).RJ
          (Evolution.historyOf T (run c) b k pn (ΓOf Te).box.Tera) (Evolution.rateHist (run c))
            ((run c).pl.ofSlow k sv') ((run c).pl.t (k + 1))) :
    ContinuousOn (Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl))
      (Icc Tower.flatScheme.u0 (if k = 1 then rbD2 else rsD2)) := by
  classical
  set pde := PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b
  have hDtopHi : (if k = 1 then rbD2 else rsD2) ≤ Tower.flatScheme.Dhi := by
    rw [Tower.flatScheme.Dhi_eq]; split_ifs <;> norm_num [rbD2, rsD2]
  have htk : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → T.pl.t k < (run c).pl.t (k + 1) :=
    fun c hcD ↦ (hsr c hcD).tD_gt.1.trans (hsr c hcD).tD_gt.2
  have hrecI : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → 1 ≤ k →
      ∀ s ∈ Ico (T.pl.t k) ((run c).pl.t (k + 1)), StageRecords pde Cr Cε En T (run c) k s :=
    fun c hcD _ s hs ↦ (hrec c hcD s ⟨hs.1, hs.2.le⟩).1
  have hSF : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ Te, (run c).pl.t (k + 1) + 1 ≤ Te →
      Evolution.StepFacts Kop χ₀ hχ T (run c) b k pn c ((run c).pl.t (k + 1)) (ΓOf Te) :=
    fun c hcD Te hTe ↦ (hA c (run c) _ Te c.lo c.le (htk c hcD) (hprun c hcD) (hB c hcD)
      (hreg c hcD) (hψ1 c hcD) (hrec c hcD) (hκC c hcD)
      (Evolution.notLandedBefore_of_isStageRun Kop pde T (run c) k c pn (hsr c hcD))
      (by linarith [hr1 Te])).1
  have hJ : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ Te, (run c).pl.t (k + 1) + 1 ≤ Te →
      ∀ t ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)), ∀ i : Fin (k + 1),
      ‖Evolution.nodeGrads (Evolution.frameOf T b k pn (ΓOf Te).box.Tera) Kop Pr κc
        (Evolution.recipeOps g Pr κc χ₀ hχ)
        (Evolution.historyOf T (run c) b k pn (ΓOf Te).box.Tera) (Evolution.rateHist (run c)) t i‖ <
          (ΓOf Te).RJ := fun c hcD Te hTe t ht i ↦ by
    linarith [((hSF c hcD Te hTe).gradJ t ht i).2, (hSF c hcD Te hTe).ρ_pos]
  have hAg := fun (c c' : Tower.ControlMember Tower.flatScheme)
      (hc : c.D ≤ (if k = 1 then rbD2 else rsD2)) (hc' : c'.D ≤ (if k = 1 then rbD2 else rsD2)) ↦
    Evolution.members_agree_preCrossing Cn Kop hK χ₀ hχ ηc T (run c) (run c') b hηb k pn c c' _ _
      (ΓOf (max ((run c).pl.t (k + 1)) ((run c').pl.t (k + 1)) + 1)) (hprun c hc) (hB c hc)
      (hSF c hc _ (add_le_add_left (le_max_left _ _) 1)).toStepFactsCore (hprun c' hc')
      (hB c' hc') (hSF c' hc' _ (add_le_add_left (le_max_right _ _) 1)).toStepFactsCore
      (hcwt c c' hc hc')
  have hland : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∃ sv σv : ℝ,
      Evolution.Crossed (run c) k sv ∧ Evolution.CrossSlope (run c) k sv σv ∧
      (run c).pl.t (k + 1) = (run c).pl.ofSlow k (sv + c.D) ∧
      (run c).pl.manStart (k + 1) ≤ (run c).pl.ofSlow k sv ∧
      (run c).pl.ofSlow k sv ≤ (run c).pl.t (k + 1) := by
    intro c hcD
    obtain ⟨ψref, hinit, _, hexc⟩ := (hsr c hcD).manoeuvre
    have hne := Tower.isPartialRun_of_isStageRun_aux_varpi (run c).pl k c.D ψref hinit hexc
    obtain ⟨sv, σv, hsv, hlt, heq, hder, -, hSD⟩ := hexc
    have ht : (run c).pl.t (k + 1) = (run c).pl.ofSlow k (sv + c.D) := by
      rw [← hSD, Tower.landing_continuous_aux_clock _ _ hne]
    have hm := (ofSlow_strictMono (hϖ c hcD)).monotone
    exact ⟨sv, σv, ⟨hsv, hlt, heq⟩, hder, ht, ofSlow_zero.symm.trans_le (hm hsv.le),
      (hm (by linarith [c.pos])).trans ht.ge⟩
  rw [Metric.continuousOn_iff]
  intro D₀ hD₀ ε hε
  set c₀ : Tower.ControlMember Tower.flatScheme := ⟨D₀, hD₀.1, hD₀.2.trans hDtopHi⟩
  have hc₀D : c₀.D ≤ (if k = 1 then rbD2 else rsD2) := hD₀.2
  obtain ⟨sv, σv, hx₀, hsl₀, ht₀, hms₀, hsvt₀⟩ := hland c₀ hc₀D
  have stepA : ∀ c : Tower.ControlMember Tower.flatScheme, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      ∃ σ : ℝ, Evolution.Crossed (run c) k sv ∧ Evolution.CrossSlope (run c) k sv σ ∧
      Evolution.CrossSlope (run c₀) k sv σ ∧ (run c).pl.varpiS k = (run c₀).pl.varpiS k ∧
      (run c).pl.psi0 (k + 1) = (run c₀).pl.psi0 (k + 1) ∧
      (run c).pl.manStart (k + 1) = (run c₀).pl.manStart (k + 1) ∧
      Evolution.RunsAgreeUpTo (run c₀) (run c) k ((run c₀).pl.ofSlow k sv) ∧
      (run c).pl.t (k + 1) = (run c₀).pl.ofSlow k (sv + c.D) := by
    intro c hcD
    obtain ⟨sv', σv', hx', hsl', ht', hms', hsvt'⟩ := hland c hcD
    obtain ⟨X1, X2⟩ := hAg c₀ c hc₀D hcD
    have key : Evolution.Crossed (run c) k sv ∧ ∃ σ, Evolution.CrossSlope (run c) k sv σ ∧
        Evolution.CrossSlope (run c₀) k sv σ ∧ (run c).pl.varpiS k = (run c₀).pl.varpiS k ∧
        (run c).pl.psi0 (k + 1) = (run c₀).pl.psi0 (k + 1) ∧
        (run c).pl.manStart (k + 1) = (run c₀).pl.manStart (k + 1) := by
      rcases le_total ((run c₀).pl.ofSlow k sv) ((run c).pl.ofSlow k sv') with hle | hle
      · obtain ⟨hxc, hslc, -, hϖe, hψe, hme⟩ := X2 sv σv (le_min (hms₀.trans hsvt₀)
          (hms₀.trans (hle.trans hsvt'))) hx₀ hsl₀ (le_min hsvt₀ (hle.trans hsvt'))
        exact ⟨hxc, σv, hslc, hsl₀, hϖe, hψe, hme⟩
      · obtain ⟨hxc, hslc, -, hϖe, hψe, hme⟩ := (hAg c c₀ hcD hc₀D).2 sv' σv'
          (le_min (hms'.trans hsvt') (hms'.trans (hle.trans hsvt₀))) hx' hsl'
          (le_min hsvt' (hle.trans hsvt₀))
        obtain rfl : sv' = sv := Evolution.crossed_unique (run c₀) k hxc hx₀
        exact ⟨hx', σv', hsl', hslc, hϖe.symm, hψe.symm, hme.symm⟩
    obtain ⟨hxc, σ, hslc, hsl0, hϖe, hψe, hme⟩ := key
    obtain rfl : sv' = sv := Evolution.crossed_unique (run c) k hx' hxc
    have hofs : (run c).pl.ofSlow k = (run c₀).pl.ofSlow k := by
      funext s; unfold Tower.TowerData.ofSlow; rw [hϖe, hme]
    exact ⟨σ, hxc, hslc, hsl0, hϖe, hψe, hme, X1 _ (le_min hsvt₀ (hofs ▸ hsvt'))
      (fun sv'' hx'' ↦ by rw [Evolution.crossed_unique (run c₀) k hx'' hx₀]), hofs ▸ ht'⟩
  set ϖ₀ := (run c₀).pl.varpiS k
  have hϖ₀pos : 0 < ϖ₀ := hϖ c₀ hc₀D
  set TeS := (run c₀).pl.t (k + 1) + (Tower.flatScheme.Dhi - Tower.flatScheme.u0) / ϖ₀ + 1
    with hTeS
  have hTeS : ∀ c : Tower.ControlMember Tower.flatScheme, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      (run c).pl.t (k + 1) + 1 ≤ TeS := by
    intro c hcD
    obtain ⟨-, -, -, -, -, -, -, -, htc⟩ := stepA c hcD
    have h1 := Evolution.ofSlow_sub (run c₀) k sv c.D c₀.D
    rw [← htc, ← ht₀] at h1
    linarith [div_le_div_of_nonneg_right (by linarith [c.le, c₀.lo] :
      c.D - c₀.D ≤ Tower.flatScheme.Dhi - Tower.flatScheme.u0) hϖ₀pos.le]
  have hTeS' : ∀ c : Tower.ControlMember Tower.flatScheme, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      (run c).pl.t (k + 1) + (ΓOf TeS).r ≤ TeS :=
    fun c hcD ↦ by linarith [hTeS c hcD, hr1 TeS]
  set Γ := ΓOf TeS
  obtain ⟨K, M, hK0, hM, hTMC⟩ :=
    Evolution.members_close_overTilt Kop hK χ₀ hχ ηc Cn Cr Cε En T b hηb k pn Γ
  have hden : 0 < K + 2 * M / ϖ₀ + 1 := by positivity
  refine ⟨ε / (K + 2 * M / ϖ₀ + 1), div_pos hε hden, fun D' hD' hdist ↦ ?_⟩
  set c' : Tower.ControlMember Tower.flatScheme := ⟨D', hD'.1, hD'.2.trans hDtopHi⟩
  have hc'D : c'.D ≤ (if k = 1 then rbD2 else rsD2) := hD'.2
  obtain ⟨σ, hxc, hslc, hsl0, hϖe, hψe, hme, hag, htc⟩ := stepA c' hc'D
  have hΓ₀ := hSF c₀ hc₀D TeS (hTeS c₀ hc₀D)
  have hΓ' := hSF c' hc'D TeS (hTeS c' hc'D)
  have hofs : ∀ s, (run c').pl.ofSlow k s = (run c₀).pl.ofSlow k s := by
    intro s; unfold Tower.TowerData.ofSlow; rw [hϖe, hme]
  have hmono := (ofSlow_strictMono hϖ₀pos).monotone
  have hag' : Evolution.RunsAgreeUpTo (run c') (run c₀) k ((run c').pl.ofSlow k sv) := by
    refine (hAg c' c₀ hc'D hc₀D).1 _ (le_min ?_ ?_)
      (fun sv'' hx'' ↦ by rw [Evolution.crossed_unique (run c') k hx'' hxc])
    · rw [hofs, htc]; exact hmono (by linarith [c'.pos])
    · rw [hofs, ht₀]; exact hmono (by linarith [c₀.pos])
  have hl' : (run c').pl.ofSlow k (sv + c'.D) ≤ (run c').pl.t (k + 1) := by
    rw [hofs]; exact htc.ge
  obtain ⟨C1, L1⟩ := hTMC (run c₀) (run c') c₀ c' _ _ sv σ (hcwt c₀ c' hc₀D hc'D) (hprun c₀ hc₀D)
      (hB c₀ hc₀D) hΓ₀.toStepFactsCore (hrecI c₀ hc₀D) (hwf c₀ hc₀D)
    (hJ c₀ hc₀D TeS (hTeS c₀ hc₀D)) (hCI c₀ TeS hc₀D (hTeS' c₀ hc₀D)) (hprun c' hc'D) (hB c' hc'D)
      hΓ'.toStepFactsCore (hrecI c' hc'D) (hwf c' hc'D)
    (hJ c' hc'D TeS (hTeS c' hc'D)) (hCI c' TeS hc'D (hTeS' c' hc'D)) hx₀ hsl0 hxc hslc ht₀.ge hl'
      hag hϖe hψe hme hϖ₀pos
  obtain ⟨-, L2⟩ := hTMC (run c') (run c₀) c' c₀ _ _ sv σ (hcwt c' c₀ hc'D hc₀D) (hprun c' hc'D)
      (hB c' hc'D) hΓ'.toStepFactsCore (hrecI c' hc'D) (hwf c' hc'D)
    (hJ c' hc'D TeS (hTeS c' hc'D)) (hCI c' TeS hc'D (hTeS' c' hc'D)) (hprun c₀ hc₀D) (hB c₀ hc₀D)
      hΓ₀.toStepFactsCore (hrecI c₀ hc₀D) (hwf c₀ hc₀D)
    (hJ c₀ hc₀D TeS (hTeS c₀ hc₀D)) (hCI c₀ TeS hc₀D (hTeS' c₀ hc₀D)) hxc hslc hx₀ hsl0 hl' ht₀.ge
      hag' hϖe.symm hψe.symm hme.symm (hϖ c' hc'D)
  set Z₀ := Evolution.historyOf T (run c₀) b k pn Γ.box.Tera
  set Z' := Evolution.historyOf T (run c') b k pn Γ.box.Tera
  have hW₀ := Evolution.whatD_eq_coord T (run c₀) b k pn Γ.box.Tera ((run c₀).pl.t (k + 1))
      (htk c₀ hc₀D).le ((hsr c₀ hc₀D).agrees.pl.times k le_rfl).1
  have hW' := Evolution.whatD_eq_coord T (run c') b k pn Γ.box.Tera ((run c').pl.t (k + 1))
      (htk c' hc'D).le ((hsr c' hc'D).agrees.pl.times k le_rfl).1
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = (run c₀).pl.t (k + 1) := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = (run c').pl.t (k + 1) := ⟨_, rfl⟩
  obtain ⟨tm, htm⟩ : ∃ tm, tm = (run c₀).pl.ofSlow k (sv + min c₀.D c'.D) := ⟨_, rfl⟩
  have hcd : |c₀.D - c'.D| = |D' - D₀| := abs_sub_comm D₀ D'
  have hΔ1 : |tm - t1| ≤ |D' - D₀| / ϖ₀ := by
    rw [htm, ht1, ht₀, Evolution.ofSlow_sub, abs_div, abs_of_pos hϖ₀pos]
    exact div_le_div_of_nonneg_right (Tower.landing_continuous_aux_min c₀.D c'.D).1 hϖ₀pos.le
  have hΔ2 : |t2 - tm| ≤ |D' - D₀| / ϖ₀ := by
    rw [htm, ht2, htc, Evolution.ofSlow_sub, abs_div, abs_of_pos hϖ₀pos]
    exact div_le_div_of_nonneg_right (Tower.landing_continuous_aux_min c₀.D c'.D).2 hϖ₀pos.le
  have hmin0 : 0 ≤ min c₀.D c'.D := (lt_min c₀.pos c'.pos).le
  have e1 : ‖Z' t2 - Z' tm‖ ≤ M * |t2 - tm| := L2 t2
    (by rw [hofs, hofs, ht2, htc]; exact ⟨hmono (by linarith [c'.pos]), le_rfl⟩) tm
    (by
      rw [hofs, hofs, htm]
      exact ⟨hmono (by linarith), hmono (by linarith [min_le_right c₀.D c'.D])⟩)
  have e2 : ‖Z₀ tm - Z' tm‖ ≤ K * |c₀.D - c'.D| :=
    C1 tm (by rw [htm]; exact ⟨hmono (by linarith), le_rfl⟩)
  have e3 : ‖Z₀ tm - Z₀ t1‖ ≤ M * |tm - t1| := L1 tm
    (by rw [htm]; exact ⟨hmono (by linarith), hmono (by linarith [min_le_left c₀.D c'.D])⟩) t1
    (by rw [ht1, ht₀]; exact ⟨hmono (by linarith [c₀.pos]), le_rfl⟩)
  rw [Real.dist_eq, landingFn_flatScheme_eq k run c', landingFn_flatScheme_eq k run c₀,
    hW', hW₀, ← ht1, ← ht2]
  rw [Real.dist_eq, lt_div_iff₀ hden] at hdist
  calc _ ≤ ‖Z' t2 - Z₀ t1‖ := Evolution.coord_sub_le _ (Z' t2) (Z₀ t1) (Fin.last k)
    _ = ‖(Z' t2 - Z' tm) - (Z₀ tm - Z' tm) + (Z₀ tm - Z₀ t1)‖ := by congr 1; abel
    _ ≤ ‖Z' t2 - Z' tm‖ + ‖Z₀ tm - Z' tm‖ + ‖Z₀ tm - Z₀ t1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ M * (|D' - D₀| / ϖ₀) + K * |D' - D₀| + M * (|D' - D₀| / ϖ₀) := by
        rw [hcd] at e2
        exact add_le_add (add_le_add (e1.trans (mul_le_mul_of_nonneg_left hΔ2 hM)) e2)
          (e3.trans (mul_le_mul_of_nonneg_left hΔ1 hM))
    _ = (K + 2 * M / ϖ₀) * |D' - D₀| := by ring
    _ ≤ (K + 2 * M / ϖ₀ + 1) * |D' - D₀| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < ε := by rwa [mul_comm] at hdist

section Gain21
variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}

/-- The entry tilt factor `entryXOf m` lies in `[0, 1]`. -/
theorem entryXOf_mem_Icc (m : ℕ) : Tower.TowerData.entryXOf m ∈ Icc (0 : ℝ) 1 := by
  unfold Tower.TowerData.entryXOf; split_ifs <;> norm_num

/-- Scale ratios of the selected run: the level scale, `ϖ/ψ₀` and the background rate `σ_B` are
positive and their ratios are at most `1.0206`, `1.0595` and `1.006`. -/
private theorem habR_of_selected_run_aux_scales {ψ₀ lam ϖ σB : ℝ} (hψ : 0 < ψ₀) (hϖ : 0 < ϖ)
    (hls : 0.95 ≤ lam ∧ lam ≤ 1.014) (hσB : 0.9936 * (ϖ / ψ₀) ≤ σB ∧ σB ≤ 1.006 * (ϖ / ψ₀)) :
    0 < σB ∧ 0 < lam ∧ 0 < lam * ϖ / (ψ₀ * σB) ∧ lam * ϖ / (ψ₀ * σB) ≤ 1.0206 ∧
    0 < ϖ / (ψ₀ * lam * σB) ∧ ϖ / (ψ₀ * lam * σB) ≤ 1.0595 ∧ σB / (ϖ / ψ₀) ≤ 1.006 := by
  have hϖψ : 0 < ϖ / ψ₀ := div_pos hϖ hψ
  have hσBpos : 0 < σB := lt_of_lt_of_le (by positivity) hσB.1
  have hl0 : 0 < lam := by linarith [hls.1]
  have hψσ : 0.9936 * ϖ ≤ ψ₀ * σB := by
    have h := hσB.1
    rw [← mul_div_assoc, div_le_iff₀ hψ] at h
    linarith
  refine ⟨hσBpos, hl0, by positivity, ?_, by positivity, ?_, (div_le_iff₀ hϖψ).2 hσB.2⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hls.2 hϖ.le]
  · rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hls.1 (mul_pos hψ hσBpos).le]

/-- Numerical facts for `ρ = (10⁴/ψ₀)²`: `ρ^(-1/2) = ψ₀/10⁴`, `ρ ≥ 42`, and
`36 ρ^(-1/2)/ψ₀ + 0.018 ψ₀ ≤ log 2 / 2`. -/
private theorem habR_of_selected_run_aux_rho {ψ₀ : ℝ} (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100) :
    ((1e4 / ψ₀) ^ 2) ^ (-(1 / 2 : ℝ)) = ψ₀ / 1e4 ∧ 0 ≤ ((1e4 / ψ₀) ^ 2) ^ (-(1 / 4 : ℝ)) ∧
    (42 : ℝ) ≤ (1e4 / ψ₀) ^ 2 ∧ 36 * ((1e4 / ψ₀) ^ 2) ^ (-(1 / 2 : ℝ)) / ψ₀ + 0.018 * ψ₀ ≤
      Real.log 2 / 2 := by
  have hρ : ((1e4 / ψ₀) ^ 2) ^ (-(1 / 2 : ℝ)) = ψ₀ / 1e4 := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    field_simp
  have h6 : (1e6 : ℝ) ≤ 1e4 / ψ₀ := by rw [le_div_iff₀ hψ]; linarith
  refine ⟨hρ, Real.rpow_nonneg (by positivity) _, by nlinarith, ?_⟩
  rw [hρ, show 36 * (ψ₀ / 1e4) / ψ₀ = 0.0036 by field_simp; ring]
  linarith [Real.log_two_gt_d9]

/-- The flat over-tilt control along a continuous `C` is continuous. -/
private theorem habR_of_selected_run_aux_ctl_cont (ψ₀ σv D sv : ℝ) {Cf : ℝ → ℝ} {I : Set ℝ}
    (hC : ContinuousOn Cf I) (hC0 : ∀ s ∈ I, Cf s ≠ 0) :
    ContinuousOn (fun s ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) (Cf s)) I := by
  have hH : Continuous flatStep := ReducedSystem.flatStep_contDiff.continuous
  unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta ReducedSystem.flatHump bProfile
  fun_prop (disch := assumption)

/-- After the crossing the dressed `b` coefficient is nonpositive and at most `0.36` in size. -/
private theorem habR_of_selected_run_aux_bpost {κb e cs β : ℝ} (hκb0 : 0 < κb) (hκb1 : κb ≤ 1.0595)
    (he : |e| ≤ 0.0015)
    (hcs0 : 0 < cs) (hcs1 : cs ≤ 1) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 1.33) :
    κb * ((1 + e) * (cs * (1 - β))) ≤ 0 ∧ |κb * ((1 + e) * (cs * (1 - β)))| ≤ 0.36 := by
  obtain ⟨he1, he2⟩ := abs_le.1 he
  have hY0 : 0 ≤ cs * (β - 1) := mul_nonneg hcs0.le (by linarith)
  have hX0 : 0 ≤ (1 + e) * (cs * (β - 1)) := mul_nonneg (by linarith) hY0
  have hX1 : (1 + e) * (cs * (β - 1)) ≤ 1.0015 * 0.33 := mul_le_mul (by linarith)
    (by linarith [mul_le_mul_of_nonneg_left (show β - 1 ≤ 0.33 by linarith) hcs0.le]) hY0
    (by norm_num)
  rw [show κb * ((1 + e) * (cs * (1 - β))) = -(κb * ((1 + e) * (cs * (β - 1)))) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg hκb0.le hX0)]
  exact ⟨neg_nonpos.2 (mul_nonneg hκb0.le hX0),
    (mul_le_mul hκb1 hX1 hX0 (by norm_num)).trans (by norm_num)⟩

/-- After the crossing the dressed `a` coefficient is positive, at most `1.32`, and at most
`1.3 ψ₀²` once `C ≥ 0.9999`. -/
private theorem habR_of_selected_run_aux_apost {κa e ψ₀ C : ℝ} (hκa0 : 0 < κa) (hκa1 : κa ≤ 1.0206)
    (he : |e| ≤ 0.0015) (hψ : 0 < ψ₀) :
    (0 < κa * ((1 + e) * (ψ₀ ^ 2 / feedDen ψ₀ C)) ∧
      κa * ((1 + e) * (ψ₀ ^ 2 / feedDen ψ₀ C)) ≤ 1.32) ∧
    (0.9999 ≤ C → κa * ((1 + e) * (ψ₀ ^ 2 / feedDen ψ₀ C)) ≤ 1.3 * ψ₀ ^ 2) := by
  obtain ⟨he1, he2⟩ := abs_le.1 he
  have hm : 0 < feedDen ψ₀ C := by simp only [feedDen]; positivity
  have hX0 : 0 < ψ₀ ^ 2 / feedDen ψ₀ C := by positivity
  have hX1 : ψ₀ ^ 2 / feedDen ψ₀ C ≤ 1 := by
    rw [div_le_one hm]; simp only [feedDen]; nlinarith [sq_nonneg C]
  have hY0 : 0 ≤ (1 + e) * (ψ₀ ^ 2 / feedDen ψ₀ C) := mul_nonneg (by linarith) hX0.le
  refine ⟨⟨mul_pos hκa0 (mul_pos (by linarith) hX0), ?_⟩, fun hC ↦ ?_⟩
  · nlinarith [mul_le_mul (show 1 + e ≤ 1.0015 by linarith) hX1 hX0.le (by norm_num)]
  · have hfd : 0.9998 ≤ feedDen ψ₀ C := by simp only [feedDen]; nlinarith
    calc κa * ((1 + e) * (ψ₀ ^ 2 / feedDen ψ₀ C))
        ≤ 1.0206 * (1.0015 * (ψ₀ ^ 2 / 0.9998)) := mul_le_mul hκa1 (mul_le_mul (by linarith)
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hfd) hX0.le (by norm_num)) hY0
          (by norm_num)
      _ = (1.0206 * (1.0015 / 0.9998)) * ψ₀ ^ 2 := by ring
      _ ≤ 1.3 * ψ₀ ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ψ₀)

/-- From `0.95 ≤ λ ≤ 1.014` and the reduced ratio bounds, the drive in recipe units satisfies
`V/(ψ₀ λ) ≤ 0.32 Θ/ψ₀` and `0.619 Θ ≤ V/(ψ₀ λ)`. -/
private theorem habR_of_selected_run_aux_WG {ψ₀ lam Θ V : ℝ} (hψ : 0 < ψ₀)
    (hls : 0.95 ≤ lam ∧ lam ≤ 1.014) (hΘ : 0 < Θ)
    (hr1 : V / Θ ≤ 0.3015) (hr2 : 0.63 * ψ₀ ≤ V / Θ) :
    V / (ψ₀ * lam) ≤ 0.32 / ψ₀ * Θ ∧ 0.619 * Θ ≤ V / (ψ₀ * lam) := by
  have hl0 : 0 < lam := by linarith [hls.1]
  rw [div_le_iff₀ hΘ] at hr1
  rw [le_div_iff₀ hΘ] at hr2
  constructor
  · rw [div_le_iff₀ (by positivity), show 0.32 / ψ₀ * Θ * (ψ₀ * lam) = 0.32 * (lam * Θ) by
      field_simp]
    linarith [mul_le_mul_of_nonneg_right hls.1 hΘ.le]
  · rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hls.2 (mul_pos hψ hΘ).le, mul_pos hψ hΘ]

/-- Growth conditions of the selected run: there is a time `tv` inside the stage such that every
kinematic recipe of layer `k + 1` satisfies the ring growth condition `HabRing` with rate
`(10⁴/ψ₀)²` on `[tv, t_{k+1}]` and the selected dip condition. -/
theorem habR_of_selected_run (hW : LandingWindowsW) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cn : ℝ → ℝ) (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (hcD : c.D ≤ if k = 1 then rbD2 else rsD2)
    (βnext Λnext aPrevNext : ℝ) (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext
      aPrevNext (T'.pl.t (k + 1)))
    (hreg : T'.RunRegular k (T'.pl.t (k + 1)))
    (htkms : T.pl.t k ≤ T'.pl.manStart (k + 1))
    (hmsT : T'.pl.manStart (k + 1) < T'.pl.t (k + 1))
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ8 : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
        (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 → T'.pl.ofSlow k sv ≤ T'.pl.t (k + 1) → 1 ≤ sv)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k) 0 (T'.pl.slow k (T'.pl.t (k + 1))))
    (hland : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
        (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 → T'.pl.slow k (T'.pl.t (k + 1)) = sv + c.D)
    (hCpost : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1)),
      (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s')
        (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u)
    (hpark : T'.pl.whatD (k + 1) (T'.pl.t (k + 1)) = 0)
    (hwpos : ∀ t ∈ Ioo (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1)), 0 < T'.pl.whatD (k + 1) t)
    (hgrowth : ∀ u ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)), 0 < T'.pl.growth (k + 1) u)
    (hls : 0.95 ≤ T'.pl.levelScale k ∧ T'.pl.levelScale k ≤ 1.014)
    (hσB : 0.9936 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)) ≤
      (T'.nbg (k + 1) (T'.pl.t (k + 1))).sigma κc ∧
      (T'.nbg (k + 1) (T'.pl.t (k + 1))).sigma κc ≤ 1.006 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)))
    (hw : 0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
      T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
      T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ≤ 3 / 2)
    (hμ : ContinuousOn (T'.nbg (k + 1) (T'.pl.t (k + 1))).mu
      (Icc (T'.nbg (k + 1) (T'.pl.t (k + 1))).tIn (T'.nbg (k + 1) (T'.pl.t (k + 1))).τ))
    (hburn : T.pl.t k + 2 / (T'.nbg (k + 1) (T'.pl.t (k + 1))).sigma κc ≤ T'.pl.manStart (k + 1))
    (hwinR : ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) (T'.pl.t (k + 1))),
      T'.IsKinOnRing (k + 1) (T'.pl.t (k + 1)) R →
      (ContinuousOn R.ac (Icc (T'.nbg (k + 1) (T'.pl.t (k + 1))).tIn
        (T'.nbg (k + 1) (T'.pl.t (k + 1))).τ) ∧
        ContinuousOn R.bc (Icc (T'.nbg (k + 1) (T'.pl.t (k + 1))).tIn
          (T'.nbg (k + 1) (T'.pl.t (k + 1))).τ)) ∧
      ∀ u ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)), 0 < R.ac u ∧ R.ac u ≤ 1.32 ∧ 0 < R.bc u ∧
        (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) (T'.pl.t (k + 1))).sigma κc →
          R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2))
    (hwinWG : ∀ u ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)),
      T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
      (T.pl.t k + 2 / (T'.nbg (k + 1) (T'.pl.t (k + 1))).sigma κc ≤ u →
        0.619 * T'.pl.growth (k + 1) u ≤ T'.pl.whatD (k + 1) u)) :
    ∃ tv : ℝ, T.pl.t k < tv ∧ tv < T'.pl.t (k + 1) ∧
      ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) (T'.pl.t (k + 1))),
        T'.IsKinOnRing (k + 1) (T'.pl.t (k + 1)) R →
        Layer.HabRing R (T'.pl.psi0 (k + 1)) ((1e4 / T'.pl.psi0 (k + 1)) ^ 2) tv (T'.pl.t (k + 1))
          (T'.pl.t (k + 1)) ∧
        Layer.HabSelDip R tv (T'.pl.t (k + 1)) 0 := by
  have hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  have htkT : T.pl.t k < T'.pl.t (k + 1) := by linarith
  have hA := hrun.1
  set ψ₀ := T'.pl.psi0 (k + 1)
  set TT := T'.pl.t (k + 1)
  set ms := T'.pl.manStart (k + 1)
  set σB := (T'.nbg (k + 1) TT).sigma κc
  have hRB : d.InRealizedBigBox :=
    (Nat.lt_or_ge k 2).elim (fun _ ↦ hbig (by omega)) fun h ↦ growth_tail_ring_aux_box (hsmall h)
  have hcD' : c.D ≤ rbD2 := hcD.trans (by split_ifs <;> norm_num [rbD2, rsD2])
  have hD0 : 0 < c.D := c.pos
  have hsof := Tower.landing_continuous_aux_clock _ _ hϖ.ne'
  have hofs := slow_ofSlow hϖ.ne'
  have hofmono := ofSlow_strictMono hϖ
  have hsmono := slow_strictMono hϖ
  have hof0 : T'.pl.ofSlow k 0 = ms := ofSlow_zero
  have hzV : ∀ s, (T'.pl.zOf k s).V =
      ψ₀ * T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.ofSlow k s) := fun _ ↦ rfl
  have hzC : ∀ s, (T'.pl.zOf k s).C = T'.pl.childC k (T'.pl.ofSlow k s) := fun _ ↦ rfl
  set Θ₀ := T'.pl.growth (k + 1) ms
  set w := T'.pl.levelScale k * T'.pl.whatD (k + 1) ms / Θ₀ with hwdef
  set X := Tower.TowerData.entryXOf (k + 1)
  have hbox : IsBoxPoint ψ₀ X Θ₀ w :=
    ⟨⟨hψ₀, hψ100, entryXOf_mem_Icc (k + 1), ⟨by linarith [hw.1], hw.2⟩,
      InBox.cell_of_le hψ₀ hψ8 (entryXOf_mem_Icc (k + 1)).2⟩, hΘ₀⟩
  have hls0 : 0 < T'.pl.levelScale k := by linarith [hls.1]
  obtain ⟨hσBpos, -, hκa0, hκa1, hκb0, hκb1, hqσ⟩ := habR_of_selected_run_aux_scales hψ₀ hϖ hls hσB
  set κa := T'.pl.levelScale k * T'.pl.varpiS k / (ψ₀ * σB)
  set κb := T'.pl.varpiS k / (ψ₀ * T'.pl.levelScale k * σB)
  obtain ⟨sv, σv, hsv0, -, hz0, -, hsolpre, hbefore, hpost, -⟩ :=
    theoremHR_runDressed_aux_preCrossing K hK χ₀ hχ η Cn b T T' k c βnext Λnext aPrevNext TT hSR
      hrun hreg hϖ hψ₀ hΘ₀ hsvc (by linarith) TT ⟨hmsT.le, le_rfl⟩ d hd1 hsol
  have hz0' : T'.pl.zOf k 0 = rsInit ψ₀ X Θ₀ (w * Θ₀) := by
    rw [hz0, hwdef, div_mul_cancel₀ _ hΘ₀.ne']
  have hslowT_pos : 0 < T'.pl.slow k TT := mul_pos hϖ (sub_pos.2 hmsT)
  have hsvT : sv ≤ T'.pl.slow k TT := by
    by_contra! hlt
    rw [min_eq_left hlt.le] at hsolpre hbefore
    have hrb := (ratio_band_prefix hW ψ₀ X Θ₀ w hbox d hd1 hRB (T'.pl.zOf k) _ hz0' hsolpre
      hbefore _ ⟨hslowT_pos.le, le_rfl⟩).2
    rw [hzV, hsof, hpark, mul_zero, zero_div] at hrb
    exact (lt_min (mul_pos hψ₀ (by linarith [hw.1])) (by positivity)).not_ge hrb
  obtain ⟨hbef, hcross, -, hsv1, hσveq, ⟨Rpc, hRx, hRsv⟩, -, hsolpost⟩ := hpost hsvT
  have hslowT : T'.pl.slow k TT = sv + c.D := hland sv hsv0 hbef hcross
  rw [min_eq_right hsvT] at hsolpre hbefore
  rw [hslowT, min_self] at hsolpost
  set tv := T'.pl.ofSlow k sv with htvdef
  have htv_ms : ms < tv := hof0.symm.trans_lt (hofmono hsv0)
  have hTof : TT = T'.pl.ofSlow k (sv + c.D) := by rw [← hslowT, hsof]
  have htv_T : tv < TT := hTof ▸ hofmono (lt_add_of_pos_right sv c.pos)
  have hslowtv : T'.pl.slow k tv = sv := hofs sv
  have hCpost' : ∀ s ∈ Icc sv (T'.pl.slow k TT), ψ₀ / Real.tan ψ₀ ≤ (T'.pl.zOf k s).C :=
    fun s hs ↦ hCpost _ ⟨hof0.symm.trans_le (hofmono.monotone (hsv0.le.trans hs.1)),
      (hsof TT).le.trans' (hofmono.monotone hs.2)⟩ ⟨sv, ⟨hsv0.le, (hofs s).ge.trans' hs.1⟩, hcross⟩
  obtain ⟨-, -, -, hctlpost, hcrossF, hyF⟩ :=
    dressedPrefix_facts_at hW ψ₀ X Θ₀ w hbox d hd1 hRB (T'.pl.zOf k) (T'.pl.slow k TT) sv σv c.D
      hslowT_pos.le hsv0 c.pos hcD' hz0' (by rwa [min_eq_right hsvT])
      (by rwa [min_eq_right hsvT])
      (fun _ ↦ ⟨hcross, hsv1, hσveq, ⟨Rpc, hRx, hRsv⟩, by rwa [hslowT, min_self]⟩)
      (fun _ ↦ hslowT.le) hCpost'
  obtain ⟨-, hC9999, -⟩ := hcrossF hsvT
  obtain ⟨y, hy, hzy, -⟩ := hyF hsvT
  have hrb := ratio_band_prefix hW ψ₀ X Θ₀ w hbox d hd1 hRB (T'.pl.zOf k) sv hz0' hsolpre hbefore
  obtain ⟨hVanti, hβband, -⟩ := overTilt_dip_floor hW ψ₀ X Θ₀ w hbox d hd1 hRB Rpc c.D
    ⟨c.pos, hcD'⟩ y (by rw [hRx, hRsv, ← hσveq]; exact hy)
  rw [hRsv] at hVanti
  rw [hRsv, hRx, ← hσveq] at hβband
  have hVnn : ∀ s ∈ Icc sv (sv + c.D), 0 ≤ (y s).V := fun s hs ↦ by
    have hVend : (y (sv + c.D)).V = 0 := by
      rw [← hzy ⟨by linarith, by rw [hslowT]⟩, hzV, ← hslowT, hsof, hpark, mul_zero]
    simpa only [hVend] using hVanti hs (right_mem_Icc.2 (by linarith)) hs.2
  have hΘymono : MonotoneOn (fun s ↦ (y s).Θ) (Icc sv (sv + c.D)) := by
    have hd : ∀ t ∈ Ioo sv (sv + c.D), HasDerivAt (fun s ↦ (y s).Θ)
        ((1 + d.ε₂ t) * ((y t).V / feedDen ψ₀ (y t).C)) t := fun t ht ↦ by
      simpa [ReducedSystem.flatOverTiltField, St.Θ, St.V, St.C] using
        hasDerivAt_pi.mp (hy.2.2 t ht) 2
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuous_apply 2).comp_continuousOn hy.2.1) ?_ ?_ <;> rw [interior_Icc] <;> intro t ht
    · exact (hd t ht).differentiableAt.differentiableWithinAt
    · rw [(hd t ht).deriv]
      exact mul_nonneg (by linarith [neg_abs_le (d.ε₂ t), hRB.eps2 t])
        (div_nonneg (hVnn t (Ioo_subset_Icc_self ht)) (by simp only [feedDen]; positivity))
  have hGz : ∀ t, T'.pl.growth (k + 1) t = (T'.pl.zOf k (T'.pl.slow k t)).Θ :=
    fun t ↦ by rw [growth_tail_ring_aux_zOf, hsof]
  have hWz : ∀ t, T'.pl.whatD (k + 1) t =
      (T'.pl.zOf k (T'.pl.slow k t)).V / (ψ₀ * T'.pl.levelScale k) := fun t ↦ by
    rw [hzV, hsof]; field_simp
  have hslow_mem_pre : ∀ t ∈ Icc ms tv, T'.pl.slow k t ∈ Icc 0 sv := fun t ht ↦
    ⟨(mul_eq_zero_of_right _ (sub_self ms)).symm.trans_le (hsmono.monotone ht.1),
      (hsmono.monotone ht.2).trans_eq hslowtv⟩
  have hslow_mem_post : ∀ t ∈ Icc tv TT, T'.pl.slow k t ∈ Icc sv (sv + c.D) := fun t ht ↦
    ⟨hslowtv.symm.trans_le (hsmono.monotone ht.1), (hsmono.monotone ht.2).trans_eq hslowT⟩
  have htorque : ∀ p C : ℝ, 0 ≤ ψ₀ * p → ψ₀ * p ≤ 1 / 2 →
      BoussinesqBlowup.torque ψ₀ p C = Real.cos (ψ₀ * p) * (1 - BoussinesqBlowup.overTilt ψ₀ p C) ∧
      0 < Real.cos (ψ₀ * p) ∧ Real.cos (ψ₀ * p) ≤ 1 := by
    intro p C h0 h1
    have hcos : 0 < Real.cos (ψ₀ * p) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    exact ⟨ReducedSystem.hab_h1_signs_torque_aux ψ₀ p C hψ₀.ne' hcos.ne', hcos, Real.cos_le_one _⟩
  have htInB : (T'.nbg (k + 1) TT).tIn = T.pl.t k := (hA.pl.times k le_rfl).1
  have hτB : (T'.nbg (k + 1) TT).τ = TT := rfl
  refine ⟨tv, lt_of_le_of_lt htkms htv_ms, htv_T, fun R hKR ↦ ?_⟩
  obtain ⟨hcontR, hwinR'⟩ := hwinR R hKR
  obtain ⟨-, hslowOf, -, -, hK0, -, -, -, -, hiv'⟩ :=
    dressedCoeffs_ident_along_run T T' k hA TT htkT R hKR hμ hϖ hψ₀ hls0 hΘ₀ htkms hσBpos hcontR
  have hidpre := hiv' d flatControl 0 sv le_rfl hsv0 hsvT hd1
    ReducedSystem.flatStep_contDiff.continuous.continuousOn hsolpre hgrowth
    fun t ht ↦ (hwpos t ⟨hof0.symm.trans_lt ht.1, ht.2.trans htv_T⟩).ne'
  rw [hof0] at hidpre
  have hpfc : ContinuousOn (fun s ↦
      ReducedSystem.flatOverTiltControl ψ₀ σv c.D (s - sv) (T'.pl.zOf k s).C)
      (Icc sv (sv + c.D)) :=
    habR_of_selected_run_aux_ctl_cont ψ₀ σv c.D sv
      ((continuous_apply 0).comp_continuousOn hsolpost.1)
      (fun s hs ↦ by
        have := hCpost' s (by rw [hslowT]; exact hs); change (T'.pl.zOf k s).C ≠ 0; linarith)
  have hidpost :=
    hiv' d (fun s ↦ ReducedSystem.flatOverTiltControl ψ₀ σv c.D (s - sv) (T'.pl.zOf k s).C) sv
      (sv + c.D) hsv0.le (lt_add_of_pos_right sv hD0) hslowT.ge hd1 hpfc hsolpost hgrowth
      fun t ht ↦ (hwpos t ⟨htv_ms.trans ht.1, ht.2.trans_eq hTof.symm⟩).ne'
  rw [← hTof] at hidpost
  have haOf : ∀ t, ReducedSystem.aOf ψ₀ (T'.pl.varpiS k / ψ₀) ms d (T'.pl.zOf k) t =
      (1 + d.ε₂ (T'.pl.slow k t)) * (ψ₀ ^ 2 / feedDen ψ₀ (T'.pl.zOf k (T'.pl.slow k t)).C) :=
    fun t ↦ by unfold ReducedSystem.aOf; rw [hslowOf]
  have hbOf : ∀ pf t, ReducedSystem.bOf ψ₀ (T'.pl.varpiS k / ψ₀) ms d pf (T'.pl.zOf k) t =
      (1 + d.ε₃ (T'.pl.slow k t)) * BoussinesqBlowup.torque ψ₀ (pf (T'.pl.slow k t))
        (T'.pl.zOf k (T'.pl.slow k t)).C := fun pf t ↦ by
    unfold ReducedSystem.bOf; rw [hslowOf]
  have hac_era : ∀ t ∈ Icc (T.pl.t k) TT, 0 < R.ac t ∧ R.ac t ≤ 1.32 := fun t ht ↦ by
    rcases le_or_gt t ms with h | h
    · exact ⟨(hwinR' t ⟨ht.1, h⟩).1, (hwinR' t ⟨ht.1, h⟩).2.1⟩
    have hid : R.ac t = κa * ReducedSystem.aOf ψ₀ (T'.pl.varpiS k / ψ₀) ms d (T'.pl.zOf k) t := by
      rcases le_or_gt t tv with h' | h'
      · exact (hidpre t ⟨h.le, h'⟩).1
      · exact (hidpost t ⟨h'.le, ht.2⟩).1
    rw [hid, haOf]
    exact (habR_of_selected_run_aux_apost (C := (T'.pl.zOf k (T'.pl.slow k t)).C) hκa0 hκa1
      (hRB.eps2 _) hψ₀).1
  have hbc_pre : ∀ t ∈ Ico ms tv, 0 < R.bc t := by
    intro t ht
    rw [(hidpre t ⟨ht.1, ht.2.le⟩).2, hbOf]
    have hs := hslow_mem_pre t ⟨ht.1, ht.2.le⟩
    obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux (T'.pl.slow k t)
    have htq : 0 < BoussinesqBlowup.torque ψ₀ (flatControl (T'.pl.slow k t))
        (T'.pl.zOf k (T'.pl.slow k t)).C :=
      ReducedSystem.torque_pos hψ₀ (mul_nonneg hψ₀.le h0)
        ((mul_le_mul hψ100 h1 h0 (by norm_num)).trans_lt (by linarith [Real.pi_gt_three]))
        (hbefore _ ⟨hs.1, (hsmono ht.2).trans_eq hslowtv⟩)
    exact mul_pos hκb0 (mul_pos
      (by linarith [neg_abs_le (d.ε₃ (T'.pl.slow k t)), hRB.eps3 (T'.pl.slow k t)]) htq)
  have hbc_tv : R.bc tv = 0 := by
    rw [(hidpre tv ⟨htv_ms.le, le_rfl⟩).2, hbOf, hslowtv]
    obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux sv
    obtain ⟨ht, -, -⟩ := htorque (flatControl sv) (T'.pl.zOf k sv).C (mul_nonneg hψ₀.le h0)
      ((mul_le_mul hψ100 h1 h0 (by norm_num)).trans (by norm_num))
    rw [ht, hzC sv, hcross]; ring
  have hbc_post : ∀ t ∈ Icc tv TT, R.bc t ≤ 0 ∧ |R.bc t| ≤ 0.36 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with heq | hgt
    · rw [← heq, hbc_tv]; norm_num
    have hs := hslow_mem_post t ht
    set s := T'.pl.slow k t with hsdef
    have hsgt : sv < s := by rw [← hslowtv, hsdef]; exact hsmono hgt
    rw [(hidpost t ht).2, hbOf]
    obtain ⟨hP0, hP1, hβid, hβ1⟩ := hctlpost hsvT s ⟨hsgt, by rw [hslowT]; exact hs.2⟩
    obtain ⟨htq, hcos, hcos1⟩ := htorque _ (T'.pl.zOf k s).C hP0 hP1
    have hβle : ReducedSystem.flatBeta ψ₀ σv c.D (s - sv) (T'.pl.zOf k s).C ≤ 1.33 := by
      have h := (hβband s hs).2
      rwa [← hzy ⟨hs.1, by rw [hslowT]; exact hs.2⟩] at h
    rw [htq, hβid]
    exact habR_of_selected_run_aux_bpost hκb0 hκb1 (hRB.eps3 s) hcos hcos1 hβ1 hβle
  have hbc_T : R.bc TT = 0 := by
    rw [(hidpost TT ⟨htv_T.le, le_rfl⟩).2, hbOf, hslowT, add_sub_cancel_left]
    obtain ⟨hP0, hP1, hβid, -⟩ := hctlpost hsvT (sv + c.D) ⟨by linarith, by rw [hslowT]⟩
    rw [add_sub_cancel_left] at hP0 hP1 hβid
    obtain ⟨htq, -, -⟩ := htorque _ (T'.pl.zOf k (sv + c.D)).C hP0 hP1
    rw [htq, hβid]
    have hβD : ReducedSystem.flatBeta ψ₀ σv c.D c.D (T'.pl.zOf k (sv + c.D)).C = 1 := by
      have hu0 : (0 : ℝ) < ReducedSystem.u0 := by unfold ReducedSystem.u0; norm_num
      have hDu0 : ReducedSystem.u0 ≤ c.D := by
        have := c.lo; rw [Tower.flatScheme.u0_eq] at this; unfold ReducedSystem.u0; linarith
      unfold ReducedSystem.flatBeta ReducedSystem.flatHump
      rw [ReducedSystem.flatStep_of_one_le (c.D / ReducedSystem.u0) ((one_le_div hu0).2 hDu0),
        sub_self c.D, zero_add, div_self hu0.ne', ReducedSystem.flatStep_of_one_le 1 le_rfl]
      ring
    rw [hβD]; ring
  have hWG_pre : ∀ t ∈ Icc ms tv, T'.pl.whatD (k + 1) t ≤ 0.32 / ψ₀ * T'.pl.growth (k + 1) t ∧
      0.619 * T'.pl.growth (k + 1) t ≤ T'.pl.whatD (k + 1) t := by
    intro t ht
    obtain ⟨hr1, hr2⟩ := hrb (T'.pl.slow k t) (hslow_mem_pre t ht)
    rw [hGz t, hWz t]
    exact habR_of_selected_run_aux_WG hψ₀ hls
      (by rw [← hGz]; exact hgrowth t ⟨htkms.trans ht.1, ht.2.trans htv_T.le⟩) hr1
      ((le_min ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hw.1 hψ₀.le)) le_rfl).trans hr2)
  have hRg : ∀ t ∈ Icc (T.pl.t k) TT, R.growth t = T'.pl.growth (k + 1) t := fun t ht ↦ (hK0 t ht).1
  have hRw : ∀ t ∈ Icc (T.pl.t k) TT, R.whatDc t = T'.pl.whatD (k + 1) t := fun t ht ↦ (hK0 t ht).2
  obtain ⟨hρ, _, hρ42, hρsmall⟩ := habR_of_selected_run_aux_rho hψ₀ hψ100
  have hint0 : ∀ f : ℝ → ℝ, σB * ∫ t in TT..TT, f t = 0 := fun f ↦ by simp
  refine ⟨⟨⟨?_, htv_T, le_rfl, le_of_eq hτB.symm⟩, ?_, ⟨hψ₀, hψ100.trans (by norm_num)⟩, hσBpos,
      hρ42, hρsmall, hμ, hcontR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, ⟨⟨le_rfl, by norm_num⟩, ?_, ?_⟩⟩
  · rw [htInB]; exact lt_of_le_of_lt htkms htv_ms
  · rw [htInB]; exact hburn.trans htv_ms.le
  · intro t ht; rw [htInB, hτB] at ht; exact (hac_era t ht).1
  · intro t ht; rw [htInB, hτB] at ht; exact (hac_era t ht).2
  · intro t ht; rw [htInB, hτB] at ht; rw [hRg t ht]; exact hgrowth t ht
  · intro t ht; rw [htInB] at ht; exact (hac_era t ⟨ht.1, ht.2.trans htv_T.le⟩).1
  · refine ⟨fun t ht ↦ ?_, hbc_tv⟩
    rw [htInB] at ht
    rcases le_or_gt t ms with h | h
    · exact (hwinR' t ⟨ht.1, h⟩).2.2.1
    · exact hbc_pre t ⟨h.le, ht.2⟩
  · intro t ht; rw [htInB] at ht
    rw [hRw t ⟨ht.1, ht.2.trans htv_T.le⟩, hRg t ⟨ht.1, ht.2.trans htv_T.le⟩]
    rcases le_or_gt t ms with h | h
    · exact (hwinWG t ⟨ht.1, h⟩).1
    · exact (hWG_pre t ⟨h.le, ht.2⟩).1
  · intro t ht; rw [htInB] at ht
    have ht' : t ∈ Icc (T.pl.t k) TT :=
      ⟨(le_add_of_nonneg_right (div_nonneg zero_le_two hσBpos.le)).trans ht.1, ht.2.trans htv_T.le⟩
    rw [hRw t ht', hRg t ht']
    rcases le_or_gt t ms with h | h
    · exact (hwinWG t ⟨ht'.1, h⟩).2 ht.1
    · exact (hWG_pre t ⟨h.le, ht.2⟩).2
  · intro t ht; rw [htInB] at ht
    exact (hwinR' t ⟨ht.1, ht.2.trans hburn⟩).2.2.2 ht.2
  · intro t ht; exact (hbc_post t ht).1
  · intro t ht
    refine ⟨?_, (hbc_post t ht).2⟩
    rw [(hidpost t ht).1, haOf]
    have hs := hslow_mem_post t ht
    exact (habR_of_selected_run_aux_apost (C := (T'.pl.zOf k (T'.pl.slow k t)).C) hκa0 hκa1
      (hRB.eps2 _) hψ₀).2 (hC9999.trans (hCpost' _ ⟨hs.1, by rw [hslowT]; exact hs.2⟩))
  · have hTtv : TT - tv = c.D / T'.pl.varpiS k := by
      rw [hTof, htvdef]; unfold Tower.TowerData.ofSlow; ring
    rw [hTtv, show σB * ψ₀ * (c.D / T'.pl.varpiS k) = σB / (T'.pl.varpiS k / ψ₀) * c.D by
      field_simp]
    have hD16 : c.D ≤ 1.558 := hcD'.trans (by norm_num [rbD2])
    linarith [mul_le_mul hqσ hD16 hD0.le (by norm_num)]
  · intro t ht; rw [le_antisymm ht.2 ht.1]; exact hbc_T
  · rw [hint0]; positivity
  · rw [hτB, hint0, hρ]; positivity
  · rw [hτB, hint0]; positivity
  · rw [hτB, hint0]; positivity
  · rw [hτB, hint0, hρ]; positivity
  · intro s' t hs' hst htT
    have hs'I : s' ∈ Icc (T.pl.t k) TT :=
      ⟨(lt_of_le_of_lt htkms htv_ms).le.trans hs', hst.trans htT⟩
    simp only [sub_zero, one_mul]
    rw [hRg s' hs'I, hRg t ⟨hs'I.1.trans hst, htT⟩, hGz, hGz]
    have h1 := hslow_mem_post s' ⟨hs', hst.trans htT⟩
    have h2 := hslow_mem_post t ⟨hs'.trans hst, htT⟩
    rw [hzy ⟨h1.1, by rw [hslowT]; exact h1.2⟩, hzy ⟨h2.1, by rw [hslowT]; exact h2.2⟩]
    exact hΘymono h1 h2 (hsmono.monotone hst)
  · rw [hRw TT ⟨htkT.le, le_rfl⟩]; exact hpark

/-- Birth factor of the selected run: with the growth tail bound after slow time `8/5` and
`growth(8/5) ≤ e^(Λ*)`, `growth(t_{k+1}) θ_seed ≤ 31 θ_park`, using `e^(9/20) ≤ 31`. -/
theorem hfam_of_Lr_aux_birth31_upper {g : RingGeom} {κc : ℝ} {Pr : Profiles} (hW : LandingWindowsW)
    (T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (c₀ Θ₀ w : ℝ) (hbox : IsBoxPoint (T'.pl.psi0 (k + 1)) c₀ Θ₀ w)
    (hψpos : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (d : ReducedSystem.Dressing) (hd : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (M : ReducedSystem.FlatManoeuvre (T'.pl.psi0 (k + 1)) c₀ Θ₀ w d) (hMD : M.D = c.D)
    (htraj : ∀ s ∈ Icc 0 M.SD, M.traj s = T'.pl.zOf k s)
    (hS : T'.pl.slow k (T'.pl.t (k + 1)) ≤ M.SD) (hϖ : 0 < T'.pl.varpiS k)
    (hΘpos : ∀ s ∈ Icc 0 M.SD, 0 < (M.traj s).Θ)
    (Λstar : ℝ) (hΛP : (T'.pl.P (k + 1)).Λ = Λstar)
    (hΛge : T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5)) ≤ Real.exp Λstar)
    (hmono : T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5)) ≤ T'.pl.growth (k + 1) (T'.pl.t (k + 1)))
    (h85 : T'.pl.ofSlow k (8 / 5) ≤ T'.pl.t (k + 1))
    (hseed : (T'.pl.P (k + 1)).thetaSeed =
      (T'.pl.P (k + 1)).thetaPark * Real.exp (-(T'.pl.P (k + 1)).Λ))
    (hθp : 0 ≤ (T'.pl.P (k + 1)).thetaPark) :
    T'.pl.growth (k + 1) (T'.pl.t (k + 1)) * (T'.pl.P (k + 1)).thetaSeed ≤
      31 * (T'.pl.P (k + 1)).thetaPark := by
  obtain ⟨htail, -⟩ := growth_tail_ring hW T' k hk c c₀ Θ₀ w hbox hψpos d hd hbig hsmall M
      hMD htraj hS hΘpos
  have hs : T'.pl.slow k (T'.pl.t (k + 1)) ∈ Icc (8 / 5 : ℝ) (T'.pl.slow k (T'.pl.t (k + 1))) :=
    ⟨(slow_ofSlow hϖ.ne' _).symm.trans_le ((slow_strictMono hϖ).monotone h85), le_rfl⟩
  have ht := htail _ hs
  rw [Tower.landing_continuous_aux_clock _ _ hϖ.ne'] at ht
  have h85pos : 0 < T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5)) := by
    have hmem : (8 / 5 : ℝ) ∈ Icc 0 M.SD := ⟨by norm_num, by linarith [hs.1, hS]⟩
    simpa [htraj _ hmem, growth_tail_ring_aux_zOf] using hΘpos _ hmem
  set G₀ := T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5))
  set G₁ := T'.pl.growth (k + 1) (T'.pl.t (k + 1))
  set Λ := (T'.pl.P (k + 1)).Λ
  have hG₁ : 0 < G₁ := h85pos.trans_le hmono
  have hlogG₀ : Real.log G₀ ≤ Λ := by
    rw [hΛP, ← Real.log_exp Λstar]; exact Real.log_le_log h85pos hΛge
  have hratio : G₁ * Real.exp (-Λ) ≤ Real.exp (9 / 20) := by
    rw [← Real.log_le_iff_le_exp (mul_pos hG₁ (Real.exp_pos _)),
      Real.log_mul hG₁.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  have he : Real.exp (9 / 20) ≤ 31 := by cega
  rw [hseed]
  linarith [mul_le_mul_of_nonneg_left (hratio.trans he) hθp]

/-- The selected run of stage `k + 1` has `growth(t_{k+1}) θ_seed ≤ 31 θ_park`. -/
theorem birth31_of_selected_run (hW : LandingWindowsW) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cn : ℝ → ℝ) (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (hcD : c.D ≤ if k = 1 then rbD2 else rsD2)
    (βnext Λnext aPrevNext : ℝ) (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext
      aPrevNext (T'.pl.t (k + 1)))
    (hreg : T'.RunRegular k (T'.pl.t (k + 1)))
    (hmsT : T'.pl.manStart (k + 1) < T'.pl.t (k + 1))
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1))
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
        (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 → T'.pl.ofSlow k sv ≤ T'.pl.t (k + 1) → 1 ≤ sv)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k) 0 (T'.pl.slow k (T'.pl.t (k + 1))))
    (hland : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
        (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 → T'.pl.slow k (T'.pl.t (k + 1)) = sv + c.D)
    (hCpost : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1)),
      (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s')
        (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u)
    (hpark : T'.pl.whatD (k + 1) (T'.pl.t (k + 1)) = 0)
    (hls : 0.95 ≤ T'.pl.levelScale k ∧ T'.pl.levelScale k ≤ 1.014)
    (hσB : 0.9936 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)) ≤
      (T'.nbg (k + 1) (T'.pl.t (k + 1))).sigma κc ∧
      (T'.nbg (k + 1) (T'.pl.t (k + 1))).sigma κc ≤ 1.006 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)))
    (hw : 0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
      T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
      T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ≤ 3 / 2)
    (hψ800 : T'.pl.psi0 (k + 1) ≤ 1 / 800) (hΛP : (T'.pl.P (k + 1)).Λ = Λnext)
    (hΛge : T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5)) ≤ Real.exp Λnext) :
    T'.pl.growth (k + 1) (T'.pl.t (k + 1)) * (T'.pl.P (k + 1)).thetaSeed ≤
      31 * (T'.pl.P (k + 1)).thetaPark := by
  set ψ₀ := T'.pl.psi0 (k + 1)
  set TT := T'.pl.t (k + 1)
  set ms := T'.pl.manStart (k + 1)
  have hRB : d.InRealizedBigBox :=
    (Nat.lt_or_ge k 2).elim (fun _ ↦ hbig (by omega)) fun h ↦ growth_tail_ring_aux_box (hsmall h)
  have hcD' : c.D ≤ rbD2 := hcD.trans (by split_ifs <;> norm_num [rbD2, rsD2])
  have hD0 : 0 < c.D := c.pos
  have hsof := Tower.landing_continuous_aux_clock _ _ hϖ.ne'
  have hofs := slow_ofSlow hϖ.ne'
  have hofmono := (ofSlow_strictMono hϖ).monotone
  have hof0 : T'.pl.ofSlow k 0 = ms := ofSlow_zero
  have hzV : ∀ s, (T'.pl.zOf k s).V =
      ψ₀ * T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.ofSlow k s) := fun _ ↦ rfl
  set Θ₀ := T'.pl.growth (k + 1) ms
  set w := T'.pl.levelScale k * T'.pl.whatD (k + 1) ms / Θ₀ with hwdef
  set X := Tower.TowerData.entryXOf (k + 1)
  have hbox : IsBoxPoint ψ₀ X Θ₀ w :=
    ⟨⟨hψ₀, hψ800.trans (by norm_num), entryXOf_mem_Icc (k + 1), ⟨by linarith [hw.1], hw.2⟩,
      InBox.cell_of_le hψ₀ hψ800 (entryXOf_mem_Icc (k + 1)).2⟩, hΘ₀⟩
  -- the level-scale and rate windows `hls`, `hσB` are not needed for the birth bound
  have _ := habR_of_selected_run_aux_scales hψ₀ hϖ hls hσB
  obtain ⟨sv, σv, hsv0, -, hz0, -, hsolpre, hbefore, hpost, -⟩ :=
    theoremHR_runDressed_aux_preCrossing K hK χ₀ hχ η Cn b T T' k c βnext Λnext aPrevNext TT hSR
      hrun hreg hϖ hψ₀ hΘ₀ hsvc (by linarith) TT ⟨hmsT.le, le_rfl⟩ d hd1 hsol
  have hz0' : T'.pl.zOf k 0 = rsInit ψ₀ X Θ₀ (w * Θ₀) := by
    rw [hz0, hwdef, div_mul_cancel₀ _ hΘ₀.ne']
  have hslowT_pos : 0 < T'.pl.slow k TT := mul_pos hϖ (sub_pos.2 hmsT)
  have hsvT : sv ≤ T'.pl.slow k TT := by
    by_contra! hlt
    rw [min_eq_left hlt.le] at hsolpre hbefore
    have hrb := (ratio_band_prefix hW ψ₀ X Θ₀ w hbox d hd1 hRB (T'.pl.zOf k) _ hz0' hsolpre
      hbefore _ ⟨hslowT_pos.le, le_rfl⟩).2
    rw [hzV, hsof, hpark, mul_zero, zero_div] at hrb
    exact (lt_min (mul_pos hψ₀ (by linarith [hw.1])) (by positivity)).not_ge hrb
  obtain ⟨hbef, hcross, -, hsv1, hσveq, ⟨Rpc, hRx, hRsv⟩, -, hsolpost⟩ := hpost hsvT
  have hslowT : T'.pl.slow k TT = sv + c.D := hland sv hsv0 hbef hcross
  rw [min_eq_right hsvT] at hsolpre hbefore
  have hTof : TT = T'.pl.ofSlow k (sv + c.D) := by rw [← hslowT, hsof]
  have hCpost' : ∀ s ∈ Icc sv (T'.pl.slow k TT), ψ₀ / Real.tan ψ₀ ≤ (T'.pl.zOf k s).C :=
    fun s hs ↦ hCpost _ ⟨hof0.symm.trans_le (hofmono (hsv0.le.trans hs.1)),
      (hsof TT).le.trans' (hofmono hs.2)⟩ ⟨sv, ⟨hsv0.le, (hofs s).ge.trans' hs.1⟩, hcross⟩
  obtain ⟨hΘall, -, -, -, hcrossF, hyF⟩ :=
    dressedPrefix_facts_at hW ψ₀ X Θ₀ w hbox d hd1 hRB (T'.pl.zOf k) (T'.pl.slow k TT) sv σv c.D
      hslowT_pos.le hsv0 hD0 hcD' hz0' (by rwa [min_eq_right hsvT])
      (by rwa [min_eq_right hsvT])
      (fun _ ↦ ⟨hcross, hsv1, hσveq, ⟨Rpc, hRx, hRsv⟩, hsolpost⟩) (fun _ ↦ hslowT.le) hCpost'
  obtain ⟨_, _, hΦsv, -, ⟨hsv18, -⟩, hCΦpost⟩ := hcrossF hsvT
  obtain ⟨y, hy, hzy, -⟩ := hyF hsvT
  obtain ⟨hVanti, -, -⟩ := overTilt_dip_floor hW ψ₀ X Θ₀ w hbox d hd1 hRB Rpc c.D
    ⟨hD0, hcD'⟩ y (by rw [hRx, hRsv, ← hσveq]; exact hy)
  rw [hRsv] at hVanti
  have hVnn : ∀ s ∈ Icc sv (sv + c.D), 0 ≤ (y s).V := fun s hs ↦ by
    have hVend : (y (sv + c.D)).V = 0 := by
      rw [← hzy ⟨by linarith, by rw [hslowT]⟩, hzV, ← hslowT, hsof, hpark, mul_zero]
    simpa only [hVend] using hVanti hs (right_mem_Icc.2 (by linarith)) hs.2
  obtain ⟨hseed, hθp⟩ := Layer.thetaSeed_eq_exp (T'.pl.P (k + 1))
  have hCpos : ∀ s ∈ Icc sv (sv + c.D), 0 < (T'.pl.zOf k s).C := by
    intro s hs
    apply lt_of_lt_of_le ?_ (hCpost' s (by rwa [hslowT]))
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.9999) (hcrossF hsvT).2.1
  have hΦ1 : 1 ≤ (T'.pl.zOf k (sv + c.D)).Φ := by
    linarith [hΦsv, (hCΦpost (sv + c.D) ⟨by linarith, hslowT.ge⟩).2]
  obtain ⟨M, hMD, hMsv, htraj⟩ :=
    theoremHR_runDressed_aux_flatManoeuvre K hK χ₀ hχ η Cn b T T' k hk c βnext Λnext aPrevNext
      TT hSR hrun hreg hϖ hψ₀ hΘ₀ hsvc (by linarith) d hd1 hbig hsmall hsol sv hsv0 hbefore hcross
      hTof.ge hCpos hΦ1
  have hSD : M.SD = sv + c.D := by
    change M.R.sv + M.D = sv + c.D; rw [hMD]; exact congrArg (· + c.D) hMsv
  have hS : T'.pl.slow k TT ≤ M.SD := by rw [hSD, hslowT]
  have hΘpos : ∀ s ∈ Icc 0 M.SD, 0 < (M.traj s).Θ := fun s hs ↦ by grind
  have h85 : (8 / 5 : ℝ) ≤ T'.pl.slow k TT := by rw [hslowT]; linarith [hsv18]
  have h85T : T'.pl.ofSlow k (8 / 5) ≤ TT := by simpa only [hsof] using hofmono h85
  obtain ⟨-, hmonoTail⟩ := growth_tail_ring hW T' k hk c X Θ₀ w hbox hψ800 d hd1 hbig hsmall M
    hMD htraj hS hΘpos
  have hVM : ∀ u ∈ Icc M.R.sv (T'.pl.slow k TT), 0 ≤ (M.traj u).V := fun u hu ↦ by
    have hsvu : sv ≤ u := by rw [← hMsv]; exact hu.1
    rw [htraj u ⟨by linarith, hS.trans' hu.2⟩, hzy ⟨hsvu, hu.2⟩]
    exact hVnn u ⟨hsvu, hslowT ▸ hu.2⟩
  have hmono : T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5)) ≤ T'.pl.growth (k + 1) TT := by
    simpa only [hsof] using hmonoTail (T'.pl.slow k TT) ⟨h85, le_rfl⟩ hVM
  exact hfam_of_Lr_aux_birth31_upper hW T' k hk c X Θ₀ w hbox hψ800 d hd1 hbig hsmall M hMD htraj hS
    hϖ hΘpos Λnext hΛP hΛge hmono h85T hseed hθp

end Gain21

end Tower
end EulerBlowup.Ring
