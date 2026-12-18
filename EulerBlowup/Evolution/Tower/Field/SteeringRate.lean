/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Topology.MetricSpace.Contracting

public import EulerBlowup.Evolution.Tower.LayersLip

/-!
# The steering rate and the tower field

We define a steering law `SteeringLaw`, the rate map `rateMap` it induces along a state path and a
rate path, the steering rate `rateOf`, and the tower field `G0` with its version `G` at the rate
`rateOf`. Under the regularity `LawReg` of the law, the rate equation `υ = rateMap φ Z υ` after
`t₀`, with the history rate before, has a unique continuous solution along every admissible path
(`rate_fixedPoint`), by a contraction on short windows. So `rateOf` solves the rate equation
(`rate_spec`) and is Lipschitz in the path (`rate_lip`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer

variable {g : RingGeom} (F : Frame g)

variable (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ) (ops : RingRecipeOps g Pr κc)

/-- A steering law: a rate as a function of time, the state, the site gradients and the node
gradients. -/
abbrev SteeringLaw {g : RingGeom} (F : Frame g) : Type :=
  ℝ → E F → (Fin (F.k + 1) → (R2 →L[ℝ] R2)) → (Fin (F.k + 1) → (R2 →L[ℝ] R2)) → ℝ

/-- The rate the steering law assigns at time `t` along a state path and a rate path, through the
site and node gradients they produce. -/
@[expose] def rateMap (φ : SteeringLaw F) (Z : ℝ → E F) (υ : ℝ → ℝ) (t : ℝ) : ℝ :=
  φ t (Z t) (siteGrads F Kop Pr κc ops Z υ t) (nodeGrads F Kop Pr κc ops Z υ t)

/-- The steering rate along a state path: a continuous rate equal to the history rate up to `t₀` and
to its own `rateMap` after, chosen by `Classical.epsilon`. `rate_spec` shows it has these
properties. -/
@[expose] def rateOf (φ : SteeringLaw F) (t₀ : ℝ) (υh : ℝ → ℝ) (Z : ℝ → E F) (t : ℝ) : ℝ :=
  Classical.epsilon (fun υ : ℝ → ℝ ↦
    ContinuousOn υ (Icc 0 t) ∧ (∀ s ∈ Icc 0 (min t₀ t), υ s = υh s) ∧
      ∀ s ∈ Icc t₀ t, υ s = rateMap F Kop Pr κc ops φ Z υ s) t

/-- The tower field at time `t` for a state path and a rate path: the rate, the base rows, the
centre velocity from the weighted layer velocities, the node velocities and the layer kinematics. -/
@[expose] def G0 (φ : SteeringLaw F) (cw : ℕ → ℝ → ℝ) (t : ℝ) (Z : ℝ → E F) (υ : ℝ → ℝ) : E F :=
  (rateMap F Kop Pr κc ops φ Z υ t,
    κc * F.base.A0 * Real.sin (ψOf F Z t),
    inner ℝ (frameE2 (ψOf F Z t))
      (UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t)),
    UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t),
    fun j ↦ nodeVelOf F Z υ j.val (fieldsUpTo F Kop Pr κc ops Z υ j.val) t,
    fun i ↦
      (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
        (bg F Kop Pr κc ops Z υ (i.val + 1)).U t (XtOf F Z i t),
        (fderiv ℝ ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0).comp (YOf F Z i t),
        (Layer.ampGenRing
            ((bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc *
              ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
                conjFactor F Z (i.val + 1) t)
            ((bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc *
              ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
                (conjFactor F Z (i.val + 1) t)⁻¹)
            0).comp (YROf F Z i t)))

/-- The tower field with the rate given by `rateOf`. -/
@[expose]
def G (φ : SteeringLaw F) (cw : ℕ → ℝ → ℝ) (t₀ : ℝ) (υh : ℝ → ℝ) (t : ℝ) (Z : ℝ → E F) : E F :=
  G0 F Kop Pr κc ops φ cw t Z (rateOf F Kop Pr κc ops φ t₀ υh Z)

/-- Regularity of a steering law on the region up to time `T`: continuous, bounded by `Mφ`, and
`Lφ`-Lipschitz in state and gradients. -/
structure LawReg (φ : SteeringLaw F) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) (Lφ Mφ : ℝ) : Prop where
  /-- The law is continuous on `[0, T] × region × gradients`. -/
  cont : ContinuousOn
    (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
      φ w.1 w.2.1 w.2.2.1 w.2.2.2)
    (Icc 0 T ×ˢ Region F R γ c r₀ ×ˢ univ ×ˢ univ)
  /-- The law is bounded by `Mφ`. -/
  bound : ∀ t ∈ Icc 0 T, ∀ z ∈ Region F R γ c r₀, ∀ J D : Fin (F.k + 1) → (R2 →L[ℝ] R2),
    |φ t z J D| ≤ Mφ
  /-- The law is `Lφ`-Lipschitz in the state and the two gradient families. -/
  lip : ∀ t ∈ Icc 0 T, ∀ z ∈ Region F R γ c r₀, ∀ z' ∈ Region F R γ c r₀,
    ∀ J J' D D' : Fin (F.k + 1) → (R2 →L[ℝ] R2),
    |φ t z J D - φ t z' J' D'| ≤ Lφ * (‖z - z'‖ + ‖J - J'‖ + ‖D - D'‖)

/-- Contraction step of `rate_fixedPoint` on a short window: the rate map is a contraction for
`Kv (t - s) < 1`. -/
private theorem rate_fixedPoint_aux_window (Φ : (ℝ → ℝ) → ℝ → ℝ) (t₀ T' Mυ Kv : ℝ) (υh : ℝ → ℝ)
    (ht₀ : 0 ≤ t₀) (hKv : 0 ≤ Kv)
    (hcont : ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 T') → (∀ r ∈ Icc 0 t₀, w r = υh r) →
      (∀ r ∈ Icc 0 T', |w r| ≤ Mυ) →
      ContinuousOn (Φ w) (Icc t₀ T'))
    (hbd : ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 T') → (∀ r ∈ Icc 0 t₀, w r = υh r) →
      (∀ r ∈ Icc 0 T', |w r| ≤ Mυ) →
      ∀ t ∈ Icc t₀ T', |Φ w t| ≤ Mυ)
    (hvol : ∀ w w' : ℝ → ℝ, ContinuousOn w (Icc 0 T') → (∀ r ∈ Icc 0 t₀, w r = υh r) →
      (∀ r ∈ Icc 0 T', |w r| ≤ Mυ) →
      ContinuousOn w' (Icc 0 T') → (∀ r ∈ Icc 0 t₀, w' r = υh r) → (∀ r ∈ Icc 0 T', |w' r| ≤ Mυ) →
      ∀ s ∈ Icc t₀ T', (∀ r ∈ Icc 0 s, w r = w' r) → ∀ t ∈ Icc s T', ∀ C : ℝ,
        (∀ r ∈ Icc s t, |w r - w' r| ≤ C) →
        |Φ w t - Φ w' t| ≤ Kv * (t - s) * C)
    (υ₀ : ℝ → ℝ) (s s' : ℝ) (hs : s ∈ Icc t₀ T') (hs' : s' ∈ Icc s T') (hδ : Kv * (s' - s) ≤ 1 / 2)
    (h₀c : ContinuousOn υ₀ (Icc 0 T')) (h₀h : ∀ r ∈ Icc 0 t₀, υ₀ r = υh r)
            (h₀b : ∀ r ∈ Icc 0 T', |υ₀ r| ≤ Mυ)
    (hfix : ∀ t ∈ Icc t₀ s, υ₀ t = Φ υ₀ t) :
    ∃ υ₁ : ℝ → ℝ, ContinuousOn υ₁ (Icc 0 T') ∧ (∀ r ∈ Icc 0 t₀, υ₁ r = υh r) ∧
            (∀ r ∈ Icc 0 T', |υ₁ r| ≤ Mυ) ∧
      (∀ t ∈ Icc 0 s, υ₁ t = υ₀ t) ∧ ∀ t ∈ Icc t₀ s', υ₁ t = Φ υ₁ t := by
  classical
  have hss' : s ≤ s' := hs'.1
  have hsmem : s ∈ Icc s s' := left_mem_Icc.2 hss'
  set x₀ : Icc s s' := ⟨s, hsmem⟩ with hx₀
  set ext : C(Icc s s', ℝ) → ℝ → ℝ :=
    fun u t ↦ υ₀ (min t s) + (u (projIcc s s' hss' t) - u x₀) with hext
  have ext_le : ∀ u, ∀ t ≤ s, ext u t = υ₀ t := by
    intro u t ht
    simp only [hext, min_eq_left ht, projIcc_of_le_left hss' ht, hx₀, sub_self, add_zero]
  have ext_Icc : ∀ u : C(Icc s s', ℝ), u x₀ = υ₀ s → ∀ t (ht : t ∈ Icc s s'), ext u t =
      u ⟨t, ht⟩ := by
    intro u hu t ht
    simp only [hext, min_eq_right ht.1, projIcc_of_mem hss' ht, hu]
    abel
  have ext_ge : ∀ u : C(Icc s s', ℝ), u x₀ = υ₀ s → ∀ t, s' ≤ t →
      ext u t = u ⟨s', right_mem_Icc.2 hss'⟩ := by
    intro u hu t ht
    simp only [hext, min_eq_right (hss'.trans ht), projIcc_of_right_le hss' ht, hu]
    abel
  have ext_cont : ∀ u, ContinuousOn (ext u) (Icc 0 T') := by
    intro u
    apply ContinuousOn.add
    · exact h₀c.comp (continuous_id.min continuous_const).continuousOn
        (fun t ht ↦ ⟨le_min ht.1 (ht₀.trans hs.1), (min_le_right _ _).trans hs.2⟩)
    · exact ((u.continuous.comp continuous_projIcc).sub continuous_const).continuousOn
  set X₁ : Set C(Icc s s', ℝ) := {u | u x₀ = υ₀ s ∧ ∀ x, |u x| ≤ Mυ} with hX₁
  have adm : ∀ u ∈ X₁, ContinuousOn (ext u) (Icc 0 T') ∧ (∀ r ∈ Icc 0 t₀, ext u r = υh r) ∧
      (∀ r ∈ Icc 0 T', |ext u r| ≤ Mυ) := by
    intro u hu
    refine ⟨ext_cont u, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [ext_le u r (hr.2.trans hs.1)]; exact h₀h r hr
    · by_cases hrs : r ≤ s
      · rw [ext_le u r hrs]; exact h₀b r hr
      · by_cases hrs' : r ≤ s'
        · rw [ext_Icc u hu.1 r ⟨le_of_not_ge hrs, hrs'⟩]; exact hu.2 _
        · rw [ext_ge u hu.1 r (le_of_not_ge hrs')]; exact hu.2 _
  have hclosed : IsClosed X₁ := by
    have : X₁ = {u : C(Icc s s', ℝ) | u x₀ = υ₀ s} ∩ ⋂ x,
        {u | u x ∈ Metric.closedBall (0 : ℝ) Mυ} := by
      ext u; simp [hX₁, Real.norm_eq_abs]
    rw [this]
    exact (isClosed_eq (continuous_eval_const x₀) continuous_const).inter
      (isClosed_iInter fun x ↦ Metric.isClosed_closedBall.preimage (continuous_eval_const x))
  have Φ_cont : ∀ u ∈ X₁, Continuous (fun t : Icc s s' ↦ Φ (ext u) t) := by
    intro u hu
    obtain ⟨a1, a2, a3⟩ := adm u hu
    exact ((hcont _ a1 a2 a3).mono (Icc_subset_Icc hs.1 hs'.2)).comp_continuous
        continuous_subtypeVal (fun t ↦ t.property)
  set Ψ : C(Icc s s', ℝ) → C(Icc s s', ℝ) := fun u ↦
    if hu : u ∈ X₁ then ⟨fun t ↦ Φ (ext u) t, Φ_cont u hu⟩ else u with hΨ
  have Ψ_apply : ∀ u (_ : u ∈ X₁) (t : Icc s s'), Ψ u t = Φ (ext u) t := by
    intro u hu t
    simp only [hΨ, dite_eq_left hu]
    rfl
  have hpin : ∀ u ∈ X₁, Φ (ext u) s = υ₀ s := by
    intro u hu
    obtain ⟨a1, a2, a3⟩ := adm u hu
    have h := hvol (ext u) υ₀ a1 a2 a3 h₀c h₀h h₀b s hs (fun r hr ↦ ext_le u r hr.2) s
        ⟨le_rfl, hs'.1.trans hs'.2⟩ 0
      (fun r hr ↦ by rw [ext_le u r hr.2, sub_self, abs_zero])
    rw [mul_zero] at h
    have : Φ (ext u) s = Φ υ₀ s := by
      have := abs_nonpos_iff.mp h
      linarith [abs_nonneg (Φ (ext u) s - Φ υ₀ s),
          sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))]
    rw [this, ← hfix s ⟨hs.1, le_rfl⟩]
  have hmaps : Set.MapsTo Ψ X₁ X₁ := by
    intro u hu
    obtain ⟨a1, a2, a3⟩ := adm u hu
    refine ⟨by rw [Ψ_apply u hu, hx₀]; exact hpin u hu, fun x ↦ ?_⟩
    rw [Ψ_apply u hu]
    exact hbd _ a1 a2 a3 x ⟨hs.1.trans x.property.1, x.property.2.trans hs'.2⟩
  have hlipΨ : ∀ u ∈ X₁, ∀ v ∈ X₁, dist (Ψ u) (Ψ v) ≤ (1 / 2) * dist u v := by
    intro u hu v hv
    rw [ContinuousMap.dist_le (by positivity)]
    intro x
    rw [Ψ_apply u hu, Ψ_apply v hv, Real.dist_eq]
    obtain ⟨a1, a2, a3⟩ := adm u hu
    obtain ⟨b1, b2, b3⟩ := adm v hv
    have hxm : (x : ℝ) ∈ Icc s T' := ⟨x.property.1, x.property.2.trans hs'.2⟩
    have h := hvol (ext u) (ext v) a1 a2 a3 b1 b2 b3 s hs (fun r hr ↦ by
      rw [ext_le u r hr.2, ext_le v r hr.2]) x hxm (dist u v)
      (fun r hr ↦ by
        have hr' : r ∈ Icc s s' := ⟨hr.1, hr.2.trans x.property.2⟩
        rw [ext_Icc u hu.1 r hr', ext_Icc v hv.1 r hr', ← Real.dist_eq]
        exact ContinuousMap.dist_apply_le_dist _)
    refine h.trans ?_
    have h1 : (x : ℝ) - s ≤ s' - s := sub_le_sub_right x.property.2 _
    have h3 : Kv * ((x : ℝ) - s) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left h1 hKv).trans hδ
    nlinarith [dist_nonneg (x := u) (y := v)]
  set K : NNReal := ⟨1 / 2, by norm_num⟩
  have hcontr : ContractingWith K (hmaps.restrict Ψ X₁ X₁) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; exact (show ((1 : ℝ) / 2) < 1 by norm_num),
        LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
        Set.MapsTo.val_restrict_apply, Subtype.dist_eq]
    exact hlipΨ u u.property v v.property
  set u₀ : C(Icc s s', ℝ) := ContinuousMap.const _ (υ₀ s)
  have hu₀ : u₀ ∈ X₁ := ⟨rfl, fun _ ↦ h₀b s ⟨ht₀.trans hs.1, hs.2⟩⟩
  obtain ⟨u, huX, hfixu, -, -⟩ :=
    ContractingWith.exists_fixedPoint' hclosed.isComplete hmaps hcontr hu₀ (edist_ne_top _ _)
  obtain ⟨a1, a2, a3⟩ := adm u huX
  refine ⟨ext u, a1, a2, a3, fun t ht ↦ ext_le u t ht.2, fun t ht ↦ ?_⟩
  by_cases hts : t ≤ s
  · rw [ext_le u t hts, hfix t ⟨ht.1, hts⟩]
    have htm : t ∈ Icc t₀ T' := ⟨ht.1, hts.trans hs.2⟩
    have h := hvol υ₀ (ext u) h₀c h₀h h₀b a1 a2 a3 t htm (fun r hr ↦
        (ext_le u r (hr.2.trans hts)).symm) t ⟨le_rfl, htm.2⟩ 0
      (fun r hr ↦ by rw [ext_le u r (hr.2.trans hts), sub_self, abs_zero])
    rw [mul_zero] at h
    linarith [abs_nonneg (Φ υ₀ t - Φ (ext u) t),
        (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)) : Φ υ₀ t - Φ (ext u) t = 0)]
  · have ht' : t ∈ Icc s s' := ⟨le_of_not_ge hts, ht.2⟩
    rw [ext_Icc u huX.1 t ht', show u ⟨t, ht'⟩ = Ψ u ⟨t, ht'⟩ by rw [hfixu.eq], Ψ_apply u huX]

/-- Uniqueness step of `rate_fixedPoint`: two continuous fixed points with the same history
agree. -/
private theorem rate_fixedPoint_aux_unique (Φ : (ℝ → ℝ) → ℝ → ℝ) (t₀ T' Mυ Kv : ℝ)
    (υh : ℝ → ℝ) (hKv : 0 ≤ Kv)
    (hvol : ∀ w w' : ℝ → ℝ, ContinuousOn w (Icc 0 T') → (∀ r ∈ Icc 0 t₀, w r = υh r) →
      (∀ r ∈ Icc 0 T', |w r| ≤ Mυ) →
      ContinuousOn w' (Icc 0 T') → (∀ r ∈ Icc 0 t₀, w' r = υh r) → (∀ r ∈ Icc 0 T', |w' r| ≤ Mυ) →
      ∀ s ∈ Icc t₀ T', (∀ r ∈ Icc 0 s, w r = w' r) → ∀ t ∈ Icc s T', ∀ C : ℝ,
        (∀ r ∈ Icc s t, |w r - w' r| ≤ C) →
        |Φ w t - Φ w' t| ≤ Kv * (t - s) * C)
    (υ υ' : ℝ → ℝ) (hc : ContinuousOn υ (Icc 0 T')) (hh : ∀ r ∈ Icc 0 t₀, υ r = υh r)
            (hb : ∀ r ∈ Icc 0 T', |υ r| ≤ Mυ)
    (hc' : ContinuousOn υ' (Icc 0 T')) (hh' : ∀ r ∈ Icc 0 t₀, υ' r = υh r)
            (hb' : ∀ r ∈ Icc 0 T', |υ' r| ≤ Mυ)
    (s s' : ℝ) (hs : s ∈ Icc t₀ T') (hs' : s' ∈ Icc s T')
            (hδ : Kv * (s' - s) ≤ 1 / 2) (ht₀ : 0 ≤ t₀)
    (hagree : ∀ t ∈ Icc 0 s, υ t = υ' t) (hfix : ∀ t ∈ Icc s s', υ t = Φ υ t)
            (hfix' : ∀ t ∈ Icc s s', υ' t = Φ υ' t) :
    ∀ t ∈ Icc 0 s', υ t = υ' t := by
  have hI : Icc s s' ⊆ Icc 0 T' := Icc_subset_Icc (ht₀.trans hs.1) hs'.2
  have hdc : ContinuousOn (fun t ↦ |υ t - υ' t|) (Icc s s') := ((hc.mono hI).sub (hc'.mono hI)).abs
  obtain ⟨tm, htm, hmax⟩ :=
    (isCompact_Icc : IsCompact (Icc s s')).exists_isMaxOn ⟨s, left_mem_Icc.2 hs'.1⟩ hdc
  set D := |υ tm - υ' tm|
  have hDle : ∀ r ∈ Icc s s', |υ r - υ' r| ≤ D := fun r hr ↦ hmax hr
  have hkey := hvol υ υ' hc hh hb hc' hh' hb' s hs hagree tm ⟨htm.1, htm.2.trans hs'.2⟩ D
      (fun r hr ↦ hDle r ⟨hr.1, hr.2.trans htm.2⟩)
  rw [← hfix tm htm, ← hfix' tm htm] at hkey
  have h1 : Kv * (tm - s) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right htm.2 _) hKv).trans hδ
  have hD0 : 0 ≤ D := abs_nonneg _
  have hDz : D = 0 := by nlinarith
  intro t ht
  by_cases hts : t ≤ s
  · exact hagree t ⟨ht.1, hts⟩
  · have := hDle t ⟨le_of_not_ge hts, ht.2⟩
    rw [hDz] at this
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))

/-- The rate equation `υ = rateMap φ Z υ` after `t₀`, with the history rate before, has a unique
continuous solution along every admissible path, bounded by `Mυ`. -/
theorem rate_fixedPoint (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Lφ Mφ : ℝ) (φ : SteeringLaw F)
    (hφ : LawReg F φ T R γ c r₀ Lφ Mφ)
    (t₀ T' : ℝ) (h Z : ℝ → E F) (υh : ℝ → ℝ) (ht₀ : 0 ≤ t₀) (hT' : t₀ ≤ T') (hT : T' ≤ T)
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F Kop Pr κc ops h υh t₀ R) (hcompat : υh t₀ = rateMap F Kop Pr κc ops φ h υh t₀)
    (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z) :
    ∃ υ : ℝ → ℝ, (ContinuousOn υ (Icc 0 T') ∧ (∀ s ∈ Icc 0 t₀, υ s = υh s) ∧
        ∀ t ∈ Icc t₀ T', υ t = rateMap F Kop Pr κc ops φ Z υ t) ∧
      ∀ υ' : ℝ → ℝ, ContinuousOn υ' (Icc 0 T') → (∀ s ∈ Icc 0 t₀, υ' s = υh s) →
        (∀ t ∈ Icc t₀ T', υ' t = rateMap F Kop Pr κc ops φ Z υ' t) →
        ∀ t ∈ Icc 0 T', υ' t = υ t := by
  classical
  obtain ⟨Bh, hBh⟩ :=
    (isCompact_Icc : IsCompact (Icc 0 t₀)).exists_bound_of_continuousOn hH.rate_cont
  have ht₀T : t₀ ∈ Icc 0 T := ⟨ht₀, hT'.trans hT⟩
  set Mυ : ℝ := max Mφ (max Bh 0)
  have hBhle : ∀ r ∈ Icc 0 t₀, |υh r| ≤ Mυ := fun r hr ↦ by
    have := hBh r hr; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Cv, hCv0, hCv⟩ := tower_J_vlip F Kop Pr κc ops hK T R γ c r₀ hF Mυ
  obtain ⟨Rb, _, hRb⟩ := tower_layers_reg F Kop Pr κc ops hK T R γ c r₀ hF Mυ
  set Lp : ℝ := max Lφ 0
  set Kv : ℝ := 2 * Lp * Cv with hKv
  have hKv0 : 0 ≤ Kv := by positivity
  set Φ : (ℝ → ℝ) → ℝ → ℝ := fun w t ↦ rateMap F Kop Pr κc ops φ Z w t
  have hZmem : ∀ t ∈ Icc t₀ T', Z t ∈ Region F R γ c r₀ := hZ.mem
  have hcont : ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 T') → (∀ r ∈ Icc 0 t₀, w r = υh r) →
      (∀ r ∈ Icc 0 T', |w r| ≤ Mυ) →
      ContinuousOn (Φ w) (Icc t₀ T') := by
    intro w hwc hwh hwb
    obtain ⟨-, -, -, -, hJc, -, hDc, -⟩ := hRb t₀ T' h Z υh w ht₀ hT' hT hh hhR hH hZ hwc hwh hwb
    have hmap : ContinuousOn (fun t ↦
        ((t, Z t, siteGrads F Kop Pr κc ops Z w t, nodeGrads F Kop Pr κc ops Z w t) :
        ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)))) (Icc t₀ T') :=
      continuousOn_id.prodMk ((hZ.cont.mono (Icc_subset_Icc_left ht₀)).prodMk
        ((continuousOn_pi.2 hJc).prodMk (continuousOn_pi.2 hDc)))
    exact hφ.cont.comp hmap fun t ht ↦
        ⟨⟨ht₀.trans ht.1, ht.2.trans hT⟩, hZmem t ht, Set.mem_univ _, Set.mem_univ _⟩
  have hbd : ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 T') → (∀ r ∈ Icc 0 t₀, w r = υh r) →
      (∀ r ∈ Icc 0 T', |w r| ≤ Mυ) →
      ∀ t ∈ Icc t₀ T', |Φ w t| ≤ Mυ := fun w _ _ _ t ht ↦
    (hφ.bound t ⟨ht₀.trans ht.1, ht.2.trans hT⟩ (Z t) (hZmem t ht) _ _).trans (le_max_left _ _)
  have hvol : ∀ w w' : ℝ → ℝ, ContinuousOn w (Icc 0 T') → (∀ r ∈ Icc 0 t₀, w r = υh r) →
      (∀ r ∈ Icc 0 T', |w r| ≤ Mυ) →
      ContinuousOn w' (Icc 0 T') → (∀ r ∈ Icc 0 t₀, w' r = υh r) → (∀ r ∈ Icc 0 T', |w' r| ≤ Mυ) →
      ∀ s ∈ Icc t₀ T', (∀ r ∈ Icc 0 s, w r = w' r) → ∀ t ∈ Icc s T', ∀ C : ℝ,
        (∀ r ∈ Icc s t, |w r - w' r| ≤ C) →
        |Φ w t - Φ w' t| ≤ Kv * (t - s) * C := by
    intro w w' hwc hwh hwb hwc' hwh' hwb' s hs hag t ht C hC
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC s ⟨le_rfl, ht.1⟩)
    have hts : 0 ≤ t - s := sub_nonneg.2 ht.1
    have hgr := hCv t₀ T' h Z υh w w' ht₀ hT' hT hh hhR hH hZ hwc hwc' hwh hwh' hwb hwb' s
        hs hag t ht C hC
    have hJ : ‖siteGrads F Kop Pr κc ops Z w t - siteGrads F Kop Pr κc ops Z w' t‖ ≤
        Cv * (t - s) * C :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by rw [Pi.sub_apply]; exact (hgr i).1
    have hD : ‖nodeGrads F Kop Pr κc ops Z w t - nodeGrads F Kop Pr κc ops Z w' t‖ ≤
        Cv * (t - s) * C :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by rw [Pi.sub_apply]; exact (hgr i).2
    have htT : t ∈ Icc 0 T := ⟨ht₀.trans (hs.1.trans ht.1), ht.2.trans hT⟩
    have hz := hZmem t ⟨hs.1.trans ht.1, ht.2⟩
    have hl := hφ.lip t htT (Z t) hz (Z t) hz (siteGrads F Kop Pr κc ops Z w t)
        (siteGrads F Kop Pr κc ops Z w' t)
      (nodeGrads F Kop Pr κc ops Z w t) (nodeGrads F Kop Pr κc ops Z w' t)
    rw [sub_self, norm_zero, zero_add] at hl
    refine hl.trans ?_
    have hX : 0 ≤ ‖siteGrads F Kop Pr κc ops Z w t - siteGrads F Kop Pr κc ops Z w' t‖ +
        ‖nodeGrads F Kop Pr κc ops Z w t - nodeGrads F Kop Pr κc ops Z w' t‖ := by positivity
    calc Lφ * (‖siteGrads F Kop Pr κc ops Z w t - siteGrads F Kop Pr κc ops Z w' t‖ +
          ‖nodeGrads F Kop Pr κc ops Z w t - nodeGrads F Kop Pr κc ops Z w' t‖)
        ≤ Lp * (Cv * (t - s) * C + Cv * (t - s) * C) :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hX).trans
            (mul_le_mul_of_nonneg_left (add_le_add hJ hD) (le_max_right _ _))
      _ = Kv * (t - s) * C := by rw [hKv]; ring
  set δ : ℝ := 1 / (2 * Kv + 2) with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hKδ : Kv * δ ≤ 1 / 2 := by grind
  set sj : ℕ → ℝ := fun j ↦ min T' (t₀ + j * δ) with hsj
  have hsj0 : sj 0 = t₀ := by simp [hsj, hT']
  have hsj_mem : ∀ j, sj j ∈ Icc t₀ T' :=
    fun j ↦ ⟨le_min hT' (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  have hsj_step : ∀ j, sj j ≤ sj (j + 1) ∧ sj (j + 1) - sj j ≤ δ := by
    intro j
    have e : t₀ + ((j + 1 : ℕ) : ℝ) * δ = (t₀ + j * δ) + δ := by push_cast; ring
    simp only [hsj]; rw [e]
    constructor
    · exact min_le_min le_rfl (by linarith)
    · rcases le_total T' (t₀ + j * δ) with h1 | h1
      · rw [min_eq_left h1, min_eq_left (by linarith)]; linarith
      · rw [min_eq_right h1]
        have := min_le_right T' (t₀ + ↑j * δ + δ); linarith
  have hKstep : ∀ j, Kv * (sj (j + 1) - sj j) ≤ 1 / 2 := fun j ↦
    (mul_le_mul_of_nonneg_left (hsj_step j).2 hKv0).trans hKδ
  set υ₀ : ℝ → ℝ := fun t ↦ υh (min t t₀) with hυ₀
  have hυ₀c : ContinuousOn υ₀ (Icc 0 T') :=
    hH.rate_cont.comp (continuous_id.min continuous_const).continuousOn (fun t ht ↦
      ⟨le_min ht.1 ht₀, min_le_right _ _⟩)
  have hυ₀h : ∀ r ∈ Icc 0 t₀, υ₀ r = υh r := fun r hr ↦ by simp only [hυ₀, min_eq_left hr.2]
  have hυ₀b : ∀ r ∈ Icc 0 T', |υ₀ r| ≤ Mυ := fun r hr ↦ hBhle _ ⟨le_min hr.1 ht₀, min_le_right _ _⟩
  have hυ₀fix : ∀ t ∈ Icc t₀ (sj 0), υ₀ t = Φ υ₀ t := by
    intro t ht
    rw [hsj0] at ht
    obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
    have hZh : ∀ r ∈ Icc 0 t, Z r = h r := hZ.hist
    obtain ⟨-, -, hgr⟩ := tower_causal F Kop Pr κc ops T R γ c r₀ hF Z h υ₀ υh t hZh hυ₀h
    obtain ⟨hJ, hD⟩ := hgr t ⟨ht₀, le_rfl⟩ hH.tIn_le
    change υ₀ t = φ t (Z t) (siteGrads F Kop Pr κc ops Z υ₀ t) (nodeGrads F Kop Pr κc ops Z υ₀ t)
    rw [hυ₀h t ⟨ht₀, le_rfl⟩, hJ, hD, hZh t ⟨ht₀, le_rfl⟩, hcompat]
    rfl
  have hwin : ∀ j : ℕ, ∃ υ : ℝ → ℝ, ContinuousOn υ (Icc 0 T') ∧ (∀ r ∈ Icc 0 t₀, υ r = υh r) ∧
      (∀ r ∈ Icc 0 T', |υ r| ≤ Mυ) ∧
      ∀ t ∈ Icc t₀ (sj j), υ t = Φ υ t := by
    intro j
    induction j with
    | zero => exact ⟨υ₀, hυ₀c, hυ₀h, hυ₀b, hυ₀fix⟩
    | succ j ih =>
      obtain ⟨υ, h1, h2, h3, h4⟩ := ih
      obtain ⟨υ₁, g1, g2, g3, -, g5⟩ :=
        rate_fixedPoint_aux_window Φ t₀ T' Mυ Kv υh ht₀ hKv0 hcont hbd hvol υ (sj j) (sj (j + 1))
        (hsj_mem j) ⟨(hsj_step j).1, (hsj_mem (j + 1)).2⟩ (hKstep j) h1 h2 h3 h4
      exact ⟨υ₁, g1, g2, g3, g5⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, T' ≤ t₀ + N * δ := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((T' - t₀) / δ)
    refine ⟨N, ?_⟩
    rw [div_le_iff₀ hδ0] at hN; linarith
  have hsN : sj N = T' := min_eq_left hN
  obtain ⟨υ, hυc, hυh, hυb, hυfix⟩ := hwin N
  rw [hsN] at hυfix
  refine ⟨υ, ⟨hυc, hυh, hυfix⟩, fun υ' hc' hh' hfix' ↦ ?_⟩
  have hb' : ∀ r ∈ Icc 0 T', |υ' r| ≤ Mυ := by
    intro r hr
    by_cases hrt : r ≤ t₀
    · rw [hh' r ⟨hr.1, hrt⟩]; exact hBhle r ⟨hr.1, hrt⟩
    · have hr' : r ∈ Icc t₀ T' := ⟨le_of_not_ge hrt, hr.2⟩
      rw [hfix' r hr']; exact (hφ.bound r ⟨ht₀.trans hr'.1, hr'.2.trans hT⟩
          (Z r) (hZmem r hr') _ _).trans (le_max_left _ _)
  have huniq : ∀ j : ℕ, ∀ t ∈ Icc 0 (sj j), υ' t = υ t := by
    intro j
    induction j with
    | zero =>
      intro t ht; rw [hsj0] at ht; rw [hh' t ht, hυh t ht]
    | succ j ih =>
      exact rate_fixedPoint_aux_unique Φ t₀ T' Mυ Kv υh hKv0 hvol υ' υ hc' hh' hb' hυc hυh hυb
          (sj j) (sj (j + 1))
        (hsj_mem j) ⟨(hsj_step j).1, (hsj_mem (j + 1)).2⟩ (hKstep j) ht₀ ih
        (fun t ht ↦ hfix' t ⟨(hsj_mem j).1.trans ht.1, ht.2.trans (hsj_mem (j + 1)).2⟩)
        (fun t ht ↦ hυfix t ⟨(hsj_mem j).1.trans ht.1, ht.2.trans (hsj_mem (j + 1)).2⟩)
  intro t ht
  exact huniq N t (by rw [hsN]; exact ht)

/-- `rateOf` is the history rate up to `t₀` and solves the rate equation after `t₀`. -/
theorem rate_spec (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Lφ Mφ : ℝ) (φ : SteeringLaw F)
    (hφ : LawReg F φ T R γ c r₀ Lφ Mφ)
    (t₀ T' : ℝ) (h Z : ℝ → E F) (υh : ℝ → ℝ) (ht₀ : 0 ≤ t₀) (hT' : t₀ ≤ T') (hT : T' ≤ T)
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F Kop Pr κc ops h υh t₀ R) (hcompat : υh t₀ = rateMap F Kop Pr κc ops φ h υh t₀)
    (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z) :
    ContinuousOn (rateOf F Kop Pr κc ops φ t₀ υh Z) (Icc 0 T') ∧
      (∀ s ∈ Icc 0 t₀, rateOf F Kop Pr κc ops φ t₀ υh Z s = υh s) ∧
      ∀ t ∈ Icc t₀ T', rateOf F Kop Pr κc ops φ t₀ υh Z t =
        rateMap F Kop Pr κc ops φ Z (rateOf F Kop Pr κc ops φ t₀ υh Z) t := by
  classical
  obtain ⟨υ, ⟨hυc, hυh, hυfix⟩, _⟩ :=
    rate_fixedPoint F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ φ hφ t₀ T' h Z υh ht₀ hT' hT hh
        hhR hH hcompat hZ
  have hkey : ∀ t ∈ Icc 0 T', rateOf F Kop Pr κc ops φ t₀ υh Z t = υ t := by
    intro t ht
    set P : (ℝ → ℝ) → Prop := fun w ↦ ContinuousOn w (Icc 0 t) ∧
        (∀ s ∈ Icc 0 (min t₀ t), w s = υh s) ∧
      ∀ s ∈ Icc t₀ t, w s = rateMap F Kop Pr κc ops φ Z w s
    have hPυ : P υ := ⟨hυc.mono (Icc_subset_Icc_right ht.2), fun s hs ↦
        hυh s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩,
      fun s hs ↦ hυfix s ⟨hs.1, hs.2.trans ht.2⟩⟩
    have hε : P (Classical.epsilon P) := Classical.epsilon_spec ⟨υ, hPυ⟩
    change Classical.epsilon P t = υ t
    obtain ⟨hwc, hwh, hwfix⟩ := hε
    by_cases htt : t < t₀
    · rw [hwh t ⟨ht.1, le_min htt.le le_rfl⟩, hυh t ⟨ht.1, htt.le⟩]
    · have ht₀t : t₀ ≤ t := le_of_not_gt htt
      rw [min_eq_left ht₀t] at hwh
      have hZt : Kit.VolterraAdm 0 t₀ t h (Region F R γ c r₀) Z :=
        ⟨hZ.hist, hZ.cont.mono (Icc_subset_Icc_right ht.2), fun s hs ↦
          hZ.mem s ⟨hs.1, hs.2.trans ht.2⟩⟩
      obtain ⟨υt, -, huniqt⟩ :=
        rate_fixedPoint F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ φ hφ t₀ t h Z υh ht₀ ht₀t
            (ht.2.trans hT)
        hh hhR hH hcompat hZt
      have e1 := huniqt (Classical.epsilon P) hwc hwh hwfix t ⟨ht.1, le_rfl⟩
      have e2 := huniqt υ (hυc.mono (Icc_subset_Icc_right ht.2)) hυh (fun s hs ↦
          hυfix s ⟨hs.1, hs.2.trans ht.2⟩) t ⟨ht.1, le_rfl⟩
      rw [e1, e2]
  refine ⟨hυc.congr hkey, fun s hs ↦
      (hkey s ⟨hs.1, hs.2.trans hT'⟩).trans (hυh s hs), fun t ht ↦ ?_⟩
  rw [hkey t ⟨ht₀.trans ht.1, ht.2⟩, hυfix t ht]
  obtain ⟨-, -, hgr⟩ := tower_causal F Kop Pr κc ops T R γ c r₀ hF Z Z υ
      (rateOf F Kop Pr κc ops φ t₀ υh Z) t
    (fun _ _ ↦ rfl) (fun r hr ↦ (hkey r ⟨hr.1, hr.2.trans ht.2⟩).symm)
  obtain ⟨hJ, hD⟩ := hgr t ⟨ht₀.trans ht.1, le_rfl⟩ (fun m hm ↦ (hH.tIn_le m hm).trans ht.1)
  change φ t (Z t) (siteGrads F Kop Pr κc ops Z υ t) (nodeGrads F Kop Pr κc ops Z υ t) =
    φ t (Z t) (siteGrads F Kop Pr κc ops Z (rateOf F Kop Pr κc ops φ t₀ υh Z) t)
      (nodeGrads F Kop Pr κc ops Z (rateOf F Kop Pr κc ops φ t₀ υh Z) t)
  rw [hJ, hD]

/-- The rate is Lipschitz in the path: paths within `C` after `t₀` have rates within `Λ C`. -/
theorem rate_lip (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Lφ Mφ : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (φ : SteeringLaw F), LawReg F φ T R γ c r₀ Lφ Mφ →
      ∀ (t₀ T' : ℝ) (h Z W : ℝ → E F) (υh : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      υh t₀ = rateMap F Kop Pr κc ops φ h υh t₀ →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) W →
      ∀ t ∈ Icc t₀ T', ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖Z s - W s‖ ≤ C) →
        ∀ s ∈ Icc 0 t, |rateOf F Kop Pr κc ops φ t₀ υh Z s -
          rateOf F Kop Pr κc ops φ t₀ υh W s| ≤ Λ * C := by
  classical
  set Mυ : ℝ := max Mφ |R|
  have hMυ0 : 0 ≤ Mυ := le_max_of_le_right (abs_nonneg _)
  obtain ⟨Λ₁, hΛ₁0, hΛ₁⟩ := tower_layers_lip F Kop Pr κc ops hK T R γ c r₀ hF (3 * Mυ)
  obtain ⟨Cv, hCv0, hCv⟩ := tower_J_vlip F Kop Pr κc ops hK T R γ c r₀ hF (3 * Mυ)
  set Lp : ℝ := max Lφ 0
  have hLp0 : 0 ≤ Lp := le_max_right _ _
  have hLφLp : Lφ ≤ Lp := le_max_left _ _
  set Kv : ℝ := 2 * Lp * Cv with hKvdef
  have hKv0 : 0 ≤ Kv := by positivity
  set δ : ℝ := 1 / (2 * Kv + 2) with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hKδ : Kv * δ ≤ 1 / 2 := by grind
  set α : ℝ := 2 * Lp * (1 + 2 * Λ₁) with hα
  set β : ℝ := 2 + 4 * Lp * Λ₁ with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ1 : 1 ≤ β := by nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max T 0 ≤ N * δ := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max T 0 / δ)
    exact ⟨N, by rwa [div_le_iff₀ hδ0] at hN⟩
  set e : ℕ → ℝ := fun j ↦ α * j * β ^ j
  have he0 : ∀ j, 0 ≤ e j := fun j ↦ (rate_lip_aux_seq α β hα0 hβ1 j).1
  have hemono : ∀ j, e j ≤ e (j + 1) := fun j ↦ (rate_lip_aux_seq α β hα0 hβ1 j).2.1
  have hestep : ∀ j, β * e j + α ≤ e (j + 1) := fun j ↦ (rate_lip_aux_seq α β hα0 hβ1 j).2.2
  refine ⟨e N, he0 N, ?_⟩
  intro φ hφ t₀ T' h Z W υh ht₀ hT' hT hh hhR hH hcompat hZ hW t ht C hC
  obtain ⟨hυc, hυh, hυfix⟩ :=
    rate_spec F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ φ hφ t₀ T' h Z υh ht₀ hT' hT hh
        hhR hH hcompat hZ
  obtain ⟨hυc', hυh', hυfix'⟩ :=
    rate_spec F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ φ hφ t₀ T' h W υh ht₀ hT' hT hh
        hhR hH hcompat hW
  set υ := rateOf F Kop Pr κc ops φ t₀ υh Z
  set υ' := rateOf F Kop Pr κc ops φ t₀ υh W
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, ht.1⟩)
  have htT : t ≤ T := ht.2.trans hT
  have hZt : Kit.VolterraAdm 0 t₀ t h (Region F R γ c r₀) Z :=
    ⟨hZ.hist, hZ.cont.mono (Icc_subset_Icc_right ht.2), fun s hs ↦ hZ.mem s ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hWt : Kit.VolterraAdm 0 t₀ t h (Region F R γ c r₀) W :=
    ⟨hW.hist, hW.cont.mono (Icc_subset_Icc_right ht.2), fun s hs ↦ hW.mem s ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hZW : ∀ s ∈ Icc 0 t, ‖Z s - W s‖ ≤ C := by
    intro s hs
    by_cases hst : s ≤ t₀
    · rw [hZ.hist s ⟨hs.1, hst⟩, hW.hist s ⟨hs.1, hst⟩, sub_self, norm_zero]; exact hC0
    · exact hC s ⟨le_of_not_ge hst, hs.2⟩
  have hbdυ : ∀ (V : ℝ → E F) (w : ℝ → ℝ), Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) V →
      (∀ r ∈ Icc 0 t₀, w r = υh r) →
      (∀ r ∈ Icc t₀ T', w r = rateMap F Kop Pr κc ops φ V w r) → ∀ r ∈ Icc 0 t, |w r| ≤ Mυ := by
    intro V w hV hwh hwf r hr
    by_cases hrt : r ≤ t₀
    · rw [hwh r ⟨hr.1, hrt⟩]; exact (hH.rate_bd r ⟨hr.1, hrt⟩).trans
          ((le_abs_self R).trans (le_max_right _ _))
    · have hr' : r ∈ Icc t₀ T' := ⟨le_of_not_ge hrt, hr.2.trans ht.2⟩
      rw [hwf r hr']
      exact (hφ.bound r ⟨ht₀.trans hr'.1, hr'.2.trans hT⟩ (V r) (hV.mem r hr') _ _).trans
          (le_max_left _ _)
  have hυb : ∀ r ∈ Icc 0 t, |υ r| ≤ Mυ := hbdυ Z υ hZ hυh hυfix
  have hυb' : ∀ r ∈ Icc 0 t, |υ' r| ≤ Mυ := hbdυ W υ' hW hυh' hυfix'
  have hυb3 : ∀ r ∈ Icc 0 t, |υ r| ≤ 3 * Mυ := fun r hr ↦ (hυb r hr).trans (by linarith)
  have hυb3' : ∀ r ∈ Icc 0 t, |υ' r| ≤ 3 * Mυ := fun r hr ↦ (hυb' r hr).trans (by linarith)
  have hυct := hυc.mono (Icc_subset_Icc_right ht.2)
  have hυct' := hυc'.mono (Icc_subset_Icc_right ht.2)
  set sj : ℕ → ℝ := fun j ↦ min t (t₀ + j * δ) with hsj
  have hsj0 : sj 0 = t₀ := by simp [hsj, ht.1]
  have hsj_mem : ∀ j, sj j ∈ Icc t₀ t :=
    fun j ↦ ⟨le_min ht.1 (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  have hsj_step : ∀ j, sj j ≤ sj (j + 1) ∧ sj (j + 1) - sj j ≤ δ := by
    intro j
    have eq1 : t₀ + ((j + 1 : ℕ) : ℝ) * δ = (t₀ + j * δ) + δ := by push_cast; ring
    simp only [hsj]; rw [eq1]
    constructor
    · exact min_le_min le_rfl (by linarith)
    · rcases le_total t (t₀ + j * δ) with h1 | h1
      · rw [min_eq_left h1, min_eq_left (by linarith)]; linarith
      · rw [min_eq_right h1]
        have := min_le_right t (t₀ + ↑j * δ + δ); linarith
  have hsN : sj N = t := by
    refine min_eq_left ?_
    have : t - t₀ ≤ max T 0 := by have := le_max_left T 0; linarith
    linarith
  have hQ : ∀ j : ℕ, ∀ r ∈ Icc 0 (sj j), |υ r - υ' r| ≤ e j * C := by
    intro j
    induction j with
    | zero =>
      intro r hr; rw [hsj0] at hr
      rw [hυh r hr, hυh' r hr, sub_self, abs_zero]; positivity
    | succ j ih =>
      set a := sj j
      set b := sj (j + 1)
      have hab : a ≤ b := (hsj_step j).1
      have hba : b - a ≤ δ := (hsj_step j).2
      have ham : a ∈ Icc t₀ t := hsj_mem j
      have hbm : b ∈ Icc t₀ t := hsj_mem (j + 1)
      set w : ℝ → ℝ := fun r ↦ υ (min r a) + (υ' (max r a) - υ' a) with hw
      have hw_le : ∀ r ≤ a, w r = υ r := fun r hr ↦ by
        simp only [hw, min_eq_left hr, max_eq_right hr, sub_self, add_zero]
      have hw_ge : ∀ r, a ≤ r → w r = υ a + (υ' r - υ' a) := fun r hr ↦ by
        simp only [hw, min_eq_right hr, max_eq_left hr]
      have hwc : ContinuousOn w (Icc 0 t) := by
        refine ContinuousOn.add ?_ (ContinuousOn.sub ?_ continuousOn_const)
        · exact hυct.comp (continuous_id.min continuous_const).continuousOn (fun r hr ↦
              ⟨le_min hr.1 (ht₀.trans ham.1), (min_le_right _ _).trans ham.2⟩)
        · exact hυct'.comp (continuous_id.max continuous_const).continuousOn (fun r hr ↦
              ⟨hr.1.trans (le_max_left _ _), max_le hr.2 ham.2⟩)
      have hwh : ∀ r ∈ Icc 0 t₀, w r = υh r := fun r hr ↦ by
        rw [hw_le r (hr.2.trans ham.1)]; exact hυh r hr
      have hwb : ∀ r ∈ Icc 0 t, |w r| ≤ 3 * Mυ := by
        intro r hr
        by_cases hra : r ≤ a
        · rw [hw_le r hra]; exact hυb3 r hr
        · rw [hw_ge r (le_of_not_ge hra)]
          have h1 := hυb a ⟨ht₀.trans ham.1, ham.2⟩; have h2 := hυb' r hr; have h3 :=
            hυb' a ⟨ht₀.trans ham.1, ham.2⟩
          have := abs_add_le (υ a) (υ' r - υ' a); have := abs_sub (υ' r) (υ' a)
          linarith
      have hwυ' : ∀ r ∈ Icc 0 t, |w r - υ' r| ≤ e j * C := by
        intro r hr
        by_cases hra : r ≤ a
        · rw [hw_le r hra]; exact ih r ⟨hr.1, hra⟩
        · rw [hw_ge r (le_of_not_ge hra), show υ a + (υ' r - υ' a) - υ' r = υ a - υ' a by ring]
          exact ih a ⟨ht₀.trans ham.1, le_rfl⟩
      have hdc : ContinuousOn (fun r ↦ |υ r - υ' r|) (Icc a b) :=
        ((hυct.mono (Icc_subset_Icc (ht₀.trans ham.1) hbm.2)).sub
          (hυct'.mono (Icc_subset_Icc (ht₀.trans ham.1) hbm.2))).abs
      obtain ⟨rm, hrm, hmax⟩ :=
        (isCompact_Icc : IsCompact (Icc a b)).exists_isMaxOn ⟨a, left_mem_Icc.2 hab⟩ hdc
      set D := |υ rm - υ' rm| with hD
      have hDle : ∀ r ∈ Icc a b, |υ r - υ' r| ≤ D := fun r hr ↦ hmax hr
      have hrm_t : rm ∈ Icc t₀ t := ⟨ham.1.trans hrm.1, hrm.2.trans hbm.2⟩
      have hV : |rateMap F Kop Pr κc ops φ Z υ rm - rateMap F Kop Pr κc ops φ Z w rm| ≤
          Kv * (rm - a) * (D + e j * C) := by
        have hgr := hCv t₀ t h Z υh υ w ht₀ ht.1 htT hh hhR hH hZt hυct hwc hυh hwh hυb3 hwb a ham
          (fun r hr ↦ (hw_le r hr.2).symm) rm ⟨hrm.1, hrm_t.2⟩ (D + e j * C)
          (fun r hr ↦ by
            rw [hw_ge r hr.1, show υ r - (υ a + (υ' r - υ' a)) =
                (υ r - υ' r) - (υ a - υ' a) by ring]
            refine (abs_sub _ _).trans
                (add_le_add (hDle r ⟨hr.1, hr.2.trans hrm.2⟩) (ih a ⟨ht₀.trans ham.1, le_rfl⟩)))
        have hJ : ‖siteGrads F Kop Pr κc ops Z υ rm - siteGrads F Kop Pr κc ops Z w rm‖ ≤
            Cv * (rm - a) * (D + e j * C) :=
          (pi_norm_le_iff_of_nonneg (by have := hrm.1; have := he0 j; positivity; )).2 fun i ↦ by
            rw [Pi.sub_apply]; exact (hgr i).1
        have hDg : ‖nodeGrads F Kop Pr κc ops Z υ rm - nodeGrads F Kop Pr κc ops Z w rm‖ ≤
            Cv * (rm - a) * (D + e j * C) :=
          (pi_norm_le_iff_of_nonneg (by have := hrm.1; have := he0 j; positivity)).2 fun i ↦ by
            rw [Pi.sub_apply]; exact (hgr i).2
        have hz := hZ.mem rm ⟨hrm_t.1, hrm_t.2.trans ht.2⟩
        have hl := hφ.lip rm ⟨ht₀.trans hrm_t.1, hrm_t.2.trans htT⟩ (Z rm) hz (Z rm) hz
            (siteGrads F Kop Pr κc ops Z υ rm)
          (siteGrads F Kop Pr κc ops Z w rm) (nodeGrads F Kop Pr κc ops Z υ rm)
            (nodeGrads F Kop Pr κc ops Z w rm)
        rw [sub_self, norm_zero, zero_add] at hl
        refine hl.trans ?_
        have hX : 0 ≤ ‖siteGrads F Kop Pr κc ops Z υ rm - siteGrads F Kop Pr κc ops Z w rm‖ +
            ‖nodeGrads F Kop Pr κc ops Z υ rm - nodeGrads F Kop Pr κc ops Z w rm‖ := by positivity
        calc Lφ * (‖siteGrads F Kop Pr κc ops Z υ rm - siteGrads F Kop Pr κc ops Z w rm‖ +
              ‖nodeGrads F Kop Pr κc ops Z υ rm - nodeGrads F Kop Pr κc ops Z w rm‖)
            ≤ Lp * (Cv * (rm - a) * (D + e j * C) + Cv * (rm - a) * (D + e j * C)) :=
              (mul_le_mul_of_nonneg_right hLφLp hX).trans
                (mul_le_mul_of_nonneg_left (add_le_add hJ hDg) hLp0)
          _ = Kv * (rm - a) * (D + e j * C) := by rw [hKvdef]; ring
      have hL : |rateMap F Kop Pr κc ops φ Z w rm - rateMap F Kop Pr κc ops φ W υ' rm| ≤
          Lp * (C + 2 * (Λ₁ * (C + e j * C))) := by
        obtain ⟨-, -, -, hJ, hDg⟩ :=
          hΛ₁ t₀ t h Z W υh w υ' ht₀ ht.1 htT hh hhR hH hZt hWt hwc hυct' hwh hυh' hwb hυb3' rm
              hrm_t C (e j * C)
          (fun r hr ↦ hZW r ⟨ht₀.trans hr.1, hr.2.trans hrm_t.2⟩) (fun r hr ↦
            hwυ' r ⟨ht₀.trans hr.1, hr.2.trans hrm_t.2⟩)
        have hJn : ‖siteGrads F Kop Pr κc ops Z w rm - siteGrads F Kop Pr κc ops W υ' rm‖ ≤
            Λ₁ * (C + e j * C) :=
          (pi_norm_le_iff_of_nonneg (by have := he0 j; positivity)).2 fun i ↦ by
            rw [Pi.sub_apply]; exact hJ i
        have hDn : ‖nodeGrads F Kop Pr κc ops Z w rm - nodeGrads F Kop Pr κc ops W υ' rm‖ ≤
            Λ₁ * (C + e j * C) :=
          (pi_norm_le_iff_of_nonneg (by have := he0 j; positivity)).2 fun i ↦ by
            rw [Pi.sub_apply]; exact hDg i
        have hzZ := hZ.mem rm ⟨hrm_t.1, hrm_t.2.trans ht.2⟩
        have hzW := hW.mem rm ⟨hrm_t.1, hrm_t.2.trans ht.2⟩
        have hl := hφ.lip rm ⟨ht₀.trans hrm_t.1, hrm_t.2.trans htT⟩ (Z rm) hzZ (W rm) hzW
            (siteGrads F Kop Pr κc ops Z w rm)
          (siteGrads F Kop Pr κc ops W υ' rm) (nodeGrads F Kop Pr κc ops Z w rm)
            (nodeGrads F Kop Pr κc ops W υ' rm)
        refine hl.trans ?_
        have hX : 0 ≤ ‖Z rm - W rm‖ + ‖siteGrads F Kop Pr κc ops Z w rm -
            siteGrads F Kop Pr κc ops W υ' rm‖ +
            ‖nodeGrads F Kop Pr κc ops Z w rm - nodeGrads F Kop Pr κc ops W υ' rm‖ := by positivity
        have hsum : ‖Z rm - W rm‖ + ‖siteGrads F Kop Pr κc ops Z w rm -
            siteGrads F Kop Pr κc ops W υ' rm‖ +
            ‖nodeGrads F Kop Pr κc ops Z w rm - nodeGrads F Kop Pr κc ops W υ' rm‖ ≤
              C + 2 * (Λ₁ * (C + e j * C)) := by
          linarith [hZW rm ⟨ht₀.trans hrm_t.1, hrm_t.2⟩]
        exact (mul_le_mul_of_nonneg_right hLφLp hX).trans (mul_le_mul_of_nonneg_left hsum hLp0)
      have hDeq : D = |rateMap F Kop Pr κc ops φ Z υ rm - rateMap F Kop Pr κc ops φ W υ' rm| := by
        rw [hD, hυfix rm ⟨hrm_t.1, hrm_t.2.trans ht.2⟩, hυfix' rm ⟨hrm_t.1, hrm_t.2.trans ht.2⟩]
      have hDb : D ≤ Kv * (rm - a) * (D + e j * C) + Lp * (C + 2 * (Λ₁ * (C + e j * C))) := by
        have e1 : rateMap F Kop Pr κc ops φ Z υ rm - rateMap F Kop Pr κc ops φ W υ' rm =
            (rateMap F Kop Pr κc ops φ Z υ rm - rateMap F Kop Pr κc ops φ Z w rm) +
              (rateMap F Kop Pr κc ops φ Z w rm - rateMap F Kop Pr κc ops φ W υ' rm) := by ring
        have h3 : |rateMap F Kop Pr κc ops φ Z υ rm - rateMap F Kop Pr κc ops φ W υ' rm| ≤
            Kv * (rm - a) * (D + e j * C) + Lp * (C + 2 * (Λ₁ * (C + e j * C))) := by
          rw [e1]; exact (abs_add_le _ _).trans (add_le_add hV hL)
        calc D = _ := hDeq
          _ ≤ _ := h3
      have hKr : Kv * (rm - a) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (by linarith [hrm.2]) hKv0).trans hKδ
      have hejC : 0 ≤ e j * C := mul_nonneg (he0 j) hC0
      have hDfin : D ≤ (1 + 4 * Lp * Λ₁) * (e j * C) + α * C := by
        have h1 : Kv * (rm - a) * (D + e j * C) ≤ 1 / 2 * (D + e j * C) :=
          mul_le_mul_of_nonneg_right hKr (by positivity)
        rw [hα]; linarith [hDb, h1]
      have hstep : (1 + 4 * Lp * Λ₁) * (e j * C) + α * C ≤ e (j + 1) * C := by
        have h2 : (1 + 4 * Lp * Λ₁) * (e j * C) ≤ β * (e j * C) :=
          mul_le_mul_of_nonneg_right (by rw [hβ]; linarith) hejC
        calc (1 + 4 * Lp * Λ₁) * (e j * C) + α * C ≤ β * (e j * C) + α * C := by linarith
          _ = (β * e j + α) * C := by ring
          _ ≤ e (j + 1) * C := mul_le_mul_of_nonneg_right (hestep j) hC0
      intro r hr
      by_cases hra : r ≤ a
      · exact (ih r ⟨hr.1, hra⟩).trans (mul_le_mul_of_nonneg_right (hemono j) hC0)
      · exact (hDle r ⟨le_of_not_ge hra, hr.2⟩).trans (hDfin.trans hstep)
  intro s hs
  exact hQ N s (by rw [hsN]; exact hs)

end Evolution
end Ring
end EulerBlowup
