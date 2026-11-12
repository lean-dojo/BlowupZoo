/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.HistoryDict

public import BoussinesqBlowup.Original.Evolution.StageLaws.Laws
import CAS.CEGA
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# Repacking a local solution as a partial run

A local step solves the tower equation for a short time with a given steering law, and
`local_step_repack_core` repacks that solution as a partial run of the tower. The proof splits a
derivative of a path of tower states into its coordinates, glues the recipe of each layer and moves
kinematic recipes between truncation degrees with the cocycle identity for the propagators. Along
the way the rigid part drops out of `Cdot` (`Cdot_rigid`) and a run crosses at most once
(`crossed_unique`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer ReducedSystem

variable (F : Frame)

/-- The rigid part drops out of `Cdot`. Adding the same rotation `a x^⊥` to both velocity gradients
`S₁` and `S₀` leaves the numerator and level derivatives in `Cdot` unchanged. -/
theorem Cdot_rigid (a : ℝ) (ξ η : R2) (S₁ S₀ : R2 →L[ℝ] R2) :
    -inner ℝ ξ (a • perp η + S₁ η) - inner ℝ (a • perp ξ + S₀ ξ) η = -inner ℝ ξ (S₁ η) -
      inner ℝ (S₀ ξ) η ∧
    inner ℝ ξ (a • perp (perp η) + S₁ (perp η)) - inner ℝ (a • perp (perp ξ) + S₀ (perp ξ)) η =
      inner ℝ ξ (S₁ (perp η)) - inner ℝ (S₀ (perp ξ)) η := by
  constructor
  · rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
        inner_perp_left]
    simp; ring
  · rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
        perp_perp,
      perp_perp]
    simp

/-- `StepFacts` coerces to its `StepFactsCore` part. -/
instance {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme)
    (t₀ : ℝ) (Γ : StepConsts k) :
      Coe (StepFacts T T' k βnext c t₀ Γ) (StepFactsCore T T' k βnext c t₀ Γ) :=
  ⟨StepFacts.toStepFactsCore⟩

/-- There is at most one crossing: two slow times at which the over-tilt first reaches `1` are
equal. -/
theorem crossed_unique {κ : ℝ} {Pr : Profiles} (T'' : Tower.TowerData κ Pr) (k : ℕ) {sv sv' : ℝ}
    (h : Crossed T'' k sv)
    (h' : Crossed T'' k sv') : sv = sv' := by
  rcases lt_trichotomy sv sv' with hlt | heq | hgt
  · exact absurd h.2.2 (ne_of_lt (h'.2.1 sv ⟨h.1.le, hlt⟩))
  · exact heq
  · exact absurd h'.2.2 (ne_of_lt (h.2.1 sv' ⟨h'.1.le, hgt⟩))

/-- A derivative of a path of tower states gives derivatives of each coordinate: angle, base
vorticity and, for each layer, phase, flow and propagator. -/
private theorem local_step_repack_core_aux_comp (f : ℝ → E F) (f' : E F) (s : Set ℝ) (t : ℝ)
    (h : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r ↦ (f r).1) f'.1 s t ∧ HasDerivWithinAt (fun r ↦ (f r).2.1) f'.2.1 s t ∧
    ∀ i : Fin (F.k + 1), HasDerivWithinAt (fun r ↦ ((f r).2.2 i).1) (f'.2.2 i).1 s t ∧
      HasDerivWithinAt (fun r ↦ ((f r).2.2 i).2.1) (f'.2.2 i).2.1 s t ∧
      HasDerivWithinAt (fun r ↦ ((f r).2.2 i).2.2) (f'.2.2 i).2.2 s t := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h
  have h2 := (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h
  have h21 := (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h2
  have h22 := (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t h2
  refine ⟨h1, h21, fun i ↦ ?_⟩
  have hi := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun j : Fin (F.k + 1) ↦ Analysis.Poly (F.P (j.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))
      i).hasFDerivAt.comp_hasDerivWithinAt t h22
  have hi1 := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t hi
  have hi2 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t hi
  have hi21 := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t hi2
  have hi22 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t hi2
  exact ⟨hi1, hi21, hi22⟩

/-- `truncField` at time `t` depends on the velocity only through its value at `t`. -/
theorem local_step_repack_core_aux_truncField (k l : ℕ) (u u' : ℝ → R2 → R2) (t : ℝ)
    (G : Analysis.Poly l) (h : u t = u' t) :
    Analysis.truncField k l u t G = Analysis.truncField k l u' t G := by
  unfold Analysis.truncField; rw [h]

/-- The derivative at the origin of `a ∇^⊥H + ∑ gᵢ` is `a` times the rotation plus the sum of the
derivatives, since `∇^⊥H` is `x ↦ x^⊥` near the origin. -/
theorem local_step_repack_core_aux_fderivU (Pr : Profiles) (a : ℝ) (k : ℕ) (g : ℕ → R2 → R2)
    (hg : ∀ i ∈ Finset.range k, DifferentiableAt ℝ (g i) 0) (v : R2) :
    fderiv ℝ (fun x ↦ a • perpGrad Pr.H x + ∑ i ∈ Finset.range k, g i x) 0 v =
      a • perp v + ∑ i ∈ Finset.range k, fderiv ℝ (g i) 0 v := by
  obtain ⟨hcore, hJ, -, -⟩ := steeringProfile_core_jets (Pr := Pr)
  have hpg : DifferentiableAt ℝ (perpGrad Pr.H) 0 := by
    have hev : (fun x ↦ perpGrad Pr.H x) =ᶠ[𝓝 0] fun x ↦ perp x :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2)))
        fun y hy ↦ (hcore y hy).1
    have hlin : DifferentiableAt ℝ (fun x : R2 ↦ perp x) 0 := by
      have : (fun x : R2 ↦ perp x) = fun x ↦
          (-((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0)) +
          (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1)) x := by
        funext x; simp [perp]
      rw [this]; exact (ContinuousLinearMap.differentiableAt _)
    exact (hev.differentiableAt_iff).2 hlin
  have h1 : HasFDerivAt (fun x ↦ a • perpGrad Pr.H x) (a • fderiv ℝ (perpGrad Pr.H) 0) 0 :=
    hpg.hasFDerivAt.const_smul a
  have h2 : HasFDerivAt (fun x ↦ ∑ i ∈ Finset.range k, g i x)
      (∑ i ∈ Finset.range k, fderiv ℝ (g i) 0) 0 :=
    HasFDerivAt.fun_sum fun i hi ↦ (hg i hi).hasFDerivAt
  have h3 : HasFDerivAt (fun x ↦ a • perpGrad Pr.H x + ∑ i ∈ Finset.range k, g i x)
      (a • fderiv ℝ (perpGrad Pr.H) 0 + ∑ i ∈ Finset.range k, fderiv ℝ (g i) 0) 0 := h1.add h2
  rw [h3.fderiv]
  simp [hJ v]

/-- `sumOlder F J` is the sum of `J i` over the first `F.k` layers, written as a sum over
`Finset.range F.k`. -/
theorem local_step_repack_core_aux_sumOlder (J : Fin (F.k + 1) → (R2 →L[ℝ] R2))
    (G : ℕ → (R2 →L[ℝ] R2))
    (hJ : ∀ i : Fin (F.k + 1), i.val < F.k → J i = G i.val) :
      sumOlder F J = ∑ i ∈ Finset.range F.k, G i := by
  unfold sumOlder
  rw [Finset.sum_filter]
  have h1 : (∑ a : Fin (F.k + 1), (if a.val < F.k then J a else 0)) =
      ∑ a : Fin (F.k + 1), (fun i : ℕ ↦ if i < F.k then G i else 0) a.val :=
    Finset.sum_congr rfl fun a _ ↦ by grind
  rw [h1, Fin.sum_univ_eq_sum_range (fun i ↦ if i < F.k then G i else 0) (F.k + 1),
      Finset.sum_range_succ,
    ite_eq_right (lt_irrefl _), add_zero]
  exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.1 hi)

/-- The amplitude coefficients `aCoef` and `bCoef` at time `t` only depend on the phase at `t`, the
gradient `G` at `t` and `Aflat`. -/
theorem local_step_repack_core_aux_coef {M : ℕ} (B B' : Background)
    (Xt Xt' : ℝ → Analysis.Poly M) (t : ℝ)
    (hX : Xt t = Xt' t) (hG : B.G t = B'.G t) (hA : B.Aflat = B'.Aflat) :
    aCoef B Xt t = aCoef B' Xt' t ∧ bCoef Xt t = bCoef Xt' t := by
  unfold aCoef bCoef Layer.xiN; rw [hX, hG, hA]; exact ⟨rfl, rfl⟩

/-- Backgrounds with the same temperature at `t` have the same gradient `G` at `t`, and with the
same initial temperature they have the same `Aflat` and `σ`. -/
theorem local_step_repack_core_aux_bgG (κ : ℝ) (B B' : Background) :
    (∀ t, B.Th t = B'.Th t → B.G t = B'.G t) ∧
    (B.Th B.tIn = B'.Th B'.tIn → B.Aflat = B'.Aflat ∧ B.sigma κ = B'.sigma κ) := by
  refine ⟨fun t h ↦ by simp only [Background.G, h], fun h ↦ ?_⟩
  have hA : B.Aflat = B'.Aflat := by simp only [Background.Aflat, Background.G, h]
  exact ⟨hA, by simp only [Background.sigma, hA]⟩

/-- Gluing a layer's recipe. An old recipe up to `t₀` and a solution of the phase, flow and
propagator equations on `[t₀, τ]` with matching values at `t₀` combine into a recipe over the glued
background `B'`, with phase `R₁.Xt` then `Xf` and propagators `Y t (Y s)⁻¹` and `YR t (YR s)⁻¹`. -/
private theorem local_step_repack_core_aux_layer (κ : ℝ) (p : LayerParams) (Bold B' Bf : Background)
    (R₁ : RecipeKin κ p.M Bold)
    (t₀ τ : ℝ) (htI : Bold.tIn ≤ t₀) (ht : t₀ ≤ τ) (hτold : Bold.τ = t₀) (hτ' : B'.τ = τ)
    (htIn' : B'.tIn = Bold.tIn)
    (hfr : B'.frame = Bold.frame) (hXin : B'.Xin = Bold.Xin)
    (Y YR : ℝ → (R2 →L[ℝ] R2)) (Xf : ℝ → Analysis.Poly p.M) (Uf : ℝ → R2 → R2)
    (hYold : ∀ t ∈ Icc Bold.tIn t₀, Y t = R₁.Phi t Bold.tIn)
    (hYRold : ∀ t ∈ Icc Bold.tIn t₀, YR t = R₁.Rhat t Bold.tIn)
    (hXf0 : Xf t₀ = R₁.Xt t₀)
    (hXf : ∀ t ∈ Icc t₀ τ, HasDerivWithinAt Xf
      (Analysis.truncField p.M p.M Uf t (Xf t)) (Icc t₀ τ) t)
    (hYf : ∀ t ∈ Icc t₀ τ, HasDerivWithinAt Y ((fderiv ℝ (Uf t) 0).comp (Y t)) (Icc t₀ τ) t)
    (hYRf : ∀ t ∈ Icc t₀ τ,
      HasDerivWithinAt YR ((Bf.sigma κ • ampGen (aCoef Bf Xf t) (bCoef Xf t)).comp (YR t))
        (Icc t₀ τ) t)
    (hUold : ∀ t ∈ Icc Bold.tIn t₀, B'.U t = Bold.U t) (hUf : ∀ t ∈ Icc t₀ τ, B'.U t = Uf t)
    (hThold : ∀ t ∈ Icc Bold.tIn t₀, B'.Th t = Bold.Th t) (hThf : ∀ t ∈ Icc t₀ τ, B'.Th t = Bf.Th t)
    (hThf0 : Bf.Th Bf.tIn = B'.Th B'.tIn)
    (hunit : ∀ t ∈ Icc Bold.tIn τ, IsUnit (Y t) ∧ IsUnit (YR t)) :
    ∃ R : RecipeKin κ p.M B', (R.Xt = fun t ↦ if t ≤ t₀ then R₁.Xt t else Xf t) ∧
      (∀ t s, R.Phi t s = (Y t).comp (Ring.inverse (Y s))) ∧
      (∀ t s, R.Rhat t s = (YR t).comp (Ring.inverse (YR s))) := by
  set Xt'' : ℝ → Analysis.Poly p.M := fun t ↦ if t ≤ t₀ then R₁.Xt t else Xf t
  have hXle : ∀ t, t ≤ t₀ → Xt'' t = R₁.Xt t := fun t h ↦ ite_eq_left h
  have hXge : ∀ t, t₀ ≤ t → Xt'' t = Xf t := fun t h ↦ by
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [hXle _ le_rfl, hXf0]
    · exact ite_eq_right (not_le.2 hlt)
  have hIold : Icc Bold.tIn Bold.τ = Icc Bold.tIn t₀ := by rw [hτold]
  have hInew : Icc B'.tIn B'.τ = Icc Bold.tIn τ := by rw [htIn', hτ']
  have hU0 : Bold.U t₀ = Uf t₀ := by rw [← hUold t₀ ⟨htI, le_rfl⟩, hUf t₀ ⟨le_rfl, ht⟩]
  obtain ⟨hGeq, hAσ⟩ := local_step_repack_core_aux_bgG κ Bold B'
  obtain ⟨hGeqf, hAσf⟩ := local_step_repack_core_aux_bgG κ Bf B'
  have hTh0 : Bold.Th Bold.tIn = B'.Th B'.tIn := by rw [htIn', hThold _ ⟨le_rfl, htI⟩]
  obtain ⟨hAold, hσold⟩ := hAσ hTh0
  obtain ⟨hAf, hσf⟩ := hAσf hThf0
  have hsol : ∀ t ∈ Icc Bold.tIn τ,
      HasDerivWithinAt Xt'' (Analysis.truncField p.M p.M B'.U t (Xt'' t)) (Icc Bold.tIn τ) t := by
    have hg : ∀ t ∈ Icc Bold.tIn t₀,
        HasDerivWithinAt R₁.Xt (Analysis.truncField p.M p.M Bold.U t (R₁.Xt t))
          (Icc Bold.tIn t₀) t := by
      intro t ht'
      have := R₁.phase.solves t (hIold ▸ ht')
      rwa [hIold] at this
    have hglue := glue_hasDerivWithinAt_Icc R₁.Xt Xf Xt'' (fun t ↦
        Analysis.truncField p.M p.M Bold.U t (R₁.Xt t))
      (fun t ↦ Analysis.truncField p.M p.M Uf t (Xf t)) htI ht hg hXf hXf0.symm
      (by rw [← hXf0]; exact local_step_repack_core_aux_truncField _ _ _ _ _ _ hU0)
      (fun t h ↦ ite_eq_left h) (fun t h ↦ ite_eq_right (not_le.2 h))
    intro t ht'
    refine (hglue t ht').congr_deriv ?_
    split_ifs with hle
    · rw [hXle t hle]
      exact local_step_repack_core_aux_truncField _ _ _ _ _ _ (hUold t ⟨ht'.1, hle⟩).symm
    · rw [hXge t (not_le.1 hle).le]
      exact local_step_repack_core_aux_truncField _ _ _ _ _ _
        (hUf t ⟨(not_le.1 hle).le, ht'.2⟩).symm
  have hdat : Xt'' B'.tIn = phaseDatum B' p.M := by
    rw [htIn', hXle _ htI, R₁.phase.datum]
    simp only [phaseDatum, Background.seedDir, Background.e1', Background.e2', hfr, hXin]
  have hA : ∀ t ∈ Icc Bold.tIn τ, HasDerivWithinAt Y ((B'.D t).comp (Y t)) (Icc Bold.tIn τ) t := by
    have hg : ∀ t ∈ Icc Bold.tIn t₀,
        HasDerivWithinAt Y ((Bold.D t).comp (Y t)) (Icc Bold.tIn t₀) t := by
      intro t ht'
      have h1 := R₁.flow.eqn Bold.tIn (hIold ▸ ⟨le_rfl, htI⟩) t (hIold ▸ ht')
      rw [hIold] at h1
      rw [hYold t ht']
      exact h1.congr (fun s hs ↦ hYold s hs) (hYold t ht')
    have hglue := glue_hasDerivWithinAt_Icc Y Y Y (fun t ↦ (Bold.D t).comp (Y t))
      (fun t ↦ (fderiv ℝ (Uf t) 0).comp (Y t)) htI ht hg hYf rfl
      (by simp only [Background.D, hU0]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    intro t ht'
    refine (hglue t ht').congr_deriv ?_
    split_ifs with hle
    · simp only [Background.D, hUold t ⟨ht'.1, hle⟩]
    · simp only [Background.D, hUf t ⟨(not_le.1 hle).le, ht'.2⟩]
  obtain ⟨hflow, -⟩ := oneTime_propagator (fun t ↦ B'.D t) Y Bold.tIn τ hA
      (fun t ht' ↦ (hunit t ht').1)
  have hAR : ∀ t ∈ Icc Bold.tIn τ,
      HasDerivWithinAt YR ((B'.sigma κ • ampGen (aCoef B' Xt'' t) (bCoef Xt'' t)).comp (YR t))
        (Icc Bold.tIn τ) t := by
    have hg : ∀ t ∈ Icc Bold.tIn t₀, HasDerivWithinAt YR
        ((Bold.sigma κ • ampGen (aCoef Bold R₁.Xt t) (bCoef R₁.Xt t)).comp (YR t))
          (Icc Bold.tIn t₀) t := by
      intro t ht'
      have h1 := R₁.prop.eqn Bold.tIn (hIold ▸ ⟨le_rfl, htI⟩) t (hIold ▸ ht')
      rw [hIold] at h1
      rw [hYRold t ht']
      exact h1.congr (fun s hs ↦ hYRold s hs) (hYRold t ht')
    have hj : (Bold.sigma κ • ampGen (aCoef Bold R₁.Xt t₀) (bCoef R₁.Xt t₀)).comp (YR t₀) =
        (Bf.sigma κ • ampGen (aCoef Bf Xf t₀) (bCoef Xf t₀)).comp (YR t₀) := by
      obtain ⟨ha, hb⟩ := local_step_repack_core_aux_coef Bold Bf R₁.Xt Xf t₀ hXf0.symm
        ((hGeq t₀ (hThold t₀ ⟨htI, le_rfl⟩).symm).trans (hGeqf t₀ (hThf t₀ ⟨le_rfl, ht⟩).symm).symm)
          (hAold.trans hAf.symm)
      rw [hσold, hσf, ha, hb]
    have hglue := glue_hasDerivWithinAt_Icc YR YR YR
      (fun t ↦ (Bold.sigma κ • ampGen (aCoef Bold R₁.Xt t) (bCoef R₁.Xt t)).comp (YR t))
      (fun t ↦ (Bf.sigma κ • ampGen (aCoef Bf Xf t) (bCoef Xf t)).comp (YR t)) htI ht hg hYRf rfl hj
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    intro t ht'
    refine (hglue t ht').congr_deriv ?_
    split_ifs with hle
    · obtain ⟨ha, hb⟩ := local_step_repack_core_aux_coef Bold B' R₁.Xt Xt'' t (hXle t hle).symm
        (hGeq t (hThold t ⟨ht'.1, hle⟩).symm) hAold
      rw [hσold, ha, hb]
    · obtain ⟨ha, hb⟩ := local_step_repack_core_aux_coef Bf B' Xf Xt'' t
        (hXge t (not_le.1 hle).le).symm (hGeqf t (hThf t ⟨(not_le.1 hle).le, ht'.2⟩).symm) hAf
      rw [hσf, ha, hb]
  obtain ⟨hprop, -⟩ := oneTime_propagator (fun t ↦
      B'.sigma κ • ampGen (aCoef B' Xt'' t) (bCoef Xt'' t)) YR Bold.tIn τ
    hAR (fun t ht' ↦ (hunit t ht').2)
  refine ⟨⟨Xt'', fun t s ↦ (Y t).comp (Ring.inverse (Y s)), fun t s ↦
      (YR t).comp (Ring.inverse (YR s)),
    ⟨?_, hdat⟩, ?_, ?_⟩, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · intro t ht'; rw [hInew] at ht' ⊢; exact hsol t ht'
  · rw [hInew]; exact hflow
  · rw [hInew]; exact hprop

/-- A kinematic recipe of layer `m` can be moved to any truncation degree `M` equal to `(T'.P m).M`,
keeping its phase and propagators. -/
theorem local_step_repack_core_aux_kinM {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (m : ℕ)
    (τ : ℝ) (M : ℕ)
    (hM : (T'.P m).M = M) (R : RecipeKin κ (T'.P m).M (T'.bg m τ)) (hK : T'.IsKinOn m τ R) :
    ∃ R₁ : RecipeKin κ M (T'.bg m τ), (∀ t' ∈ Icc (T'.tIn m) τ, ∀ x, R₁.X t' x = T'.X m t' x) ∧
      (∀ s ∈ Icc (T'.tIn m) τ, ∀ t' ∈ Icc (T'.tIn m) τ, R₁.Phi t' s = T'.Phi m t' s) ∧
      (∀ s ∈ Icc (T'.tIn m) τ, ∀ t' ∈ Icc (T'.tIn m) τ, R₁.Rhat t' s = T'.Rhat m t' s) := by
  subst hM
  exact ⟨R, hK.X_eq, hK.Phi_eq, hK.Rhat_eq⟩

/-- A recipe transported along `M = M'` keeps its phase and propagators. -/
private theorem local_step_repack_core_aux_castM {κ : ℝ} {B : Background} {M M' : ℕ} (h : M = M')
    (R : RecipeKin κ M B) :
    ∃ R' : RecipeKin κ M' B, (∀ t x, R'.X t x = R.X t x) ∧ R'.Phi = R.Phi ∧ R'.Rhat = R.Rhat := by
  subst h; exact ⟨R, fun _ _ ↦ rfl, rfl, rfl⟩

/-- For invertible `a` and `b`, `a b⁻¹` is invertible with inverse `b a⁻¹`. -/
theorem local_step_repack_core_aux_units (a b : R2 →L[ℝ] R2) (ha : IsUnit a) (hb : IsUnit b) :
    IsUnit (a.comp (Ring.inverse b)) ∧ Ring.inverse (a.comp (Ring.inverse b)) =
      b.comp (Ring.inverse a) ∧
    (a.comp (Ring.inverse b)).comp (b.comp (Ring.inverse a)) = ContinuousLinearMap.id ℝ R2 := by
  obtain ⟨ua, rfl⟩ := ha
  obtain ⟨ub, rfl⟩ := hb
  have h1 : (↑ua : R2 →L[ℝ] R2).comp (Ring.inverse (↑ub : R2 →L[ℝ] R2)) =
      ((ua * ub⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2) := by
    rw [Ring.inverse_unit, Units.val_mul]; rfl
  have h2 : (↑ub : R2 →L[ℝ] R2).comp (Ring.inverse (↑ua : R2 →L[ℝ] R2)) =
      ((ub * ua⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2) := by
    rw [Ring.inverse_unit, Units.val_mul]; rfl
  refine ⟨by rw [h1]; exact Units.isUnit _, ?_, ?_⟩
  · rw [h1, h2, Ring.inverse_unit, mul_inv_rev, inv_inv]
  · rw [h1, h2, ← ContinuousLinearMap.mul_def, ← Units.val_mul]; simp; rfl

/-- The cocycle identity `(a b⁻¹)(c b⁻¹)⁻¹ = a c⁻¹` for invertible `b` and `c`. -/
theorem local_step_repack_core_aux_cocy (a b c : R2 →L[ℝ] R2) (hb : IsUnit b) (hc : IsUnit c) :
    (a.comp (Ring.inverse b)).comp (Ring.inverse (c.comp (Ring.inverse b))) =
      a.comp (Ring.inverse c) := by
  rw [(local_step_repack_core_aux_units c b hc hb).2.1, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (Ring.inverse b) b,
      ← ContinuousLinearMap.mul_def (Ring.inverse b) b,
    Ring.inverse_mul_cancel b hb]
  rfl

/-- A recipe that matches the stored phase, propagators and layer fields of layer `m` gives a recipe
`R'` with `T'.IsKinOn m τ R'` that builds the same layer with the stored parameters. -/
theorem local_step_repack_core_aux_kin {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr)
    (m : ℕ) (τ : ℝ)
    (p : LayerParams) (B : Background) (Nn : ℝ) (hp : T'.P m = p) (hB : T'.bg m τ = B)
    (hN : T'.N (m - 1) = Nn)
    (R : RecipeKin κ p.M B) (hX : ∀ t' ∈ Icc (T'.tIn m) τ, ∀ x, R.X t' x = T'.X m t' x)
    (hPhi : ∀ s ∈ Icc (T'.tIn m) τ, ∀ t' ∈ Icc (T'.tIn m) τ, R.Phi t' s = T'.Phi m t' s)
    (hRhat : ∀ s ∈ Icc (T'.tIn m) τ, ∀ t' ∈ Icc (T'.tIn m) τ, R.Rhat t' s = T'.Rhat m t' s)
    (hf : ∀ t' ∈ Icc (T'.tIn m) τ, ∀ x,
      T'.θL m t' x = Layer.thetaLayer Pr p R Nn t' x ∧
      T'.omL m t' x = Layer.omegaLayer Pr p R Nn t' x ∧
        T'.uL m t' x = Layer.uLayer Pr p R Nn t' x) :
    ∃ R' : RecipeKin κ (T'.P m).M (T'.bg m τ), T'.IsKinOn m τ R' ∧
      ∀ t' ∈ Icc (T'.tIn m) τ, ∀ x,
        T'.θL m t' x = Layer.thetaLayer Pr (T'.P m) R' (T'.N (m - 1)) t' x ∧
        T'.omL m t' x = Layer.omegaLayer Pr (T'.P m) R' (T'.N (m - 1)) t' x ∧
        T'.uL m t' x = Layer.uLayer Pr (T'.P m) R' (T'.N (m - 1)) t' x := by
  subst hp hB hN
  exact ⟨R, ⟨hX, hPhi, hRhat⟩, hf⟩

/-- Derivatives of an angle glued from `ψ₀`, a solution `q` of rate `υ` and its tangent line. -/
theorem hasDerivAt_of_glued_angle {ψ ψ₀ q υ : ℝ → ℝ} {t₀ t₁ : ℝ} (h0 : 0 < t₀)
    (h01 : t₀ < t₁) (hle : ∀ t ≤ t₀, ψ t = ψ₀ t) (hon : ∀ t ∈ Icc 0 t₁, ψ t = q t)
    (haff : ∀ t, t₁ ≤ t → ψ t = q t₁ + υ t₁ * (t - t₁)) (hC : ContDiffOn ℝ ∞ q (Icc 0 t₁))
    (hq : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt q (υ t) (Icc t₀ t₁) t)
    (hψ₀ : DifferentiableAt ℝ ψ₀ t₀) :
    (∀ t ∈ Icc t₀ t₁, HasDerivAt ψ (υ t) t) ∧ ∀ t ≤ t₀, deriv ψ t = deriv ψ₀ t := by
  have hwin : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt ψ (υ t) (Icc t₀ t₁) t := fun t ht ↦
    (hq t ht).congr (fun s hs ↦ hon s ⟨h0.le.trans hs.1, hs.2⟩) (hon t ⟨h0.le.trans ht.1, ht.2⟩)
  have hrate : ∀ t ∈ Icc t₀ t₁, HasDerivAt ψ (υ t) t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hgt
    · have hD := ((hC.congr hon).differentiableOn (by simp) t₀ ⟨h0.le, h01.le⟩).differentiableAt
        (Icc_mem_nhds h0 h01)
      exact ((uniqueDiffOn_Ici t₀ t₀ self_mem_Ici).eq_deriv _ hD.hasDerivAt.hasDerivWithinAt
        ((hwin t₀ ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE h01))) ▸ hD.hasDerivAt
    rcases ht.2.eq_or_lt with rfl | hlt
    · have hlin : HasDerivAt (fun r ↦ q t + υ t * (r - t)) (υ t) t := by
        simpa using (((hasDerivAt_id t).sub_const t).const_mul (υ t)).const_add (q t)
      exact glue_hasDerivAt ψ _ ψ t _ ((hwin t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hgt))
        hlin.hasDerivWithinAt (haff t le_rfl) (fun _ _ ↦ rfl) haff
    · exact (hwin t ht).hasDerivAt (Icc_mem_nhds hgt hlt)
  refine ⟨hrate, fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | hlt
  · exact (uniqueDiffOn_Iic t t self_mem_Iic).eq_deriv _
      (hrate t ⟨le_rfl, h01.le⟩).differentiableAt.hasDerivAt.hasDerivWithinAt
      (hψ₀.hasDerivAt.hasDerivWithinAt.congr (fun s hs ↦ hle s hs) (hle t le_rfl))
  · exact Filter.EventuallyEq.deriv_eq ((eventually_lt_nhds hlt).mono fun s hs ↦ hle s hs.le)

/-- Repacking a local solution as a run. Given a partial run up to `t₀ ≥ T.t k` and an admissible
solution `f` of the tower equation on `[t₀, t₀ + δ']` with law `φ` and smooth stirrer angle, there
is a tower `T''` that agrees with `T'` up to `t₀`, has history `f`, and keeps all the recorded
properties of a run (kinematics, cocycles, layer recipes, strain law) up to `t₀ + δ'`. -/
theorem local_step_repack_core {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ δ' : ℝ)
    (ht₀ : T.t k ≤ t₀)
    (hδ : 0 < δ') (hδr : t₀ + δ' ≤ Γ.box.Tera) (hrun : Tower.IsPartialRun T T' k c βnext t₀)
    (hB' : T'.BaseOK)
    (hSF : StepFactsCore T T' k βnext c t₀ Γ) (hms1 : T'.manStart 1 ≤ t₀)
    (φ : SteeringLaw (frameOf T k βnext Γ.box.Tera))
    (f : ℝ → E (frameOf T k βnext Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivWithinAt f
      (G (frameOf T k βnext Γ.box.Tera) κ Pr φ t f) (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (ms : ℝ) (hmsA : ms ≤ t₀ ∨ T'.manStart (k + 1) ≤ t₀ → ms = T'.manStart (k + 1))
    (p' : LayerParams)
    (hp' : p'.β = (T'.P (k + 1)).β) (hp'0 : k = 0 → p' = T'.P 1) :
    ∃ T'' : Tower.TowerData κ Pr,
      T''.P (k + 1) = p' ∧ (∀ m, m ≤ k → T''.P m = T'.P m) ∧ T''.base = T'.base ∧ T''.t = T'.t ∧
      T''.manStart (k + 1) = ms ∧ (∀ m, m ≤ k → T''.manStart m = T'.manStart m) ∧
      T''.Dsel = T'.Dsel ∧
      T.AgreesUpTo T'' k ∧ T''.BaseOK ∧ Tower.RunsAgreeUpTo T'' T' k t₀ ∧
      (∀ s ∈ Icc 0 (t₀ + δ'), historyOf T T'' k βnext Γ.box.Tera s = f s) ∧
      (∀ t, t ≤ t₀ → T''.ψ t = T'.ψ t) ∧ (∀ t ∈ Icc 0 (t₀ + δ'), T''.ψ t = (f t).1) ∧
      ContDiffOn ℝ ∞ T''.ψ (Icc 0 (t₀ + δ')) ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivAt T''.ψ (Fψ (frameOf T k βnext Γ.box.Tera) κ Pr φ f t) t) ∧
      deriv T''.ψ t₀ = deriv T'.ψ t₀ ∧
      (DifferentiableAt ℝ T''.ψ (t₀ + δ') ∧ DifferentiableAt ℝ T''.ψ (T.t k) ∧
        deriv T''.ψ (T.t k) = -(T''.Strue k (T.t k))) ∧
      (∀ t ∈ Icc (T.t k) (t₀ + δ'),
        T''.xiN (k + 1) t = childXi (frameOf T k βnext Γ.box.Tera) (f t) ∧
        T''.xiN k t = parentXi (frameOf T k βnext Γ.box.Tera) (f t) ∧
        (1 ≤ k → T''.growth k t = growthOf (frameOf T k βnext Γ.box.Tera) (f t)) ∧
        T''.childC k t = T''.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t)) ∧
      (∀ t ∈ Icc (T.t k) t₀, T''.Strue k t = T'.Strue k t) ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), T''.Strue k t =
        -(lawW (frameOf T k βnext Γ.box.Tera) t (f t)
          (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t))) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 →
        ContinuousOn (fun q : ℝ × ℝ ↦ T''.Phi m q.1 q.2)
          (Icc (T''.tIn m) (t₀ + δ') ×ˢ Icc (T''.tIn m) (t₀ + δ')) ∧
        ContinuousOn (fun q : ℝ × ℝ ↦ T''.Rhat m q.1 q.2)
          (Icc (T''.tIn m) (t₀ + δ') ×ˢ Icc (T''.tIn m) (t₀ + δ')) ∧
        (∀ s ∈ Icc (T''.tIn m) (t₀ + δ'), ∀ t' ∈ Icc (T''.tIn m) (t₀ + δ'),
          IsUnit (T''.Phi m s (T''.tIn m)) ∧
          T''.Phi m t' s = (T''.Phi m t' (T''.tIn m)).comp
            (Ring.inverse (T''.Phi m s (T''.tIn m))) ∧
          IsUnit (T''.Rhat m s (T''.tIn m)) ∧
          T''.Rhat m t' s = (T''.Rhat m t' (T''.tIn m)).comp
            (Ring.inverse (T''.Rhat m s (T''.tIn m))))) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → ∃ R : RecipeKin κ (T''.P m).M (T''.bg m (t₀ + δ')),
        T''.IsKinOn m (t₀ + δ') R ∧
        ∀ t' ∈ Icc (T''.tIn m) (t₀ + δ'), ∀ x,
          T''.θL m t' x = Layer.thetaLayer Pr (T''.P m) R (T''.N (m - 1)) t' x ∧
          T''.omL m t' x = Layer.omegaLayer Pr (T''.P m) R (T''.N (m - 1)) t' x ∧
          T''.uL m t' x = Layer.uLayer Pr (T''.P m) R (T''.N (m - 1)) t' x) := by
  have hP := Lit.potential_theory_R2
  classical
  obtain ⟨hagr, hβ', -, -, -, -, -, -, -, -, hends', hkc', -, hkin'⟩ := hrun
  let F := frameOf T k βnext Γ.box.Tera
  have hτ : t₀ < t₀ + δ' := by linarith
  have hFbase : F.base = T'.base := hagr.base.symm
  have hFP' : ∀ m, m ≤ k → F.P m = T'.P m := fun m hm ↦
    (ite_eq_left hm).trans (hagr.params m hm).1.symm
  have ht' : ∀ m, m ≤ k → T'.t m = T.t m := fun m hm ↦ (hagr.times m hm).1
  have htIn' : ∀ m, m ≤ k + 1 → T'.tIn m = T.tIn m := fun m hm ↦ ht' (m - 1) (by omega)
  have hFtIn : ∀ m, m ≤ k + 1 → F.tIn m = T.tIn m := fun m hm ↦ congrArg T.tIn (min_eq_left hm)
  have hFO : FrameOK F κ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ := hSF.frameOK
  have hHO : HistOK F κ Pr (historyOf T T' k βnext Γ.box.Tera) t₀ Γ.R := hSF.histOK
  have hTmono : ∀ i j, i ≤ j → j ≤ k + 1 → T.tIn i ≤ T.tIn j := fun i j hij hj ↦ by
    simpa only [hFtIn i (hij.trans hj), hFtIn j hj] using hFO.tIn_mono i j hij
  have hTle : ∀ m, m ≤ k + 1 → T.tIn m ≤ T.t k := fun m hm ↦ hTmono m (k + 1) hm le_rfl
  have hTle0 : ∀ m, m ≤ k + 1 → T.tIn m ≤ t₀ := fun m hm ↦ (hTle m hm).trans ht₀
  have hT0 : ∀ m, m ≤ k + 1 → 0 ≤ T.tIn m := fun m hm ↦ hFtIn m hm ▸ (hFO.tIn_mem m hm).1
  have htk0' : 0 ≤ T.t k := hSF.tk_nonneg
  have ht00 : 0 < t₀ := by
    have h3 : 0 < T'.base.firstFreeLength / Real.sqrt (κ * T'.base.A0) :=
      div_pos T'.base.firstFreeLength_pos (Real.sqrt_pos.2 (by rw [hB'.normalisation]; norm_num))
    linarith [hB'.manStart1]
  have hist : ∀ s ∈ Icc 0 t₀, f s = historyOf T T' k βnext Γ.box.Tera s := hadm.hist
  have hreadψ : ∀ s ∈ Icc 0 t₀, (f s).1 = T'.ψ s := fun s hs ↦ by rw [hist s hs]; rfl
  have hreadΩ : ∀ s ∈ Icc 0 t₀, (f s).2.1 = T'.Om0 s := fun s hs ↦ by rw [hist s hs]; rfl
  have hread : ∀ (i : Fin (k + 1)), ∀ s ∈ Icc 0 t₀, (f s).2.2 i =
      (Analysis.jet (F.P (i.val + 1)).M (T'.X (i.val + 1) (max s (T.tIn (i.val + 1)))),
        T'.Phi (i.val + 1) (max s (T.tIn (i.val + 1))) (T.tIn (i.val + 1)),
        T'.Rhat (i.val + 1) (max s (T.tIn (i.val + 1))) (T.tIn (i.val + 1))) :=
    fun i s hs ↦ by rw [hist s hs]; rfl
  have hmemh : ∀ s ∈ Icc 0 t₀, historyOf T T' k βnext Γ.box.Tera s ∈ Region F Γ.R Γ.γ Γ.c Γ.r₀ :=
    fun s hs ↦ hSF.mem s hs (mem_closedBall_self hSF.r_pos.le)
  have hmemf : ∀ s ∈ Icc 0 (t₀ + δ'), f s ∈ Region F Γ.R Γ.γ Γ.c Γ.r₀ := fun s hs ↦
    (le_or_gt s t₀).elim (fun hle ↦ hist s ⟨hs.1, hle⟩ ▸ hmemh s ⟨hs.1, hle⟩)
      fun hlt ↦ hadm.mem s ⟨hlt.le, hs.2⟩
  obtain ⟨_, -, hreg⟩ := tower_layers_reg F κ Pr Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFO
  obtain ⟨-, -, -, hsmf, -, -⟩ := hreg t₀ (t₀ + δ') (historyOf T T' k βnext Γ.box.Tera) f
    (htk0'.trans ht₀) hτ.le hδr hSF.cont hmemh hHO hadm
  have hfr : ∀ m, 1 ≤ m → m ≤ k + 1 → F.frame m = T'.frameAt m := fun m _ hm ↦ by
    change T.frameAt (min m (k + 1)) = _
    simp only [min_eq_left hm, Tower.TowerData.frameAt, sub_self, htIn' m hm,
      (hagr.fields (m - 1) (by omega) (T.tIn m) (hTle m hm)).2.2.2]
  have hHF := history_fields F κ Pr T' t₀ f hB' hFbase (fun m _ hm ↦ hFP' m hm)
    (fun m _ hm ↦ (hFtIn m hm).trans (htIn' m hm).symm) hfr
    (by rw [hFtIn 1 (by omega)]; exact hT0 1 (by omega)) hFO.tIn_mono (fun m hm ↦ hHO.tIn_le m hm)
    hreadψ hreadΩ
    (fun i s hs ↦ by rw [hFtIn (i.val + 1) i.isLt]; exact congrArg Prod.fst (hread i s hs))
    (fun i s hs ↦ by rw [hFtIn (i.val + 1) i.isLt]; exact congrArg (·.2.1) (hread i s hs))
    (fun i s hs ↦ by rw [hFtIn (i.val + 1) i.isLt]; exact congrArg (·.2.2) (hread i s hs))
    (fun m hm1 hmk ↦ hkin' m hm1 (hmk.trans k.le_succ))
    (fun m hm1 hmk s hs t' ht' ↦ (hkc' m hm1 (hmk.trans k.le_succ)).2.2 s hs t' ht')
    (fun i t ht ↦ (hsmf i t ⟨ht.1, ht.2.trans hτ.le⟩).2)
  set ψ'' : ℝ → ℝ := fun t ↦ if t ≤ t₀ then T'.ψ t else if t ≤ t₀ + δ' then (f t).1 else
    (f (t₀ + δ')).1 + Fψ F κ Pr φ f (t₀ + δ') * (t - (t₀ + δ'))
  have hψle : ∀ t, t ≤ t₀ → ψ'' t = T'.ψ t := fun t ht ↦ ite_eq_left ht
  have hψf : ∀ t ∈ Icc 0 (t₀ + δ'), ψ'' t = (f t).1 := fun t ht ↦ by
    by_cases hle : t ≤ t₀
    · rw [hψle t hle, hreadψ t ⟨ht.1, hle⟩]
    · exact (ite_eq_right hle).trans (ite_eq_left ht.2)
  have hψC'' : ContDiffOn ℝ ∞ ψ'' (Icc 0 (t₀ + δ')) := hψC.congr hψf
  obtain ⟨hψrate, hψdle⟩ := hasDerivAt_of_glued_angle (υ := Fψ F κ Pr φ f) ht00 hτ hψle hψf
    (fun t ht ↦ by
      rcases ht.eq_or_lt with rfl | hlt
      · rw [hψf _ ⟨by linarith, le_rfl⟩, sub_self, mul_zero, add_zero]
      · exact (ite_eq_right (by linarith)).trans (ite_eq_right (not_le.2 hlt)))
    hψC (fun t ht ↦ (local_step_repack_core_aux_comp F f _ _ t (hode t ht)).1) hends'.2.1
  set Om0'' : ℝ → ℝ := fun t ↦ κ * T'.base.A0 * ∫ τ in (0 : ℝ)..t, Real.sin (ψ'' τ)
  set bTh : ℝ → R2 → ℝ := fun t x ↦ T'.base.Theta0 *
    Real.sin (inner ℝ (T'.base.N0 • frameE2 (ψ'' t)) x) * Pr.χ0 (Tower.rot (-(ψ'' t)) x)
  set bU : ℝ → R2 → R2 := fun t x ↦ perpGrad (fun y ↦ -(Om0'' t / T'.base.N0 ^ 2) *
    Real.cos (inner ℝ (T'.base.N0 • frameE2 (ψ'' t)) y) * Pr.χ0 (Tower.rot (-(ψ'' t)) y)) x
  set th'' : ℕ → ℝ → R2 → ℝ := fun m t x ↦ if t ≤ t₀ then T'.θL m t x else
    if m = 0 then bTh t x else (fieldOf F κ Pr f m).th t x
  set om'' : ℕ → ℝ → R2 → ℝ := fun m t x ↦ if t ≤ t₀ then T'.omL m t x else
    if m = 0 then curl2 (bU t) x else (fieldOf F κ Pr f m).om t x
  set u'' : ℕ → ℝ → R2 → R2 := fun m t x ↦ if t ≤ t₀ then T'.uL m t x else
    if m = 0 then bU t x else (fieldOf F κ Pr f m).u t x
  have hOm0le : ∀ s ∈ Icc 0 t₀, Om0'' s = T'.Om0 s := fun s hs ↦ by
    have heq : EqOn (fun τ ↦ Real.sin (ψ'' τ)) (fun τ ↦ Real.sin (T'.ψ τ)) (uIcc 0 s) :=
      fun τ hτ' ↦ by
        rw [uIcc_of_le hs.1] at hτ'
        simp only [hψle τ (hτ'.2.trans hs.2)]
    exact congrArg (κ * T'.base.A0 * ·) (intervalIntegral.integral_congr heq)
  have hfΩ : ∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivWithinAt (fun r ↦ (f r).2.1)
      (κ * T'.base.A0 * Real.sin (ψ'' t)) (Icc t₀ (t₀ + δ')) t := fun t ht ↦ by
    have hG : (G F κ Pr φ t f).2.1 = κ * T'.base.A0 * Real.sin (ψ'' t) := by
      change κ * F.base.A0 * Real.sin (f t).1 = _
      rw [hFbase, hψf t ⟨ht00.le.trans ht.1, ht.2⟩]
    exact hG ▸ (local_step_repack_core_aux_comp F f _ _ t (hode t ht)).2.1
  have hΩf : ∀ s ∈ Icc 0 (t₀ + δ'), (f s).2.1 = Om0'' s := fun s hs ↦ by
    by_cases hle : s ≤ t₀
    · rw [hreadΩ s ⟨hs.1, hle⟩, hOm0le s ⟨hs.1, hle⟩]
    · exact Om0_of_ode ψ'' (fun r ↦ (f r).2.1) (κ * T'.base.A0) t₀ (t₀ + δ') ht00.le
        hψC''.continuousOn (by rw [hreadΩ t₀ ⟨ht00.le, le_rfl⟩, ← hOm0le t₀ ⟨ht00.le, le_rfl⟩])
        hfΩ s ⟨le_of_lt (not_le.1 hle), hs.2⟩
  have hΦ : ∀ m, m ≤ k → ∀ s ∈ Icc (T.tIn m) (t₀ + δ'),
      th'' m s = (fieldOf F κ Pr f m).th s ∧ om'' m s = (fieldOf F κ Pr f m).om s ∧
        u'' m s = (fieldOf F κ Pr f m).u s := by
    intro m hm s hs
    rcases le_or_gt s t₀ with hle | hlt
    · obtain ⟨h1, h2, h3⟩ : (fieldOf F κ Pr f m).th s = T'.θL m s ∧
          (fieldOf F κ Pr f m).om s = T'.omL m s ∧ (fieldOf F κ Pr f m).u s = T'.uL m s := by
        rcases m with _ | n
        · have hs0 : s ∈ Icc 0 t₀ := ⟨(hT0 0 (by omega)).trans hs.1, hle⟩
          exact baseLF_eq_base F κ Pr T' f hB' hFbase s hs0.1 (hreadψ s hs0) (hreadΩ s hs0)
        · exact (hHF n (hm.trans k.le_succ)).2 hm s ⟨(hFtIn _ (by omega)).trans_le hs.1, hle⟩
      refine ⟨?_, ?_, ?_⟩ <;> simp only [th'', om'', u'', ite_eq_left hle, h1, h2, h3]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have hs0 : s ∈ Icc 0 (t₀ + δ') := ⟨ht00.le.trans hlt.le, hs.2⟩
      rw [(fieldOf_succ F κ Pr f 0 (Nat.succ_pos _)).2.1]
      refine ⟨?_, ?_, ?_⟩ <;> funext x <;>
        simp only [th'', om'', u'', bTh, bU, ite_eq_right (not_le.2 hlt), ↓reduceIte,
          baseLF, ψOf, Om0Of, hψf s hs0, hΩf s hs0, hFbase]
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp only [th'', om'', u'', ite_eq_right (not_le.2 hlt), ite_eq_right hpos.ne']
  set X'' : ℕ → ℝ → R2 → ℝ := fun m t x ↦ if t ≤ t₀ then T'.X m t x else
    if hm : m - 1 < k + 1 then Analysis.Poly.eval (XtOf F f ⟨m - 1, hm⟩ t) x else T'.X m t x
  set Yf : ℕ → ℝ → (R2 →L[ℝ] R2) := fun m t ↦
    if hm : m - 1 < k + 1 then YOf F f ⟨m - 1, hm⟩ (max t (T.tIn m)) else 1
  set YRf : ℕ → ℝ → (R2 →L[ℝ] R2) := fun m t ↦
    if hm : m - 1 < k + 1 then YROf F f ⟨m - 1, hm⟩ (max t (T.tIn m)) else 1
  set Phi'' : ℕ → ℝ → ℝ → (R2 →L[ℝ] R2) := fun m t s ↦
    if t ≤ t₀ ∧ s ≤ t₀ then T'.Phi m t s else (Yf m t).comp (Ring.inverse (Yf m s))
  set Rhat'' : ℕ → ℝ → ℝ → (R2 →L[ℝ] R2) := fun m t s ↦
    if t ≤ t₀ ∧ s ≤ t₀ then T'.Rhat m t s else (YRf m t).comp (Ring.inverse (YRf m s))
  let T₁ : Tower.TowerData κ Pr :=
    { base := T'.base, P := T'.P, t := T'.t, manStart := Function.update T'.manStart (k + 1) ms,
      ψ := ψ'', Dsel := T'.Dsel, θL := th'', omL := om'', uL := u'', X := X'', Phi := Phi'',
      Rhat := Rhat'' }
  have hXi : ∀ (i : Fin (k + 1)) (t : ℝ), ¬ t ≤ t₀ → ∀ x,
      X'' (i.val + 1) t x = Analysis.Poly.eval (XtOf F f i t) x := fun i t ht x ↦
    (ite_eq_right ht).trans (dite_eq_left (by simp [i.isLt]))
  have hYfi : ∀ (i : Fin (k + 1)) t, Yf (i.val + 1) t = YOf F f i (max t (T.tIn (i.val + 1))) ∧
      YRf (i.val + 1) t = YROf F f i (max t (T.tIn (i.val + 1))) := fun i t ↦
    ⟨dite_eq_left (by simp [i.isLt]), dite_eq_left (by simp [i.isLt])⟩
  have hYge : ∀ (i : Fin (k + 1)) t, T.tIn (i.val + 1) ≤ t →
      Yf (i.val + 1) t = YOf F f i t ∧ YRf (i.val + 1) t = YROf F f i t := fun i t ht ↦ by
    rw [(hYfi i t).1, (hYfi i t).2, max_eq_left ht]; exact ⟨rfl, rfl⟩
  have hYT : ∀ (i : Fin (k + 1)), ∀ t ∈ Icc (T.tIn (i.val + 1)) t₀,
      Yf (i.val + 1) t = T'.Phi (i.val + 1) t (T.tIn (i.val + 1)) ∧
        YRf (i.val + 1) t = T'.Rhat (i.val + 1) t (T.tIn (i.val + 1)) := fun i t ht ↦ by
    have h := hread i t ⟨(hT0 _ (by omega)).trans ht.1, ht.2⟩
    rw [max_eq_left ht.1] at h
    rw [(hYge i t ht.1).1, (hYge i t ht.1).2]
    exact ⟨congrArg (·.2.1) h, congrArg (·.2.2) h⟩
  have hbg1 : ∀ n, n + 1 ≤ k + 1 → ∀ s ∈ Icc (T.tIn (n + 1)) (t₀ + δ'),
      (bg0 F κ Pr f (n + 1)).Th s = T₁.Thlt (n + 1) s ∧
      (fun x ↦ (bg0 F κ Pr f (n + 1)).U s x + deriv ψ'' s • perpGrad Pr.H x) = T₁.Ult (n + 1) s ∧
      (fun x ↦ (bg0 F κ Pr f (n + 1)).Om s x + deriv ψ'' s * lap Pr.H x) = T₁.Omlt (n + 1) s := by
    intro n hn s hs
    obtain ⟨-, -, hTh, hU, hOm⟩ := fieldOf_succ F κ Pr f n hn
    have hΦn : ∀ i ∈ Finset.range (n + 1), th'' i s = (fieldOf F κ Pr f i).th s ∧
        om'' i s = (fieldOf F κ Pr f i).om s ∧ u'' i s = (fieldOf F κ Pr f i).u s := fun i hi ↦ by
      have hi := Finset.mem_range.1 hi
      exact hΦ i (by omega) s ⟨(hTmono i (n + 1) hi.le hn).trans hs.1, hs.2⟩
    refine ⟨?_, ?_, ?_⟩ <;> funext x
    · rw [hTh s x]; exact Finset.sum_congr rfl fun i hi ↦ (congrFun (hΦn i hi).1 x).symm
    · rw [hU s x, add_comm]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ (congrFun (hΦn i hi).2.2 x).symm)
    · rw [hOm s x, add_comm]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ (congrFun (hΦn i hi).2.1 x).symm)
  have hbgold : ∀ m, ∀ s ≤ t₀, T₁.Thlt m s = T'.Thlt m s ∧ T₁.Ult m s = T'.Ult m s ∧
      T₁.Omlt m s = T'.Omlt m s := fun m s hs ↦
    ⟨funext fun x ↦ Finset.sum_congr rfl fun i _ ↦ ite_eq_left hs,
      funext fun x ↦ congrArg₂ (· + ·) (congrArg (· • perpGrad Pr.H x) (hψdle s hs))
        (Finset.sum_congr rfl fun i _ ↦ ite_eq_left hs),
      funext fun x ↦ congrArg₂ (· + ·) (congrArg (· * lap Pr.H x) (hψdle s hs))
        (Finset.sum_congr rfl fun i _ ↦ ite_eq_left hs)⟩
  have hfr1 : ∀ m, m ≤ k + 1 → T₁.frameAt m = T'.frameAt m := fun m hm ↦ by
    have hX : T₁.X (m - 1) (T₁.tIn m) = T'.X (m - 1) (T'.tIn m) :=
      funext fun x ↦ ite_eq_left ((htIn' m hm).trans_le (hTle0 m hm))
    simp only [Tower.TowerData.frameAt, sub_self, hX]
  have hMall : ∀ i : Fin (k + 1), (T'.P (i.val + 1)).M = (F.P (i.val + 1)).M := by
    intro i
    by_cases hi : i.val + 1 ≤ k
    · rw [hFP' _ hi]
    · have hb : 0 < βnext ∧ βnext ≤ 1 / 80 := hβ' ▸ ⟨(T'.P (k + 1)).β_pos, (T'.P (k + 1)).β_le⟩
      have hpb : (F.P (i.val + 1)).β = (T'.P (i.val + 1)).β := by
        rw [show F.P (i.val + 1) = pNorm βnext from ite_eq_right hi, show i.val = k by omega]
        unfold pNorm; rw [dite_eq_left hb, hβ']
      unfold LayerParams.M; rw [hpb]
  have hunitAll : ∀ (i : Fin (k + 1)), ∀ t ∈ Icc (T.tIn (i.val + 1)) (t₀ + δ'),
      IsUnit (Yf (i.val + 1) t) ∧ IsUnit (YRf (i.val + 1) t) := fun i t ht ↦ by
    rw [(hYge i t ht.1).1, (hYge i t ht.1).2]
    obtain ⟨-, h1, -, -, h2, -⟩ := (hmemf t ⟨(hT0 _ (by omega)).trans ht.1, ht.2⟩).2.2 i
    exact ⟨h1, h2⟩
  have hlayer : ∀ i : Fin (k + 1),
      ∃ R : RecipeKin κ (F.P (i.val + 1)).M (T₁.bg (i.val + 1) (t₀ + δ')),
        (∀ t ∈ Icc (T.tIn (i.val + 1)) (t₀ + δ'), ∀ x, R.X t x = X'' (i.val + 1) t x) ∧
        (∀ t s, R.Phi t s = (Yf (i.val + 1) t).comp (Ring.inverse (Yf (i.val + 1) s))) ∧
        (∀ t s, R.Rhat t s = (YRf (i.val + 1) t).comp (Ring.inverse (YRf (i.val + 1) s))) ∧
        KinAgree (T.tIn (i.val + 1)) (kinOf F f i) R.kd (t₀ + δ') := by
    intro i
    have hm : i.val + 1 ≤ k + 1 := by omega
    have htInm : T'.tIn (i.val + 1) = T.tIn (i.val + 1) := htIn' _ hm
    have hle0 := hTle0 _ hm
    obtain ⟨R', hK', -⟩ := hkin' (i.val + 1) (by omega) hm
    obtain ⟨R₁, hR₁X, hR₁Phi, hR₁Rhat⟩ :=
      local_step_repack_core_aux_kinM T' (i.val + 1) t₀ _ (hMall i) R' hK'
    rw [htInm] at hR₁X hR₁Phi hR₁Rhat
    have hI : T.tIn (i.val + 1) ∈ Icc (T.tIn (i.val + 1)) t₀ := ⟨le_rfl, hle0⟩
    have hold : ∀ t ∈ Icc (T.tIn (i.val + 1)) t₀, XtOf F f i t = R₁.Xt t ∧
        Yf (i.val + 1) t = R₁.Phi t (T.tIn (i.val + 1)) ∧
        YRf (i.val + 1) t = R₁.Rhat t (T.tIn (i.val + 1)) := fun t ht ↦ by
      have h := hread i t ⟨(hT0 _ hm).trans ht.1, ht.2⟩
      rw [max_eq_left ht.1] at h
      rw [hR₁Phi _ hI t ht, hR₁Rhat _ hI t ht, (hYge i t ht.1).1, (hYge i t ht.1).2]
      refine ⟨?_, congrArg (·.2.1) h, congrArg (·.2.2) h⟩
      rw [show XtOf F f i t = _ from congrArg Prod.fst h,
        show T'.X (i.val + 1) t = Analysis.Poly.eval (R₁.Xt t) from
          funext fun x ↦ (hR₁X t ht x).symm, Analysis.D3_1_jet_eval]
    have hcomp := fun t (ht : t ∈ Icc t₀ (t₀ + δ')) ↦
      (local_step_repack_core_aux_comp F f _ _ t (hode t ht)).2.2 i
    obtain ⟨R, hRXt, hRPhi, hRRhat⟩ := local_step_repack_core_aux_layer κ (F.P (i.val + 1))
      (T'.bg (i.val + 1) t₀) (T₁.bg (i.val + 1) (t₀ + δ')) (bg0 F κ Pr f (i.val + 1)) R₁ t₀
      (t₀ + δ') (htInm.trans_le hle0) hτ.le rfl rfl rfl (hfr1 _ hm) rfl (Yf (i.val + 1))
      (YRf (i.val + 1)) (XtOf F f i) (Ufull F κ Pr φ f (i.val + 1))
      (fun t ht ↦ (hold t ⟨htInm ▸ ht.1, ht.2⟩).2.1.trans (congrArg (R₁.Phi t) htInm.symm))
      (fun t ht ↦ (hold t ⟨htInm ▸ ht.1, ht.2⟩).2.2.trans (congrArg (R₁.Rhat t) htInm.symm))
      (hold t₀ ⟨hle0, le_rfl⟩).1 (fun t ht ↦ (hcomp t ht).1)
      (fun t ht ↦ by
        rw [(hYge i t (hle0.trans ht.1)).1]
        exact (hcomp t ht).2.1.congr (fun s hs ↦ (hYge i s (hle0.trans hs.1)).1)
          (hYge i t (hle0.trans ht.1)).1)
      (fun t ht ↦ by
        rw [(hYge i t (hle0.trans ht.1)).2]
        exact (hcomp t ht).2.2.congr (fun s hs ↦ (hYge i s (hle0.trans hs.1)).2)
          (hYge i t (hle0.trans ht.1)).2)
      (fun t ht ↦ by
        change T₁.Ult _ (min t (t₀ + δ')) = T'.Ult _ (min t t₀)
        rw [min_eq_left (ht.2.trans hτ.le), min_eq_left ht.2]; exact (hbgold _ t ht.2).2.1)
      (fun t ht ↦ by
        change T₁.Ult _ (min t (t₀ + δ')) = _
        rw [min_eq_left ht.2, ← (hbg1 i.val hm t ⟨hle0.trans ht.1, ht.2⟩).2.1,
          (hψrate t ht).deriv]
        funext x; exact add_comm _ _)
      (fun t ht ↦ by
        change T₁.Thlt _ (min t (t₀ + δ')) = T'.Thlt _ (min t t₀)
        rw [min_eq_left (ht.2.trans hτ.le), min_eq_left ht.2]; exact (hbgold _ t ht.2).1)
      (fun t ht ↦ by
        change T₁.Thlt _ (min t (t₀ + δ')) = _
        rw [min_eq_left ht.2]; exact (hbg1 i.val hm t ⟨hle0.trans ht.1, ht.2⟩).1.symm)
      (by
        change (bg0 F κ Pr f (i.val + 1)).Th (F.tIn (i.val + 1)) =
          T₁.Thlt (i.val + 1) (min (T'.tIn (i.val + 1)) (t₀ + δ'))
        rw [hFtIn _ hm, htInm, min_eq_left (hle0.trans hτ.le)]
        exact (hbg1 i.val hm _ ⟨le_rfl, hle0.trans hτ.le⟩).1)
      (fun t ht ↦ hunitAll i t ⟨htInm ▸ ht.1, ht.2⟩)
    refine ⟨R, fun t ht x ↦ ?_, hRPhi, hRRhat, fun s hs ↦ ?_, fun s hs s' hs' ↦ ?_⟩
    · change Analysis.Poly.eval (R.Xt t) x = _
      by_cases hle : t ≤ t₀
      · simp only [hRXt, ite_eq_left hle]
        exact (hR₁X t ⟨ht.1, hle⟩ x).trans (ite_eq_left hle).symm
      · simp only [hRXt, ite_eq_right hle]; exact (hXi i t hle x).symm
    · change XtOf F f i s = R.Xt s
      by_cases hle : s ≤ t₀
      · simp only [hRXt, ite_eq_left hle]; exact (hold s ⟨hs.1, hle⟩).1
      · simp only [hRXt, ite_eq_right hle]
    · change (YOf F f i s).comp (Ring.inverse (YOf F f i s')) = R.Phi s s' ∧
        (YROf F f i s).comp (Ring.inverse (YROf F f i s')) = R.Rhat s s'
      rw [hRPhi, hRRhat, (hYge i s hs.1).1, (hYge i s' hs'.1).1, (hYge i s hs.1).2,
        (hYge i s' hs'.1).2]
      exact ⟨rfl, rfl⟩
  have hFk1 : (F.P (k + 1)).M = p'.M := by
    rw [← hMall ⟨k, lt_add_one k⟩]; unfold LayerParams.M; rw [hp']
  obtain ⟨Rk, hRkX, hRkPhi, hRkRhat, -⟩ := hlayer ⟨k, lt_add_one k⟩
  obtain ⟨Rk', hRk'X, hRk'Phi, hRk'Rhat⟩ := local_step_repack_core_aux_castM hFk1 Rk
  let T'' : Tower.TowerData κ Pr :=
    { base := T'.base, P := Function.update T'.P (k + 1) p', t := T'.t,
      manStart := Function.update T'.manStart (k + 1) ms, ψ := ψ'', Dsel := T'.Dsel,
      θL :=
        fun m ↦ if m = k + 1 then (fun t x ↦ Layer.thetaLayer Pr p' Rk' (T'.N k) t x) else th'' m,
      omL :=
        fun m ↦ if m = k + 1 then (fun t x ↦ Layer.omegaLayer Pr p' Rk' (T'.N k) t x) else om'' m,
      uL := fun m ↦ if m = k + 1 then (fun t x ↦ Layer.uLayer Pr p' Rk' (T'.N k) t x) else u'' m,
      X := X'', Phi := Phi'', Rhat := Rhat'' }
  have hP1 : T''.P (k + 1) = p' := Function.update_self _ _ _
  have hPm : ∀ m, m ≠ k + 1 → T''.P m = T'.P m := fun m hm ↦ Function.update_of_ne hm _ _
  have hmsk : T''.manStart (k + 1) = ms := Function.update_self _ _ _
  have hmsm : ∀ m, m ≠ k + 1 → T''.manStart m = T'.manStart m :=
    fun m hm ↦ Function.update_of_ne hm _ _
  have hLm : ∀ m, m ≠ k + 1 → T''.θL m = th'' m ∧ T''.omL m = om'' m ∧ T''.uL m = u'' m :=
    fun m hm ↦ ⟨ite_eq_right hm, ite_eq_right hm, ite_eq_right hm⟩
  have hN'' : ∀ m, m ≤ k → T''.N m = T'.N m := fun m hm ↦ by
    unfold Tower.TowerData.N; rw [hPm m (by omega)]
  have hbg'' : ∀ m, m ≤ k + 1 → ∀ τ', T''.bg m τ' = T₁.bg m τ' := by
    intro m hm τ'
    have hL : ∀ i ∈ Finset.range m, T''.θL i = th'' i ∧ T''.omL i = om'' i ∧ T''.uL i = u'' i :=
      fun i hi ↦ hLm i (by have := Finset.mem_range.1 hi; omega)
    have hU : T''.Ult m = T₁.Ult m := funext₂ fun t x ↦ congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun i hi ↦ congr_fun₂ (hL i hi).2.2 t x)
    have hTh : T''.Thlt m = T₁.Thlt m := funext₂ fun t x ↦
      Finset.sum_congr rfl fun i hi ↦ congr_fun₂ (hL i hi).1 t x
    have hOm : T''.Omlt m = T₁.Omlt m := funext₂ fun t x ↦ congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun i hi ↦ congr_fun₂ (hL i hi).2.1 t x)
    simp only [Tower.TowerData.bg, hU, hTh, hOm]
    rfl
  have hone : ∀ m, 1 ≤ m → m ≤ k + 1 →
      T'.Phi m (T.tIn m) (T.tIn m) = 1 ∧ T'.Rhat m (T.tIn m) (T.tIn m) = 1 := fun m hm1 hm ↦ by
    have hI : T'.tIn m ∈ Icc (T'.tIn m) t₀ := ⟨le_rfl, (htIn' m hm).trans_le (hTle0 m hm)⟩
    obtain ⟨hu, hc, hu', hc'⟩ := (hkc' m hm1 hm).2.2 _ hI _ hI
    rw [htIn' m hm] at hu hc hu' hc'
    rw [hc, hc', ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      Ring.mul_inverse_cancel _ hu, Ring.mul_inverse_cancel _ hu']
    exact ⟨rfl, rfl⟩
  have hPhiYY : ∀ (i : Fin (k + 1)), ∀ t ∈ Icc (T.tIn (i.val + 1)) (t₀ + δ'),
      ∀ s ∈ Icc (T.tIn (i.val + 1)) (t₀ + δ'),
      Phi'' (i.val + 1) t s = (Yf (i.val + 1) t).comp (Ring.inverse (Yf (i.val + 1) s)) ∧
      Rhat'' (i.val + 1) t s = (YRf (i.val + 1) t).comp (Ring.inverse (YRf (i.val + 1) s)) := by
    intro i t ht s hs
    have hm : i.val + 1 ≤ k + 1 := by omega
    by_cases hc : t ≤ t₀ ∧ s ≤ t₀
    · obtain ⟨-, hP, -, hR⟩ := (hkc' (i.val + 1) (by omega) hm).2.2 s
        ⟨(htIn' _ hm).trans_le hs.1, hc.2⟩ t ⟨(htIn' _ hm).trans_le ht.1, hc.1⟩
      rw [htIn' _ hm] at hP hR
      rw [show Phi'' (i.val + 1) t s = _ from ite_eq_left hc, show Rhat'' (i.val + 1) t s = _ from
        ite_eq_left hc, (hYT i t ⟨ht.1, hc.1⟩).1, (hYT i s ⟨hs.1, hc.2⟩).1,
        (hYT i t ⟨ht.1, hc.1⟩).2, (hYT i s ⟨hs.1, hc.2⟩).2]
      exact ⟨hP, hR⟩
    · exact ⟨ite_eq_right hc, ite_eq_right hc⟩
  have hhist : ∀ s ∈ Icc 0 (t₀ + δ'), historyOf T T'' k βnext Γ.box.Tera s = f s := by
    intro s hs
    refine Prod.ext (hψf s hs) (Prod.ext (hΩf s hs).symm (funext fun i ↦ ?_))
    have hk0 : T.tIn (i.val + 1) ≤ t₀ := hTle0 _ i.isLt
    rcases le_or_gt s t₀ with hle | hlt
    · have hmax : max s (T.tIn (i.val + 1)) ≤ t₀ := max_le hle hk0
      rw [hist s ⟨hs.1, hle⟩]
      simp only [historyOf]
      exact Prod.ext (congrArg (Analysis.jet _) (funext fun x ↦ ite_eq_left hmax))
        (Prod.ext (ite_eq_left ⟨hmax, hk0⟩) (ite_eq_left ⟨hmax, hk0⟩))
    have hs' : s ∈ Icc (T.tIn (i.val + 1)) (t₀ + δ') := ⟨hk0.trans hlt.le, hs.2⟩
    have hI : T.tIn (i.val + 1) ∈ Icc (T.tIn (i.val + 1)) (t₀ + δ') := ⟨le_rfl, hk0.trans hτ.le⟩
    have hone' := hone (i.val + 1) i.val.succ_pos i.isLt
    have hYT' := hYT i _ ⟨le_rfl, hk0⟩
    simp only [historyOf, max_eq_left hs'.1]
    refine Prod.ext ((congrArg (Analysis.jet _) (funext (hXi i s (not_le.2 hlt)))).trans
      (Analysis.D3_1_jet_eval _ _)) (Prod.ext ?_ ?_)
    · change Phi'' (i.val + 1) s (T.tIn (i.val + 1)) = YOf F f i s
      rw [(hPhiYY i s hs' _ hI).1, (hYge i s hs'.1).1, hYT'.1, hone'.1, Ring.inverse_one]; rfl
    · change Rhat'' (i.val + 1) s (T.tIn (i.val + 1)) = YROf F f i s
      rw [(hPhiYY i s hs' _ hI).2, (hYge i s hs'.1).2, hYT'.2, hone'.2, Ring.inverse_one]; rfl
  have hgeom : ∀ t ∈ Icc (T.t k) (t₀ + δ'),
      T''.xiN (k + 1) t = childXi F (f t) ∧ T''.xiN k t = parentXi F (f t) ∧
      (1 ≤ k → T''.growth k t = growthOf F (f t)) ∧
      T''.childC k t = T''.psi0 (k + 1) * Cof F 1 (f t) := by
    intro t ht
    have htk : T.tIn k ≤ t := (hTle k (by omega)).trans ht.1
    have ht0 : t ∈ Icc 0 (t₀ + δ') := ⟨htk0'.trans ht.1, ht.2⟩
    obtain ⟨h1, h2, -, h4⟩ := historyOf_reads T T'' k βnext Γ.box.Tera t ht.1 htk
    rw [hhist t ht0] at h1 h2 h4
    refine ⟨h1.symm, h2.symm, fun hk ↦ ?_, by rw [← h4]; unfold Cof; ring⟩
    rw [← hhist t ht0, growthOf,
      dite_eq_right (show ¬ F.k = 0 from Nat.one_le_iff_ne_zero.1 hk)]
    change T''.Rhat k t (T'.tIn k) (e 0) 0 =
      T''.Rhat (k - 1 + 1) (max t (T.tIn (k - 1 + 1))) (T.tIn (k - 1 + 1)) (e 0) 0
    rw [Nat.sub_add_cancel hk, max_eq_left htk, htIn' k (by omega)]
  have hStrueOld : ∀ t ∈ Icc (T.t k) t₀, T''.Strue k t = T'.Strue k t := by
    intro t ht
    have h1 : T''.xiN k t = T'.xiN k t := by
      simp only [Tower.TowerData.xiN, show T''.ψ t = T'.ψ t from hψle t ht.2,
        show T''.X k t = T'.X k t from funext fun x ↦ ite_eq_left ht.2]
    have h2 : (T''.bg k t).D t = (T'.bg k t).D t := by
      rw [hbg'' k (by omega) t]
      simp only [Background.D, Tower.TowerData.bg, min_self]
      rw [(hbgold k t ht.2).2.1]
    unfold Tower.TowerData.Strue Tower.TowerData.Dlt
    rw [h1, h2, show deriv T''.ψ t = deriv T'.ψ t from hψdle t ht.2]
  have hends'' : DifferentiableAt ℝ T''.ψ (t₀ + δ') ∧ DifferentiableAt ℝ T''.ψ (T.t k) ∧
      deriv T''.ψ (T.t k) = -(T''.Strue k (T.t k)) := by
    refine ⟨(hψrate _ ⟨hτ.le, le_rfl⟩).differentiableAt, ?_, ?_⟩
    · rcases ht₀.eq_or_lt with heq | hlt
      · rw [heq]; exact (hψrate _ ⟨le_rfl, hτ.le⟩).differentiableAt
      · exact (hends'.1.hasDerivAt.congr_of_eventuallyEq
          ((eventually_lt_nhds hlt).mono fun s hs ↦ hψle s hs.le)).differentiableAt
    · change deriv ψ'' (T.t k) = _
      rw [hψdle _ ht₀, hends'.2.2, hStrueOld _ ⟨le_rfl, ht₀⟩]
  have hUsm : ∀ n, n + 1 ≤ k + 1 → ∀ s ∈ Icc t₀ (t₀ + δ'),
      ContDiff ℝ ∞ ((bg0 F κ Pr f (n + 1)).U s) := fun n hn s hs ↦
    contDiff_euclidean.2 (hsmf ⟨n, hn⟩ s
      ⟨(hFtIn (n + 1) hn).trans_le ((hTle0 _ hn).trans hs.1), hs.2⟩).2.1
  have hdiffu : ∀ i, i < k + 1 → ∀ s ∈ Icc t₀ (t₀ + δ'),
      ContDiff ℝ ∞ ((fieldOf F κ Pr f i).u s) := by
    intro i hi s hs
    have hUi1 := (fieldOf_succ F κ Pr f i hi).2.2.2.1
    rcases i with _ | j
    · have : (fieldOf F κ Pr f 0).u s = (bg0 F κ Pr f 1).U s := by
        funext x; rw [hUi1 s x, Finset.sum_range_one]
      rw [this]; exact hUsm 0 (by omega) s hs
    · have hUj := (fieldOf_succ F κ Pr f j (Nat.lt_of_succ_lt hi)).2.2.2.1
      have : (fieldOf F κ Pr f (j + 1)).u s =
          fun x ↦ (bg0 F κ Pr f (j + 1 + 1)).U s x - (bg0 F κ Pr f (j + 1)).U s x := by
        funext x
        rw [hUi1 s x, hUj s x, Finset.sum_range_succ]
        exact (add_sub_cancel_left _ _).symm
      rw [this]; exact (hUsm (j + 1) (by omega) s hs).sub (hUsm j (by omega) s hs)
  have hStrueNew : ∀ t ∈ Icc t₀ (t₀ + δ'),
      T''.Strue k t = -(lawW F t (f t) (siteGrads F κ Pr f t)) := by
    intro t ht
    have hn : T''.xiN k t = parentXi F (f t) := (hgeom t ⟨ht₀.trans ht.1, ht.2⟩).2.1
    have hD : ∀ v, (T''.bg k t).D t v = deriv ψ'' t • perp v +
        ∑ i ∈ Finset.range k, fderiv ℝ ((fieldOf F κ Pr f i).u t) 0 v := by
      intro v
      rw [hbg'' k (by omega) t]
      simp only [Background.D, Tower.TowerData.bg, min_self]
      have hUeq : T₁.Ult k t = fun x ↦ deriv ψ'' t • perpGrad Pr.H x +
          ∑ i ∈ Finset.range k, (fieldOf F κ Pr f i).u t x :=
        funext fun x ↦ congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ by
          have hi' := Finset.mem_range.1 hi
          exact congrFun (hΦ i hi'.le t ⟨(hTle0 i (by omega)).trans ht.1, ht.2⟩).2.2 x)
      rw [hUeq]
      exact local_step_repack_core_aux_fderivU Pr (deriv ψ'' t) k
        (fun i ↦ (fieldOf F κ Pr f i).u t) (fun i hi ↦ ((hdiffu i (by
          have := Finset.mem_range.1 hi; omega) t ht).differentiable (by simp)).differentiableAt) v
    have hsum := local_step_repack_core_aux_sumOlder F (siteGrads F κ Pr f t)
      (fun i ↦ fderiv ℝ ((fieldOf F κ Pr f i).u t) 0) (fun j _ ↦ rfl)
    unfold Tower.TowerData.Strue Tower.TowerData.Dlt
    rw [hn, hD, show deriv T''.ψ t = deriv ψ'' t from rfl, add_sub_cancel_left]
    change _ = -(inner ℝ (parentXi F (f t)) ((sumOlder F (siteGrads F κ Pr f t))
      (perp (parentXi F (f t)))) / ‖parentXi F (f t)‖ ^ 2)
    rw [hsum, sum_apply, neg_div]
    rfl
  have hYc : ∀ (i : Fin (k + 1)),
      ContinuousOn (Yf (i.val + 1)) (Icc (T.tIn (i.val + 1)) (t₀ + δ')) ∧
      ContinuousOn (YRf (i.val + 1)) (Icc (T.tIn (i.val + 1)) (t₀ + δ')) := by
    intro i
    have hm : i.val + 1 ≤ k + 1 := by omega
    have hmax : ContinuousOn (fun t ↦ f (max t (T.tIn (i.val + 1))))
        (Icc (T.tIn (i.val + 1)) (t₀ + δ')) :=
      hadm.cont.comp (continuous_id.max continuous_const).continuousOn fun t ht ↦
        ⟨(hT0 _ hm).trans (le_max_right _ _), max_le ht.2 ((hTle0 _ hm).trans hτ.le)⟩
    have hproj : Continuous (fun z : E F ↦ z.2.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_snd)
    exact ⟨((continuous_fst.comp (continuous_snd.comp hproj)).comp_continuousOn hmax).congr
        fun t _ ↦ (hYfi i t).1,
      ((continuous_snd.comp (continuous_snd.comp hproj)).comp_continuousOn hmax).congr
        fun t _ ↦ (hYfi i t).2⟩
  refine ⟨T'', hP1, fun m hm ↦ hPm m (by omega), rfl, rfl, hmsk, fun m hm ↦ hmsm m (by omega), rfl,
    ?_, ?_, ?_, hhist, hψle, hψf, hψC'', hψrate, hψdle t₀ le_rfl, hends'', hgeom, hStrueOld,
    hStrueNew, ?_, ?_⟩
  · refine ⟨hagr.base, fun m hm ↦ ⟨(hPm m (by omega)).trans (hagr.params m hm).1,
      (hagr.params m hm).2⟩, fun m hm ↦ ⟨ht' m hm, (hmsm m (by omega)).trans (hagr.times m hm).2⟩,
      fun t' ht' ↦ (hψle t' (ht'.trans ht₀)).trans (hagr.control t' ht'),
      (hψdle _ ht₀).trans hagr.control_deriv, fun m hm t' ht' ↦ ?_, fun m hm s hs t' ht' ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hagr.fields m hm t' ht'
      obtain ⟨e1, e2, e3⟩ := hLm m (by omega)
      have hle := ht'.trans ht₀
      exact ⟨(congrFun e1 t').trans ((funext fun x ↦ ite_eq_left hle).trans h1),
        (congrFun e2 t').trans ((funext fun x ↦ ite_eq_left hle).trans h2),
        (congrFun e3 t').trans ((funext fun x ↦ ite_eq_left hle).trans h3),
        (funext fun x ↦ ite_eq_left hle).trans h4⟩
    · obtain ⟨h1, h2⟩ := hagr.kin m hm s hs t' ht'
      exact ⟨(ite_eq_left ⟨ht'.trans ht₀, hs.trans ht₀⟩).trans h1,
        (ite_eq_left ⟨ht'.trans ht₀, hs.trans ht₀⟩).trans h2⟩
  · have hψnear : ψ'' =ᶠ[𝓝[Icc 0 (T'.t 1)] 0] T'.ψ :=
      ((eventually_lt_nhds ht00).mono fun s hs ↦ hψle s hs.le).filter_mono nhdsWithin_le_nhds
    have hP1' : T''.P 1 = T'.P 1 := by
      by_cases hk0 : k = 0
      · subst hk0; rw [hP1]; exact hp'0 rfl
      · exact hPm 1 (by omega)
    have hms1eq : T''.manStart 1 = T'.manStart 1 := by
      by_cases hk0 : k = 0
      · subst hk0; rw [hmsk]; exact hmsA (Or.inr hms1)
      · exact hmsm 1 (by omega)
    exact
      { t_zero := hB'.t_zero
        rest := ⟨(hψle 0 ht00.le).trans hB'.rest.1,
          (hψnear.derivWithin_eq (hψle 0 ht00.le)).trans hB'.rest.2⟩
        free_window := fun t' ht' ↦
          (hψle t' (ht'.2.trans (hB'.manStart1 ▸ hms1))).trans (hB'.free_window t' ht')
        normalisation := hB'.normalisation
        N0_ge := hB'.N0_ge
        theta0 := fun t' ht' x ↦ by
          rw [(hLm 0 (by omega)).1]
          change th'' 0 t' x = bTh t' x
          rcases le_or_gt t' t₀ with hle | hlt
          · rw [show th'' 0 t' x = T'.θL 0 t' x from ite_eq_left hle, hB'.theta0 t' ht' x]
            simp only [bTh, hψle t' hle]
            rfl
          · exact (ite_eq_right (not_le.2 hlt)).trans (ite_eq_left rfl)
        u0 := fun t' ht' x ↦ by
          rw [(hLm 0 (by omega)).2.2]
          rcases le_or_gt t' t₀ with hle | hlt
          · rw [show u'' 0 t' x = T'.uL 0 t' x from ite_eq_left hle, hB'.u0 t' ht' x]
            congr 1; funext y
            simp only [Tower.TowerData.basePsi, Tower.TowerData.xi, Tower.TowerData.N,
              Tower.TowerData.xiN, ↓reduceIte, show T''.base = T'.base from rfl,
              show T''.Om0 t' = T'.Om0 t' from hOm0le t' ⟨ht', hle⟩,
              show T''.ψ t' = T'.ψ t' from hψle t' hle]
          · exact (ite_eq_right (not_le.2 hlt)).trans (ite_eq_left rfl)
        om0 := fun t' ht' x ↦ by
          rw [(hLm 0 (by omega)).2.1, (hLm 0 (by omega)).2.2]
          rcases le_or_gt t' t₀ with hle | hlt
          · rw [show u'' 0 t' = T'.uL 0 t' from funext fun y ↦ ite_eq_left hle]
            exact (ite_eq_left hle).trans (hB'.om0 t' ht' x)
          · rw [show u'' 0 t' = bU t' from
              funext fun y ↦ (ite_eq_right (not_le.2 hlt)).trans (ite_eq_left rfl)]
            exact (ite_eq_right (not_le.2 hlt)).trans (ite_eq_left rfl)
        beta1 := hP1' ▸ hB'.beta1
        steer1 := hP1' ▸ hB'.steer1
        units1 := hP1' ▸ hB'.units1
        manStart1 := hms1eq ▸ hB'.manStart1
        free_growth := fun t' ht' ↦ by
          rw [hms1eq] at ht'
          have heq : T''.Rhat 1 t' (T''.tIn 1) = T'.Rhat 1 t' (T'.tIn 1) := ite_eq_left
            ⟨ht'.2.trans hms1, (htIn' 1 (by omega)).trans_le (hTle0 1 (by omega))⟩
          simpa only [Tower.TowerData.growth, Tower.TowerData.whatD, heq] using
            hB'.free_growth t' ht' }
  · refine ⟨hψle, fun m hm t' ht' x ↦ ?_, fun m _ _ t' ht' ↦
        ⟨fun x ↦ ite_eq_left ht'.2, fun s hs ↦
      ⟨ite_eq_left ⟨ht'.2, hs.2⟩, ite_eq_left ⟨ht'.2, hs.2⟩⟩⟩,
      fun h ↦ hmsk.trans (hmsA (h.imp_left fun h ↦ hmsk ▸ h))⟩
    obtain ⟨e1, e2, e3⟩ := hLm m (by omega)
    rw [e1, e2, e3]
    exact ⟨ite_eq_left ht'.2, ite_eq_left ht'.2, ite_eq_left ht'.2⟩
  · intro m hm1 hm
    obtain ⟨i, rfl⟩ : ∃ i : Fin (k + 1), m = i.val + 1 :=
      ⟨⟨m - 1, by omega⟩, (Nat.sub_add_cancel hm1).symm⟩
    rw [show T''.tIn (i.val + 1) = T.tIn (i.val + 1) from htIn' _ hm,
      show T''.Phi = Phi'' from rfl, show T''.Rhat = Rhat'' from rfl]
    have hI : T.tIn (i.val + 1) ∈ Icc (T.tIn (i.val + 1)) (t₀ + δ') :=
      ⟨le_rfl, (hTle0 _ hm).trans hτ.le⟩
    refine ⟨(oneTime_propagator_continuousOn (Yf (i.val + 1)) _ _ (hYc i).1
        (fun t ht ↦ (hunitAll i t ht).1)).congr fun q hq ↦ (hPhiYY i q.1 hq.1 q.2 hq.2).1,
      (oneTime_propagator_continuousOn (YRf (i.val + 1)) _ _ (hYc i).2
        (fun t ht ↦ (hunitAll i t ht).2)).congr fun q hq ↦ (hPhiYY i q.1 hq.1 q.2 hq.2).2,
      fun s hs t' ht' ↦ ?_⟩
    rw [(hPhiYY i s hs _ hI).1, (hPhiYY i t' ht' s hs).1, (hPhiYY i t' ht' _ hI).1,
      (hPhiYY i s hs _ hI).2, (hPhiYY i t' ht' s hs).2, (hPhiYY i t' ht' _ hI).2]
    exact ⟨(local_step_repack_core_aux_units _ _ (hunitAll i s hs).1 (hunitAll i _ hI).1).1,
      (local_step_repack_core_aux_cocy _ _ _ (hunitAll i _ hI).1 (hunitAll i s hs).1).symm,
      (local_step_repack_core_aux_units _ _ (hunitAll i s hs).2 (hunitAll i _ hI).2).1,
      (local_step_repack_core_aux_cocy _ _ _ (hunitAll i _ hI).2 (hunitAll i s hs).2).symm⟩
  · intro m hm1 hm
    obtain ⟨i, rfl⟩ : ∃ i : Fin (k + 1), m = i.val + 1 :=
      ⟨⟨m - 1, by omega⟩, (Nat.sub_add_cancel hm1).symm⟩
    have htI : T''.tIn (i.val + 1) = T.tIn (i.val + 1) := htIn' _ hm
    by_cases hik : i.val + 1 ≤ k
    · obtain ⟨R, hRX, hRPhi, hRRhat, hRD⟩ := hlayer i
      have hbgs := fun s (hs : s ∈ Icc (F.tIn (i.val + 1)) (t₀ + δ')) ↦
        hbg1 i.val hm s ⟨(hFtIn _ hm).symm.trans_le hs.1, hs.2⟩
      have hrc := raw_chain_congr κ Pr (F.P (i.val + 1)) (F.Nof i) (t₀ + δ')
        (bg0 F κ Pr f (i.val + 1)) (T₁.bg (i.val + 1) (t₀ + δ')) (kinOf F f i) R (deriv ψ'')
        ((hFtIn _ hm).trans (htIn' _ hm).symm) ((hfr _ (by omega) hm).trans (hfr1 _ hm).symm) rfl
        ((hFtIn _ hm).trans_le ((hTle0 _ hm).trans hτ.le))
        (fun s hs ↦ (hbgs s hs).1.trans (congrArg (T₁.Thlt _) (min_eq_left hs.2)).symm)
        (fun s hs ↦ (hbgs s hs).2.1.trans (congrArg (T₁.Ult _) (min_eq_left hs.2)).symm)
        (fun s hs ↦ (hbgs s hs).2.2.trans (congrArg (T₁.Omlt _) (min_eq_left hs.2)).symm)
        (fun s hs ↦ ⟨contDiff_euclidean.2 (hsmf i s hs).2.1, (hsmf i s hs).2.2⟩)
        (by rw [show (bg0 F κ Pr f (i.val + 1)).tIn = T.tIn (i.val + 1) from hFtIn _ hm]; exact hRD)
      have hNof : T''.N i.val = F.Nof i := by
        rw [hN'' i.val (by omega)]
        simp only [Tower.TowerData.N, Frame.Nof, hFbase, hFP' i.val (by omega)]
      refine local_step_repack_core_aux_kin T'' (i.val + 1) (t₀ + δ') (F.P (i.val + 1))
        (T₁.bg (i.val + 1) (t₀ + δ')) (F.Nof i) ((hPm _ (by omega)).trans (hFP' _ hik).symm)
        (hbg'' _ hm _) hNof R (fun t' ht' x ↦ hRX t' (htI ▸ ht') x)
        (fun s hs t' ht' ↦ (hRPhi t' s).trans (hPhiYY i t' (htI ▸ ht') s (htI ▸ hs)).1.symm)
        (fun s hs t' ht' ↦ (hRRhat t' s).trans (hPhiYY i t' (htI ▸ ht') s (htI ▸ hs)).2.symm)
        fun t' ht' x ↦ ?_
      obtain ⟨c1, c2, c3⟩ := hrc t' ⟨(hFtIn _ hm).trans_le (htI ▸ ht'.1), ht'.2⟩
      obtain ⟨p1, p2, p3⟩ := hΦ (i.val + 1) hik t' (htI ▸ ht')
      obtain ⟨e1, e2, e3⟩ := hLm (i.val + 1) (by omega)
      rw [e1, e2, e3, p1, p2, p3, (fieldOf_succ F κ Pr f i.val i.isLt).1]
      exact ⟨congrFun c1 x, congrFun c2 x, congrFun c3 x⟩
    · obtain rfl : i = ⟨k, lt_add_one k⟩ := Fin.ext (show i.val = k by omega)
      refine local_step_repack_core_aux_kin T'' (k + 1) (t₀ + δ') p' (T₁.bg (k + 1) (t₀ + δ'))
        (T'.N k) hP1 (hbg'' _ le_rfl _) (hN'' k le_rfl) Rk'
        (fun t' ht' x ↦ (hRk'X t' x).trans (hRkX t' (htI ▸ ht') x))
        (fun s hs t' ht' ↦ (congr_fun₂ hRk'Phi t' s).trans ((hRkPhi t' s).trans
          (hPhiYY _ t' (htI ▸ ht') s (htI ▸ hs)).1.symm))
        (fun s hs t' ht' ↦ (congr_fun₂ hRk'Rhat t' s).trans ((hRkRhat t' s).trans
          (hPhiYY _ t' (htI ▸ ht') s (htI ▸ hs)).2.symm))
        fun t' _ x ↦ by
          obtain ⟨e1, e2, e3⟩ : T''.θL (k + 1) = _ ∧ T''.omL (k + 1) = _ ∧ T''.uL (k + 1) = _ :=
            ⟨ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl⟩
          rw [e1, e2, e3]
          exact ⟨rfl, rfl, rfl⟩

end Tower
end Evolution

namespace Tower

open Layer ReducedSystem

/-- The base layer feels no strain, `Strue 0 = 0`: beneath it there is only the rotating
stirrer. -/
theorem base_drive_Strue_zero {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (t' : ℝ) :
    T'.Strue 0 t' = 0 := by
  have hD : ∀ v, T'.Dlt 0 t' v = deriv T'.ψ t' • perp v := fun v ↦ by
    have hU : T'.Ult 0 (min t' t') = fun x ↦ deriv T'.ψ t' • perpGrad Pr.H x +
        ∑ i ∈ Finset.range 0, (fun _ _ ↦ (0 : R2)) i x := by
      funext x; simp [TowerData.Ult, TowerData.uSt]
    change fderiv ℝ (T'.Ult 0 (min t' t')) 0 v = _
    rw [hU, Evolution.Tower.local_step_repack_core_aux_fderivU Pr _ 0 _
      (fun i hi ↦ by simp at hi) v]
    simp
  simp [TowerData.Strue, hD]

end Tower

end BoussinesqBlowup
