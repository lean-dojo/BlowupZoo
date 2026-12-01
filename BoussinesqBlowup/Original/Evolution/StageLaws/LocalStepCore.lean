/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Regularity.RawCongr
import BoussinesqBlowup.Original.TowerEstimates.Reduced

public import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore.Repack

/-!
# The coefficient along a run and the initial run

Differentiates the coefficient `Cof` along a solution of the tower equation (`Cof_deriv_along`),
restricts partial runs to shorter horizons (`isPartialRun_restrict`) and builds the initial partial
run of a stage from the one-point recipe with constant phase `phaseDatum B M`
(`initial_partialRun`). It also defines `NotLandedBefore`, the condition that no crossing hump ends
before a given time. The local step itself, `local_step_repack_core`, is in
`BoussinesqBlowup.Evolution.StageLaws.LocalStepCore.Repack`.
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

/-- The sum over `i < k` in `Fin (k + 1)` is the sum over `Fin k`. -/
private theorem Cof_deriv_along_aux_sumOlder {X : Type*} [AddCommMonoid X] (k : ℕ) (g : ℕ → X) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val < k), g i.val = ∑ i : Fin k, g i.val := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun m ↦ if m < k then g m else 0) (k + 1),
    Fin.sum_univ_eq_sum_range (fun m ↦ g m) k, Finset.sum_range_succ,
      ite_eq_right (lt_irrefl k), add_zero]
  exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left (Finset.mem_range.mp hm)

/-- Pairing the linear field of the Jacobian of `U` at the origin with `w` gives `-(v · D w)`. -/
private theorem Cof_deriv_along_aux_linField (U : R2 → R2) (D : R2 →L[ℝ] R2)
    (hU : HasFDerivAt U D 0) (v w : R2) :
    inner ℝ (Analysis.linField (Analysis.jacobianAtZero U) v) w = -inner ℝ v (D w) := by
  have hJ : ∀ i j : Fin 2, Analysis.jacobianAtZero U i j = (D (e j)) i := by
    intro i j
    have h := ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.comp (0 : R2) hU).fderiv
    change fderiv ℝ (fun y ↦ U y i) 0 (EuclideanSpace.single j (1 : ℝ)) = (D (e j)) i
    rw [show (fun y ↦ U y i) = (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) ∘ U from rfl, h]
    rfl
  have hw : D w = w 0 • D (e 0) + w 1 • D (e 1) := by
    conv_lhs => rw [(tower_field_aux_vec w).1]
    rw [map_add, map_smul, map_smul]
  rw [hw]
  simp only [Analysis.linField, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two,
      dotProduct, hJ,
    star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  ring

/-- Along a solution of the tower equation each phase solves the truncated phase equation with the
full velocity `Ufull`. -/
theorem Cof_deriv_along_aux_Xt (κ : ℝ) (Pr : Profiles) (φ : SteeringLaw F) (f : ℝ → E F) (t₀ T₁ : ℝ)
    (hode : ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt f (G F κ Pr φ t f) (Icc t₀ T₁) t)
    (i : Fin (F.k + 1)) :
    Analysis.SolvesTrunc (F.P (i.val + 1)).M (F.P (i.val + 1)).M
      (Ufull F κ Pr φ f (i.val + 1)) (Icc t₀ T₁)
      (XtOf F f i) := by
  intro t ht
  set P : E F →L[ℝ] Analysis.Poly (F.P (i.val + 1)).M :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj
      (φ := fun j : Fin (F.k + 1) ↦
        Analysis.Poly (F.P (j.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)) i).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))
  have h := P.hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)
  exact h

/-- Along a solution of the tower equation the stirrer angle has derivative `Fψ`. -/
private theorem Cof_deriv_along_aux_psi (κ : ℝ) (Pr : Profiles) (φ : SteeringLaw F)
    (f : ℝ → E F) (t₀ T₁ : ℝ)
    (hode : ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt f (G F κ Pr φ t f) (Icc t₀ T₁) t) :
    ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt (fun s ↦ (f s).1) (Fψ F κ Pr φ f t) (Icc t₀ T₁) t :=
      fun t ht ↦ by
  have h := (hode t ht).hasFDerivWithinAt.fst.hasDerivWithinAt
  exact h.congr_deriv (by simp [G])

/-- The derivative at the origin of the full velocity `Ufull` of layer `n`: the stirrer rate times
the rotation plus the sum of the layer velocity derivatives. -/
private theorem Cof_deriv_along_aux_D (κ : ℝ) (Pr : Profiles) (φ : SteeringLaw F)
    (f : ℝ → E F) (n : ℕ)
    (hn : n ≤ F.k + 1) (t : ℝ)
    (hdiff : ∀ i : Fin (F.k + 1), DifferentiableAt ℝ ((fieldOf F κ Pr f i.val).u t) 0)
    (Lp : R2 →L[ℝ] R2) (hLp : ∀ v, Lp v = perp v) :
    HasFDerivAt (Ufull F κ Pr φ f n t)
      (Fψ F κ Pr φ f t • Lp + ∑ i : Fin n, fderiv ℝ ((fieldOf F κ Pr f i.val).u t) 0) 0 := by
  obtain ⟨hcore, _, -, -⟩ := steeringProfile_core_jets (Pr := Pr)
  have hH : HasFDerivAt (perpGrad Pr.H) Lp 0 := by
    have hev : perpGrad Pr.H =ᶠ[𝓝 0] fun x ↦ Lp x :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 2)) fun x hx ↦ by
        grind
    exact (Lp.hasFDerivAt).congr_of_eventuallyEq hev
  have hU : HasFDerivAt (fun x ↦ (bg0 F κ Pr f n).U t x) (∑ i : Fin n,
      fderiv ℝ ((fieldOf F κ Pr f i.val).u t) 0) 0 := by
    have heq : (fun x ↦ (bg0 F κ Pr f n).U t x) = ∑ i : Fin n, (fieldOf F κ Pr f i.val).u t := by
      funext x
      rw [Finset.sum_apply]
      change (∑ i : Fin n, (fieldsUpTo F κ Pr f n i).u t x) = _
      exact Finset.sum_congr rfl fun i _ ↦ by rw [fieldsUpTo_apply]
    rw [heq]
    exact HasFDerivAt.sum (u := Finset.univ) (A := fun i : Fin n ↦ (fieldOf F κ Pr f i.val).u t)
      (A' := fun i : Fin n ↦ fderiv ℝ ((fieldOf F κ Pr f i.val).u t) 0)
      fun i _ ↦ (hdiff ⟨i.val, by omega⟩).hasFDerivAt
  unfold Ufull
  exact (hH.const_smul (Fψ F κ Pr φ f t)).add hU

/-- `d e₂(ψ) / dψ = e₂(ψ)^⊥`. -/
theorem Cof_deriv_along_aux_frameE2 (ψ : ℝ) :
    HasDerivAt (fun x ↦ frameE2 x) (perp (frameE2 ψ)) ψ := by
  have h : HasDerivAt (fun x ↦ frameE2 x) ((-Real.cos ψ) • (e 0 : R2) +
      (-Real.sin ψ) • (e 1 : R2)) ψ := by
    unfold frameE2
    exact ((Real.hasDerivAt_sin ψ).neg.smul_const (e 0)).add
        ((Real.hasDerivAt_cos ψ).smul_const (e 1))
  have hp : perp (frameE2 ψ) = (-Real.cos ψ) • (e 0 : R2) + (-Real.sin ψ) • (e 1 : R2) := by
    ext i
    fin_cases i <;> simp [perp, frameE2, e]
  rw [hp]
  exact h

/-- Along a solution of the tower equation whose level stays above `lam > 0`, with smooth
backgrounds and stagnation at the origin, the coefficient `Cof F ψ₀` has derivative `Cdot F ψ₀ lam`
evaluated at the state and the site gradients. -/
theorem Cof_deriv_along (F : Frame) (κ : ℝ) (Pr : Profiles) (φ : SteeringLaw F) (f : ℝ → E F)
    (t₀ T₁ ψ₀ lam : ℝ)
    (hlam : 0 < lam) (hode : ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt f (G F κ Pr φ t f) (Icc t₀ T₁) t)
    (hlev : ∀ t ∈ Icc t₀ T₁, lam ≤ level F (f t))
    (hslice : ∀ i : Fin (F.k + 1), ∀ t ∈ Icc t₀ T₁, ∀ q : Fin 2,
      ContDiff ℝ ∞ (fun x ↦ (bg0 F κ Pr f (i.val + 1)).U t x q))
    (hstag : ∀ t ∈ Icc t₀ T₁, ∀ n : ℕ, n ≤ F.k + 1 → Ufull F κ Pr φ f n t 0 = 0) :
    ∀ t ∈ Icc t₀ T₁,
      HasDerivWithinAt (fun s ↦ Cof F ψ₀ (f s)) (Cdot F ψ₀ lam (f t) (siteGrads F κ Pr f t))
        (Icc t₀ T₁) t := by
  intro t ht
  set Lp : R2 →L[ℝ] R2 := -((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0 : R2)) +
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1 : R2) with hLpdef
  have hLp : ∀ v, Lp v = perp v := fun v ↦ by
    simp only [hLpdef, perp, add_apply, neg_apply,
      ContinuousLinearMap.smulRight_apply, neg_smul]
    rfl
  have hUcd : ∀ n, n ≤ F.k + 1 → ContDiff ℝ ∞ (fun x ↦ (bg0 F κ Pr f n).U t x) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h0 : (fun x ↦ (bg0 F κ Pr f 0).U t x) = fun _ ↦ (0 : R2) := by rfl
      rw [h0]; exact contDiff_const
    · have h := hslice ⟨n - 1, by omega⟩ t ht
      have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hpos
      rw [contDiff_euclidean]
      intro q
      have hq := h q
      simp only [hn'] at hq
      exact hq
  have hsum : ∀ n, (fun x ↦ (bg0 F κ Pr f n).U t x) = ∑ i : Fin n,
      (fieldOf F κ Pr f i.val).u t := by
    intro n; funext x
    rw [Finset.sum_apply]
    change (∑ i : Fin n, (fieldsUpTo F κ Pr f n i).u t x) = _
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fieldsUpTo_apply]
  have hdiff : ∀ i : Fin (F.k + 1), DifferentiableAt ℝ ((fieldOf F κ Pr f i.val).u t) 0 := by
    intro i
    have heq : (fieldOf F κ Pr f i.val).u t =
        (fun x ↦ (bg0 F κ Pr f (i.val + 1)).U t x) - fun x ↦ (bg0 F κ Pr f i.val).U t x := by
      rw [hsum, hsum, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, add_sub_cancel_left]
    rw [heq]
    exact ((hUcd _ (by omega)).differentiable (by simp)).differentiableAt.sub
      ((hUcd _ (by omega)).differentiable (by simp)).differentiableAt
  set J := siteGrads F κ Pr f t
  set a := Fψ F κ Pr φ f t
  have hD1 := Cof_deriv_along_aux_D F κ Pr φ f (F.k + 1) le_rfl t hdiff Lp hLp
  have hS1 : (∑ i : Fin (F.k + 1), fderiv ℝ ((fieldOf F κ Pr f i.val).u t) 0) = sumAll F J := rfl
  rw [hS1] at hD1
  have hM : ∀ m, 1 ≤ (F.P m).M := fun m ↦ reg_solOp_size_aux_M _
  have hξ : HasDerivWithinAt (fun s ↦ childXi F (f s))
      (Analysis.linField (Analysis.jacobianAtZero (Ufull F κ Pr φ f (F.k + 1) t)) (childXi F (f t)))
        (Icc t₀ T₁) t :=
    Analysis.LA6_linVec _ _ (hM _) (hM _) _ _ (fun s hs ↦ hstag s hs (F.k + 1) le_rfl) _
      (Cof_deriv_along_aux_Xt F κ Pr φ f t₀ T₁ hode (Fin.last F.k)) t ht
  have P1 :
      ∀ v,
      inner ℝ
      (Analysis.linField (Analysis.jacobianAtZero (Ufull F κ Pr φ f (F.k + 1) t))
        (childXi F (f t))) v =
      -inner ℝ (childXi F (f t)) ((a • Lp + sumAll F J) v) := fun v ↦
    Cof_deriv_along_aux_linField _ _ hD1 _ v
  obtain ⟨η', hη, P0⟩ : ∃ η' : R2, HasDerivWithinAt (fun s ↦ parentXi F (f s)) η' (Icc t₀ T₁) t ∧
      ∀ v, inner ℝ v η' = -inner ℝ ((a • Lp + sumOlder F J) v) (parentXi F (f t)) := by
    by_cases hk : F.k = 0
    · have hS0 : sumOlder F J = 0 := by
        unfold sumOlder
        exact Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.mp hi).2 (by omega)
      refine ⟨a • perp (frameE2 ((f t).1)), ?_, fun v ↦ ?_⟩
      · have h := (Cof_deriv_along_aux_frameE2 ((f t).1)).scomp_hasDerivWithinAt t
          (Cof_deriv_along_aux_psi F κ Pr φ f t₀ T₁ hode t ht)
        have heq : (fun s ↦ parentXi F (f s)) = (fun x ↦ frameE2 x) ∘ fun s ↦ (f s).1 := by
          funext s; simp [parentXi, hk]
        rw [heq]; exact h
      · rw [hS0, add_zero]
        simp only [parentXi, hk, dite_true, smul_apply, hLp, inner_smul_right, inner_smul_left,
          inner_perp_left]
        simp
    · have hk1 : 1 ≤ F.k := Nat.one_le_iff_ne_zero.mpr hk
      set i0 : Fin (F.k + 1) := ⟨F.k - 1, by omega⟩ with hi0
      have hn : i0.val + 1 = F.k := by simp [hi0]; omega
      have hD0 := Cof_deriv_along_aux_D F κ Pr φ f (i0.val + 1) (by omega) t hdiff Lp hLp
      have key : ∀ n : ℕ, n = F.k →
          (∑ i : Fin n, fderiv ℝ ((fieldOf F κ Pr f i.val).u t) 0) = sumOlder F J := by
        intro n h
        subst h
        exact (Cof_deriv_along_aux_sumOlder F.k (fun m ↦
            fderiv ℝ ((fieldOf F κ Pr f m).u t) 0)).symm
      have hS0 := key (i0.val + 1) hn
      rw [hS0] at hD0
      have hη : HasDerivWithinAt (fun s ↦ parentXi F (f s))
          (Analysis.linField (Analysis.jacobianAtZero (Ufull F κ Pr φ f (i0.val + 1) t))
            (parentXi F (f t)))
            (Icc t₀ T₁) t := by
        have h := Analysis.LA6_linVec _ _ (hM _) (hM _) _ _ (fun s hs ↦
            hstag s hs (i0.val + 1) (by omega)) _
          (Cof_deriv_along_aux_Xt F κ Pr φ f t₀ T₁ hode i0) t ht
        have heq : (fun s ↦ parentXi F (f s)) = fun s ↦ Analysis.Poly.linVec (XtOf F f i0 s) := by
          funext s; simp only [parentXi, hk, dite_false]; rfl
        have heq' : parentXi F (f t) = Analysis.Poly.linVec (XtOf F f i0 t) := by
          simp only [parentXi, hk, dite_false]; rfl
        rw [heq, heq']; exact h
      refine ⟨_, hη, fun v ↦ ?_⟩
      rw [real_inner_comm, Cof_deriv_along_aux_linField _ _ hD0 _ v, real_inner_comm]
  set ξ := childXi F (f t) with hξdef
  set η := parentXi F (f t) with hηdef
  have hNm : HasDerivWithinAt (fun s ↦ inner ℝ (childXi F (f s)) (parentXi F (f s)))
      (-inner ℝ ξ ((sumAll F J) η) - inner ℝ ((sumOlder F J) ξ) η) (Icc t₀ T₁) t := by
    have h := hξ.inner ℝ hη
    refine h.congr_deriv ?_
    rw [P0 ξ, P1 η]
    simp only [add_apply, smul_apply, hLp]
    have := (Cdot_rigid a ξ η (sumAll F J) (sumOlder F J)).1
    linarith [this]
  have hLv : HasDerivWithinAt (fun s ↦ level F (f s))
      (inner ℝ ξ ((sumAll F J) (perp η)) - inner ℝ ((sumOlder F J) (perp ξ)) η) (Icc t₀ T₁) t := by
    have hpξ : HasDerivWithinAt (fun s ↦ perp (childXi F (f s)))
        (Lp (Analysis.linField (Analysis.jacobianAtZero (Ufull F κ Pr φ f (F.k + 1) t)) ξ))
          (Icc t₀ T₁) t := by
      have h := Lp.hasFDerivAt.comp_hasDerivWithinAt t hξ
      have heq : (fun s ↦ perp (childXi F (f s))) = Lp ∘ fun s ↦ childXi F (f s) := by
        funext s; simp [hLp]
      rw [heq]; exact h
    have h := hpξ.inner ℝ hη
    unfold level
    refine h.congr_deriv ?_
    rw [P0 (perp ξ), hLp, inner_perp_left, P1 (perp η)]
    simp only [add_apply, smul_apply, hLp]
    have := (Cdot_rigid a ξ η (sumAll F J) (sumOlder F J)).2
    linarith [this]
  have hne : level F (f t) ≠ 0 := (hlam.trans_le (hlev t ht)).ne'
  have h := (hNm.const_mul ψ₀).div hLv hne
  have hfun : (fun s ↦ Cof F ψ₀ (f s)) = fun s ↦
      ψ₀ * inner ℝ (childXi F (f s)) (parentXi F (f s)) / level F (f s) := rfl
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [Cdot, max_eq_left (hlev t ht), ← hξdef, ← hηdef]
  unfold level
  rw [← hξdef, ← hηdef]
  ring

/-- The run has not landed before `t₀`: every crossing `sv` has its hump ending at or after `t₀`. -/
@[expose] def NotLandedBefore {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme)
    (t₀ : ℝ) : Prop :=
  ∀ sv : ℝ, Crossed T' k sv → t₀ ≤ T'.ofSlow k (sv + c.D)

/-- The background of layer `m` up to `t₁` agrees up to `t` with the background up to `t`. -/
private theorem isPartialRun_restrict_aux_bg {κ : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData κ Pr) (m : ℕ)
    {t t₁ : ℝ} (h : t ≤ t₁) :
    BgAgree (T'.bg m t₁) (T'.bg m t) t := by
  refine ⟨rfl, rfl, rfl, fun s hs ↦ ?_⟩
  have h1 : min s t₁ = s := min_eq_left (hs.2.trans h)
  have h2 : min s t = s := min_eq_left hs.2
  simp only [Tower.TowerData.bg, h1, h2, and_self]

/-- A partial run up to `t₁` is a partial run up to any `t₁' ∈ [T.t k, t₁]` where the stirrer angle
is differentiable. -/
theorem isPartialRun_restrict {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (βnext t₁ t₁' : ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁)
    (hmono : MonotoneOn T.t {i | i ≤ k}) (ht : t₁' ∈ Icc (T.t k) t₁)
    (hdiff : DifferentiableAt ℝ T'.ψ t₁') :
    Tower.IsPartialRun T T' k c βnext t₁' := by
  obtain ⟨hkt', ht'⟩ := ht
  obtain ⟨hag, hβ, hst, _, hlt, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hrun
  have hsub : Icc (T.t k) t₁' ⊆ Icc (T.t k) t₁ := Icc_subset_Icc_right ht'
  refine ⟨hag, hβ, hst, hkt', hlt, h6, fun hk' t' ht' hlt' ↦ h7 hk' t' (hsub ht') hlt', fun hms ↦
      h8 (hms.trans ht'),
    fun t' ht'' ↦ ?_, h10.mono (Icc_subset_Icc_right ht'), ⟨h11.1, hdiff, h11.2.2⟩, fun m hm1 hm ↦
      ?_, fun hms ↦ ?_,
    fun m hm1 hm ↦ ?_⟩
  · have hsub' : Icc (T.t k) (min t₁' (T'.manStart (k + 1))) ⊆
        Icc (T.t k) (min t₁ (T'.manStart (k + 1))) :=
      Icc_subset_Icc_right (min_le_min ht' le_rfl)
    exact (h9 t' (hsub' ht'')).mono hsub'
  · obtain ⟨a, b, cc⟩ := h12 m hm1 hm
    have hs : Icc (T'.tIn m) t₁' ⊆ Icc (T'.tIn m) t₁ := Icc_subset_Icc_right ht'
    exact ⟨a.mono (Set.prod_mono hs hs), b.mono (Set.prod_mono hs hs), fun s hs' t' ht'' ↦
        cc s (hs hs') t' (hs ht'')⟩
  · obtain ⟨haP, ψref, pe, C, SD, h0, hder, hexc, hC⟩ := h13 (hms.trans ht')
    refine ⟨haP, ψref, pe, C, SD, h0, fun t' ht'' ↦ ?_, hexc, fun t' ht'' ↦
        hC t' ⟨ht''.1, ht''.2.trans ht'⟩⟩
    exact (hder t' ⟨ht''.1, ht''.2.trans ht'⟩).mono (Icc_subset_Icc_right ht')
  · obtain ⟨R, hK, hreal⟩ := h14 m hm1 hm
    have htIn : T'.tIn m ≤ t₁' := by
      have : T'.tIn m ≤ T.t k := by
        unfold Tower.TowerData.tIn; rw [(hag.times (m - 1) (by omega)).1]
        exact hmono (show m - 1 ∈ {i | i ≤ k} by simp; omega)
            (show k ∈ {i | i ≤ k} by simp) (by omega)
      exact this.trans hkt'
    obtain ⟨R', hK', hXt, hPhi, hRhat⟩ := Tower.isKinOn_restrict T' m t₁ t₁' ⟨htIn, ht'⟩ R hK
    refine ⟨R', hK', fun t' ht'' x ↦ ?_⟩
    obtain ⟨a, b, cc⟩ := hreal t' ⟨ht''.1, ht''.2.trans ht'⟩ x
    have hkd : R'.kd = R.kd := by
      change (⟨R'.Xt, R'.Phi, R'.Rhat⟩ : KinData _) = ⟨R.Xt, R.Phi, R.Rhat⟩; rw [hXt, hPhi, hRhat]
    have hcg := raw_fields_congr Pr (T'.P m) κ (T'.N (m - 1)) (T'.bg m t₁)
        (T'.bg m t₁') R.kd R'.kd t₁'
      (isPartialRun_restrict_aux_bg T' m ht')
        (by rw [hkd]; exact ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩) htIn t' ht''
    obtain ⟨e1, -, -, e2, e3⟩ := hcg
    simp only [thetaLayer_kd, omegaLayer_kd, uLayer_kd] at a b cc ⊢
    rw [a, b, cc]
    exact ⟨congrFun e1 x, congrFun e2 x, congrFun e3 x⟩

/-- The gradient at the origin of the initial phase `phaseDatum B M` is the seed direction of the
background. -/
theorem initial_partialRun_aux_seed (B : Background) (M : ℕ) (hM : 1 ≤ M) :
    (pd 0 (Analysis.Poly.eval (phaseDatum B M)) 0) • e 0 +
      (pd 1 (Analysis.Poly.eval (phaseDatum B M)) 0) • e 1 =
      B.seedDir := by
  rw [← TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec]
  unfold phaseDatum Analysis.Poly.linVec
  ext i
  fin_cases i <;> simp [Analysis.jet_linForm, hM]

/-- Polar form of a nonzero planar vector through `Complex.arg`. -/
theorem initial_partialRun_aux_polar (v : R2) (hv : v ≠ 0) :
    v 0 = ‖v‖ * Real.cos (Complex.arg ⟨v 0, v 1⟩) ∧
    v 1 = ‖v‖ * Real.sin (Complex.arg ⟨v 0, v 1⟩) := by
  set z : ℂ := ⟨v 0, v 1⟩ with hz
  have hnorm : ‖z‖ = ‖v‖ := by
    have h1 : ‖z‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, hz, Complex.normSq_mk, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hz0 : z ≠ 0 := by
    intro h; apply hn; rw [← hnorm, h, norm_zero]
  have hre : z.re = v 0 := rfl
  have him : z.im = v 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [Complex.cos_arg hz0, hnorm, hre, mul_div_cancel₀ _ hn]
  · rw [Complex.sin_arg, hnorm, him, mul_div_cancel₀ _ hn]

/-- The inner product in coordinates: `(a e₀ + b e₁) · (c e₀ + d e₁) = a c + b d`. -/
theorem initial_partialRun_aux_inner (a b c d : ℝ) :
    inner ℝ (a • e 0 + b • e 1 : R2) (c • e 0 + d • e 1) = a * c + b * d := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [Fin.sum_univ_two, dotProduct]
  ring

/-- The initial child coefficient for a parent wave vector `v ≠ 0`, with the child frame chosen from
the angle of `v`, equals `-ψ₀`. -/
theorem initial_partialRun_aux_childC_one (v : R2) (hv : v ≠ 0) (ψ₀ : ℝ) :
    ψ₀ * inner ℝ (frameE1 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2) -
        (1 : ℝ) • frameE2 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2)) (‖v‖⁻¹ • v) /
      inner ℝ (perp (frameE1 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2) -
        (1 : ℝ) • frameE2 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2))) (‖v‖⁻¹ • v) = -(1 * ψ₀) := by
  obtain ⟨h0, h1⟩ := initial_partialRun_aux_polar v hv
  set φ := Complex.arg (⟨v 0, v 1⟩ : ℂ)
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hv' : ‖v‖⁻¹ • v = Real.cos φ • e 0 + Real.sin φ • e 1 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, e, PiLp.add_apply,
          PiLp.single_eq_same, mul_one, ne_eq, zero_ne_one, not_false_eq_true,
          PiLp.single_eq_of_ne, mul_zero, add_zero]; rw [h0]; field_simp
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, e, PiLp.add_apply, ne_eq,
          one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
          PiLp.single_eq_same, mul_one, zero_add]; rw [h1]; field_simp
  have hseed : frameE1 (φ - Real.pi / 2) - (1 : ℝ) • frameE2 (φ - Real.pi / 2) =
      (Real.sin φ - Real.cos φ) • e 0 + (-Real.cos φ - Real.sin φ) • e 1 := by
    simp only [frameE1, frameE2, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, one_smul]
    module
  have hc2 := Real.sin_sq_add_cos_sq φ
  have hnum : (Real.sin φ - Real.cos φ) * Real.cos φ + (-Real.cos φ - Real.sin φ) *
      Real.sin φ = -1 := by
    linarith
  have hden : -(-Real.cos φ - Real.sin φ) * Real.cos φ + (Real.sin φ - Real.cos φ) *
      Real.sin φ = 1 := by
    linarith
  rw [hv', hseed, perp_smul_e_add_smul_e, initial_partialRun_aux_inner,
      initial_partialRun_aux_inner, hnum,
    hden]
  ring

/-- The initial child coefficient in the case `k = 0` with the zero frame angle equals `0`. -/
theorem initial_partialRun_aux_childC_zero (ψ₀ a : ℝ) (ha : a = 0) :
    ψ₀ * inner ℝ (frameE1 a - (0 : ℝ) • frameE2 a) (‖frameE2 0‖⁻¹ • frameE2 0) /
      inner ℝ (perp (frameE1 a - (0 : ℝ) • frameE2 a)) (‖frameE2 0‖⁻¹ • frameE2 0) = -(0 * ψ₀) := by
  subst ha
  simp only [frameE1, frameE2, perp, Real.cos_zero, Real.sin_zero, zero_smul, sub_zero,
      one_smul, neg_zero,
    zero_add, EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [dotProduct]

/-- Every function has every derivative within a set with at most one point. -/
theorem initial_partialRun_aux_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F)
    (f' : F) {s : Set ℝ} (hs : s.Subsingleton) (x : ℝ) : HasDerivWithinAt f f' s x :=
  hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_subsingleton hs)

/-- Over a background on the one-point interval `τ = tIn` there is a recipe with constant phase
`phaseDatum B M` and identity propagators. -/
theorem initial_partialRun_aux_singleton (κ : ℝ) (M : ℕ) (B : Background) (hB : B.τ = B.tIn) :
    ∃ R : RecipeKin κ M B, (∀ t, R.Xt t = phaseDatum B M) ∧
      (∀ t s, R.Phi t s = ContinuousLinearMap.id ℝ R2) ∧
      (∀ t s, R.Rhat t s = ContinuousLinearMap.id ℝ R2) := by
  have hsub : (Icc B.tIn B.τ).Subsingleton := by
    rw [hB, Icc_self]; exact subsingleton_singleton
  refine ⟨⟨fun _ ↦ phaseDatum B M, fun _ _ ↦ ContinuousLinearMap.id ℝ R2,
    fun _ _ ↦ ContinuousLinearMap.id ℝ R2, ⟨fun t _ ↦ ?_, rfl⟩, ⟨fun _ _ ↦ rfl, fun s _ t _ ↦ ?_⟩,
    ⟨fun _ _ ↦ rfl, fun s _ t _ ↦ ?_⟩⟩, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · exact initial_partialRun_aux_hasDerivWithinAt _ _ hsub t
  · exact initial_partialRun_aux_hasDerivWithinAt _ _ hsub t
  · exact initial_partialRun_aux_hasDerivWithinAt _ _ hsub t

/-- The initial run of a stage. A tower `T` with a smooth stirrer angle up to `T.t k`, the strain
law at `T.t k`, continuous cocycle propagators and recipes for the layers up to `k` has a partial
run `T'` of stage `k` up to `T.t k` with `T'.BaseOK`. -/
theorem initial_partialRun {κ : ℝ} {Pr : Profiles} (T : Tower.TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (p₁ : LayerParams) (hB : T.BaseOK)
    (hk0 : k = 0 → p₁ = T.P 1)
    (hβ : p₁.β = βnext) (hsteer : p₁.steer = T.steerSched (k + 1))
    (hsteer_pos : 0 < T.steerSched (k + 1))
    (hk : 1 ≤ k → T.xiN k (T.t k) ≠ 0)
    (hψs : ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t k)))
    (hψd : DifferentiableAt ℝ T.ψ (T.t k)) (hψ' : deriv T.ψ (T.t k) = -(T.Strue k (T.t k)))
    (hkc : ∀ m, 1 ≤ m → m ≤ k →
      ContinuousOn (fun p : ℝ × ℝ ↦ T.Phi m p.1 p.2)
        (Icc (T.tIn m) (T.t k) ×ˢ Icc (T.tIn m) (T.t k)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T.Rhat m p.1 p.2)
        (Icc (T.tIn m) (T.t k) ×ˢ Icc (T.tIn m) (T.t k)) ∧
      ∀ s ∈ Icc (T.tIn m) (T.t k), ∀ t' ∈ Icc (T.tIn m) (T.t k),
        IsUnit (T.Phi m s (T.tIn m)) ∧
        T.Phi m t' s = (T.Phi m t' (T.tIn m)).comp (Ring.inverse (T.Phi m s (T.tIn m))) ∧
        IsUnit (T.Rhat m s (T.tIn m)) ∧
        T.Rhat m t' s = (T.Rhat m t' (T.tIn m)).comp (Ring.inverse (T.Rhat m s (T.tIn m))))
    (hkin : ∀ m, 1 ≤ m → m ≤ k → ∃ R : Layer.RecipeKin κ (T.P m).M (T.bg m (T.t k)),
      T.IsKinOn m (T.t k) R ∧
      ∀ t' ∈ Icc (T.tIn m) (T.t k), ∀ x,
        T.θL m t' x = Layer.thetaLayer Pr (T.P m) R (T.N (m - 1)) t' x ∧
        T.omL m t' x = Layer.omegaLayer Pr (T.P m) R (T.N (m - 1)) t' x ∧
        T.uL m t' x = Layer.uLayer Pr (T.P m) R (T.N (m - 1)) t' x) :
    ∃ T' : Tower.TowerData κ Pr, Tower.IsPartialRun T T' k c βnext (T.t k) ∧ T'.BaseOK := by
  classical
  have hM : 1 ≤ p₁.M := by
    unfold LayerParams.M; exact Nat.one_le_ceil_iff.2 (by have := p₁.β_pos; positivity)
  obtain ⟨R₀, hR₀X, hR₀Phi, hR₀Rhat⟩ :=
    initial_partialRun_aux_singleton κ p₁.M (T.bg (k + 1) (T.t k))
      (by simp [Tower.TowerData.bg, Tower.TowerData.tIn])
  let T' : Tower.TowerData κ Pr :=
    { base := T.base, P := Function.update T.P (k + 1) p₁, t := T.t,
      manStart := fun m ↦ if m = k + 1 ∧ 1 ≤ k then T.t k + 1 else T.manStart m,
      ψ := T.ψ, Dsel := T.Dsel,
      θL := Function.update T.θL (k + 1) (fun t x ↦ Layer.thetaLayer Pr p₁ R₀ (T.N k) t x),
      omL := Function.update T.omL (k + 1) (fun t x ↦ Layer.omegaLayer Pr p₁ R₀ (T.N k) t x),
      uL := Function.update T.uL (k + 1) (fun t x ↦ Layer.uLayer Pr p₁ R₀ (T.N k) t x),
      X := Function.update T.X (k + 1) (fun t x ↦ R₀.X t x),
      Phi := Function.update T.Phi (k + 1) (fun _ _ ↦ ContinuousLinearMap.id ℝ R2),
      Rhat := Function.update T.Rhat (k + 1)
        (fun t s ↦
          if t = T.t k ∧ s = T.t k then ContinuousLinearMap.id ℝ R2 else T.Rhat (k + 1) t s) }
  have hne : ∀ m, m ≤ k → m ≠ k + 1 := fun m hm ↦ by omega
  have hP : ∀ m, m ≤ k → T'.P m = T.P m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have hP1 : T'.P (k + 1) = p₁ := Function.update_self _ _ _
  have hθ : ∀ m, m ≤ k → T'.θL m = T.θL m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have hom : ∀ m, m ≤ k → T'.omL m = T.omL m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have huL : ∀ m, m ≤ k → T'.uL m = T.uL m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have hX : ∀ m, m ≤ k → T'.X m = T.X m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have hPhi : ∀ m, m ≤ k → T'.Phi m = T.Phi m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have hRhat : ∀ m, m ≤ k → T'.Rhat m = T.Rhat m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have hθ1 : T'.θL (k + 1) = fun t x ↦ Layer.thetaLayer Pr p₁ R₀ (T.N k) t x :=
    Function.update_self _ _ _
  have hom1 : T'.omL (k + 1) = fun t x ↦ Layer.omegaLayer Pr p₁ R₀ (T.N k) t x :=
    Function.update_self _ _ _
  have huL1 : T'.uL (k + 1) = fun t x ↦ Layer.uLayer Pr p₁ R₀ (T.N k) t x :=
    Function.update_self _ _ _
  have hX1 : T'.X (k + 1) = fun t x ↦ R₀.X t x := Function.update_self _ _ _
  have hPhi1 : T'.Phi (k + 1) = fun _ _ ↦ ContinuousLinearMap.id ℝ R2 := Function.update_self _ _ _
  have hRhat1 : T'.Rhat (k + 1) =
      fun t s ↦ if t = T.t k ∧ s = T.t k then ContinuousLinearMap.id ℝ R2 else T.Rhat (k + 1) t s :=
    Function.update_self _ _ _
  have hms : ∀ m, m ≤ k → T'.manStart m = T.manStart m := fun m hm ↦ by grind
  have hagree : T.AgreesUpTo T' k :=
    ⟨rfl, fun m hm ↦ ⟨hP m hm, fun _ ↦ rfl⟩, fun m hm ↦ ⟨rfl, hms m hm⟩, fun _ _ ↦ rfl, rfl,
      fun m hm t' _ ↦ ⟨by rw [hθ m hm], by rw [hom m hm], by rw [huL m hm], by rw [hX m hm]⟩,
      fun m hm s _ t' _ ↦ ⟨by rw [hPhi m hm], by rw [hRhat m hm]⟩⟩
  have hbg : ∀ m, m ≤ k + 1 → T'.bg m (T.t k) = T.bg m (T.t k) := by
    intro m hm
    have hlt : ∀ i ∈ Finset.range m, i ≤ k := fun i hi ↦ by grind
    have hU : T'.Ult m = T.Ult m := by
      funext t x
      change T'.uSt t x + ∑ i ∈ Finset.range m, T'.uL i t x =
          T.uSt t x + ∑ i ∈ Finset.range m, T.uL i t x
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ by rw [huL i (hlt i hi)])
    have hTh : T'.Thlt m = T.Thlt m := by
      funext t x
      change ∑ i ∈ Finset.range m, T'.θL i t x = ∑ i ∈ Finset.range m, T.θL i t x
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hθ i (hlt i hi)]
    have hOm : T'.Omlt m = T.Omlt m := by
      funext t x
      change T'.omSt t x + ∑ i ∈ Finset.range m, T'.omL i t x =
          T.omSt t x + ∑ i ∈ Finset.range m, T.omL i t x
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ by rw [hom i (hlt i hi)])
    have hfr : T'.frameAt m = T.frameAt m := by
      by_cases hm1 : m ≤ 1
      · change (if m ≤ 1 then T'.ψ (T'.tIn m) - T'.ψ (T'.tIn m) else _) =
          (if m ≤ 1 then T.ψ (T.tIn m) - T.ψ (T.tIn m) else _)
        rw [ite_eq_left hm1, ite_eq_left hm1]; rfl
      · unfold Tower.TowerData.frameAt
        rw [ite_eq_right hm1, ite_eq_right hm1, hX (m - 1) (by omega)]; rfl
    simp only [Tower.TowerData.bg, hU, hTh, hOm, hfr]
    rfl
  have hN : ∀ m, m ≤ k → T'.N m = T.N m := fun m hm ↦ by
    unfold Tower.TowerData.N; rw [hP m hm]
  have hpsi0 : T'.psi0 (k + 1) = p₁.psi0 := by unfold Tower.TowerData.psi0; rw [hP1]
  have hpsi0_pos : 0 < p₁.psi0 := by
    unfold LayerParams.psi0
    rw [hsteer]
    exact mul_pos hsteer_pos (Real.rpow_pos_of_pos p₁.aPrev_pos _)
  have hmsk : T.t k < T'.manStart (k + 1) := by
    change T.t k < if k + 1 = k + 1 ∧ 1 ≤ k then T.t k + 1 else T.manStart (k + 1)
    by_cases hk1 : 1 ≤ k
    · rw [ite_eq_left ⟨rfl, hk1⟩]; linarith
    · rw [ite_eq_right (fun h ↦ hk1 h.2)]; obtain rfl : k = 0 := by omega
      rw [hB.t_zero, hB.manStart1]
      exact div_pos T.base.firstFreeLength_pos
          (Real.sqrt_pos.2 (by rw [hB.normalisation]; norm_num))
  have hxiNk : T'.xiN k (T.t k) = T.xiN k (T.t k) := by
    unfold Tower.TowerData.xiN; by_cases h0 : k = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, hX k le_rfl]
  have hxiN1 : T'.xiN (k + 1) (T.t k) = (T.bg (k + 1) (T.t k)).seedDir := by
    unfold Tower.TowerData.xiN; rw [ite_eq_right (Nat.succ_ne_zero k)]
    have : T'.X (k + 1) (T.t k) = Analysis.Poly.eval (phaseDatum (T.bg (k + 1) (T.t k)) p₁.M) := by
      funext x; rw [hX1]; change Analysis.Poly.eval (R₀.Xt (T.t k)) x = _; rw [hR₀X]
    rw [this]; exact initial_partialRun_aux_seed _ _ hM
  have hchild : T'.childC k (T.t k) = -(Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) := by
    unfold Tower.TowerData.childC; rw [hxiNk, hxiN1, hpsi0]
    simp only [Background.seedDir, Background.e1', Background.e2', Tower.TowerData.bg,
        Tower.TowerData.frameAt,
      Tower.TowerData.entryXOf, Tower.TowerData.tIn, Nat.add_sub_cancel]
    by_cases hk1 : 1 ≤ k
    · have h2 : ¬ (k + 1 ≤ 1) := by omega
      simp only [ite_eq_right h2]
      have hv := hk hk1
      unfold Tower.TowerData.xiN at hv ⊢; rw [ite_eq_right (by omega)] at hv ⊢
      set v : R2 := (pd 0 (T.X k (T.t k)) 0) • e 0 + (pd 1 (T.X k (T.t k)) 0) • e 1 with hvdef
      have hv0 : v 0 = pd 0 (T.X k (T.t k)) 0 := by simp [hvdef, e]
      have hv1 : v 1 = pd 1 (T.X k (T.t k)) 0 := by simp [hvdef, e]
      rw [← hv0, ← hv1]; exact initial_partialRun_aux_childC_one v hv _
    · obtain rfl : k = 0 := by omega
      simp only [zero_add, le_refl, ite_true]
      unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
      have hψ0 : T.ψ (T.t 0) = 0 := by rw [hB.t_zero]; exact hB.rest.1
      rw [hψ0]; exact initial_partialRun_aux_childC_zero _ _ (sub_self _)
  have hX1val : Tower.TowerData.entryXOf (k + 1) = if k + 1 ≤ 1 then (0 : ℝ) else 1 := rfl
  have hP1' : T'.P 1 = T.P 1 := by
    by_cases h0 : k = 0
    · subst h0; exact hP1.trans (hk0 rfl)
    · exact hP 1 (by omega)
  have hms1 : T'.manStart 1 = T.manStart 1 := by
    change (if 1 = k + 1 ∧ 1 ≤ k then T.t k + 1 else T.manStart 1) = T.manStart 1
    rw [ite_eq_right]; rintro ⟨h1, h2⟩; omega
  have hStrue : T'.Strue k (T.t k) = T.Strue k (T.t k) := by
    unfold Tower.TowerData.Strue Tower.TowerData.Dlt; rw [hbg k (by omega), hxiNk]
  refine ⟨T', ⟨hagree, by rw [hP1]; exact hβ, by rw [hP1]; exact hsteer, le_rfl, hmsk, hchild,
      ?_, ?_, ?_, ?_,
    ⟨hψd, hψd, by rw [hStrue]; exact hψ'⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro hk1 t' ht' _
    obtain rfl : t' = T.t k := le_antisymm ht'.2 ht'.1
    rw [hchild, hpsi0, hX1val, ite_eq_right (by omega)]
    linarith
  · exact fun h ↦ absurd h (not_le.2 hmsk)
  · intro t' _
    exact initial_partialRun_aux_hasDerivWithinAt _ _
      (fun x hx y hy ↦ le_antisymm ((And.right hx).trans ((min_le_left _ _).trans hy.1))
        ((And.right hy).trans ((min_le_left _ _).trans hx.1))) t'
  · exact hψs
  · intro m hm1 hmk
    rcases Nat.lt_or_ge k m with hlt | hle
    · obtain rfl : m = k + 1 := by omega
      have htI : T'.tIn (k + 1) = T.t k := by rfl
      rw [htI]
      have hsub : ∀ s ∈ Icc (T.t k) (T.t k), s = T.t k := fun s hs ↦ le_antisymm hs.2 hs.1
      have hinv : Ring.inverse (ContinuousLinearMap.id ℝ R2) = ContinuousLinearMap.id ℝ R2 :=
        Ring.inverse_one _
      refine ⟨?_, ?_, fun s hs t' ht' ↦ ?_⟩
      · rw [hPhi1]; exact continuousOn_const
      · refine Set.Subsingleton.continuousOn (fun p hp q hq ↦ ?_) _
        exact Prod.ext ((hsub p.1 hp.1).trans (hsub q.1 hq.1).symm)
            ((hsub p.2 hp.2).trans (hsub q.2 hq.2).symm)
      · obtain rfl := hsub s hs
        obtain rfl := hsub t' ht'
        simp only [hPhi1, hRhat1, and_self, ite_true, hinv]
        exact ⟨isUnit_one, rfl, isUnit_one, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hkc m hm1 hle
      exact ⟨by rw [hPhi m hle]; exact h1, by rw [hRhat m hle]; exact h2,
        fun s hs t' ht' ↦ by rw [hPhi m hle, hRhat m hle]; exact h3 s hs t' ht'⟩
  · exact fun h ↦ absurd h (not_le.2 hmsk)
  · intro m hm1 hmk
    rcases Nat.lt_or_ge k m with hlt | hle
    · obtain rfl : m = k + 1 := by omega
      refine local_step_repack_core_aux_kin T' (k + 1) (T.t k) p₁ (T.bg (k + 1) (T.t k)) (T.N k) hP1
        (hbg _ le_rfl) (by rw [Nat.add_sub_cancel]; exact hN k le_rfl) R₀ ?_ ?_ ?_ ?_
      · intro t' _ x; rw [hX1]
      · intro s _ t' _; rw [hPhi1, hR₀Phi]
      · intro s hs t' ht'
        have hs' : s = T.t k := le_antisymm hs.2 (by simpa [Tower.TowerData.tIn] using hs.1)
        have ht'' : t' = T.t k := le_antisymm ht'.2 (by simpa [Tower.TowerData.tIn] using ht'.1)
        rw [hRhat1, hR₀Rhat]
        simp only [hs', ht'', and_self, ite_true]
      · intro t' _ x; rw [hθ1, hom1, huL1]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨R, hK, hreal⟩ := hkin m hm1 hle
      refine local_step_repack_core_aux_kin T' m (T.t k) (T.P m) (T.bg m (T.t k))
          (T.N (m - 1)) (hP m hle)
        (hbg m (by omega)) (hN (m - 1) (by omega)) R ?_ ?_ ?_ ?_
      · intro t' ht' x; rw [hX m hle]; exact hK.X_eq t' ht' x
      · intro s hs t' ht'; rw [hPhi m hle]; exact hK.Phi_eq s hs t' ht'
      · intro s hs t' ht'; rw [hRhat m hle]; exact hK.Rhat_eq s hs t' ht'
      · intro t' ht' x; rw [hθ m hle, hom m hle, huL m hle]; exact hreal t' ht' x
  · exact
      { t_zero := hB.t_zero
        rest := hB.rest
        free_window := hB.free_window
        normalisation := hB.normalisation
        N0_ge := hB.N0_ge
        theta0 := fun t' ht' x ↦ by rw [hθ 0 (Nat.zero_le _)]; exact hB.theta0 t' ht' x
        u0 := fun t' ht' x ↦ by rw [huL 0 (Nat.zero_le _)]; exact hB.u0 t' ht' x
        om0 := fun t' ht' x ↦ by
          rw [hom 0 (Nat.zero_le _), huL 0 (Nat.zero_le _)]; exact hB.om0 t' ht' x
        beta1 := by rw [hP1']; exact hB.beta1
        steer1 := by rw [hP1']; exact hB.steer1
        units1 := by rw [hP1']; exact hB.units1
        manStart1 := by rw [hms1]; exact hB.manStart1
        free_growth := fun t' ht' ↦ by
          rw [hms1] at ht'
          have hG := hB.free_growth t' ht'
          unfold Tower.TowerData.growth Tower.TowerData.whatD at hG ⊢
          by_cases h0 : k = 0
          · subst h0
            have hR1 : T'.Rhat 1 = fun t s ↦
                if t = T.t 0 ∧
                s = T.t 0 then ContinuousLinearMap.id ℝ R2 else T.Rhat (0 + 1) t s := hRhat1
            have htIn : T'.tIn 1 = T.t 0 := rfl
            have htIn0 : T.tIn 1 = T.t 0 := rfl
            rw [hR1, htIn]
            rw [htIn0] at hG
            by_cases ht0 : t' = T.t 0
            · simp only [ht0, and_self, ite_true]
              rw [hB.t_zero, mul_zero, Real.cosh_zero, Real.sinh_zero]
              simp [e]
            · simp only [ht0, false_and, ite_false]
              exact hG
          · rw [hRhat 1 (by omega)]; exact hG }

end Tower
end Evolution
end BoussinesqBlowup
