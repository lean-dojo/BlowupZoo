/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Reference.Bounds
public import NavierStokes.Profiles.Activation.Cone

/-!
# Barriers and jet transfers for the relaxed continuation

Tools for the continuation of Proposition B.5 past the first activation collar. The physical
cone coordinates are expressed through the profile fields, and on the final constant-slope
interval `a = 4/5` the barrier `D_X p₁ = X S_q / L - (3/5) p₁` keeps `p₁ > 2` once the hold
source satisfies `S_q > 5/4`, which is derived from the axis model. Uniform bounds on one
bounded family of field and history jets transfer to the lag stocks and the five history rows,
and give comparison constants from the reference profile, including at the reference endpoint.

## Main results

* `damped_relaxed`: the finite-dimensional comparison behind (B.29).
* `profile_hold_barrier`: on the final constant-slope interval the bound `p₁ > 2` propagates.
* `hold_source_threshold`: for large `Λ` the hold source satisfies `S_q > 5/4`.
* `uniform_stock_transfer`: nearby stock jets give nearby stocks, uniformly in the family.
* `reference_endpoint_control`: the transition control for short reference cutoffs.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.5: the comparison (B.29) after the first collar and the barrier for
  `p₁ > 2` on the final constant-slope interval.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokes.ActivationContinuation

open ProfileHistories

/-- The cone speed `v_s = a (1 + t_s²)` of (4.20), with `t_s = b / a`. -/
@[expose] noncomputable def shearSize (a b : ℝ) : ℝ := a * (1 + (b / a) ^ 2)
/-- The projection `P_c = p + q t_s` of the inviscid coefficients `(p, q)` onto `(1, t_s)`, (4.20).
-/
@[expose] noncomputable def projection (p q a b : ℝ) : ℝ := p + q * (b / a)
/-- The transverse component `J_c = q - p t_s` of `(p, q)` along `(-t_s, 1)`, (4.20). -/
noncomputable def transverse (p q a b : ℝ) : ℝ := q - p * (b / a)

/-- The strict relaxed cone condition (4.21) for the shear `(a, b)` and the coefficients `(p, q)`:
`a > 0`, `P_c > 2`, and `v_s < U(P_c, J_c)`. -/
structure Relaxed (a b p q : ℝ) : Prop where
  /-- The radial shear is positive. -/
  first_positive : 0 < a
  /-- `P_c > 2`. -/
  projection_positive : 2 < projection p q a b
  /-- `v_s < U(P_c, J_c)`. -/
  cone : shearSize a b < ConeAlgebra.coneBound (projection p q a b) (transverse p q a b)

/-- The cone speed is `a + b ^ 2 / a`. -/
theorem shearSize_eq (a b : ℝ) : shearSize a b = a + b ^ 2 / a := by
  by_cases ha : a = 0
  · simp [shearSize, ha]
  · unfold shearSize
    field_simp

/-- The constant `1 + 2M + M²` in the perturbation bound for `P_c`. -/
noncomputable def projectionConstant (M : ℝ) : ℝ := 1 + 2 * M + M ^ 2
/-- The constant `M (1 + 4M²)` bounding the damped cone speed. -/
noncomputable def speedConstant (M : ℝ) : ℝ := M * (1 + 4 * M ^ 2)

/-- The speed constant is nonnegative. -/
theorem speedConstant_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ speedConstant M := by cas

/-- The common damping `κ` cancels from the ratio `t_s`. -/
private theorem damped_shear_ratio {κ A : ℝ} (hκ : κ ≠ 0) (hA : A ≠ 0) (θ B R : ℝ) :
    (κ * θ * B * R) / (κ * A) = θ * (B / A) * R := by grind

/-- The finite-dimensional comparison behind (B.29): if `p, q, R` are within `ε ≤ 1` of `A, B, 1`,
then `P_c` is within `ε (1 + 2M + M²)` of `A + θ B² / A ≥ 9/4` and the damped shear has cone speed
at most `κ M (1 + 4M²) ≤ 1`, so the relaxed condition holds. No inverse power of `κ` enters, and it
covers both the constant damping and the axial shutoff. -/
theorem damped_relaxed {κ A B p q θ R M ε : ℝ} (hκ : 0 < κ) (hA : 0 < A)
    (hAM : A ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hB : |B| ≤ M) (hBA : |B / A| ≤ M)
    (hp : |p - A| ≤ ε) (hq : |q - B| ≤ ε) (hR : |R - 1| ≤ ε)
    (hprojection : (9 / 4 : ℝ) ≤ A + θ * B ^ 2 / A)
    (herror : ε * projectionConstant M ≤ 1 / 8)
    (hspeed : κ * speedConstant M ≤ 1) :
    Relaxed (κ * A) (κ * θ * B * R) p q := by
  have hM : 0 ≤ M := by linarith
  have hR2 : |R| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub R 1, abs_one (α := ℝ)]
  have hcmp : |p + q * (θ * (B / A) * R) - (A + θ * B ^ 2 / A)| ≤ ε * projectionConstant M :=
    calc
      _ = |(p - A) + (q - B) * θ * (B / A) * R + θ * B * (B / A) * (R - 1)| := by congr 1; ring
      _ ≤ |p - A| + |q - B| * |θ| * |B / A| * |R| + |θ| * |B| * |B / A| * |R - 1| :=
        ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans_eq
          (by simp only [abs_mul])
      _ ≤ ε + ε * 1 * M * 2 + 1 * M * M * ε := by
        rw [abs_of_nonneg hθ.1]
        gcongr <;> first | exact hθ.1 | exact hθ.2
      _ = _ := by unfold projectionConstant; ring
  have hproj : 2 < projection p q (κ * A) (κ * θ * B * R) := by
    rw [projection, damped_shear_ratio hκ.ne' hA.ne']
    linarith [(abs_le.mp hcmp).1]
  have hr : |θ * (B / A) * R| ≤ 2 * M := by
    rw [abs_mul, abs_mul, abs_of_nonneg hθ.1]
    calc
      θ * |B / A| * |R| ≤ 1 * M * 2 := by gcongr; exact hθ.2
      _ = _ := by ring
  have hrsq : (θ * (B / A) * R) ^ 2 ≤ (2 * M) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hv : shearSize (κ * A) (κ * θ * B * R) ≤ 2 := by
    rw [shearSize, damped_shear_ratio hκ.ne' hA.ne']
    calc
      _ ≤ (κ * M) * (1 + (2 * M) ^ 2) := by gcongr
      _ = κ * speedConstant M := by unfold speedConstant; ring
      _ ≤ 2 := hspeed.trans (by norm_num)
  exact ⟨mul_pos hκ hA, hproj, ConeAlgebra.relaxed_cone_of_le_two hproj hv⟩

/-- With no axial shear and `0 < a ≤ 2 < p`, the relaxed condition holds. -/
theorem zero_axial_relaxed {a p q : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hp : 2 < p) :
    Relaxed a 0 p q := by
  have hproj : projection p q a 0 = p := by simp [projection]
  refine ⟨ha, hproj.symm ▸ hp, ?_⟩
  rw [show shearSize a 0 = a by simp [shearSize], hproj]
  exact ConeAlgebra.relaxed_cone_of_le_two hp ha2

/-- The convex interpolation `(1 - θ) a + θ · 4/5` between `0 < a ≤ 4/5` and `4/5` stays in
`(0, 4/5]`. -/
theorem convex_final_shear {a θ : ℝ} (ha : 0 < a) (ha4 : a ≤ 4 / 5)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    0 < (1 - θ) * a + θ * (4 / 5) ∧ (1 - θ) * a + θ * (4 / 5) ≤ 4 / 5 := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha4 hθ.1,
    mul_le_mul_of_nonneg_left ha4 (sub_nonneg.mpr hθ.2)]

/-! ## Physical cone coordinates -/

section Physical

variable {D : RadialDomain} (P : Profiles D)

/-- The radial shear component `a = -2 X ∂_X φ / φ`. -/
@[expose] noncomputable def shearA (p : Point) : ℝ := -2 * p.1 * radialPartial P.f p / P.f p
/-- The axial shear component `-2 X ∂_X U / E`, which is `-b_s`. -/
@[expose] noncomputable def shearB (p : Point) : ℝ := -2 * p.1 * radialPartial P.U p / P.E p

/-- The relaxed cone condition (4.21) at a point, for the shear of the profile and its coefficients
`p_s = (p₁, p₂)`. -/
@[expose] noncomputable def IsRelaxed (h : ℝ) (p : Point) : Prop :=
  Relaxed (shearA P p) (shearB P p) (ReferenceBounds.p1 P h p) (ReferenceBounds.p2 P h p)

/-- The logarithmic slope is `l = 1 - a / 2`. -/
theorem logSlope_eq_shear (p : Point) :
    ReferenceBounds.logSlope P p = 1 - shearA P p / 2 := by
  unfold ReferenceBounds.logSlope shearA
  ring

/-- Where `D_X U = 0`, `0 < a ≤ 2` and `p₁ > 2`, the profile is relaxed. -/
theorem zero_axial_relaxed_profile {h : ℝ} {p : Point} (ha : 0 < shearA P p)
    (ha2 : shearA P p ≤ 2) (hu : radialPartial P.U p = 0)
    (hp : 2 < ReferenceBounds.p1 P h p) : IsRelaxed P h p := by
  unfold IsRelaxed
  rw [show shearB P p = 0 by simp [shearB, hu]]
  exact zero_axial_relaxed ha ha2 hp

end Physical

/-! ## An exact barrier for the final constant-slope hold -/

/-- The weighted gap `X^{3/5} (g(X) - b)`, used as a barrier for the equation
`X g' + (3/5) g ≥ (3/5) b`. -/
noncomputable def weightedGap (g : ℝ → ℝ) (b X : ℝ) : ℝ :=
  Real.exp ((3 / 5 : ℝ) * Real.log X) * (g X - b)

/-- Barrier for `X g' + (3/5) g ≥ (3/5) b` on `[a, X]`: if `g(a) > b` then `g(X) > b`. -/
private theorem scalar_hold_barrier {g : ℝ → ℝ} {a X b : ℝ} (ha : 0 < a) (haX : a ≤ X)
    (hg : ∀ t ∈ Icc a X, DifferentiableAt ℝ g t)
    (heq : ∀ t ∈ Icc a X, (3 / 5 : ℝ) * b ≤ t * deriv g t + (3 / 5) * g t)
    (hinit : b < g a) : b < g X := by
  have hd (t : ℝ) (ht : t ∈ Icc a X) : HasDerivAt (weightedGap g b)
      (Real.exp ((3 / 5 : ℝ) * Real.log t) / t * (t * deriv g t + (3 / 5) * g t - (3 / 5) * b))
          t := by
    have ht0 := (ha.trans_le ht.1).ne'
    convert! (((Real.hasDerivAt_log ht0).const_mul (3 / 5 : ℝ)).exp).mul
      ((hg t ht).hasDerivAt.sub_const b) using 1
    field_simp; ring
  have hm : MonotoneOn (weightedGap g b) (Icc a X) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a X)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦
        mul_nonneg (div_nonneg (Real.exp_pos _).le (ha.trans_le (interior_subset ht).1).le)
          (sub_nonneg.mpr (heq t (interior_subset ht)))
  have hin : 0 < weightedGap g b a := mul_pos (Real.exp_pos _) (sub_pos.mpr hinit)
  have hout := hin.trans_le (hm ⟨le_rfl, haX⟩ ⟨haX, le_rfl⟩ haX)
  change 0 < Real.exp ((3 / 5 : ℝ) * Real.log X) * (g X - b) at hout
  exact sub_pos.mp (pos_of_mul_pos_right hout (Real.exp_pos _).le)

/-- On the final constant-slope interval `l = 3/5` with `S_q > 1` and `0 < L ≤ 1`, the lower bound
`p₁ > 2` propagates outward from `a ≥ 2`, as at the end of the proof of Proposition B.5. -/
theorem profile_hold_barrier {D : RadialDomain} (P : Profiles D) {h η a X : ℝ}
    (ha : 2 ≤ a) (haX : a ≤ X) (hL : 0 < NaturalAxisData.L h η)
    (hL1 : NaturalAxisData.L h η ≤ 1)
    (hmem : ∀ t ∈ Icc a X, (t, η) ∈ D.carrier)
    (hf : ∀ t ∈ Icc a X, 0 < P.f (t, η))
    (hl : ∀ t ∈ Icc a X, ReferenceBounds.logSlope P (t, η) = 3 / 5)
    (hs : ∀ t ∈ Icc a X, 1 < ReferenceBounds.sourceQ P h (t, η))
    (hinit : 2 < ReferenceBounds.p1 P h (a, η)) :
    2 < ReferenceBounds.p1 P h (X, η) := by
  apply scalar_hold_barrier (g := fun t ↦ ReferenceBounds.p1 P h (t, η))
    (by linarith : (0 : ℝ) < a) haX ?_ ?_ hinit
  · intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by linarith : (0 : ℝ) < a) ht.1
    have hlag := P.angularLag_smoothAt h (hmem t ht) htpos.ne' (P.H_ne_zero htpos.ne' (hf t ht).ne')
    exact ((contDiffAt_id.mul (hlag.comp t (contDiffAt_id.prodMk contDiffAt_const))).div_const
      (NaturalAxisData.L h η)).differentiableAt (by simp)
  · intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by linarith : (0 : ℝ) < a) ht.1
    have he := ReferenceBounds.p1_equation P (hmem t ht) htpos (hf t ht).ne' h
    rw [hl t ht] at he
    change _ = t * ReferenceBounds.sourceQ P h (t, η) / NaturalAxisData.L h η at he
    rw [he]
    apply (le_div_iff₀ hL).mpr
    have ht2 : 2 ≤ t := ha.trans ht.1
    have hst := hs t ht
    nlinarith

/-! ## The final hold source is derived from the axis model -/

open NaturalAxisCoefficients

/-- The jet vector with its first entry replaced by the normalized value 1. -/
noncomputable def holdVector (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![1, v 1, v 2, v 3, v 4]

/-- The remainder of the `Q` source on the final constant-slope interval, where the log slope of `φ`
is `-2/5`. -/
noncomputable def holdRemainder (h j σ η : ℝ) (v : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  ReferenceBounds.qRemainder h j σ (1, η) 1 (holdVector v) t (-2 / 5)

/-- The compact parameter space of the hold source: `η ∈ [-1, 1]` and a bounded jet vector. -/
abbrev HoldParameter (B : ℝ) := Icc (-1 : ℝ) 1 × ReferenceBounds.boundedJets B

/-- The hold remainder as a function on the compact parameter space. -/
noncomputable def holdModel (h j σ B : ℝ) (p : HoldParameter B) (t : ℝ) : ℝ :=
  holdRemainder h j σ p.1.val p.2.val t

/-- The hold model is jointly continuous. -/
private theorem holdModel_continuous (h j B : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun p : HoldParameter B × ℝ ↦ holdModel h j σ B p.1 p.2) := by
  let m : HoldParameter B × ℝ → ((Point × ℝ) × (Fin 5 → ℝ)) × (ℝ × ℝ) :=
    fun p ↦ ((((1, p.1.1.val), 1), holdVector p.1.2.val), (p.2, -2 / 5))
  have hvj (i : Fin 5) : Continuous (fun p : HoldParameter B × ℝ ↦ p.1.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have hv : Continuous (fun p : HoldParameter B × ℝ ↦ holdVector p.1.2.val) := by
    apply continuous_pi
    intro i
    fin_cases i
    exacts [continuous_const, hvj 1, hvj 2, hvj 3, hvj 4]
  have hm : Continuous m := by fun_prop
  simpa only [holdModel, holdRemainder, m, Function.comp_def] using
    (ReferenceBounds.qRemainder_continuous h j hσ).comp hm

/-- On `[-1, 1]` the axis profile satisfies `|U| ≤ 4001/1000`. -/
private theorem abs_U_le {h j η : ℝ} (hsmall : NaturalAxisData.SmallParameters h j)
    (hη : η ∈ Icc (-1 : ℝ) 1) : |NaturalAxisData.U j η| ≤ 4001 / 1000 :=
  calc
    _ ≤ |4 * η| + |j| := abs_add_le _ _
    _ = 4 * |η| + j := by rw [abs_mul, abs_of_pos hsmall.j_pos]; norm_num
    _ ≤ _ := by linarith [hsmall.j_le, abs_le.mpr hη]

/-- The constant part of the hold source exceeds `17/10`: `-(3/5) W - h (1 - 2ηU) > 1.7`. -/
private theorem hold_axis_source_lower {h j η : ℝ} (hsmall : NaturalAxisData.SmallParameters h j)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    (17 / 10 : ℝ) < -(3 / 5 : ℝ) * NaturalAxisData.W h j η -
      h * (1 - 2 * η * NaturalAxisData.U j η) := by
  have hW := NaturalAxisData.neg_W_lower_bound hsmall hη
  have hp : |η * NaturalAxisData.U j η| ≤ 4001 / 1000 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le.mpr hη) (abs_U_le hsmall hη) (abs_nonneg _) (by norm_num)).trans_eq
      (by ring)
  have hfac : 1 - 2 * η * NaturalAxisData.U j η ≤ 4501 / 500 := by grind
  have hm := mul_le_mul_of_nonneg_left hfac hsmall.h_pos.le
  have hh := mul_le_mul_of_nonneg_right hsmall.h_le (by norm_num : (0 : ℝ) ≤ 4501 / 500)
  linarith

/-- For large `Λ`, `L Λ χ + holdModel(1/Λ) > 5/4` uniformly on the compact parameter space. -/
private theorem holdModel_uniform_lower {h j σ : ℝ} (hsmall : NaturalAxisData.SmallParameters h j)
    (hσ : 0 < σ) (B : ℝ) :
    ∃ M > 0, ∀ Λ : ℝ, M ≤ Λ → ∀ p : HoldParameter B,
      (5 / 4 : ℝ) < NaturalAxisData.L h p.1.val * Λ * NaturalAxisData.chi h j σ p.1.val +
        holdModel h j σ B p (1 / Λ) := by
  have he : Continuous (fun p : HoldParameter B ↦ p.1.val) := by fun_prop
  have hL : Continuous (NaturalAxisData.L h) := by unfold NaturalAxisData.L; fun_prop
  have hcoef : Continuous (fun p : HoldParameter B ↦
      NaturalAxisData.L h p.1.val * NaturalAxisData.chi h j σ p.1.val) :=
    (hL.comp he).mul ((NaturalEntrance.chi_continuous h j hσ).comp he)
  have hbase : Continuous (fun p : HoldParameter B ↦ holdModel h j σ B p 0) := by
    simpa only [Function.comp_def, id_eq] using (holdModel_continuous h j B hσ).comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  obtain ⟨M0, hM0, habsorb⟩ := NaturalEntrance.compact_absorption _ _ hcoef hbase
    (fun p ↦ mul_nonneg (NaturalAxisData.L_pos hsmall p.1.property).le
      (NaturalAxisData.chi_bounds h j hσ p.1.val).1) (3 / 2 : ℝ) (by
        intro p hz
        have hchi :=
            (mul_eq_zero.mp hz).resolve_left (NaturalAxisData.L_pos hsmall p.1.property).ne'
        have hH := NaturalEntrance.chi_zero_imp_H_zero h j hσ hchi
        have hk := NaturalEntrance.gradient_zero_of_chi_zero h j hσ hchi
        have h0 : holdModel h j σ B p 0 = -(3 / 5 : ℝ) * NaturalAxisData.W h j p.1.val -
            h * (1 - 2 * p.1.val * NaturalAxisData.U j p.1.val) := by
          norm_num [holdModel, holdRemainder, holdVector, ReferenceBounds.qRemainder, hH, hk]
          ring
        linarith [hold_axis_source_lower hsmall p.1.property])
  obtain ⟨τ, hτ, hpert⟩ := NaturalEntrance.compact_small_perturbation _
    (holdModel_continuous h j B hσ) (by norm_num : (0 : ℝ) < 1 / 4)
  let M := max M0 (1 + 1 / τ)
  refine ⟨M, hM0.trans_le (le_max_left _ _), ?_⟩
  intro Λ hΛ p
  have hΛ0 : 0 < Λ := hM0.trans_le ((le_max_left _ _).trans hΛ)
  have hscale := (le_max_right M0 (1 + 1 / τ)).trans hΛ
  have hnorm : ‖1 / Λ‖ < τ := by
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hΛ0), div_lt_iff₀ hΛ0]
    have hm := (div_lt_iff₀ hτ).mp (show 1 / τ < Λ by linarith)
    nlinarith
  have hp := (abs_lt.mp (hpert p (1 / Λ) hnorm)).1
  have hm := habsorb Λ ((le_max_left _ _).trans hΛ) p
  nlinarith

/-- Gradient absorption on the final hold: for `Λ` large and jets within `B` of the axis model,
`S_q > 5/4`. -/
theorem hold_source_threshold {h j σ B : ℝ}
    (hsmall : NaturalAxisData.SmallParameters h j) (hσ : 0 < σ) (hB : 1 ≤ B) :
    ∃ M > 0, ∀ Λ : ℝ, M ≤ Λ → ∀ {D : RadialDomain} (P : Profiles D) (p : Point),
      p.2 ∈ Icc (-1 : ℝ) 1 → ReferenceBounds.logSlope P p = 3 / 5 →
      |Λ * (P.U p - NaturalAxisData.U j p.2)| ≤ B →
      |Λ * (P.Ubar p - NaturalAxisData.U j p.2)| ≤ B →
      |Λ * (average (parameterPartial P.U) p - 4)| ≤ B →
      |parameterPartial P.f p / P.f p - Λ * realGradient h j σ p.2| ≤ B →
      (5 / 4 : ℝ) < ReferenceBounds.sourceQ P h p := by
  obtain ⟨M, hM, hb⟩ := holdModel_uniform_lower hsmall hσ B
  refine ⟨M, hM, ?_⟩
  intro Λ hΛ D P p hη hl hu hv hvη hfη
  have hj := ReferenceBounds.qJets_bound P h j σ (zero_le_one.trans hB)
    (φ := 1) (by simpa only [abs_one] using hB) hu hv hvη hfη
  have hrad : p.1 * radialPartial P.f p / P.f p = (1 : ℝ) * 1 * (-2 / 5) / 1 := by
    unfold ReferenceBounds.logSlope at hl
    linarith
  have hvec : holdVector (ReferenceBounds.qJets P j σ h Λ 1 p) =
      ReferenceBounds.qJets P j σ h Λ 1 p := by rfl
  have hs := ReferenceBounds.sourceQ_model P h j σ (hM.trans_le hΛ).ne'
    (by norm_num : (1 / 8 : ℝ) ≤ 1) p hrad
  rw [← hvec] at hs
  rw [hs]
  exact hb Λ hΛ (⟨p.2, hη⟩, ⟨ReferenceBounds.qJets P j σ h Λ 1 p, hj⟩)

/-! ## Uniform transfer of field and history jets to the stocks -/

/-- The twelve values and first parameter derivatives from which the two stocks are computed. -/
abbrev StockJet := Fin 12 → ℝ

/-- The stock jet `(φ, U, M, ∂M, I, ∂I, J, ∂J, S, ∂S, Π, ∂Π)` of a profile at a point. -/
@[expose] noncomputable def stockJet {D : RadialDomain} (P : Profiles D) (p : Point) : StockJet :=
  ![P.f p, P.U p, P.M p, parameterPartial P.M p, P.I p, parameterPartial P.I p,
    P.J p, parameterPartial P.J p, P.S p, parameterPartial P.S p,
    P.pressure p, parameterPartial P.pressure p]

/-- The first stock `p₁` as a function of the stock jet. -/
noncomputable def stockOneMap (h : ℝ) (p : Point) (z : StockJet) : ℝ :=
  ActivationStocks.stockOne h p.1 p.2 (z 0) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7)

/-- The second stock `p₂` as a function of the stock jet. -/
noncomputable def stockTwoMap (h : ℝ) (p : Point) (z : StockJet) : ℝ :=
  ActivationStocks.stockTwo h p.1 p.2 (z 0) (z 1) (z 2) (z 3) (z 8) (z 9) (z 10) (z 11)

/-- Evaluated on the stock jet of a profile, the two maps give `p₁` and `p₂`. -/
theorem stockJet_coordinates {D : RadialDomain} (P : Profiles D) (h : ℝ)
    {p : Point} (hp : p ∈ D.carrier) (hX : 0 < p.1) (hf : P.f p ≠ 0) :
    stockOneMap h p (stockJet P p) = ReferenceBounds.p1 P h p ∧
      stockTwoMap h p (stockJet P p) = ReferenceBounds.p2 P h p := by
  constructor
  · exact (ActivationStocks.profileStockOne_eq P h hp hX.ne' hf).symm
  · have he := (ActivationStocks.profileStockTwo_eq P h hp hX).symm
    change stockTwoMap h p (stockJet P p) = p.1 * P.axialLag h p /
      (NaturalAxisData.L h p.2 * P.E p) at he
    rw [he]
    unfold ReferenceBounds.p2 ReferenceBounds.ns
    ring

/-- The closed ball of radius `B` in stock-jet space. -/
abbrev stockBall (B : ℝ) := Metric.closedBall (0 : StockJet) B

/-- Closed balls in stock-jet space are compact. -/
instance (B : ℝ) : CompactSpace (stockBall B) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

/-- The two stocks and the ratio `z₀ / w₀`, with the amplitude clipped below by `μ` so the map is
continuous everywhere. -/
noncomputable def clippedStockMap (h μ : ℝ) (p : Point) (z e : StockJet) : Fin 3 → ℝ :=
  let w := z + e
  let f := max μ (w 0)
  ![ActivationStocks.stockOne h p.1 p.2 f (w 2) (w 3) (w 4) (w 5) (w 6) (w 7),
    ActivationStocks.stockTwo h p.1 p.2 f (w 1) (w 2) (w 3) (w 8) (w 9) (w 10) (w 11),
    z 0 / f]

/-- The clipped stock map is continuous on a compact set of points at positive radius. -/
private theorem clippedStockMap_continuous {h j μ B : ℝ}
    (hsmall : NaturalAxisData.SmallParameters h j) (hμ : 0 < μ) {S : Set Point}
    (hX : ∀ p ∈ S, 0 < p.1) (hη : ∀ p ∈ S, p.2 ∈ Icc (-1 : ℝ) 1) :
    Continuous (fun q : (S × stockBall B) × StockJet ↦
      clippedStockMap h μ q.1.1.val q.1.2.val q.2) := by
  have hx : ∀ q : (S × stockBall B) × StockJet, q.1.1.val.1 ≠ 0 :=
    fun q ↦ (hX q.1.1.val q.1.1.property).ne'
  have hl : ∀ q : (S × stockBall B) × StockJet, NaturalAxisData.L h q.1.1.val.2 ≠ 0 :=
    fun q ↦ (NaturalAxisData.L_pos hsmall (hη q.1.1.val q.1.1.property)).ne'
  have hf : ∀ q : (S × stockBall B) × StockJet, max μ ((q.1.2.val + q.2) 0) ≠ 0 :=
    fun q ↦ (hμ.trans_le (le_max_left _ _)).ne'
  have hs : ∀ q : (S × stockBall B) × StockJet, Real.sqrt (2 * q.1.1.val.1) ≠ 0 :=
    fun q ↦ (Real.sqrt_pos.mpr (mul_pos (by norm_num) (hX q.1.1.val q.1.1.property))).ne'
  have hz : Continuous (fun q : (S × stockBall B) × StockJet ↦ q.1.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hz0 := (continuous_apply (0 : Fin 12)).comp hz
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun q : (S × stockBall B) × StockJet ↦
      ActivationStocks.stockOne h q.1.1.val.1 q.1.1.val.2 (max μ ((q.1.2.val + q.2) 0))
        ((q.1.2.val + q.2) 2) ((q.1.2.val + q.2) 3) ((q.1.2.val + q.2) 4)
        ((q.1.2.val + q.2) 5) ((q.1.2.val + q.2) 6) ((q.1.2.val + q.2) 7))
    unfold ActivationStocks.stockOne ActivationStocks.massFlux ActivationStocks.angularRemainder
    unfold NaturalAxisData.L NaturalAxisData.D NaturalAxisData.d
    fun_prop
        (disch :=
          first | exact hl | exact fun q ↦ mul_ne_zero (mul_ne_zero (by norm_num) (hx q)) (hf q))
  · change Continuous (fun q : (S × stockBall B) × StockJet ↦
      ActivationStocks.stockTwo h q.1.1.val.1 q.1.1.val.2 (max μ ((q.1.2.val + q.2) 0))
        ((q.1.2.val + q.2) 1) ((q.1.2.val + q.2) 2) ((q.1.2.val + q.2) 3)
        ((q.1.2.val + q.2) 8) ((q.1.2.val + q.2) 9) ((q.1.2.val + q.2) 10) ((q.1.2.val + q.2) 11))
    unfold ActivationStocks.stockTwo ActivationStocks.massFlux
    unfold NaturalAxisData.L NaturalAxisData.D NaturalAxisData.d NaturalAxisData.A
    fun_prop (disch := exact fun q ↦ mul_ne_zero (mul_ne_zero (hl q) (hs q)) (hf q))
  · change Continuous
      (fun q : (S × stockBall B) × StockJet ↦ q.1.2.val 0 / max μ ((q.1.2.val + q.2) 0))
    fun_prop (disch := exact hf)

/-- Uniform continuity of the stocks: stock jets within `τ` of a bounded jet with amplitude `≥ 2μ`
give stocks within `ε` and amplitude ratio within `ε` of 1. The threshold does not depend on the
reference member. -/
theorem uniform_stock_transfer {h j μ B ε : ℝ}
    (hsmall : NaturalAxisData.SmallParameters h j) (hμ : 0 < μ) (hε : 0 < ε)
    {S : Set Point} (hS : IsCompact S)
    (hX : ∀ p ∈ S, 0 < p.1) (hη : ∀ p ∈ S, p.2 ∈ Icc (-1 : ℝ) 1) :
    ∃ τ > 0, ∀ p ∈ S, ∀ z w : StockJet, ‖z‖ ≤ B → 2 * μ ≤ z 0 → ‖w - z‖ < τ →
      μ < w 0 ∧ |stockOneMap h p w - stockOneMap h p z| < ε ∧
        |stockTwoMap h p w - stockTwoMap h p z| < ε ∧ |z 0 / w 0 - 1| < ε := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨r, hr, hb⟩ := NaturalEntrance.compact_vector_perturbation
    (fun q : (S × stockBall B) × StockJet ↦ clippedStockMap h μ q.1.1.val q.1.2.val q.2)
    (clippedStockMap_continuous hsmall hμ hX hη) hε
  refine ⟨min r μ, lt_min hr hμ, ?_⟩
  intro p hp z w hz hz0 he
  have he0 : |w 0 - z 0| < μ := by
    have hh := norm_le_pi_norm (w - z) 0
    rw [Real.norm_eq_abs] at hh
    exact hh.trans_lt (he.trans_le (min_le_right _ _))
  have hw0 : μ < w 0 := by have hh := (abs_lt.mp he0).1; linarith
  have hzμ : μ ≤ z 0 := by linarith
  have hzmem : z ∈ Metric.closedBall (0 : StockJet) B := mem_closedBall_zero_iff.mpr hz
  have hh := hb (⟨p, hp⟩, ⟨z, hzmem⟩) (w - z) (he.trans_le (min_le_left _ _))
  have heq : z + (w - z) = w := by abel
  have hzero : z + (0 : StockJet) = z := add_zero _
  have hcoord (i : Fin 3) := (norm_le_pi_norm
    (clippedStockMap h μ p z (w - z) - clippedStockMap h μ p z 0) i).trans_lt hh
  refine ⟨hw0, ?_, ?_, ?_⟩
  · simpa only [clippedStockMap, heq, hzero, max_eq_right hw0.le, max_eq_right hzμ,
      Pi.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, stockOneMap] using hcoord 0
  · simpa only [clippedStockMap, heq, hzero, max_eq_right hw0.le, max_eq_right hzμ,
      Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, stockTwoMap] using
          hcoord 1
  · have hzn : z 0 ≠ 0 := (hμ.trans_le hzμ).ne'
    simpa only [clippedStockMap, heq, hzero, max_eq_right hw0.le, max_eq_right hzμ,
      Pi.sub_apply, Matrix.cons_val, Matrix.cons_val_zero, Real.norm_eq_abs, div_self hzn] using
          hcoord 2

/-! ## The five history rows follow from first parameter jets -/

open StressActivation

/-- The field jet `(φ, U, ∂_η φ, ∂_η U)`. -/
abbrev FieldJet := Fin 4 → ℝ

/-- The field jet of a profile at a point. -/
@[expose] noncomputable def fieldJet {D : RadialDomain} (P : Profiles D) (p : Point) : FieldJet :=
  ![P.f p, P.U p, parameterPartial P.f p, parameterPartial P.U p]

/-- The ten integrands of the five moment histories (4.15) and their parameter derivatives, as
polynomials in the field jet. -/
noncomputable def densityJet (X : ℝ) (z : FieldJet) : Fin 10 → ℝ :=
  ![z 1, z 3, 2 * X * z 0, 2 * X * z 2,
    z 1 * (2 * X * z 0), z 3 * (2 * X * z 0) + z 1 * (2 * X * z 2),
    z 1 ^ 2 - X * z 0 ^ 2, 2 * z 1 * z 3 - 2 * X * z 0 * z 2,
    z 0 ^ 2, 2 * z 0 * z 2]

/-- The density jet is continuous. -/
private theorem densityJet_continuous : Continuous (fun p : ℝ × FieldJet ↦ densityJet p.1 p.2) := by
  unfold densityJet
  repeat' apply Continuous.matrixVecCons
  all_goals fun_prop

/-- The slot of the density of a history row in the density jet. -/
noncomputable def valueIndex (r : HistoryRow) : Fin 10 :=
  HistoryRow.rec (motive := fun _ ↦ Fin 10) 0 2 4 6 8 r

/-- The slot of the parameter derivative of the density of a history row. -/
noncomputable def derivativeIndex (r : HistoryRow) : Fin 10 :=
  HistoryRow.rec (motive := fun _ ↦ Fin 10) 1 3 5 7 9 r

/-- The density jet contains the history densities. -/
private theorem densityJet_value {D : RadialDomain} (P : Profiles D) (r : HistoryRow) (p : Point) :
    densityJet p.1 (fieldJet P p) (valueIndex r) = profileDensity P r p := by
  cases r <;> rfl

/-- The density jet contains the parameter derivatives of the history densities. -/
private theorem densityJet_derivative {D : RadialDomain} (P : Profiles D) (r : HistoryRow)
    {p : Point} (hp : p ∈ D.carrier) :
    densityJet p.1 (fieldJet P p) (derivativeIndex r) =
        parameterPartial (profileDensity P r) p := by
  cases r with
  | mass => rfl
  | angular => exact (P.parameterPartial_H hp).symm
  | transport =>
    change _ = parameterPartial P.transportDensity p
    rw [P.parameterPartial_transportDensity hp, P.parameterPartial_H hp]
    rfl
  | energy => exact (P.parameterPartial_energyDensity hp).symm
  | pressure => exact (ReferenceBounds.parameterPartial_square P hp).symm

/-- `∂_η` of a history is the derivative of its initial value plus the integral of `∂_η` of its
density. -/
private theorem profileHistory_parameter_formula {D : RadialDomain} (P : Profiles D)
    (r : HistoryRow) {p : Point} (hp : p ∈ D.carrier) :
    parameterPartial (profileHistory P r) p = deriv (profileInitial P r) p.2 +
      primitive (parameterPartial (profileDensity P r)) p := by
  have h := parameterPartial_primitive D (profileDensity_smooth P r) hp
  cases r
  case pressure =>
    change parameterPartial P.pressure p = _
    rw [P.parameterPartial_pressure hp, parameterPartial_primitive D (P.f_smooth.pow 2) hp]
    rfl
  all_goals simp only [profileHistory, profileInitial, deriv_const, zero_add]; exact h

/-- The closed ball of radius `B` in field-jet space. -/
abbrev fieldBall (B : ℝ) := Metric.closedBall (0 : FieldJet) B

/-- Closed balls in field-jet space are compact. -/
instance (B : ℝ) : CompactSpace (fieldBall B) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

/-- The density jet is uniformly continuous on bounded field jets, uniformly for `X ∈ [0, 110]`. -/
private theorem uniform_density_transfer (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ X ∈ Icc (0 : ℝ) 110, ∀ z w : FieldJet,
      ‖z‖ ≤ B → ‖w - z‖ < τ → ‖densityJet X w - densityJet X z‖ < ε := by
  let G : ((Icc (0 : ℝ) 110) × fieldBall B) × FieldJet → Fin 10 → ℝ :=
    fun q ↦ densityJet q.1.1.val (q.1.2.val + q.2)
  have hc : Continuous G := by
    have hm : Continuous (fun q : ((Icc (0 : ℝ) 110) × fieldBall B) × FieldJet ↦
        (q.1.1.val, q.1.2.val + q.2)) := by fun_prop
    exact densityJet_continuous.comp hm
  obtain ⟨τ, hτ, hb⟩ := NaturalEntrance.compact_vector_perturbation G hc hε
  refine ⟨τ, hτ, ?_⟩
  intro X hX z w hz he
  have hz' : z ∈ Metric.closedBall (0 : FieldJet) B := mem_closedBall_zero_iff.mpr hz
  have hh := hb (⟨X, hX⟩, ⟨z, hz'⟩) (w - z) he
  have heq : z + (w - z) = w := by abel
  simpa only [G, heq, add_zero] using hh

/-- Integrals over `[0, X] ⊆ [0, 110]` of functions bounded by `K` are at most `110 K`. -/
private theorem integral_bounded_length {f : ℝ → ℝ} {X K : ℝ} (hX : X ∈ Icc (0 : ℝ) 110)
    (hK : 0 ≤ K) (hf : ∀ t ∈ Icc (0 : ℝ) X, |f t| ≤ K) :
    |∫ t in (0 : ℝ)..X, f t| ≤ 110 * K := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := X) (f := f)
    fun t ht ↦ hf t (Ioc_subset_Icc_self (uIoc_of_le hX.1 ▸ ht))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hX.1] at hb
  nlinarith [hX.2]

/-- First-jet closeness of the fields along `[0, X]` gives closeness of all five histories and their
first parameter derivatives, hence of the whole stock jet. -/
theorem field_to_stockJet_transfer (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ {D E : RadialDomain} (P : Profiles D) (Q : Profiles E),
      P.pressure0 = Q.pressure0 → ∀ p : Point, p ∈ D.carrier → p ∈ E.carrier →
      p.1 ∈ Icc (0 : ℝ) 110 →
      (∀ t ∈ Icc (0 : ℝ) p.1, ‖fieldJet Q (t, p.2)‖ ≤ B) →
      (∀ t ∈ Icc (0 : ℝ) p.1, ‖fieldJet P (t, p.2) - fieldJet Q (t, p.2)‖ < τ) →
      ‖stockJet P p - stockJet Q p‖ < ε := by
  obtain ⟨r, hr, hmap⟩ := uniform_density_transfer B (ε := ε / 111) (by positivity)
  refine ⟨min ε r, lt_min hε hr, ?_⟩
  intro D E P Q h0 p hp hq hX hB he
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) p.1) :
      ‖densityJet t (fieldJet P (t, p.2)) - densityJet t (fieldJet Q (t, p.2))‖ < ε / 111 :=
    hmap t ⟨ht.1, ht.2.trans hX.2⟩ _ _ (hB t ht) ((he t ht).trans_le (min_le_right _ _))
  have hhist (r : HistoryRow) :
      |profileHistory P r p - profileHistory Q r p| < ε ∧
      |parameterPartial (profileHistory P r) p - parameterPartial (profileHistory Q r) p| < ε := by
    have hi : profileInitial P r = profileInitial Q r := by cases r <;> first | rfl | exact h0
    constructor
    · rw [profileHistory_eq_initial_add_primitive, profileHistory_eq_initial_add_primitive, hi,
        add_sub_add_left_eq_sub]
      unfold primitive
      rw [← intervalIntegral.integral_sub
          (radial_slice_intervalIntegrable D (profileDensity_smooth P r) hp)
          (radial_slice_intervalIntegrable E (profileDensity_smooth Q r) hq)]
      refine (integral_bounded_length (K := ε / 111) hX (by positivity) fun t ht ↦ ?_).trans_lt
          (by linarith)
      have hh := (norm_le_pi_norm
        (densityJet t (fieldJet P (t, p.2)) - densityJet t (fieldJet Q (t, p.2)))
            (valueIndex r)).trans_lt (hd t ht)
      simpa only [Real.norm_eq_abs, Pi.sub_apply, densityJet_value P r (t, p.2),
        densityJet_value Q r (t, p.2)] using hh.le
    · rw [profileHistory_parameter_formula P r hp, profileHistory_parameter_formula Q r hq, hi,
        add_sub_add_left_eq_sub]
      unfold primitive
      rw [← intervalIntegral.integral_sub
          (radial_slice_intervalIntegrable D (parameterPartial_smooth D (profileDensity_smooth P r))
              hp)
          (radial_slice_intervalIntegrable E (parameterPartial_smooth E (profileDensity_smooth Q r))
              hq)]
      refine (integral_bounded_length (K := ε / 111) hX (by positivity) fun t ht ↦ ?_).trans_lt
          (by linarith)
      have htp := D.segment_mem hp (uIcc_of_le hX.1 ▸ ht)
      have htq := E.segment_mem hq (uIcc_of_le hX.1 ▸ ht)
      have hh := (norm_le_pi_norm
        (densityJet t (fieldJet P (t, p.2)) - densityJet t (fieldJet Q (t, p.2)))
            (derivativeIndex r)).trans_lt (hd t ht)
      simpa only [Real.norm_eq_abs, Pi.sub_apply, densityJet_derivative P r htp,
        densityJet_derivative Q r htq] using hh.le
  have hfield : ‖fieldJet P p - fieldJet Q p‖ < ε := by grind
  apply (pi_norm_lt_iff hε).2
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (norm_le_pi_norm (fieldJet P p - fieldJet Q p) 0).trans_lt hfield
  · exact (norm_le_pi_norm (fieldJet P p - fieldJet Q p) 1).trans_lt hfield
  exacts [(hhist .mass).1, (hhist .mass).2, (hhist .angular).1, (hhist .angular).2,
    (hhist .transport).1, (hhist .transport).2, (hhist .energy).1, (hhist .energy).2,
    (hhist .pressure).1, (hhist .pressure).2]

/-- A bounded first field jet and a bounded pressure datum give a uniform bound on the stock jet,
including both pressure entries. -/
theorem stockJet_uniform_bound {B B0 : ℝ} (hB : 0 ≤ B) (hB0 : 0 ≤ B0) :
    ∃ K > 0, ∀ {D : RadialDomain} (P : Profiles D) (p : Point), p ∈ D.carrier →
      p.1 ∈ Icc (0 : ℝ) 110 → |P.pressure0 p.2| ≤ B0 → |deriv P.pressure0 p.2| ≤ B0 →
      (∀ t ∈ Icc (0 : ℝ) p.1, ‖fieldJet P (t, p.2)‖ ≤ B) → ‖stockJet P p‖ ≤ K := by
  obtain ⟨K1, hK1⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall (0 : FieldJet) B)).exists_bound_of_continuousOn
    densityJet_continuous.continuousOn
  let K0 := max K1 0
  have hK0 : 0 ≤ K0 := le_max_right _ _
  have hb (X : ℝ) (hX : X ∈ Icc (0 : ℝ) 110) (z : FieldJet) (hz : ‖z‖ ≤ B) : ‖densityJet X z‖ ≤
      K0 :=
    (hK1 (X, z) ⟨hX, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz⟩).trans
      (le_max_left _ _)
  let K := 1 + B + B0 + 110 * K0
  have hK : 0 < K := by dsimp [K]; positivity
  have hBK : B ≤ K := by dsimp [K]; nlinarith
  have hHK : B0 + 110 * K0 ≤ K := by dsimp [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro D P p hp hX hp0 hp0' hfield
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) p.1) := hb t ⟨ht.1, ht.2.trans hX.2⟩ _ (hfield t ht)
  have hhist (r : HistoryRow) :
      |profileHistory P r p| ≤ K ∧ |parameterPartial (profileHistory P r) p| ≤ K := by
    have hini : |profileInitial P r p.2| ≤ B0 := by
      cases r <;> simpa only [profileInitial, abs_zero] using (by assumption)
    have hini' : |deriv (profileInitial P r) p.2| ≤ B0 := by
      cases r <;> simpa only [profileInitial, deriv_const, abs_zero] using (by assumption)
    have hv : |primitive (profileDensity P r) p| ≤ 110 * K0 := by
      apply integral_bounded_length hX hK0
      intro t ht
      have hh :=
          (norm_le_pi_norm (densityJet t (fieldJet P (t, p.2))) (valueIndex r)).trans (hd t ht)
      simpa only [Real.norm_eq_abs, densityJet_value P r (t, p.2)] using hh
    have he : |primitive (parameterPartial (profileDensity P r)) p| ≤ 110 * K0 := by
      apply integral_bounded_length hX hK0
      intro t ht
      have htp := D.segment_mem hp (uIcc_of_le hX.1 ▸ ht)
      have hh :=
          (norm_le_pi_norm (densityJet t (fieldJet P (t, p.2))) (derivativeIndex r)).trans (hd t ht)
      simpa only [Real.norm_eq_abs, densityJet_derivative P r htp] using hh
    constructor
    · rw [profileHistory_eq_initial_add_primitive]
      exact ((abs_add_le _ _).trans (add_le_add hini hv)).trans hHK
    · rw [profileHistory_parameter_formula P r hp]
      exact ((abs_add_le _ _).trans (add_le_add hini' he)).trans hHK
  have hpfield : ‖fieldJet P p‖ ≤ B := hfield p.1 ⟨hX.1, le_rfl⟩
  apply (pi_norm_le_iff_of_nonneg hK.le).2
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (norm_le_pi_norm (fieldJet P p) 0).trans (hpfield.trans hBK)
  · exact (norm_le_pi_norm (fieldJet P p) 1).trans (hpfield.trans hBK)
  exacts [(hhist .mass).1, (hhist .mass).2, (hhist .angular).1, (hhist .angular).2,
    (hhist .transport).1, (hhist .transport).2, (hhist .energy).1, (hhist .energy).2,
    (hhist .pressure).1, (hhist .pressure).2]

/-- On a compact set at positive radius, bounded stock jets with amplitude `≥ μ` have bounded
stocks. -/
theorem uniform_stock_bound {h j μ B : ℝ} (hsmall : NaturalAxisData.SmallParameters h j)
    (hμ : 0 < μ) {S : Set Point} (hS : IsCompact S)
    (hX : ∀ p ∈ S, 0 < p.1) (hη : ∀ p ∈ S, p.2 ∈ Icc (-1 : ℝ) 1) :
    ∃ M > 0, ∀ p ∈ S, ∀ z : StockJet, ‖z‖ ≤ B → μ ≤ z 0 →
      |stockOneMap h p z| ≤ M ∧ |stockTwoMap h p z| ≤ M := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hc : Continuous (fun q : S × stockBall B ↦ clippedStockMap h μ q.1.val q.2.val 0) := by
    simpa only [Function.comp_def, id_eq] using (clippedStockMap_continuous hsmall hμ hX hη).comp
      (continuous_id.prodMk (continuous_const (y := (0 : StockJet))))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨1 + |M|, by positivity, ?_⟩
  intro p hp z hz hf
  have hz' : z ∈ Metric.closedBall (0 : StockJet) B := mem_closedBall_zero_iff.mpr hz
  have hh := hM (⟨p, hp⟩, ⟨z, hz'⟩) (mem_univ _)
  have hh0 := (norm_le_pi_norm (clippedStockMap h μ p z 0) 0).trans hh
  have hh1 := (norm_le_pi_norm (clippedStockMap h μ p z 0) 1).trans hh
  constructor
  · have he : |stockOneMap h p z| ≤ M := by
      simpa only [clippedStockMap, add_zero, max_eq_right hf, Matrix.cons_val_zero,
        stockOneMap, Real.norm_eq_abs] using hh0
    linarith [le_abs_self M]
  · have he : |stockTwoMap h p z| ≤ M := by
      simpa only [clippedStockMap, add_zero, max_eq_right hf, Matrix.cons_val_one,
          Matrix.cons_val_zero, stockTwoMap, Real.norm_eq_abs] using hh1
    linarith [le_abs_self M]

/-! ## Uniform comparison constants from the concrete reference -/

/-- On the hold region, the reference coefficient satisfies `p_{1,r} ≥ (6/5) X`, the comparison in
the proof of Lemma B.4. -/
theorem reference_first_lower {h j σ Λ C δ : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} (E : NaturalEntrance.EntranceProfile d Λ C)
    (hΛ : 0 < Λ) (hδ : 0 < δ) (hδT : 2 * δ < ReferencePath.rampLimit)
    (hP0 : ContDiff ℝ ∞ P0) (hsmall : NaturalAxisData.SmallParameters h j)
    (hb : ReferenceBounds.ReferenceBoundsOnHold E.profile hΛ hδ hδT hP0)
    {p : Point} (hp : p ∈ ReferenceJetBounds.holdRegion) (hX : 0 < p.1) :
    (6 / 5 : ℝ) * p.1 ≤
        ReferenceBounds.p1 (ReferenceBounds.referenceProfiles E.profile hΛ hδ hδT hP0) h p := by
  let P := ReferenceBounds.referenceProfiles E.profile hΛ hδ hδT hP0
  let N := ReferencePath.Input.ofNatural hΛ E.profile.family
  have hL := NaturalAxisData.L_pos hsmall hp.2
  have hL1 := NaturalEntrance.L_le_one (NaturalAxisRange.ofSmall hsmall) p.2
  have hsource (t : ℝ) (ht : t ∈ Icc (0 : ℝ) p.1) :
      (12 / 5 : ℝ) ≤ ReferenceBounds.sourceQ P h (t, p.2) := by
    have hm := hb.source_lower (t, p.2) ⟨⟨ht.1, ht.2.trans hp.1.2⟩, hp.2⟩
    have hn : 0 ≤ (47 / 50 : ℝ) * NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) hΛ.le)
        (by unfold NaturalAxisData.chi; positivity)
    change _ < ReferenceBounds.sourceQ P h (t, p.2) at hm
    linarith
  have hlow := ReferenceBounds.p1_lower_from_source P
    (ReferenceBounds.reference_mem E.profile hΛ hp.1.1 hp.2) hX h hL
    (by norm_num : (0 : ℝ) ≤ 12 / 5)
    (fun t ht ↦
        N.refF_pos δ (ReferenceBounds.reference_mem E.profile hΛ (p := (t, p.2)) ht.1 hp.2) ht.1)
    (ReferenceBounds.reference_antitone E hΛ hδ hδT hP0 hX.le hp.2) hsource
  apply le_trans _ hlow
  apply (le_div_iff₀ (mul_pos (by norm_num) hL)).mpr
  nlinarith

/-- The first jet `(e^ℓ, e^ℓ ℓ')` of an exponential. -/
@[expose] noncomputable def expJet (p : ℝ × ℝ) : ℝ × ℝ := (Real.exp p.1, Real.exp p.1 * p.2)

/-- The exponential jet is uniformly continuous on bounded sets. -/
theorem expJet_uniform (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ z w : ℝ × ℝ, ‖z‖ ≤ B → ‖w - z‖ < τ → ‖expJet w - expJet z‖ < ε := by
  let : CompactSpace (Metric.closedBall (0 : ℝ × ℝ) B) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc :
      Continuous (fun q : Metric.closedBall (0 : ℝ × ℝ) B × (ℝ × ℝ) ↦ expJet (q.1.val + q.2)) :=
    (by unfold expJet; fun_prop : Continuous expJet).comp
        ((continuous_subtype_val.comp continuous_fst).add continuous_snd)
  obtain ⟨τ, hτ, hb⟩ := NaturalEntrance.compact_vector_perturbation _ hc hε
  refine ⟨τ, hτ, ?_⟩
  intro z w hz he
  have hz' : z ∈ Metric.closedBall (0 : ℝ × ℝ) B := mem_closedBall_zero_iff.mpr hz
  have hh := hb ⟨z, hz'⟩ (w - z) he
  simpa only [add_sub_cancel, add_zero] using hh

/-- Given the stock bound `M`, there are a tolerance `ε ≤ 1` and a damping `κ_* < 1` with
`ε (1 + 2M + M²) ≤ 1/8`, `κ_* M (1 + 4M²) ≤ 1`, and `κ_* M ≤ 4/5`. -/
theorem comparison_tolerances {M : ℝ} (hM : 0 ≤ M) :
    ∃ ε κstar : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < κstar ∧ κstar < 1 ∧
      ε * projectionConstant M ≤ 1 / 8 ∧
      κstar * speedConstant M ≤ 1 ∧ κstar * M ≤ 4 / 5 := by
  let ε := min 1 (1 / (8 * projectionConstant M))
  let κstar := 1 / (2 * (1 + speedConstant M + M))
  have hp : 0 < projectionConstant M := by unfold projectionConstant; positivity
  have hv := speedConstant_nonneg hM
  have hkden : 0 < 2 * (1 + speedConstant M + M) := by linarith
  have hk : 0 < κstar := one_div_pos.mpr hkden
  have hkeq : κstar * (2 * (1 + speedConstant M + M)) = 1 := by grind
  refine ⟨ε, κstar, lt_min zero_lt_one (one_div_pos.mpr (mul_pos (by norm_num) hp)),
    min_le_left _ _, hk, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hk.le hv, mul_nonneg hk.le hM]
  · have hh :=
      (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hp)).mp
        (min_le_right 1 (1 / (8 * projectionConstant M)))
    dsimp [ε]
    nlinarith
  · nlinarith [mul_nonneg hk.le hM]
  · nlinarith [mul_nonneg hk.le hv]

/-- The reference field jet on the hold region is bounded by `K + B + 6`. -/
theorem reference_fieldJet_bound {D : RadialDomain} (P : Profiles D)
    {h j σ Λ C B K : ℝ} (hsmall : NaturalAxisData.SmallParameters h j)
    (hΛ : 1 ≤ Λ) (hC : 1 ≤ C) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hj : ReferenceJetBounds.JetBounds h j σ Λ C B K P.f P.U)
    {p : Point} (hp : p ∈ ReferenceJetBounds.holdRegion) :
    ‖fieldJet P p‖ ≤ K + B + 6 := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hf : K / C ≤ K := (div_le_iff₀ hC0).mpr (by nlinarith)
  have hu := hj.axial_value p hp
  have huη := hj.axial_parameter p hp
  rw [abs_mul, abs_of_pos hΛ0] at hu huη
  have hdu : |P.U p - NaturalAxisData.U j p.2| ≤ B := by nlinarith
  have hduη : |parameterPartial P.U p - 4| ≤ B := by nlinarith
  have huabs : |P.U p| ≤ B + 5 := by
    linarith [abs_sub_abs_le_abs_sub (P.U p) (NaturalAxisData.U j p.2), abs_U_le hsmall hp.2]
  have hueabs : |parameterPartial P.U p| ≤ B + 4 := by grind
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K + B + 6)).2
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (hj.angular_value p hp).trans (hf.trans (by linarith))
  · exact huabs.trans (by linarith)
  · exact (hj.angular_parameter p hp).trans (hf.trans (by linarith))
  · exact hueabs.trans (by linarith)

/-- The pressure datum and its derivative are bounded on `[-1, 1]`. -/
theorem pressure_initial_bound {P0 : ℝ → ℝ} (hP0 : ContDiff ℝ ∞ P0) :
    ∃ B0 > 0, ∀ η ∈ Icc (-1 : ℝ) 1, |P0 η| ≤ B0 ∧ |deriv P0 η| ≤ B0 := by
  have hc : Continuous (fun η ↦ (P0 η, deriv P0 η)) :=
    hP0.continuous.prodMk (hP0.continuous_deriv (by simp))
  obtain ⟨B0, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨1 + |B0|, by positivity, ?_⟩
  intro η hη
  have hh := hb η hη
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hh
  exact ⟨hh.1.trans (by linarith [le_abs_self B0]), hh.2.trans (by linarith [le_abs_self B0])⟩

section ReferenceEndpoint

open ReferencePath
variable (N : ReferencePath.Input)

/-- The reference amplitude at the analytic endpoint is continuous in the parameter. -/
private theorem endpoint_field_continuous :
    ContinuousOn (fun η ↦ N.f (N.endpoint, η)) (Icc (-1 : ℝ) 1) := by
  intro η hη
  exact ((N.f_smooth.contDiffAt ((NaturalProfile.domain_isOpen N.scale).mem_nhds
    (ReferenceJetBounds.endpoint_mem N hη))).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

/-- The endpoint log jet `(log φ, ∂_η φ / φ)` at `X₀`. -/
@[expose] noncomputable def endpointLogJet (η : ℝ) : ℝ × ℝ :=
  (Real.log (N.f (N.endpoint, η)), parameterPartial N.f (N.endpoint, η) / N.f (N.endpoint, η))

/-- The endpoint log jet is bounded on `[-1, 1]`. -/
theorem endpointLogJet_bound : ∃ B0 ≥ 0, ∀ η ∈ Icc (-1 : ℝ) 1, ‖endpointLogJet N η‖ ≤ B0 := by
  have hpart : ContDiffOn ℝ ∞ (parameterPartial N.f) (NaturalProfile.domain N.scale) :=
    (N.f_smooth.fderiv_of_isOpen (NaturalProfile.domain_isOpen N.scale) (by simp)).clm_apply
        contDiffOn_const
  have hc : ContinuousOn (endpointLogJet N) (Icc (-1 : ℝ) 1) := by
    intro η hη
    have hm := ReferenceJetBounds.endpoint_mem N hη
    have hf :=
        (N.f_smooth.contDiffAt
          ((NaturalProfile.domain_isOpen N.scale).mem_nhds hm)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
    have hg :=
        (hpart.contDiffAt ((NaturalProfile.domain_isOpen N.scale).mem_nhds hm)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
    have hn := (N.endpoint_f_pos (original_interval_interior hη)).ne'
    exact ((hf.log hn).prodMk (hg.div hf hn)).continuousWithinAt
  obtain ⟨B0, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max B0 0, le_max_right _ _, fun η hη ↦ (hb η hη).trans (le_max_left _ _)⟩

/-- For short reference cutoffs, the reference amplitude beyond `X₀` has one positive lower bound
`2μ`. -/
theorem reference_positive_uniform :
    ∃ μ r : ℝ, 0 < μ ∧ 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ < r →
      ∀ p : Point, N.endpoint ≤ p.1 → p.2 ∈ Icc (-1 : ℝ) 1 → 2 * μ ≤ N.refF δ p := by
  obtain ⟨α, hα, hmin⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) isCompact_Icc
    (endpoint_field_continuous N) (fun η hη ↦ N.endpoint_f_pos (original_interval_interior hη))
  obtain ⟨r, hr, hb⟩ := N.ref_relative_error_jet_close isCompact_Icc original_interval_interior 0
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨α / 4, r, by positivity, hr, ?_⟩
  intro δ hδ hδr p hx hη
  have hh := hb δ hδ hδr p.1 hx p.2 hη
  rw [iteratedDeriv_zero] at hh
  have hp := N.endpoint_f_pos (original_interval_interior hη)
  have hl : (1 / 2 : ℝ) < N.refF δ p / N.f (N.endpoint, p.2) := by
    have hs := (abs_lt.mp hh).1
    change _ < N.refF δ p / N.f (N.endpoint, p.2) - 1 at hs
    linarith
  have hf := (lt_div_iff₀ hp).mp hl
  have hm := hmin p.2 hη
  linarith

/-- For short reference cutoffs, the transition control holds and the log gradient of the reference
amplitude stays within `ε_L` of its endpoint value. -/
theorem reference_endpoint_control {εU εF εL : ℝ} (hU : 0 < εU) (hF : 0 < εF) (hL : 0 < εL) :
    ∃ r > 0, ∀ δ : ℝ, 0 < δ → δ < r →
      ReferenceJetBounds.TransitionControl N δ εU εF ∧
      ∀ p : Point, N.endpoint ≤ p.1 → p.2 ∈ Icc (-1 : ℝ) 1 →
        |parameterPartial (N.refF δ) p / N.refF δ p -
          parameterPartial N.f (N.endpoint, p.2) / N.f (N.endpoint, p.2)| < εL := by
  obtain ⟨r0, hr0, hc⟩ := ReferenceJetBounds.exists_transition_control N hU hF
  obtain ⟨r1, hr1, hl⟩ := N.ref_log_error_jet_close isCompact_Icc original_interval_interior 1 hL
  refine ⟨min r0 r1, lt_min hr0 hr1, ?_⟩
  intro δ hδ hr
  have ht := hc δ hδ (hr.trans_le (min_le_left _ _))
  refine ⟨ht, ?_⟩
  intro p hx hη
  have hp := ReferenceJetBounds.reference_mem N (N.endpoint_pos.le.trans hx) hη
  have hpn := ReferenceJetBounds.endpoint_mem N hη
  have hh := hl δ hδ (hr.trans_le (min_le_right _ _)) p.1 hx p.2 hη
  rw [ReferenceJetBounds.first_log_difference
    ((N.refF_smooth hδ ht.length_bound).contDiffAt (N.radialDomain.isOpen.mem_nhds hp))
    (N.f_smooth.contDiffAt ((NaturalProfile.domain_isOpen N.scale).mem_nhds hpn))
    (N.refF_pos δ hp (N.endpoint_pos.le.trans hx)).ne'
    (N.endpoint_f_pos (original_interval_interior hη)).ne'] at hh
  exact hh

end ReferenceEndpoint

end NavierStokes.ActivationContinuation
