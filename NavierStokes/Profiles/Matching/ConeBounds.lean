/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Matching.DebtBounds
public import NavierStokes.Profiles.Outgoing.Cones.EntranceCone

/-!
# The relaxed cone along the shape transition

After the first activation, the transition (B.34) interpolates `log E` from the incoming log-shape
`ℓᵢ` to the target `log f`, `f = (1 + η²)⁻¹`, over the logarithmic length `T_sh` of (B.33). The
source stays larger than `5/4` along that transition and the barrier `D_X p₁ = X Sq/L - ℓ p₁` keeps
`p₁ > 2`, so the relaxed cone holds up to the restoration patch of Proposition B.8. The large
natural parameter gradient is kept in the growing term `Λ(1 - θ) L χ` rather than bounded by a
constant. The choices of Remark B.9 are then fixed in the order (B.40) and stored in a
`PreparedWitness`.

## Main definitions

* `PreparedBounds`: the quantitative inputs for the shape and repair regions.
* `PreparedWitness`: the chosen entrance profile and continuation.

## Main results

* `PreparedBounds.shape_relaxed`: the assembled profiles are relaxed on the shape interval. The
  proof shows `Sq > 5/4` along the interpolation (B.34) for all large `Λ`, and a barrier argument
  keeps `p₁ > 2`.
* `preparedWitness_exists`: the choices of (B.40) give a prepared witness.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section B.7: the transition (B.34) under the relaxed cone, and the order of choices (B.40) of
  Remark B.9.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokes.MatchingConeBounds

open ProfileHistories NaturalAxisData


/-- At the reference fields the transition source exceeds `8/5`: for `ℓ ≥ 11/20` and `θ ∈ [0, 1]`,
`-W ℓ - h(1 - 2ηU) + θ H (-(log f)′) > 8/5`, since `-W` is close to `-W* > 2.8` and `h`, `j` are
small. -/
private theorem shape_axis_lower {h j eta ell theta : ℝ}
    (hs : SmallParameters h j) (hη : eta ∈ Icc (-1 : ℝ) 1)
    (hl : 11 / 20 ≤ ell) (ht : theta ∈ Icc (0 : ℝ) 1) :
    (8 / 5 : ℝ) < -W h j eta * ell - h * (1 - 2 * eta * U j eta) +
      theta * H h j eta * OutgoingEntranceCone.shapeGradient eta := by
  have heta : |eta| ≤ 1 := abs_le.mpr hη
  have hd0 := d_nonneg hη
  have hd1 : d eta ≤ 1 := by unfold d; nlinarith [sq_nonneg eta]
  have hD := D_pos hs
  have hu : |U j eta| ≤ 4001 / 1000 := by
    calc
      _ ≤ |4 * eta| + |j| := abs_add_le _ _
      _ = 4 * |eta| + j := by rw [abs_mul, abs_of_pos hs.j_pos]; norm_num
      _ ≤ _ := by linarith [hs.j_le]
  have hup : |eta * U j eta| ≤ 4001 / 1000 := by cega
  have hterm : h * (1 - 2 * eta * U j eta) ≤ 4501 / 500000 := by
    have he : 1 - 2 * eta * U j eta ≤ 4501 / 500 := by grind
    have h1 := mul_le_mul_of_nonneg_left he hs.h_pos.le
    have h2 := mul_le_mul_of_nonneg_right hs.h_le (by norm_num : (0 : ℝ) ≤ 4501 / 500)
    linarith
  have hgabs : |OutgoingEntranceCone.shapeGradient eta| ≤ 2 :=
    (OutgoingEntranceCone.abs_shapeGradient_le eta).trans (by linarith)
  have hget : 0 ≤ eta * OutgoingEntranceCone.shapeGradient eta :=
    (sq_nonneg eta).trans (OutgoingEntranceCone.eta_shapeGradient_bounds heta).1
  have hmain : 0 ≤ (D h + 4 * d eta) * (eta * OutgoingEntranceCone.shapeGradient eta) :=
    mul_nonneg (by positivity) hget
  have hdj : 0 ≤ d eta * j := mul_nonneg hd0 hs.j_pos.le
  have hdj1 : d eta * j ≤ 1 / 1000 :=
    (mul_le_of_le_one_left hs.j_pos.le hd1).trans hs.j_le
  have herr : -(1 / 500 : ℝ) ≤ d eta * j * OutgoingEntranceCone.shapeGradient eta := by
    have hm := mul_le_mul_of_nonneg_left (abs_le.mp hgabs).1 hdj
    nlinarith
  have hid : H h j eta * OutgoingEntranceCone.shapeGradient eta =
      (D h + 4 * d eta) * (eta * OutgoingEntranceCone.shapeGradient eta) +
        d eta * j * OutgoingEntranceCone.shapeGradient eta := by
    unfold H U
    ring
  have hH : -(1 / 500 : ℝ) ≤ H h j eta * OutgoingEntranceCone.shapeGradient eta := by linarith
  have htheta : -(1 / 500 : ℝ) ≤ theta * H h j eta * OutgoingEntranceCone.shapeGradient eta := by
    cas
  have hW := neg_W_lower_bound hs hη
  have hbase : (2991 / 1000 : ℝ) * (11 / 20) ≤ -W h j eta * ell :=
    mul_le_mul hW hl (by norm_num) (by linarith)
  linarith

/-- The transition source with every field perturbed at order `t = 1/Λ` by the scaled jet `v`, minus
the large growing term `Λ(1 - θ) L χ`. At `t = 0` it is the reference source of `shape_axis_lower`.
-/
noncomputable def shapeRemainder (h j sigma eta theta ell : ℝ) (v : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  let Wc := W h j eta - t * (2 * D h * eta * v 2 + d eta * v 3)
  let Uc := U j eta + t * v 1
  let Hc := H h j eta + t * d eta * v 1
  show ℝ from -Wc * ell - h * (1 - 2 * eta * Uc) + theta * Hc *
      OutgoingEntranceCone.shapeGradient eta -
    (1 - theta) * (Hc * v 4 + d eta * v 1 * NaturalAxisCoefficients.realGradient h j sigma eta)

/-- The compact parameter set of the shape estimate: `η ∈ [-1, 1]`, the mixing weight `θ ∈ [0, 1]`,
the logarithmic slope `ℓ ∈ [11/20, 13/20]` of (B.34), and a jet vector bounded by `B`. -/
abbrev ShapeParameter (B : ℝ) :=
  Icc (-1 : ℝ) 1 × (Icc (0 : ℝ) 1 × (Icc (11 / 20 : ℝ) (13 / 20) × ReferenceBounds.boundedJets B))

/-- `shapeRemainder` read as a function on the compact set `ShapeParameter B`. -/
noncomputable def shapeModel (h j sigma B : ℝ) (p : ShapeParameter B) (t : ℝ) : ℝ :=
  shapeRemainder h j sigma p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val t

/-- Uniformly on the compact parameter set, `Λ (1 - θ) L χ + shapeModel(1/Λ) > 5/4` once `Λ` is
large: where `(1 - θ) L χ` vanishes the unperturbed model exceeds `3/2` by `shape_axis_lower`,
nearby the remainder is close to that value, and elsewhere the growing term wins. -/
private theorem shapeModel_uniform_lower {h j sigma : ℝ} (hs : SmallParameters h j)
    (hsigma : 0 < sigma) (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ Λ : ℝ, M ≤ Λ → ∀ p : ShapeParameter B,
      (5 / 4 : ℝ) < Λ * ((1 - p.2.1.val) * L h p.1.val * chi h j sigma p.1.val) +
        shapeModel h j sigma B p (1 / Λ) := by
  have hmod : Continuous (fun p : ShapeParameter B × ℝ ↦ shapeModel h j sigma B p.1 p.2) := by
    have hg := NaturalEntrance.realGradient_continuous h j hsigma
    have hs := OutgoingEntranceCone.shapeGradient_contDiff.continuous
    have he : Continuous (fun p : ShapeParameter B × ℝ ↦ p.1.1.val) := by fun_prop
    have hv (i : Fin 5) : Continuous (fun p : ShapeParameter B × ℝ ↦ p.1.2.2.2.val i) :=
      (continuous_apply i).comp (by fun_prop)
    have hgc := hg.comp he
    have hsc := hs.comp he
    dsimp only [shapeModel, shapeRemainder, W, H, U, D, d]
    fun_prop
  have hcoef : Continuous (fun p : ShapeParameter B ↦
      (1 - p.2.1.val) * L h p.1.val * chi h j sigma p.1.val) := by
    have hc := NaturalEntrance.chi_continuous h j hsigma
    unfold L
    fun_prop
  have hbase : Continuous (fun p : ShapeParameter B ↦ shapeModel h j sigma B p 0) := by fun_prop
  obtain ⟨M0, hM0, hmain⟩ := NaturalEntrance.compact_absorption _ _ hcoef hbase
    (fun p ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr p.2.1.property.2)
      (L_pos hs p.1.property).le) (NaturalAxisData.chi_bounds h j hsigma p.1.val).1)
    (3 / 2 : ℝ) fun p hz ↦ by
      have ha := shape_axis_lower hs p.1.property p.2.2.1.property.1 p.2.1.property
      rcases mul_eq_zero.mp hz with hleft | hc
      · have ht := (mul_eq_zero.mp hleft).resolve_right (L_pos hs p.1.property).ne'
        simp only [shapeModel, shapeRemainder, show p.2.1.val = 1 by linarith, zero_mul, sub_zero,
          add_zero, sub_self, one_mul] at ha ⊢
        linarith
      · have hH := NaturalEntrance.chi_zero_imp_H_zero h j hsigma hc
        have hg := NaturalEntrance.gradient_zero_of_chi_zero h j hsigma hc
        simp only [shapeModel, shapeRemainder, zero_mul, mul_zero, sub_zero, add_zero, hH, hg]
        simp only [hH, mul_zero, zero_mul, add_zero] at ha
        linarith
  obtain ⟨tau, htau, hpert⟩ := NaturalEntrance.compact_small_perturbation _
    hmod (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨max M0 (1 + 1 / tau), hM0.trans_le (le_max_left _ _), ?_⟩
  intro Λ hΛ p
  have hΛp : 0 < Λ := hM0.trans_le ((le_max_left _ _).trans hΛ)
  have ht : ‖(1 / Λ : ℝ)‖ < tau := by
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hΛp), div_lt_iff₀ hΛp]
    have hm := (div_lt_iff₀ htau).mp (show 1 / tau < Λ by
      have := (le_max_right M0 (1 + 1 / tau)).trans hΛ
      linarith)
    nlinarith
  have he := (abs_lt.mp (hpert p (1 / Λ) ht)).1
  have hm := hmain Λ ((le_max_left _ _).trans hΛ) p
  linarith

/-- The scaled field errors entering the source: `(1, Λ(U - Uⱼ), Λ(Ū - Uⱼ), Λ(⟨∂η U⟩ - 4), g)`,
where `g` is the error in the parameter gradient. -/
noncomputable def shapeJet {D : RadialDomain} (P : Profiles D) (_h j Λ g : ℝ)
    (p : Point) : Fin 5 → ℝ :=
  ![1, Λ * (P.U p - U j p.2), Λ * (P.Ubar p - U j p.2),
    Λ * (average (parameterPartial P.U) p - 4), g]

/-- When the logarithmic slope is `ℓ` and `∂η f / f` is the convex combination of the old natural
gradient and the target `-(log f)′`, the source `Sq` splits as `Λ(1 - θ) L χ + shapeRemainder(1/Λ)`.
-/
private theorem shapeSource_identity {D : RadialDomain} (P : Profiles D)
    (h j sigma Λ theta ell g : ℝ) (hΛ : Λ ≠ 0) (p : Point)
    (hl : ReferenceBounds.logSlope P p = ell)
    (hg : parameterPartial P.f p / P.f p =
      (1 - theta) * (Λ * NaturalAxisCoefficients.realGradient h j sigma p.2 + g) -
        theta * OutgoingEntranceCone.shapeGradient p.2) :
    ReferenceBounds.sourceQ P h p =
      Λ * ((1 - theta) * L h p.2 * chi h j sigma p.2) +
        shapeRemainder h j sigma p.2 theta ell (shapeJet P h j Λ g p) (1 / Λ) := by
  have hU : U j p.2 + (1 / Λ) * (Λ * (P.U p - U j p.2)) = P.U p := by grind
  have hW : W h j p.2 - (1 / Λ) *
      (2 * NaturalAxisData.D h * p.2 * (Λ * (P.Ubar p - U j p.2)) +
        d p.2 * (Λ * (average (parameterPartial P.U) p - 4))) = P.W h p := by
    unfold W U Profiles.W NaturalAxisData.D d StressAlgebra.axialExponent
        StressAlgebra.coordinateFactor
    field_simp; ring
  have hH : H h j p.2 + (1 / Λ) * d p.2 * (Λ * (P.U p - U j p.2)) =
      NaturalAxisData.D h * p.2 + d p.2 * P.U p := by
    unfold H
    field_simp; ring
  rw [ReferenceBounds.sourceQ, hl, hg]
  simp only [shapeRemainder, shapeJet, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, hU, hW, hH]
  have hid := NaturalProfile.gradient_identity h j sigma p.2
  unfold H at hid
  dsimp only [StressAlgebra.axialExponent, StressAlgebra.coordinateFactor, NaturalAxisData.D, d]
      at *
  linear_combination -(1 - theta) * Λ * hid

/-- Along the convex interpolation (B.34) of the old and target parameter gradients, `Sq > 5/4` for
all large `Λ`, assuming only that the low-order scaled field errors are bounded by `B`. -/
private theorem shape_source_threshold {h j sigma B : ℝ}
    (hs : SmallParameters h j) (hsigma : 0 < sigma) :
    ∃ M : ℝ, 0 < M ∧ ∀ Λ : ℝ, M ≤ Λ →
      ∀ {D : RadialDomain} (P : Profiles D) (p : Point) (theta ell g : ℝ),
      p.2 ∈ Icc (-1 : ℝ) 1 → theta ∈ Icc (0 : ℝ) 1 → ell ∈ Icc (11 / 20 : ℝ) (13 / 20) →
      ReferenceBounds.logSlope P p = ell →
      parameterPartial P.f p / P.f p =
        (1 - theta) * (Λ * NaturalAxisCoefficients.realGradient h j sigma p.2 + g) -
          theta * OutgoingEntranceCone.shapeGradient p.2 →
      |Λ * (P.U p - U j p.2)| ≤ B → |Λ * (P.Ubar p - U j p.2)| ≤ B →
      |Λ * (average (parameterPartial P.U) p - 4)| ≤ B → |g| ≤ B →
      (5 / 4 : ℝ) < ReferenceBounds.sourceQ P h p := by
  obtain ⟨B', hB, hBB'⟩ : ∃ B', 1 ≤ B' ∧ B ≤ B' := ⟨max B 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨M, hM, hm⟩ := shapeModel_uniform_lower hs hsigma B'
  refine ⟨M, hM, ?_⟩
  intro Λ hΛ D P p theta ell g hη ht hl hle hg hu hv hvη hgb
  have hj : shapeJet P h j Λ g p ∈ ReferenceBounds.boundedJets B' := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)]
    intro i
    fin_cases i
    · simpa [shapeJet] using hB
    · simpa [shapeJet, Real.norm_eq_abs, abs_mul] using hu.trans hBB'
    · simpa [shapeJet, Real.norm_eq_abs, abs_mul] using hv.trans hBB'
    · simpa [shapeJet, Real.norm_eq_abs, abs_mul] using hvη.trans hBB'
    · simpa [shapeJet, Real.norm_eq_abs] using hgb.trans hBB'
  rw [shapeSource_identity P h j sigma Λ theta ell g (hM.trans_le hΛ).ne' p hle hg]
  exact hm Λ hΛ (⟨p.2, hη⟩, ⟨theta, ht⟩, ⟨ell, hl⟩, ⟨shapeJet P h j Λ g p, hj⟩)

/-- The quantity `∫ Sq dX - 2 L H` whose monotonicity carries the barrier for `p₁`. -/
private noncomputable def angularGap {D : RadialDomain} (P : Profiles D) (h eta X : ℝ) : ℝ :=
  primitive (P.angularSource h) (X, eta) - 2 * L h eta * P.H (X, eta)

/-- Barrier with a variable logarithmic slope: if `ℓ ≤ 1`, `Sq > 1` on `[a, X]` and `p₁(a) > 2`,
then `p₁(X) > 2`. This is the barrier `D_X p₁ = X Sq/L - ℓ p₁ > 0` at `p₁ = 2` that follows
(B.34). -/
private theorem angular_barrier {D : RadialDomain} (P : Profiles D) {h eta a X : ℝ}
    (ha : 2 ≤ a) (haX : a ≤ X) (hL : 0 < L h eta) (hL1 : L h eta ≤ 1)
    (hmem : ∀ s ∈ Icc a X, (s, eta) ∈ D.carrier)
    (hf : ∀ s ∈ Icc a X, 0 < P.f (s, eta))
    (hl : ∀ s ∈ Icc a X, ReferenceBounds.logSlope P (s, eta) ≤ 1)
    (hq : ∀ s ∈ Icc a X, 1 < ReferenceBounds.sourceQ P h (s, eta))
    (hinit : 2 < ReferenceBounds.p1 P h (a, eta)) :
    2 < ReferenceBounds.p1 P h (X, eta) := by
  have hspos (s : ℝ) (hs : s ∈ Icc a X) : 0 < s := lt_of_lt_of_le (by linarith) hs.1
  have hHpos (s : ℝ) (hs : s ∈ Icc a X) : 0 < P.H (s, eta) := by
    change 0 < 2 * s * P.f (s, eta)
    exact mul_pos (mul_pos (by norm_num) (hspos s hs)) (hf s hs)
  have hder (s : ℝ) (hs : s ∈ Icc a X) :
      0 ≤ P.angularSource h (s, eta) - 2 * L h eta * radialPartial P.H (s, eta) := by
    have hdot : s * radialPartial P.H (s, eta) =
        P.H (s, eta) * ReferenceBounds.logSlope P (s, eta) := by
      rw [ReferenceBounds.H_radialPartial P (hmem s hs)]
      unfold Profiles.H ReferenceBounds.logSlope
      dsimp only
      field_simp [(hf s hs).ne']
    have he := ReferenceBounds.angularSource_eq P (hmem s hs) (hf s hs).ne' h
    have hterm : 2 * L h eta * ReferenceBounds.logSlope P (s, eta) ≤ 2 := by
      have hh := mul_le_mul_of_nonneg_left (hl s hs) (show 0 ≤ 2 * L h eta by positivity)
      nlinarith
    have hsq : 2 < s * ReferenceBounds.sourceQ P h (s, eta) := by
      have hh := mul_lt_mul_of_pos_left (hq s hs) (hspos s hs)
      linarith [hs.1]
    have hprod : 0 ≤ P.H (s, eta) *
        (s * ReferenceBounds.sourceQ P h (s, eta) - 2 * L h eta *
            ReferenceBounds.logSlope P (s, eta)) :=
      mul_nonneg (hHpos s hs).le (by linarith)
    rw [he]
    nlinarith [hspos s hs]
  have hgap {s : ℝ} (hs : s ∈ Icc a X) : HasDerivAt (angularGap P h eta)
      (P.angularSource h (s, eta) - 2 * L h eta * radialPartial P.H (s, eta)) s :=
    (primitive_hasDerivAt D (P.angularSource_smooth h) (hmem s hs)).sub
      ((radialPartial_hasDerivAt D P.H_smooth (hmem s hs)).const_mul (2 * L h eta))
  have hm : MonotoneOn (angularGap P h eta) (Icc a X) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a X)
      (fun s hs ↦ (hgap hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hgap (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hder s (interior_subset hs))
  have hini : 0 < angularGap P h eta a := by
    rw [ReferenceBounds.p1_primitive P (hspos a ⟨le_rfl, haX⟩).ne' h] at hinit
    have hi := (lt_div_iff₀ (mul_pos hL (hHpos a ⟨le_rfl, haX⟩))).mp hinit
    unfold angularGap
    nlinarith
  have hout : 0 < angularGap P h eta X := hini.trans_le (hm ⟨le_rfl, haX⟩ ⟨haX, le_rfl⟩ haX)
  rw [ReferenceBounds.p1_primitive P (hspos X ⟨haX, le_rfl⟩).ne' h]
  apply (lt_div_iff₀ (mul_pos hL (hHpos X ⟨haX, le_rfl⟩))).mpr
  unfold angularGap at hout
  nlinarith

section IncomingBounds

variable {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A)

/-- The seed axial velocity after the first activation stays within `K_n/Λ + ε` of `Uⱼ` in each
`η`-derivative of order `n ≤ N`; this is the axial bound (B.32). -/
private theorem seedU_error_jets {N : ℕ} {eps X eta : ℝ}
    (hc : MatchingDebtBounds.SmallControl c N eps) (heps : 0 ≤ eps)
    (hX : 0 ≤ X) (hη : eta ∈ Icc (-1 : ℝ) 1) {n : ℕ} (hn : n ≤ N) :
    |iteratedDeriv n (fun e ↦ c.seedU (X, e) - U A.j e) eta| ≤
      ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 n / A.scale + eps := by
  have hηJ := NaturalAxisCoefficients.original_interval_interior hη
  have hUstar : ContDiff ℝ ∞ (U A.j) := (contDiff_const.mul contDiff_id).add contDiff_const
  by_cases hx : X ≤ c.reference.radius0
  · have hxn : X ≤ 4 / A.scale := hx
    have hY : A.scale * X ∈ Ioo (-20 : ℝ) 20 := by
      have hb := (le_div_iff₀ A.scale_pos).mp hxn
      constructor <;> nlinarith [mul_nonneg A.scale_pos.le hX]
    have he : (fun e ↦ c.seedU (X, e) - U A.j e) =
        (fun e ↦ A.natural.profile.family.U (X, e) - U A.j e) := by
      funext e
      rw [(c.seed_initial (p := (X, e)) hxn).2]
    rw [he, TransitionRamp.naturalU_error_jet A.preparation.inputs A.natural.profile hY hηJ n,
      abs_mul, abs_of_pos (one_div_pos.mpr A.scale_pos)]
    have hY5 : |A.scale * X| ≤ 5 := by
      rw [abs_of_nonneg (mul_nonneg A.scale_pos.le hX)]
      have hb := (le_div_iff₀ A.scale_pos).mp hxn
      nlinarith
    have hb := (ReferenceJetBounds.coefficient_jet_bound A.preparation.inputs.coefficients
      A.natural.profile.coefficients A.natural.profile.norm_ball 0 n (p := (A.scale * X, eta))
          hY5).2
    have hh := mul_le_mul_of_nonneg_left hb (one_div_nonneg.mpr A.scale_pos.le)
    calc
      _ ≤ (1 / A.scale) * ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 n := hh
      _ ≤ _ := by simpa only [one_div_mul_eq_div] using le_add_of_nonneg_right heps
  · have hxR : c.reference.radius0 < X := lt_of_not_ge hx
    have hy : 0 ≤ c.reference.logTime X :=
      Real.log_nonneg ((one_le_div c.reference.radius0_pos).mpr hxR.le)
    have he : (fun e ↦ c.seedU (X, e)) =
        fun e ↦ c.reference.axialVelocity c.activationTime c.kappa c.axialWidth
            (c.reference.logTime X, e) := by
      funext e
      exact ite_eq_right hx
    have hp : (X, eta) ∈ A.referenceInput.radialDomain.carrier :=
      ⟨lt_of_lt_of_le (by norm_num) (mul_nonneg A.scale_pos.le hX), hηJ⟩
    have hseed : ContDiffAt ℝ ∞ (fun e ↦ c.seedU (X, e)) eta :=
      (c.seedU_smooth.contDiffAt (A.referenceInput.radialDomain.isOpen.mem_nhds
        hp)).comp eta
          (contDiffAt_const.prodMk contDiffAt_id)
    have hinit : ContDiffAt ℝ ∞ c.reference.initialU eta :=
      c.reference.initialU_smooth.contDiffAt
        (ReferencePath.parameterInterval_open.mem_nhds hηJ)
    apply TransitionRamp.jet_transfer n (hseed.sub hUstar.contDiffAt) (hinit.sub hUstar.contDiffAt)
    · have hh : |iteratedDeriv n (fun e ↦ c.reference.axialVelocity c.activationTime c.kappa
          c.axialWidth (c.reference.logTime X, e) - c.reference.initialU e) eta| ≤ eps := by
        by_cases hf : c.reference.logTime X ≤ c.reference.finalTime
        · exact (hc.axial_jets _ ⟨hy, hf⟩ eta hη n hn).le
        have he : (fun e ↦ c.reference.axialVelocity c.activationTime c.kappa c.axialWidth
            (c.reference.logTime X, e) - c.reference.initialU e) =ᶠ[𝓝 eta]
            (fun e ↦ c.reference.axialVelocity c.activationTime c.kappa c.axialWidth
              (c.reference.finalTime, e) - c.reference.initialU e) := by
          filter_upwards [ReferencePath.parameterInterval_open.mem_nhds hηJ] with e _
          rw [show c.reference.axialVelocity c.activationTime c.kappa c.axialWidth
              (c.reference.logTime X, e) = c.reference.axialVelocity c.activationTime c.kappa
              c.axialWidth (c.reference.finalTime, e) from
            TransitionRamp.axialField_hold c.axialWidth_pos c.reference.initialU
              (by linarith [hc.finish_before, c.angularWidth_pos]) (le_of_not_ge hf)]
        rw [he.iteratedDeriv_eq n]
        exact (hc.axial_jets c.reference.finalTime ⟨c.reference_before_big.le.trans
          c.reference.finalTime_gt_bigTime.le, le_rfl⟩ eta hη n hn).le
      have hfun : (fun e ↦ (c.seedU (X, e) - U A.j e) - (c.reference.initialU e - U A.j e)) =
          fun e ↦ c.reference.axialVelocity c.activationTime c.kappa c.axialWidth
            (c.reference.logTime X, e) - c.reference.initialU e := by
        funext e
        rw [congrFun he e]
        ring
      rwa [hfun]
    · exact TransitionRamp.initialU_error_jet_bound A.scale_pos A.small
        c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff A.natural.profile n hηJ

/-- The parameter gradient of the initial log-shape `ℓᵢ` differs from `Λ` times the natural real
gradient by at most `8 K₁ + ε`. -/
private theorem initialShape_gradient_bound {N : ℕ} {eps eta : ℝ}
    (hc : MatchingDebtBounds.SmallControl c N eps) (hN : 1 ≤ N)
    (hscale : AxisReference.stabilityScale A.preparation.inputs.coefficients.epsilon
      (NaturalProfile.profileErrorConstant A.preparation.inputs) ≤ A.scale)
    (hη : eta ∈ Icc (-1 : ℝ) 1) :
    |deriv c.initialShape eta - A.scale * NaturalAxisCoefficients.realGradient
      F.data.h A.j A.preparation.sigma eta| ≤
      8 * ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 1 + eps := by
  have hηJ := NaturalAxisCoefficients.original_interval_interior hη
  let L0 := c.reference.initialLog
  let L1 := fun e ↦ c.reference.logAmplitude c.activationTime c.kappa c.axialWidth
    c.angularWidth (c.reference.finalTime, e)
  have h0 : DifferentiableAt ℝ L0 eta :=
    c.reference.initialLog_smooth.differentiableOn
      (by simp) eta hηJ |>.differentiableAt (ReferencePath.parameterInterval_open.mem_nhds hηJ)
  have h1 : DifferentiableAt ℝ L1 eta := by
    have hp : (c.reference.finalTime, eta) ∈
        (StressActivation.logDomain ReferencePath.parameterInterval
          ReferencePath.parameterInterval_open).carrier := ⟨mem_univ _, hηJ⟩
    exact ((c.reference.logAmplitude_smooth ReferencePath.parameterInterval_open _ _ _ _).contDiffAt
      ((StressActivation.logDomain _ _).isOpen.mem_nhds hp)).differentiableAt (by simp) |>.comp eta
        ((differentiableAt_const c.reference.finalTime).prodMk differentiableAt_id)
  have herr := hc.positive_log_jets c.reference.finalTime
    ⟨c.reference_before_big.le.trans c.reference.finalTime_gt_bigTime.le, le_rfl⟩ eta hη 1 hN
        (by norm_num)
  change |iteratedDeriv 1 (fun e ↦ L1 e - L0 e) eta| < eps at herr
  rw [iteratedDeriv_one, deriv_fun_sub h1 h0] at herr
  have hfinal : deriv c.initialShape eta = deriv L1 eta :=
    (h1.hasDerivAt.const_add (Real.log A.normalization + Real.log 220 / 2)).deriv
  have hi : L0 = fun e ↦ Real.log (A.natural.profile.family.f (A.referenceInput.endpoint, e)) := by
    funext e
    exact TransitionRamp.initialLog_natural A.natural.profile.family A.scale_pos A.small
      c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff e
  have hm := ReferenceJetBounds.endpoint_mem A.referenceInput hη
  have hn := A.referenceInput.endpoint_f_pos hηJ
  have hd := (ReferenceJetBounds.parameter_deriv
    (A.natural.profile.family.natural.f_smooth.contDiffAt
      ((NaturalProfile.domain_isOpen A.scale).mem_nhds hm))).log hn.ne'
  have hinit : deriv L0 eta = parameterPartial A.natural.profile.family.f
      (A.referenceInput.endpoint, eta) /
          A.natural.profile.family.f (A.referenceInput.endpoint, eta) := by
    rw [hi]
    exact hd.deriv
  have hnat := ReferenceJetBounds.natural_log_bound A.natural.profile A.preparation.sigma_pos
    A.normalization_pos hscale (p := (A.referenceInput.endpoint, eta))
      (by
        change NaturalProfile.rescalePoint A.scale
          ((ReferencePath.Input.ofNatural A.scale_pos A.natural.profile.family).endpoint, eta) ∈ _
        rw [TransitionRamp.endpoint_rescale A.natural.profile.family A.scale_pos]
        exact ⟨by norm_num, hη⟩)
  rw [hfinal]
  calc
    _ = |(deriv L1 eta - deriv L0 eta) + (deriv L0 eta - A.scale *
      NaturalAxisCoefficients.realGradient F.data.h A.j A.preparation.sigma eta)| := by norm_num
    _ ≤ |deriv L1 eta - deriv L0 eta| + |deriv L0 eta - A.scale *
      NaturalAxisCoefficients.realGradient F.data.h A.j A.preparation.sigma eta| := abs_add_le _ _
    _ ≤ _ := by grind

/-- The two scaled seed errors `Λ(U - Uⱼ)` and `Λ(∂η U - 4)` needed in the shape source are bounded.
-/
private theorem seedU_source_jets {N : ℕ} {eps X eta : ℝ}
    (hc : MatchingDebtBounds.SmallControl c N eps) (heps : 0 ≤ eps) (hN : 1 ≤ N)
    (hX : 0 ≤ X) (hη : eta ∈ Icc (-1 : ℝ) 1) :
    |A.scale * (c.seedU (X, eta) - U A.j eta)| ≤
      ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 0 + A.scale * eps ∧
    |A.scale * (parameterPartial c.seedU (X, eta) - 4)| ≤
      ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 1 + A.scale * eps := by
  have hsc {n : ℕ} (hn : n ≤ N) :
      |A.scale * iteratedDeriv n (fun e ↦ c.seedU (X, e) - U A.j e) eta| ≤
        ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 n + A.scale * eps := by
    rw [abs_mul, abs_of_pos A.scale_pos, ← mul_div_cancel₀
      (ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 n) A.scale_pos.ne',
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (seedU_error_jets c hc heps hX hη hn) A.scale_pos.le
  have h0 := hsc (Nat.zero_le N)
  have h1 := hsc hN
  have hp := ReferenceJetBounds.reference_mem A.referenceInput (p := (X, eta)) hX hη
  have hd := ReferenceJetBounds.parameter_deriv
    (c.seedU_smooth.contDiffAt (A.referenceInput.radialDomain.isOpen.mem_nhds hp))
  have hs : HasDerivAt (U A.j) 4 eta := by unfold U; cas
  rw [iteratedDeriv_one, (hd.fun_sub hs).deriv] at h1
  exact ⟨h0, h1⟩

/-- Before the restoration patch `X ≤ R e⁻⁸` the assembled profiles are the seed axial velocity and
the shaped amplitude. -/
private theorem profiles_before_restore (hsep : c.separation ≤ Real.exp (-8))
    {p : Point} (hX : p.1 ≤ c.radius * Real.exp (-8)) :
    (c.profiles hsep).U p = c.seedU p ∧ (c.profiles hsep).f p = c.shapedF p := by
  have hx : p.1 / c.radius ≤ Real.exp (-8) :=
    (div_le_iff₀ c.radius_pos).mpr (by simpa only [mul_comm] using hX)
  have hb : p.1 / c.radius ≤ NominalProfile.resetPatch.left := hx.trans
    (Real.exp_le_exp.mpr (by norm_num : (-8 : ℝ) ≤ -6))
  have he := NominalProfile.joined_before_patch F A.normalization c.shapeTime
    c.initialShape c.seedF c.seedU (p := (p.1 / c.radius, p.2)) hb
  have hU : c.U p = c.seedU p := by
    change NominalProfile.joinedU F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
      (p.1 / c.radius, p.2) = _
    rw [he.1]
    change NominalProfile.restoredU c.radius c.seedU (c.radius * (p.1 / c.radius), p.2) = _
    rw [mul_div_cancel₀ _ c.radius_pos.ne', NominalProfile.restoredU_before c.radius_pos hX]
  have hE : c.E p = Real.sqrt (2 * p.1) * c.shapedF p := by
    change NominalProfile.joinedE F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
      (p.1 / c.radius, p.2) = _
    rw [he.2]
    change Real.sqrt (2 * (c.radius * (p.1 / c.radius))) *
      c.shapedF (c.radius * (p.1 / c.radius), p.2) = _
    rw [mul_div_cancel₀ _ c.radius_pos.ne']
  refine ⟨hU, ?_⟩
  by_cases hi : p.1 ≤ NominalProfile.Xi
  · exact (c.f_before_Xi hi).trans
      (ShapeTransition.shapeField_before NominalProfile.Xi_pos c.shapeTime_pos hi _ _ _).symm
  · change c.f p = _
    rw [NominalProfile.Controls.f, ite_eq_right hi, hE]
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (show 0 < 2 * p.1 by
      have := NominalProfile.Xi_pos.trans (lt_of_not_ge hi)
      positivity)).ne'

/-- The assembled profiles satisfy the scaled bounds of `shape_source_threshold` on `[0, R e⁻⁸]`,
including those for the radial average `Ū` and for `⟨∂η U⟩`. -/
private theorem profiles_source_jets (hsep : c.separation ≤ Real.exp (-8))
    {N : ℕ} {eps X eta : ℝ}
    (hc : MatchingDebtBounds.SmallControl c N eps) (heps : 0 ≤ eps) (hN : 1 ≤ N)
    (hX : 0 ≤ X) (hR : X ≤ c.radius * Real.exp (-8))
    (hη : eta ∈ Icc (-1 : ℝ) 1) (hsmall : NominalProfile.SmallDebt F c.debt eta) :
    |A.scale * ((c.profiles hsep).U (X, eta) - U A.j eta)| ≤
      ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 0 + A.scale * eps ∧
    |A.scale * ((c.profiles hsep).Ubar (X, eta) - U A.j eta)| ≤
      ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 0 + A.scale * eps ∧
    |A.scale * (average (parameterPartial (c.profiles hsep).U) (X, eta) - 4)| ≤
      ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 1 + A.scale * eps := by
  have hh : ∀ t ∈ Icc (0 : ℝ) 1, t * X ≤ c.radius * Real.exp (-8) :=
    fun t ht ↦ (mul_le_of_le_one_left hX ht.2).trans hR
  have hu : ∀ t ∈ Icc (0 : ℝ) 1,
      |A.scale * ((c.profiles hsep).U (t * X, eta) - U A.j eta)| ≤
        ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 0 + A.scale * eps := by
    intro t ht
    rw [(profiles_before_restore c hsep (hh t ht)).1]
    exact (seedU_source_jets c hc heps hN (mul_nonneg ht.1 hX) hη).1
  have huη : ∀ t ∈ Icc (0 : ℝ) 1,
      |A.scale * (parameterPartial (c.profiles hsep).U (t * X, eta) - 4)| ≤
        ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 1 + A.scale * eps := by
    intro t ht
    have hf : (fun e ↦ (c.profiles hsep).U (t * X, e)) = fun e ↦ c.seedU (t * X, e) := by
      funext e
      exact (profiles_before_restore c hsep (hh t ht)).1
    have hp := c.admissible_nonnegative (p := (t * X, eta)) (mul_nonneg ht.1 hX)
      (NaturalAxisCoefficients.original_interval_interior hη) hsmall
    have hseed := ReferenceJetBounds.reference_mem A.referenceInput
      (p := (t * X, eta)) (mul_nonneg ht.1 hX) hη
    have he := congrArg (fun f : ℝ → ℝ ↦ deriv f eta) hf
    rw [(parameterPartial_hasDerivAt c.admissibleDomain (c.profiles hsep).U_smooth hp).deriv,
      (parameterPartial_hasDerivAt A.referenceInput.radialDomain c.seedU_smooth hseed).deriv] at he
    rw [he]
    exact (seedU_source_jets c hc heps hN (mul_nonneg ht.1 hX) hη).2
  have hp := c.admissible_nonnegative (p := (X, eta)) hX
    (NaturalAxisCoefficients.original_interval_interior hη) hsmall
  refine ⟨?_, ReferenceBounds.average_error_bound (c.profiles hsep).U_smooth hp hu,
    ReferenceBounds.average_error_bound (parameterPartial_smooth c.admissibleDomain
      (c.profiles hsep).U_smooth) hp huη⟩
  simpa only [one_mul] using hu 1 ⟨zero_le_one, le_rfl⟩

end IncomingBounds

/-- Two functions differentiable at `x` and equal on a set `s ∋ x` with unique derivatives at `x`
have the same derivative at `x`. -/
private theorem deriv_eq_of_eqOn {f g : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (hs : UniqueDiffWithinAt ℝ s x)
    (hx : x ∈ s) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (he : EqOn f g s) :
    deriv f x = deriv g x :=
  hs.eq_deriv _ hf.hasDerivAt.hasDerivWithinAt (hg.hasDerivAt.hasDerivWithinAt.congr_of_mem he hx)

/-- The shaped amplitude `f = E/√(2X)` of (B.34) in the coordinate `yᵢ = log(X/Xᵢ)`. -/
noncomputable def shapeValue (C T : ℝ) (li : ℝ → ℝ) (X eta : ℝ) : ℝ :=
  ShapeTransition.angular C T li (Real.log (X / NominalProfile.Xi), eta) / Real.sqrt (2 * X)

section ShapeCoordinates

variable {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (hsep : c.separation ≤ Real.exp (-8))

/-- After `Xᵢ` the shaped amplitude is `shapeValue`. -/
private theorem shapedF_value {X eta : ℝ} (hX : NominalProfile.Xi ≤ X)
    (hη : eta ∈ ReferencePath.parameterInterval) :
    c.shapedF (X, eta) = shapeValue A.normalization c.shapeTime c.initialShape X eta :=
  ShapeTransition.shapeField_eq_profile NominalProfile.Xi_pos A.normalization_pos
    c.shapeTime_pos (NominalProfile.Xi_pos.trans_le hX) _ _ _ (c.seedF_held hX hη)

/-- On `[Xᵢ, R e⁻⁸]` the assembled amplitude is `shapeValue`. -/
private theorem profiles_shape_value {X eta : ℝ} (hX : NominalProfile.Xi ≤ X)
    (hR : X ≤ c.radius * Real.exp (-8)) (hη : eta ∈ ReferencePath.parameterInterval) :
    (c.profiles hsep).f (X, eta) = shapeValue A.normalization c.shapeTime c.initialShape X eta :=
  (profiles_before_restore c hsep hR).2.trans (shapedF_value c hX hη)

/-- The assembled amplitude is positive on `[0, R e⁻⁸]`. -/
private theorem profiles_shape_positive {X eta : ℝ} (hX : 0 ≤ X)
    (hR : X ≤ c.radius * Real.exp (-8)) (hη : eta ∈ ReferencePath.parameterInterval) :
    0 < (c.profiles hsep).f (X, eta) := by
  rw [(profiles_before_restore c hsep hR).2]
  exact mul_pos (c.seedF_positive hη hX) (Real.exp_pos _)

/-- On the transition `U = Gᵢ` does not depend on `X`. -/
private theorem profiles_shape_radialU {X eta : ℝ} (hX : NominalProfile.Xi ≤ X)
    (hR : X ≤ c.radius * Real.exp (-8)) (hη : eta ∈ ReferencePath.parameterInterval)
    (hsmall : NominalProfile.SmallDebt F c.debt eta) :
    radialPartial (c.profiles hsep).U (X, eta) = 0 := by
  have hX0 := NominalProfile.Xi_pos.trans_le hX
  have hp := c.admissible_nonnegative (p := (X, eta)) hX0.le hη hsmall
  have hs : (X, eta) ∈ A.referenceInput.radialDomain.carrier := hp.1
  have hdP := radialPartial_hasDerivAt c.admissibleDomain (c.profiles hsep).U_smooth hp
  have hdS := radialPartial_hasDerivAt A.referenceInput.radialDomain c.seedU_smooth hs
  have he := deriv_eq_of_eqOn (uniqueDiffOn_Iic _ _ hR) hR hdP.differentiableAt hdS.differentiableAt
    (fun s hs ↦ (profiles_before_restore c hsep (p := (s, eta)) hs).1)
  have hc := deriv_eq_of_eqOn (uniqueDiffOn_Ici _ _ hX) hX hdS.differentiableAt
    (differentiableAt_const (c.initialAxial eta)) (fun s hs ↦ c.seedU_held hs)
  rw [hdP.deriv] at he
  rw [he, hc, deriv_const]

/-- On the transition the logarithmic slope of the assembled profiles is that of (B.34). -/
private theorem profiles_shape_logSlope {X eta : ℝ} (hX : NominalProfile.Xi ≤ X)
    (hR : X ≤ c.radius * Real.exp (-8)) (hη : eta ∈ ReferencePath.parameterInterval)
    (hsmall : NominalProfile.SmallDebt F c.debt eta) :
    ReferenceBounds.logSlope (c.profiles hsep) (X, eta) =
      ShapeTransition.logarithmicSlope c.shapeTime c.initialShape
        (Real.log (X / NominalProfile.Xi), eta) := by
  have hX0 := NominalProfile.Xi_pos.trans_le hX
  have hf := profiles_shape_positive c hsep hX0.le hR hη
  have hp := c.admissible_nonnegative (p := (X, eta)) hX0.le hη hsmall
  have hdP := radialPartial_hasDerivAt c.admissibleDomain (c.profiles hsep).f_smooth hp
  have hdS := radialPartial_hasDerivAt A.referenceInput.radialDomain c.shapedF_smooth hp.1
  have hdV : HasDerivAt (fun s ↦ shapeValue A.normalization c.shapeTime c.initialShape s eta)
      (shapeValue A.normalization c.shapeTime c.initialShape X eta *
        (ShapeTransition.logarithmicSlope c.shapeTime c.initialShape
          (Real.log (X / NominalProfile.Xi), eta) - 1) / X) X := by
    have hx : HasDerivAt (fun s : ℝ ↦ Real.log (s / NominalProfile.Xi)) (1 / X) X := by
      unfold NominalProfile.Xi; cas using hX0
    have ha := ((ShapeTransition.logProfile_hasDerivAt A.normalization c.shapeTime c.initialShape
      (Real.log (X / NominalProfile.Xi)) eta).comp X hx).exp
    have hr : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * s)) (1 / Real.sqrt (2 * X)) X := by
      cas using hX0
    have hroot := Real.sqrt_pos.mpr (show 0 < 2 * X by positivity)
    have hsq := Real.sq_sqrt (show 0 ≤ 2 * X by positivity)
    convert! ha.div hr hroot.ne' using 1
    dsimp only [shapeValue, ShapeTransition.angular, Function.comp_def, Function.comp_apply]
    generalize Real.exp (ShapeTransition.logProfile A.normalization c.shapeTime c.initialShape
      (Real.log (X / NominalProfile.Xi), eta)) = k
    generalize Real.sqrt (2 * X) = r at hroot hsq ⊢
    field_simp [hX0.ne', hroot.ne']
    linear_combination -k * hsq
  have he := deriv_eq_of_eqOn (uniqueDiffOn_Iic _ _ hR) hR hdP.differentiableAt hdS.differentiableAt
    (fun s hs ↦ (profiles_before_restore c hsep (p := (s, eta)) hs).2)
  have hv := deriv_eq_of_eqOn (uniqueDiffOn_Ici _ _ hX) hX hdS.differentiableAt hdV.differentiableAt
    (fun s hs ↦ shapedF_value c hs hη)
  rw [hdP.deriv, hv, hdV.deriv, ← profiles_shape_value c hsep hX hR hη] at he
  unfold ReferenceBounds.logSlope
  rw [he]
  field_simp
  ring

/-- On the transition `∂η f / f` is the convex combination of `ℓᵢ′` and `-(log f)′` prescribed by
(B.34). -/
private theorem profiles_shape_gradient {X eta : ℝ} (hX : NominalProfile.Xi ≤ X)
    (hR : X ≤ c.radius * Real.exp (-8)) (hη : eta ∈ ReferencePath.parameterInterval)
    (hsmall : NominalProfile.SmallDebt F c.debt eta) :
    parameterPartial (c.profiles hsep).f (X, eta) / (c.profiles hsep).f (X, eta) =
      (1 - OutgoingSchedule.sigma (Real.log (X / NominalProfile.Xi) / c.shapeTime)) *
        deriv c.initialShape eta -
      OutgoingSchedule.sigma (Real.log (X / NominalProfile.Xi) / c.shapeTime) *
        OutgoingEntranceCone.shapeGradient eta := by
  have hX0 := NominalProfile.Xi_pos.trans_le hX
  have hp := c.admissible_nonnegative (p := (X, eta)) hX0.le hη hsmall
  have hf := profiles_shape_positive c hsep hX0.le hR hη
  have hdP := parameterPartial_hasDerivAt c.admissibleDomain (c.profiles hsep).f_smooth hp
  have hli : DifferentiableAt ℝ c.initialShape eta := (c.initialShape_smooth.contDiffAt
    (ReferencePath.parameterInterval_open.mem_nhds hη)).differentiableAt (by simp)
  have hdV : HasDerivAt (shapeValue A.normalization c.shapeTime c.initialShape X)
      (shapeValue A.normalization c.shapeTime c.initialShape X eta *
        ((1 - OutgoingSchedule.sigma (Real.log (X / NominalProfile.Xi) / c.shapeTime)) *
            deriv c.initialShape eta -
          OutgoingSchedule.sigma (Real.log (X / NominalProfile.Xi) / c.shapeTime) *
            OutgoingEntranceCone.shapeGradient eta)) eta := by
    have hlog : HasDerivAt ShapeTransition.logShape
        (-OutgoingEntranceCone.shapeGradient eta) eta := by
      have he : ShapeTransition.logShape = fun e : ℝ ↦ -Real.log (1 + e ^ 2) := by
        funext e
        simp [ShapeTransition.logShape, OutgoingSchedule.shape, Real.log_inv]
      rw [he]
      convert! ((((hasDerivAt_id eta).fun_pow 2).const_add 1).log (by positivity)).fun_neg using 1
      simp [OutgoingEntranceCone.shapeGradient, id_eq]
    have hd := (((hli.hasDerivAt.const_mul
        (1 - OutgoingSchedule.sigma (Real.log (X / NominalProfile.Xi) / c.shapeTime))).fun_add
      (hlog.const_mul
        (OutgoingSchedule.sigma (Real.log (X / NominalProfile.Xi) / c.shapeTime)))).const_add
          (-Real.log A.normalization + Real.log (X / NominalProfile.Xi) / 10)).exp.div_const
              (Real.sqrt (2 * X))
    convert! hd using 1
    dsimp only [shapeValue, ShapeTransition.angular, ShapeTransition.logProfile,
        ShapeTransition.blend]
    ring
  have he : (fun e ↦ (c.profiles hsep).f (X, e)) =ᶠ[𝓝 eta]
      shapeValue A.normalization c.shapeTime c.initialShape X := by
    filter_upwards [ReferencePath.parameterInterval_open.mem_nhds hη] with e he
    exact profiles_shape_value c hsep hX hR he
  have he' := he.deriv_eq
  rw [hdP.deriv, hdV.deriv] at he'
  rw [he', ← profiles_shape_value c hsep hX hR hη, mul_div_cancel_left₀ _ hf.ne']

end ShapeCoordinates

/-- The bound `1 + K₀ + 9 K₁` on the scaled field errors in the shape source, from the natural-axis
jet constants. -/
noncomputable def shapeConstant {F : OutgoingProfile.Profile} {j : ℝ}
    (prep : NominalProfile.AxisPreparation F j) : ℝ :=
  1 + ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 0 +
    9 * ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 1

/-- The shape-source scale depends on the fixed natural-axis data, before the normalization or
continuation controls are chosen. -/
noncomputable def shapeScale {F : OutgoingProfile.Profile} {j : ℝ}
    (hj : SmallParameters F.data.h j) (prep : NominalProfile.AxisPreparation F j) : ℝ :=
  max 1 (max
    (AxisReference.stabilityScale prep.inputs.coefficients.epsilon
      (NaturalProfile.profileErrorConstant prep.inputs))
    (Classical.choose (shape_source_threshold hj prep.sigma_pos (B := shapeConstant prep))))

section ShapeCone

variable {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (hsep : c.separation ≤ Real.exp (-8))

/-- On the transition `[Xᵢ, R e⁻⁸]` of the assembled profiles, `Sq > 5/4` when `ℓ ∈ [11/20, 13/20]`
and `Λ` exceeds the shape scale. -/
private theorem profiles_shape_source {eps X eta : ℝ}
    (hscale : shapeScale A.small A.preparation ≤ A.scale)
    (hc : MatchingDebtBounds.SmallControl c 1 eps) (heps : 0 ≤ eps)
    (heps1 : eps ≤ min 1 (1 / A.scale))
    (hX : NominalProfile.Xi ≤ X) (hR : X ≤ c.radius * Real.exp (-8))
    (hη : eta ∈ Icc (-1 : ℝ) 1) (hsmall : NominalProfile.SmallDebt F c.debt eta)
    (hl : ReferenceBounds.logSlope (c.profiles hsep) (X, eta) ∈
      Icc (11 / 20 : ℝ) (13 / 20)) :
    (5 / 4 : ℝ) < ReferenceBounds.sourceQ (c.profiles hsep) F.data.h (X, eta) := by
  have hnatural : AxisReference.stabilityScale A.preparation.inputs.coefficients.epsilon
      (NaturalProfile.profileErrorConstant A.preparation.inputs) ≤ A.scale :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hscale)
  have hthreshold := Classical.choose_spec
    (shape_source_threshold A.small A.preparation.sigma_pos
      (B := shapeConstant A.preparation))
  have hM : Classical.choose
      (shape_source_threshold A.small A.preparation.sigma_pos
      (B := shapeConstant A.preparation)) ≤
          A.scale :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hscale)
  have hjets := profiles_source_jets c hsep hc heps le_rfl
    (NominalProfile.Xi_pos.le.trans hX) hR hη hsmall
  have hgrad := initialShape_gradient_bound c hc le_rfl hnatural hη
  have h0 := ReferenceJetBounds.jetConstant_nonneg A.preparation.inputs.coefficients 0 0
  have h1 := ReferenceJetBounds.jetConstant_nonneg A.preparation.inputs.coefficients 0 1
  have he1 : eps ≤ 1 := heps1.trans (min_le_left _ _)
  have heL : A.scale * eps ≤ 1 := by
    have hh := (le_div_iff₀ A.scale_pos).mp (heps1.trans (min_le_right _ _))
    linarith
  let theta := OutgoingSchedule.sigma (Real.log (X / NominalProfile.Xi) / c.shapeTime)
  let g := deriv c.initialShape eta - A.scale * NaturalAxisCoefficients.realGradient
    F.data.h A.j A.preparation.sigma eta
  apply hthreshold.2 A.scale hM (c.profiles hsep) (X, eta) theta
    (ReferenceBounds.logSlope (c.profiles hsep) (X, eta)) g hη
    ⟨OutgoingSchedule.sigma_nonneg _, OutgoingSchedule.sigma_le_one _⟩ hl rfl
  · rw [profiles_shape_gradient c hsep hX hR
      (NaturalAxisCoefficients.original_interval_interior hη) hsmall]
    dsimp only [g, theta]
    ring
  · exact hjets.1.trans (by unfold shapeConstant; linarith)
  · exact hjets.2.1.trans (by unfold shapeConstant; linarith)
  · exact hjets.2.2.trans (by unfold shapeConstant; linarith)
  · exact hgrad.trans (by unfold shapeConstant; linarith)

end ShapeCone

/-- Quantitative inputs for the shape and repair regions, obtained together
from one continuation. The endpoint drift is controlled separately from the
vanishing prefix debt. -/
structure PreparedBounds {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (N : ℕ) (rho delta radiusFloor : ℝ) : Prop where
  /-- Debt and moment bounds for the matching. -/
  matching : MatchingDebtBounds.MatchingBounds c N rho
  /-- The debt radius fits inside the reset solver's domain. -/
  debt_radius : rho ≤ NominalProfile.resetSolver.radius
  /-- The scale `Λ` exceeds the shape-source scale. -/
  scale_large : shapeScale A.small A.preparation ≤ A.scale
  /-- First-order control with tolerance `min 1 (1/Λ)`. -/
  control : MatchingDebtBounds.SmallControl c 1 (min 1 (1 / A.scale))
  /-- The matching radius is at least `radiusFloor`. -/
  radius_large : radiusFloor ≤ c.radius
  /-- The reset coefficients have `N` jets bounded by `δ` on `[-1, 1]`. -/
  coefficients : JetBounds.FiniteJetBound N (NominalProfile.resetCoefficients F c.debt)
    (Icc (-1 : ℝ) 1) delta
  /-- The endpoint drift: `Gᵢ - 4η` has `N` jets bounded by `δ`. -/
  endpoint : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n (fun e ↦ c.initialAxial e - 4 * e) eta| ≤ delta

/-- The assembled profiles are relaxed on the whole shape interval `[Xᵢ, R e⁻⁸]`. The only stock
input is `p₁(Xᵢ) > 2`, supplied by the same continuation witness; the angular source and its
propagation along the barrier are proved here. -/
theorem PreparedBounds.shape_relaxed {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    {c : NominalProfile.Controls A} {N : ℕ} {rho delta radiusFloor : ℝ}
    (hb : PreparedBounds c N rho delta radiusFloor) {X eta : ℝ}
    (hX : NominalProfile.Xi ≤ X) (hR : X ≤ c.radius * Real.exp (-8))
    (hη : eta ∈ Icc (-1 : ℝ) 1)
    (hinit : 2 < ReferenceBounds.p1 (c.profiles hb.matching.separation.le)
      F.data.h (NominalProfile.Xi, eta)) :
    ActivationContinuation.IsRelaxed (c.profiles hb.matching.separation.le) F.data.h (X, eta) := by
  have hsep := hb.matching.separation.le
  have hsmall := hb.matching.smallDebt hb.debt_radius hη
  have hηJ := NaturalAxisCoefficients.original_interval_interior hη
  have hL := L_pos A.small hη
  have hL1 : L F.data.h eta ≤ 1 := by
    unfold L
    nlinarith [A.small.h_pos, sq_nonneg eta]
  have hmem : ∀ s ∈ Icc NominalProfile.Xi X, (s, eta) ∈ c.admissibleDomain.carrier := by
    intro s hs
    exact c.admissible_nonnegative (p := (s, eta)) (NominalProfile.Xi_pos.le.trans hs.1) hηJ hsmall
  have hf : ∀ s ∈ Icc NominalProfile.Xi X, 0 < (c.profiles hsep).f (s, eta) := by
    intro s hs
    exact profiles_shape_positive c hsep (NominalProfile.Xi_pos.le.trans hs.1)
      (hs.2.trans hR) hηJ
  have hl : ∀ s ∈ Icc NominalProfile.Xi X,
      ReferenceBounds.logSlope (c.profiles hsep) (s, eta) ∈ Icc (11 / 20 : ℝ) (13 / 20) := by
    intro s hs
    rw [profiles_shape_logSlope c hsep hs.1 (hs.2.trans hR) hηJ hsmall,
      ShapeTransition.logarithmicSlope_eq A.normalization]
    exact hb.matching.shape_slope _ eta hη
  have hq : ∀ s ∈ Icc NominalProfile.Xi X,
      1 < ReferenceBounds.sourceQ (c.profiles hsep) F.data.h (s, eta) := by
    intro s hs
    exact (by norm_num : (1 : ℝ) < 5 / 4).trans
      (profiles_shape_source c hsep hb.scale_large hb.control
        (le_min zero_le_one (one_div_nonneg.mpr A.scale_pos.le)) le_rfl hs.1 (hs.2.trans hR) hη
        hsmall (hl s hs))
  have hp := angular_barrier (c.profiles hsep) (by norm_num [NominalProfile.Xi]) hX hL hL1 hmem hf
    (fun s hs ↦ (hl s hs).2.trans (by norm_num)) hq hinit
  have hls := hl X ⟨hX, le_rfl⟩
  have he := ActivationContinuation.logSlope_eq_shear (c.profiles hsep) (X, eta)
  exact ActivationContinuation.zero_axial_relaxed_profile (c.profiles hsep)
    (by linarith [hls.1, hls.2]) (by linarith [hls.1, hls.2])
    (profiles_shape_radialU c hsep hX hR hηJ hsmall) hp

/-- Ordered common-witness selection as in (B.40). The repair tolerance and jet order are fixed
before `j`, the source and endpoint scales before `C`, and every large `C` works; the same entrance
profile then supports every later finite control order and tolerance. -/
private theorem exists_ordered_prepared_continuation (F : OutgoingProfile.Profile) (N : ℕ)
    (hN : 1 ≤ N) {delta : ℝ} (hdelta : 0 < delta) (radiusFloor : ℝ) :
    ∃ rho : ℝ, 0 < rho ∧ ∃ jcap : ℝ, 0 < jcap ∧ jcap ≤ 1 ∧
      ∀ j : ℝ, |j| ≤ jcap → ∀ hj : SmallParameters F.data.h j,
      ∀ prep : NominalProfile.AxisPreparation F j,
      ∀ nu : ℝ, 0 < nu →
      (∀ eta ∈ Icc (-1 : ℝ) 1, |Z F.data.h j F.axisDatum eta| ≤ nu →
        99 / 100 < chi F.data.h j prep.sigma eta) →
      ∃ Λ0 : ℝ, 1 ≤ Λ0 ∧ ∀ Λ : ℝ, ∀ hΛ : 0 < Λ, Λ0 ≤ Λ →
        ∃ T : ℝ, ∃ hT : 0 < T, ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ C : ℝ, C0 ≤ C →
          ∃ hΛlarge : prep.scaleBound ≤ Λ,
          ∃ hClarge : NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta ≤ C,
          ∃ E : NaturalEntrance.EntranceProfile prep.inputs Λ C,
          ∀ J : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
            ∃ tolerance : ℝ, 0 < tolerance ∧ tolerance ≤ epsilon ∧
            ∃ w : ActivationContinuation.ContinuationWitness E hΛ hj F.axisDatum_contDiff
              (max N J) tolerance,
              let A := NominalProfile.AxisStage.ofEntrance hj prep Λ C hΛlarge hClarge E
              let c := NominalProfile.Controls.ofContinuation A w T hT
              PreparedBounds c N rho delta radiusFloor := by
  obtain ⟨K, hK, hcoeff⟩ := MatchingDebtBounds.resetCoefficients_jet_control N
  let tau := min (min 1 (NominalProfile.resetSolver.radius / 2)) (delta / (2 * K))
  have htau : 0 < tau := lt_min
    (lt_min zero_lt_one (div_pos NominalProfile.resetSolver.radius_pos (by norm_num)))
    (div_pos hdelta (by positivity))
  have hmax : tau ≤ min 1 (NominalProfile.resetSolver.radius / 2) := min_le_left _ _
  have ht1 : tau ≤ 1 := hmax.trans (min_le_left _ _)
  have hcoefdelta : K * tau ≤ delta := by
    have hm := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp (min_le_right
      (min 1 (NominalProfile.resetSolver.radius / 2)) (delta / (2 * K)))
    change tau * (2 * K) ≤ delta at hm
    nlinarith [mul_nonneg hK.le htau.le]
  let rho := tau ^ (N + 1)
  have hrho : 0 < rho := pow_pos htau _
  have hpow : rho ≤ tau := by
    simpa only [pow_one] using pow_le_pow_of_le_one htau.le ht1 (show 1 ≤ N + 1 by omega)
  have hradius : rho ≤ NominalProfile.resetSolver.radius :=
    hpow.trans ((hmax.trans (min_le_right _ _)).trans
      (by linarith [NominalProfile.resetSolver.radius_pos]))
  obtain ⟨eps, heps, heps1, hmatching⟩ :=
    MatchingDebtBounds.exists_ordered_matching_continuation F N hrho hradius
  let jcap := min eps (delta / 3)
  have hjcap : 0 < jcap := lt_min heps (by positivity)
  refine ⟨rho, hrho, jcap, hjcap, (min_le_left _ _).trans heps1, ?_⟩
  intro j hjbound hj prep nu hnu hcut
  obtain ⟨Lmatch, hLmatch, hmatch⟩ :=
    hmatching j (hjbound.trans (min_le_left _ _)) hj prep nu hnu hcut
  obtain ⟨D, _, hDb⟩ := TransitionRamp.finite_majorant
    (fun n ↦ ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 n) N
  let Λ0 := max Lmatch (max (shapeScale hj prep) (3 * D / delta))
  refine ⟨Λ0, hLmatch.trans (le_max_left _ _), ?_⟩
  intro Λ hΛ hΛlarge
  have hLm : Lmatch ≤ Λ := (le_max_left _ _).trans hΛlarge
  have hLs : shapeScale hj prep ≤ Λ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hΛlarge)
  have hLD : 3 * D / delta ≤ Λ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hΛlarge)
  have hjet (n : ℕ) (hn : n ≤ N) :
      ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 n / Λ ≤ delta / 3 := by
    apply (div_le_iff₀ hΛ).mpr
    have hmul := (div_le_iff₀ hdelta).mp hLD
    nlinarith [hDb n hn]
  obtain ⟨T, hT, Cmatch, hCmatch, hnorm⟩ := hmatch Λ hΛ hLm
  obtain ⟨Cgeo, hgeo⟩ := eventually_atTop.mp
    (NominalProfile.eventually_matching_geometry F T radiusFloor Cmatch)
  refine ⟨T, hT, max Cmatch Cgeo, hCmatch.trans (le_max_left _ _), ?_⟩
  intro C hC
  have hCm : Cmatch ≤ C := (le_max_left _ _).trans hC
  have hCg := hgeo C ((le_max_right _ _).trans hC)
  obtain ⟨hL, hCl, E, hcontrols⟩ := hnorm C hCm
  refine ⟨hL, hCl, E, ?_⟩
  intro J epsilon hepsilon
  let requested := min epsilon (min (1 / Λ) (delta / 3))
  have hrequested : 0 < requested := lt_min hepsilon (lt_min (one_div_pos.mpr hΛ) (by positivity))
  obtain ⟨w, hm, _hsmall⟩ := hcontrols J requested hrequested
  let tolerance := min eps requested
  have htol : 0 < tolerance := lt_min heps hrequested
  have hteps : tolerance ≤ epsilon := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨tolerance, htol, hteps, w, ?_⟩
  let A := NominalProfile.AxisStage.ofEntrance hj prep Λ C hL hCl E
  let c := NominalProfile.Controls.ofContinuation A w T hT
  have hc : MatchingDebtBounds.SmallControl c (max N J) tolerance := w.logarithmic_control
  have htol1 : tolerance ≤ 1 := (min_le_left _ _).trans heps1
  have htolL : tolerance ≤ 1 / Λ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htolD : tolerance ≤ delta / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hm, hradius, hLs, ?_, hCg.2.2.1.le, ?_, ?_⟩
  · exact (hc.of_le (hN.trans (le_max_left _ _))).mono (le_min htol1 htolL)
  · have hco := hcoeff c hm.separation.le tau htau hmax
      (fun n hn eta hη ↦ (hm.normalized_jets n hn eta hη).le)
    exact fun n hn eta hη ↦ (hco n hn eta hη).trans hcoefdelta
  · intro eta hη n hn
    have hb := MatchingDebtBounds.endpoint_drift c (hc.of_le (le_max_left _ _)) hη hn
    change _ ≤
        ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 n / Λ + tolerance + |j| at hb
    have hjD : |j| ≤ delta / 3 := hjbound.trans (min_le_right _ _)
    exact hb.trans (by linarith [hjet n hn])

/-- The chosen entrance profile and continuation, stored so that later cone gluing uses the same
controls that produced the small repair debt. -/
structure PreparedWitness (F : OutgoingProfile.Profile) (N : ℕ) (delta radiusFloor : ℝ) where
  /-- The axis stage (natural profile, scale and normalization). -/
  axis : NominalProfile.AxisStage F
  /-- The jet order of the continuation. -/
  order : ℕ
  /-- The continuation tolerance. -/
  tolerance : ℝ
  /-- The continuation through the activation and ramps. -/
  continuation : ActivationContinuation.ContinuationWitness axis.natural axis.scale_pos
    axis.small F.axisDatum_contDiff order tolerance
  /-- The logarithmic length `T_sh` of the shape transition (B.33). -/
  shapeTime : ℝ
  /-- The shape time is positive. -/
  shapeTime_pos : 0 < shapeTime
  /-- The debt radius. -/
  rho : ℝ
  /-- The prepared bounds for these controls. -/
  bounds : PreparedBounds
    (NominalProfile.Controls.ofContinuation axis continuation shapeTime shapeTime_pos)
    N rho delta radiusFloor

/-- The nominal controls built from the stored continuation and shape time. -/
noncomputable def PreparedWitness.controls {F : OutgoingProfile.Profile} {N : ℕ}
    {delta radiusFloor : ℝ} (W : PreparedWitness F N delta radiusFloor) :
    NominalProfile.Controls W.axis :=
  NominalProfile.Controls.ofContinuation W.axis W.continuation W.shapeTime W.shapeTime_pos

/-- For small `h ≤ 1/1000` and `P ≥ 2`, the choices `j`, axis preparation, scale, normalization and
continuation can be made in the order (B.40), giving a prepared witness. -/
theorem preparedWitness_exists (F : OutgoingProfile.Profile) (hP : 2 ≤ F.data.core.P)
    (hh : F.data.h ≤ 1 / 1000) (N : ℕ) (hN : 1 ≤ N)
    {delta : ℝ} (hdelta : 0 < delta) (radiusFloor : ℝ) :
    Nonempty (PreparedWitness F N delta radiusFloor) := by
  obtain ⟨rho, -, jcap, hjcap, -, hchoose⟩ :=
    exists_ordered_prepared_continuation F N hN hdelta radiusFloor
  let j := min (jcap / 2) (1 / 2000)
  have hjpos : 0 < j := lt_min (by positivity) (by norm_num)
  have hjbound : |j| ≤ jcap := by
    rw [abs_of_pos hjpos]
    exact (min_le_left _ _).trans (by linarith)
  have hj : SmallParameters F.data.h j :=
    ⟨F.data.h_pos, hh, hjpos, (min_le_right _ _).trans (by norm_num)⟩
  obtain ⟨prep, hcut⟩ := NominalProfile.prepare_axis_with_cutoff F hP hj
  obtain ⟨Λ0, hΛ0, hscale⟩ := hchoose j hjbound hj prep prep.delta prep.delta_pos hcut
  have hΛ : 0 < Λ0 := zero_lt_one.trans_le hΛ0
  obtain ⟨T, hT, C0, _hC0, hnormalization⟩ := hscale Λ0 hΛ le_rfl
  obtain ⟨hL, hC, E, hcontrols⟩ := hnormalization C0 le_rfl
  obtain ⟨tolerance, -, -, w, hb⟩ := hcontrols 0 1 zero_lt_one
  let A := NominalProfile.AxisStage.ofEntrance hj prep Λ0 C0 hL hC E
  exact ⟨⟨A, max N 0, tolerance, w, T, hT, rho, hb⟩⟩

end NavierStokes.MatchingConeBounds

end
