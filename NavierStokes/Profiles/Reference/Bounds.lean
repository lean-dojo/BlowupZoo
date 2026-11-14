/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Reference.JetBounds

/-!
# Bounds for the reference continuation

The parts of Lemma B.4 of Appendix B.5 that Proposition B.5 uses: on `[0, Xᵢ] × [-1, 1]` with
`Xᵢ = 110` the reference continuation satisfies the source bound of (B.23), `S_q ≥ .94 L Λ χ + 2.4`,
and from `X₀ = 4/Λ` on the cone quantity `v_r = p₁ + p₂²/p₁` exceeds `2 + c`, with `c = 1/4`. In
Lean these constants are `47/50`, `12/5`, `9/4` and `110`, and the entrance bound `X ≤ 4.1/Λ`
becomes `Λ X ≤ 41/10`. The history estimates use the primitive-defined lags and pressure of
`ProfileHistories` and the comparison equations (B.25). The source bounds come from compact models
in bounded normalized jets, which gives thresholds fixed before `Λ`, then `C`, then the cutoff time
`t₁`.

## Main definitions

* `logSlope`, `sourceQ`: the logarithmic slope `l` and the source quotient `S_q` of (B.23).
* `p1`, `ns`, `p2`, `coneSize`: the integrated coefficients and the cone quantity.
* `qModel`, `nModel`: the compact source models.
* `ReferenceBoundsOnHold`: the conclusions of Lemma B.4 that Proposition B.5 uses.

## Main results

* `p1_equation`: the first equation of (B.25).
* `exists_reference_bounds`: Lemma B.4 for the reference path. Its proof bounds the source
  models uniformly and shows that the cone quantity exceeds `9/4`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section B.5: Lemma B.4 and equations (B.23) and (B.25).
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokes.ReferenceBounds

open ProfileHistories
open ReferenceJetBounds (holdRegion)

section Histories

variable {D : RadialDomain} (P : Profiles D)

/-- The logarithmic slope `l = 1 + X ∂_X f / f` of (B.23). -/
@[expose] noncomputable def logSlope (p : Point) : ℝ :=
  1 + p.1 * radialPartial P.f p / P.f p

/-- The angular source quotient `S_q`, the angular source divided by `H`. -/
@[expose] noncomputable def sourceQ (h : ℝ) (p : Point) : ℝ :=
  -P.W h p * logSlope P p - h * (1 - 2 * p.2 * P.U p) -
    (StressAlgebra.axialExponent h * p.2 + StressAlgebra.coordinateFactor p.2 * P.U p) *
      (parameterPartial P.f p / P.f p)

/-- The first integrated coefficient `p₁ = X Q_s / L`. -/
@[expose] noncomputable def p1 (h : ℝ) (p : Point) : ℝ :=
  p.1 * P.angularLag h p / NaturalAxisData.L h p.2

/-- The normalized axial lag `n_s = N_s / L`. -/
@[expose] noncomputable def ns (h : ℝ) (p : Point) : ℝ :=
  P.axialLag h p / NaturalAxisData.L h p.2

/-- The second integrated coefficient `p₂ = X n_s / E`. -/
@[expose] noncomputable def p2 (h : ℝ) (p : Point) : ℝ := p.1 * ns P h p / P.E p

/-- The cone quantity `v = p₁ + p₂²/p₁` of (B.19) and (B.23). -/
@[expose] noncomputable def coneSize (h : ℝ) (p : Point) : ℝ :=
  p1 P h p + p2 P h p ^ 2 / p1 P h p

/-- The radial derivative of `H = 2Xf`. -/
theorem H_radialPartial {p : Point} (hp : p ∈ D.carrier) :
    radialPartial P.H p = 2 * P.f p + 2 * p.1 * radialPartial P.f p := by
  have h := ((hasDerivAt_id p.1).const_mul 2).mul
    (radialPartial_hasDerivAt D P.f_smooth hp)
  have he := (radialPartial_hasDerivAt D P.H_smooth hp).unique h
  simpa only [one_mul, mul_one, id_eq, Prod.eta] using he

/-- The angular source is `H S_q`. -/
theorem angularSource_eq {p : Point} (hp : p ∈ D.carrier) (hf : P.f p ≠ 0) (h : ℝ) :
    P.angularSource h p = P.H p * sourceQ P h p := by
  rw [Profiles.angularSource, H_radialPartial P hp, P.parameterPartial_H hp]
  unfold StressAlgebra.angularSource sourceQ logSlope Profiles.H
  field_simp

/-- `p₁` as a radial primitive of the angular source. -/
theorem p1_primitive {p : Point} (hX : p.1 ≠ 0) (h : ℝ) :
    p1 P h p = primitive (P.angularSource h) p /
      (NaturalAxisData.L h p.2 * P.H p) := by
  unfold p1 Profiles.angularLag
  rw [mul_div_assoc', mul_div_mul_left _ _ hX, div_div, mul_comm (P.H p)]

/-- The parameter derivative of `f²`. -/
theorem parameterPartial_square {p : Point} (hp : p ∈ D.carrier) :
    parameterPartial (fun q ↦ P.f q ^ 2) p = 2 * P.f p * parameterPartial P.f p :=
  (parameterPartial_hasDerivAt D (P.f_smooth.pow 2) hp).unique
    (by simpa only [Nat.cast_ofNat, pow_one, Nat.reduceSub, Prod.eta] using
      (parameterPartial_hasDerivAt D P.f_smooth hp).fun_pow 2)

/-- On a ray where `f` is positive and decreasing, `q ≤ S_q` on `[a, X]` gives
`∫_a^X H S_q ≥ f(X) q (X² - a²)`. -/
private theorem angularSource_integral_lower {p : Point} (hp : p ∈ D.carrier) (h : ℝ) {a q : ℝ}
    (ha : 0 ≤ a) (haX : a ≤ p.1) (hq : 0 ≤ q)
    (hf : ∀ s ∈ Icc (0 : ℝ) p.1, 0 < P.f (s, p.2))
    (hmono : AntitoneOn (fun s ↦ P.f (s, p.2)) (Icc (0 : ℝ) p.1))
    (hsource : ∀ s ∈ Icc a p.1, q ≤ sourceQ P h (s, p.2)) :
    2 * P.f p * q * ((p.1 ^ 2 - a ^ 2) / 2) ≤ ∫ s in a..p.1, P.angularSource h (s, p.2) := by
  have hX := ha.trans haX
  have hint : IntervalIntegrable (fun s ↦ P.angularSource h (s, p.2)) volume a p.1 :=
    ContinuousOn.intervalIntegrable_of_Icc haX
      ((radial_slice_continuous D (P.angularSource_smooth h) p.2).mono fun s hs ↦
        D.segment_mem hp (uIcc_of_le hX ▸ ⟨ha.trans hs.1, hs.2⟩))
  have hcmp := intervalIntegral.integral_mono_on (μ := volume) haX
    ((continuous_const.fun_mul continuous_id).intervalIntegrable a p.1) hint
    (f := fun s ↦ 2 * P.f p * q * s) (g := fun s ↦ P.angularSource h (s, p.2)) fun s hs ↦ by
      have hs0 : s ∈ Icc (0 : ℝ) p.1 := ⟨ha.trans hs.1, hs.2⟩
      rw [angularSource_eq P (D.segment_mem hp (uIcc_of_le hX ▸ hs0)) (hf s hs0).ne']
      have := hs0.1
      have := hf s hs0
      calc
        _ = 2 * s * P.f p * q := by ring
        _ ≤ 2 * s * P.f (s, p.2) * q := by gcongr; exact hmono hs0 ⟨hX, le_rfl⟩ hs.2
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsource s hs) (by positivity)
  rwa [intervalIntegral.integral_const_mul, integral_id] at hcmp

/-- A source lower bound `q ≤ S_q` gives `p₁ ≥ qX/(2L)` when `f` is positive and decreasing. -/
theorem p1_lower_from_source {p : Point} (hp : p ∈ D.carrier) (hX : 0 < p.1)
    (h : ℝ) (hL : 0 < NaturalAxisData.L h p.2) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ s ∈ Icc (0 : ℝ) p.1, 0 < P.f (s, p.2))
    (hmono : AntitoneOn (fun s ↦ P.f (s, p.2)) (Icc (0 : ℝ) p.1))
    (hsource : ∀ s ∈ Icc (0 : ℝ) p.1, q ≤ sourceQ P h (s, p.2)) :
    q * p.1 / (2 * NaturalAxisData.L h p.2) ≤ p1 P h p := by
  have hfX := hf p.1 ⟨hX.le, le_rfl⟩
  have hHp : 0 < P.H p := by change 0 < 2 * p.1 * P.f p; positivity
  rw [p1_primitive P hX.ne' h, le_div_iff₀ (mul_pos hL hHp)]
  unfold primitive
  convert angularSource_integral_lower P hp h le_rfl hX.le hq hf hmono hsource using 1
  unfold Profiles.H
  field_simp
  ring

/-- A source within `ε` of `Z` puts `n_s` within `ε/L` of `Z/L`. -/
private theorem ns_deviation_bound {p : Point} (hp : p ∈ D.carrier) (hX : 0 < p.1)
    (h : ℝ) (hL : 0 < NaturalAxisData.L h p.2) {Z ε : ℝ}
    (hsource : ∀ s ∈ Icc (0 : ℝ) p.1, |P.axialSource h (s, p.2) - Z| ≤ ε) :
    |ns P h p - Z / NaturalAxisData.L h p.2| ≤ ε / NaturalAxisData.L h p.2 := by
  have heq : ns P h p - Z / NaturalAxisData.L h p.2 =
      (∫ s in (0 : ℝ)..p.1, P.axialSource h (s, p.2) - Z) /
        (NaturalAxisData.L h p.2 * p.1) := by
    rw [intervalIntegral.integral_sub (radial_slice_intervalIntegrable D
      (P.axialSource_smooth h) hp)
      intervalIntegrable_const, intervalIntegral.integral_const]
    unfold ns Profiles.axialLag primitive
    simp only [sub_zero, smul_eq_mul]
    field_simp
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := p.1) (C := ε) (f := fun s ↦ P.axialSource h (s, p.2) - Z)
    fun s hs ↦ by
      rw [uIoc_of_le hX.le] at hs
      exact hsource s ⟨hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hX] at hb
  rw [heq, abs_div, abs_of_pos (mul_pos hL hX), div_le_iff₀ (mul_pos hL hX)]
  field_simp
  linarith

/-- The first equation of (B.25): `X ∂_X p₁ + l p₁ = X S_q / L`. -/
theorem p1_equation {p : Point} (hp : p ∈ D.carrier) (hX : 0 < p.1)
    (hf : P.f p ≠ 0) (h : ℝ) :
    p.1 * deriv (fun x ↦ p1 P h (x, p.2)) p.1 + logSlope P p * p1 P h p =
      p.1 * sourceQ P h p / NaturalAxisData.L h p.2 := by
  have hH := P.H_ne_zero hX.ne' hf
  have hQ := P.angularLag_equation h hp hX.ne' hH
  have hQd := P.angularLag_hasDerivAt h hp hX.ne' hH
  have hd := ((hasDerivAt_id p.1).fun_mul hQd).div_const (NaturalAxisData.L h p.2)
  rw [show deriv (fun x ↦ p1 P h (x, p.2)) p.1 =
    (P.angularLag h p + p.1 * deriv (fun x ↦ P.angularLag h (x, p.2)) p.1) /
      NaturalAxisData.L h p.2 by
        simpa only [p1, one_mul, Prod.eta, id_eq, ← hQd.deriv] using hd.deriv]
  rw [angularSource_eq P hp hf, mul_div_cancel_left₀ _ hH] at hQ
  have hs : p.1 * radialPartial P.H p / P.H p = logSlope P p := by
    rw [H_radialPartial P hp]
    unfold Profiles.H logSlope
    field_simp
  rw [hs] at hQ
  unfold p1
  calc
    _ = p.1 * (p.1 * deriv (fun x ↦ P.angularLag h (x, p.2)) p.1 +
        (1 + logSlope P p) * P.angularLag h p) / NaturalAxisData.L h p.2 := by ring
    _ = _ := by rw [hQ]

/-- The comparison bound stays above `b` once `bL ≤ qa`. -/
private theorem lower_comparison_preserves {X a L b q : ℝ}
    (ha : 0 < a) (haX : a ≤ X) (hL : 0 < L) (hq : 0 ≤ q) (hqa : b * L ≤ q * a) :
    b ≤ b * a / X + q / (2 * L) * (X - a ^ 2 / X) := by
  have hX : 0 < X := ha.trans_le haX
  have hfac : 0 ≤ q * (X + a) - 2 * b * L := by nlinarith [mul_le_mul_of_nonneg_left haX hq]
  have hprod := mul_nonneg (sub_nonneg.mpr haX) hfac
  rw [show b * a / X + q / (2 * L) * (X - a ^ 2 / X) =
      (2 * L * b * a + q * (X ^ 2 - a ^ 2)) / (2 * L * X) by field_simp,
    le_div_iff₀ (by positivity)]
  nlinarith

/-- A lower bound for `p₁` at `a` persists to larger `X`. -/
private theorem p1_preserves_lower {p : Point} (hp : p ∈ D.carrier)
    (h : ℝ) (hL : 0 < NaturalAxisData.L h p.2) {a b q : ℝ}
    (ha : 0 < a) (haX : a ≤ p.1) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hqa : b * NaturalAxisData.L h p.2 ≤ q * a)
    (hf : ∀ s ∈ Icc (0 : ℝ) p.1, 0 < P.f (s, p.2))
    (hmono : AntitoneOn (fun s ↦ P.f (s, p.2)) (Icc (0 : ℝ) p.1))
    (hsource : ∀ s ∈ Icc a p.1, q ≤ sourceQ P h (s, p.2))
    (hinit : b ≤ p1 P h (a, p.2)) : b ≤ p1 P h p := by
  have hX : 0 < p.1 := by linarith
  refine (lower_comparison_preserves ha haX hL hq hqa).trans ?_
  have hfX := hf p.1 ⟨hX.le, le_rfl⟩
  have hfa := hf a ⟨ha.le, haX⟩
  have hHa : 0 < P.H (a, p.2) := by change 0 < 2 * a * P.f (a, p.2); positivity
  have hHX : 0 < P.H p := by change 0 < 2 * p.1 * P.f p; positivity
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun s ↦ P.angularSource h (s, p.2)) (a := 0) (b := a) (c := p.1)
    (ContinuousOn.intervalIntegrable_of_Icc ha.le
      ((radial_slice_continuous D (P.angularSource_smooth h) p.2).mono fun s hs ↦
        D.segment_mem hp (uIcc_of_le hX.le ▸ ⟨hs.1, hs.2.trans haX⟩)))
    (ContinuousOn.intervalIntegrable_of_Icc haX
      ((radial_slice_continuous D (P.angularSource_smooth h) p.2).mono fun s hs ↦
        D.segment_mem hp (uIcc_of_le hX.le ▸ ⟨ha.le.trans hs.1, hs.2⟩)))
  have hlow := angularSource_integral_lower P hp h ha.le haX hq hf hmono hsource
  rw [p1_primitive P ha.ne' h, le_div_iff₀ (mul_pos hL hHa)] at hinit
  have hinit0 : b * (NaturalAxisData.L h p.2 * (2 * a * P.f p)) ≤
      primitive (P.angularSource h) (a, p.2) :=
    le_trans (by unfold Profiles.H; gcongr; exact hmono ⟨ha.le, haX⟩ ⟨hX.le, le_rfl⟩ haX) hinit
  rw [p1_primitive P hX.ne' h, le_div_iff₀ (mul_pos hL hHX)]
  have htotal := add_le_add hinit0 hlow
  unfold primitive at htotal ⊢
  rw [hsplit] at htotal
  convert! htotal using 1
  unfold Profiles.H
  field_simp [hL.ne', hX.ne']


/-- Small `f` and axial lag bounded below give `|p₂| > 6/5` on `X ≤ 110`. -/
private theorem p2_large_of_small_f {p : Point} (hX110 : p.1 ≤ 110)
    (h : ℝ) {a K C ν : ℝ} (ha : 0 < a) (haX : a ≤ p.1)
    (_ : 0 < K) (hC : 0 < C) (hν : 0 < ν)
    (hf : 0 < P.f p) (hfbound : P.f p ≤ K / C)
    (hn : ν ≤ |ns P h p|) (hlarge : 18 * K / (a * ν) < C) :
    (6 / 5 : ℝ) < |p2 P h p| := by
  have hX : 0 < p.1 := by linarith
  have hs : Real.sqrt (2 * p.1) ≤ 15 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hE : 0 < P.E p := mul_pos (Real.sqrt_pos.mpr (by positivity)) hf
  have hEb : P.E p ≤ 15 * (K / C) := mul_le_mul hs hfbound hf.le (by norm_num)
  have hc : 18 * K / C < a * ν := by
    rw [div_lt_iff₀ hC]
    nlinarith [(div_lt_iff₀ (mul_pos ha hν)).mp hlarge]
  have hnprod : a * ν ≤ p.1 * |ns P h p| := mul_le_mul haX hn hν.le hX.le
  rw [p2, abs_div, abs_mul, abs_of_pos hX, abs_of_pos hE, lt_div_iff₀ hE]
  have : 6 / 5 * (15 * (K / C)) = 18 * K / C := by ring
  nlinarith

/-- Either `p₁ ≥ 2.3` or `|p₂| > 1.2` gives `p₁ + p₂²/p₁ > 9/4`. -/
private theorem cone_margin_of_dichotomy {a b : ℝ} (ha : 0 < a)
    (hlarge : (23 / 10 : ℝ) ≤ a ∨ (6 / 5 : ℝ) < |b|) :
    (9 / 4 : ℝ) < a + b ^ 2 / a := by
  rcases hlarge with hfirst | hsecond
  · linarith [div_nonneg (sq_nonneg b) ha.le]
  · have hs : (6 / 5 : ℝ) ^ 2 < b ^ 2 := by
      simpa only [sq_abs] using (sq_lt_sq₀ (by norm_num) (abs_nonneg b)).2 hsecond
    rw [← sub_pos, show a + b ^ 2 / a - 9 / 4 = (a ^ 2 + b ^ 2 - 9 / 4 * a) / a by field_simp]
    exact div_pos (by nlinarith [sq_nonneg (a - 6 / 5)]) ha

end Histories

/-! ## Uniform source estimates from bounded low-level jets

The compact variables of these estimates are the normalized axial value and average jets,
the positive natural angular value, and the bounded remainder of its parameter
logarithmic derivative. They are not source or cone assumptions.
-/

open NaturalAxisCoefficients

/-- The closed ball of radius `B` of normalized jets. -/
abbrev boundedJets (B : ℝ) := Metric.closedBall (0 : Fin 5 → ℝ) B

/-- The compact parameter space of the angular source model. -/
abbrev SourceParameter (B : ℝ) :=
  NaturalEntrance.entranceSet × (Icc (0 : ℝ) 1 × boundedJets B)

/-- `v 0` is the natural positive angular factor, `v 1` the normalized
axial value, `v 2, v 3` the normalized radial-average jets, and `v 4` the
bounded parameter-log-gradient remainder. -/
@[expose] noncomputable def qRemainder (h j σ : ℝ) (p : Point) (θ : ℝ)
    (v : Fin 5 → ℝ) (t r : ℝ) : ℝ :=
  let W := NaturalAxisData.W h j p.2 -
    t * (2 * NaturalAxisData.D h * p.2 * v 2 + NaturalAxisData.d p.2 * v 3)
  let U := NaturalAxisData.U j p.2 + t * v 1
  let H := NaturalAxisData.H h j p.2 + t * NaturalAxisData.d p.2 * v 1
  show ℝ from -W * (1 + θ * p.1 * r / max (1 / 8 : ℝ) (v 0)) - h * (1 - 2 * p.2 * U) -
    H * v 4 - NaturalAxisData.d p.2 * v 1 * realGradient h j σ p.2

/-- The angular source remainder is jointly continuous. -/
theorem qRemainder_continuous (h j : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun z : ((Point × ℝ) × (Fin 5 → ℝ)) × (ℝ × ℝ) ↦
      qRemainder h j σ z.1.1.1 z.1.1.2 z.1.2 z.2.1 z.2.2) := by
  have hc := NaturalEntrance.realGradient_continuous h j hσ
  have hn (v : Fin 5 → ℝ) : max (1 / 8 : ℝ) (v 0) ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_max_left _ _)).ne'
  dsimp only [qRemainder, NaturalAxisData.W, NaturalAxisData.H,
    NaturalAxisData.U, NaturalAxisData.d, NaturalAxisData.D]
  fun_prop (disch := first | exact fun x ↦ hn x.1.2 | exact hn _)

/-- The compact model of the angular source minus its leading term `L Λ χ`. -/
noncomputable def qModel {h j σ : ℝ} {P0 : ℝ → ℝ}
    (v : CoefficientFamily h j σ P0) (B : ℝ) (p : SourceParameter B) (z : ℝ × ℝ) : ℝ :=
  qRemainder h j σ p.1.val p.2.1.val p.2.2.val z.1
    (NaturalEntrance.sourceJets v.epsilon_pos (NaturalEntrance.referencePair v) p.1 1 + z.2)

/-- The angular source model is continuous. -/
private theorem qModel_continuous {h j σ : ℝ} {P0 : ℝ → ℝ}
    (v : CoefficientFamily h j σ P0) (B : ℝ) (hσ : 0 < σ) :
    Continuous (fun p : SourceParameter B × (ℝ × ℝ) ↦ qModel v B p.1 p.2) := by
  have hr : Continuous (fun p : SourceParameter B × (ℝ × ℝ) ↦
      NaturalEntrance.sourceJets v.epsilon_pos (NaturalEntrance.referencePair v) p.1.1 1) :=
    (continuous_apply 1).comp
      ((NaturalEntrance.sourceJets_continuous v.epsilon_pos (NaturalEntrance.referencePair v)).comp
        (continuous_fst.comp continuous_fst))
  let m : SourceParameter B × (ℝ × ℝ) → ((Point × ℝ) × (Fin 5 → ℝ)) × (ℝ × ℝ) :=
    fun p ↦ (((p.1.1.val, p.1.2.1.val), p.1.2.2.val),
      (p.2.1, NaturalEntrance.sourceJets v.epsilon_pos
        (NaturalEntrance.referencePair v) p.1.1 1 + p.2.2))
  simpa only [qModel, m, Function.comp_def] using
    (qRemainder_continuous h j hσ).comp (by dsimp [m]; fun_prop : Continuous m)

/-- The source bound of (B.23), `.94 L Λ χ + 2.4 < L Λ χ + q_model`, holds uniformly over the
compact parameter space once `Λ ≥ M`, for remainders `|e| ≤ K/Λ`. At `χ = 0` the margin comes
from the axis source rather than the growing term. -/
private theorem qModel_uniform_lower {h j σ : ℝ} {P0 : ℝ → ℝ}
    (v : CoefficientFamily h j σ P0) (hsmall : NaturalAxisData.SmallParameters h j)
    (hσ : 0 < σ) (B : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ M : ℝ, 0 < M ∧ ∀ Λ : ℝ, M ≤ Λ → ∀ p : SourceParameter B,
      ∀ e : ℝ, |e| ≤ K / Λ →
        (47 / 50 : ℝ) * NaturalAxisData.L h p.1.val.2 * Λ *
            NaturalAxisData.chi h j σ p.1.val.2 + 12 / 5 <
          NaturalAxisData.L h p.1.val.2 * Λ * NaturalAxisData.chi h j σ p.1.val.2 +
            qModel v B p (1 / Λ, e) := by
  have hL : Continuous (NaturalAxisData.L h) := by unfold NaturalAxisData.L; fun_prop
  have hp : Continuous (fun p : SourceParameter B ↦ p.1.val.2) := by fun_prop
  have hcoef : Continuous (fun p : SourceParameter B ↦
      (3 / 50 : ℝ) * NaturalAxisData.L h p.1.val.2 * NaturalAxisData.chi h j σ p.1.val.2) :=
    ((continuous_const.mul (hL.comp hp)).mul
      ((NaturalEntrance.chi_continuous h j hσ).comp hp))
  have hbase : Continuous (fun p : SourceParameter B ↦ qModel v B p 0) := by
    simpa only [Function.comp_def, id_eq] using (qModel_continuous v B hσ).comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ × ℝ))))
  obtain ⟨M₀, hM₀, hmain⟩ := NaturalEntrance.compact_absorption _ _ hcoef hbase
    (fun p ↦ mul_nonneg (mul_nonneg (by norm_num)
      (NaturalAxisData.L_pos hsmall p.1.property.2).le)
      (NaturalAxisData.chi_bounds h j hσ p.1.val.2).1) (5 / 2 : ℝ) (by
        intro p hz
        have hf : (3 / 50 : ℝ) * NaturalAxisData.L h p.1.val.2 ≠ 0 :=
          mul_ne_zero (by norm_num) (NaturalAxisData.L_pos hsmall p.1.property.2).ne'
        have hchi := (mul_eq_zero.mp hz).resolve_left hf
        simp only [qModel, qRemainder, Prod.fst_zero, Prod.snd_zero,
          NaturalEntrance.reference_phiY_zero v p.1 hchi,
          NaturalEntrance.chi_zero_imp_H_zero h j hσ hchi,
          NaturalEntrance.gradient_zero_of_chi_zero h j hσ hchi,
          add_zero, zero_mul, mul_zero, zero_div, sub_zero, mul_one]
        linarith [NaturalAxisRange.base_source_lower
          (NaturalAxisRange.ofSmall hsmall) p.1.property.2])
  obtain ⟨δ, hδ, hpert⟩ := NaturalEntrance.compact_small_perturbation _
    (qModel_continuous v B hσ) (by norm_num : (0 : ℝ) < 1 / 10)
  let M := max M₀ (1 + (1 + K) / δ)
  refine ⟨M, hM₀.trans_le (le_max_left _ _), ?_⟩
  intro Λ hΛ p e he
  have hΛ0 : 0 < Λ := hM₀.trans_le ((le_max_left _ _).trans hΛ)
  have hmul := (div_lt_iff₀ hδ).mp (by linarith [le_max_right M₀ (1 + (1 + K) / δ)] :
    (1 + K) / δ < Λ)
  have ht : |1 / Λ| < δ := by
    rw [abs_of_pos (one_div_pos.mpr hΛ0), div_lt_iff₀ hΛ0]
    nlinarith
  have he' : |e| < δ := he.trans_lt (by rw [div_lt_iff₀ hΛ0]; nlinarith)
  have herror := (abs_lt.mp (hpert p ((1 / Λ), e) (by
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff] using And.intro ht he'))).1
  nlinarith [hmain Λ ((le_max_left _ _).trans hΛ) p]

/-- The compact parameter space of the axial source model. -/
abbrev AxialSourceParameter (B : ℝ) := Icc (-1 : ℝ) 1 × boundedJets B

/-- The axial source written in normalized axial jets and the three
pressure increments. Its zero-perturbation value is `Z*`. -/
noncomputable def nModel (h j : ℝ) (P0 : ℝ → ℝ) (B : ℝ)
    (p : AxialSourceParameter B) (z : Fin 4 → ℝ) : ℝ :=
  let η := p.1.val
  let v := p.2.val
  let t := z 0
  let U := NaturalAxisData.U j η + t * v 0
  let W := NaturalAxisData.W h j η -
    t * (2 * NaturalAxisData.D h * η * v 2 + NaturalAxisData.d η * v 3)
  show ℝ from -W * (t * v 4) - NaturalAxisData.A h * (1 - 2 * η * U) * U -
    (NaturalAxisData.D h * η + NaturalAxisData.d η * U) * (4 + t * v 1) -
    NaturalAxisData.d η * (deriv P0 η + z 2) +
    4 * NaturalAxisData.A h * η * (P0 η + z 1) + 2 * η * z 3

/-- Small pressure increments move the axial source model by less than `ε`, uniformly. -/
private theorem nModel_uniform_error (h j : ℝ) {P0 : ℝ → ℝ} (hP0 : ContDiff ℝ ∞ P0)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : AxialSourceParameter B, ∀ z : Fin 4 → ℝ,
      ‖z‖ < δ → |nModel h j P0 B p z - NaturalAxisData.Z h j P0 p.1| < ε := by
  have hη : Continuous (fun p : AxialSourceParameter B × (Fin 4 → ℝ) ↦ p.1.1.val) := by fun_prop
  have hd := (hP0.continuous_deriv (by simp)).comp hη
  have hv (i : Fin 5) : Continuous (fun p : AxialSourceParameter B × (Fin 4 → ℝ) ↦ p.1.2.val i) :=
    (continuous_apply i).comp (by fun_prop)
  obtain ⟨δ, hδ, he⟩ := NaturalEntrance.compact_small_perturbation
    (fun p : AxialSourceParameter B × (Fin 4 → ℝ) ↦ nModel h j P0 B p.1 p.2) (by
      dsimp only [nModel, NaturalAxisData.U, NaturalAxisData.W, NaturalAxisData.D,
        NaturalAxisData.A, NaturalAxisData.d]
      fun_prop) hε
  have h0 (p : AxialSourceParameter B) : nModel h j P0 B p 0 = NaturalAxisData.Z h j P0 p.1 := by
    simp only [nModel, Pi.zero_apply, zero_mul, mul_zero, add_zero,
      NaturalAxisData.Z, NaturalAxisData.H, zero_sub]
    ring
  refine ⟨δ, hδ, fun p z hz ↦ ?_⟩
  simpa only [h0] using he p z hz

/-! ## The compact models agree with the profile sources -/

section Models

variable {D : RadialDomain} (P : Profiles D)

/-- A normalized bound along the ray bounds the radial average. -/
theorem average_error_bound {F : ProfileHistories.Field} (hF : ContDiffOn ℝ ∞ F D.carrier)
    {p : Point} (hp : p ∈ D.carrier) {Λ b B : ℝ}
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, |Λ * (F (t * p.1, p.2) - b)| ≤ B) :
    |Λ * (average F p - b)| ≤ B := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ F (t * p.1, p.2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact hF.continuousOn.comp (by fun_prop) (fun t ht ↦ D.scale_mem p hp t ht)
  have he : Λ * (average F p - b) =
      ∫ t in (0 : ℝ)..1, Λ * (F (t * p.1, p.2) - b) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul, ProfileHistories.average]
  rw [he]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
    (f := fun t ↦ Λ * (F (t * p.1, p.2) - b)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      simpa only [Real.norm_eq_abs] using hbound t ⟨ht.1.le, ht.2⟩
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hb

/-- The normalized jets entering the angular source model. -/
@[expose] noncomputable def qJets (j σ h Λ φ : ℝ) (p : Point) : Fin 5 → ℝ :=
  ![φ, Λ * (P.U p - NaturalAxisData.U j p.2),
    Λ * (P.Ubar p - NaturalAxisData.U j p.2),
    Λ * (average (parameterPartial P.U) p - 4),
    parameterPartial P.f p / P.f p - Λ * realGradient h j σ p.2]

/-- The normalized jets entering the axial source model. -/
noncomputable def nJets (j Λ : ℝ) (p : Point) : Fin 5 → ℝ :=
  ![Λ * (P.U p - NaturalAxisData.U j p.2),
    Λ * (parameterPartial P.U p - 4),
    Λ * (P.Ubar p - NaturalAxisData.U j p.2),
    Λ * (average (parameterPartial P.U) p - 4),
    Λ * (p.1 * radialPartial P.U p)]

/-- The pressure increments entering the axial source model. -/
noncomputable def pressureJets (Λ : ℝ) (p : Point) : Fin 4 → ℝ :=
  ![1 / Λ, P.pressure p - P.pressure0 p.2,
    parameterPartial P.pressure p - deriv P.pressure0 p.2,
    p.1 * P.f p ^ 2]

/-- `S_q` is `L Λ χ` plus the compact remainder evaluated at the normalized jets. -/
theorem sourceQ_model (h j σ : ℝ) {Λ φ Y θ r : ℝ} (hΛ : Λ ≠ 0)
    (hφ : (1 / 8 : ℝ) ≤ φ) (p : Point)
    (hrad : p.1 * radialPartial P.f p / P.f p = θ * Y * r / φ) :
    sourceQ P h p = NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 +
      qRemainder h j σ (Y, p.2) θ (qJets P j σ h Λ φ p) (1 / Λ) r := by
  have hg := NaturalProfile.gradient_identity h j σ p.2
  simp only [qRemainder, qJets, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, max_eq_right hφ]
  rw [← hrad]
  unfold sourceQ logSlope Profiles.W
  unfold NaturalAxisData.W NaturalAxisData.H at hg ⊢
  change _ = _
  simp only [NaturalAxisData.D, NaturalAxisData.d, StressAlgebra.axialExponent,
    StressAlgebra.coordinateFactor] at hg ⊢
  field_simp [hΛ]
  linear_combination -(2 * Λ) * hg

/-- The axial source is the compact model evaluated at the normalized jets. -/
private theorem sourceN_model (h j : ℝ) {Λ B : ℝ} (hΛ : Λ ≠ 0)
    (p : Point) (hη : p.2 ∈ Icc (-1 : ℝ) 1)
    (hv : nJets P j Λ p ∈ Metric.closedBall (0 : Fin 5 → ℝ) B) :
    P.axialSource h p = nModel h j P.pressure0 B
      (⟨p.2, hη⟩, ⟨nJets P j Λ p, hv⟩) (pressureJets P Λ p) := by
  simp only [nModel, nJets, pressureJets, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  unfold Profiles.axialSource StressAlgebra.axialSource Profiles.W
  unfold NaturalAxisData.W NaturalAxisData.d NaturalAxisData.D NaturalAxisData.A
  unfold StressAlgebra.axialExponent StressAlgebra.velocityExponent StressAlgebra.coordinateFactor
  field_simp [hΛ] ; ring

/-- A vector of five reals of absolute value at most `B` lies in the ball of radius `B`. -/
private theorem vec_mem_closedBall {B a b c d e : ℝ} (hB : 0 ≤ B) (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hc : |c| ≤ B) (hd : |d| ≤ B) (he : |e| ≤ B) :
    ![a, b, c, d, e] ∈ Metric.closedBall (0 : Fin 5 → ℝ) B := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
  intro i
  fin_cases i <;> assumption

/-- Bounded normalized fields put the angular jets in the ball of radius `B`. -/
theorem qJets_bound (h j σ : ℝ) {Λ B φ : ℝ} (hB : 0 ≤ B) {p : Point}
    (hφ : |φ| ≤ B)
    (hu : |Λ * (P.U p - NaturalAxisData.U j p.2)| ≤ B)
    (hv : |Λ * (P.Ubar p - NaturalAxisData.U j p.2)| ≤ B)
    (hvη : |Λ * (average (parameterPartial P.U) p - 4)| ≤ B)
    (hfη : |parameterPartial P.f p / P.f p - Λ * realGradient h j σ p.2| ≤ B) :
    qJets P j σ h Λ φ p ∈ Metric.closedBall (0 : Fin 5 → ℝ) B :=
  vec_mem_closedBall hB hφ hu hv hvη hfη

end Models

/-! ## Exact agreement with the natural entrance histories -/

section NaturalAgreement

open NaturalAxisBridge NaturalProfile ReferencePath

/-- For a natural solution the radial average of `U` is `V`. -/
private theorem natural_average_eq {h j Λ : ℝ} {P0 a : ℝ → ℝ}
    {f U V Pr : ProfileHistories.Field} (hs : IsNaturalSolution h j Λ P0 a f U V Pr)
    {p : Point} (hp : p ∈ domain Λ) : ProfileHistories.average U p = V p := by
  by_cases hx : p.1 = 0
  · have he : p = (0, p.2) := Prod.ext hx rfl
    rw [he, average_at_axis, hs.U_axis p.2 hp.2, hs.average_axis p.2 hp.2]
  · rw [average_eq_quotient U hx]
    change (∫ X in (0 : ℝ)..p.1, U (X, p.2)) / p.1 = V p
    rw [← hs.average_integral p hp, mul_div_cancel_left₀ _ hx]

variable (N : ReferencePath.Input)

/-- Before the cutoff the reference fields `f`, `U` and the radial average of `U` agree with the
natural ones near each point. -/
private theorem ref_natural_eventuallyEq {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    {p : Point} (hη : p.2 ∈ parameterInterval)
    (hX : p.1 < N.endpoint * Real.exp δ) :
    N.refF δ =ᶠ[𝓝 p] N.f ∧ N.refU δ =ᶠ[𝓝 p] N.U ∧
      ProfileHistories.average (N.refU δ) =ᶠ[𝓝 p] ProfileHistories.average N.U := by
  have he : {q : Point | q.1 < N.endpoint * Real.exp δ ∧ q.2 ∈ parameterInterval} ∈ 𝓝 p :=
    ((isOpen_lt continuous_fst continuous_const).inter
      (parameterInterval_open.preimage continuous_snd)).mem_nhds ⟨hX, hη⟩
  have hpos : 0 < N.endpoint * Real.exp δ := mul_pos N.endpoint_pos (Real.exp_pos _)
  refine ⟨?_, ?_, ?_⟩ <;> filter_upwards [he] with q hq
  · exact N.refF_eq_natural hδ hδT hq.2 hq.1.le
  · exact N.refU_eq_natural hδ hδT hq.2 hq.1.le
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact N.refU_eq_natural hδ hδT (p := (t * q.1, q.2)) hq.2
      ((mul_le_mul_of_nonneg_left hq.1.le ht.1).trans (mul_le_of_le_one_left hpos.le ht.2))

end NaturalAgreement

section ReferenceHistories

open NaturalAxisBridge NaturalProfile ReferencePath

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
variable (F : NaturalEntrance.CoefficientProfile d Λ C) (hΛ : 0 < Λ)

/-- The reference profiles: the pressure and stock fields are the histories of the reference
continuation. -/
@[expose] noncomputable def referenceProfiles {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (hP0 : ContDiff ℝ ∞ P0) : Profiles (Input.ofNatural hΛ F.family).radialDomain :=
  (Input.ofNatural hΛ F.family).histories hδ hδT P0 hP0

/-- The reference domain contains `X ≥ 0`, `η ∈ [-1, 1]`. -/
theorem reference_mem {p : Point} (hX : 0 ≤ p.1) (hη : p.2 ∈ Icc (-1 : ℝ) 1) :
    p ∈ (Input.ofNatural hΛ F.family).radialDomain.carrier := by
  refine ⟨?_, NaturalAxisCoefficients.original_interval_interior hη⟩
  change -20 < Λ * p.1
  exact lt_of_lt_of_le (by norm_num) (mul_nonneg hΛ.le hX)

/-- For `X ≤ 4/Λ` the reference source equals the natural entrance source. -/
private theorem reference_sourceQ_natural {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (hP0 : ContDiff ℝ ∞ P0) {p : Point} (hp : p ∈ domain Λ) (hX : p.1 ≤ 4 / Λ) :
    sourceQ (referenceProfiles F hΛ hδ hδT hP0) h p =
      NaturalEntrance.Sq h F.family.f F.family.U F.family.Ubar p := by
  let N := Input.ofNatural hΛ F.family
  let P := referenceProfiles F hΛ hδ hδT hP0
  have hpN : p ∈ N.radialDomain.carrier := ⟨hp.1.1, hp.2⟩
  have hc : p.1 < N.endpoint * Real.exp δ := hX.trans_lt (by
    change 4 / Λ < 4 / Λ * Real.exp δ
    nlinarith [Real.one_lt_exp_iff.mpr hδ, show (0 : ℝ) < 4 / Λ by positivity])
  obtain ⟨hf, hu, hav⟩ := ref_natural_eventuallyEq N hδ hδT (p := p) hp.2 hc
  replace hav := hav.trans (by
    filter_upwards [(domain_isOpen Λ).mem_nhds hp] with q hq
    exact natural_average_eq F.family.natural hq)
  have hfv : P.f p = F.family.f p := hf.eq_of_nhds
  have huv : P.U p = F.family.U p := hu.eq_of_nhds
  have hvv : P.Ubar p = F.family.Ubar p := hav.eq_of_nhds
  have hfD : fderiv ℝ P.f p = fderiv ℝ F.family.f p := hf.fderiv_eq
  have hvD : fderiv ℝ P.Ubar p = fderiv ℝ F.family.Ubar p := hav.fderiv_eq
  have hn := (domain_isOpen Λ).mem_nhds hp
  have hfx : radialPartial P.f p = partialY F.family.f p := by
    rw [radialPartial, hfD]
    exact ReferenceJetBounds.radialPartial_eq_partialY (F.family.natural.f_smooth.contDiffAt hn)
  have hfe : parameterPartial P.f p = partialEta F.family.f p := by
    rw [parameterPartial, hfD]
    exact ReferenceJetBounds.parameterPartial_eq_partialEta
      (F.family.natural.f_smooth.contDiffAt hn)
  have hve : parameterPartial P.Ubar p = partialEta F.family.Ubar p := by
    rw [parameterPartial, hvD]
    exact ReferenceJetBounds.parameterPartial_eq_partialEta
      (F.family.natural.average_smooth.contDiffAt hn)
  change sourceQ P h p = _
  rw [sourceQ, logSlope, P.W_formula h hpN, hfv, huv, hvv, hfx, hfe, hve]
  rfl

/-- For `X ≤ 4/Λ` the reference `p₁` equals the natural entrance `p₁`. -/
private theorem reference_p1_natural {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (hP0 : ContDiff ℝ ∞ P0) (hsmall : NaturalAxisData.SmallParameters h j)
    {p : Point} (hη : p.2 ∈ Icc (-1 : ℝ) 1) (hX : 0 < p.1) (ha : p.1 ≤ 4 / Λ) :
    p1 (referenceProfiles F hΛ hδ hδT hP0) h p = NaturalEntrance.p1 F.family.f p := by
  let N := Input.ofNatural hΛ F.family
  let P := referenceProfiles F hΛ hδ hδT hP0
  have hY : Λ * p.1 ≤ 4 := by nlinarith [(le_div_iff₀ hΛ).mp ha]
  have hpoint : rescalePoint Λ p ∈ NaturalEntrance.entranceSet :=
    ⟨⟨mul_nonneg hΛ.le hX.le, by change Λ * p.1 ≤ 41 / 10; linarith⟩, hη⟩
  have hp := NaturalEntrance.entrance_mem_strip hpoint
  have hfp : P.f p = F.family.f p := N.refF_eq_natural_initial δ ha
  have hsegment (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) p.1) :
      (x, p.2) ∈ domain Λ ∧ x ≤ 4 / Λ ∧ 0 ≤ x := by
    have hx' : x ∈ Icc (0 : ℝ) p.1 := (uIcc_of_le hX.le ▸ hx)
    exact ⟨NaturalProfile.domain_segment hΛ hp hx, hx'.2.trans ha, hx'.1⟩
  have hfun : primitive (P.angularSource h) p =
      ∫ x in (0 : ℝ)..p.1, (2 * x * F.family.f (x, p.2)) *
        NaturalEntrance.Sq h F.family.f F.family.U F.family.Ubar (x, p.2) := by
    unfold primitive
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    obtain ⟨hxn, hxa, hx0⟩ := hsegment x hx
    have hxnN := reference_mem F hΛ (p := (x, p.2)) hx0 hη
    have hpos := N.refF_pos δ hxnN hx0
    rw [angularSource_eq P hxnN hpos.ne', reference_sourceQ_natural F hΛ hδ hδT hP0 hxn hxa]
    change (2 * x * N.refF δ (x, p.2)) * _ = _
    rw [N.refF_eq_natural_initial δ hxa]
    rfl
  have hfn : ∀ x ∈ uIcc (0 : ℝ) p.1, F.family.f (x, p.2) ≠ 0 := by
    intro x hx
    obtain ⟨hxn, hxa, hx0⟩ := hsegment x hx
    exact (F.family.positive (x, p.2) hxn (mul_nonneg hΛ.le hx0)
      (by have hh := (le_div_iff₀ hΛ).mp hxa; linarith)).ne'
  have hreg := NaturalEntrance.p1_eq_scaled_regularAngularLag F.family.natural hΛ hp
    hX.ne' (NaturalAxisData.L_pos hsmall hη).ne' hfn
  change NaturalEntrance.p1 F.family.f p = p.1 * NaturalEntrance.regularAngularLag h
    F.family.f F.family.U F.family.Ubar p / NaturalAxisData.L h p.2 at hreg
  rw [hreg]
  change p.1 * (primitive (P.angularSource h) p / (p.1 * (2 * p.1 * P.f p))) /
      NaturalAxisData.L h p.2 = _
  rw [hfun, hfp]
  rfl

end ReferenceHistories

section ReferenceMonotonicity

open NaturalAxisBridge NaturalProfile ReferencePath

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
variable (E : NaturalEntrance.EntranceProfile d Λ C) (hΛ : 0 < Λ)

/-- The reference angular profile is radially nonincreasing. -/
private theorem reference_radial_nonpos {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (hP0 : ContDiff ℝ ∞ P0) {p : Point} (hX : 0 < p.1)
    (hη : p.2 ∈ Icc (-1 : ℝ) 1) :
    radialPartial (referenceProfiles E.profile hΛ hδ hδT hP0).f p ≤ 0 := by
  let N := Input.ofNatural hΛ E.profile.family
  let P := referenceProfiles E.profile hΛ hδ hδT hP0
  have hp := reference_mem E.profile hΛ hX.le hη
  have hf : 0 < P.f p := N.refF_pos δ hp hX.le
  have hd := (radialPartial_hasDerivAt N.radialDomain P.f_smooth hp).log hf.ne'
  have hderiv : deriv (fun X ↦ Real.log (N.refF δ (X, p.2))) p.1 =
      radialPartial P.f p / P.f p := hd.deriv
  have hdot : p.1 * radialPartial P.f p / P.f p ≤ 0 := by
    by_cases ht : N.logTime p.1 < rampLimit
    · have hs := N.same_radius_log_slope hδ hδT (p := p)
        (original_interval_interior hη) hX ht
      rw [hderiv] at hs
      have hen : rescalePoint Λ p ∈ NaturalEntrance.entranceSet := by
        have he : Real.exp (N.logTime p.1) < 41 / 40 := by
          simpa only [rampLimit, Real.exp_log (by norm_num : (0 : ℝ) < 41 / 40)] using
            Real.exp_lt_exp.mpr ht
        have hr := N.fromLog_scaled (N.logTime p.1, p.2)
        rw [N.fromLog_logTime hX] at hr
        change Λ * p.1 = 4 * Real.exp (N.logTime p.1) at hr
        exact ⟨⟨mul_nonneg hΛ.le hX.le, by change Λ * p.1 ≤ 41 / 10; linarith⟩, hη⟩
      have hn := E.slope_positive p hen hX
      have hnat := ReferenceJetBounds.radialPartial_eq_partialY
        (E.profile.family.natural.f_smooth.contDiffAt
          ((domain_isOpen Λ).mem_nhds (NaturalEntrance.entrance_mem_strip hen)))
      change radialPartial E.profile.family.f p = partialY E.profile.family.f p at hnat
      have hnonpos : p.1 * radialPartial N.f p / N.f p ≤ 0 := by
        change p.1 * radialPartial E.profile.family.f p / E.profile.family.f p ≤ 0
        rw [hnat]
        change 0 < -2 * p.1 * partialY E.profile.family.f p / E.profile.family.f p at hn
        linarith [show -2 * p.1 * partialY E.profile.family.f p / E.profile.family.f p =
            -2 * (p.1 * partialY E.profile.family.f p / E.profile.family.f p) by ring]
      rw [mul_div_assoc, hs]
      exact mul_nonpos_of_nonneg_of_nonpos (slopeCutoff_mem δ (N.logTime p.1)).1 hnonpos
    · have hc := slopeCutoff_zero hδ (hδT.le.trans (le_of_not_gt ht))
      have hz := (N.log_refF_hasDerivAt hδ hδT (p := p) (original_interval_interior hη) hX).deriv
      rw [hc, zero_mul, zero_div, hderiv] at hz
      rw [mul_div_assoc, hz, mul_zero]
  nlinarith [(div_le_iff₀ hf).mp hdot]

/-- The reference angular profile is antitone along each ray. -/
theorem reference_antitone {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (hP0 : ContDiff ℝ ∞ P0) {R η : ℝ} (_ : 0 ≤ R)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    AntitoneOn (fun X ↦ (referenceProfiles E.profile hΛ hδ hδT hP0).f (X, η)) (Icc 0 R) := by
  let N := Input.ofNatural hΛ E.profile.family
  let P := referenceProfiles E.profile hΛ hδ hδT hP0
  have hp (X : ℝ) (hx : X ∈ Icc (0 : ℝ) R) : (X, η) ∈ N.radialDomain.carrier :=
    reference_mem E.profile hΛ (p := (X, η)) hx.1 hη
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 R)
  · exact (radial_slice_continuous N.radialDomain P.f_smooth η).mono (fun X hx ↦ hp X hx)
  · intro X hx
    exact (radialPartial_hasDerivAt N.radialDomain P.f_smooth
      (hp X (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro X hx
    have hXi : X ∈ Ioo (0 : ℝ) R := by simpa only [interior_Icc] using hx
    rw [(radialPartial_hasDerivAt N.radialDomain P.f_smooth (hp X (interior_subset hx))).deriv]
    exact reference_radial_nonpos E hΛ hδ hδT hP0 (p := (X, η)) hXi.1 hη

end ReferenceMonotonicity

/-! ## A normalization chosen before the cutoff time controls pressure -/

section SmallPressure

variable {D : RadialDomain} (P : Profiles D)

/-- On `X ≤ 110`, `Λ ≥ 1 + 1/ε` and `C ≥ 1 + 220K²/ε` make the pressure jets smaller than `ε`, as in
(B.24). -/
private theorem pressureJets_small {p : Point} (hp : p ∈ D.carrier)
    (hX : p.1 ∈ Icc (0 : ℝ) 110) {Λ C K ε : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hΛ : 1 + 1 / ε ≤ Λ) (hC : 1 + 220 * K ^ 2 / ε ≤ C)
    (hf : ∀ s ∈ Icc (0 : ℝ) p.1, |P.f (s, p.2)| ≤ K / C)
    (hfη : ∀ s ∈ Icc (0 : ℝ) p.1, |parameterPartial P.f (s, p.2)| ≤ K / C) :
    ‖pressureJets P Λ p‖ < ε := by
  have hΛ0 : 0 < Λ := by linarith [one_div_pos.mpr hε]
  have hC1 : 1 ≤ C := by linarith [(by positivity : 0 ≤ 220 * K ^ 2 / ε)]
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  have hinv : |1 / Λ| < ε := by
    rw [abs_of_pos (one_div_pos.mpr hΛ0), div_lt_iff₀ hΛ0]
    have hmul := (div_lt_iff₀ hε).mp (show 1 / ε < Λ by linarith)
    nlinarith
  have hsize : 220 * K ^ 2 / C ^ 2 < ε := by
    apply (div_lt_iff₀ (sq_pos_of_pos hC0)).mpr
    have hb := (div_lt_iff₀ hε).mp (show 220 * K ^ 2 / ε < C by linarith)
    have hh : C ≤ C ^ 2 := by nlinarith
    nlinarith
  have hvnum : p.1 * K ^ 2 ≤ 220 * K ^ 2 :=
    mul_le_mul_of_nonneg_right (hX.2.trans (by norm_num)) (sq_nonneg K)
  have hpnum : (2 * p.1) * K ^ 2 ≤ 220 * K ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [hX.2]) (sq_nonneg K)
  have hval : |P.pressure p - P.pressure0 p.2| < ε := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := p.1) (C := (K / C) ^ 2) (f := fun s ↦ P.f (s, p.2) ^ 2) fun s hs ↦ by
        rw [uIoc_of_le hX.1] at hs
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf s ⟨hs.1.le, hs.2⟩) 2
    simp only [Profiles.pressure, add_sub_cancel_left, primitive]
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hX.1] at hbound
    refine lt_of_le_of_lt ?_ ((div_le_div_of_nonneg_right hvnum (sq_nonneg C)).trans_lt hsize)
    convert! hbound using 1 ; ring
  have hpar : |parameterPartial P.pressure p - deriv P.pressure0 p.2| < ε := by
    rw [P.parameterPartial_pressure hp, add_sub_cancel_left,
      parameterPartial_primitive D (P.f_smooth.pow 2) hp, primitive,
      intervalIntegral.integral_congr fun s hs ↦ parameterPartial_square P (D.segment_mem hp hs)]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := p.1) (C := 2 * (K / C) ^ 2)
      (f := fun s ↦ 2 * P.f (s, p.2) * parameterPartial P.f (s, p.2)) fun s hs ↦ by
        rw [uIoc_of_le hX.1] at hs
        have := div_nonneg hK hC0.le
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, sq, ← mul_assoc]
        gcongr
        exacts [hf s ⟨hs.1.le, hs.2⟩, hfη s ⟨hs.1.le, hs.2⟩]
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hX.1] at hbound
    refine lt_of_le_of_lt ?_ ((div_le_div_of_nonneg_right hpnum (sq_nonneg C)).trans_lt hsize)
    convert! hbound using 1 ; ring
  have hdot : |p.1 * P.f p ^ 2| < ε := by
    have hfp : |P.f p| ≤ K / C := by simpa only [Prod.eta] using hf p.1 ⟨hX.1, le_rfl⟩
    rw [abs_mul, abs_of_nonneg hX.1, abs_pow]
    refine lt_of_le_of_lt ?_ ((div_le_div_of_nonneg_right hvnum (sq_nonneg C)).trans_lt hsize)
    rw [mul_div_assoc, ← div_pow]
    gcongr
    exact hX.1
  refine (pi_norm_lt_iff (x := pressureJets P Λ p) hε).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  exacts [hinv, hval, hpar, hdot]

end SmallPressure

/-! ## Cone comparison for the reference histories -/

/-- The conclusions of Lemma B.4 that Proposition B.5 uses: on the hold region the source bound
of (B.23) holds and the cone quantity exceeds `9/4` from `X₀ = 4/Λ` on. -/
structure ReferenceBoundsOnHold {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} (F : NaturalEntrance.CoefficientProfile d Λ C)
    (hΛ : 0 < Λ) {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < ReferencePath.rampLimit)
    (hP0 : ContDiff ℝ ∞ P0) : Prop where
  /-- `S_q > .94 L Λ χ + 2.4`. -/
  source_lower : ∀ p ∈ holdRegion,
    (47 / 50 : ℝ) * NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 + 12 / 5 <
      sourceQ (referenceProfiles F hΛ hδ hδT hP0) h p
  /-- `p₁ + p₂²/p₁ > 9/4` from `X₀ = 4/Λ` on. -/
  cone_margin : ∀ p ∈ holdRegion, 4 / Λ ≤ p.1 →
    (9 / 4 : ℝ) < coneSize (referenceProfiles F hΛ hδ hδT hP0) h p

section ConeComparison

open NaturalProfile ReferencePath

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
variable (E : NaturalEntrance.EntranceProfile d Λ C) (hΛ : 0 < Λ)
variable {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit) (hP0 : ContDiff ℝ ∞ P0)

/-- The source bound of (B.23), an axial source within `ν/2` of `Z` and `|f| ≤ K/C` on the hold
region give `ReferenceBoundsOnHold`, through the comparison equations (B.25) for the
primitive-defined stocks. -/
private theorem bounds_from_sources (hsmall : NaturalAxisData.SmallParameters h j) (hσ : 0 < σ)
    {K ν : ℝ} (hK : 0 < K) (hν : 0 < ν) (hC : 0 < C)
    (hcut : ∀ η ∈ Icc (-1 : ℝ) 1, |NaturalAxisData.Z h j P0 η| ≤ ν →
      99 / 100 < NaturalAxisData.chi h j σ η)
    (hCbig : 18 * K / ((4 / Λ) * (ν / 2)) < C)
    (hq : ∀ p ∈ holdRegion,
      (47 / 50 : ℝ) * NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 + 12 / 5 <
        sourceQ (referenceProfiles E.profile hΛ hδ hδT hP0) h p)
    (hn : ∀ p ∈ holdRegion,
      |(referenceProfiles E.profile hΛ hδ hδT hP0).axialSource h p - NaturalAxisData.Z h j P0 p.2| <
        ν / 2)
    (hfbound : ∀ p ∈ holdRegion, |(referenceProfiles E.profile hΛ hδ hδT hP0).f p| ≤ K / C) :
    ReferenceBoundsOnHold E.profile hΛ hδ hδT hP0 := by
  let P := referenceProfiles E.profile hΛ hδ hδT hP0
  let N := Input.ofNatural hΛ E.profile.family
  refine ⟨hq, fun p hp haX ↦ ?_⟩
  have ha : (0 : ℝ) < 4 / Λ := by positivity
  have hX := ha.trans_le haX
  have hdom := reference_mem E.profile hΛ hp.1.1 hp.2
  have hL := NaturalAxisData.L_pos hsmall hp.2
  have hfpos (s : ℝ) (hs : s ∈ Icc 0 p.1) : 0 < P.f (s, p.2) :=
    N.refF_pos δ (reference_mem E.profile hΛ (p := (s, p.2)) hs.1 hp.2) hs.1
  have hmono := reference_antitone E hΛ hδ hδT hP0 hX.le hp.2
  have hq' (s : ℝ) (hs : s ∈ Icc 0 p.1) :
      (47 / 50 : ℝ) * NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 + 12 / 5 <
        sourceQ P h (s, p.2) := hq (s, p.2) ⟨⟨hs.1, hs.2.trans hp.1.2⟩, hp.2⟩
  have hqpos : 0 ≤ (47 / 50 : ℝ) * NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 :=
    mul_nonneg (by positivity) (NaturalAxisData.chi_bounds h j hσ p.2).1
  have hpos : 0 < p1 P h p :=
    (by positivity : (0 : ℝ) < 12 / 5 * p.1 / (2 * NaturalAxisData.L h p.2)).trans_le
      (p1_lower_from_source P hdom hX h hL (by norm_num) hfpos hmono
        fun s hs ↦ by linarith [hq' s hs])
  apply cone_margin_of_dichotomy hpos
  by_cases hchi : 99 / 100 ≤ NaturalAxisData.chi h j σ p.2
  · left
    refine p1_preserves_lower P hdom h hL ha haX (by norm_num) hqpos ?_ hfpos hmono
      (fun s hs ↦ by linarith [hq' s ⟨ha.le.trans hs.1, hs.2⟩]) ?_
    · have he : (47 / 50 : ℝ) * NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 *
          (4 / Λ) = 94 / 25 * NaturalAxisData.L h p.2 * NaturalAxisData.chi h j σ p.2 := by grind
      rw [he]
      nlinarith
    · rw [reference_p1_natural E.profile hΛ hδ hδT hP0 hsmall (p := (4 / Λ, p.2)) hp.2 ha le_rfl]
      exact (E.profile.family.slope p.2 (original_interval_interior hp.2) hchi).le
  · right
    have hZ : ν < |NaturalAxisData.Z h j P0 p.2| :=
      lt_of_not_ge fun hh ↦ hchi (hcut p.2 hp.2 hh).le
    have hdev := ns_deviation_bound P hdom hX h hL (Z := NaturalAxisData.Z h j P0 p.2)
      (ε := ν / 2) fun s hs ↦ (hn (s, p.2) ⟨⟨hs.1, hs.2.trans hp.1.2⟩, hp.2⟩).le
    have ht := abs_sub_abs_le_abs_sub (NaturalAxisData.Z h j P0 p.2 / NaturalAxisData.L h p.2)
      (ns P h p)
    rw [abs_sub_comm, abs_div, abs_of_pos hL] at ht
    have hL1 := NaturalEntrance.L_le_one (NaturalAxisRange.ofSmall hsmall) p.2
    have h1 : ν / 2 ≤ (|NaturalAxisData.Z h j P0 p.2| - ν / 2) / NaturalAxisData.L h p.2 := by
      rw [le_div_iff₀ hL]; nlinarith
    rw [sub_div] at h1
    exact p2_large_of_small_f P hp.1.2 h ha haX hK hC (by positivity)
      (hfpos p.1 ⟨hX.le, le_rfl⟩) ((le_abs_self (P.f p)).trans (hfbound p hp)) (by linarith)
      hCbig

end ConeComparison

/-! ## Passing from the bounded concrete jets to the sources -/

/-- The hold region is star-shaped along rays. -/
private theorem holdRegion_scale {p : Point} (hp : p ∈ holdRegion) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (t * p.1, p.2) ∈ holdRegion := by
  refine ⟨⟨mul_nonneg ht.1 hp.1.1, ?_⟩, hp.2⟩
  exact (mul_le_of_le_one_left hp.1.1 ht.2).trans hp.1.2

/-- Normalized bounds on `U` and `∂_η U` pass to the radial averages. -/
theorem normalized_history_bounds {D : RadialDomain} (P : Profiles D)
    {Λ B j : ℝ}
    (hU : ∀ p ∈ holdRegion, |Λ * (P.U p - NaturalAxisData.U j p.2)| ≤ B)
    (hUη : ∀ p ∈ holdRegion, |Λ * (parameterPartial P.U p - 4)| ≤ B)
    {p : Point} (hp : p ∈ holdRegion) (hpD : p ∈ D.carrier) :
    |Λ * (P.Ubar p - NaturalAxisData.U j p.2)| ≤ B ∧
      |Λ * (average (parameterPartial P.U) p - 4)| ≤ B :=
  ⟨average_error_bound P.U_smooth hpD fun t ht ↦ hU (t * p.1, p.2) (holdRegion_scale hp ht),
    average_error_bound (parameterPartial_smooth D P.U_smooth) hpD
      fun t ht ↦ hUη (t * p.1, p.2) (holdRegion_scale hp ht)⟩

/-! ## The ordered, constructed reference continuation -/

/-- Lemma B.4 for the reference path and its histories. The scale threshold `M` is fixed before
`Λ`, the normalization threshold `C₀` before `C`, and the cutoff bound `r` on `δ` last. -/
theorem exists_reference_bounds {h j σ ν : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) (hsmall : NaturalAxisData.SmallParameters h j)
    (hσ : 0 < σ) (hP0 : ContDiff ℝ ∞ P0) (hν : 0 < ν)
    (hcut : ∀ η ∈ Icc (-1 : ℝ) 1, |NaturalAxisData.Z h j P0 η| ≤ ν →
      99 / 100 < NaturalAxisData.chi h j σ η) :
    ∃ M > 0, ∀ Λ : ℝ, ∀ hΛ : 0 < Λ, M ≤ Λ →
      ∃ C₀ > 0, ∀ C : ℝ, C₀ ≤ C →
        ∃ E : NaturalEntrance.EntranceProfile d Λ C,
          ∃ r > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < r →
            ∃ hδT : 2 * δ < ReferencePath.rampLimit,
              ReferenceBoundsOnHold E.profile hΛ hδ hδT hP0 := by
  obtain ⟨B, Mj, Kerr, hB, hMj, hKerr, hjets⟩ := ReferenceJetBounds.ordered_reference_bounds d hσ
  obtain ⟨Mq, _, hqmodel⟩ := qModel_uniform_lower d.coefficients hsmall hσ B hKerr
  obtain ⟨Me, _, hentrance⟩ := NaturalEntrance.exists_entranceProfile d hsmall hσ hP0 hν hcut
  obtain ⟨τ, hτ, hnmodel⟩ := nModel_uniform_error h j hP0 B (ε := ν / 2) (div_pos hν (by norm_num))
  let M := max Mj (max Mq (max Me (1 + 1 / τ)))
  refine ⟨M, hMj.trans_le (le_max_left _ _), ?_⟩
  intro Λ hΛ hM
  obtain ⟨hscalej, hscaleq, hscalee, hscalen⟩ : Mj ≤ Λ ∧ Mq ≤ Λ ∧ Me ≤ Λ ∧ 1 + 1 / τ ≤ Λ := by
    simpa only [M, max_le_iff] using hM
  obtain ⟨K, hK, hjetΛ⟩ := hjets Λ hΛ hscalej
  let C₀ := max (d.normalizationThreshold Λ)
    (max (NaturalEntrance.entranceNormalization d Λ ν)
      (max (1 + 220 * K ^ 2 / τ) (1 + 18 * K / ((4 / Λ) * (ν / 2)))))
  have hC₀ : 0 < C₀ := (Real.exp_pos _).trans_le (le_max_left _ _)
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC
  obtain ⟨hnormal, hentry, hpressure, hcone⟩ : d.normalizationThreshold Λ ≤ C ∧
      NaturalEntrance.entranceNormalization d Λ ν ≤ C ∧ 1 + 220 * K ^ 2 / τ ≤ C ∧
      1 + 18 * K / ((4 / Λ) * (ν / 2)) ≤ C := by
    simpa only [C₀, max_le_iff] using hC
  have hCpos : 0 < C := hC₀.trans_le hC
  obtain ⟨E⟩ := hentrance Λ hscalee C hentry
  obtain ⟨r, hr, hlastChoice⟩ := hjetΛ C hnormal E.profile
  refine ⟨E, r, hr, ?_⟩
  intro δ hδ hδr
  obtain ⟨hc, hj, hsamples⟩ := hlastChoice δ hδ hδr
  refine ⟨hc.length_bound, ?_⟩
  let P := referenceProfiles E.profile hΛ hδ hc.length_bound hP0
  have hJ : ReferenceJetBounds.JetBounds h j σ Λ C B K P.f P.U := hj
  have hB0 : 0 ≤ B := by linarith
  have hhistory (p : Point) (hp : p ∈ holdRegion) :
      |Λ * (P.Ubar p - NaturalAxisData.U j p.2)| ≤ B ∧
      |Λ * (average (parameterPartial P.U) p - 4)| ≤ B :=
    normalized_history_bounds P hJ.axial_value hJ.axial_parameter hp
      (reference_mem E.profile hΛ hp.1.1 hp.2)
  have hsourceq (p : Point) (hp : p ∈ holdRegion) :
      (47 / 50 : ℝ) * NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 + 12 / 5 <
        sourceQ P h p := by
    by_cases hnat : p.1 ≤ 4 / Λ
    · have hY : Λ * p.1 ≤ 4 := by nlinarith [(le_div_iff₀ hΛ).mp hnat]
      have hpoint : NaturalProfile.rescalePoint Λ p ∈ NaturalEntrance.entranceSet :=
        ⟨⟨mul_nonneg hΛ.le hp.1.1, by change Λ * p.1 ≤ 41 / 10; linarith⟩, hp.2⟩
      have he := reference_sourceQ_natural E.profile hΛ hδ hc.length_bound hP0
        (NaturalEntrance.entrance_mem_strip hpoint) hnat
      change sourceQ P h p = _ at he
      rw [he]
      have hh := E.source_lower p hpoint
      have hnonneg : 0 ≤ NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 :=
        mul_nonneg (mul_nonneg (NaturalAxisData.L_pos hsmall hp.2).le hΛ.le)
          (NaturalAxisData.chi_bounds h j hσ p.2).1
      nlinarith
    · obtain ⟨s⟩ := hsamples p hp (le_of_lt (lt_of_not_ge hnat))
      have hj := qJets_bound P h j σ hB0 ((abs_of_nonneg (by linarith [s.phi_lower])).trans_le
        s.phi_upper) (hJ.axial_value p hp) (hhistory p hp).1 (hhistory p hp).2
        (hJ.log_parameter p hp)
      rw [sourceQ_model P h j σ hΛ.ne' s.phi_lower p s.slope_eq]
      exact hqmodel Λ hscaleq (⟨(s.Y, p.2), s.point_mem⟩, (⟨s.theta, s.theta_mem⟩, ⟨_, hj⟩))
        s.error s.error_bound
  have hsourcen (p : Point) (hp : p ∈ holdRegion) :
      |P.axialSource h p - NaturalAxisData.Z h j P0 p.2| < ν / 2 := by
    have hdom := reference_mem E.profile hΛ hp.1.1 hp.2
    have hx : |Λ * (p.1 * radialPartial P.U p)| ≤ B := by
      simpa only [mul_assoc] using hJ.axial_radial p hp
    have hv := vec_mem_closedBall hB0 (hJ.axial_value p hp) (hJ.axial_parameter p hp)
      (hhistory p hp).1 (hhistory p hp).2 hx
    have hz : ‖pressureJets P Λ p‖ < τ :=
      pressureJets_small P hdom hp.1 hτ hK.le hscalen hpressure
        (fun s hs ↦ hJ.angular_value (s, p.2) ⟨⟨hs.1, hs.2.trans hp.1.2⟩, hp.2⟩)
        (fun s hs ↦ hJ.angular_parameter (s, p.2) ⟨⟨hs.1, hs.2.trans hp.1.2⟩, hp.2⟩)
    rw [sourceN_model P h j hΛ.ne' p hp.2 hv]
    exact hnmodel (⟨p.2, hp.2⟩, ⟨nJets P j Λ p, hv⟩) (pressureJets P Λ p) hz
  exact bounds_from_sources E hΛ hδ hc.length_bound hP0 hsmall hσ hK hν hCpos hcut
    (by linarith) hsourceq hsourcen hJ.angular_value

end NavierStokes.ReferenceBounds
