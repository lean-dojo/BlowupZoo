/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Gauge.Potential.VariableMean.Gauge
import CAS.CEGA

/-!
# Transport form of the mean gauge

The mean gauge is estimated through the moving profile `R / sqrt(q)`, using full Fréchet
derivatives, with constants uniform in the source family and in the radial transport frequency. The
steps are the scaled fiber integrals, their normalization, the variable transport gauge and its
identification with the compact primitive, the `q`-weighted bounds and the moving weighted classes.

## Main definitions

* `normalizedCutoff`: the interior cutoff in the radial ratio.
* `transportGauge`: the past integral minus the normalized cutoff times the total integral.

## Main results

* `meanClass_compactPrimitive`: the compact primitive in the `q`-length gauge keeps the moving
  mean class.
* `meanClass_pressureSource`, `meanClass_meanPressure`: the pressure source and the mean pressure
  keep the moving mean class.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 8.2: the compactly supported primitive `Ic g = I g − χm J g` of (8.4) and (8.5);
  Lemma 8.2: its class `M^α`; Proposition 8.3(i): the class of `p_m`.
-/

noncomputable section

namespace NavierStokes.VariableGaugeMean

open Set Function Filter MeasureTheory
open scoped ContDiff Topology Interval BigOperators

open WeightedRadialPrimitive RadialPullback

section MovingSupport
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The frozen jets of a gauge-supported function are radially supported in the fiber
window. -/
theorem iteratedFDeriv_supportedGauge_fiber {a b : ℝ} {ell : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f : PressureStream.Lift S → V}
    (hs : ∀ z, z.2.1 ∈ U → f z ≠ 0 → z.1 ∈ Icc (ell z.2.1 * a) (ell z.2.1 * b))
    {s : S} (hsU : s ∈ U) (j : ℕ) :
    RadialAlias.RadiallySupported (ell s * a) (ell s * b)
      (PhysicalMeanDomain.freezeSlow s (iteratedFDeriv ℝ j f)) := by
  intro p hp
  by_contra hmem
  let z : PressureStream.Lift S := (p.1, (s, p.2.2))
  have he : ContinuousAt (fun x : PressureStream.Lift S ↦ ell x.2.1) z :=
    (hell.continuousAt (hU.mem_nhds hsU)).comp continuous_snd.fst.continuousAt
  have hu : ∀ᶠ x : PressureStream.Lift S in 𝓝 z, x.2.1 ∈ U :=
    (PhysicalMeanDomain.slowDomain_open hU).mem_nhds hsU
  have hz0 : f =ᶠ[𝓝 z] (fun _ : PressureStream.Lift S ↦ (0 : V)) := by
    rcases not_and_or.mp hmem with hleft | hright
    · have hlt : z.1 < ell z.2.1 * a := lt_of_not_ge hleft
      have hv := continuous_fst.continuousAt.eventually_lt (he.mul_const a) hlt
      filter_upwards [hu, hv] with x hx hxr
      by_contra hn
      exact (not_le_of_gt hxr) (hs x hx hn).1
    · have hlt : ell z.2.1 * b < z.1 := lt_of_not_ge hright
      have hv := (he.mul_const b).eventually_lt continuous_fst.continuousAt hlt
      filter_upwards [hu, hv] with x hx hxr
      by_contra hn
      exact (not_le_of_gt hxr) (hs x hx hn).2
  have hj0 : iteratedFDeriv ℝ j f z = 0 := by
    have hew : f =ᶠ[𝓝[univ] z] (fun _ : PressureStream.Lift S ↦ (0 : V)) := by
      simpa only [nhdsWithin_univ] using hz0
    simpa only [iteratedFDerivWithin_univ, iteratedFDeriv_fun_zero, Pi.zero_apply] using
      hew.iteratedFDerivWithin_eq (𝕜 := ℝ) hz0.self_of_nhds j
  exact hp hj0

/-- Outside the open fiber window, every jet of a gauge-supported function vanishes. -/
private theorem iteratedFDeriv_zero_outsideGauge {a b : ℝ} {ell : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f : PressureStream.Lift S → V}
    (hf : ContDiff ℝ ∞ f)
    (hs : ∀ z, z.2.1 ∈ U → f z ≠ 0 → z.1 ∈ Icc (ell z.2.1 * a) (ell z.2.1 * b))
    {z : PressureStream.Lift S} (hz : z.2.1 ∈ U)
    (hR : z.1 ∉ Ioo (ell z.2.1 * a) (ell z.2.1 * b)) (j : ℕ) :
    iteratedFDeriv ℝ j f z = 0 := by
  exact MeanMomentBounds.supported_zero_outside_open
    (PhysicalMeanDomain.freezeSlow_continuous
        (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous z.2.1)
    (iteratedFDeriv_supportedGauge_fiber hU hell hs hz j) hR

end MovingSupport

section ScaledIntegrals
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ V] in
/-- Rescaling the radius maps support in `[l a, l b]` to support in `[a, b]`. -/
private theorem radialScale_supported {l a b : ℝ} (hl : 0 < l) {f : ℝ × E → V}
    (hs : RadialAlias.RadiallySupported (l * a) (l * b) f) :
    RadialAlias.RadiallySupported a b (fun z : ℝ × E ↦ f (l * z.1, z.2)) := by
  intro z hz
  have h := hs hz
  exact ⟨(mul_le_mul_iff_right₀ hl).mp h.1, (mul_le_mul_iff_right₀ hl).mp h.2⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The radial slice commutes with rescaling the radius, with frequency `M l`. -/
private theorem radialSlice_scaled {l : ℝ} (hl : l ≠ 0) (M : ℝ) (v : E)
    (f : ℝ × E → V) (z : ℝ × E) (s : ℝ) :
    radialSlice (M * l) v (fun q : ℝ × E ↦ f (l * q.1, q.2)) (z.1 / l, z.2) s =
      radialSlice M v f z (l * s) := by
  have hcoeff : (M * l) * (s - z.1 / l) = M * (l * s - z.1) := by grind
  simp only [radialSlice, hcoeff]

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
/-- Rescaling the radius keeps continuity. -/
private theorem radialScale_continuous {l : ℝ} {f : ℝ × E → V} (hf : Continuous f) :
    Continuous (fun z : ℝ × E ↦ f (l * z.1, z.2)) :=
  hf.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)

/-- The past integral commutes with rescaling the radius, with frequency `M l`. -/
private theorem pastIntegral_radialScale {a b l : ℝ} (hl : 0 < l) (M : ℝ) (v : E)
    {f : ℝ × E → V} (hf : Continuous f) (hs : RadialAlias.RadiallySupported (l * a) (l * b) f)
    (z : ℝ × E) :
    TransportPrimitive.pastIntegral M v f z = l • TransportPrimitive.pastIntegral (M * l) v
      (fun q : ℝ × E ↦ f (l * q.1, q.2)) (z.1 / l, z.2) := by
  rw [TransportPrimitive.pastIntegral_eq_radialInterval hf hs,
    TransportPrimitive.pastIntegral_eq_radialInterval (radialScale_continuous (l := l) hf)
      (radialScale_supported hl hs)]
  change (∫ s in (l * a)..z.1, radialSlice M v f z s) =
    l • ∫ s in a..(z.1 / l), radialSlice (M * l) v (fun q : ℝ × E ↦ f (l * q.1, q.2))
        (z.1 / l, z.2) s
  simp_rw [radialSlice_scaled hl.ne']
  rw [intervalIntegral.smul_integral_comp_mul_left, mul_div_cancel₀ _ hl.ne']

/-- The future integral commutes with rescaling the radius, with frequency `M l`. -/
private theorem futureIntegral_radialScale {a b l : ℝ} (hl : 0 < l) (M : ℝ) (v : E)
    {f : ℝ × E → V} (hf : Continuous f) (hs : RadialAlias.RadiallySupported (l * a) (l * b) f)
    (z : ℝ × E) :
    TransportPrimitive.futureIntegral M v f z = l • TransportPrimitive.futureIntegral (M * l) v
      (fun q : ℝ × E ↦ f (l * q.1, q.2)) (z.1 / l, z.2) := by
  rw [TransportPrimitive.futureIntegral_eq_radialInterval hf hs,
    TransportPrimitive.futureIntegral_eq_radialInterval (radialScale_continuous (l := l) hf)
      (radialScale_supported hl hs)]
  change (∫ s in z.1..(l * b), radialSlice M v f z s) =
    l • ∫ s in (z.1 / l)..b, radialSlice (M * l) v (fun q : ℝ × E ↦ f (l * q.1, q.2))
        (z.1 / l, z.2) s
  simp_rw [radialSlice_scaled hl.ne']
  rw [intervalIntegral.smul_integral_comp_mul_left, mul_div_cancel₀ _ hl.ne']

omit [NormedSpace ℝ E] in
/-- A weighted bound for a radial primitive `I` on the unit scale holds uniformly in the scale
`l ≤ L`, with the constant multiplied by `L`, when `I` commutes with rescaling the radius. -/
private theorem scaled_uniform_of_unit {a b cL cR L : ℝ} (ha : 0 < a) (hL : 0 < L) (p : ℕ)
    (P : ℝ → Prop) (I : ℝ → E → (ℝ × E → V) → ℝ × E → V)
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y : E, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b p X) →
      ∀ z : ℝ × E, z.1 ∈ Ioo a b → P z.1 → ‖I M v f z‖ ≤ K * A * logWeight cL cR a b p z.1)
    (hI : ∀ l : ℝ, 0 < l → ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported (l * a) (l * b) f → ∀ z : ℝ × E,
        I M v f z = l • I (M * l) v (fun q : ℝ × E ↦ f (l * q.1, q.2)) (z.1 / l, z.2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℝ), 0 < l → l ≤ L → ∀ (M : ℝ) (v : E) (f : ℝ × E → V),
      Continuous f → RadialAlias.RadiallySupported (l * a) (l * b) f →
      ∀ A : ℝ, 0 ≤ A →
      (∀ R, R / l ∈ Ioo a b → ∀ Y : E, ‖f (R, Y)‖ ≤ A * logWeight cL cR a b p (R / l)) →
      ∀ z : ℝ × E, z.1 / l ∈ Ioo a b → P (z.1 / l) →
      ‖I M v f z‖ ≤ K * A * logWeight cL cR a b p (z.1 / l) := by
  obtain ⟨K, hK, hb⟩ := hb
  refine ⟨L * K, mul_nonneg hL.le hK, fun l hl hlL M v f hf hs A hA hin z hz hh ↦ ?_⟩
  have hsource : ∀ R ∈ Ioo a b, ∀ Y : E,
      ‖f (l * R, Y)‖ ≤ A * logWeight cL cR a b p R := by
    intro R hR Y
    have h := hin (l * R) (by rwa [mul_div_cancel_left₀ R hl.ne']) Y
    rwa [mul_div_cancel_left₀ R hl.ne'] at h
  have h := hb (M * l) v (fun q : ℝ × E ↦ f (l * q.1, q.2)) (radialScale_continuous hf)
      (radialScale_supported hl hs) A hA hsource (z.1 / l, z.2) hz hh
  rw [hI l hl M v f hf hs z, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  calc
    _ ≤ l * (K * A * logWeight cL cR a b p (z.1 / l)) := mul_le_mul_of_nonneg_left h hl.le
    _ ≤ L * (K * A * logWeight cL cR a b p (z.1 / l)) :=
      mul_le_mul_of_nonneg_right hlL
          (mul_nonneg (mul_nonneg hK hA) (weight_pos cL cR p (logPosition_mem ha hz)).le)
    _ = _ := by ring

/-- On the left half of the log window, the past integral is bounded by `K A` times the
logarithmic weight, uniformly in the scale `l`. -/
private theorem scaled_transport_past_left_uniform {a b cL cR L : ℝ}
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℝ), 0 < l → l ≤ L → ∀ (M : ℝ) (v : E) (f : ℝ × E → V),
      Continuous f → RadialAlias.RadiallySupported (l * a) (l * b) f →
      ∀ A : ℝ, 0 ≤ A →
      (∀ R, R / l ∈ Ioo a b → ∀ Y : E, ‖f (R, Y)‖ ≤ A * logWeight cL cR a b p (R / l)) →
      ∀ z : ℝ × E, z.1 / l ∈ Ioo a b → logPosition a (z.1 / l) ≤ logLength a b / 2 →
      ‖TransportPrimitive.pastIntegral M v f z‖ ≤ K * A * logWeight cL cR a b p (z.1 / l) :=
  scaled_uniform_of_unit ha hL p (fun X ↦ logPosition a X ≤ logLength a b / 2)
    TransportPrimitive.pastIntegral (transport_past_left_uniform ha hab hcL hcR p)
    fun _ hl M v _ hf hs ↦ pastIntegral_radialScale hl M v hf hs

/-- On the right half of the log window, the future integral is bounded by `K A` times
the logarithmic weight, uniformly in the scale `l`. -/
private theorem scaled_transport_future_right_uniform {a b cL cR L : ℝ}
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℝ), 0 < l → l ≤ L → ∀ (M : ℝ) (v : E) (f : ℝ × E → V),
      Continuous f → RadialAlias.RadiallySupported (l * a) (l * b) f →
      ∀ A : ℝ, 0 ≤ A →
      (∀ R, R / l ∈ Ioo a b → ∀ Y : E, ‖f (R, Y)‖ ≤ A * logWeight cL cR a b p (R / l)) →
      ∀ z : ℝ × E, z.1 / l ∈ Ioo a b → logLength a b / 2 ≤ logPosition a (z.1 / l) →
      ‖TransportPrimitive.futureIntegral M v f z‖ ≤ K * A * logWeight cL cR a b p (z.1 / l) :=
  scaled_uniform_of_unit ha hL p (fun X ↦ logLength a b / 2 ≤ logPosition a X)
    TransportPrimitive.futureIntegral (transport_future_right_uniform ha hab hcL hcR p)
    fun _ hl M v _ hf hs ↦ futureIntegral_radialScale hl M v hf hs

end ScaledIntegrals

section ScaledNormalization
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The fixed normalization map has uniform weighted jet bounds when the
weight is read on any admissible dilated radial fiber. -/
private theorem normalizeSource_gauge_finiteJets {c e a b d : ℝ}
    (hc : 0 < c) (hce : c < e) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (cL cR : ℝ) (p m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℝ), 0 < l → c ≤ l * a → l * b ≤ e →
      ∀ (f : PressureStream.Lift S → ℝ), ContDiff ℝ ∞ f → ∀ A : ℝ, 0 ≤ A → ∀ s : S,
      (∀ j ≤ m, ∀ R, R / l ∈ Ioo a b → ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A * logWeight cL cR a b p (R / l)) →
      ∀ z : PressureStream.Lift S, z.1 / l ^ d ∈ Ioo (a ^ d) (b ^ d) → z.2.1 = s → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (normalizeSource d c f) z‖ ≤
          K * A * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (z.1 / l ^ d) := by
  obtain ⟨KC, hKC, hbC⟩ := radial_comp_finiteJets_uniform (E := S × Plane) (V := ℝ)
    (c ^ d) (e ^ d) (inverseChart_contDiff (a := c) d) m
  obtain ⟨KM, hKM, hbM⟩ := radial_multiplier_finiteJets_uniform (E := S × Plane) (V := ℝ)
    (c ^ d) (e ^ d) (sourceMultiplier_contDiff (a := c) d) m
  let Q := ((min 1 d⁻¹) ^ p)⁻¹
  have hQ : 0 ≤ Q := (inv_pos.mpr (pow_pos (lt_min zero_lt_one (inv_pos.mpr hd)) p)).le
  refine ⟨KM * KC * Q, mul_nonneg (mul_nonneg hKM hKC) hQ,
    fun l hl hca hbe f hf A hA s hin z hz hzs j hj ↦ ?_⟩
  subst s
  have hlp := Real.rpow_pos_of_pos hl d
  have hlaz : (l * a) ^ d < z.1 := by
    rw [Real.mul_rpow hl.le ha.le]
    nlinarith [(lt_div_iff₀ hlp).mp hz.1]
  have hlbz : z.1 < (l * b) ^ d := by
    rw [Real.mul_rpow hl.le (ha.trans hab).le]
    nlinarith [(div_lt_iff₀ hlp).mp hz.2]
  have hzce : z.1 ∈ Ioo (c ^ d) (e ^ d) :=
    ⟨(Real.rpow_le_rpow hc.le hca hd.le).trans_lt hlaz,
      hlbz.trans_le (Real.rpow_le_rpow (mul_pos hl (ha.trans hab)).le hbe hd.le)⟩
  have hrce := inverseChart_mem hc hce hd hzce
  have hrp : 0 < inverseChart d c z.1 := hc.trans hrce.1
  have hrpow := inverseChart_rpow hc hd hzce.1.le
  have har : l * a < inverseChart d c z.1 :=
    (Real.rpow_lt_rpow_iff (mul_pos hl ha).le hrp.le hd).mp (by simpa only [hrpow] using hlaz)
  have hrb : inverseChart d c z.1 < l * b :=
    (Real.rpow_lt_rpow_iff hrp.le (mul_pos hl (ha.trans hab)).le hd).mp
        (by simpa only [hrpow] using hlbz)
  have hr : inverseChart d c z.1 / l ∈ Ioo a b :=
    ⟨(lt_div_iff₀ hl).mpr (by linarith), (div_lt_iff₀ hl).mpr (by linarith)⟩
  have hratio : (inverseChart d c z.1 / l) ^ d = z.1 / l ^ d := by
    rw [Real.div_rpow hrp.le hl.le, hrpow]
  have hw : 0 ≤ logWeight cL cR a b p (inverseChart d c z.1 / l) :=
    (weight_pos cL cR p (logPosition_mem ha hr)).le
  have hcomp (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i (f ∘ liftChart (inverseChart d c)) z‖ ≤
        KC * (A * logWeight cL cR a b p (inverseChart d c z.1 / l)) :=
    hbC f hf z ⟨hzce.1.le, hzce.2.le⟩ _ (mul_nonneg hA hw)
      (fun k hk ↦ hin k hk _ hr z.2.2) i hi
  have hmul := hbM (f ∘ liftChart (inverseChart d c))
    (hf.comp (liftChart_contDiff (inverseChart_contDiff (a := c) d))) z ⟨hzce.1.le, hzce.2.le⟩
    (KC * (A * logWeight cL cR a b p (inverseChart d c z.1 / l)))
    (mul_nonneg hKC (mul_nonneg hA hw)) hcomp j hj
  change ‖iteratedFDeriv ℝ j (normalizeSource d c f) z‖ ≤
    KM * (KC * (A * logWeight cL cR a b p (inverseChart d c z.1 / l))) at hmul
  have hweight := logWeight_power_reverse ha hd hr cL cR p
  rw [hratio] at hweight
  have hw := mul_le_mul_of_nonneg_left hweight (by positivity : 0 ≤ KM * KC * A)
  linarith

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The normalized source of a gauge-supported function is supported in the gauge window
of the `d`-th powers. -/
private theorem normalizeSource_supportedGauge {c e a b d : ℝ} (hc : 0 < c)
    (ha : 0 < a) (hd : 0 < d) {ell : S → ℝ} {U : Set S}
    (hl : ∀ s ∈ U, 0 < ell s) {f : PressureStream.Lift S → ℝ}
    (hs : RadialAlias.RadiallySupported c e f) (hsg : SupportedGauge a b ell U f) :
    SupportedGauge (a ^ d) (b ^ d) (fun s ↦ ell s ^ d) U (normalizeSource d c f) := by
  intro z hz hn
  have hce : c < max e (c + 1) := (lt_add_one c).trans_le (le_max_right _ _)
  have hs' : RadialAlias.RadiallySupported c (max e (c + 1)) f :=
    hs.trans (Set.preimage_mono (Set.Icc_subset_Icc_right (le_max_left _ _)))
  have hzpos : 0 < z.1 := by
    by_contra h
    exact hn (TransportPrimitive.radial_zero_of_lt (normalizeSource_supported hc hce hd hs')
      ((le_of_not_gt h).trans_lt (Real.rpow_pos_of_pos hc d)))
  have he := normalizeSource_eq_formula hc hce hd hzpos hs' z.2
  have hfn : f (z.1 ^ d⁻¹, z.2) ≠ 0 := by
    intro hzero
    apply hn
    rw [he, hzero, smul_zero]
  have h := hsg (z.1 ^ d⁻¹, z.2) hz hfn
  have hrpos := Real.rpow_pos_of_pos hzpos d⁻¹
  constructor
  · calc
      ell z.2.1 ^ d * a ^ d = (ell z.2.1 * a) ^ d := (Real.mul_rpow (hl _ hz).le ha.le).symm
      _ ≤ (z.1 ^ d⁻¹) ^ d := Real.rpow_le_rpow (mul_pos (hl _ hz) ha).le h.1 hd.le
      _ = z.1 := Real.rpow_inv_rpow hzpos.le hd.ne'
  · calc
      z.1 = (z.1 ^ d⁻¹) ^ d := (Real.rpow_inv_rpow hzpos.le hd.ne').symm
      _ ≤ (ell z.2.1 * b) ^ d := Real.rpow_le_rpow hrpos.le h.2 hd.le
      _ = ell z.2.1 ^ d * b ^ d := Real.mul_rpow (hl _ hz).le
        (ha.le.trans (le_of_mul_le_mul_left (h.1.trans h.2) (hl _ hz)))

end ScaledNormalization

section VariableTransport
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The interior cutoff in the radial ratio. -/
noncomputable def normalizedCutoff (a b : ℝ) (ell : S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  TransportPrimitive.interiorCutoff a b (radialRatio ell z)

/-- The transport gauge: the past integral minus the normalized cutoff times the total
integral. -/
noncomputable def transportGauge (a b M : ℝ) (ell : S → ℝ) (v : Plane)
    (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  TransportPrimitive.pastIntegral M ((0 : S), v) f z -
    normalizedCutoff a b ell z * TransportPrimitive.totalIntegral M ((0 : S), v) f z

/-- The normalized cutoff is smooth where the gauge length is smooth and positive. -/
private theorem normalizedCutoff_contDiffOn (a b : ℝ) {ell : S → ℝ} {U : Set S}
    (hell : ContDiffOn ℝ ∞ ell U) (hl : ∀ s ∈ U, 0 < ell s) :
    ContDiffOn ℝ ∞ (normalizedCutoff a b ell) (PhysicalMeanDomain.slowDomain U) :=
  (TransportPrimitive.interiorCutoff_contDiff a b).comp_contDiffOn (radialRatio_contDiffOn hell hl)

/-- Weighted jet bounds for the transport gauge, uniform in the frequency and the source. No
derivative is taken after the scalar change of integration variable; the estimate uses the
original full joint derivatives under the fixed-`u` integral. -/
private theorem transportGauge_finiteJets {c e a b cL cR L : ℝ} (hce : c < e)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L)
    (p m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Set S), IsOpen U → ∀ (ell : S → ℝ), ContDiffOn ℝ ∞ ell U →
      (∀ s ∈ U, 0 < ell s) → (∀ s ∈ U, ell s ≤ L) →
      ∀ (M : ℝ) (v : Plane) (f : PressureStream.Lift S → ℝ), ContDiff ℝ ∞ f →
      RadialAlias.RadiallySupported c e f → SupportedGauge a b ell U f →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ z : PressureStream.Lift S, z.2.1 ∈ U →
      z.1 / ell z.2.1 ∈ Ioo a b →
      (∀ j ≤ m, ∀ R, R / ell z.2.1 ∈ Ioo a b → ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A * logWeight cL cR a b p (R / ell z.2.1)) →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (normalizedCutoff a b ell) z‖ ≤ B) → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (transportGauge a b M ell v f) z‖ ≤
        K * (1 + B) * A * logWeight cL cR a b p (z.1 / ell z.2.1) := by
  classical
  obtain ⟨ρ, hρ, hρL, hleft, hright⟩ := exists_log_plateau_width (b := b) ha
    (c := (2 * a + b) / 3) (d := (a + 2 * b) / 3)
    (by linarith) (by linarith) (by linarith)
    (TransportPrimitive.interiorCutoff a b)
    (fun X hX ↦ TransportPrimitive.interiorCutoff_zero hab hX)
    (fun X hX ↦ TransportPrimitive.interiorCutoff_one hab hX)
  obtain ⟨δ, hδ, hmiddle⟩ := middle_weight_lower_bound
    (L := logLength a b) hcL hcR (half_pos hρ)
  obtain ⟨W, hW, hweight⟩ := weight_uniform_bound hcL hcR (logLength a b) p
  choose KL hKL hbL using fun j : Fin (m + 1) ↦
    scaled_transport_past_left_uniform (E := S × Plane)
      (V := ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) ↦ PressureStream.Lift S) ℝ)
      ha hab hcL hcR hL p
  choose KR hKR hbR using fun j : Fin (m + 1) ↦
    scaled_transport_future_right_uniform (E := S × Plane)
      (V := ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) ↦ PressureStream.Lift S) ℝ)
      ha hab hcL hcR hL p
  let leftK := ∑ j, KL j
  let rightK := ∑ j, KR j
  let massK := W * (e - c)
  let midK := massK * (1 + (2 : ℝ) ^ m) / δ
  let K := leftK + rightK + midK
  have hLK : 0 ≤ leftK := Finset.sum_nonneg (fun j _ ↦ hKL j)
  have hRK : 0 ≤ rightK := Finset.sum_nonneg (fun j _ ↦ hKR j)
  have hmassK : 0 ≤ massK := mul_nonneg hW (sub_pos.mpr hce).le
  have hmidK : 0 ≤ midK := div_nonneg (mul_nonneg hmassK (by positivity)) hδ.le
  have hleftK : leftK ≤ K := by dsimp [K]; linarith
  have hrightK : rightK ≤ K := by dsimp [K]; linarith
  have hmiddleK : midK ≤ K := by dsimp [K]; linarith
  have hKK : 0 ≤ K := hLK.trans hleftK
  refine ⟨K, hKK, fun U hU ell hell hl hu M v f hf hs hsg A B hA hB z hz hR hin hcut j hj ↦ ?_⟩
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hratio : ContinuousAt (radialRatio ell) z :=
    (radialRatio_contDiffOn hell hl).continuousOn.continuousAt
      ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hz)
  have hratioPos : 0 < radialRatio ell z := ha.trans hR.1
  have hlog : ContinuousAt (fun x : PressureStream.Lift S ↦ logPosition a (radialRatio ell x)) z :=
    (hratio.div_const a).log (div_ne_zero hratioPos.ne' ha.ne')
  have hpos : ∀ᶠ x in 𝓝 z, 0 < radialRatio ell x := hratio.eventually (lt_mem_nhds hratioPos)
  have hnorm : 0 ≤ logWeight cL cR a b p (z.1 / ell z.2.1) :=
    (weight_pos cL cR p (logPosition_mem ha hR)).le
  have hKone : K ≤ K * (1 + B) := by nlinarith
  have hmass (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i (TransportPrimitive.pastIntegral M ((0 : S), v) f) z‖ ≤ massK * A ∧
      ‖iteratedFDeriv ℝ i (TransportPrimitive.totalIntegral M ((0 : S), v) f) z‖ ≤ massK * A := by
    have hbound (R : ℝ) (_hR : R ∈ Icc c e) (Y : Plane) :
        ‖iteratedFDeriv ℝ i f (R, (z.2.1, Y))‖ ≤ A * W := by
      by_cases hp : R / ell z.2.1 ∈ Ioo a b
      · exact (hin i hi R hp Y).trans
          (mul_le_mul_of_nonneg_left (hweight _ (logPosition_mem ha hp)) hA)
      · have hp' : R ∉ Ioo (ell z.2.1 * a) (ell z.2.1 * b) := fun h ↦
          hp ⟨(lt_div_iff₀ (hl _ hz)).mpr (by nlinarith [h.1]),
            (div_lt_iff₀ (hl _ hz)).mpr (by nlinarith [h.2])⟩
        rw [iteratedFDeriv_zero_outsideGauge (z := (R, (z.2.1, Y)))
          hU hell.continuousOn hf hsg hz hp' i, norm_zero]
        exact mul_nonneg hA hW
    have h := transportIntegrals_jet_bound_fiber (M := M) hce.le v hf hs z.2.1 i hbound z rfl
    exact ⟨h.1.trans_eq (by dsimp [massK]; ring), h.2.trans_eq (by dsimp [massK]; ring)⟩
  by_cases hzleft : logPosition a (z.1 / ell z.2.1) ≤ ρ / 2
  · have heq : transportGauge a b M ell v f =ᶠ[𝓝 z]
        TransportPrimitive.pastIntegral M ((0 : S), v) f := by
      have hlogleft : ∀ᶠ x in 𝓝 z, logPosition a (radialRatio ell x) < ρ :=
        hlog.eventually (gt_mem_nhds (by change logPosition a (z.1 / ell z.2.1) < ρ; linarith))
      filter_upwards [hpos, hlogleft] with x hxp hxl
      have hzero : normalizedCutoff a b ell x = 0 := by
        simpa only [normalizedCutoff, expCoordinate_logPosition ha hxp] using hleft _ hxl.le
      simp only [transportGauge, hzero, zero_mul, sub_zero]
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds,
      TransportPrimitive.iteratedFDeriv_pastIntegral hf hs,
      ← PhysicalMeanDomain.pastIntegral_freeze]
    have h := hbL j' (ell z.2.1) (hl _ hz) (hu _ hz) M ((0 : S), v)
      (PhysicalMeanDomain.freezeSlow z.2.1 (iteratedFDeriv ℝ j f))
      (PhysicalMeanDomain.freezeSlow_continuous
          (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous _)
      (iteratedFDeriv_supportedGauge_fiber hU hell.continuousOn hsg hz j) A hA
      (fun R hR Y ↦ hin j hj R hR Y.2) z hR (by linarith)
    have hsingle : KL j' ≤ leftK := Finset.single_le_sum (fun i _ ↦ hKL i) (Finset.mem_univ j')
    exact h.trans (by gcongr; exact (hsingle.trans hleftK).trans hKone)
  · by_cases hzright : logLength a b - ρ / 2 ≤ logPosition a (z.1 / ell z.2.1)
    · have heq : transportGauge a b M ell v f =ᶠ[𝓝 z]
          -TransportPrimitive.futureIntegral M ((0 : S), v) f := by
        have hlogright : ∀ᶠ x in 𝓝 z, logLength a b - ρ < logPosition a (radialRatio ell x) :=
          hlog.eventually
              (lt_mem_nhds
                  (by change logLength a b - ρ < logPosition a (z.1 / ell z.2.1); linarith))
        filter_upwards [hpos, hlogright] with x hxp hxr
        have hone : normalizedCutoff a b ell x = 1 := by
          simpa only [normalizedCutoff, expCoordinate_logPosition ha hxp] using hright _ hxr.le
        simp only [transportGauge, hone, one_mul, Pi.neg_apply]
        rw [TransportPrimitive.futureIntegral_eq_total_sub_past hf.continuous hs]
        ring
      rw [(heq.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_neg_apply, norm_neg,
        TransportPrimitive.iteratedFDeriv_futureIntegral hf hs,
        ← PhysicalMeanDomain.futureIntegral_freeze]
      have h := hbR j' (ell z.2.1) (hl _ hz) (hu _ hz) M ((0 : S), v)
        (PhysicalMeanDomain.freezeSlow z.2.1 (iteratedFDeriv ℝ j f))
        (PhysicalMeanDomain.freezeSlow_continuous
            (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous _)
        (iteratedFDeriv_supportedGauge_fiber hU hell.continuousOn hsg hz j) A hA
        (fun R hR Y ↦ hin j hj R hR Y.2) z hR (by linarith)
      have hsingle : KR j' ≤ rightK := Finset.single_le_sum (fun i _ ↦ hKR i) (Finset.mem_univ j')
      exact h.trans (by gcongr; exact (hsingle.trans hrightK).trans hKone)
    · have hw : δ ≤ logWeight cL cR a b p (z.1 / ell z.2.1) :=
        hmiddle p (logPosition a (z.1 / ell z.2.1)) ⟨le_of_not_ge hzleft, le_of_not_ge hzright⟩
      have hC := normalizedCutoff_contDiffOn a b hell hl
      have hJ := (TransportPrimitive.totalIntegral_contDiff hf hs (M := M)
          (v := ((0 : S), v))).contDiffOn (s := PhysicalMeanDomain.slowDomain U)
      have hI := (TransportPrimitive.pastIntegral_contDiff hf hs (M := M)
          (v := ((0 : S), v))).contDiffOn (s := PhysicalMeanDomain.slowDomain U)
      have hzU := (PhysicalMeanDomain.slowDomain_open hU).mem_nhds hz
      have hprod := Core.norm_iteratedFDeriv_mul_le_of_bounds (hC.contDiffAt hzU)
        (hJ.contDiffAt hzU) (Core.natCast_le_infty j) hj hcut (fun i hi ↦ (hmass i hi).2)
      have hb : ‖iteratedFDeriv ℝ j (transportGauge a b M ell v f) z‖ ≤
          massK * A + (2 : ℝ) ^ m * B * (massK * A) :=
        (ResidualStability.norm_jet_sub_le (PhysicalMeanDomain.slowDomain_open hU) hI (hC.mul hJ)
          hz j).trans (add_le_add (hmass j hj).1 hprod)
      have hmid : massK * A + (2 : ℝ) ^ m * B * (massK * A) ≤ midK * (1 + B) * A * δ := by
        dsimp [midK]
        have hpow : 0 ≤ (2 : ℝ) ^ m := by positivity
        have : 1 + (2 : ℝ) ^ m * B ≤ (1 + (2 : ℝ) ^ m) * (1 + B) := by nlinarith
        field_simp [hδ.ne']
        nlinarith [mul_nonneg (mul_nonneg hmassK hA) (sub_nonneg.mpr this)]
      exact (hb.trans hmid).trans (by gcongr)

end VariableTransport

section LocalComposition
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Composition with the lifted radial chart multiplies local jet bounds by a constant. -/
private theorem radial_comp_finiteJets_local (a b : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Set S), IsOpen U → ∀ (F : PressureStream.Lift S → ℝ),
      ContDiffOn ℝ ∞ F (PhysicalMeanDomain.slowDomain U) → ∀ z : PressureStream.Lift S,
      z.2.1 ∈ U → z.1 ∈ Icc a b → ∀ C : ℝ, 0 ≤ C →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i F (liftChart φ z)‖ ≤ C) → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (F ∘ liftChart φ) z‖ ≤ K * C := by
  obtain ⟨K, hK, hb⟩ := radial_comp_finiteJets_uniform (E := S × Plane) (V := ℝ) a b hφ m
  refine ⟨K, hK, ?_⟩
  intro U hU F hF z hz hR C hC hin j hj
  obtain ⟨χ, _, _, hχF, he⟩ := PhysicalMeanDomain.exists_fiber_localization hU hz hF
  have h := hb (PhysicalMeanDomain.localize χ F) hχF z hR C hC (fun i hi ↦ by
      change ‖iteratedFDeriv ℝ i (PhysicalMeanDomain.localize χ F) (φ z.1, (z.2.1, z.2.2))‖ ≤ C
      rw [he.jet_eq i (φ z.1) z.2.2]
      exact hin i hi) j hj
  have hgerm : (PhysicalMeanDomain.localize χ F ∘ liftChart φ) =ᶠ[𝓝 z] (F ∘ liftChart φ) :=
    (he.eventuallyEq (φ z.1) z.2.2).comp_tendsto (liftChart_contDiff hφ).continuous.continuousAt
  rwa [(hgerm.iteratedFDeriv ℝ j).self_of_nhds] at h

end LocalComposition

section PhysicalTransportIdentity
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Near each point, the compact primitive agrees with the transport gauge in the power
chart. -/
private theorem compactPrimitive_transportGauge_germ {c a b d M : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (ell : S → ℝ) (v : Plane) {U : Set S} (hU : IsOpen U)
    (hell : ContDiffOn ℝ ∞ ell U) (hl : ∀ s ∈ U, 0 < ell s)
    (hleft : ∀ s ∈ U, c ≤ ell s * a) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f)
    (z : PressureStream.Lift S) (hz : z.2.1 ∈ U) (hR : z.1 / ell z.2.1 ∈ Ioo a b) :
    compactPrimitive d a b M ell v f =ᶠ[𝓝 z]
      (transportGauge (a ^ d) (b ^ d) M (fun s ↦ ell s ^ d) v (normalizeSource d c f) ∘
        liftChart (powerChart d c)) := by
  have hV : IsOpen (PhysicalMeanDomain.slowDomain U ∩ radialRatio ell ⁻¹' Ioo a b) :=
    (radialRatio_contDiffOn hell hl).continuousOn.isOpen_inter_preimage
      (PhysicalMeanDomain.slowDomain_open hU) isOpen_Ioo
  filter_upwards [hV.mem_nhds ⟨hz, hR⟩] with q ⟨hq, hqR⟩
  have hqR' : q.1 / ell q.2.1 ∈ Ioo a b := hqR
  have hlq := hl _ hq
  have hr : c < q.1 := (hleft _ hq).trans_lt (by nlinarith [(lt_div_iff₀ hlq).mp hqR'.1])
  have hcut : cutoff d a b ell q = normalizedCutoff (a ^ d) (b ^ d) (fun s ↦ ell s ^ d)
      (liftChart (powerChart d c) q) := by
    simp only [cutoff, radialRatio, physicalCutoff, normalizedCutoff, liftChart]
    rw [powerChart_eq ha (by linarith [hqR'.1]) d, powerChart_eq hc (by linarith) d,
      Real.div_rpow (hc.trans hr).le hlq.le]
  rw [compactPrimitive_reference hc hab hd ell v hU hl hleft hf hs q hq, hcut]
  rfl

end PhysicalTransportIdentity

section QWeighted
open LocalSignedRequest

/-- The `q`-length is positive on a slow region. -/
theorem _root_.NavierStokes.LocalSignedRequest.SlowRegion.qLength_pos {coord : ℝ}
    (U : SlowRegion coord) : ∀ s ∈ U.carrier, 0 < qLength coord s := fun _ hs ↦
  VariableGaugeMean.qLength_pos U.coord_pos U.coord_lt_one (U.time_pos _ hs)

/-- The `q`-length is smooth on a slow region. -/
theorem _root_.NavierStokes.LocalSignedRequest.SlowRegion.qLength_contDiffOn {coord : ℝ}
    (U : SlowRegion coord) : ContDiffOn ℝ ∞ (qLength coord) U.carrier :=
  (VariableGaugeMean.qLength_contDiffOn U.coord_pos U.coord_lt_one).mono fun _ hs ↦ U.time_pos _ hs

/-- On a slow region the `q`-length is positive and bounded, and the moving window
`[q a, q b]` lies in a fixed shell `[c, e]`. The fixed shell is used only to normalize the
integral; the weight and the cutoff keep the moving profile endpoints. -/
theorem qLength_reference_bounds {coord a b : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) :
    ∃ c e L : ℝ, 0 < c ∧ c < e ∧ 0 < L ∧
      (∀ s ∈ U.carrier, 0 < qLength coord s) ∧
      (∀ s ∈ U.carrier, c ≤ qLength coord s * a) ∧
      (∀ s ∈ U.carrier, qLength coord s * b ≤ e) ∧
      (∀ s ∈ U.carrier, qLength coord s ≤ L) := by
  let l := Real.sqrt U.qlo
  let L := Real.sqrt (|U.qhi| + U.qlo + 1)
  have hl : 0 < l := Real.sqrt_pos.mpr U.qlo_pos
  have hL : 0 < L := Real.sqrt_pos.mpr (by have := abs_nonneg U.qhi; linarith [U.qlo_pos])
  have hlL : l ≤ L := Real.sqrt_le_sqrt (by have := abs_nonneg U.qhi; linarith)
  have hlow : ∀ s ∈ U.carrier, l ≤ qLength coord s :=
    fun s hs ↦ Real.sqrt_le_sqrt (U.q_mem s hs).1
  have hupp : ∀ s ∈ U.carrier, qLength coord s ≤ L := by
    intro s hs
    apply Real.sqrt_le_sqrt
    exact (U.q_mem s hs).2.trans (by have := le_abs_self U.qhi; linarith [U.qlo_pos])
  refine ⟨l * a / 2, L * b + 1, L, by positivity, ?_, hL,
    fun s hs ↦ hl.trans_le (hlow s hs), ?_, ?_, hupp⟩
  · have h1 : l * a ≤ L * a := mul_le_mul_of_nonneg_right hlL ha.le
    have h2 : L * a < L * b := mul_lt_mul_of_pos_left hab hL
    have hp : 0 < l * a := mul_pos hl ha
    linarith
  · intro s hs
    have hh := mul_le_mul_of_nonneg_right (hlow s hs) ha.le
    have hp : 0 < l * a := mul_pos hl ha
    linarith
  · intro s hs
    have hh := mul_le_mul_of_nonneg_right (hupp s hs) (ha.trans hab).le
    linarith

/-- The normalized cutoff in model coordinates `(q, R)`. -/
private noncomputable def normalizedCutoffModel (d a b : ℝ) (y : MeanRankUpdate.ModelPoint) : ℝ :=
  TransportPrimitive.interiorCutoff (a ^ d) (b ^ d) (y.2.1 / (Real.sqrt y.1) ^ d)

end QWeighted

section LocalWeighted
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Localizing in the slow variable keeps gauge support. -/
private theorem localize_supportedGauge {a b : ℝ} {ell : S → ℝ} {U : Set S}
    {f : PressureStream.Lift S → ℝ} (hs : SupportedGauge a b ell U f) (χ : S → ℝ) :
    SupportedGauge a b ell U (PhysicalMeanDomain.localize χ f) := by
  intro z hz hn
  apply hs z hz
  intro hzero
  exact hn (by simp only [PhysicalMeanDomain.localize, hzero, smul_zero])

variable [FiniteDimensional ℝ S]

/-- Outside the open fiber window over `U`, every jet of a gauge-supported function
vanishes. -/
theorem iteratedFDeriv_zero_outsideGauge_on {a b : ℝ} {ell : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f)
    {z : PressureStream.Lift S} (hz : z.2.1 ∈ U)
    (hR : z.1 ∉ Ioo (ell z.2.1 * a) (ell z.2.1 * b)) (j : ℕ) :
    iteratedFDeriv ℝ j f z = 0 := by
  obtain ⟨χ, _, _, hχf, he⟩ := PhysicalMeanDomain.exists_fiber_localization hU hz hf
  rw [← he.jet_eq j z.1 z.2.2]
  exact iteratedFDeriv_zero_outsideGauge hU hell hχf (localize_supportedGauge hs χ) hz hR j

end LocalWeighted

section MovingClasses
open LocalSignedRequest WeightedClasses

variable {coord a b d cL cR : ℝ} (U : SlowRegion coord)

/-- The compact primitive with the `q`-length gauge is smooth on the slow domain. -/
theorem compactPrimitive_q_contDiffOn (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (M : ℝ) (v : Plane) {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    ContDiffOn ℝ ∞ (compactPrimitive d a b M (qLength coord) v f)
      (PhysicalMeanDomain.slowDomain U.carrier) := by
  obtain ⟨c, e, L, hc, hce, _, hl, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  exact compactPrimitive_contDiffOn hc hce hab hd v U.isOpen
    U.qLength_contDiffOn
    hl hleft hright hf hs

/-- Jets of the compact primitive with the `q`-length gauge are bounded by `K A` times the
logarithmic weight. -/
private theorem compactPrimitive_q_finiteJets (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hcL : 0 < cL) (hcR : 0 < cR) (p m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (v : Plane) (f : Point → ℝ),
      ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier) →
      SupportedGauge a b (qLength coord) U.carrier f → ∀ A : ℝ, 0 ≤ A →
      ∀ z : Point, z.2.1 ∈ U.carrier → z.1 / qLength coord z.2.1 ∈ Ioo a b →
      (∀ j ≤ m, ∀ R, R / qLength coord z.2.1 ∈ Ioo a b → ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A * logWeight cL cR a b p
            (R / qLength coord z.2.1)) →
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (compactPrimitive d a b M (qLength coord) v f) z‖ ≤
        K * A * logWeight cL cR a b p (z.1 / qLength coord z.2.1) := by
  obtain ⟨c, e, L, hc, hce, hL, hl, hleft, hright, hupp⟩ := qLength_reference_bounds U ha hab
  have hceU : c ^ d < e ^ d := Real.rpow_lt_rpow hc.le hce hd
  have haU : 0 < a ^ d := Real.rpow_pos_of_pos ha d
  have habU : a ^ d < b ^ d := Real.rpow_lt_rpow ha.le hab hd
  have hcLU : 0 < d ^ 2 * cL := mul_pos (sq_pos_of_pos hd) hcL
  have hcRU : 0 < d ^ 2 * cR := mul_pos (sq_pos_of_pos hd) hcR
  have hLU : 0 < L ^ d := Real.rpow_pos_of_pos hL d
  have hell : ContDiffOn ℝ ∞ (qLength coord) U.carrier := U.qLength_contDiffOn
  have hellpow : ContDiffOn ℝ ∞ (fun s ↦ qLength coord s ^ d) U.carrier :=
    hell.rpow_const_of_ne (fun s hs ↦ (hl s hs).ne')
  let V : Set MeanRankUpdate.ChartPoint := {z | z.2.1 ∈ U.carrier ∧ z.1 ∈ Icc (c ^ d) (e ^ d)}
  have hmodel : ContDiffOn ℝ ∞ (normalizedCutoffModel d a b)
      PhysicalCoordinateBounds.positiveTime := by
    intro y hy
    have hp : 0 < Real.sqrt y.1 := Real.sqrt_pos.mpr hy
    exact ((TransportPrimitive.interiorCutoff_contDiff (a ^ d) (b ^ d)).contDiffAt.comp y
      (contDiffAt_snd.fst.div
        ((contDiffAt_fst.sqrt (ne_of_gt hy)).rpow_const_of_ne hp.ne')
        (Real.rpow_pos_of_pos hp d).ne')).contDiffWithinAt
  obtain ⟨B, hB, hbB⟩ : ∃ B : ℝ, 0 ≤ B ∧ JetBounds.FiniteJetBound m
      (normalizedCutoff (a ^ d) (b ^ d) (fun s ↦ qLength coord s ^ d)) V B :=
    MeanRankUpdate.chartKernel_finiteJetBounds U.coord_pos U.coord_lt_one U.qlo_pos
      (fun z hz ↦ U.time_pos z.2.1 (And.left hz)) (fun z hz ↦ U.q_mem z.2.1 (And.left hz))
          (fun _ ↦ And.right) hmodel m
  obtain ⟨KN, hKN, hbN⟩ := normalizeSource_gauge_finiteJets (S := Plane) hc hce ha hab hd cL cR p m
  obtain ⟨KT, hKT, hbT⟩ := transportGauge_finiteJets (S := Plane) hceU haU habU hcLU hcRU hLU p m
  obtain ⟨KP, hKP, hbP⟩ := radial_comp_finiteJets_local (S := Plane) c e
      (powerChart_contDiff (a := c) d) m
  let Q := ((min 1 d) ^ p)⁻¹
  refine ⟨KP * KT * (1 + B) * KN * Q, by positivity, fun M v f₀ hf₀ hs₀ A hA z hz hR hin₀ j hj ↦ ?_⟩
  -- The estimate for a globally smooth source supported in the fixed shell `[c, e]`.
  have key (f : Point → ℝ) (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported c e f)
      (hsg : SupportedGauge a b (qLength coord) U.carrier f)
      (hin : ∀ j ≤ m, ∀ R, R / qLength coord z.2.1 ∈ Ioo a b → ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤
          A * logWeight cL cR a b p (R / qLength coord z.2.1)) :
      ‖iteratedFDeriv ℝ j (compactPrimitive d a b M (qLength coord) v f) z‖ ≤
        KP * KT * (1 + B) * KN * Q * A * logWeight cL cR a b p (z.1 / qLength coord z.2.1) := by
    have hrleft : c < z.1 := (hleft _ hz).trans_lt (by nlinarith [(lt_div_iff₀ (hl _ hz)).mp hR.1])
    have hrright : z.1 < e := (show z.1 < qLength coord z.2.1 * b by
        nlinarith [(div_lt_iff₀ (hl _ hz)).mp hR.2]).trans_le (hright _ hz)
    have hrpow : powerChart d c z.1 = z.1 ^ d := powerChart_eq hc (by linarith) d
    let zU := liftChart (powerChart d c) z
    have hzU : zU.1 ∈ Icc (c ^ d) (e ^ d) := by
      change powerChart d c z.1 ∈ Icc (c ^ d) (e ^ d)
      rw [hrpow]
      exact ⟨Real.rpow_le_rpow hc.le hrleft.le hd.le,
        Real.rpow_le_rpow (hc.trans hrleft).le hrright.le hd.le⟩
    have hratio : zU.1 / qLength coord z.2.1 ^ d = (z.1 / qLength coord z.2.1) ^ d := by
      change powerChart d c z.1 / qLength coord z.2.1 ^ d = _
      rw [hrpow, Real.div_rpow (hc.trans hrleft).le (hl _ hz).le]
    have hR_U : zU.1 / qLength coord z.2.1 ^ d ∈ Ioo (a ^ d) (b ^ d) := by
      rw [hratio]
      exact ⟨Real.rpow_lt_rpow ha.le hR.1 hd,
        Real.rpow_lt_rpow (ha.trans hR.1).le hR.2 hd⟩
    let g := normalizeSource d c f
    have hg : ContDiff ℝ ∞ g := normalizeSource_contDiff (a := c) d hf
    have hgs : RadialAlias.RadiallySupported (c ^ d) (e ^ d) g :=
        normalizeSource_supported hc hce hd hs
    have hgg := normalizeSource_supportedGauge hc ha hd hl hs hsg
    have hgp : ContDiffOn ℝ ∞ (transportGauge (a ^ d) (b ^ d) M (fun s ↦ qLength coord s ^ d) v g)
        (PhysicalMeanDomain.slowDomain U.carrier) :=
      (TransportPrimitive.pastIntegral_contDiff hg hgs).contDiffOn.sub
        ((normalizedCutoff_contDiffOn _ _ hellpow fun s hs ↦ Real.rpow_pos_of_pos (hl s hs) d).mul
          (TransportPrimitive.totalIntegral_contDiff hg hgs).contDiffOn)
    have hbound (i : ℕ) (hi : i ≤ m) :
        ‖iteratedFDeriv ℝ i
            (transportGauge (a ^ d) (b ^ d) M (fun s ↦ qLength coord s ^ d) v g) zU‖ ≤
          KT * (1 + B) * (KN * A) * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p
            (zU.1 / qLength coord z.2.1 ^ d) :=
      hbT U.carrier U.isOpen _ hellpow (fun s hs ↦ Real.rpow_pos_of_pos (hl s hs) d)
        (fun s hs ↦ Real.rpow_le_rpow (hl s hs).le (hupp s hs) hd.le)
        M v g hg hgs hgg (KN * A) B (mul_nonneg hKN hA) hB zU hz hR_U
        (fun k hk R hR Y ↦ hbN (qLength coord z.2.1) (hl _ hz) (hleft _ hz) (hright _ hz)
          f hf A hA z.2.1 hin (R, (z.2.1, Y)) hR rfl k hk)
        (fun k hk ↦ hbB k hk zU ⟨hz, hzU⟩) i hi
    have hn : 0 ≤ KT * (1 + B) * (KN * A) *
        logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (zU.1 / qLength coord z.2.1 ^ d) :=
      mul_nonneg (by positivity) (weight_pos _ _ p (logPosition_mem haU hR_U)).le
    have hp := hbP U.carrier U.isOpen _ hgp z hz ⟨hrleft.le, hrright.le⟩ _ hn hbound j hj
    have he := compactPrimitive_transportGauge_germ (M := M) hc ha hab hd (qLength coord) v U.isOpen
      hell hl hleft hf.contDiffOn hsg z hz hR
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
    have hw := logWeight_power_forward ha hd hR cL cR p
    rw [← hratio] at hw
    have hw' := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ KP * (KT * (1 + B) * (KN * A)))
    linarith
  have hfixed := hs₀.supportedOn hleft hright
  obtain ⟨χ, _, hχs, hχf, he⟩ := PhysicalMeanDomain.exists_fiber_localization U.isOpen hz hf₀
  have h := key (PhysicalMeanDomain.localize χ f₀) hχf
    (PhysicalMeanDomain.localize_supported hχs hfixed) (localize_supportedGauge hs₀ χ)
    (fun i hi R hR Y ↦ by rw [he.jet_eq i R Y]; exact hin₀ i hi R hR Y)
  rwa [((compactPrimitive_fiberLocal d a b M (qLength coord) v).germ he).jet_eq j z.1 z.2.2] at h

variable (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

/-- The compact primitive with the `q`-length gauge keeps the moving mean class. -/
theorem meanClass_compactPrimitive (hab : a < b) (hd : 0 < d)
    {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ compactPrimitive d a b (M n) (qLength coord) (v n) (f n)) := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  have hdom : st.domain ⊆ PhysicalMeanDomain.slowDomain U.carrier := fun x hx ↦
    ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).mp hx).1
  refine ⟨fun _ z hz ↦ st.zeta_nonneg z hz,
    fun n ↦ (compactPrimitive_q_contDiffOn U ha hab hd (M n) (v n) (hf n) (hs n)).mono hdom, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hclass.bounds m
  obtain ⟨K, hK, hKbound⟩ := compactPrimitive_q_finiteJets U ha hab hd hcL hcR p m
  refine ⟨K * C, mul_nonneg hK hC, p, ?_⟩
  intro n z hz j hj
  have hzm := (movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).mp hz
  have hA : 0 ≤ C * ε n ^ α * L n ^ p :=
    mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos (hε n) α).le)
      (pow_nonneg (zero_le_one.trans (hL n)) p)
  have hsource (i : ℕ) (hi : i ≤ m) (R : ℝ) (hR : R / qLength coord z.2.1 ∈ Ioo a b)
      (Y : Plane) :
      ‖iteratedFDeriv ℝ i (f n) (R, (z.2.1, Y))‖ ≤
        (C * ε n ^ α * L n ^ p) * logWeight cL cR a b p (R / qLength coord z.2.1) := by
    have hpoint : (R, (z.2.1, Y)) ∈ st.domain :=
      (movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL _).mpr ⟨hzm.1, hR⟩
    have h := hb n (R, (z.2.1, Y)) hpoint i hi
    rw [movingStrip_majorant_eq U a b cL cR ha hcL hcR ε L hε hεone hL α C p n
        (R, (z.2.1, Y)) hR] at h
    exact h
  have h := hKbound (M n) (v n) (f n) (hf n) (hs n) _ hA z hzm.1 hzm.2 hsource j hj
  rw [movingStrip_majorant_eq U a b cL cR ha hcL hcR ε L hε hεone hL α (K * C) p n z hzm.2]
  change _ ≤ K * C * ε n ^ α * L n ^ p * logWeight cL cR a b p (z.1 / qLength coord z.2.1)
  exact h.trans_eq (by cas)

/-- A moving mean class field has local band jets. -/
theorem meanClass_moving_localBandJets {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    PhysicalMeanDomain.LocalBandJets U.carrier ε L α f := by
  intro m
  obtain ⟨C, hC, p, hb⟩ := hclass.bounds m
  obtain ⟨W, hW, hweight⟩ := weight_uniform_bound hcL hcR (logLength a b) p
  refine ⟨C * W, mul_nonneg hC hW, p, ?_⟩
  intro n z hz j hj
  have hp : 0 < qLength coord z.2.1 := U.qLength_pos _ hz
  have hA : 0 ≤ C * ε n ^ α * L n ^ p :=
    mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos (hε n) α).le)
      (pow_nonneg (zero_le_one.trans (hL n)) p)
  by_cases hR : z.1 / qLength coord z.2.1 ∈ Ioo a b
  · have hpoint := (movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).mpr ⟨hz, hR⟩
    have h := hb n z hpoint j hj
    rw [movingStrip_majorant_eq U a b cL cR ha hcL hcR ε L hε hεone hL α C p n z hR] at h
    exact (h.trans (mul_le_mul_of_nonneg_left
        (hweight _ (logPosition_mem ha hR)) hA)).trans_eq (by ring)
  · have hR' : z.1 ∉ Ioo (qLength coord z.2.1 * a) (qLength coord z.2.1 * b) := by
      intro h
      exact hR ⟨(lt_div_iff₀ hp).mpr (by nlinarith [h.1]), (div_lt_iff₀ hp).mpr
          (by nlinarith [h.2])⟩
    have hell : ContinuousOn (qLength coord) U.carrier :=
      U.qLength_contDiffOn.continuousOn
    rw [iteratedFDeriv_zero_outsideGauge_on U.isOpen hell (hf n) (hs n) hz hR' j, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC hW) (Real.rpow_pos_of_pos (hε n) α).le)
      (pow_nonneg (zero_le_one.trans (hL n)) p)

/-- Local band jets give the unweighted moving class. -/
theorem localBandJets_unweighted_moving {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hb : PhysicalMeanDomain.LocalBandJets U.carrier ε L α f) :
    UnweightedClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  have hdom : st.domain ⊆ PhysicalMeanDomain.slowDomain U.carrier := fun x hx ↦
    ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).mp hx).1
  refine ⟨fun _ _ _ ↦ zero_le_one, fun n ↦ (hf n).mono hdom, ?_⟩
  intro m
  obtain ⟨C, hC, k, hbound⟩ := hb m
  refine ⟨C, hC, k, ?_⟩
  intro n z hz j hj
  apply (hbound n z (hdom hz) j hj).trans
  change C * ε n ^ α * L n ^ k ≤ C * ε n ^ α * st.growth n z ^ k * 1
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (hL n)) (st.slow_le_growth n z) k)
    (mul_nonneg hC (Real.rpow_pos_of_pos (hε n) α).le)

/-- The gauge density is in the moving mean class of exponent 0. -/
theorem density_meanClass_moving (hab : a < b) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) 0
      (fun _ ↦ density a b hab (qLength coord)) := by
  have hρ := meanClass_profileMap U a b cL cR ha hcL hcR ε L hε hεone hL
    (PhysicalMeanDomain.memClass_restrict ha hcL hcR ε L hε hεone hL U.carrier U.isOpen
      (MeanIncrementBounds.rho_meanClass (P := Plane × Plane)
        ha hab hcL hcR ε L hε hεone hL))
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  have hdom : st.domain ⊆ PhysicalMeanDomain.slowDomain U.carrier := fun x hx ↦
    ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).mp hx).1
  have ht : ∀ z ∈ st.domain, MeanRankUpdate.chartInput z ∈ PhysicalCoordinateBounds.positiveTime :=
    fun z hz ↦ U.time_pos z.2.1 (hdom hz)
  -- The inverse `q`-length is a smooth chart kernel, hence unweighted of exponent 0.
  have hg : ContDiffOn ℝ ∞ (fun y : MeanRankUpdate.ModelPoint ↦ (Real.sqrt y.1)⁻¹)
      PhysicalCoordinateBounds.positiveTime := fun y hy ↦
    ((contDiffAt_fst.sqrt (ne_of_gt hy)).inv (Real.sqrt_pos.mpr hy).ne').contDiffWithinAt
  have hi : UnweightedClass st 0 (fun _ z ↦ (qLength coord z.2.1)⁻¹) := by
    apply unweighted_of_finiteJetBounds st _
      (MeanRankUpdate.chartKernel_contDiffOn U.coord_pos U.coord_lt_one ht hg)
    intro m
    obtain ⟨C, _, hb⟩ := MeanRankUpdate.chartKernel_finiteJetBounds U.coord_pos U.coord_lt_one
      U.qlo_pos ht (fun z hz ↦ U.q_mem z.2.1 (hdom hz))
      (fun z hz ↦ moving_radial_bounds U ha (hdom hz)
        ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).mp hz).2) hg m
    exact ⟨C, hb⟩
  have he := MeanIncrementBounds.Class.coefficient_mul hi hρ
  simp only [zero_add] at he
  exact he

include ha in
/-- The pressure source with the `q`-length gauge is smooth on the slow domain. -/
theorem pressureSource_q_contDiffOn (hab : a < b) {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    ContDiffOn ℝ ∞ (pressureSource a b hab (qLength coord) f)
      (PhysicalMeanDomain.slowDomain U.carrier) := by
  obtain ⟨c, e, R, _, _, _, hl, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  have hfixed := hs.supportedOn hleft hright
  exact hf.sub ((density_contDiffOn hab
    U.qLength_contDiffOn hl).mul
    (PhysicalMeanDomain.liftedPressureMass_contDiffOn U.isOpen hf hfixed))

include ha in
/-- The mean pressure with the `q`-length gauge is smooth on the slow domain. -/
theorem meanPressure_q_contDiffOn (hab : a < b) (hd : 0 < d) (M : ℝ) (v : Plane)
    {f : Point → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    ContDiffOn ℝ ∞ (meanPressure d a b M hab (qLength coord) v f)
      (PhysicalMeanDomain.slowDomain U.carrier) :=
  compactPrimitive_q_contDiffOn U ha hab hd M v (pressureSource_q_contDiffOn U ha hab hf hs)
    (pressureSource_supported hab (ell := qLength coord) (U := U.carrier)
      U.qLength_pos hs)

include ha in
/-- The mean pressure with the `q`-length gauge is gauge supported. -/
theorem meanPressure_q_supportedGauge (hab : a < b) (hd : 0 < d) (M : ℝ) (v : Plane)
    {f : Point → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    SupportedGauge a b (qLength coord) U.carrier (meanPressure d a b M hab (qLength coord) v f) :=
  compactPrimitive_supportedGauge ha hab hd (qLength coord) v U.isOpen
    U.qLength_pos
    (pressureSource_q_contDiffOn U ha hab hf hs)
    (pressureSource_supported hab (ell := qLength coord) (U := U.carrier)
      U.qLength_pos hs)

/-- The pressure source keeps the moving mean class. -/
theorem meanClass_pressureSource (hab : a < b) {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ pressureSource a b hab (qLength coord) (f n)) := by
  obtain ⟨c, e, R, _, hce, _, _, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  have hfixed (n : ℕ) := (hs n).supportedOn hleft hright
  have hmass : UnweightedClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ MeanMomentBounds.liftedPressureMass (f n)) :=
    localBandJets_unweighted_moving U ha hcL hcR ε L hε hεone hL
    (fun n ↦ PhysicalMeanDomain.liftedPressureMass_contDiffOn U.isOpen (hf n) (hfixed n))
    (PhysicalMeanDomain.LocalBandJets.liftedPressureMass hce.le U.isOpen
      (meanClass_moving_localBandJets U ha hcL hcR ε L hε hεone hL hf hs hclass) hf hfixed)
  have hρ := density_meanClass_moving U ha hcL hcR ε L hε hεone hL hab
  have hprod := MeanIncrementBounds.Class.mul_coefficient hρ hmass
  simp only [zero_add] at hprod
  exact MeanIncrementBounds.Class.sub hclass hprod

/-- The mean pressure `p_m` of (8.12) keeps the moving mean class. -/
theorem meanClass_meanPressure (hab : a < b) (hd : 0 < d) {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n ↦ meanPressure d a b (M n) hab (qLength coord) (v n) (f n)) := by
  exact meanClass_compactPrimitive U ha hcL hcR ε L hε hεone hL hab hd
    (fun n ↦ pressureSource_q_contDiffOn U ha hab (hf n) (hs n))
    (fun n ↦ pressureSource_supported hab (ell := qLength coord) (U := U.carrier)
      U.qLength_pos (hs n))
    (meanClass_pressureSource U ha hcL hcR ε L hε hεone hL hab hf hs hclass) M v

end MovingClasses

end NavierStokes.VariableGaugeMean
