/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Geometry.PhaseGeometry
import NavierStokes.Base.Construction.ConstructedSlowBase
import NavierStokes.Profiles.Matching.PositiveRepresentatives
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Summed base fields in normalized band charts

All coordinate derivatives are taken at strictly positive backward time.
The constants remain uniform as that time approaches zero while the
normalized positive branch stays in a fixed annulus.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.1: the chart base velocity, whose tangential part differs from its order-zero value by
  `O(ε²)` in every fixed slow derivative, by (5.42).
-/

open NavierStokes.PhaseCalculus (Slow)
open NavierStokes.SlowBorelBase (Chart)

noncomputable section

namespace NavierStokes.BaseChartJets

open Set Filter Function PhaseJetBounds PrimaryPulseBounds
open scoped Topology ContDiff BigOperators

/-- The jet domain with unit scale on each open set. -/
noncomputable def oneDomain (ι : Type*) {E : Type*} [NormedAddCommGroup E]
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) : Domain ι E where
  scale _ := 1
  carrier := U
  isOpen := hU
  one_le_scale _ := le_rfl

/-- Uniform bounds on every jet give polynomial jets on the unit-scale domain. -/
private theorem uniform_polynomial {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ι → Set E} (hU : ∀ i, IsOpen (U i)) {f : ι → E → F}
    (hs : ∀ i, ContDiffOn ℝ ∞ (f i) (U i))
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i x, x ∈ U i → ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C) :
    PolynomialJets (oneDomain ι U hU) f := by
  classical
  choose C hC hbound using hb
  refine ⟨hs, fun N ↦ ⟨1 + ∑ j ∈ Finset.range (N + 1), C j, ?_, 0, ?_⟩⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ ↦ (hC j).le))
  · intro i j hj x hx
    have hsum := Finset.single_le_sum (fun k _ ↦ (hC k).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    simpa only [oneDomain, pow_zero, mul_one] using (hbound j i x hx).trans (by linarith)

/-- Uniform jet bounds by a weight `w i` give envelope jets with that weight. -/
theorem uniform_envelope {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ι → Set E} (hU : ∀ i, IsOpen (U i)) {f : ι → E → F} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, ContDiffOn ℝ ∞ (f i) (U i))
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i x, x ∈ U i →
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C * w i) :
    EnvelopeJets (oneDomain ι U hU) (fun i _ ↦ w i) f := by
  classical
  choose C hC hbound using hb
  refine ⟨fun i _ _ ↦ hw i, hs, fun N ↦ ⟨1 + ∑ j ∈ Finset.range (N + 1), C j, ?_, 0, ?_⟩⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ ↦ (hC j).le))
  · intro i x hx j hj
    have hsum := Finset.single_le_sum (fun k _ ↦ (hC k).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    simpa only [oneDomain, pow_zero, mul_one] using (hbound j i x hx).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hw i))

/-- The summation region `q > 0`, `X > 0`. -/
noncomputable def sumRegion : Set Chart := Ioi 0 ×ˢ (Ioi 0 ×ˢ univ)

/-- The summation region is open. -/
theorem sumRegion_open : IsOpen sumRegion := isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_univ)

/-- The scale map by `c` has norm at most any `M ≥ max(1, |c|)`. -/
private theorem scaleMap_norm_le {c M : ℝ} (hM : 1 ≤ M) (hc : |c| ≤ M) :
    ‖SlowBorelBase.scaleMap c‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hM)
  intro x
  change max ‖c * x.1‖ ‖x.2‖ ≤ M * ‖x‖
  rw [norm_mul, Real.norm_eq_abs]
  exact max_le (mul_le_mul hc (norm_fst_le x) (norm_nonneg _) (zero_le_one.trans hM))
    ((norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg x) hM))

/-- Recenter the frozen q-rescaling at the point `q=Q*rho`, for Banach-valued fields.
Only the bounded inverse of `rho`, not `Q⁻¹`, appears in this estimate. -/
theorem scaled_jet_from_blown {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Chart → V}
    (hf : ContDiffOn ℝ ∞ f sumRegion) {Q rho M : ℝ} {w : SlowBorelBase.Inner}
    (hQ : 0 < Q) (hrho : 0 < rho) (hw : 0 < w.1)
    (hM : 1 ≤ M) (hi : 1 / rho ≤ M) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (f ∘ SlowBorelBase.scaleMap Q) (rho, w)‖ ≤
      ‖SlowBorelBase.blownJet j f (Q * rho, w)‖ * M ^ j := by
  have hs : ContDiffOn ℝ ∞ (f ∘ SlowBorelBase.scaleMap (Q * rho)) sumRegion :=
    hf.comp (SlowBorelBase.scaleMap (Q * rho)).contDiff.contDiffOn
      (fun y hy ↦ ⟨mul_pos (mul_pos hQ hrho) hy.1, hy.2⟩)
  have heq : f ∘ SlowBorelBase.scaleMap Q =
      (f ∘ SlowBorelBase.scaleMap (Q * rho)) ∘ SlowBorelBase.scaleMap rho⁻¹ := by
    funext y
    change f (Q * y.1, y.2) = f (Q * rho * (rho⁻¹ * y.1), y.2)
    congr 1
    apply Prod.ext
    · change Q * y.1 = Q * rho * (rho⁻¹ * y.1)
      field_simp
    · rfl
  have hx : SlowBorelBase.scaleMap rho⁻¹ (rho, w) ∈ sumRegion := by
    have hw' : ((1 : ℝ), w) ∈ sumRegion := ⟨by norm_num, hw, mem_univ _⟩
    simpa only [SlowBorelBase.scaleMap_apply, inv_mul_cancel₀ hrho.ne'] using
      hw'
  have hb := JetBounds.norm_jet_comp_linear sumRegion_open hs (SlowBorelBase.scaleMap rho⁻¹) hx j
  have hnorm : ‖SlowBorelBase.scaleMap rho⁻¹‖ ≤ M :=
    scaleMap_norm_le hM (by simpa only [abs_of_pos (inv_pos.mpr hrho), one_div] using hi)
  rw [← heq] at hb
  apply hb.trans
  have hpoint : SlowBorelBase.scaleMap rho⁻¹ (rho, w) = (1, w) := by cas
  rw [hpoint]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm j) (norm_nonneg _)

/-- The open inner region `(qlo, qhi) × (lo, hi) × (-1, 1)`. -/
noncomputable def innerRegion (qlo qhi lo hi : ℝ) : Set Chart :=
  Ioo qlo qhi ×ˢ (Ioo lo hi ×ˢ Ioo (-1) 1)

/-- The inner region is open. -/
theorem innerRegion_open (qlo qhi lo hi : ℝ) : IsOpen (innerRegion qlo qhi lo hi) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

section Cutoff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Positivity of the integer cutoff scales is enough; no asymptotic band
condition is used. -/
private theorem slowStage_eq_zero_of_one_le {a : ℕ → ℕ} (ha : ∀ j, 0 < a j)
    (h : ℝ) (f : ℕ → SlowBorelBase.Inner → V) (j : ℕ) {y : Chart} (hy : 1 ≤ y.1) :
    SlowBorelBase.slowStage a h f j y = 0 := by
  have haj : (1 : ℝ) ≤ a j := by exact_mod_cast ha j
  have hprod : 1 ≤ (a j : ℝ) * y.1 := by nlinarith
  have hz := SmoothCutoffs.scaledCutoff_zero_of_one_le_abs
    (a := (a j : ℝ)) (q := y.1) (hprod.trans (le_abs_self _))
  simp only [SlowBorelBase.slowStage, SolenoidalDiagonal.cutStage, hz, zero_smul]

/-- The infinite sum equals its uncut order-zero coefficient above
the cutoff. -/
private theorem slowSum_eq_leading_of_one_le {a : ℕ → ℕ} (ha : ∀ j, 0 < a j)
    (h : ℝ) (f : ℕ → SlowBorelBase.Inner → V) {y : Chart} (hy : 1 ≤ y.1) :
    SlowBorelBase.slowSum a h f y = f 0 y.2 := by
  have hz : SlowBorelBase.positiveSum a h f y = 0 := by
    change (∑' j, SlowBorelBase.slowStage a h f j y) = 0
    simp only [slowStage_eq_zero_of_one_le ha h f _ hy, tsum_zero]
  simp only [SlowBorelBase.slowSum, hz, add_zero]

/-- A zero germ, rather than only a zero value, kills every blown
derivative. The lemma does not assume differentiability of the function. -/
private theorem blownJet_eq_zero_of_above_one {f : Chart → V}
    (hf : ∀ y : Chart, 1 < y.1 → f y = 0) {q : ℝ} (hq : 1 < q)
    (w : SlowBorelBase.Inner) (m : ℕ) : SlowBorelBase.blownJet m f (q, w) = 0 := by
  have he : f =ᶠ[𝓝 (q, w)] (fun _ ↦ 0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq] with y hy
    exact hf y hy
  have hmap : SlowBorelBase.scaleMap q (1, w) = (q, w) := by simp
  have ht : Tendsto (SlowBorelBase.scaleMap q) (𝓝 (1, w)) (𝓝 (q, w)) := by
    rw [← hmap]
    exact (SlowBorelBase.scaleMap q).continuous.continuousAt
  have hj := (Filter.EventuallyEq.iteratedFDeriv ℝ (he.comp_tendsto ht) m).self_of_nhds
  simpa only [SlowBorelBase.blownJet, Function.comp_def, iteratedFDeriv_fun_zero,
    Pi.zero_apply] using hj

/-- At physical scale `q > 1` every positive-order Borel stage vanishes, so the blown jets of the
correction `Σ - f 0` vanish there. -/
theorem correction_blownJet_eq_zero {a : ℕ → ℕ} (ha : ∀ j, 0 < a j)
    (h : ℝ) (f : ℕ → SlowBorelBase.Inner → V) {q : ℝ} (hq : 1 < q) (w : SlowBorelBase.Inner)
    (m : ℕ) :
    SlowBorelBase.blownJet m
      (fun y ↦ SlowBorelBase.slowSum a h f y - f 0 y.2) (q, w) = 0 := by
  apply blownJet_eq_zero_of_above_one (q := q) _ hq w m
  intro y hy
  rw [slowSum_eq_leading_of_one_le ha h f hy.le, sub_self]

/-- The existing small-scale theorem and the exact cutoff identity cover
all positive scales, with the same constant. -/
theorem normalized_correction_bound {a : ℕ → ℕ} {h : ℝ} (hh : 0 < h)
    {f : ℕ → SlowBorelBase.Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    {K : Set SlowBorelBase.Inner} (hK : IsCompact K)
    (ha : SlowBorelBase.AdmissibleScales h f K a) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → ∀ w ∈ K,
      ‖SlowBorelBase.blownJet m
        (fun y ↦ SlowBorelBase.slowSum a h f y - f 0 y.2) (q, w)‖ ≤
          C * q ^ (2 * h) := by
  obtain ⟨C, hC, hb⟩ := SlowBorelBase.normalized_correction_bound hh hf hK ha m
  refine ⟨C, hC, fun q hq w hw ↦ ?_⟩
  by_cases hq1 : q ≤ 1
  · exact hb q hq hq1 w hw
  · rw [correction_blownJet_eq_zero ha.positive h f (lt_of_not_ge hq1), norm_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg hq.le _)

end Cutoff

/-- If the blown jets of `f` are `O(q^(2h))` on the inner box, the rescaled functions have envelope
jets with weight `Q_i^(2h)` on the inner region. -/
theorem normalized_error_envelope {ι : Type*} {h qlo qhi lo hi : ℝ}
    (hh : 0 < h) (hqlo : 0 < qlo) (hlo : 0 < lo)
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i)
    (f : Chart → ℝ) (hf : ContDiffOn ℝ ∞ f sumRegion)
    (hb : ∀ j : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, 0 < q →
      ∀ w ∈ SlowBorelBase.innerBox lo hi,
        ‖SlowBorelBase.blownJet j f (q, w)‖ ≤ B * q ^ (2 * h)) :
    EnvelopeJets (oneDomain ι (fun _ ↦ innerRegion qlo qhi lo hi)
      (fun _ ↦ innerRegion_open _ _ _ _)) (fun i _ ↦ Q i ^ (2 * h))
      (fun i ↦ f ∘ SlowBorelBase.scaleMap (Q i)) := by
  apply uniform_envelope _ (fun i ↦ (Real.rpow_pos_of_pos (hQ i) _).le)
  · intro i
    apply hf.comp (SlowBorelBase.scaleMap (Q i)).contDiff.contDiffOn
    intro y hy
    exact ⟨mul_pos (hQ i) (hqlo.trans hy.1.1), hlo.trans hy.2.1.1, mem_univ _⟩
  · intro j
    obtain ⟨B, hB, hb⟩ := hb j
    obtain ⟨q₁, hq₁, hqhi⟩ : ∃ q₁, 0 < q₁ ∧ qhi ≤ q₁ :=
      ⟨max qhi qlo, hqlo.trans_le (le_max_right _ _), le_max_left _ _⟩
    let K := max 1 (1 / qlo)
    have hK : 1 ≤ K := le_max_left _ _
    refine ⟨B * q₁ ^ (2 * h) * K ^ j, by positivity, ?_⟩
    intro i y hy
    have hrho : 0 < y.1 := hqlo.trans hy.1.1
    have hinv : 1 / y.1 ≤ K :=
      (one_div_le_one_div_of_le hqlo hy.1.1.le).trans (le_max_right _ _)
    have hscaled := scaled_jet_from_blown hf (hQ i) hrho (hlo.trans hy.2.1.1) hK hinv j
    have hw : y.2 ∈ SlowBorelBase.innerBox lo hi :=
      ⟨⟨hy.2.1.1.le, hy.2.1.2.le⟩, hy.2.2.1.le, hy.2.2.2.le⟩
    have hr : y.1 ^ (2 * h) ≤ q₁ ^ (2 * h) :=
      Real.rpow_le_rpow hrho.le (hy.1.2.le.trans hqhi) (by linarith)
    calc
      _ ≤ ‖SlowBorelBase.blownJet j f (Q i * y.1, y.2)‖ * K ^ j := hscaled
      _ ≤ (B * (Q i * y.1) ^ (2 * h)) * K ^ j :=
        mul_le_mul_of_nonneg_right (hb _ (mul_pos (hQ i) hrho) _ hw) (by positivity)
      _ = (B * Q i ^ (2 * h) * y.1 ^ (2 * h)) * K ^ j := by
        rw [Real.mul_rpow (hQ i).le hrho.le]
        ring
      _ ≤ (B * Q i ^ (2 * h) * q₁ ^ (2 * h)) * K ^ j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hr (mul_nonneg hB.le (Real.rpow_nonneg (hQ i).le _)))
              (by positivity)
      _ = _ := by ring

/-- The swirl error: the normalized swirl minus its leading term. -/
noncomputable def swirlError (a : ℕ → ℕ) (h C : ℝ) (d : SlowBorelBase.Coefficients) (y : Chart) :
    ℝ :=
  SlowBorelBase.normalizedSwirl a h C d y - SlowBorelBase.leadingSwirl C d y.2

/-- The axial error: the slow sum of axial coefficients minus the leading coefficient. -/
noncomputable def axialError (a : ℕ → ℕ) (h : ℝ) (d : SlowBorelBase.Coefficients) (y : Chart) : ℝ :=
  SlowBorelBase.slowSum a h d.axial y - d.axial 0 y.2

/-- Both errors are smooth on the summation region. -/
private theorem errors_smooth {a : ℕ → ℕ} (ha : StrictMono a) (h C : ℝ)
    {d : SlowBorelBase.Coefficients} (hd : SlowBorelBase.SmoothCoefficients d) :
    ContDiffOn ℝ ∞ (swirlError a h C d) sumRegion ∧
    ContDiffOn ℝ ∞ (axialError a h d) sumRegion := by
  constructor
  · intro y hy
    have hX : 0 < y.2.1 := hy.2.1
    have hr : ContDiffAt ℝ ∞ (fun z : Chart ↦ Real.sqrt (2 * z.2.1) / C) y :=
      ((contDiffAt_const.mul contDiffAt_snd.fst).sqrt
          (by positivity : (2 : ℝ) * y.2.1 ≠ 0)).div_const C
    have hs := SlowBorelBase.slowSum_smoothAt ha hd.phi h hy.1
    have h0 := (hd.phi 0).contDiffAt.comp y contDiffAt_snd
    exact ((hr.mul hs).sub (hr.mul h0)).contDiffWithinAt
  · intro y hy
    exact ((SlowBorelBase.slowSum_smoothAt ha hd.axial h hy.1).sub
      ((hd.axial 0).contDiffAt.comp y contDiffAt_snd)).contDiffWithinAt

/-- Both tangential errors retain their original `q^(2*h)` bounds at every
positive physical scale. -/
theorem normalized_tangential_bounds {a : ℕ → ℕ} {h C lo hi : ℝ}
    (hh : 0 < h) (hlo : 0 < lo) {d : SlowBorelBase.Coefficients}
    (hd : SlowBorelBase.SmoothCoefficients d)
    (ha : SlowBorelBase.AdmissibleScales h (SlowBorelBase.coefficientBundle C d)
      (SlowBorelBase.innerBox lo hi) a) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, 0 < q → ∀ w ∈ SlowBorelBase.innerBox lo hi,
      ‖SlowBorelBase.blownJet m (swirlError a h C d) (q, w)‖ ≤ B * q ^ (2 * h) ∧
      ‖SlowBorelBase.blownJet m (axialError a h d) (q, w)‖ ≤ B * q ^ (2 * h) := by
  obtain ⟨B, hB, hb⟩ := SlowBorelBase.normalized_tangential_bounds hh hlo hd ha m
  refine ⟨B, hB, fun q hq w hw ↦ ?_⟩
  by_cases hq1 : q ≤ 1
  · exact hb q hq hq1 w hw
  · have hq1' : 1 < q := lt_of_not_ge hq1
    have hv : SlowBorelBase.blownJet m (swirlError a h C d) (q, w) = 0 := by
      apply blownJet_eq_zero_of_above_one _ hq1' w m
      intro y hy
      simp only [swirlError, SlowBorelBase.normalizedSwirl,
        slowSum_eq_leading_of_one_le ha.positive h d.phi hy.le,
        SlowBorelBase.leadingSwirl, sub_self]
    have hg := correction_blownJet_eq_zero ha.positive h d.axial hq1' w m
    change SlowBorelBase.blownJet m (axialError a h d) (q, w) = 0 at hg
    rw [hv, hg, norm_zero]
    exact ⟨mul_nonneg hB.le (Real.rpow_nonneg hq.le _),
      mul_nonneg hB.le (Real.rpow_nonneg hq.le _)⟩

/-- For an admissible schedule, both rescaled errors have envelope jets with weight `Q_i^(2h)`. -/
private theorem band_error_envelopes {ι : Type*} {a : ℕ → ℕ} {h C qlo qhi lo hi : ℝ}
    (hh : 0 < h) (hqlo : 0 < qlo) (hlo : 0 < lo)
    {d : SlowBorelBase.Coefficients} (hd : SlowBorelBase.SmoothCoefficients d)
    (ha : SlowBorelBase.AdmissibleScales h (SlowBorelBase.coefficientBundle C d)
      (SlowBorelBase.innerBox lo hi) a)
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i) :
    EnvelopeJets (oneDomain ι (fun _ ↦ innerRegion qlo qhi lo hi)
      (fun _ ↦ innerRegion_open _ _ _ _)) (fun i _ ↦ Q i ^ (2 * h))
      (fun i ↦ swirlError a h C d ∘ SlowBorelBase.scaleMap (Q i)) ∧
    EnvelopeJets (oneDomain ι (fun _ ↦ innerRegion qlo qhi lo hi)
      (fun _ ↦ innerRegion_open _ _ _ _)) (fun i _ ↦ Q i ^ (2 * h))
      (fun i ↦ axialError a h d ∘ SlowBorelBase.scaleMap (Q i)) := by
  have hs := errors_smooth ha.strictMono h C hd
  constructor
  · apply normalized_error_envelope hh hqlo hlo Q hQ _ hs.1
    intro j
    obtain ⟨B, hB, hb⟩ := normalized_tangential_bounds hh hlo hd ha j
    exact ⟨B, hB, fun q hq w hw ↦ (hb q hq w hw).1⟩
  · apply normalized_error_envelope hh hqlo hlo Q hQ _ hs.2
    intro j
    obtain ⟨B, hB, hb⟩ := normalized_tangential_bounds hh hlo hd ha j
    exact ⟨B, hB, fun q hq w hw ↦ (hb q hq w hw).2⟩

/-- The chart input `(1 - T, (R² / 2, Z))` of a slow point. -/
noncomputable def physicalInput (p : Slow) : Chart := (1 - p.2.2, (p.1 ^ 2 / 2, p.2.1))

/-- The physical input is smooth. -/
private theorem physicalInput_smooth : ContDiff ℝ ∞ physicalInput :=
  (contDiff_const.sub contDiff_snd.snd).prodMk
    (((contDiff_fst.pow 2).div_const 2).prodMk contDiff_snd.fst)

/-- The normalized chart coordinates of a slow point. -/
noncomputable def normalizedCoordinates (h : ℝ) (p : Slow) : Chart :=
  SlowBorelBase.physicalChart h (physicalInput p)

/-- The normalized coordinates are the similarity coordinates `(Q, X, η)`. -/
theorem normalizedCoordinates_eq (h : ℝ) (p : Slow) :
    normalizedCoordinates h p =
      (SimilarityHomogeneity.chartQ h p,
        (SimilarityHomogeneity.chartX h p, SimilarityHomogeneity.chartEta h p)) := by
  simp only [normalizedCoordinates, physicalInput, SlowBorelBase.physicalChart,
    PhysicalCoordinateBounds.physicalQ, PhysicalCoordinateBounds.physicalX,
    PhysicalCoordinateBounds.physicalEta, PhysicalCoordinateBounds.timeShift,
    Function.comp_apply, PhysicalCoordinateBounds.qCoord, PhysicalCoordinateBounds.xCoord,
    PhysicalCoordinateBounds.etaCoord, SimilarityHomogeneity.chartQ,
    SimilarityHomogeneity.chartX, SimilarityHomogeneity.chartEta,
    SimilarityCoordinates.coordinateX, SimilarityCoordinates.coordinateEta,
    PhysicalCoordinateBounds.D]
  congr 2 <;> ring_nf

/-- The normalized coordinates are smooth at positive `T`. -/
theorem normalizedCoordinates_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : Slow} (hT : 0 < p.2.2) : ContDiffAt ℝ ∞ (normalizedCoordinates h) p :=
  (SlowBorelBase.physicalChart_smoothAt hh hh1 (show (physicalInput p).1 < 1 by
    dsimp [physicalInput]; linarith)).comp p physicalInput_smooth.contDiffAt

/-- The normalized scale is positive at positive `T`. -/
theorem normalizedCoordinates_q_pos {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : Slow} (hT : 0 < p.2.2) : 0 < (normalizedCoordinates h p).1 :=
  SlowBorelBase.physicalChart_positive hh hh1 (show (physicalInput p).1 < 1 by
    dsimp [physicalInput]; linarith)

/-- The normalized η lies in `(-1, 1)` at positive `T`. -/
theorem normalizedCoordinates_eta {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : Slow} (hT : 0 < p.2.2) : |(normalizedCoordinates h p).2.2| < 1 :=
  PhysicalCoordinateBounds.physicalEta_abs_lt_one (by linarith) (by linarith)
    (show (physicalInput p).1 < 1 by dsimp [physicalInput]; linarith)

/-- These are only pointwise geometric restrictions on the chart,
not coordinate-derivative or base-field estimates. -/
structure GeometryBounds {ι : Type*} (D : Domain ι Slow)
    (h r M qlo qhi lo hi : ℝ) : Prop where
  /-- The chart time coordinate is positive on every indexed domain. -/
  time : ∀ i p, p ∈ D.carrier i → 0 < p.2.2
  /-- The chart radial coordinate lies above the common lower bound. -/
  radius : ∀ i p, p ∈ D.carrier i → r ≤ p.1
  /-- Every chart point has norm at most the common geometry bound. -/
  bounded : ∀ i p, p ∈ D.carrier i → ‖p‖ ≤ M
  /-- The normalized time coordinate lies strictly between the specified bounds. -/
  q_range : ∀ i p, p ∈ D.carrier i →
    qlo < (normalizedCoordinates h p).1 ∧ (normalizedCoordinates h p).1 < qhi
  /-- The normalized radial coordinate lies strictly between the specified bounds. -/
  x_range : ∀ i p, p ∈ D.carrier i →
    lo < (normalizedCoordinates h p).2.1 ∧ (normalizedCoordinates h p).2.1 < hi

/-- The unit-scale version of a jet domain. -/
noncomputable def unitScale {ι E : Type*} [NormedAddCommGroup E] (D : Domain ι E) : Domain ι E :=
  oneDomain ι D.carrier D.isOpen

/-- The inverse coordinate jets are bounded for any fixed upper
q bound. The proof uses the normalized inverse-Jacobian expressions,
which are regular at the limiting forward parameters. -/
private theorem physicalChart_jet_bound {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (lo hi qhi : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Chart, p.1 < 1 →
      (SlowBorelBase.physicalChart h p).1 ≤ qhi →
      (SlowBorelBase.physicalChart h p).2.1 ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ j (SlowBorelBase.physicalChart h) p‖ ≤
        C * (SlowBorelBase.physicalChart h p).1 ^ (-(j : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := PhysicalCoordinateBounds.physical_coordinate_derivative_bounds
    (show 0 < 2 * h by linarith) (show 2 * h < 1 by linarith) lo hi qhi j
  refine ⟨C, hC, fun p hp hq hX ↦ ?_⟩
  have hj : (j : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl j
  have hqj := (PhysicalCoordinateBounds.physicalQ_contDiffAt
    (show 0 < 2 * h by linarith) (show 2 * h < 1 by linarith) hp).of_le hj
  have hxj := (PhysicalCoordinateBounds.physicalX_contDiffAt
    (show 0 < 2 * h by linarith) (show 2 * h < 1 by linarith) hp).of_le hj
  have hej := (PhysicalCoordinateBounds.physicalEta_contDiffAt
    (show 0 < 2 * h by linarith) (show 2 * h < 1 by linarith) hp).of_le hj
  obtain ⟨bq, be, bx⟩ := hb p hp hq hX
  change ‖iteratedFDeriv ℝ j (fun y ↦ (PhysicalCoordinateBounds.physicalQ (2 * h) y,
    (PhysicalCoordinateBounds.physicalX (2 * h) y,
        PhysicalCoordinateBounds.physicalEta (2 * h) y))) p‖ ≤ _
  rw [iteratedFDeriv_prodMk hqj (hxj.prodMk hej) le_rfl, iteratedFDeriv_prodMk hxj hej le_rfl,
    ContinuousMultilinearMap.opNorm_prod, ContinuousMultilinearMap.opNorm_prod]
  exact max_le bq (max_le bx be)

/-- Uniform jets of `(rho,X,eta)` on strictly positive time. No lower
bound on time is imposed, and no derivative at time zero is used. -/
theorem normalizedCoordinates_polynomial {ι : Type*} {D : Domain ι Slow}
    {h r M qlo qhi lo hi : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hqlo : 0 < qlo)
    (H : GeometryBounds D h r M qlo qhi lo hi) :
    PolynomialJets (unitScale D) (fun _ ↦ normalizedCoordinates h) := by
  apply uniform_polynomial D.isOpen
  · intro i p hp
    exact (normalizedCoordinates_smoothAt hh hh1 (H.time i p hp)).contDiffWithinAt
  · intro N
    classical
    choose C hC hb using fun j ↦ physicalChart_jet_bound hh hh1 lo hi qhi j
    obtain ⟨B, hB, hBj⟩ := JetBounds.compact_jet_bound isOpen_univ physicalInput_smooth.contDiffOn
      (isCompact_closedBall (0 : Slow) M) (subset_univ _) N
    let A := 1 + ∑ j ∈ Finset.range (N + 1), C j * qlo ^ (-(j : ℝ))
    have hA : 0 < A := by
      dsimp [A]
      exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ ↦
        mul_nonneg (hC j).le (Real.rpow_nonneg hqlo.le _)))
    refine ⟨(N.factorial : ℝ) * A * B ^ N, by positivity, ?_⟩
    intro i p hp
    have hT := H.time i p hp
    have hphys : (physicalInput p).1 < 1 := by dsimp [physicalInput]; linarith
    have hq := normalizedCoordinates_q_pos hh hh1 hT
    have houter (j : ℕ) (hj : j ≤ N) :
        ‖iteratedFDeriv ℝ j (SlowBorelBase.physicalChart h) (physicalInput p)‖ ≤ A := by
      have hhj := hb j (physicalInput p) hphys (H.q_range i p hp).2.le
        ⟨(H.x_range i p hp).1.le, (H.x_range i p hp).2.le⟩
      have hpow : (normalizedCoordinates h p).1 ^ (-(j : ℝ)) ≤ qlo ^ (-(j : ℝ)) := by
        rw [Real.rpow_neg hq.le, Real.rpow_neg hqlo.le, Real.rpow_natCast, Real.rpow_natCast]
        exact inv_anti₀ (pow_pos hqlo j) (pow_le_pow_left₀ hqlo.le (H.q_range i p hp).1.le j)
      have hsum := Finset.single_le_sum (fun j _ ↦
        mul_nonneg (hC j).le (Real.rpow_nonneg hqlo.le (-(j : ℝ))))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      exact (hhj.trans (mul_le_mul_of_nonneg_left hpow (hC j).le)).trans (by dsimp [A]; linarith)
    let U : Set Slow := {p | 0 < p.2.2}
    let V : Set Chart := Iio 1 ×ˢ univ
    have hU : IsOpen U := isOpen_lt continuous_const continuous_snd.snd
    have hV : IsOpen V := isOpen_Iio.prod isOpen_univ
    have hF : ContDiffOn ℝ ∞ (SlowBorelBase.physicalChart h) V :=
      fun q hq ↦ (SlowBorelBase.physicalChart_smoothAt hh hh1 hq.1).contDiffWithinAt
    have hmap : MapsTo physicalInput U V := by
      intro q hq
      have ht : 0 < q.2.2 := hq
      exact ⟨by change 1 - q.2.2 < 1; linarith, mem_univ _⟩
    have hpnorm : p ∈ Metric.closedBall (0 : Slow) M := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using H.bounded i p hp
    have hchain := norm_iteratedFDerivWithin_comp_le hF physicalInput_smooth.contDiffOn
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl N) hV.uniqueDiffOn hU.uniqueDiffOn hmap hT
      (C := A) (D := B) (fun j hj ↦ ?_) (fun j hj1 hj ↦ ?_)
    · simp only [iteratedFDerivWithin_of_isOpen N hU hT] at hchain
      exact hchain
    · rw [iteratedFDerivWithin_of_isOpen j hV (hmap hT)]
      exact houter j hj
    · rw [iteratedFDerivWithin_of_isOpen j hU hT]
      exact (hBj j hj p hpnorm).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hj1)

/-- The axial normalization factor `q^(-A)`. -/
noncomputable def axialFactor (h : ℝ) (p : Slow) : ℝ :=
  (normalizedCoordinates h p).1 ^ (-CoordinateAlgebra.A h)

/-- The frequency normalization factor `q^(-A) / R`. -/
noncomputable def frequencyFactor (h : ℝ) (p : Slow) : ℝ := axialFactor h p / p.1

/-- The `Q^A`-normalized angular velocity divided by the normalized
radius. The factor `1/R` is retained in the definition. -/
noncomputable def frequency (a : ℕ → ℕ) (h C : ℝ) (d : SlowBorelBase.Coefficients)
    (Q : ℝ) (p : Slow) : ℝ :=
  frequencyFactor h p * SlowBorelBase.normalizedSwirl a h C d
    (SlowBorelBase.scaleMap Q (normalizedCoordinates h p))

/-- The `Q^A`-normalized axial velocity in the band chart. -/
noncomputable def axial (a : ℕ → ℕ) (h : ℝ) (d : SlowBorelBase.Coefficients)
    (Q : ℝ) (p : Slow) : ℝ :=
  axialFactor h p * SlowBorelBase.slowSum a h d.axial
    (SlowBorelBase.scaleMap Q (normalizedCoordinates h p))

/-- The leading term of the normalized frequency. -/
noncomputable def leadingFrequency (h C : ℝ) (d : SlowBorelBase.Coefficients) (p : Slow) : ℝ :=
  frequencyFactor h p * SlowBorelBase.leadingSwirl C d (normalizedCoordinates h p).2

/-- The leading term of the normalized axial velocity. -/
noncomputable def leadingAxial (h : ℝ) (d : SlowBorelBase.Coefficients) (p : Slow) : ℝ :=
  axialFactor h p * d.axial 0 (normalizedCoordinates h p).2

/-- Under the geometry bounds, both normalization factors have polynomial jets. -/
theorem geometry_factors_polynomial {ι : Type*} {D : Domain ι Slow}
    {h r M qlo qhi lo hi : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hr : 0 < r) (hM : 1 ≤ M) (hqlo : 0 < qlo)
    (H : GeometryBounds D h r M qlo qhi lo hi) :
    PolynomialJets (unitScale D) (fun _ ↦ frequencyFactor h) ∧
    PolynomialJets (unitScale D) (fun _ ↦ axialFactor h) := by
  have hc := normalizedCoordinates_polynomial hh hh1 hqlo H
  have hq := hc.clm (ContinuousLinearMap.fst ℝ ℝ SlowBorelBase.Inner)
  have hp : PolynomialJets (unitScale D) (fun _ ↦ axialFactor h) := by
    exact hq.compact_comp isOpen_Ioi
      (show ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ (-CoordinateAlgebra.A h)) (Ioi 0) from
        fun x hx ↦ (contDiffAt_id.rpow_const_of_ne hx.ne').contDiffWithinAt)
      isCompact_Icc (fun x hx ↦ hqlo.trans_le hx.1)
      (fun i p hp ↦ ⟨(H.q_range i p hp).1.le, (H.q_range i p hp).2.le⟩)
  have hR : PolynomialJets (unitScale D) (fun _ p ↦ p.1) := by
    have hrange (i : ι) (p : Slow) (hp : p ∈ (unitScale D).carrier i) : |p.1| ≤ M := by
      simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans (H.bounded i p hp)
    simpa only [ContinuousLinearMap.coe_fst', add_zero, pow_zero, mul_one] using
      (PolynomialJets.affine (D := unitScale D) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
        (fun _ ↦ 0) (m := 0) hM (by
          simpa only [ContinuousLinearMap.coe_fst', add_zero, pow_zero, mul_one, Real.norm_eq_abs]
              using hrange))
  have hRi := hR.inv hr (fun i p hp ↦ by
      rw [abs_of_pos (hr.trans_le (H.radius i p hp))]
      exact H.radius i p hp)
    (fun i p hp ↦ by
      simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans (H.bounded i p hp))
  refine ⟨?_, hp⟩
  have he := hp.mul hRi
  exact he

/-- Both leading fields have polynomial jets. -/
private theorem leading_fields_polynomial {ι : Type*} {D : Domain ι Slow}
    {h r M qlo qhi lo hi C : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hr : 0 < r) (hM : 1 ≤ M) (hqlo : 0 < qlo) (hlo : 0 < lo)
    (H : GeometryBounds D h r M qlo qhi lo hi)
    {d : SlowBorelBase.Coefficients} (hd : SlowBorelBase.SmoothCoefficients d) :
    PolynomialJets (unitScale D) (fun _ ↦ leadingFrequency h C d) ∧
    PolynomialJets (unitScale D) (fun _ ↦ leadingAxial h d) := by
  have hc := normalizedCoordinates_polynomial hh hh1 hqlo H
  have hcinner := hc.clm (ContinuousLinearMap.snd ℝ ℝ SlowBorelBase.Inner)
  have hmap (i : ι) (p : Slow) (hp : p ∈ (unitScale D).carrier i) : (normalizedCoordinates h p).2 ∈
      SlowBorelBase.innerBox lo hi := by
    have he := normalizedCoordinates_eta hh hh1 (H.time i p hp)
    exact ⟨⟨(H.x_range i p hp).1.le, (H.x_range i p hp).2.le⟩,
      (abs_lt.mp he).1.le, (abs_lt.mp he).2.le⟩
  have hs : ContDiffOn ℝ ∞ (SlowBorelBase.leadingSwirl C d)
      {w : SlowBorelBase.Inner | 0 < w.1} := by
    intro w hw
    have hX : 0 < w.1 := hw
    exact ((((contDiffAt_const.mul contDiffAt_fst).sqrt
      (by positivity : (2 : ℝ) * w.1 ≠ 0)).div_const C).mul (hd.phi 0).contDiffAt).contDiffWithinAt
  have hv := hcinner.compact_comp (isOpen_lt continuous_const continuous_fst) hs
    (SlowBorelBase.innerBox_isCompact lo hi) (fun _ hx ↦ hlo.trans_le hx.1.1) hmap
  have hg := hcinner.compact_comp isOpen_univ (hd.axial 0).contDiffOn
    (SlowBorelBase.innerBox_isCompact lo hi) (subset_univ _) hmap
  have hf := geometry_factors_polynomial hh hh1 hr hM hqlo H
  exact ⟨hf.1.mul hv, hf.2.mul hg⟩

/-- All quantities in this conclusion are summed-field formulas. -/
structure Estimates {ι : Type*} (D : Domain ι Slow) (Q : ι → ℝ)
    (a : ℕ → ℕ) (h C : ℝ) (d : SlowBorelBase.Coefficients) : Prop where
  /-- The frequency-minus-leading-profile jets have envelope `Q ^ (2h)`. -/
  frequency_error : EnvelopeJets (unitScale D) (fun i _ ↦ Q i ^ (2 * h))
    (fun i p ↦ frequency a h C d (Q i) p - leadingFrequency h C d p)
  /-- The axial-minus-leading-profile jets have envelope `Q ^ (2h)`. -/
  axial_error : EnvelopeJets (unitScale D) (fun i _ ↦ Q i ^ (2 * h))
    (fun i p ↦ axial a h d (Q i) p - leadingAxial h d p)
  /-- The leading frequency profile has polynomial jet bounds. -/
  leading_frequency : PolynomialJets (unitScale D) (fun _ ↦ leadingFrequency h C d)
  /-- The leading axial profile has polynomial jet bounds. -/
  leading_axial : PolynomialJets (unitScale D) (fun _ ↦ leadingAxial h d)
  /-- The full frequency profiles have polynomial jet bounds. -/
  frequency_jets : PolynomialJets (unitScale D) (fun i ↦ frequency a h C d (Q i))
  /-- The full axial profiles have polynomial jet bounds. -/
  axial_jets : PolynomialJets (unitScale D) (fun i ↦ axial a h d (Q i))

/-- The chart estimates hold for the base on every band with `0 < Q_i ≤ 1`. -/
theorem band_estimates {ι : Type*} {D : Domain ι Slow}
    {a : ℕ → ℕ} {h C r M qlo qhi lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hr : 0 < r) (hM : 1 ≤ M)
    (hqlo : 0 < qlo) (hlo : 0 < lo)
    (H : GeometryBounds D h r M qlo qhi lo hi)
    {d : SlowBorelBase.Coefficients} (hd : SlowBorelBase.SmoothCoefficients d)
    (ha : SlowBorelBase.AdmissibleScales h (SlowBorelBase.coefficientBundle C d)
      (SlowBorelBase.innerBox lo hi) a)
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i) (hQ1 : ∀ i, Q i ≤ 1) : Estimates D Q a h C d := by
  have he := band_error_envelopes hh hqlo hlo hd ha Q hQ (qhi := qhi)
  have hc := normalizedCoordinates_polynomial hh hh1 hqlo H
  have hmap (i : ι) (p : Slow) (hp : p ∈ (unitScale D).carrier i) : normalizedCoordinates h p ∈
      innerRegion qlo qhi lo hi := by
    have heta := abs_lt.mp (normalizedCoordinates_eta hh hh1 (H.time i p hp))
    exact ⟨H.q_range i p hp, H.x_range i p hp, heta⟩
  have hev := he.1.comp hc (fun _ ↦ rfl) hmap
  have heg := he.2.comp hc (fun _ ↦ rfl) hmap
  have hf := geometry_factors_polynomial hh hh1 hr hM hqlo H
  have h0 := leading_fields_polynomial (C := C) hh hh1 hr hM hqlo hlo H hd
  have hF : EnvelopeJets (unitScale D) (fun i _ ↦ Q i ^ (2 * h))
      (fun i p ↦ frequency a h C d (Q i) p - leadingFrequency h C d p) := by
    apply (hev.polynomial_smul hf.1).congr
    intro i p _
    simp only [frequency, leadingFrequency, swirlError, Function.comp_apply, smul_eq_mul, mul_sub,
        SlowBorelBase.scaleMap_apply]
  have hG : EnvelopeJets (unitScale D) (fun i _ ↦ Q i ^ (2 * h))
      (fun i p ↦ axial a h d (Q i) p - leadingAxial h d p) := by
    apply (heg.polynomial_smul hf.2).congr
    intro i p _
    simp only [axial, leadingAxial, axialError, Function.comp_apply, smul_eq_mul, mul_sub,
        SlowBorelBase.scaleMap_apply]
  have hw i p (_hp : p ∈ (unitScale D).carrier i) : Q i ^ (2 * h) ≤ 1 :=
    Real.rpow_le_one (hQ i).le (hQ1 i) (by linarith)
  refine ⟨hF, hG, h0.1, h0.2, ?_, ?_⟩
  · exact ((hF.to_polynomial hw).add h0.1).congr (fun _ _ _ ↦ sub_add_cancel _ _)
  · exact ((hG.to_polynomial hw).add h0.2).congr (fun _ _ _ ↦ sub_add_cancel _ _)

/-- With unit bookkeeping scale, polynomial bounds are uniform bounds. -/
theorem polynomial_unit_bound {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Domain ι E} {f : ι → E → F}
    (hf : PolynomialJets (unitScale D) f) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i j, j ≤ N → ∀ x ∈ D.carrier i,
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C := by
  obtain ⟨C, hC, m, hm⟩ := hf.bound N
  exact ⟨C, hC,
      fun i j hj x hx ↦ by
      simpa only [unitScale, oneDomain, one_pow, mul_one] using hm i j hj x hx⟩

/-- Envelope jets on the unit-scale domain give one constant `C ≥ 1` for all jets up to order
`N`. -/
theorem envelope_unit_bound {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Domain ι E} {f : ι → E → F} {w : ι → E → ℝ}
    (hf : EnvelopeJets (unitScale D) w f) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i x, x ∈ D.carrier i → ∀ j, j ≤ N →
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C * w i x := by
  obtain ⟨C, hC, m, hm⟩ := hf.bound N
  exact ⟨C, hC,
      fun i x hx j hj ↦ by
      simpa only [unitScale, oneDomain, one_pow, mul_one] using hm i x hx j hj⟩

/-- Polynomial jets on the unit-scale domain are polynomial jets on the original domain. -/
theorem polynomial_of_unit {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Domain ι E} {f : ι → E → F}
    (hf : PolynomialJets (unitScale D) f) : PolynomialJets D f := by
  refine ⟨hf.smooth, fun N ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := polynomial_unit_bound hf N
  exact ⟨C, hC, 0, fun i j hj x hx ↦ by simpa only [pow_zero, mul_one] using hb i j hj x hx⟩

/-- The chart estimates give polynomial jets for the frequency and the axial velocity. -/
theorem Estimates.polynomial_fields {ι : Type*} {D : Domain ι Slow} {Q : ι → ℝ}
    {a : ℕ → ℕ} {h C : ℝ} {d : SlowBorelBase.Coefficients} (H : Estimates D Q a h C d) :
    PolynomialJets D (fun i ↦ frequency a h C d (Q i)) ∧
    PolynomialJets D (fun i ↦ axial a h d (Q i)) :=
  ⟨polynomial_of_unit H.frequency_jets, polynomial_of_unit H.axial_jets⟩

/-- The all-order error estimates supply the precise C1/C2 input
of `BasePhaseGeometry`. The constant is chosen before the band or label. -/
private theorem Estimates.localBaseBounds {ι : Type*} {D : Domain ι Slow} {Q : ι → ℝ}
    {a : ℕ → ℕ} {h C : ℝ} {d : SlowBorelBase.Coefficients}
    (H : Estimates D Q a h C d) (hh : 0 ≤ h)
    (hQ : ∀ i, 0 < Q i) (hQ1 : ∀ i, Q i ≤ 1)
    (hconvex : ∀ i, Convex ℝ (D.carrier i)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i,
      PhaseEstimates.LocalBaseBounds (frequency a h C d (Q i)) (axial a h d (Q i))
        (leadingFrequency h C d) (leadingAxial h d) (D.carrier i) B (Q i ^ h) := by
  obtain ⟨CF, hCF, hEF⟩ := envelope_unit_bound H.frequency_error 1
  obtain ⟨CG, hCG, hEG⟩ := envelope_unit_bound H.axial_error 1
  obtain ⟨BF, hBF, hBFj⟩ := polynomial_unit_bound H.leading_frequency 2
  obtain ⟨BG, hBG, hBGj⟩ := polynomial_unit_bound H.leading_axial 2
  let K := CF + CG + BF + BG + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hCFK : CF ≤ K := by dsimp [K]; linarith
  have hCGK : CG ≤ K := by dsimp [K]; linarith
  have hBFK : BF ≤ K := by dsimp [K]; linarith
  have hBGK : BG ≤ K := by dsimp [K]; linarith
  refine ⟨2 * K, by linarith, fun i ↦ ?_⟩
  have hsquare : (Q i ^ h) ^ 2 = Q i ^ (2 * h) := by
    rw [← Real.rpow_mul_natCast (hQ i).le]
    congr 1
    ring
  have hsmall : (Q i ^ h) ^ 2 ≤ 1 := by
    rw [hsquare]
    exact Real.rpow_le_one (hQ i).le (hQ1 i) (mul_nonneg (by norm_num) hh)
  have hF (x : Slow) (hx : x ∈ D.carrier i) :=
    (H.frequency_jets.smooth i).contDiffAt ((D.isOpen i).mem_nhds hx)
  have hG (x : Slow) (hx : x ∈ D.carrier i) :=
    (H.axial_jets.smooth i).contDiffAt ((D.isOpen i).mem_nhds hx)
  have hF0 (x : Slow) (hx : x ∈ D.carrier i) :=
    (H.leading_frequency.smooth i).contDiffAt ((D.isOpen i).mem_nhds hx)
  have hG0 (x : Slow) (hx : x ∈ D.carrier i) :=
    (H.leading_axial.smooth i).contDiffAt ((D.isOpen i).mem_nhds hx)
  apply BasePhaseGeometry.localBase_of_normalized_error (zero_le_one.trans hK) hsmall (hconvex i)
    (fun x hx ↦ (hF x hx).differentiableAt (by simp))
    (fun x hx ↦ (hG x hx).differentiableAt (by simp))
    (fun x hx ↦ (hF0 x hx).differentiableAt (by simp))
    (fun x hx ↦ (hG0 x hx).differentiableAt (by simp))
    (fun x hx ↦ ((hF0 x hx).fderiv_right (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).differentiableAt
        (by simp))
    (fun x hx ↦ ((hG0 x hx).fderiv_right (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).differentiableAt
        (by simp))
  · intro x hx
    rw [← norm_iteratedFDeriv_one]
    exact (hBFj i 1 (by norm_num) x hx).trans hBFK
  · intro x hx
    rw [← norm_iteratedFDeriv_one]
    exact (hBGj i 1 (by norm_num) x hx).trans hBGK
  · intro x hx
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hBFj i 2 le_rfl x hx).trans hBFK
  · intro x hx
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hBGj i 2 le_rfl x hx).trans hBGK
  · intro x hx
    have he := hEF i x hx 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at he
    rw [hsquare]
    exact he.trans (mul_le_mul_of_nonneg_right hCFK (Real.rpow_nonneg (hQ i).le _))
  · intro x hx
    have he := hEF i x hx 1 le_rfl
    rw [norm_iteratedFDeriv_one, fderiv_fun_sub ((hF x hx).differentiableAt (by simp))
      ((hF0 x hx).differentiableAt (by simp))] at he
    rw [hsquare]
    exact he.trans (mul_le_mul_of_nonneg_right hCFK (Real.rpow_nonneg (hQ i).le _))
  · intro x hx
    have he := hEG i x hx 1 le_rfl
    rw [norm_iteratedFDeriv_one, fderiv_fun_sub ((hG x hx).differentiableAt (by simp))
      ((hG0 x hx).differentiableAt (by simp))] at he
    rw [hsquare]
    exact he.trans (mul_le_mul_of_nonneg_right hCGK (Real.rpow_nonneg (hQ i).le _))

/-- Exact homogeneity of the inverse chart under the physical band
rescaling. The frozen summation variable is `Q*rho`. -/
theorem physicalChart_band {h Q : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) {p : Slow} (hT : 0 < p.2.2) :
    SlowBorelBase.physicalChart h
      (SimilarityHomogeneity.physicalScale h Q (physicalInput p)) =
      SlowBorelBase.scaleMap Q (normalizedCoordinates h p) := by
  have hp : (physicalInput p).1 < 1 := by dsimp [physicalInput]; linarith
  simp only [SlowBorelBase.physicalChart_eq, SimilarityHomogeneity.q_physicalScale hh hh1 hQ hp,
    SimilarityHomogeneity.inner_physicalScale hh hh1 hQ hp,
    SlowBorelBase.scaleMap_apply, normalizedCoordinates]

/-- Cancelling the physical `Q^A` normalization leaves precisely `rho^(-A)`. -/
theorem normalized_power {Q rho A : ℝ} (hQ : 0 < Q) :
    Q ^ A * (Q * rho) ^ (-A) = rho ^ (-A) := by
  have hQA : Q ^ A * Q ^ (-A) = 1 := by rw [← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero]
  rcases lt_trichotomy rho 0 with hr | rfl | hr
  · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg hQ hr), Real.rpow_def_of_neg hr,
      Real.log_mul hQ.ne' hr.ne, add_mul, Real.exp_add, ← Real.rpow_def_of_pos hQ]
    linear_combination (Real.exp (Real.log rho * -A) * Real.cos (-A * Real.pi)) * hQA
  · rcases eq_or_ne A 0 with rfl | hA
    · simp
    · rw [mul_zero, Real.zero_rpow (neg_ne_zero.mpr hA), mul_zero]
  · rw [Real.mul_rpow hQ.le hr.le, ← mul_assoc, hQA, one_mul]

/-- The leading angular frequency retains the `1/R` factor; simplifying it
uses the relation `X=R²/(2*rho)`. -/
theorem leadingFrequency_eq {h C : ℝ} {d : SlowBorelBase.Coefficients}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : Slow} (hT : 0 < p.2.2) (hR : 0 < p.1) :
    leadingFrequency h C d p =
      (normalizedCoordinates h p).1 ^ (-CoordinateAlgebra.A h - 1 / 2) / C *
        d.phi 0 (normalizedCoordinates h p).2 := by
  have hrho := normalizedCoordinates_q_pos hh hh1 hT
  have hX : 2 * (normalizedCoordinates h p).2.1 =
      p.1 ^ 2 / (normalizedCoordinates h p).1 := by
    rw [normalizedCoordinates_eq]
    simp only [SimilarityHomogeneity.chartX, SimilarityCoordinates.coordinateX,
      SimilarityHomogeneity.chartQ]
    ring
  unfold leadingFrequency frequencyFactor axialFactor SlowBorelBase.leadingSwirl
  rw [hX, Real.sqrt_div (sq_nonneg p.1), Real.sqrt_sq hR.le,
    Real.sqrt_eq_rpow, Real.rpow_sub hrho]
  calc
    _ = (p.1 / p.1) * (((normalizedCoordinates h p).1 ^ (-CoordinateAlgebra.A h) /
        (normalizedCoordinates h p).1 ^ (1 / 2 : ℝ)) / C * d.phi 0 (normalizedCoordinates h
            p).2) := by ring
    _ = _ := by rw [div_self hR.ne', one_mul]

/-- The spacetime point `(1 - Q T, (√Q R, 0, Q^D Z))` of a slow point on the band of scale `Q`. -/
noncomputable def bandPoint (h Q : ℝ) (p : Slow) : ProblemStatement.SpaceTime :=
  (1 - Q * p.2.2, !₂[Real.sqrt Q * p.1, 0, Q ^ CoordinateAlgebra.D h * p.2.1])

/-- At positive `T` the band point lies before the terminal time. -/
theorem bandPoint_time {h Q : ℝ} (hQ : 0 < Q) {p : Slow} (hT : 0 < p.2.2) :
    (bandPoint h Q p).1 < 1 := by
  change 1 - Q * p.2.2 < 1
  linarith [mul_pos hQ hT]

/-- The profile point of the band point is the physical scaling of the physical input. -/
theorem bandPoint_profile {h Q : ℝ} (hQ : 0 ≤ Q) (p : Slow) :
    AxisymmetricFields.profilePoint (bandPoint h Q p).1 (bandPoint h Q p).2 =
      SimilarityHomogeneity.physicalScale h Q (physicalInput p) := by
  apply Prod.ext
  · change 1 - Q * p.2.2 = 1 - Q * (1 - (1 - p.2.2))
    ring
  · apply Prod.ext
    · change ((Real.sqrt Q * p.1) ^ 2 + 0 ^ 2) / 2 = Q * (p.1 ^ 2 / 2)
      rw [mul_pow, Real.sq_sqrt hQ]
      ring
    · rfl

/-- The Cartesian chart of the band point is the scaled normalized coordinates. -/
theorem bandPoint_chart {h Q : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) {p : Slow} (hT : 0 < p.2.2) :
    SlowBorelBase.cartesianChart h (bandPoint h Q p) =
      SlowBorelBase.scaleMap Q (normalizedCoordinates h p) := by
  unfold SlowBorelBase.cartesianChart
  rw [bandPoint_profile hQ.le, physicalChart_band hh hh1 hQ hT]

/-- Equality with the axial component of the constructed curl base. -/
theorem axial_eq_normalized_velocity {a : ℕ → ℕ} (ha : StrictMono a) {h C Q : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hQ : 0 < Q)
    {d : SlowBorelBase.Coefficients} (hd : SlowBorelBase.SmoothCoefficients d)
    {p : Slow} (hT : 0 < p.2.2) :
    axial a h d Q p = Q ^ CoordinateAlgebra.A h *
      SlowBorelBase.baseVelocity a h C d (bandPoint h Q p) 2 := by
  rw [SlowBorelBase.baseVelocity_axial ha hh hh1 hd C (bandPoint_time (h := h) hQ hT)]
  unfold SlowBorelBase.physicalProfile
  rw [bandPoint_profile hQ.le, physicalChart_band hh hh1 hQ hT]
  simp only [SlowBorelBase.scaleMap_apply, smul_eq_mul]
  rw [← mul_assoc, normalized_power hQ]
  rfl

/-- Equality with `Q^A` times the constructed angular velocity,
divided by the normalized radius. -/
theorem frequency_eq_normalized_velocity {a : ℕ → ℕ} (ha : StrictMono a) {h C Q : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hQ : 0 < Q)
    {d : SlowBorelBase.Coefficients} (hd : SlowBorelBase.SmoothCoefficients d)
    {p : Slow} (hT : 0 < p.2.2) (hR : 0 < p.1) :
    frequency a h C d Q p = Q ^ CoordinateAlgebra.A h *
      SlowBorelBase.baseVelocity a h C d (bandPoint h Q p) 1 / p.1 := by
  have hv := SlowBorelBase.baseVelocity_one_eq_normalizedSwirl ha hh hh1 hd C
    (bandPoint_time (h := h) hQ hT) (bandPoint h Q p).2 rfl
    (show 0 < Real.sqrt Q * p.1 from mul_pos (Real.sqrt_pos.2 hQ) hR)
  rw [bandPoint_chart hh hh1 hQ hT] at hv
  rw [hv]
  unfold frequency frequencyFactor axialFactor
  simp only [SlowBorelBase.scaleMap_apply]
  rw [← mul_assoc, normalized_power hQ]
  ring

/-- Every positive active label above a single fixed band. -/
noncomputable def CellIndex (h lo hi : ℝ) (N : ℕ) :=
  {L : PositiveRepresentatives.ActiveLabel (PrimaryRepresentatives.referenceCompact h lo hi) //
    N ≤ L.val.1}

/-- The band of a cell label. -/
noncomputable def cellBand {h lo hi : ℝ} {N : ℕ} (L : CellIndex h lo hi N) : ℕ := L.val.val.1

/-- The convex positive-time three-mesh cells. The slow scale is the paper's `S_n`. -/
noncomputable def positiveCellDomain (h lo hi : ℝ) (N : ℕ) : Domain (CellIndex h lo hi N) Slow where
  scale L := ChartScales.S (cellBand L)
  carrier L := PositiveRepresentatives.positiveCell L.val.val.1 L.val.val.2
  isOpen L := PositiveRepresentatives.positiveCell_open _ _
  one_le_scale L := by
    have hn : (1 : ℝ) ≤ L.val.val.1 := by exact_mod_cast L.val.property.1
    change 1 ≤ (L.val.val.1 : ℝ) ^ 2
    nlinarith

/-- Full conclusion from the constructed inputs. The fixed annular profile and one
admissible Borel schedule give all-order estimates and a single local-base
constant on every enlarged positive-time cell above one band.
No representative proximity, inverse-coordinate jets, or local-base
estimates are hypotheses of this theorem. -/
theorem exists_positive_charts {a : ℕ → ℕ} {h C lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hlo : 0 < lo) (hhi : lo ≤ hi)
    {d : SlowBorelBase.Coefficients} (hd : SlowBorelBase.SmoothCoefficients d)
    (ha : SlowBorelBase.AdmissibleScales h (SlowBorelBase.coefficientBundle C d)
      (SlowBorelBase.innerBox (lo / 2) (2 * hi)) a) (N0 : ℕ) :
    ∃ N : ℕ, N0 ≤ N ∧
      Estimates (positiveCellDomain h lo hi N) (fun L ↦ ChartScales.Q (cellBand L)) a h C d ∧
      ∃ B : ℝ, 1 ≤ B ∧ ∀ L : CellIndex h lo hi N,
        PhaseEstimates.LocalBaseBounds
          (frequency a h C d (ChartScales.Q (cellBand L)))
          (axial a h d (ChartScales.Q (cellBand L)))
          (leadingFrequency h C d) (leadingAxial h d)
          ((positiveCellDomain h lo hi N).carrier L) B (ChartScales.epsilon h (cellBand L)) := by
  obtain ⟨Nc, hNc⟩ := PositiveRepresentatives.exists_positive_reference_charts hh hh1 hlo hhi
  set N := max N0 Nc
  have hNNc : Nc ≤ N := le_max_right _ _
  have hc (L : CellIndex h lo hi N) (p : Slow)
      (hp : p ∈ (positiveCellDomain h lo hi N).carrier L) :=
    (hNc L.val (hNNc.trans L.property)).2.2.2.2 p hp
  have hgeom : GeometryBounds (positiveCellDomain h lo hi N) h (Real.sqrt lo / 2)
      (PositiveRepresentatives.cellBound hi) (1 / 4) 4 (lo / 2) (2 * hi) := by
    refine ⟨fun L p hp ↦ (hc L p hp).2.2.2.1,
      fun L p hp ↦ (hc L p hp).2.1,
      fun L p hp ↦ (hc L p hp).2.2.1, ?_, ?_⟩
    · intro L p hp
      simp only [normalizedCoordinates_eq]
      exact (hc L p hp).2.2.2.2.1
    · intro L p hp
      simp only [normalizedCoordinates_eq]
      exact (hc L p hp).2.2.2.2.2
  have hM : 1 ≤ PositiveRepresentatives.cellBound hi :=
    (show (1 : ℝ) ≤ 3 by norm_num).trans (le_max_right _ _)
  have he := band_estimates hh hh1 (half_pos (Real.sqrt_pos.mpr hlo)) hM
    (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hlo)
    hgeom hd ha (fun L ↦ ChartScales.Q (cellBand L))
    (fun L ↦ ChartScales.Q_pos (cellBand L)) (fun L ↦ ChartScales.Q_le_one (cellBand L))
  refine ⟨N, le_max_left _ _, he, ?_⟩
  exact he.localBaseBounds hh.le (fun L ↦ ChartScales.Q_pos (cellBand L))
    (fun L ↦ ChartScales.Q_le_one (cellBand L))
    (fun L ↦ PositiveRepresentatives.positiveCell_convex _ _)

end NavierStokes.BaseChartJets
