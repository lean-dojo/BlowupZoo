/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

import NavierStokes.Analysis.Parametric.Extension.FlatFactor
import NavierStokes.Analysis.Smooth.Families.ParameterIntegral
public import NavierStokes.Profiles.Histories.Basic
public import NavierStokes.Profiles.Natural.Profile
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import CAS.CEGA

/-!
# The reference continuation

In the logarithmic radius `y = log(X/X₀)` with `X₀ = 4/Λ`, the reference continuation `φ_r, U_r` of
Appendix B.5 agrees with the analytic axis profile for `y ≤ t₁`; on `t₁ < y < 2t₁` the slopes
`∂_y log φ` and `∂_y U` are the natural slopes at the same radius multiplied by
`1 - σ((y - t₁)/t₁)`, as in (B.22), and beyond `2t₁` both fields are constant in `y`. Here `t₁` is
the transition length `δ`. Smoothness comes from a rescaled master family that stays smooth at
`δ = 0`, and compactness then shows that every fixed parameter jet of the reference fields tends to
its endpoint value as `δ → 0`. The pressure, moments and lags are recomputed from the reference
fields by radial integration.

## Main definitions

* `slopeCutoff`, `dampedSlope`, `continuation`: the cutoff of (B.22) and the continuation.
* `master`: the rescaled master family.
* `Input`: the natural profile data.
* `refF`, `refU`, `histories`: the reference fields and their histories.

## Main results

* `continuation_smooth`, `refF_smooth`, `refU_smooth`: smoothness.
* `continuation_parameter_jet_close`: parameter jets converge as `δ → 0`.
* `refF_eq_natural`, `refU_eq_natural`: the reference fields are natural up to `X₀ e^δ`.
* `freeze_before_Xbig`: the reference freezes before `X_b`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section B.5: the reference continuation of equation (B.22).
-/

public section

noncomputable section

namespace NavierStokes.ReferencePath

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open ProfileHistories

/-- The strip `ℝ × J`. -/
@[expose] def fullStrip (J : Set ℝ) (hJ : IsOpen J) : RadialDomain where
  carrier := univ ×ˢ J
  isOpen := isOpen_univ.prod hJ
  scale_mem := fun _ hp _ _ ↦ ⟨mem_univ _, hp.2⟩

/-- The strip `(-∞, T) × J`. -/
@[expose] def earlyStrip (T : ℝ) (hT : 0 < T) (J : Set ℝ) (hJ : IsOpen J) : RadialDomain where
  carrier := Iio T ×ˢ J
  isOpen := isOpen_Iio.prod hJ
  scale_mem := by
    intro p hp t ht
    refine ⟨?_, hp.2⟩
    rcases le_total p.1 0 with hx | hx
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ht.1 hx) hT
    · exact lt_of_le_of_lt (mul_le_of_le_one_left hx ht.2) hp.1

/-- The cutoff `1 - σ((t - δ)/δ)`: one until `t = δ` and zero from `2δ` on. -/
@[expose] def slopeCutoff (δ t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - δ) / δ)

/-- The cutoff is smooth. -/
theorem slopeCutoff_smooth (δ : ℝ) : ContDiff ℝ ∞ (slopeCutoff δ) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const δ))

/-- The cutoff takes values in `[0, 1]`. -/
theorem slopeCutoff_mem (δ t : ℝ) : slopeCutoff δ t ∈ Icc (0 : ℝ) 1 := by
  have hlo := Real.smoothTransition.nonneg ((t - δ) / δ)
  have hhi := Real.smoothTransition.le_one ((t - δ) / δ)
  constructor <;> dsimp [slopeCutoff] <;> linarith

/-- The cutoff is one up to `δ`. -/
theorem slopeCutoff_one {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) : slopeCutoff δ t = 1 := by
  rw [slopeCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le), sub_zero]

/-- The cutoff vanishes from `2δ` on. -/
theorem slopeCutoff_zero {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t) : slopeCutoff δ t = 0 := by
  rw [slopeCutoff, Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ hδ).2 (by linarith)), sub_self]

/-- The natural slope multiplied by the cutoff. -/
@[expose] def dampedSlope (δ : ℝ) (G : Field) : Field :=
  fun p ↦ slopeCutoff δ p.1 * radialPartial G p

/-- The continuation: the axis value plus the radial integral of the damped natural slope. -/
@[expose] def continuation (δ : ℝ) (G : Field) : Field :=
  fun p ↦ G (0, p.2) + primitive (dampedSlope δ G) p

/-- The damped slope is smooth on the full strip. -/
private theorem dampedSlope_smooth {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδT : 2 * δ < T)
    {J : Set ℝ} (hJ : IsOpen J) {G : Field}
    (hG : ContDiffOn ℝ ∞ G (earlyStrip T hT J hJ).carrier) :
    ContDiffOn ℝ ∞ (dampedSlope δ G) (fullStrip J hJ).carrier := by
  intro p hp
  by_cases ht : p.1 < T
  · have hs := (radialPartial_smooth (earlyStrip T hT J hJ) hG).contDiffAt
      ((earlyStrip T hT J hJ).isOpen.mem_nhds ⟨ht, hp.2⟩)
    exact (((slopeCutoff_smooth δ).contDiffAt.comp p contDiffAt_fst).mul hs).contDiffWithinAt
  · have hfar : 2 * δ < p.1 := hδT.trans_le (le_of_not_gt ht)
    have heq : dampedSlope δ G =ᶠ[𝓝 p] fun _ ↦ 0 := by
      filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hfar)] with q hq
      simp only [dampedSlope, slopeCutoff_zero hδ hq.le, zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt

/-- The continuation is smooth on the full strip. -/
theorem continuation_smooth {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδT : 2 * δ < T)
    {J : Set ℝ} (hJ : IsOpen J) {G : Field}
    (hG : ContDiffOn ℝ ∞ G (earlyStrip T hT J hJ).carrier) :
    ContDiffOn ℝ ∞ (continuation δ G) (fullStrip J hJ).carrier :=
  (hG.comp (contDiffOn_const.prodMk contDiffOn_snd) fun _ hp ↦ ⟨hT, And.right hp⟩).add
    (primitive_smooth (fullStrip J hJ) (dampedSlope_smooth hT hδ hδT hJ hG))

/-- The radial derivative of the continuation is the damped slope. -/
theorem continuation_hasDerivAt {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδT : 2 * δ < T)
    {J : Set ℝ} (hJ : IsOpen J) {G : Field}
    (hG : ContDiffOn ℝ ∞ G (earlyStrip T hT J hJ).carrier)
    {p : Point} (hp : p.2 ∈ J) :
    HasDerivAt (fun t ↦ continuation δ G (t, p.2))
      (slopeCutoff δ p.1 * radialPartial G p) p.1 := by
  have hd := (hasDerivAt_const p.1 (G (0, p.2))).fun_add
    (primitive_hasDerivAt (fullStrip J hJ) (dampedSlope_smooth hT hδ hδT hJ hG) ⟨mem_univ _, hp⟩)
  simp only [zero_add] at hd
  exact hd

/-- Up to `δ` the continuation is the natural field. -/
theorem continuation_eq_natural {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδT : 2 * δ < T)
    {J : Set ℝ} (hJ : IsOpen J) {G : Field}
    (hG : ContDiffOn ℝ ∞ G (earlyStrip T hT J hJ).carrier)
    {p : Point} (hp : p.2 ∈ J) (ht : p.1 ≤ δ) : continuation δ G p = G p := by
  have hd : ∀ t ∈ uIcc 0 p.1,
      HasDerivAt (fun t ↦ G (t, p.2)) (dampedSlope δ G (t, p.2)) t := by
    intro t ht'
    have htδ : t ≤ δ := (mem_uIcc.mp ht').elim
      (fun h ↦ h.2.trans ht) (fun h ↦ h.2.trans hδ.le)
    have htT : t < T := htδ.trans_lt (by linarith)
    simpa only [dampedSlope, slopeCutoff_one hδ htδ, one_mul] using
      radialPartial_hasDerivAt (earlyStrip T hT J hJ) hG (p := (t, p.2)) ⟨htT, hp⟩
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (radial_slice_intervalIntegrable (fullStrip J hJ)
      (dampedSlope_smooth hT hδ hδT hJ hG) (p := p) ⟨mem_univ _, hp⟩)
  change G (0, p.2) + _ = _
  rw [show primitive (dampedSlope δ G) p = G p - G (0, p.2) from hi]
  ring

section CompactSmoothIntegral

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    {s : Set H} {F : H → ℝ → ℝ}

/-- A parameter integral over `[0, 1]` of a smooth integrand is smooth. -/
private theorem compact_integral_smooth (hs : IsOpen s)
    (hF : ∀ p ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun z : H × ℝ ↦ F z.1 z.2) (p, t)) :
    ContDiffOn ℝ ∞ (fun p ↦ ∫ t in (0 : ℝ)..1, F p t) s := by
  apply SmoothParameterIntegral.contDiffOn_intervalIntegral_of_continuous_jet hs zero_le_one
  · intro t ht p hp
    exact ((hF p hp t ht).comp p (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  · intro k
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    have hflip : ContDiffAt ℝ ∞ (Function.uncurry (fun t p ↦ F p t)) (t, p) :=
      (hF p hp t ht).comp (t, p) (contDiffAt_snd.prodMk contDiffAt_fst)
    have hd := ParametricFlatFactor.contDiffAt_partial_iteratedFDeriv (fun t p ↦ F p t) k t p hflip
    exact ((hd.comp (p, t) (contDiffAt_snd.prodMk contDiffAt_fst)).continuousAt).continuousWithinAt

end CompactSmoothIntegral

/-- Points `((δ, u), η)` of the master family. -/
abbrev MasterPoint := (ℝ × ℝ) × ℝ

/-- The open set `|δu| < T`, `η ∈ J` of the master family. -/
def masterDomain (T : ℝ) (J : Set ℝ) : Set MasterPoint :=
  {p | |p.1.1 * p.1.2| < T ∧ p.2 ∈ J}

/-- The master domain is open. -/
private theorem masterDomain_open (T : ℝ) {J : Set ℝ} (hJ : IsOpen J) : IsOpen (masterDomain T J) :=
  (isOpen_lt ((continuous_fst.fst.mul continuous_fst.snd).abs) continuous_const).inter
    (hJ.preimage continuous_snd)

/-- The rescaled transition on a fixed parameter interval, smooth even at `δ = 0`. -/
def master (G : Field) (p : MasterPoint) : ℝ :=
  G (0, p.2) + p.1.1 * p.1.2 *
    ∫ v in (0 : ℝ)..1, slopeCutoff 1 (p.1.2 * v) * radialPartial G (p.1.1 * (p.1.2 * v), p.2)

/-- The continuation at `δu` is the master family at `(δ, u)`. -/
private theorem continuation_rescaled (G : Field) {δ : ℝ} (hδ : δ ≠ 0) (u η : ℝ) :
    continuation δ G (δ * u, η) = master G ((δ, u), η) := by
  unfold continuation master
  rw [primitive_eq_mul_average]
  apply congrArg (fun x : ℝ ↦ G (0, η) + δ * u * x)
  apply intervalIntegral.integral_congr
  intro v _
  change slopeCutoff δ (v * (δ * u)) * radialPartial G (v * (δ * u), η) = _
  simp only [show v * (δ * u) = δ * (u * v) by ring, slopeCutoff]
  congr 3
  field_simp

/-- The rescaled time `min (t/δ) 2`, which saturates at two so that the master family covers
the whole hold. -/
def holdTime (δ t : ℝ) : ℝ := min (t / δ) 2

/-- The `k`-th parameter derivative of a master family. -/
def parameterJet (k : ℕ) (F : MasterPoint → ℝ) (p : MasterPoint) : ℝ :=
  iteratedDeriv k (fun η ↦ F (p.1, η)) p.2

/-- Every fixed parameter jet of a smooth master family tends to that of its `δ = 0` value,
uniformly for `u ∈ [0, 2]` and `η` in a compact set. -/
private theorem master_parameter_jet_close {T : ℝ} (hT : 0 < T) {J : Set ℝ} (hJ : IsOpen J)
    {F : MasterPoint → ℝ} (hF : ContDiffOn ℝ ∞ F (masterDomain T J))
    (base : ℝ → ℝ) (hzero : ∀ u η, F ((0, u), η) = base η)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, |δ| < δ₀ → ∀ u ∈ Icc (0 : ℝ) 2, ∀ η ∈ K,
      |parameterJet k F ((δ, u), η) - iteratedDeriv k base η| < ε := by
  let a : ℝ := T / 4
  have ha : 0 < a := by dsimp [a]; positivity
  let C : Set MasterPoint := (Icc (-a) a ×ˢ Icc (0 : ℝ) 2) ×ˢ K
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).prod hK
  have hCD : C ⊆ masterDomain T J := by
    rintro ⟨⟨δ, u⟩, η⟩ ⟨⟨hδ, hu⟩, hη⟩
    refine ⟨?_, hKJ hη⟩
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_mul (abs_le.mpr hδ) hu.2 hu.1 ha.le).trans_lt (by dsimp [a]; linarith)
  have hc : ContinuousOn (parameterJet k F) C := fun p hp ↦
    have hd := ParametricFlatFactor.contDiffAt_partial_iteratedFDeriv (fun a η ↦ F (a, η)) k p.1
      p.2 (hF.contDiffAt ((masterDomain_open T hJ).mem_nhds (hCD hp)))
    ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.continuous.continuousAt.comp
      hd.continuousAt).continuousWithinAt
  obtain ⟨r, hr, hdist⟩ := (Metric.uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous hc)) ε hε
  refine ⟨min a r, lt_min ha hr, ?_⟩
  intro δ hδ u hu η hη
  have hδa : |δ| < a := hδ.trans_le (min_le_left _ _)
  have hδr : |δ| < r := hδ.trans_le (min_le_right _ _)
  have hx : ((δ, u), η) ∈ C := ⟨⟨abs_le.mp hδa.le, hu⟩, hη⟩
  have hy : ((0, u), η) ∈ C := ⟨⟨⟨neg_nonpos.mpr ha.le, ha.le⟩, hu⟩, hη⟩
  have hdxy : dist (((δ, u), η) : MasterPoint) ((0, u), η) < r := by cas
  simpa only [Real.dist_eq, parameterJet, hzero] using hdist _ hx _ hy hdxy

/-- Fixed parameter jets of `Φ` applied to the continuation and its endpoint value tend to
their endpoint values as `δ → 0`, uniformly for `t ≥ 0` and `η` in a compact set. Taking `Φ`
to be `x`, `exp x`, `x - b` or `exp (x - b)` gives the field, log-field and relative-field
jets. -/
private theorem continuation_parameter_jet_close {T : ℝ} (hT : 0 < T) {J : Set ℝ} (hJ : IsOpen J)
    {G : Field} (hG : ContDiffOn ℝ ∞ G (earlyStrip T hT J hJ).carrier)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ t, 0 ≤ t → ∀ η ∈ K,
      |iteratedDeriv k (fun y ↦ Φ (continuation δ G (t, y), G (0, y))) η -
        iteratedDeriv k (fun y ↦ Φ (G (0, y), G (0, y))) η| < ε := by
  have hm : ContDiffOn ℝ ∞ (master G) (masterDomain T J) := by
    apply (hG.comp (contDiffOn_const.prodMk contDiffOn_snd) fun _ hp ↦ ⟨hT, And.right hp⟩).add
    · apply ContDiffOn.mul (contDiffOn_fst.fst.mul contDiffOn_fst.snd)
      apply compact_integral_smooth (masterDomain_open T hJ)
      intro p hp v hv
      have hbound : |p.1.1 * (p.1.2 * v)| ≤ |p.1.1 * p.1.2| := by
        rw [← mul_assoc, abs_mul, abs_of_nonneg hv.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hv.2
      have hpv : (p.1.1 * (p.1.2 * v), p.2) ∈ (earlyStrip T hT J hJ).carrier :=
        ⟨(le_abs_self _).trans_lt (hbound.trans_lt hp.1), hp.2⟩
      have hd := (radialPartial_smooth (earlyStrip T hT J hJ) hG).contDiffAt
        ((earlyStrip T hT J hJ).isOpen.mem_nhds hpv)
      exact ((slopeCutoff_smooth 1).contDiffAt.comp (p, v)
        (contDiffAt_fst.fst.snd.mul contDiffAt_snd)).mul
          (hd.comp (p, v) ((contDiffAt_fst.fst.fst.mul
            (contDiffAt_fst.fst.snd.mul contDiffAt_snd)).prodMk contDiffAt_fst.snd))
  obtain ⟨r, hr, hc⟩ := master_parameter_jet_close hT hJ
    (F := fun p ↦ Φ (master G p, G (0, p.2))) (hΦ.comp_contDiffOn (hm.prodMk
      (hG.comp (contDiffOn_const.prodMk contDiffOn_snd) fun _ hp ↦ ⟨hT, hp.2⟩)))
    (fun y ↦ Φ (G (0, y), G (0, y))) (fun u η ↦ by simp [master]) hK hKJ k hε
  refine ⟨min r (T / 4), lt_min hr (by positivity), ?_⟩
  intro δ hδ hδ₀ t ht η hη
  have hδT : 2 * δ < T := by have := hδ₀.trans_le (min_le_right _ _); linarith
  have hδr : |δ| < r := by rw [abs_of_pos hδ]; exact hδ₀.trans_le (min_le_left _ _)
  have heq : (fun y ↦ Φ (continuation δ G (t, y), G (0, y))) =ᶠ[𝓝 η]
      (fun y ↦ Φ (master G ((δ, holdTime δ t), y), G (0, y))) := by
    filter_upwards [hJ.mem_nhds (hKJ hη)] with y hy
    refine congrArg (fun x ↦ Φ (x, G (0, y))) ?_
    by_cases hsmall : t ≤ 2 * δ
    · rw [holdTime, min_eq_left ((div_le_iff₀ hδ).2 (by nlinarith)),
        ← continuation_rescaled G hδ.ne', mul_div_cancel₀ _ hδ.ne']
    have hbig : 2 * δ ≤ t := (lt_of_not_ge hsmall).le
    have hd : ∀ s ∈ uIcc (2 * δ) t, HasDerivAt (fun s ↦ continuation δ G (s, y)) 0 s :=
      fun s hs ↦ by
        simpa only [slopeCutoff_zero hδ (show s ∈ Icc (2 * δ) t by
          simpa only [uIcc_of_le hbig] using hs).1, zero_mul] using
          continuation_hasDerivAt hT hδ hδT hJ hG (p := (s, y)) hy
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume (2 * δ) t)
    simp only [intervalIntegral.integral_zero] at hi
    rw [holdTime, min_eq_right ((le_div_iff₀ hδ).2 (by nlinarith)),
      ← continuation_rescaled G hδ.ne', mul_comm δ 2]
    linarith
  rw [heq.iteratedDeriv_eq k]
  exact hc δ hδr (holdTime δ t) ⟨le_min (div_nonneg ht hδ.le) zero_le_two, min_le_right _ _⟩ η hη

/-- The open parameter interval of the axis coefficient window. -/
@[expose] def parameterInterval : Set ℝ :=
  Ioo NaturalAxisCoefficients.window.left NaturalAxisCoefficients.window.right

/-- The parameter interval is open. -/
theorem parameterInterval_open : IsOpen parameterInterval := isOpen_Ioo

/-- The ramp limit `log(41/40)`: transitions with `2δ` below it keep `4e^{2δ} < 4.1`, as the choice
`4e^{2t̄} < 4.1` of Appendix B.5. -/
@[expose] def rampLimit : ℝ := Real.log (41 / 40 : ℝ)

/-- The ramp limit is positive. -/
theorem rampLimit_pos : 0 < rampLimit := Real.log_pos (by norm_num)

/-- The input to the reference continuation: a natural amplitude and axial field, smooth on the
natural domain, with the amplitude positive for `0 ≤ Λ X ≤ 4.1`. -/
structure Input where
  /-- The scale `Λ`. -/
  scale : ℝ
  /-- The scale is positive. -/
  scale_pos : 0 < scale
  /-- The natural amplitude. -/
  f : Field
  /-- The natural axial field. -/
  U : Field
  /-- The natural amplitude is smooth on the natural domain. -/
  f_smooth : ContDiffOn ℝ ∞ f (NaturalProfile.domain scale)
  /-- The natural axial field is smooth on the natural domain. -/
  U_smooth : ContDiffOn ℝ ∞ U (NaturalProfile.domain scale)
  /-- The natural amplitude is positive for `0 ≤ Λ X ≤ 4.1`. -/
  positive : ∀ p ∈ NaturalProfile.domain scale, 0 ≤ scale * p.1 →
    scale * p.1 ≤ 41 / 10 → 0 < f p

/-- The input built from a natural profile family. -/
@[expose] def Input.ofNatural {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
    (hΛ : 0 < Λ) (F : NaturalProfile.ProfileFamily d Λ C) : Input where
  scale := Λ
  scale_pos := hΛ
  f := F.f
  U := F.U
  f_smooth := F.natural.f_smooth
  U_smooth := F.natural.U_smooth
  positive := F.positive

namespace Input

variable (N : Input)

/-- The entrance endpoint `X₀ = 4/Λ`. -/
@[expose] def endpoint : ℝ := 4 / N.scale

/-- The entrance endpoint is positive. -/
theorem endpoint_pos : 0 < N.endpoint := div_pos (by norm_num) N.scale_pos

/-- `Λ X₀ = 4`. -/
theorem scale_endpoint : N.scale * N.endpoint = 4 := by
  dsimp [endpoint]
  field_simp [N.scale_pos.ne']

/-- The point with logarithmic radius `t`, radius `X₀ e^t`. -/
@[expose] def fromLog (p : Point) : Point := (N.endpoint * Real.exp p.1, p.2)
/-- The logarithmic radius `log(X/X₀)`. -/
@[expose] def logTime (X : ℝ) : ℝ := Real.log (X / N.endpoint)
/-- The logarithm of the natural amplitude in the logarithmic radius. -/
@[expose] def logF : Field := fun p ↦ Real.log (N.f (N.fromLog p))
/-- The natural axial field in the logarithmic radius. -/
@[expose] def logU : Field := fun p ↦ N.U (N.fromLog p)

/-- The map from the logarithmic radius is smooth. -/
private theorem fromLog_smooth : ContDiff ℝ ∞ N.fromLog :=
  (contDiff_const.mul contDiff_fst.exp).prodMk contDiff_snd

/-- `Λ X₀ e^t = 4e^t`. -/
theorem fromLog_scaled (p : Point) : N.scale * (N.fromLog p).1 = 4 * Real.exp p.1 := by
  dsimp [fromLog]
  rw [← mul_assoc, N.scale_endpoint]

/-- Early logarithmic radii map into the natural domain. -/
theorem fromLog_mem {p : Point}
    (hp : p ∈ (earlyStrip rampLimit rampLimit_pos parameterInterval
      parameterInterval_open).carrier) :
    N.fromLog p ∈ NaturalProfile.domain N.scale := by
  change (-20 < N.scale * (N.fromLog p).1 ∧ N.scale * (N.fromLog p).1 < 20) ∧ p.2 ∈
    parameterInterval
  rw [N.fromLog_scaled]
  have hupper : Real.exp p.1 < 41 / 40 := by
    simpa only [rampLimit, Real.exp_log (by norm_num : (0 : ℝ) < 41 / 40)] using
      Real.exp_lt_exp.mpr hp.1
  refine ⟨⟨?_, ?_⟩, hp.2⟩ <;> nlinarith [Real.exp_pos p.1]

/-- The natural amplitude is positive at early logarithmic radii. -/
theorem fromLog_f_pos {p : Point}
    (hp : p ∈ (earlyStrip rampLimit rampLimit_pos parameterInterval
      parameterInterval_open).carrier) :
    0 < N.f (N.fromLog p) := by
  apply N.positive _ (N.fromLog_mem hp)
  · rw [N.fromLog_scaled]; positivity
  · rw [N.fromLog_scaled]
    have hupper : Real.exp p.1 < 41 / 40 := by
      simpa only [rampLimit, Real.exp_log (by norm_num : (0 : ℝ) < 41 / 40)] using
        Real.exp_lt_exp.mpr hp.1
    linarith

/-- The logarithmic amplitude is smooth on the early strip. -/
theorem logF_smooth : ContDiffOn ℝ ∞ N.logF
    (earlyStrip rampLimit rampLimit_pos parameterInterval parameterInterval_open).carrier := by
  intro p hp
  exact (((N.f_smooth.contDiffAt ((NaturalProfile.domain_isOpen N.scale).mem_nhds
    (N.fromLog_mem hp))).comp p N.fromLog_smooth.contDiffAt).log
      (N.fromLog_f_pos hp).ne').contDiffWithinAt

/-- The logarithmic axial field is smooth on the early strip. -/
theorem logU_smooth : ContDiffOn ℝ ∞ N.logU
    (earlyStrip rampLimit rampLimit_pos parameterInterval parameterInterval_open).carrier :=
  N.U_smooth.comp N.fromLog_smooth.contDiffOn (fun _ hp ↦ N.fromLog_mem hp)

/-- `fromLog` inverts `logTime`. -/
theorem fromLog_logTime {X η : ℝ} (hX : 0 < X) :
    N.fromLog (N.logTime X, η) = (X, η) := by
  ext
  · dsimp [fromLog, logTime]
    rw [Real.exp_log (div_pos hX N.endpoint_pos)]
    field_simp [N.endpoint_pos.ne']
  · rfl

/-- `logTime` inverts `fromLog`. -/
theorem logTime_fromLog (t : ℝ) : N.logTime (N.endpoint * Real.exp t) = t := by
  dsimp [logTime]
  rw [mul_div_cancel_left₀ _ N.endpoint_pos.ne', Real.log_exp]

/-- `log(X/X₀) ≤ t` exactly when `X ≤ X₀ e^t`. -/
theorem logTime_le_iff {X t : ℝ} (hX : 0 < X) :
    N.logTime X ≤ t ↔ X ≤ N.endpoint * Real.exp t := by
  rw [logTime, Real.log_le_iff_le_exp (div_pos hX N.endpoint_pos), div_le_iff₀ N.endpoint_pos,
    mul_comm]

/-- `t ≤ log(X/X₀)` exactly when `X₀ e^t ≤ X`. -/
theorem le_logTime_iff {X t : ℝ} (hX : 0 < X) :
    t ≤ N.logTime X ↔ N.endpoint * Real.exp t ≤ X := by
  rw [logTime, Real.le_log_iff_exp_le (div_pos hX N.endpoint_pos), le_div_iff₀ N.endpoint_pos,
    mul_comm]

/-- The radial domain of the extended profiles has no upper radial endpoint. -/
@[expose] def radialDomain : RadialDomain where
  carrier := {p | -20 < N.scale * p.1 ∧ p.2 ∈ parameterInterval}
  isOpen := (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
    (parameterInterval_open.preimage continuous_snd)
  scale_mem := by
    intro p hp t ht
    refine ⟨?_, hp.2⟩
    rw [show N.scale * (t * p.1) = t * (N.scale * p.1) by ring]
    rcases le_total (N.scale * p.1) 0 with hs | hs
    · have hb := mul_le_mul_of_nonpos_right ht.2 hs
      exact hp.1.trans_le (by simpa only [one_mul] using hb)
    · exact lt_of_lt_of_le (by norm_num) (mul_nonneg ht.1 hs)

/-- Points before the endpoint lie in the natural domain. -/
private theorem natural_mem_of_le_endpoint {p : Point} (hp : p ∈ N.radialDomain.carrier)
    (hX : p.1 ≤ N.endpoint) : p ∈ NaturalProfile.domain N.scale := by
  change (-20 < N.scale * p.1 ∧ N.scale * p.1 < 20) ∧ p.2 ∈ parameterInterval
  refine ⟨⟨hp.1, ?_⟩, hp.2⟩
  have hb := mul_le_mul_of_nonneg_left hX N.scale_pos.le
  rw [N.scale_endpoint] at hb
  linarith

/-- The reference amplitude: natural before `X₀`, then the exponential of the continuation. -/
@[expose] def refF (δ : ℝ) : Field := fun p ↦ if p.1 ≤ N.endpoint then N.f p else
  Real.exp (continuation δ N.logF (N.logTime p.1, p.2))

/-- The reference axial field: natural before `X₀`, then the continuation. -/
@[expose] def refU (δ : ℝ) : Field := fun p ↦ if p.1 ≤ N.endpoint then N.U p else
  continuation δ N.logU (N.logTime p.1, p.2)

/-- Before `X₀` the reference amplitude is natural. -/
theorem refF_eq_natural_initial (δ : ℝ) {p : Point} (hp : p.1 ≤ N.endpoint) :
    N.refF δ p = N.f p := ite_eq_left hp

/-- Before `X₀` the reference axial field is natural. -/
theorem refU_eq_natural_initial (δ : ℝ) {p : Point} (hp : p.1 ≤ N.endpoint) :
    N.refU δ p = N.U p := ite_eq_left hp

/-- The reference amplitude is positive. -/
theorem refF_pos (δ : ℝ) {p : Point} (hp : p ∈ N.radialDomain.carrier) (hX : 0 ≤ p.1) :
    0 < N.refF δ p := by
  by_cases hx : p.1 ≤ N.endpoint
  · rw [N.refF_eq_natural_initial δ hx]
    apply N.positive _ (N.natural_mem_of_le_endpoint hp hx) (mul_nonneg N.scale_pos.le hX)
    have hb := mul_le_mul_of_nonneg_left hx N.scale_pos.le
    rw [N.scale_endpoint] at hb
    linarith
  · rw [refF, ite_eq_right hx]
    exact Real.exp_pos _

/-- Up to `X₀ e^δ` the reference amplitude is natural. -/
theorem refF_eq_natural {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    {p : Point} (hη : p.2 ∈ parameterInterval) (hX : p.1 ≤ N.endpoint * Real.exp δ) :
    N.refF δ p = N.f p := by
  by_cases hx : p.1 ≤ N.endpoint
  · exact N.refF_eq_natural_initial δ hx
  · have hxpos : 0 < p.1 := N.endpoint_pos.trans (lt_of_not_ge hx)
    have ht := (N.logTime_le_iff hxpos).2 hX
    have htT : N.logTime p.1 < rampLimit := ht.trans_lt (by linarith)
    rw [refF, ite_eq_right hx, continuation_eq_natural rampLimit_pos hδ hδT
      parameterInterval_open N.logF_smooth (p := (N.logTime p.1, p.2)) hη ht]
    change Real.exp (Real.log (N.f (N.fromLog (N.logTime p.1, p.2)))) = _
    rw [Real.exp_log (N.fromLog_f_pos (p := (N.logTime p.1, p.2)) ⟨htT, hη⟩),
      N.fromLog_logTime hxpos]

/-- Up to `X₀ e^δ` the reference axial field is natural. -/
theorem refU_eq_natural {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    {p : Point} (hη : p.2 ∈ parameterInterval) (hX : p.1 ≤ N.endpoint * Real.exp δ) :
    N.refU δ p = N.U p := by
  by_cases hx : p.1 ≤ N.endpoint
  · exact N.refU_eq_natural_initial δ hx
  · have hxpos : 0 < p.1 := N.endpoint_pos.trans (lt_of_not_ge hx)
    rw [refU, ite_eq_right hx, continuation_eq_natural rampLimit_pos hδ hδT
      parameterInterval_open N.logU_smooth (p := (N.logTime p.1, p.2)) hη
        ((N.logTime_le_iff hxpos).2 hX)]
    change N.U (N.fromLog (N.logTime p.1, p.2)) = _
    rw [N.fromLog_logTime hxpos]

/-- For `X > 0` the reference amplitude is the exponential of the continuation. -/
theorem refF_eq_logtime {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    {p : Point} (hη : p.2 ∈ parameterInterval) (hX : 0 < p.1) :
    N.refF δ p = Real.exp (continuation δ N.logF (N.logTime p.1, p.2)) := by
  by_cases hx : p.1 ≤ N.endpoint
  · have ht : N.logTime p.1 ≤ 0 := (N.logTime_le_iff hX).2
      (by simpa only [Real.exp_zero, mul_one] using hx)
    have htδ := ht.trans hδ.le
    rw [refF, ite_eq_left hx, continuation_eq_natural rampLimit_pos hδ hδT
      parameterInterval_open N.logF_smooth (p := (N.logTime p.1, p.2)) hη htδ]
    have hpos := N.fromLog_f_pos (p := (N.logTime p.1, p.2)) ⟨ht.trans_lt rampLimit_pos, hη⟩
    dsimp [logF]
    rw [Real.exp_log hpos, N.fromLog_logTime hX]
  · exact ite_eq_right hx

/-- For `X > 0` the reference axial field is the continuation. -/
theorem refU_eq_logtime {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    {p : Point} (hη : p.2 ∈ parameterInterval) (hX : 0 < p.1) :
    N.refU δ p = continuation δ N.logU (N.logTime p.1, p.2) := by
  by_cases hx : p.1 ≤ N.endpoint
  · have ht : N.logTime p.1 ≤ 0 := (N.logTime_le_iff hX).2
      (by simpa only [Real.exp_zero, mul_one] using hx)
    rw [refU, ite_eq_left hx, continuation_eq_natural rampLimit_pos hδ hδT
      parameterInterval_open N.logU_smooth (p := (N.logTime p.1, p.2)) hη (ht.trans hδ.le)]
    change N.U p = N.U (N.fromLog (N.logTime p.1, p.2))
    rw [N.fromLog_logTime hX]
  · exact ite_eq_right hx

/-- The logarithmic radius is smooth for `X > 0`. -/
theorem logtime_smoothAt {p : Point} (hX : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun q : Point ↦ (N.logTime q.1, q.2)) p :=
  ((contDiffAt_fst.div_const N.endpoint).log (div_ne_zero hX.ne' N.endpoint_pos.ne')).prodMk
    contDiffAt_snd

/-- A field equal to a smooth natural field up to `X₀`, and to a smooth function of a field smooth
on the full strip in the logarithmic radius for `X > 0`, is smooth. -/
private theorem contDiffOn_of_pieces {R F C : Field} {Ψ : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (NaturalProfile.domain N.scale))
    (hC : ContDiffOn ℝ ∞ C (fullStrip parameterInterval parameterInterval_open).carrier)
    (hΨ : ContDiff ℝ ∞ Ψ) (hnat : ∀ q : Point, q.1 ≤ N.endpoint → R q = F q)
    (hlog : ∀ q : Point, 0 < q.1 → q.2 ∈ parameterInterval → R q = Ψ (C (N.logTime q.1, q.2))) :
    ContDiffOn ℝ ∞ R N.radialDomain.carrier := by
  intro p hp
  by_cases hX : 0 < p.1
  · have hs := (hC.contDiffAt ((fullStrip parameterInterval parameterInterval_open).isOpen.mem_nhds
      (x := (N.logTime p.1, p.2)) ⟨mem_univ _, hp.2⟩)).comp p (N.logtime_smoothAt hX)
    refine ((hΨ.contDiffAt.comp p hs).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hX),
      continuousAt_snd.eventually (parameterInterval_open.mem_nhds hp.2)] with q hqX hqη
    exact hlog q hqX hqη
  · have hbefore : p.1 < N.endpoint := (le_of_not_gt hX).trans_lt N.endpoint_pos
    refine ((hF.contDiffAt ((NaturalProfile.domain_isOpen N.scale).mem_nhds
      (N.natural_mem_of_le_endpoint hp hbefore.le))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hbefore)] with q hq
    exact hnat q hq.le

/-- The reference amplitude is smooth. -/
theorem refF_smooth {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit) :
    ContDiffOn ℝ ∞ (N.refF δ) N.radialDomain.carrier :=
  N.contDiffOn_of_pieces N.f_smooth
    (continuation_smooth rampLimit_pos hδ hδT parameterInterval_open N.logF_smooth)
    Real.contDiff_exp (fun _ ↦ N.refF_eq_natural_initial δ)
    (fun _ hX hη ↦ N.refF_eq_logtime hδ hδT hη hX)

/-- The reference axial field is smooth. -/
theorem refU_smooth {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit) :
    ContDiffOn ℝ ∞ (N.refU δ) N.radialDomain.carrier :=
  N.contDiffOn_of_pieces N.U_smooth
    (continuation_smooth rampLimit_pos hδ hδT parameterInterval_open N.logU_smooth)
    contDiff_id (fun _ ↦ N.refU_eq_natural_initial δ)
    (fun _ hX hη ↦ N.refU_eq_logtime hδ hδT hη hX)

/-- The reference histories: pressure, moments and lags recomputed from the reference fields. -/
@[expose] def histories {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (P0 : ℝ → ℝ) (hP0 : ContDiff ℝ ∞ P0) : ProfileHistories.Profiles N.radialDomain where
  f := N.refF δ
  U := N.refU δ
  f_smooth := N.refF_smooth hδ hδT
  U_smooth := N.refU_smooth hδ hδT
  pressure0 := P0
  pressure0_smooth := fun _ _ ↦ hP0.contDiffAt

/-- The derivative of `log(X/X₀)` is `1/X`. -/
theorem logTime_hasDerivAt {X : ℝ} (hX : 0 < X) : HasDerivAt N.logTime (1 / X) X := by
  have hd := ((hasDerivAt_id X).div_const N.endpoint).log
    (div_ne_zero hX.ne' N.endpoint_pos.ne')
  apply hd.congr_deriv
  simp only [id_eq]
  field_simp [N.endpoint_pos.ne', hX.ne']

/-- The radial derivative of the logarithm of the reference amplitude, from (B.22). -/
theorem log_refF_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    {p : Point} (hη : p.2 ∈ parameterInterval) (hX : 0 < p.1) :
    HasDerivAt (fun X ↦ Real.log (N.refF δ (X, p.2)))
      (slopeCutoff δ (N.logTime p.1) * radialPartial N.logF (N.logTime p.1, p.2) / p.1) p.1 := by
  refine (((continuation_hasDerivAt rampLimit_pos hδ hδT parameterInterval_open N.logF_smooth
    (p := (N.logTime p.1, p.2)) hη).comp p.1 (N.logTime_hasDerivAt hX)).congr_deriv
      (mul_one_div _ _)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hX] with X hXX
  rw [N.refF_eq_logtime hδ hδT (p := (X, p.2)) hη hXX, Real.log_exp, Function.comp_apply]

/-- The radial derivative of the reference axial field, from (B.22). -/
theorem refU_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    {p : Point} (hη : p.2 ∈ parameterInterval) (hX : 0 < p.1) :
    HasDerivAt (fun X ↦ N.refU δ (X, p.2))
      (slopeCutoff δ (N.logTime p.1) * radialPartial N.logU (N.logTime p.1, p.2) / p.1) p.1 := by
  refine (((continuation_hasDerivAt rampLimit_pos hδ hδT parameterInterval_open N.logU_smooth
    (p := (N.logTime p.1, p.2)) hη).comp p.1 (N.logTime_hasDerivAt hX)).congr_deriv
      (mul_one_div _ _)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hX] with X hXX
  exact N.refU_eq_logtime hδ hδT hη hXX

/-- The derivative of a natural field in the logarithmic radius is `X ∂_X`. -/
private theorem natural_logtime_deriv {F : Field}
    (hF : ContDiffOn ℝ ∞ F (NaturalProfile.domain N.scale))
    {p : Point} (hp : p ∈ (earlyStrip rampLimit rampLimit_pos parameterInterval
      parameterInterval_open).carrier) :
    HasDerivAt (fun t ↦ F (N.fromLog (t, p.2)))
      ((N.fromLog p).1 * radialPartial F (N.fromLog p)) p.1 := by
  have hf := (hF.contDiffAt ((NaturalProfile.domain_isOpen N.scale).mem_nhds
    (N.fromLog_mem hp))).differentiableAt (by simp)
  have hs := hf.hasFDerivAt.comp_hasDerivAt (N.fromLog p).1
    ((hasDerivAt_id (N.fromLog p).1).prodMk (hasDerivAt_const (N.fromLog p).1 p.2))
  have hd := hs.comp p.1 ((Real.hasDerivAt_exp p.1).const_mul N.endpoint)
  simpa only [fromLog, radialPartial, Function.comp_def, id_eq, mul_comm] using hd

/-- The logarithmic slope of the natural amplitude. -/
theorem radialPartial_logF {p : Point}
    (hp : p ∈ (earlyStrip rampLimit rampLimit_pos parameterInterval
      parameterInterval_open).carrier) :
    radialPartial N.logF p =
      (N.fromLog p).1 * radialPartial N.f (N.fromLog p) / N.f (N.fromLog p) :=
  (radialPartial_hasDerivAt (earlyStrip rampLimit rampLimit_pos parameterInterval
    parameterInterval_open)
    N.logF_smooth hp).unique ((N.natural_logtime_deriv N.f_smooth hp).log (N.fromLog_f_pos hp).ne')

/-- The logarithmic slope of the natural axial field. -/
theorem radialPartial_logU {p : Point}
    (hp : p ∈ (earlyStrip rampLimit rampLimit_pos parameterInterval
      parameterInterval_open).carrier) :
    radialPartial N.logU p = (N.fromLog p).1 * radialPartial N.U (N.fromLog p) :=
  (radialPartial_hasDerivAt (earlyStrip rampLimit rampLimit_pos parameterInterval
    parameterInterval_open)
    N.logU_smooth hp).unique (N.natural_logtime_deriv N.U_smooth hp)

/-- On the natural region the reference logarithmic slope is the natural one at the same `X`,
times the cutoff. -/
theorem same_radius_log_slope {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    {p : Point} (hη : p.2 ∈ parameterInterval) (hX : 0 < p.1) (ht : N.logTime p.1 < rampLimit) :
    p.1 * deriv (fun X ↦ Real.log (N.refF δ (X, p.2))) p.1 =
      slopeCutoff δ (N.logTime p.1) * (p.1 * radialPartial N.f p / N.f p) := by
  rw [(N.log_refF_hasDerivAt hδ hδT hη hX).deriv, N.radialPartial_logF (p := (N.logTime p.1, p.2))
    ⟨ht, hη⟩, N.fromLog_logTime hX, ← mul_div_assoc, mul_div_cancel_left₀ _ hX.ne']

/-- The reference axial slope is the natural one at the same `X`, times the cutoff. -/
theorem same_radius_U_slope {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    {p : Point} (hη : p.2 ∈ parameterInterval) (hX : 0 < p.1) (ht : N.logTime p.1 < rampLimit) :
    p.1 * deriv (fun X ↦ N.refU δ (X, p.2)) p.1 =
      slopeCutoff δ (N.logTime p.1) * (p.1 * radialPartial N.U p) := by
  rw [(N.refU_hasDerivAt hδ hδT hη hX).deriv,
    N.radialPartial_logU (p := (N.logTime p.1, p.2)) ⟨ht, hη⟩, N.fromLog_logTime hX]
  field_simp

/-- The natural amplitude is positive at the endpoint. -/
theorem endpoint_f_pos {η : ℝ} (hη : η ∈ parameterInterval) : 0 < N.f (N.endpoint, η) := by
  simpa only [fromLog, Real.exp_zero, mul_one] using N.fromLog_f_pos (p := (0, η))
    ⟨rampLimit_pos, hη⟩

/-- Parameter jets of smooth functions of the reference logarithm tend to their endpoint values as
`δ → 0`. -/
private theorem ref_log_transformed_jet_close {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ parameterInterval) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ X, N.endpoint ≤ X → ∀ η ∈ K,
      |iteratedDeriv k (fun y ↦ Φ (Real.log (N.refF δ (X, y)), Real.log (N.f (N.endpoint, y)))) η -
        iteratedDeriv k
          (fun y ↦ Φ (Real.log (N.f (N.endpoint, y)), Real.log (N.f (N.endpoint, y)))) η| <
            ε := by
  obtain ⟨r, hr, hc⟩ := continuation_parameter_jet_close rampLimit_pos parameterInterval_open
    N.logF_smooth hΦ hK hKJ k hε
  refine ⟨min r (rampLimit / 4), lt_min hr (div_pos rampLimit_pos (by norm_num)), ?_⟩
  intro δ hδ hδ₀ X hX η hη
  have hδT : 2 * δ < rampLimit := by have := hδ₀.trans_le (min_le_right _ _); linarith
  have hXpos := N.endpoint_pos.trans_le hX
  have ht : 0 ≤ N.logTime X :=
    (N.le_logTime_iff hXpos).2 (by simpa only [Real.exp_zero, mul_one] using hX)
  have heq : (fun y ↦ Φ (Real.log (N.refF δ (X, y)), Real.log (N.f (N.endpoint, y)))) =ᶠ[𝓝 η]
      (fun y ↦ Φ (continuation δ N.logF (N.logTime X, y), N.logF (0, y))) := by
    filter_upwards [parameterInterval_open.mem_nhds (hKJ hη)] with y hy
    rw [N.refF_eq_logtime hδ hδT hy hXpos, Real.log_exp]
    simp only [logF, fromLog, Real.exp_zero, mul_one]
  rw [heq.iteratedDeriv_eq k]
  simpa only [logF, fromLog, Real.exp_zero, mul_one] using
    hc δ hδ (hδ₀.trans_le (min_le_left _ _)) (N.logTime X) ht η hη

/-- Parameter jets of the reference logarithm minus its endpoint value tend to zero. -/
theorem ref_log_error_jet_close {K : Set ℝ} (hK : IsCompact K)
    (hKJ : K ⊆ parameterInterval) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ X, N.endpoint ≤ X → ∀ η ∈ K,
      |iteratedDeriv k
        (fun y ↦ Real.log (N.refF δ (X, y)) - Real.log (N.f (N.endpoint, y))) η| < ε := by
  obtain ⟨r, hr, hc⟩ := N.ref_log_transformed_jet_close
    (contDiff_fst.sub contDiff_snd) hK hKJ k hε
  exact ⟨r, hr, fun δ hδ hδr X hX η hη ↦ by
    simpa only [sub_self, iteratedDeriv_fun_const_zero, sub_zero] using hc δ hδ hδr X hX η hη⟩


/-- Parameter jets of the reference axial field minus its endpoint value tend to zero. -/
theorem ref_U_error_jet_close {K : Set ℝ} (hK : IsCompact K)
    (hKJ : K ⊆ parameterInterval) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ X, N.endpoint ≤ X → ∀ η ∈ K,
      |iteratedDeriv k (fun y ↦ N.refU δ (X, y) - N.U (N.endpoint, y)) η| < ε := by
  obtain ⟨r, hr, hc⟩ := continuation_parameter_jet_close rampLimit_pos parameterInterval_open
    N.logU_smooth (contDiff_fst.sub contDiff_snd) hK hKJ k hε
  refine ⟨min r (rampLimit / 4), lt_min hr (div_pos rampLimit_pos (by norm_num)), ?_⟩
  intro δ hδ hδ₀ X hX η hη
  have hδT : 2 * δ < rampLimit := by have := hδ₀.trans_le (min_le_right _ _); linarith
  have hXpos := N.endpoint_pos.trans_le hX
  have ht : 0 ≤ N.logTime X :=
    (N.le_logTime_iff hXpos).2 (by simpa only [Real.exp_zero, mul_one] using hX)
  have heq : (fun y ↦ N.refU δ (X, y) - N.U (N.endpoint, y)) =ᶠ[𝓝 η]
      (fun y ↦ continuation δ N.logU (N.logTime X, y) - N.logU (0, y)) := by
    filter_upwards [parameterInterval_open.mem_nhds (hKJ hη)] with y hy
    rw [N.refU_eq_logtime hδ hδT hy hXpos]
    simp only [logU, fromLog, Real.exp_zero, mul_one]
  rw [heq.iteratedDeriv_eq k]
  simpa only [sub_self, iteratedDeriv_fun_const_zero, sub_zero] using
    hc δ hδ (hδ₀.trans_le (min_le_left _ _)) (N.logTime X) ht η hη

/-- Parameter jets of the reference amplitude relative to its endpoint value tend to those of
one. -/
theorem ref_relative_error_jet_close {K : Set ℝ} (hK : IsCompact K)
    (hKJ : K ⊆ parameterInterval) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ X, N.endpoint ≤ X → ∀ η ∈ K,
      |iteratedDeriv k (fun y ↦ N.refF δ (X, y) / N.f (N.endpoint, y) - 1) η| < ε := by
  obtain ⟨r, hr, hc⟩ := N.ref_log_transformed_jet_close
    (Φ := fun p ↦ Real.exp (p.1 - p.2) - 1)
    ((contDiff_fst.sub contDiff_snd).exp.sub contDiff_const) hK hKJ k hε
  refine ⟨r, hr, fun δ hδ hδr X hX η hη ↦ ?_⟩
  have hXpos := N.endpoint_pos.trans_le hX
  have heq : (fun y ↦ N.refF δ (X, y) / N.f (N.endpoint, y) - 1) =ᶠ[𝓝 η]
      (fun y ↦ Real.exp (Real.log (N.refF δ (X, y)) - Real.log (N.f (N.endpoint, y))) - 1) := by
    filter_upwards [parameterInterval_open.mem_nhds (hKJ hη)] with y hy
    have hp : (X, y) ∈ N.radialDomain.carrier :=
      ⟨lt_trans (by norm_num) (mul_pos N.scale_pos hXpos), hy⟩
    rw [Real.exp_sub, Real.exp_log (N.refF_pos δ hp hXpos.le), Real.exp_log (N.endpoint_f_pos hy)]
  rw [heq.iteratedDeriv_eq k]
  simpa only [sub_self, Real.exp_zero, iteratedDeriv_fun_const_zero, sub_zero] using
    hc δ hδ hδr X hX η hη

/-- Parameter jets of the reference amplitude minus its endpoint value tend to zero. -/
theorem ref_field_error_jet_close {K : Set ℝ} (hK : IsCompact K)
    (hKJ : K ⊆ parameterInterval) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ X, N.endpoint ≤ X → ∀ η ∈ K,
      |iteratedDeriv k (fun y ↦ N.refF δ (X, y) - N.f (N.endpoint, y)) η| < ε := by
  obtain ⟨r, hr, hc⟩ := N.ref_log_transformed_jet_close
    (contDiff_fst.exp.sub contDiff_snd.exp) hK hKJ k hε
  refine ⟨r, hr, fun δ hδ hδr X hX η hη ↦ ?_⟩
  have hXpos := N.endpoint_pos.trans_le hX
  have heq : (fun y ↦ N.refF δ (X, y) - N.f (N.endpoint, y)) =ᶠ[𝓝 η]
      (fun y ↦ Real.exp (Real.log (N.refF δ (X, y))) - Real.exp
        (Real.log (N.f (N.endpoint, y)))) := by
    filter_upwards [parameterInterval_open.mem_nhds (hKJ hη)] with y hy
    have hp : (X, y) ∈ N.radialDomain.carrier :=
      ⟨lt_trans (by norm_num) (mul_pos N.scale_pos hXpos), hy⟩
    rw [Real.exp_log (N.refF_pos δ hp hXpos.le), Real.exp_log (N.endpoint_f_pos hy)]
  rw [heq.iteratedDeriv_eq k]
  simpa only [sub_self, iteratedDeriv_fun_const_zero, sub_zero] using hc δ hδ hδr X hX η hη

/-- The radius `X_b = 100` of Lemma B.4. -/
@[expose] def Xbig : ℝ := 100
/-- For `Λ ≥ 1` the reference freezes before `X_b`. -/
theorem freeze_before_Xbig (hscale : 1 ≤ N.scale) {δ : ℝ} (hδT : 2 * δ < rampLimit) :
    N.endpoint * Real.exp (2 * δ) < Xbig := by
  have he : Real.exp (2 * δ) < 41 / 40 := by
    simpa only [rampLimit, Real.exp_log (by norm_num : (0 : ℝ) < 41 / 40)] using
      Real.exp_lt_exp.mpr hδT
  have hb : N.endpoint ≤ 4 := div_le_self (by norm_num) hscale
  have hm := mul_le_mul_of_nonneg_right hb (Real.exp_pos (2 * δ)).le
  dsimp [Xbig]
  linarith

end Input

end NavierStokes.ReferencePath

end
