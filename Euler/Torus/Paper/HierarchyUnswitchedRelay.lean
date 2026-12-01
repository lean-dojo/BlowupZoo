/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperHierarchyUnswitchedRelay.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Launch.LaterWaveHierarchyInput
public import Euler.Torus.Paper.GenericSwitchCompletion
public import Euler.Torus.Paper.HierarchyActiveInverse
public import Euler.Torus.Paper.HierarchyLeadingEquation
public import Euler.Torus.Paper.HierarchyRelay
public import Euler.Torus.Terminal.SeeleyExtension

/-!
# Lemma 5.5 for the leading oscillation: the estimate with zero source on the active interval

## Motivation

How large is the first linear term that the leading oscillation leaves at level two?
The last sentence of Lemma 5.5 of the paper (Subsection 5.5.2) applies the lemma to the leading
oscillation `A_1 = g a F_h` on the interval `[t₀, T]` after the activation time, where its source
is `f = 0`. The result bounds the divergence correction `C[A_1]` and the linear term
`(∂ₜ + M)C[A_1] + d𝗽[A_1]` by `λ⁻¹ ‖A_1‖_[n+1],γ`. This is the first term of `H_2` in (5.25), and
with the size (5.22) of `A_1` it gives the bounds of Theorem 5.6 at the level `p = 1`. This module
proves the estimate for `A_1` itself, without the switch.

## The idea

Lemma 5.5 is proved in the library for profiles that are smooth on the whole slab `[0, T]`. The
leading oscillation exists only on `[t₀, T]`: before the activation time there is no seed. So
its coefficients, the amplitude and the pressure coefficient, are first extended smoothly in
time beyond `[t₀, T]` (Seeley's extension), and the envelope, the profile `F_h` and the twisted
periodization in the label are applied to the extensions. This gives profiles on `[0, T]` that
equal `A_1` and `𝗽[A_1]` on `[t₀, T]` and still have phase average zero. On `[t₀, T]` they satisfy
the transverse equation with zero source and are perpendicular to `κ`, because `A_1` does on one
cell and both sides are invariant under the lattice shifts. Lemma 5.5 then applies with `F = 0`.
Its norms only see the times of `[t₀, T]`, so the extension does not enter the result.

## Main results

* **family** `TorusEuler.HierarchyTwistedProfile.ParentGeometry.paper_hierarchy_unswitched_relay`:
  given a table `R` that bounds the derivatives of the parent, there are constants `C n` such
  that for every smooth periodic parent on `[0, T]`, `T ≤ 1`, with `|D_aX|`, `|(D_aX)⁻¹| ≤ D`,
  `D ≥ 1`, and `|DʲU| ≤ R n · Dʲ`, every `a ≥ 16` with `ℓ = D⁻ᵃ`, every `λ = |κ(t₀, 0)| > 0`, every
  smooth seed on the envelope of radius `ℓ` and every continuous positive weight `γ` on `[t₀, T]`:
  there are profiles on `[0, T]` that on `[t₀, T]` equal the periodized `A_1` and `𝗽[A_1]`, whose
  divergence correction is the periodized `C[A_1]`, and which solve the transverse equation with
  zero source there; and for every order `n`, with `K = C n · D^(2(15 + a)) · λ⁻¹`,
  `‖C[A_1]‖_[n],γ ≤ K ‖A_1‖_[n+1],γ` and `‖(∂ₜ + M)C[A_1] + d𝗽[A_1]‖_[n],γ ≤ K ‖A_1‖_[n+1],γ`, in
  the norms on `[t₀, T]` of `Euler.Torus.Paper.HierarchyActiveInverse`.
* **all** `TorusEuler.HierarchyTwistedProfile.exists_unswitched_wrapped_representatives`: for
  every smooth seed on an envelope with `2ℓ < 1/2` and width `0 < h ≤ 1`, there are profiles `V`
  and `p` on `[0, T]` with phase average zero that on `[t₀, T]` equal the periodized `A_1` and
  `𝗽[A_1]`.

## Relations

The estimate is `TorusEuler.HierarchyTwistedProfile.ParentGeometry.paper_hierarchy_relay`
(`Euler.Torus.Paper.HierarchyRelay`) with `F = 0`, so it is a corollary of Lemma 5.5 in the form
of that module. The hypotheses of the lemma for `A_1` are
`TorusEuler.LocalizedAmplitude.SeedOn.paper_hierarchy_leading_homogeneous`
(`Euler.Torus.Paper.HierarchyLeadingEquation`). The extension in time is
`TorusEuler.exists_smoothExtensionOfClosedTimeSlab` (`Euler.Torus.Terminal.SeeleyExtension`), the
periodization is `TorusEuler.phaseTwistedPeriodizeCentered`
(`Euler.Torus.Amplification.LocalizedSeedRegularity`), the value of the correction is
`TorusEuler.LocalizedAmplitude.SeedOn.wrappedUnswitchedCompletion`
(`Euler.Torus.Launch.LaterWaveHierarchyInput`) by
`TorusEuler.HierarchyTwistedProfile.complete_smul_wrapped_eval`
(`Euler.Torus.Paper.GenericSwitchCompletion`), and the norm on `[t₀, T]` is
`TorusEuler.paperHierarchyActiveVelocityNorm`. No other module uses the two theorems: the
authors' ledger lists the estimate under Lemma 5.5, and neither main theorem depends on it.

## What stays open

The seed with its smoothness (`TorusEuler.LocalizedAmplitude.SeedOn.HierarchyRegularity`) is an
input, as are the bounds for the derivatives of the parent. The size of `A_1` is not estimated
here: the right side is `‖A_1‖_[n+1],γ`, which Lemma 5.3(iii) bounds
(`TorusEuler.LocalizedAmplitude.exists_paper_hierarchy_leading`). The switched oscillation
`V_1 = χ̃ A_1`, whose source is `χ̃' A_1`, is treated in `Euler.Torus.Paper.GenericWaveSwitch`. The
profiles on `[0, T]` are not unique before `t₀`; only their values on `[t₀, T]` are used.
-/

@[expose] public section

open Set Function
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T ℓ : ℝ} {k : Vec3}

private theorem envelopeWrapped_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × Vec3 → E} {z : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hz : ContDiff ℝ ∞ z)
    (hℓ : 0 < ℓ) (hfit : 2 * ℓ < 1 / 2) :
    ContDiffOn ℝ ∞ (fun x : HierarchyProfilePoint =>
      phaseTwistedPeriodizeCentered k (fun t a s => radialEnvelope ℓ a • (z s • u (t,a)))
        x.1 x.2.1 x.2.2) (hierarchyProfileSlab T) :=
  contDiffOn_phaseTwistedPeriodizeCentered_radialEnvelope hℓ hfit
    (((hz.comp contDiff_snd.snd).smul (hu.comp (contDiff_fst.prodMk contDiff_snd.fst))).contDiffOn)

private def envelopeWrapped {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × Vec3 → E} {z : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hz : ContDiff ℝ ∞ z)
    (hℓ : 0 < ℓ) (hfit : 2 * ℓ < 1 / 2) (hper : Periodic z 1) :
    HierarchyTwistedProfile T k E :=
  ofSmooth (fun x => phaseTwistedPeriodizeCentered k (fun t a s => radialEnvelope ℓ a • (z s • u (t,a)))
    x.1 x.2.1 x.2.2) (envelopeWrapped_smooth hu hz hℓ hfit)
    (fun x => by
      rcases x with ⟨t,a,s⟩
      simpa only [hierarchyPhasePeriod, Prod.mk_add_mk, add_zero] using
        (phaseTwistedPeriodizeCentered_phase_periodic (k := k)
          (f := fun t a s => radialEnvelope ℓ a • (z s • u (t,a)))
          (fun a q => by
            change radialEnvelope ℓ a • (z (q + 1) • u (t,a)) = _
            rw [hper q]) a s))
    (fun n x => by
      rw [add_hierarchyLatticeShift]
      exact phaseTwistedPeriodizeCentered_translate k _ x.1 x.2.1 x.2.2 n)

private theorem envelopeWrapped_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × Vec3 → E} {z : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hz : ContDiff ℝ ∞ z)
    (hℓ : 0 < ℓ) (hfit : 2 * ℓ < 1 / 2) (hper : Periodic z 1) {t : ℝ}
    (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (envelopeWrapped (T := T) (k := k) hu hz hℓ hfit hper).val.val.val (t,a,s) =
      phaseTwistedPeriodizeCentered k (fun t a s => radialEnvelope ℓ a • (z s • u (t,a))) t a s :=
  ofSmooth_eval _ _ _ ⟨ht, mem_univ _⟩

private theorem envelopeWrapped_phaseMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {u : ℝ × Vec3 → E} {z : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hz : ContDiff ℝ ∞ z)
    (hℓ : 0 < ℓ) (hfit : 2 * ℓ < 1 / 2) (hper : Periodic z 1) (hMean : phaseMean z = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) :
    phaseMean (fun s => (envelopeWrapped (T := T) (k := k) hu hz hℓ hfit hper).val.val.val (t,a,s)) = 0 := by
  simp_rw [envelopeWrapped_eval hu hz hℓ hfit hper ht]
  let b := centeredLabel a
  let c := -⟪k,a⟫_ℝ + ⟪k,b⟫_ℝ
  have he : (fun s => phaseTwistedPeriodizeCentered k
      (fun t a s => radialEnvelope ℓ a • (z s • u (t,a))) t a s) =
      fun s => radialEnvelope ℓ b • (z (s + c) • u (t,b)) := by
    funext s
    simp only [phaseTwistedPeriodizeCentered, b, c, sub_eq_add_neg, add_assoc]
  rw [he, phaseMean_const_smul, phaseMean, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_comp_add_right, zero_add]
  have hc := hper.intervalIntegral_add_eq c 0
  simp only [zero_add] at hc
  rw [add_comm (1 : ℝ) c, hc, ← phaseMean, hMean, zero_smul, smul_zero]

private theorem envelopeWrapped_average
    (hT : 0 < T) {u : ℝ × Vec3 → Vec3} {z : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hz : ContDiff ℝ ∞ z)
    (hℓ : 0 < ℓ) (hfit : 2 * ℓ < 1 / 2) (hper : Periodic z 1) (hMean : phaseMean z = 0) :
    profilePhaseAverage hT (envelopeWrapped (T := T) (k := k) hu hz hℓ hfit hper) = 0 := by
  apply HierarchyTwistedProfile.ext
  rintro ⟨t,a,s⟩ hx
  change (HierarchySmoothProfile.profilePhaseAverage hT
    (envelopeWrapped (T := T) (k := k) hu hz hℓ hfit hper).val.val).val (t,a,s) = 0
  rw [HierarchySmoothProfile.profilePhaseAverage_apply hT _ hx]
  exact envelopeWrapped_phaseMean (k := k) hu hz hℓ hfit hper hMean hx.1 a

open LocalizedAmplitude

set_option maxHeartbeats 1500000 in
/-- The unswitched profiles admit smooth twisted representatives with their
exact active values. The phase mean is preserved by extending the
coefficients of the fixed wave and primitive.

Statement: for a seed `w` on `[t₀, T]` that is smooth, with envelope radius `ℓ`, `2ℓ < 1/2`, and
width `0 < h ≤ 1`, there are a vector profile `V` and a scalar profile `p` on the slab `[0, T]`
such that `V` has phase average zero, `p` has phase mean zero at every time of `[0, T]`, and at
every time of `[t₀, T]` they equal the twisted periodizations of the leading oscillation
`A_1 = g a F_h` and of its pressure `𝗽[A_1]`.

Use. Lemma 5.5 is stated for profiles on `[0, T]`; these representatives let it be applied to
`A_1`, which is given on `[t₀, T]` only.

Proof. Extend the amplitude of the seed and the coefficient of its pressure smoothly in time,
then multiply by the envelope and by `F_h` or its primitive `P_h` and periodize. The phase
enters through `F_h` and `P_h` only, which have mean zero, so the averages vanish. -/
theorem exists_unswitched_wrapped_representatives
    {M : ℝ → Vec3 → Vec3 →L[ℝ] Vec3} {κ : ℝ → Vec3 → Vec3}
    {center : ℝ → Vec3} {t₀ D C r h : ℝ} {w : SeedOn M κ center t₀ T ℓ D C}
    (reg : w.HierarchyRegularity r h) :
    ∃ (V : HierarchyTwistedProfile T k Vec3) (p : HierarchyTwistedProfile T k ℝ),
      profilePhaseAverage reg.end_pos V = 0 ∧
      (∀ t ∈ Icc 0 T, ∀ a, phaseMean (fun s => p.val.val.val (t,a,s)) = 0) ∧
      ∀ t ∈ Icc t₀ T, ∀ a s,
        V.val.val.val (t,a,s) = phaseTwistedPeriodizeCentered k (w.leading h) t a s ∧
        p.val.val.val (t,a,s) = phaseTwistedPeriodizeCentered k (w.leadingPressure h) t a s := by
  -- the coefficient of the leading pressure, without the envelope; it is smooth on `[t₀, T]`
  let b (z : ℝ × Vec3) := -wavePressureCoefficient 1 (κ z.1 z.2) (w.amplitude z.1 z.2) (M z.1 z.2)
  have hb : ContDiffOn ℝ ∞ b (Icc t₀ T ×ˢ (univ : Set Vec3)) := by
    have hb₀ := (contDiffOn_const (c := (2 : ℝ))).mul
      (reg.covector_smooth.inner ℝ (reg.strain_smooth.clm_apply reg.amplitude_smooth))
    have hn (z : ℝ × Vec3) (hz : z ∈ Icc t₀ T ×ˢ (univ : Set Vec3)) : ‖κ z.1 z.2‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (reg.covector_nonzero z.1 hz.1 z.2))
    have hb₁ := (hb₀.div (ContDiffOn.norm_sq ℝ reg.covector_smooth) hn).neg
    simpa only [b, wavePressureCoefficient, mul_one, Function.uncurry, Pi.div_apply] using hb₁
  -- extend the amplitude and this coefficient smoothly to all times
  obtain ⟨U, hU, hUeq⟩ := exists_smoothExtensionOfClosedTimeSlab reg.start_lt_end isOpen_univ reg.amplitude_smooth
  obtain ⟨Q, hQ, hQeq⟩ := exists_smoothExtensionOfClosedTimeSlab reg.start_lt_end isOpen_univ hb
  have hUs : ContDiff ℝ ∞ U := contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hU)
  have hQs : ContDiff ℝ ∞ Q := contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hQ)
  have hv := contDiff_waveProfile reg.phase_pos reg.phase_le_one
  have hq := contDiff_wavePressurePrimitive reg.phase_pos reg.phase_le_one
  have hvper := periodic_waveProfile reg.phase_pos reg.phase_le_one
  have hqper := periodic_wavePressurePrimitive reg.phase_pos reg.phase_le_one
  -- multiply by the envelope and by the profile or its primitive, and periodize
  let V : HierarchyTwistedProfile T k Vec3 := envelopeWrapped hUs hv reg.envelope_pos reg.envelope_fits hvper
  let p : HierarchyTwistedProfile T k ℝ := envelopeWrapped hQs hq reg.envelope_pos reg.envelope_fits hqper
  refine ⟨V, p, envelopeWrapped_average reg.end_pos hUs hv reg.envelope_pos reg.envelope_fits hvper
    (phaseMean_waveProfile reg.phase_pos reg.phase_le_one), ?_, ?_⟩
  · intro t ht a
    exact envelopeWrapped_phaseMean hQs hq reg.envelope_pos reg.envelope_fits hqper
      (phaseMean_wavePressurePrimitive reg.phase_pos reg.phase_le_one) ht a
  · intro t ht a s
    have hFull : t ∈ Icc 0 T := Icc_subset_Icc_left reg.nonneg_start ht
    constructor
    · rw [show V.val.val.val (t,a,s) = _ from
        envelopeWrapped_eval hUs hv reg.envelope_pos reg.envelope_fits hvper hFull a s]
      simp only [phaseTwistedPeriodizeCentered]
      rw [hUeq (show (t,centeredLabel a) ∈ Icc t₀ T ×ˢ (univ : Set Vec3) from ⟨ht,mem_univ _⟩)]
      simp only [SeedOn.leading, Function.uncurry_apply_pair, smul_smul]
    · rw [show p.val.val.val (t,a,s) = _ from
        envelopeWrapped_eval hQs hq reg.envelope_pos reg.envelope_fits hqper hFull a s]
      simp only [phaseTwistedPeriodizeCentered]
      rw [hQeq (show (t,centeredLabel a) ∈ Icc t₀ T ×ˢ (univ : Set Vec3) from ⟨ht,mem_univ _⟩)]
      simp only [b, SeedOn.leadingPressure, wavePressureCoefficient, mul_one, smul_eq_mul, div_eq_mul_inv]
      ring

private theorem wrapped_eq_on_centeredCell_of_radius {E : Type*} [Zero E]
    {f : ℝ → Vec3 → ℝ → E} {t : ℝ} {a : Vec3}
    (ha : a ∈ centeredCell) (s : ℝ) (hfit : 2 * ℓ < 1 / 2)
    (hf : ∀ b, 2 * ℓ ≤ ‖b‖ → ∀ q, f t b q = 0) :
    phaseTwistedPeriodizeCentered k f t a s = f t a s := by
  refine phaseTwistedPeriodizeCentered_eq_on_centeredCell (sub_pos.mpr hfit) ?_ ha s
  rintro b ⟨i, hi⟩ q
  have hb : |b i| ≤ ‖b‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le b i
  exact hf b (by linarith) q

variable {U : Velocity} {X : ℝ → Velocity} {hT : 0 < T}

local notation "J" => Icc 0 T
local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ

set_option maxHeartbeats 3500000 in
private theorem active_unswitched_conditions
    (d : ParentGeometry hT U X k) {center : ℝ → Vec3} {t₀ D C r h : ℝ}
    {w : SeedOn (fun t a => fderiv ℝ (U t) (X 0 t a))
      (fun t a => labelWaveVector X 0 a k t) center t₀ T ℓ D C} (reg : w.HierarchyRegularity r h)
    (V : VP) (p : SP)
    (hEval : ∀ t ∈ Icc t₀ T, ∀ a s,
      V.val.val.val (t, a, s) = phaseTwistedPeriodizeCentered k (w.leading h) t a s ∧
      p.val.val.val (t, a, s) = phaseTwistedPeriodizeCentered k (w.leadingPressure h) t a s) :
    let A := twistedHierarchyOperators hT d.inverse d.strain d.covector
    (∀ t ∈ Icc t₀ T, ∀ a s, ⟪d.covector.val.val.val (t,a,0), V.val.val.val (t,a,s)⟫_ℝ = 0) ∧
    ∀ t ∈ Icc t₀ T, ∀ a s, (A.material V + A.phaseGrad p).val.val.val (t,a,s) = 0 := by
  intro A
  let R := A.material V + A.phaseGrad p
  let I := Icc t₀ T
  have hI : I ⊆ J := Icc_subset_Icc_left reg.nonneg_start
  have hV (t : ℝ) (ht : t ∈ I) (a : Vec3) (ha : a ∈ centeredCell) (s : ℝ) :
      V.val.val.val (t,a,s) = w.leading h t a s := by
    rw [(hEval t ht a s).1]
    apply wrapped_eq_on_centeredCell_of_radius ha s reg.envelope_fits
    intro b hb q
    simp only [SeedOn.leading, radialEnvelope_eq_zero reg.envelope_pos hb, zero_mul, zero_smul]
  have hp (t : ℝ) (ht : t ∈ I) (a : Vec3) (ha : a ∈ centeredCell) (s : ℝ) :
      p.val.val.val (t,a,s) = w.leadingPressure h t a s := by
    rw [(hEval t ht a s).2]
    apply wrapped_eq_on_centeredCell_of_radius ha s reg.envelope_fits
    intro b hb q
    simp only [SeedOn.leadingPressure, wavePressureCoefficient, radialEnvelope_eq_zero reg.envelope_pos hb,
      mul_zero, zero_mul, zero_div, neg_zero]
  have hCell (t : ℝ) (ht : t ∈ I) (a : Vec3) (ha : a ∈ centeredCell) (s : ℝ) :
      ⟪d.covector.val.val.val (t,a,s), V.val.val.val (t,a,s)⟫_ℝ = 0 ∧ R.val.val.val (t,a,s) = 0 := by
    have hz : (t,a,s) ∈ hierarchyProfileSlab T := ⟨hI ht, mem_univ _⟩
    constructor
    · rw [d.covector_value _ hz, hV t ht a ha s]
      exact (w.paper_hierarchy_leading_homogeneous reg.start_lt_end reg.phase_pos reg.phase_le_one ht a s).2.1
    · have hQ : (fun q => p.val.val.val (t,a,q)) = w.leadingPressure h t a := funext (hp t ht a ha)
      have hv₀ := (HierarchySmoothProfile.hasDerivWithinAt_profileTime V.val.val (hI ht) a s).mono hI
      have hv := hv₀.derivWithin (uniqueDiffOn_Icc reg.start_lt_end t ht)
      have hVFun : EqOn (fun u => V.val.val.val (u,a,s)) (fun u => w.leading h u a s) I :=
        fun u hu => hV u hu a ha s
      rw [derivWithin_congr hVFun (hVFun ht)] at hv
      have hp' := (HierarchySmoothProfile.hasDerivAt_profilePhase p.val.val (hI ht) a s).deriv
      rw [hQ] at hp'
      let ops := HierarchySmoothProfile.hierarchyConcreteOperators hT d.inverse.val.val d.strain.val.val
        d.covector.val.val
      change (ops.material V.val.val).val (t,a,s) +
        (HierarchySmoothProfile.phaseGradient hT d.covector.val.val p.val.val).val (t,a,s) = 0
      rw [HierarchySmoothProfile.hierarchyConcreteOperators_material_apply hT _ _ _ _ hz,
        HierarchySmoothProfile.phaseGradient_apply hT _ _ hz, ← hv, ← hp',
        d.covector_value _ hz, d.strain_value _ hz, hV t ht a ha s]
      exact (w.paper_hierarchy_leading_homogeneous reg.start_lt_end reg.phase_pos reg.phase_le_one ht a s).1
  have hAll (t : ℝ) (ht : t ∈ I) (a : Vec3) (s : ℝ) :
      ⟪d.covector.val.val.val (t,a,s), V.val.val.val (t,a,s)⟫_ℝ = 0 ∧ R.val.val.val (t,a,s) = 0 := by
    obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell a
    have hShift (f : VP) : f.val.val.val (t,a,s) =
        f.val.val.val (t,a - latticeVector n,s - ⟪k,latticeVector n⟫_ℝ) := by
      simpa only [sub_add_cancel] using
        twistedSlice f t (a - latticeVector n) (s - ⟪k,latticeVector n⟫_ℝ) n
    rw [hShift d.covector, hShift V, hShift R]
    exact hCell t ht _ hn _
  refine ⟨fun t ht a s => ?_, fun t ht a s => (hAll t ht a s).2⟩
  have hc := d.oscillation.covector_independent (t,a,0) ⟨hI ht, mem_univ _⟩ s
  change d.covector.val.val.val (t,a,s) = d.covector.val.val.val (t,a,0) at hc
  rw [← hc]
  exact (hAll t ht a s).1

private theorem amplitudeSeminorm_eq_raw
    (V : VP) {t₀ h : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (f : ℝ → Vec3 × ℝ → Vec3)
    (hEval : ∀ t ∈ Icc t₀ T, ∀ x, V.val.val.val (t, x) = f t x) (n : ℕ) :
    amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos V =
      paperHierarchyActiveVelocityNorm t₀ T ℓ h n γ f := by
  rw [amplitudeSeminorm_apply, paperHierarchyActiveVelocityNorm]
  congr 1
  funext t x
  change (γ t)⁻¹ • V.val.val.val (↑t,x) = (γ t)⁻¹ • f t x
  rw [hEval t t.property x]

set_option maxHeartbeats 3900000 in
/-- The homogeneous case of Lemma 5.5 for the actual unswitched leading
wave. Its representatives and curl have the displayed raw values throughout
the active slab, where the leading phase momentum vanishes.

Statement. Given a table `R ≥ 0`, there are constants `C n ≥ 0` with the following property. Let
`U` be a smooth periodic velocity on `[0, T]`, `T ≤ 1`, with label flow `X` and coefficient record
`d`, with `|D_aX|`, `|(D_aX)⁻¹| ≤ D`, `D ≥ 1`, and `|DʲU| ≤ R n · Dʲ` for `1 ≤ j ≤ n`. Let `a ≥ 16`,
`ℓ = D⁻ᵃ`, `freq = |κ(t₀, 0)| > 0`, let `w` be a smooth seed on the envelope of radius `ℓ` over
this parent, and let `γ` be continuous and positive on `[t₀, T]`. Then there are profiles `V` and
`p` on `[0, T]` such that at every time of `[t₀, T]`: `V` and `p` are the periodized `A_1` and
`𝗽[A_1]`, the divergence correction of `V` is the periodized `C[A_1]`, and
`(∂ₜ + M)V + κ ∂ₛp = 0`. Moreover, for every order `n`, with
`K = C n · D^(2(15 + a)) · freq⁻¹` and the norms on `[t₀, T]` with the weight `γ`:
`‖C[A_1]‖_[n],γ ≤ K ‖A_1‖_[n+1],γ` and `‖(∂ₜ + M)C[A_1] + d𝗽[A_1]‖_[n],γ ≤ K ‖A_1‖_[n+1],γ`. Here
the linear term is written out as `∂ₜc + Mc + (D_aX)⁻ᵀ ∇_a q` for `c = C[A_1]` and `q = 𝗽[A_1]`.

Use. This is the last sentence of Lemma 5.5; it bounds the first term of `H_2` in (5.25).

Proof. The representatives exist, satisfy the transverse equation with zero source and are
perpendicular to `κ` on `[t₀, T]`. `paper_hierarchy_relay` with `F = 0` gives both bounds in the
seminorms of the profiles, and these agree with the norms of the raw fields because the
profiles and the fields coincide on `[t₀, T]`. -/
theorem ParentGeometry.paper_hierarchy_unswitched_relay (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T t₀ D freq Cseed r h : ℝ}
        {k : Vec3} {hT : 0 < T} {center : ℝ → Vec3} (d : ParentGeometry hT U X k) (a : ℕ),
        16 ≤ a → T ≤ 1 → 1 ≤ D →
        IsLabelFlowOn U X (Icc 0 T) →
        ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X 0 t) x‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X t 0) (X 0 t x)‖ ≤ D) →
        (∀ n j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
          ‖iteratedFDeriv ℝ j (U t) x‖ ≤ R n * D ^ j) →
        (hf : 0 < freq) → ‖labelWaveVector X 0 0 k t₀‖ = freq →
        let ℓ := (D ^ a)⁻¹
        ∀ (w : SeedOn (fun t a => fderiv ℝ (U t) (X 0 t a))
          (fun t a => labelWaveVector X 0 a k t) center t₀ T ℓ D Cseed) (_reg : w.HierarchyRegularity r h)
          (γ : ℝ → ℝ) (_hγ : ContinuousOn γ (Icc t₀ T)) (_hpos : ∀ t ∈ Icc t₀ T, 0 < γ t),
        let A := twistedHierarchyOperators hT d.inverse d.strain d.covector
        let curl := complete hT d.inverse d.covector d.oscillation.covector_independent
          d.oscillation.covector_ne_zero
        ∃ (V : HierarchyTwistedProfile T k Vec3) (p : HierarchyTwistedProfile T k ℝ),
          (∀ t ∈ Icc t₀ T, ∀ x s,
            V.val.val.val (t,x,s) = phaseTwistedPeriodizeCentered k (w.leading h) t x s ∧
            p.val.val.val (t,x,s) = phaseTwistedPeriodizeCentered k (w.leadingPressure h) t x s ∧
            (curl V).val.val.val (t,x,s) = w.wrappedUnswitchedCompletion d.inverse (h := h) t x s ∧
            (A.material V + A.phaseGrad p).val.val.val (t,x,s) = 0) ∧
          let v (t : ℝ) (x : Vec3 × ℝ) := phaseTwistedPeriodizeCentered k (w.leading h) t x.1 x.2
          let q (t : ℝ) (x : Vec3 × ℝ) := phaseTwistedPeriodizeCentered k (w.leadingPressure h) t x.1 x.2
          let c (t : ℝ) (x : Vec3 × ℝ) := w.wrappedUnswitchedCompletion d.inverse (h := h) t x.1 x.2
          let relay (t : ℝ) (x : Vec3 × ℝ) :=
            derivWithin (fun u => c u x) (Icc t₀ T) t + fderiv ℝ (U t) (X 0 t x.1) (c t x) +
              (d.inverse.val.val.val (t,x)).adjoint (gradient (fun b => q t (b,x.2)) x.1)
          ∀ n : ℕ,
            let W := fun j => paperHierarchyActiveVelocityNorm t₀ T ℓ h j γ
            let K := C n * D ^ (2 * (15 + a)) * freq⁻¹
            W n c ≤ K * W (n + 1) v ∧ W n relay ≤ K * W (n + 1) v := by
  -- the constants are those of Lemma 5.5
  obtain ⟨C,hC,hRelay⟩ := paper_hierarchy_relay R hR
  refine ⟨C,hC,?_⟩
  intro U X T t₀ D freq Cseed r h k hT center d a ha hTime hD hX hU hper hF hG hJets hf hfreq
    ℓ w reg γ hγ hpos A curl
  -- profiles on `[0, T]` that equal `A_1` and its pressure on `[t₀, T]`; there they are
  -- perpendicular to `κ` and solve the transverse equation with zero source
  obtain ⟨V,p,hVmean,hpMean,hEval⟩ := exists_unswitched_wrapped_representatives (k := k) reg
  obtain ⟨hTrans,hEq⟩ := active_unswitched_conditions (ℓ := ℓ) (t₀ := t₀) (D := D)
    (C := Cseed) (r := r) (h := h) (w := w) d reg V p hEval
  -- on `[t₀, T]` the divergence correction of `V` is the curl computed from `A_1`
  have hCeq (t : ℝ) (ht : t ∈ Icc t₀ T) (x : Vec3) (s : ℝ) :
      (curl V).val.val.val (t,x,s) = w.wrappedUnswitchedCompletion d.inverse (h := h) t x s := by
    have hc := complete_smul_wrapped_eval hT d.inverse d.covector V
      d.oscillation.covector_independent d.oscillation.covector_ne_zero
      (c := fun _ => 1) (κ := fun u b => labelWaveVector X 0 b k u) (raw := w.leading h)
      d.covector_value hVmean (Icc_subset_Icc_left reg.nonneg_start ht)
      (fun b q => ((hEval t ht b q).1).trans (one_smul ℝ _).symm) x s
    simpa only [one_smul, LocalizedAmplitude.SeedOn.wrappedUnswitchedCompletion] using hc
  refine ⟨V,p,fun t ht x s => ⟨(hEval t ht x s).1, (hEval t ht x s).2, hCeq t ht x s, hEq t ht x s⟩,?_⟩
  intro v q c relay n W K
  have hI : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left reg.nonneg_start
  have hVeq (t : ℝ) (ht : t ∈ Icc t₀ T) (x : Vec3 × ℝ) :
      V.val.val.val (t,x) = v t x := (hEval t ht x.1 x.2).1
  have hCurl (t : ℝ) (ht : t ∈ Icc t₀ T) (x : Vec3 × ℝ) :
      (curl V).val.val.val (t,x) = c t x := hCeq t ht x.1 x.2
  -- and the linear term `(∂ₜ + M)C[V] + dp` is the field `relay` written with raw derivatives
  have hRe (t : ℝ) (ht : t ∈ Icc t₀ T) (x : Vec3 × ℝ) :
      (A.material (curl V) + A.labelGrad p).val.val.val (t,x) = relay t x := by
    have hx : (t,x) ∈ hierarchyProfileSlab T := ⟨hI ht,mem_univ _⟩
    have hTime := (HierarchySmoothProfile.hasDerivWithinAt_profileTime
      (curl V).val.val (hI ht) x.1 x.2).mono hI
    have hDerivative := hTime.derivWithin (uniqueDiffOn_Icc reg.start_lt_end t ht)
    have hc : EqOn (fun u => (curl V).val.val.val (u,x)) (fun u => c u x) (Icc t₀ T) :=
      fun u hu => hCurl u hu x
    rw [derivWithin_congr hc (hc ht)] at hDerivative
    have hPressure : (fun b => p.val.val.val (t,b,x.2)) = fun b => q t (b,x.2) :=
      funext fun b => (hEval t ht b x.2).2
    let ops := HierarchySmoothProfile.hierarchyConcreteOperators hT d.inverse.val.val d.strain.val.val
      d.covector.val.val
    change (ops.material (curl V).val.val).val (t,x) +
      (HierarchySmoothProfile.labelGradient hT d.inverse.val.val p.val.val).val (t,x) = _
    rw [HierarchySmoothProfile.hierarchyConcreteOperators_material_apply hT _ _ _ _ hx,
      HierarchySmoothProfile.labelGradient_eq_adjoint_gradient hT _ _ (hI ht) x.1 x.2,
      ← hDerivative, d.strain_value _ hx, hCurl t ht x, hPressure]
  -- Lemma 5.5 for `V` with the source `F = 0`
  obtain ⟨hc,hr⟩ := hRelay (h := h) d a ha hTime hD hX hU hper hF hG hJets hf
    reg.nonneg_start reg.start_lt_end hfreq γ hγ hpos n V hVmean hTrans
  have hb := hr 0 p (map_zero _) (fun t ht x => hpMean t (hI ht) x)
    (fun t ht x s => by simpa using hEq t ht x s)
  -- the seminorms of the profiles are the norms of the raw fields on `[t₀, T]`
  have hVnorm := amplitudeSeminorm_eq_raw (hT := hT) (ℓ := ℓ) (h := h) V reg.nonneg_start reg.start_lt_end.le
    hγ hpos v hVeq (n + 1)
  have hCnorm := amplitudeSeminorm_eq_raw (hT := hT) (ℓ := ℓ) (h := h) (curl V)
    reg.nonneg_start reg.start_lt_end.le hγ hpos c hCurl n
  have hRnorm := amplitudeSeminorm_eq_raw (hT := hT) (ℓ := ℓ) (h := h) (A.material (curl V) + A.labelGrad p)
    reg.nonneg_start reg.start_lt_end.le hγ hpos relay hRe n
  change paperHierarchyActiveVelocityNorm t₀ T ℓ h n γ c ≤
      _ * paperHierarchyActiveVelocityNorm t₀ T ℓ h (n + 1) γ v ∧
    paperHierarchyActiveVelocityNorm t₀ T ℓ h n γ relay ≤ _ * paperHierarchyActiveVelocityNorm t₀ T ℓ h (n + 1) γ v
  rw [← hVnorm, ← hCnorm, ← hRnorm]
  exact ⟨hc, by simpa only [map_zero, add_zero] using hb⟩


end
end TorusEuler.HierarchyTwistedProfile
