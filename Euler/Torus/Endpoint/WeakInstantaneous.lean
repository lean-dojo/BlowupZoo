/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointWeakInstantaneous.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.MeanFubini
public import Euler.Torus.Endpoint.SpaceCompatibility
public import Euler.Torus.Endpoint.SpaceOperator
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# From the projected equation in time and label to an equation at almost every time

In its weak form, the projected equation says that the residual `r` is orthogonal to
`TorusEuler.endpointTorusSpace`, the fields with time mean zero and divergence zero. By
`TorusEuler.endpointWeakResidualProjected_eq_mean`, for `T > 0` the Leray projection of the slice of
such an `r` at `t` then equals that of the time mean `T⁻¹ ∫₀ᵀ r dt`, for almost every `t` in
`(0, T]`. The projection is `TorusEuler.endpointWeakSpatialProjection`, defined here, and
`Euler.Torus.Endpoint.MixedTimeRecovery` applies the theorem to `r = (K - JΩ) v + L`.

## Motivation

The solution of the projected problem of Appendix A of the paper satisfies `ℙ𝒬(B v + L) = 0`,
an identity in `L²` of time and label. The paper continues: the time mean recovers the field
removed by `𝒬`, `c = ℙ ∫ (B v + L) dt`, and then `ℙ(B v + L) = c`, so that for almost every
time one has (A.9), `ℙ(K v) = c + ℙ J(Ω v) - ℙ L`. Why is the Leray projection of the residual
constant in time? This module proves that step: a residual that is orthogonal to all fields
with time mean zero and divergence zero has, at almost every time, a Leray projection equal to
the projection of its time mean. The continuous representative of the velocity is built from
the resulting equation.

## The idea

Let `r` be in `L²` of time and label, orthogonal to the space of the endpoint problem. For a
divergence-free field `y` of `L²` of the torus and a bounded function `η` of time with integral
zero, the field `η(t) y(a)` lies in that space. So `∫ η(t) g(t) dt = 0` for
`g(t) = ⟨r(t, ·), y⟩`. With `η` the indicator function of a set of times minus its mean, this
says that the integral of `g` over any measurable set of times is the measure of the set times
the mean of `g`. Hence `g` equals its mean `T⁻¹ ∫₀ᵀ g` at almost every time, which is
`⟨T⁻¹ ∫₀ᵀ r dt, y⟩`. The set of exceptional times depends on `y`. Since `L²` of the torus is
second countable, countably many fields `y` suffice to compare two elements of the
divergence-free subspace, and one set of times of full measure serves all of them.

## Main results

* **definition** `TorusEuler.endpointWeakSpatialProjection`: the Leray projection `ℙ` in
  `L²(𝕋³; ℝ³)`, the orthogonal projection onto the weakly divergence-free fields.
* **lemma** `TorusEuler.endpointWeakResidualProjected_eq_mean`: let `T > 0` and let `r` in `L²` of
  time and label be orthogonal to every element of `endpointTorusSpace T`. Then for almost
  every `t` in `(0, T]` the Leray projection of the slice of `r` at `t` equals the Leray
  projection of `T⁻¹` times the time integral of `r`.
* **lemma** `TorusEuler.integral_inner_endpointSpatialSlice`: for `v` in `L²` of time and label
  and `y` in `L²` of the torus, `∫₀ᵀ ⟪v(t), y⟫ dt = ⟪∫₀ᵀ v dt, y⟫`.
* **lemma** `TorusEuler.ae_endpointSpatialSlice_l2Multiplier`: for a measurable, essentially
  bounded matrix field `K` on the product of time and torus, the slice at almost every time of
  `K v` is the product of the slice of `K` with the slice of `v`.

## Relations

The space of the endpoint problem and its criterion are `TorusEuler.endpointTorusSpace` and
`TorusEuler.mem_endpointTorusSpace_iff_slices` (`Euler.Torus.Endpoint.Space`); the
divergence-free fields and the slices are `TorusEuler.endpointSpatialSolenoidal` and
`TorusEuler.endpointSpatialSlice` (`Euler.Torus.Endpoint.SpaceCompatibility`); the time
integral is `TorusEuler.endpointTorusTimeIntegral` (`Euler.Torus.Endpoint.MeanFubini`), and the
multiplication is `TorusEuler.endpointL2Multiplier` (`Euler.Torus.Endpoint.L2Multiplier`).
`TorusEuler.exists_endpointMixedTimeRecovery` (`Euler.Torus.Endpoint.MixedTimeRecovery`)
applies `endpointWeakResidualProjected_eq_mean` to `r = (K - JΩ) v + L` and obtains (A.9);
`Euler.Torus.Endpoint.RecoveryAssembly` uses `integral_inner_endpointSpatialSlice`. The
projection `endpointWeakSpatialProjection` is the Leray projection of `L²` in all later
modules. The same projection with values in `L²` is `TorusEuler.periodicRealLeray`
(`Euler.Torus.Endpoint.PeriodicLerayReal`), which is shown there to be the Fourier multiplier
with the Leray symbol (`TorusEuler.periodicL2Coefficient_realLeray`).

## What stays open

The orthogonality of the residual is a hypothesis. It is the weak form of the projected
equation and comes from the solution in the space of Hölder fields of paths. The splitting of
the residual into `K v`, `J(Ω v)` and `L` at almost every time, which gives (A.9) in the form
of the paper, is done in `Euler.Torus.Endpoint.MixedTimeRecovery`. Everything here holds for
almost every time only; the statement for every time needs the continuous representative.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TorusEuler

local notation "timeMeasure" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "A" => UnitAddTorus (Fin 3)
local notation "H" => Lp Vec3 2 unitTorusMeasure
local notation "Y" => endpointSpatialSolenoidal

/-- Spatial Leray projection onto the closed weak divergence constraint.

It is the orthogonal projection of `L²(𝕋³; ℝ³)` onto the subspace of the fields that are
orthogonal to the gradients of all smooth periodic potentials, with values in that subspace.
This is the Leray projection `ℙ` of the paper in `L²`. The projected equation (A.9), the
agreement of the Hölder and the `L²` settings, and the recovery of the pressure are stated
with it. -/
noncomputable def endpointWeakSpatialProjection : H →L[ℝ] Y :=
  letI : CompleteSpace Y := isClosed_endpointSpatialSolenoidal.completeSpace_coe
  endpointSpatialSolenoidal.orthogonalProjectionOnto

private theorem inner_endpointWeakSpatialProjection (r : H) (y : Y) :
    ⟪endpointWeakSpatialProjection r, y⟫_ℝ = ⟪r, (y : H)⟫_ℝ := by
  let : CompleteSpace Y := isClosed_endpointSpatialSolenoidal.completeSpace_coe
  exact endpointSpatialSolenoidal.inner_orthogonalProjectionOnto_eq_of_mem_right y r

private theorem memLp_endpointSeparatedTest {T : ℝ} {η : ℝ → ℝ}
    (hη : MemLp η ⊤ (timeMeasure T)) (y : H) :
    MemLp (fun q : ℝ × A => η q.1 • y q.2) 2 (endpointTorusMeasure T) :=
  (hη.comp_fst unitTorusMeasure).smul ((Lp.memLp y).comp_snd (timeMeasure T))

private theorem mem_endpointCenteredSeparatedTest {T : ℝ} {η : ℝ → ℝ}
    (hη : MemLp η ⊤ (timeMeasure T)) (hzero : (∫ t, η t ∂timeMeasure T) = 0) (y : Y) :
    (memLp_endpointSeparatedTest hη (y : H)).toLp (fun q => η q.1 • (y : H) q.2)
      ∈ endpointTorusSpace T := by
  let hmem := memLp_endpointSeparatedTest hη (y : H)
  have hrep := hmem.coeFn_toLp
  apply (mem_endpointTorusSpace_iff_slices T _).mpr
  constructor
  · filter_upwards [ae_endpointTimeSlice_congr hrep] with a ha
    change (∫ t, hmem.toLp _ (t, a) ∂timeMeasure T) = 0
    rw [integral_congr_ae ha, integral_smul_const, hzero, zero_smul]
  · intro p
    filter_upwards [Measure.ae_ae_of_ae_prod hrep] with t ht
    change (∫ a, ⟪endpointPotentialGradient p a, hmem.toLp _ (t, a)⟫_ℝ
      ∂unitTorusMeasure) = 0
    have heq : (fun a => ⟪endpointPotentialGradient p a, hmem.toLp _ (t, a)⟫_ℝ)
        =ᵐ[unitTorusMeasure] fun a => ⟪endpointPotentialGradient p a, η t • (y : H) a⟫_ℝ :=
      ht.mono fun a ha => congrArg (fun z : Vec3 => ⟪endpointPotentialGradient p a, z⟫_ℝ) ha
    rw [integral_congr_ae heq]
    simp only [real_inner_smul_right, integral_const_mul,
      (mem_endpointSpatialSolenoidal (y : H)).mp y.property p, mul_zero]

private theorem integrable_endpointInner_snd {T : ℝ} (r : EndpointTorusL2 T) (y : H) :
    Integrable (fun q : ℝ × A => ⟪r q, y q.2⟫_ℝ) (endpointTorusMeasure T) := by
  have hy := (Lp.memLp y).comp_snd (timeMeasure T)
  exact (L2.integrable_inner r (hy.toLp _)).congr
    (hy.coeFn_toLp.mono fun q hq => congrArg (fun z : Vec3 => ⟪r q, z⟫_ℝ) hq)

private theorem integral_pair_endpointTimeIntegral {T : ℝ} (hT : 0 ≤ T)
    (r : EndpointTorusL2 T) (y : H) :
    (∫ t, (∫ a, ⟪r (t, a), y a⟫_ℝ ∂unitTorusMeasure) ∂timeMeasure T) =
      ⟪endpointTorusTimeIntegral hT r, y⟫_ℝ := by
  have hpair := integrable_endpointInner_snd r y
  rw [← integral_prod _ hpair, integral_prod_symm _ hpair, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(Lp.memLp r).integrable one_le_two |>.prod_left_ae,
    endpointTimeIntegral_apply_ae hT r] with a ha hmean
  change (∫ t, ⟪r (t, a), y a⟫_ℝ ∂timeMeasure T) = ⟪endpointTorusTimeIntegral hT r a, y a⟫_ℝ
  rw [show endpointTorusTimeIntegral hT r a = _ from hmean]
  calc
    (∫ t, ⟪r (t, a), y a⟫_ℝ ∂timeMeasure T) =
        ∫ t, ⟪y a, r (t, a)⟫_ℝ ∂timeMeasure T :=
      integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
    _ = ⟪y a, ∫ t, r (t, a) ∂timeMeasure T⟫_ℝ := integral_inner (𝕜 := ℝ) ha (y a)
    _ = _ := real_inner_comm _ _

/-- Testing the weak time integral against a spatial field commutes with taking the
spatial slice. The formula uses the representative-independent product integral.

For `T ≥ 0`, `v` in `L²` of time and label and `y` in `L²` of the torus, the integral over
`(0, T]` of the inner product of the slice of `v` at `t` with `y` equals the inner product of
the time integral of `v` with `y`. `Euler.Torus.Endpoint.RecoveryAssembly` uses it to show
that a continuous representative has the same time integral as `v`. The proof exchanges the
integrals in time and in space by Fubini's theorem. -/
theorem integral_inner_endpointSpatialSlice {T : ℝ} (hT : 0 ≤ T)
    (v : EndpointTorusL2 T) (y : H) :
    (∫ t, ⟪endpointSpatialSlice v t, y⟫_ℝ ∂timeMeasure T) =
      ⟪endpointTorusTimeIntegral hT v, y⟫_ℝ := by
  calc
    _ = ∫ t, (∫ a, ⟪v (t, a), y a⟫_ℝ ∂unitTorusMeasure) ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [endpointSpatialSlice_apply_ae v] with t ht
      rw [L2.inner_def]
      exact integral_congr_ae (ht.mono fun a ha => congrArg (fun z : Vec3 => ⟪z, y a⟫_ℝ) ha)
    _ = _ := integral_pair_endpointTimeIntegral hT v y

/-- For one divergence-free test field `y`: if `r` is orthogonal to the space of the endpoint
problem, then at almost every time the inner product of the slice of `r` with `y` equals the
inner product of the time mean of `r` with `y`. -/
private theorem ae_pair_endpointWeakResidual_eq_mean {T : ℝ} (hT : 0 < T)
    (r : EndpointTorusL2 T) (hres : ∀ z : endpointTorusSpace T, ⟪r, (z : EndpointTorusL2 T)⟫_ℝ = 0)
    (y : Y) :
    ∀ᵐ t ∂timeMeasure T, ⟪endpointSpatialSlice r t, (y : H)⟫_ℝ =
      ⟪T⁻¹ • endpointTorusTimeIntegral hT.le r, (y : H)⟫_ℝ := by
  let g (t : ℝ) : ℝ := ∫ a, ⟪r (t, a), (y : H) a⟫_ℝ ∂unitTorusMeasure
  have hpair := integrable_endpointInner_snd r (y : H)
  have hg : Integrable g (timeMeasure T) := hpair.integral_prod_left
  have hmean : (∫ t, g t ∂timeMeasure T) = ⟪endpointTorusTimeIntegral hT.le r, (y : H)⟫_ℝ :=
    integral_pair_endpointTimeIntegral hT.le r (y : H)
  have hconst : g =ᵐ[timeMeasure T] fun _ => T⁻¹ * ∫ t, g t ∂timeMeasure T := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq g
      (fun _ => T⁻¹ * ∫ t, g t ∂timeMeasure T) hg (integrable_const _) ?_
    intro s hs _
    -- test with `η(t) y(a)`, where `η` is the indicator of `s` minus its mean
    let χ : ℝ → ℝ := s.indicator fun _ => 1
    let c := T⁻¹ * (timeMeasure T).real s
    let η (t : ℝ) := χ t - c
    have hχ : MemLp χ ⊤ (timeMeasure T) :=
      memLp_top_of_bound (measurable_const.indicator hs).aestronglyMeasurable 1
        (ae_of_all _ fun t => by by_cases ht : t ∈ s <;> simp [χ, ht])
    have hη : MemLp η ⊤ (timeMeasure T) := hχ.sub (memLp_const c)
    have hχint : (∫ t, χ t ∂timeMeasure T) = (timeMeasure T).real s := by
      simp [χ, integral_indicator hs]
    have hηzero : (∫ t, η t ∂timeMeasure T) = 0 := by
      rw [integral_sub (hχ.integrable le_top) (integrable_const c), hχint, integral_const,
        timeMeasure_real_univ hT.le, smul_eq_mul]
      simp [c, hT.ne']
    let f := (memLp_endpointSeparatedTest hη (y : H)).toLp
      (fun q : ℝ × A => η q.1 • (y : H) q.2)
    have hf := mem_endpointCenteredSeparatedTest hη hηzero y
    have hinner := hres ⟨f, hf⟩
    have hrep := (memLp_endpointSeparatedTest hη (y : H)).coeFn_toLp
    have heq : (fun q => ⟪r q, f q⟫_ℝ) =ᵐ[endpointTorusMeasure T]
        fun q => η q.1 * ⟪r q, (y : H) q.2⟫_ℝ :=
      hrep.mono fun q hq => by
        change ⟪r q, f q⟫_ℝ = _
        rw [show f q = _ from hq, real_inner_smul_right]
    have hInt := (L2.integrable_inner r f).congr heq
    have htest : (∫ t, η t * g t ∂timeMeasure T) = 0 := by
      change ⟪r, f⟫_ℝ = 0 at hinner
      rw [L2.inner_def, integral_congr_ae heq] at hinner
      change (∫ q, η q.1 * ⟪r q, (y : H) q.2⟫_ℝ ∂(timeMeasure T).prod unitTorusMeasure) = 0
        at hinner
      rw [integral_prod _ hInt] at hinner
      simpa only [g, integral_const_mul] using hinner
    have hχg : Integrable (fun t => χ t * g t) (timeMeasure T) := by
      simpa only [χ, ← indicator_mul_left, one_mul] using hg.indicator hs
    simp only [η, sub_mul] at htest
    rw [integral_sub hχg (hg.const_mul c), integral_const_mul] at htest
    simp only [χ, ← indicator_mul_left, one_mul, integral_indicator hs] at htest
    rw [setIntegral_const, smul_eq_mul]
    calc
      (∫ t in s, g t ∂timeMeasure T) = c * ∫ t, g t ∂timeMeasure T := sub_eq_zero.mp htest
      _ = _ := by unfold c; ring
  filter_upwards [endpointSpatialSlice_apply_ae r, hconst] with t ht havg
  rw [L2.inner_def, integral_congr_ae (ht.mono fun a ha => congrArg
    (fun z : Vec3 => ⟪z, (y : H) a⟫_ℝ) ha)]
  change g t = _
  rw [havg, hmean, real_inner_smul_left]

/-- The spatial projection of a space-time residual orthogonal to every solenoidal,
zero-time-mean test equals its projected time average at almost every time.

Let `T > 0` and let `r` in `L²((0, T] × 𝕋³; ℝ³)` be orthogonal to every element of
`endpointTorusSpace T`. Then for almost every time `t` of `(0, T]` the Leray projection of the
slice of `r` at `t` equals the Leray projection of `T⁻¹ ∫₀ᵀ r dt`. In the paper: `ℙ𝒬 r = 0`
implies `ℙ r(t) = c` for almost every `t`, with `c` the projection of the time mean; for
`r = B v + L` this is the equation (A.9). `exists_endpointMixedTimeRecovery` uses it in this
way. The proof tests against fields `η(t) y(a)` with `y` divergence-free and `∫ η = 0`, which
gives the identity for each `y` at almost every time, and then reduces to countably many `y`
because `L²` of the torus is second countable. -/
theorem endpointWeakResidualProjected_eq_mean {T : ℝ} (hT : 0 < T) (r : EndpointTorusL2 T)
    (hres : ∀ z : endpointTorusSpace T, ⟪r, (z : EndpointTorusL2 T)⟫_ℝ = 0) :
    ∀ᵐ t ∂timeMeasure T, endpointWeakSpatialProjection (endpointSpatialSlice r t) =
      endpointWeakSpatialProjection (T⁻¹ • endpointTorusTimeIntegral hT.le r) := by
  let m := endpointWeakSpatialProjection (T⁻¹ • endpointTorusTimeIntegral hT.le r)
  let bad (y : Y) : Set Y := {v | ⟪v, y⟫_ℝ ≠ ⟪m, y⟫_ℝ}
  have hopen (y : Y) : IsOpen (bad y) :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).isOpen_compl
  have : MeasurableSpace.CountablyGenerated A := inferInstance
  let : SecondCountableTopology H :=
    @Lp.SecondCountableTopology A Vec3 _ _ unitTorusMeasure 2 _ ⟨ENNReal.ofNat_ne_top⟩ _ _
  obtain ⟨tests, hcount, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable bad hopen
  have htests : ∀ᵐ t ∂timeMeasure T, ∀ y ∈ tests,
      ⟪endpointWeakSpatialProjection (endpointSpatialSlice r t), y⟫_ℝ = ⟪m, y⟫_ℝ := by
    apply (ae_ball_iff hcount).mpr
    intro y _
    simpa only [m, inner_endpointWeakSpatialProjection] using
      ae_pair_endpointWeakResidual_eq_mean hT r hres y
  filter_upwards [htests] with t ht
  apply ext_inner_right ℝ
  intro y
  by_contra hy
  have hu : endpointWeakSpatialProjection (endpointSpatialSlice r t) ∈ ⋃ z, bad z :=
    mem_iUnion.mpr ⟨y, hy⟩
  rw [← hcover] at hu
  obtain ⟨z, hz, hneq⟩ := mem_iUnion₂.mp hu
  exact hneq (ht z hz)

/-- For almost every time, taking the spatial slice of a product multiplier agrees
with applying the corresponding spatial multiplier to the slice.

Let `K` be a measurable matrix field on the product of `(0, T]` and the torus, bounded by `CK`
almost everywhere, and let `v` be in `L²` of time and label. Then for almost every time `t` the
field `a ↦ K(t, a)` is measurable and bounded by `CK` almost everywhere, and the slice at `t`
of `K v` is this field times the slice of `v`. `Euler.Torus.Endpoint.MixedTimeRecovery` uses
it for the term `K v` of (A.9). The proof compares the two sides at almost every label. -/
theorem ae_endpointSpatialSlice_l2Multiplier {T : ℝ}
    (K : ℝ × A → Vec3 →L[ℝ] Vec3)
    (hK : AEStronglyMeasurable K (endpointTorusMeasure T))
    {CK : ℝ} (bK : ∀ᵐ q ∂endpointTorusMeasure T, ‖K q‖ ≤ CK)
    (v : EndpointTorusL2 T) :
    ∀ᵐ t ∂timeMeasure T, ∃ (hKt : AEStronglyMeasurable (fun a => K (t, a)) unitTorusMeasure)
      (bKt : ∀ᵐ a ∂unitTorusMeasure, ‖K (t, a)‖ ≤ CK),
      endpointSpatialSlice (endpointL2Multiplier K hK bK v) t =
        endpointL2Multiplier (fun a => K (t, a)) hKt bKt (endpointSpatialSlice v t) := by
  filter_upwards [hK.prodMk_left, Measure.ae_ae_of_ae_prod bK, endpointSpatialSlice_apply_ae v,
    endpointSpatialSlice_apply_ae (endpointL2Multiplier K hK bK v),
    Measure.ae_ae_of_ae_prod (endpointL2Multiplier_apply_ae K hK bK v)]
    with t hKt bKt hv hm hmul
  refine ⟨hKt, bKt, Lp.ext ?_⟩
  filter_upwards [hm, hv, hmul, endpointL2Multiplier_apply_ae (fun a => K (t, a)) hKt bKt
    (endpointSpatialSlice v t)] with a ham hav hamul htmul
  exact ham.trans (hamul.trans ((congrArg (K (t, a)) hav).symm.trans htmul.symm))

end TorusEuler
