/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/WaveCompletionRelay.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.MovingFrame
public import Euler.Torus.Phase.WaveCompletion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.ProjIcc

/-!
# The time derivative of the curl potential: formula (5.33)

At one label, we differentiate the curl potential `Q[V] = -∂ₛ⁻¹ (κ × V)/|κ|²` in time.
`TorusEuler.hasDerivWithinAt_wavePotential_time`: if `κₜ = -Mᵀκ` and `Vₜ = f - M V - q κ` within
`[a, b]`, `κ ≠ 0` and the integrands of both sides are continuous, this derivative within `[a, b]`
is the primitive in the phase with mean zero of the integrand `TorusEuler.wavePotentialTimeSource`.
No derivative of `M` or `f` appears, and `q κ` drops out because `κ × κ = 0`.
`Euler.Torus.Hierarchy.TwistedRelayBounds` applies it to the profiles of the expansion.

## Motivation

Lemma 5.5 of the paper bounds the linear term `(∂ₜ + M) C[V] + d𝗽` that the divergence
correction `C[V] = d × Q[V]` leaves (Section 5.5). It contains the time derivative of the
potential `Q[V] = -∂ₛ⁻¹ (κ × V)/|κ|²`. How can `∂ₜQ[V]` be computed without a time derivative of
the strain `M`, of the source or of a mean? The paper's answer is the formula (5.33): for a
solution of the transverse equation, `∂ₜQ[V]` is the primitive in the phase with mean zero of
`((Mᵀκ) × V + κ × M V - κ × f)/|κ|² - 2 (κ·M κ) (κ × V)/|κ|⁴`. This module proves the formula at
one label, as a derivative within a closed interval of times, its ends included. The bound
(5.32) is obtained from it, and with it the bounds of Theorem 5.6 for the correctors of each
step of the proof of Theorem 1.1.

## The idea

Two computations and one exchange of limits. Along a particle path the wave vector satisfies
`κₜ = -Mᵀκ`, which gives `(|κ|⁻²)ₜ = 2 (κ·M κ)/|κ|⁴` with no derivative of `M`. The velocity
satisfies `Vₜ = f - M V - (∂ₛ𝗽) κ`, and in `κ × Vₜ` the pressure term drops out because
`κ × κ = 0`. So the time derivative of the integrand `-(κ × V)/|κ|²` is the expression above, at
each phase. The potential is this integrand integrated in the phase and corrected to mean
zero, so it remains to differentiate under integrals over intervals of the phase. For an
integrand that is continuous in time and phase with a continuous time derivative, the integral
at time `u` equals the integral at time `t` plus the integral of the derivative over `[t, u]`
and the phase interval, by the fundamental theorem of calculus and Fubini's theorem. Extending
the derivative to all times by its values at the nearest point of the interval makes this
valid at the two ends of the interval as well.

## Main results

* **definition** `TorusEuler.wavePotentialTimeSource`: the integrand of (5.33) at one phase, as
  a function of `M`, `κ`, the value `v` of the velocity and the value `f` of the source.
* **lemma** `TorusEuler.hasDerivWithinAt_wavePotential_time`: let `κ` not vanish on `[a, b]` and
  satisfy `κₜ = -Mᵀκ` within `[a, b]`, let `V` satisfy `Vₜ = f - M V - q κ` within `[a, b]` at
  every phase, for a scalar function `q` of time and phase, and let the integrand of the
  potential and the integrand of (5.33) be continuous on `[a, b] × ℝ`. Then at every time `t` of
  `[a, b]` and every phase `s`, the potential has, within `[a, b]`, the time derivative given by
  the primitive in the phase with mean zero of the integrand of (5.33) at the time `t`.
* **lemma** `TorusEuler.hasDerivWithinAt_phaseInterval` and
  `TorusEuler.hasDerivWithinAt_phasePrimitive_time`: for a function of time and phase with
  values in a Banach space that is continuous on `[a, b] × ℝ` and has a time derivative within
  `[a, b]` that is continuous on `[a, b] × ℝ`, the time derivative within `[a, b]` passes through
  the integral over a fixed interval of the phase, and through the primitive in the phase with
  mean zero.
* **lemma** `TorusEuler.hasDerivWithinAt_inverse_normsq_waveCovector` and
  `TorusEuler.hasDerivWithinAt_wavePotentialIntegrand`: the two computations above, at one time
  and within any set of times.

## Relations

The potential of one phase line is `TorusEuler.wavePotential` (`Euler.Torus.Phase.WaveCompletion`)
and the primitive is `TorusEuler.phasePrimitive` (`Euler.Torus.Phase.Calculus`). The derivative of
a cross product is `TorusEuler.hasDerivWithinAt_cross3` (`Euler.Torus.Affine.MovingFrame`).

`Euler.Torus.Hierarchy.LinearRelayBounds` uses `wavePotentialTimeSource` as the coefficient of
the time derivative of the potential in the linear term, and bounds it at every order.
`Euler.Torus.Hierarchy.TwistedRelayBounds` applies `hasDerivWithinAt_wavePotential_time` to the
profiles of the expansion
(`TorusEuler.HierarchyTwistedProfile.profileWavePotential_time_of_transverse_on`). The two
lemmas on the exchange of the time derivative with the phase integrals are also used for the
auxiliary theorem in `Euler.Torus.Terminal.HierarchyPhaseTime`.

## What stays open

The two continuity hypotheses on the integrands are inputs; for smooth profiles they are
checked where the formula is applied. The formula is at one label: derivatives in the label of
the potential and of its time derivative are taken in the modules named above. No bound is
proved here.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval
open scoped InnerProductSpace

namespace TorusEuler

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

noncomputable section

private theorem cross3_neg_left (k v : V₃) : cross3 (-k) v = -cross3 k v := by
  apply WithLp.ofLp_injective
  simp only [cross3, WithLp.ofLp_toLp, WithLp.ofLp_neg]
  rw [map_neg, LinearMap.neg_apply]

private theorem cross3_self_smul (k : V₃) (r : ℝ) : cross3 k (r • k) = 0 := by
  apply WithLp.ofLp_injective
  simp [cross3, cross_self]

private theorem cross3_sub_right (k v w : V₃) :
    cross3 k (v - w) = cross3 k v - cross3 k w := by
  apply WithLp.ofLp_injective
  simp only [cross3, WithLp.ofLp_toLp, WithLp.ofLp_sub, map_sub]

/-- The inverse squared length in the curl potential evolves without a derivative of
the strain. The derivative is valid within the entire closed time slab. Precisely: if the curve
`κ` has, within a set `J` of times at `t`, the derivative `-Mᵀκ(t)`, and `κ(t) ≠ 0`, then
`r ↦ 1/|κ(r)|²` has the derivative `2 (κ·M κ)/|κ|⁴` within `J` at `t`. This is the identity
`(|κ|⁻²)ₜ = 2 (κ·M κ) |κ|⁻⁴` that the paper uses for (5.33). The proof differentiates the squared
norm and uses `κ·Mᵀκ = κ·M κ`. -/
theorem hasDerivWithinAt_inverse_normsq_waveCovector
    {J : Set ℝ} {t : ℝ} {κ : ℝ → V₃} (M : V₃ →L[ℝ] V₃)
    (hκ : HasDerivWithinAt κ (-(M.adjoint (κ t))) J t) (hn : κ t ≠ 0) :
    HasDerivWithinAt (fun r => (‖κ r‖ ^ 2)⁻¹)
      (2 * ⟪κ t, M (κ t)⟫_ℝ / (‖κ t‖ ^ 2) ^ 2) J t := by
  have h := hκ.norm_sq.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  refine h.congr_deriv ?_
  have hinner : ⟪κ t, M.adjoint (κ t)⟫_ℝ = ⟪κ t, M (κ t)⟫_ℝ := by
    calc
      _ = ⟪M.adjoint (κ t), κ t⟫_ℝ := real_inner_comm _ _
      _ = _ := M.adjoint_inner_left _ _
  simp only [inner_neg_right, hinner, mul_neg, neg_neg]

/-- This is the integrand of the paper's formula for `∂t Q[V]`. The pressure
component of the source drops out because it is parallel to the covector. In formulas it is
`((Mᵀκ) × v + κ × M v - κ × f)/|κ|² - 2 (κ·M κ) (κ × v)/|κ|⁴`, for the strain `M`, the wave vector
`κ`, the value `v` of the velocity and the value `f` of the source at one time, label and
phase. Formula (5.33) of the paper says that `∂ₜQ[V]` is the primitive in the phase with mean
zero of this expression. It is linear in `v` and `f` and homogeneous of degree `-1` in `κ`,
which gives the factor `λ⁻¹` of the bound (5.32). -/
def wavePotentialTimeSource (M : V₃ →L[ℝ] V₃) (κ v f : V₃) : V₃ :=
  (‖κ‖ ^ 2)⁻¹ • (cross3 (M.adjoint κ) v + cross3 κ (M v) - cross3 κ f) -
    (2 * ⟪κ, M κ⟫_ℝ / (‖κ‖ ^ 2) ^ 2) • cross3 κ v

/-- The time derivative of the integrand of the potential at one phase: if within a set `J` of
times at `t` the curve `κ` has the derivative `-Mᵀκ(t)` and the curve `v` has the derivative
`f - M v(t) - q κ(t)`, for a vector `f` and a number `q`, and `κ(t) ≠ 0`, then
`r ↦ -(κ(r) × v(r))/|κ(r)|²` has the derivative `wavePotentialTimeSource M (κ t) (v t) f` within
`J` at `t`. The number `q`, the phase derivative of the pressure, does not appear in the
result, because `κ × κ = 0`. -/
theorem hasDerivWithinAt_wavePotentialIntegrand
    {J : Set ℝ} {t q : ℝ} {κ v : ℝ → V₃} {f : V₃} (M : V₃ →L[ℝ] V₃)
    (hκ : HasDerivWithinAt κ (-(M.adjoint (κ t))) J t) (hn : κ t ≠ 0)
    (hv : HasDerivWithinAt v (f - M (v t) - q • κ t) J t) :
    HasDerivWithinAt (fun r => (-(‖κ r‖ ^ 2)⁻¹) • cross3 (κ r) (v r))
      (wavePotentialTimeSource M (κ t) (v t) f) J t := by
  have hInv := (hasDerivWithinAt_inverse_normsq_waveCovector M hκ hn).fun_neg
  have hCross := hasDerivWithinAt_cross3 hκ hv
  refine (hInv.smul hCross).congr_deriv ?_
  simp only [wavePotentialTimeSource, cross3_neg_left, cross3_sub_right, cross3_self_smul,
    sub_zero, neg_smul, smul_add, smul_sub, smul_neg, neg_neg]
  abel

section PhaseTimeDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuousOn_phaseAnchoredIntegral {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → E} (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × ℝ => ∫ s in (0 : ℝ)..z.2, f z.1 s) (Icc a b ×ˢ univ) := by
  let clamp := fun u => (projIcc a b hab u : ℝ)
  have hclamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hExt : Continuous (Function.uncurry (fun u s => f (clamp u) s)) :=
    hf.comp_continuous (hclamp.prodMap continuous_id) (fun _ => ⟨(projIcc a b hab _).property,
      mem_univ _⟩)
  -- the primitive from phase zero is continuous in time and phase (Mathlib)
  have hPrim := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) hExt
  refine hPrim.continuousOn.congr ?_
  intro z hz
  change (∫ s in (0 : ℝ)..z.2, f z.1 s) = ∫ s in (0 : ℝ)..z.2, f (clamp z.1) s
  rw [show clamp z.1 = z.1 from congrArg Subtype.val (projIcc_of_mem hab hz.1)]

variable [CompleteSpace E]

/-- Time differentiation passes through integration over a fixed phase interval on a
closed time slab, including at its endpoints. In detail: let `f` and `d` be functions of time
and phase with values in a Banach space, both continuous on `[a, b] × ℝ`, such that at every
time `u` of `[a, b]` and every phase `s` the function `r ↦ f r s` has the derivative `d u s`
within `[a, b]`. Then for all phases `c`, `e` and every time `t` of `[a, b]`, the function
`r ↦ ∫ s in c..e, f r s` has the derivative `∫ s in c..e, d t s` within `[a, b]` at `t`. The
formula for the time derivative of the potential and of every other primitive in the phase
rests on it. The proof extends `d` to all times by its value at the nearest time of `[a, b]`,
writes the integral of `f` at time `u` as the integral at time `t` plus a double integral of
`d`, by the fundamental theorem of calculus and Fubini's theorem, and differentiates that. -/
theorem hasDerivWithinAt_phaseInterval {a b t : ℝ} (ht : t ∈ Icc a b)
    {f d : ℝ → ℝ → E}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hd : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ univ))
    (hD : ∀ u ∈ Icc a b, ∀ s, HasDerivWithinAt (fun r => f r s) (d u s) (Icc a b) u)
    (c e : ℝ) :
    HasDerivWithinAt (fun r => ∫ s in c..e, f r s) (∫ s in c..e, d t s) (Icc a b) t := by
  have hab := ht.1.trans ht.2
  -- extend the derivative to all times by its value at the nearest time of `[a, b]`
  let clamp := fun u => (projIcc a b hab u : ℝ)
  let dExt := fun u s => d (clamp u) s
  have clamp_eq {u : ℝ} (hu : u ∈ Icc a b) : clamp u = u :=
    congrArg Subtype.val (projIcc_of_mem hab hu)
  have hclamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hExt : Continuous (Function.uncurry dExt) :=
    hd.comp_continuous (hclamp.prodMap continuous_id)
      (fun z => ⟨(projIcc a b hab z.1).property, mem_univ _⟩)
  -- the integral of the extended derivative over the phase interval is continuous in time
  have hInt : Continuous (fun u => ∫ s in c..e, dExt u s) := by
    have hconvert (u : ℝ) : (∫ s in c..e, dExt u s) =
        (∫ s in 0..e, dExt u s) - ∫ s in 0..c, dExt u s := by
      have hc : Continuous (dExt u) := hExt.comp (continuous_const.prodMk continuous_id)
      apply eq_sub_of_add_eq
      rw [add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 c) (hc.intervalIntegrable c e)
    simp only [hconvert]
    have hPrim := intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) (a₀ := 0) hExt
    exact (hPrim.comp (continuous_id.prodMk continuous_const)).sub
      (hPrim.comp (continuous_id.prodMk continuous_const))
  -- the fundamental theorem of calculus in time, at each phase
  have hFTC : ∀ u ∈ Icc a b, ∀ s, (∫ r in t..u, dExt r s) = f u s - f t s := by
    intro u hu s
    have hsub := uIcc_subset_Icc ht hu
    have hfps : ContinuousOn (fun r => f r s) (uIcc t u) :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hr => ⟨hsub hr, mem_univ _⟩)
    have hcs : Continuous (fun r => dExt r s) := hExt.comp (continuous_id.prodMk continuous_const)
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right hfps _ (hcs.intervalIntegrable t u)
    intro r hr
    have hrJ : r ∈ Icc a b := hsub ⟨hr.1.le, hr.2.le⟩
    have hrI : r ∈ Ioo a b :=
      ⟨(le_min ht.1 hu.1).trans_lt hr.1,
        hr.2.trans_le (max_le ht.2 hu.2)⟩
    have hrN : Icc a b ∈ nhds r := Icc_mem_nhds hrI.1 hrI.2
    simpa only [dExt, clamp_eq hrJ] using ((hD r hrJ s).hasDerivAt hrN).hasDerivWithinAt (s := Ioi r)
  -- Fubini: the phase integral at time `u` is the one at time `t` plus a double integral
  have hIntegralRep (u : ℝ) (hu : u ∈ Icc a b) :
      (∫ r in t..u, ∫ s in c..e, dExt r s) + (∫ s in c..e, f t s) =
        ∫ s in c..e, f u s := by
    rw [intervalIntegral_intervalIntegral_swap, show (fun s => ∫ r in t..u, dExt r s) =
      (fun s => f u s - f t s) from funext (hFTC u hu)]
    · have hfPhase {x : ℝ} (hx : x ∈ Icc a b) : Continuous (f x) :=
        hf.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hx, mem_univ _⟩)
      rw [intervalIntegral.integral_sub ((hfPhase hu).intervalIntegrable c e)
        ((hfPhase ht).intervalIntegrable c e), sub_add_cancel]
    · exact (hExt.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  -- differentiate the double integral in its upper limit of time
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hInt.intervalIntegrable t t)
    hInt.aestronglyMeasurable.stronglyMeasurableAtFilter hInt.continuousAt
  refine ((hderiv.add_const _).hasDerivWithinAt.congr_of_mem
    (fun u hu => (hIntegralRep u hu).symm) ht).congr_deriv ?_
  simp only [dExt, clamp_eq ht]

/-- The phase primitive and its zero-mean normalization commute with the time derivative
within a closed slab: under the hypotheses of `hasDerivWithinAt_phaseInterval`, at every time
`t` of `[a, b]` and every phase `s`, the primitive in the phase with mean zero of `f r`, as a
function of the time `r`, has within `[a, b]` the derivative given by the primitive in the phase
with mean zero of `d t`. The primitive with mean zero is an integral over `[0, s]` minus the
mean over one period of such integrals, and `hasDerivWithinAt_phaseInterval` applies to both. -/
theorem hasDerivWithinAt_phasePrimitive_time {a b t : ℝ} (ht : t ∈ Icc a b)
    {f d : ℝ → ℝ → E}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hd : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ univ))
    (hD : ∀ u ∈ Icc a b, ∀ s, HasDerivWithinAt (fun r => f r s) (d u s) (Icc a b) u)
    (s : ℝ) :
    HasDerivWithinAt (fun r => phasePrimitive (f r) s) (phasePrimitive (d t) s) (Icc a b) t := by
  have hab := ht.1.trans ht.2
  exact (hasDerivWithinAt_phaseInterval ht hf hd hD 0 s).sub
    (hasDerivWithinAt_phaseInterval ht
      (f := fun r σ => ∫ z in (0 : ℝ)..σ, f r z)
      (d := fun r σ => ∫ z in (0 : ℝ)..σ, d r z)
      (continuousOn_phaseAnchoredIntegral hab hf)
      (continuousOn_phaseAnchoredIntegral hab hd)
      (fun r hr σ => hasDerivWithinAt_phaseInterval hr hf hd hD 0 σ) 0 1)

end PhaseTimeDerivative

/-- The time derivative of the actual normalized periodic curl potential in Section 5.
Only the strain, covector, amplitude and transverse forcing appear in the integrand. In detail:
on an interval `[a, b]` of times let `κ` not vanish and satisfy `κₜ = -Mᵀκ` within `[a, b]`, let
`V` satisfy `Vₜ = f - M V - q κ` within `[a, b]` at every phase, where `q` is any scalar function
of time and phase, and let `-(κ × V)/|κ|²` and the integrand `wavePotentialTimeSource` of (5.33)
be continuous on `[a, b] × ℝ`. Then at every time `t` of `[a, b]` and every phase `s`, the
potential `Q[V]` has, within `[a, b]`, the time derivative equal to the primitive in the phase
with mean zero of `wavePotentialTimeSource (M t) (κ t) (V t σ) (f t σ)`. This is formula (5.33)
of the paper at one label, valid at the ends of the interval too. With it the linear term left
by a divergence correction is written without a time derivative of `M`, of `f` or of a mean,
which is how Lemma 5.5 is proved. The proof combines `hasDerivWithinAt_wavePotentialIntegrand`
at each phase with `hasDerivWithinAt_phasePrimitive_time`. -/
theorem hasDerivWithinAt_wavePotential_time {a b t : ℝ} (ht : t ∈ Icc a b)
    {κ : ℝ → V₃} {V f : ℝ → ℝ → V₃} {q : ℝ → ℝ → ℝ} {M : ℝ → V₃ →L[ℝ] V₃}
    (hn : ∀ u ∈ Icc a b, κ u ≠ 0)
    (hκ : ∀ u ∈ Icc a b, HasDerivWithinAt κ (-((M u).adjoint (κ u))) (Icc a b) u)
    (hV : ∀ u ∈ Icc a b, ∀ s, HasDerivWithinAt (fun r => V r s)
      (f u s - M u (V u s) - q u s • κ u) (Icc a b) u)
    (hIntegrand : ContinuousOn (fun z : ℝ × ℝ => (-(‖κ z.1‖ ^ 2)⁻¹) •
      cross3 (κ z.1) (V z.1 z.2)) (Icc a b ×ˢ univ))
    (hSource : ContinuousOn (fun z : ℝ × ℝ => wavePotentialTimeSource (M z.1) (κ z.1)
      (V z.1 z.2) (f z.1 z.2)) (Icc a b ×ˢ univ))
    (s : ℝ) :
    HasDerivWithinAt (fun r => wavePotential (κ r) (V r) s)
      (phasePrimitive (fun σ => wavePotentialTimeSource (M t) (κ t) (V t σ) (f t σ)) s)
      (Icc a b) t :=
  hasDerivWithinAt_phasePrimitive_time ht
    (f := fun u σ => (-(‖κ u‖ ^ 2)⁻¹) • cross3 (κ u) (V u σ))
    (d := fun u σ => wavePotentialTimeSource (M u) (κ u) (V u σ) (f u σ))
    hIntegrand hSource
    (fun u hu σ => hasDerivWithinAt_wavePotentialIntegrand (M u) (hκ u hu) (hn u hu)
      (hV u hu σ)) s

end

end TorusEuler
