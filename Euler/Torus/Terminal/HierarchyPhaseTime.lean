/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalHierarchyPhaseTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ActualNorms
public import Euler.Torus.Hierarchy.LinearRelayBounds
public import Euler.Torus.Hierarchy.WaveCompletionRelay
public import Euler.Torus.Terminal.PhaseTime
public import Euler.Torus.Terminal.ProfileTimeDerivatives

/-!
# Phase averages and phase primitives commute with time derivatives

At a fixed label a profile is a smooth function of time and phase, so its phase average and its
phase primitive of mean zero can be differentiated in time under the integral sign.
`TorusEuler.HierarchyTwistedProfile.timeJet_phasePrimitiveProfile`: for `f` with zero phase mean,
the time derivative of order `i` of its primitive is the primitive of the time derivative of order
`i` of `f`. `TorusEuler.HierarchyTwistedProfile.timeJet_profilePhaseAverage` is the same statement
for the average, and `TorusEuler.HierarchyTwistedProfile.phasePrimitiveProfile` is the primitive as
a profile. `Euler.Torus.Terminal.HierarchyLinearTime` turns both identities into bounds in the time
norms.

## Motivation

The expansion of a step uses two operations in the phase variable: the average over a period,
which gives the mean sources, and the primitive of mean zero, which gives the potential of the
divergence correction and the pressures. In the norms `J_q` of the auxiliary note the time
derivatives of a profile are taken with the label and the independent phase held fixed
(Section 2 of the note, the paragraph on the two inverses with time derivatives). Do the two
phase operations commute with these time derivatives, and is the primitive of a profile again
a profile? This module proves both. It is what makes the rules for averages and primitives of
Lemma D.1 of the paper hold in the norms `J_q`, for the auxiliary theorem on terminal
smoothness.

## The idea

At a fixed label a profile is a smooth function of time and phase on `[0, T] × ℝ`. An integral
over a compact interval of phases may be differentiated in time under the integral sign, at
every time of `[0, T]`, the two ends included. The phase average is the integral over `[0, 1]`,
and the primitive of mean zero is the integral from `0` to `s` minus the phase average of that
integral, so by induction all time derivatives pass through both. The primitive of a profile
with zero phase mean is periodic in the phase. It is also compatible with the lattice, because
for a periodic function of zero mean the primitive of a translate is the translate of the
primitive. A profile that vanishes on an interval of times has time derivatives that vanish
there.

## Main results

* **definition** `HierarchyTwistedProfile.PhaseMeanZero`: the phase mean of the profile is zero
  at every time of `[0, T]` and every label.
* **definition** `HierarchyTwistedProfile.phasePrimitiveProfile`: the primitive of mean zero in
  the phase of a profile with zero phase mean, as a profile.
* **lemma** `HierarchyTwistedProfile.timeJet_profilePhaseAverage`: the time derivative of order
  `i` of the phase average is the phase average of the time derivative of order `i`.
* **lemma** `HierarchyTwistedProfile.timeJet_phasePrimitiveProfile`: the same for the primitive.
* **lemma** `HierarchyTwistedProfile.timeJet_zero_of_inactive`: if a profile vanishes at the
  times of `[0, T]` before `t₀`, so do all its time derivatives.
* **lemma** `HierarchyTwistedProfile.boundedWeightSeminorm_phasePrimitiveProfile_le`: the norm of
  order `n` of the primitive, with any bounded weight in time, is at most twice that of the
  profile.
* **lemma** `HierarchyTwistedProfile.iteratedDerivWithin_phaseInterval_time` and
  `HierarchyTwistedProfile.iteratedDerivWithin_phasePrimitive_time`: the two statements on
  differentiation under the integral sign, at a fixed label.

## Relations

Differentiation under the integral sign is `TorusEuler.hasDerivWithinAt_phaseInterval` and
`TorusEuler.hasDerivWithinAt_phasePrimitive_time` (`Euler.Torus.Hierarchy.WaveCompletionRelay`).
The phase mean and the primitive are `TorusEuler.phaseMean` and `TorusEuler.phasePrimitive`
(`Euler.Torus.Phase.Calculus`), and the bound for the primitive without time derivatives is
`TorusEuler.hierarchyFiniteWordNorm_phasePrimitive_le`. The time derivative of a profile is
`HierarchyTwistedProfile.timeJet` (`Euler.Torus.Terminal.ProfileTimeDerivatives`).
`Euler.Torus.Terminal.HierarchyLinearTime` turns the commutation results into bounds in the time
norms, and `Euler.Torus.Terminal.HierarchyRelayTime` builds the potential of the divergence
correction from `phasePrimitiveProfile`.

## What stays open

Nothing of interest. The statements are identities and one bound without time derivatives. The
bounds in the time norms are in `Euler.Torus.Terminal.HierarchyLinearTime`.
-/

@[expose] public section

open Set Filter
open scoped ContDiff Interval InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a fixed label `a`, a profile is a continuous function of time and phase on
`[0, T] × ℝ`. -/
theorem profile_phase_time_continuous (f : HierarchyTwistedProfile T k E) (a : Vec3) :
    ContinuousOn (Function.uncurry (fun r s => f.val.val.val (r, a, s))) (Icc 0 T ×ˢ univ) :=
  (HierarchySmoothProfile.smooth f.val.val).continuousOn.comp
    ((continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn)
    (fun _ hz => ⟨hz.1, mem_univ _⟩)

private theorem profile_phase_time_hasDerivWithinAt (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    (a : Vec3) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    HasDerivWithinAt (fun u => f.val.val.val (u, a, s))
      ((timeDerivative hT f).val.val.val (t, a, s)) (Icc 0 T) t := by
  rw [timeDerivative_apply hT _ ht (a, s)]
  exact (((HierarchySmoothProfile.smooth f.val.val).comp
    (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)).contDiffOn
    (fun _ hu => ⟨hu, mem_univ _⟩)).differentiableOn (by simp) t ht).hasDerivWithinAt

variable [CompleteSpace E]

/-- Time jets pass under integration on a fixed compact phase interval,
including at the endpoints of the time slab. For a profile `f`, a label `a`, phases `c` and `d`
and a time `t` of `[0, T]`, the derivative of order `i` within `[0, T]` of
`r ↦ ∫ s in c..d, f (r, a, s)` at `t` is the integral over the same interval of the time
derivative of order `i` of `f` at `(t, a, s)`. The commutation of the phase average with time
derivatives is the case `c = 0`, `d = 1`. The proof is an induction on `i` with differentiation
under the integral sign. -/
theorem iteratedDerivWithin_phaseInterval_time (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (c d : ℝ) :
    iteratedDerivWithin i (fun r => ∫ s in c..d, f.val.val.val (r, a, s)) (Icc 0 T) t =
      ∫ s in c..d, (timeJet hT i f).val.val.val (t, a, s) := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    rw [iteratedDerivWithin_succ, timeJet_succ]
    let g := timeJet hT i f
    rw [derivWithin_congr (fun r hr => ih hr) (ih ht)]
    exact (hasDerivWithinAt_phaseInterval ht (profile_phase_time_continuous g a)
      (profile_phase_time_continuous (timeDerivative hT g) a)
      (fun r hr s => profile_phase_time_hasDerivWithinAt hT g a hr s) c d).derivWithin
      (uniqueDiffOn_Icc hT _ ht)

/-- Time jets pass through the normalized phase primitive and its
zero-mean subtraction. For a profile `f`, a label `a`, a phase `s` and a time `t` of `[0, T]`,
the derivative of order `i` within `[0, T]` of the primitive of mean zero in the phase of
`f (r, a, ·)`, evaluated at `s`, is the primitive of mean zero of the time derivative of order
`i` of `f` at `(t, a, ·)`, evaluated at `s`. No hypothesis on the phase mean of `f` is needed.
The proof is an induction on `i` with differentiation under the integral sign. -/
theorem iteratedDerivWithin_phasePrimitive_time (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    iteratedDerivWithin i (fun r => phasePrimitive (fun σ => f.val.val.val (r, a, σ)) s) (Icc 0 T) t =
      phasePrimitive (fun σ => (timeJet hT i f).val.val.val (t, a, σ)) s := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    rw [iteratedDerivWithin_succ, timeJet_succ]
    let g := timeJet hT i f
    rw [derivWithin_congr (fun r hr => ih hr) (ih ht)]
    exact (hasDerivWithinAt_phasePrimitive_time ht (profile_phase_time_continuous g a)
      (profile_phase_time_continuous (timeDerivative hT g) a)
      (fun r hr σ => profile_phase_time_hasDerivWithinAt hT g a hr σ) s).derivWithin
      (uniqueDiffOn_Icc hT _ ht)

/-- The exact phase average in the mean force commutes with time jets: for a profile `f` with
values in `ℝ³` and every `i`, the time derivative of order `i`, at a fixed label and phase, of
the phase average of `f` is the phase average of the time derivative of order `i` of `f`. So
the phase average does not increase the time norms (`timeJetSeminorm_average_le`). The proof
writes the average as the integral over `[0, 1]` and applies
`iteratedDerivWithin_phaseInterval_time`. -/
theorem timeJet_profilePhaseAverage (hT : 0 < T) (i : ℕ) (f : HierarchyTwistedProfile T k Vec3) :
    timeJet hT i (profilePhaseAverage hT f) = profilePhaseAverage hT (timeJet hT i f) := by
  apply HierarchyTwistedProfile.ext
  rintro ⟨t, a, s⟩ hz
  have ht : t ∈ Icc 0 T := hz.1
  rw [timeJet_apply hT i _ ht]
  have hRight : (profilePhaseAverage hT (timeJet hT i f)).val.val.val (t, a, s) =
      phaseMean (fun σ => (timeJet hT i f).val.val.val (t, a, σ)) :=
    HierarchySmoothProfile.profilePhaseAverage_apply hT _ hz
  rw [hRight]
  have hAvg : EqOn (fun r => (profilePhaseAverage hT f).val.val.val (r, a, s))
      (fun r => ∫ σ in (0 : ℝ)..1, f.val.val.val (r, a, σ)) (Icc 0 T) := by
    intro r hr
    exact HierarchySmoothProfile.profilePhaseAverage_apply hT _ ⟨hr, mem_univ _⟩
  rw [iteratedDerivWithin_congr hAvg ht]
  exact iteratedDerivWithin_phaseInterval_time hT f i ht a 0 1

omit [CompleteSpace E] in
/-- A profile that vanishes on the inactive time interval has vanishing
closed-slab jets there, including when the slab starts at the inactive endpoint. Precisely: if
`f` vanishes at every time of `[0, T]` before `t₀`, at every label and phase, then every time
derivative of `f` vanishes at those times too. The oscillatory profiles of a step vanish before
the activation time, and this lemma lets their unweighted time norms be compared with the
weighted ones (`timeJetSeminorm_le_amplitude_of_inactive`). The proof is an induction on the
order: near a time before `t₀` the previous derivative is zero within `[0, T]`. -/
theorem timeJet_zero_of_inactive (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    {t₀ : ℝ} (hi : ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, f.val.val.val (t, x) = 0)
    (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (ht₀ : t < t₀) (x : Vec3 × ℝ) :
    (timeJet hT i f).val.val.val (t, x) = 0 := by
  induction i generalizing t with
  | zero => exact hi t ht ht₀ x
  | succ i ih =>
    rw [timeJet_succ, timeDerivative_apply hT _ ht]
    have he : (fun r => (timeJet hT i f).val.val.val (r, x)) =ᶠ[nhdsWithin t (Icc 0 T)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht₀)] with r hr hr₀
      exact ih hr hr₀
    rw [he.derivWithin_eq (ih ht ht₀)]
    simp

/-- The phase integrals of the profile vanish at each time and label: for every time `t` of
`[0, T]` and every label `a`, the integral of `f (t, a, s)` over a period of the phase `s` is
zero. The oscillatory profiles of the expansion have this property, and it is what makes their
phase primitive periodic. -/
def PhaseMeanZero (f : HierarchyTwistedProfile T k E) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ a : Vec3, phaseMean (fun s => f.val.val.val (t, a, s)) = 0

/-- The time derivatives of a profile with zero phase mean have zero phase mean. -/
theorem PhaseMeanZero.timeJet {f : HierarchyTwistedProfile T k E}
    (hf : PhaseMeanZero f) (hT : 0 < T) (i : ℕ) :
    PhaseMeanZero (timeJet hT i f) := by
  exact phaseMean_timeJet_eq_zero hT f hf i

/-- The primitive of mean zero commutes with translations of the phase: for a continuous
function `f` of period one with zero mean and every `b`, the primitive of mean zero of
`s ↦ f (s + b)` is `s ↦ F (s + b)`, where `F` is the primitive of mean zero of `f`. It gives the
compatibility of the phase primitive of a profile with the lattice. -/
theorem primitive_phaseTranslate {f : ℝ → E} (hf : Continuous f)
    (hper : Function.Periodic f 1) (hzero : phaseMean f = 0) (b : ℝ) :
    phasePrimitive (fun s => f (s + b)) = fun s => phasePrimitive f (s + b) := by
  have hd (s : ℝ) : HasDerivAt (fun r => phasePrimitive f (r + b)) (f (s + b)) s :=
    ((hasDerivAt_phasePrimitive hf (s + b)).scomp s ((hasDerivAt_id s).add_const b)).congr_deriv
      (by simp)
  have h := phasePrimitive_deriv hd (hf.comp (continuous_id.add continuous_const))
  have hm : phaseMean (fun s => phasePrimitive f (s + b)) = 0 := by
    unfold phaseMean
    rw [intervalIntegral.integral_comp_add_right]
    calc
      _ = ∫ s in (0 : ℝ)..1, phasePrimitive f s := by
        simpa only [zero_add, add_comm b (1 : ℝ)] using
          (periodic_phasePrimitive hf hper hzero).intervalIntegral_add_eq b 0
      _ = 0 := phaseMean_phasePrimitive hf
  rw [h]
  funext s
  exact sub_eq_self.mpr hm

omit [CompleteSpace E] in
/-- The primitive of mean zero in the phase of a profile is a smooth function of time, label and
phase on the slab `[0, T] × ℝ³ × ℝ`. -/
theorem phasePrimitive_profile_smooth (hT : 0 < T) (f : HierarchyTwistedProfile T k E) :
    ContDiffOn ℝ ∞ (fun x : HierarchyProfilePoint =>
      phasePrimitive (fun s => f.val.val.val (x.1, x.2.1, s)) x.2.2) (hierarchyProfileSlab T) := by
  let S := Icc (0 : ℝ) T ×ˢ (univ : Set Vec3)
  let F (x : ℝ × Vec3) (s : ℝ) := f.val.val.val (x.1, x.2, s)
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (S ×ˢ (univ : Set ℝ)) :=
    (HierarchySmoothProfile.smooth f.val.val).comp
      (contDiffOn_fst.fst.prodMk (contDiffOn_fst.snd.prodMk contDiffOn_snd))
      (fun _ hz => ⟨hz.1.1, mem_univ _⟩)
  have hP := contDiffOn_phasePrimitive ((convex_Icc (0 : ℝ) T).prod (convex_univ (𝕜 := ℝ)))
    ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hF
  exact hP.comp ((contDiffOn_fst.prodMk contDiffOn_snd.fst).prodMk contDiffOn_snd.snd)
    (fun _ hz => ⟨⟨hz.1, mem_univ _⟩, mem_univ _⟩)

/-- A normalized primitive of a centered profile preserves its period
and the exact lattice twist. For a profile `f` with zero phase mean, `phasePrimitiveProfile hT f hf`
is the profile whose value at `(t, a, s)` is the primitive of mean zero in the phase of
`f (t, a, ·)`, evaluated at `s`. It is smooth, of period one in the phase, and invariant under
the shifts `(a, s) ↦ (a + n, s + k·n)` by lattice vectors `n`, so it is a profile of the same
space. The potential of the divergence correction and the pressures of the transverse equation
are such primitives. -/
def phasePrimitiveProfile (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    (hf : PhaseMeanZero f) : HierarchyTwistedProfile T k E := by
  let F (x : HierarchyProfilePoint) := phasePrimitive (fun s => f.val.val.val (x.1, x.2.1, s)) x.2.2
  let G := HierarchySmoothProfile.ofSmooth F (phasePrimitive_profile_smooth hT f)
  have he {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) : G.val (t, a, s) = F (t, a, s) :=
    HierarchySmoothProfile.ofSmooth_apply _ ⟨ht, mem_univ _⟩
  have hphase {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) : Continuous (fun s => f.val.val.val (t, a, s)) :=
    continuousOn_univ.mp ((profile_phase_time_continuous f a).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩))
  let H := HierarchyPeriodicProfile.ofPeriodicSlices G fun t ht a s => by
    change G.val (t, a, s + 1) = G.val (t, a, s)
    rw [he ht, he ht]
    exact periodic_phasePrimitive (hphase ht a) (HierarchyPeriodicProfile.phasePeriodic f.val t a)
      (hf t ht a) s
  refine ofTwistedSlices H (fun t ht a s m => ?_)
  let d := latticeVector m
  let b := ⟪k, d⟫_ℝ
  change G.val (t, a + d, s + b) = G.val (t, a, s)
  rw [he ht, he ht]
  change phasePrimitive (fun σ => f.val.val.val (t, a + d, σ)) (s + b) =
    phasePrimitive (fun σ => f.val.val.val (t, a, σ)) s
  rw [← congrFun (primitive_phaseTranslate (hphase ht (a + d))
    (HierarchyPeriodicProfile.phasePeriodic f.val t (a + d)) (hf t ht (a + d)) b) s]
  apply congrArg (fun g => phasePrimitive g s)
  funext σ
  exact twistedSlice f t a σ m

/-- The value of `phasePrimitiveProfile hT f hf` at a time `t` of `[0, T]`, a label `a` and a
phase `s` is the primitive of mean zero in the phase of `f (t, a, ·)`, evaluated at `s`. -/
theorem phasePrimitiveProfile_apply (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    (hf : PhaseMeanZero f) {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (phasePrimitiveProfile hT f hf).val.val.val (t, a, s) =
      phasePrimitive (fun σ => f.val.val.val (t, a, σ)) s :=
  HierarchySmoothProfile.ofSmooth_apply (phasePrimitive_profile_smooth hT f) ⟨ht, mem_univ _⟩

/-- The bundled phase primitive commutes with every closed-slab time jet: for a profile `f` with
zero phase mean and every `i`, the time derivative of order `i` of `phasePrimitiveProfile hT f hf`
is the phase primitive of the time derivative of order `i` of `f`, which again has zero phase
mean. So the primitive is bounded in the time norms with its constant without time derivatives
(`timeJetSeminorm_phasePrimitiveProfile_le`). The proof evaluates both sides at a point and
applies `iteratedDerivWithin_phasePrimitive_time`. -/
theorem timeJet_phasePrimitiveProfile (hT : 0 < T) (i : ℕ) (f : HierarchyTwistedProfile T k E)
    (hf : PhaseMeanZero f) :
    timeJet hT i (phasePrimitiveProfile hT f hf) =
      phasePrimitiveProfile hT (timeJet hT i f) (hf.timeJet hT i) := by
  apply HierarchyTwistedProfile.ext
  rintro ⟨t, a, s⟩ hz
  rw [timeJet_apply hT i _ hz.1, phasePrimitiveProfile_apply hT _ _ hz.1]
  have he : EqOn (fun r => (phasePrimitiveProfile hT f hf).val.val.val (r, a, s))
      (fun r => phasePrimitive (fun σ => f.val.val.val (r, a, σ)) s) (Icc 0 T) :=
    fun r hr => phasePrimitiveProfile_apply hT f hf hr a s
  rw [iteratedDerivWithin_congr he hz.1]
  exact iteratedDerivWithin_phasePrimitive_time hT f i hz.1 a s

/-- The primitive of mean zero is bounded in the profile norms: for a profile `f` with zero phase
mean, the supremum norm of order `n` of `phasePrimitiveProfile hT f hf`, with a bounded weight
`τ` in time on a set `A` of times, is at most twice the same norm of `f`. This is the rule for
primitives of Lemma D.1 of the paper, for the profile built here. The proof applies the bound
for primitives of the finite sums of derivative words to the slices multiplied by the weight. -/
theorem boundedWeightSeminorm_phasePrimitiveProfile_le (hT : 0 < T)
    (f : HierarchyTwistedProfile T k E) (hf : PhaseMeanZero f)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {B : ℝ}
    (hτ : ∀ t ∈ A, ‖τ t‖ ≤ B) (ell h : ℝ) (n : ℕ) :
    boundedWeightSeminorm False ell h n hT hA τ hτ (phasePrimitiveProfile hT f hf) ≤
      2 * boundedWeightSeminorm False ell h n hT hA τ hτ f := by
  let F := weightedSlices A τ f
  have hper (t : A) (a : Vec3) : Function.Periodic (fun s => F t (a, s)) 1 := by
    intro s
    exact congrArg (fun v : E => τ t • v) (HierarchyPeriodicProfile.phasePeriodic f.val t a s)
  have hmean (t : A) (a : Vec3) : phaseMean (fun s => F t (a, s)) = 0 := by
    change phaseMean (fun s => τ t • f.val.val.val (t, a, s)) = 0
    rw [phaseMean_const_smul, hf t (hA t.property) a, smul_zero]
  have hN := (hierarchyFiniteWordNorm_phasePrimitive_le
    (fun i => hierarchyMixedDirection ell h i 0) n (weightedSlices_smooth hA τ f) hper hmean
    (fun w _ => hierarchyTwistedMixedWord_bddAbove_weighted hT ell h False w f hA τ hτ)).2
  have he : weightedSlices A τ (phasePrimitiveProfile hT f hf) = fun t (x : Vec3 × ℝ) =>
      phasePrimitive (fun s => F t (x.1, s)) x.2 := by
    funext t x
    change τ t • (phasePrimitiveProfile hT f hf).val.val.val (t, x) =
      phasePrimitive (fun s => τ t • f.val.val.val (t, x.1, s)) x.2
    rw [phasePrimitiveProfile_apply hT f hf (hA t.property)]
    simp only [phasePrimitive, phaseOscillation, phaseMean, intervalIntegral.integral_smul, smul_sub]
  rw [boundedWeightSeminorm_apply, boundedWeightSeminorm_apply, he]
  exact hN

end

end TorusEuler.HierarchyTwistedProfile
