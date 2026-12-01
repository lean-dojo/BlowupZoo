/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalPhaseTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.TruncatedParentAdmissibility
public import Euler.Torus.Hierarchy.ActualNorms
public import Euler.Torus.Hierarchy.ConcreteCompletion
public import Euler.Torus.Hierarchy.LinearRelayBounds
public import Euler.Torus.Launch.FirstWaveHierarchyInput
public import Euler.Torus.Terminal.ProfileTimeDerivatives

/-!
# Phase means and phase primitives of the time derivatives of a profile

A time derivative of a profile with zero phase mean has zero phase mean, at the ends of the time
interval too, and such a profile is bounded by its phase derivative.
`TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_le_phaseDerivative`: if the phase mean of `f`
vanishes at every time of `[0, T]` and every label, the weighted norm of order `n` of `f` is at most
twice that of `∂ₛf`. `TorusEuler.HierarchyTwistedProfile.phaseMean_timeJet_eq_zero` is the first
statement, proved by differentiating under the integral sign. `Euler.Torus.Terminal.TransverseTime`
uses both for the pressure of the transverse solve.

## Motivation

Section 2 of the auxiliary note on terminal smoothness says that the rules of Lemma D.1 of the
paper hold in the norms with time derivatives, with the same costs. For the oscillatory
profiles and their pressures these rules include the bounds (D.5) for the phase mean and for
the primitive in the phase of a profile with zero phase mean. Two things must be checked. Does
a time derivative of a profile with zero phase mean again have zero phase mean, at the two ends
of the time interval too? And is such a profile bounded by its phase derivative in the
weighted norms at every order? This module proves both. The note uses them for the pressure of
the transverse equation, which (5.16) of the paper gives through its phase derivative. The
module serves the auxiliary theorem on terminal smoothness.

## The idea

The phase mean of a profile at a time `t` and a label `a` is its integral over one period of
the phase. The profile is smooth on the closed time interval, so one may differentiate under
the integral sign there, with one-sided derivatives at the ends: the time derivative of the
phase mean is the phase mean of the time derivative. If the phase mean vanishes on the whole
interval, so does the phase mean of every time derivative. A profile with zero phase mean is
the primitive of mean zero of its phase derivative, and the primitive of mean zero of a
function of period one is at most twice its supremum. Label derivatives, phase derivatives and
the weight `1 / γ(t)` commute with the primitive, so the factor two holds in the weighted norm
`‖·‖_[n],γ` at every order.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.phaseDerivative`: the derivative of a
  profile in the phase, at fixed time and label, as a linear map of profiles.
* **lemma** `TorusEuler.HierarchyTwistedProfile.hasDerivWithinAt_phaseMean`: for a profile `f`
  on `[0, T]`, `T > 0`, with values in a Banach space, a label `a` and `t ∈ [0, T]`, the phase
  mean of `f(u, a, ·)` is differentiable in `u` at `t` within `[0, T]`, and its derivative is the
  phase mean of `∂ₜf(t, a, ·)`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.phaseMean_timeJet_eq_zero`: if the phase mean of
  `f` vanishes at every time of `[0, T]` and every label, then so does the phase mean of the
  time derivative of every order of `f`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_le_phaseDerivative`: let `γ` be
  continuous and positive on `[t₀, T]`, `0 ≤ t₀ ≤ T`. If the phase mean of `f` vanishes at every
  time of `[0, T]` and every label, then the weighted norm of order `n` of `f` is at most twice
  the weighted norm of order `n` of its phase derivative: `‖f‖_[n],γ ≤ 2 ‖∂ₛf‖_[n],γ`.

## Relations

The module uses the derivatives of profiles of `Euler.Torus.Terminal.ProfileTimeDerivatives`
(`TorusEuler.HierarchyTwistedProfile.directionDerivative`,
`TorusEuler.HierarchyTwistedProfile.timeJet`), the phase calculus of `Euler.Torus.Phase.Calculus`
(`TorusEuler.phaseMean`, `TorusEuler.phasePrimitive_deriv`), differentiation under the integral
sign `TorusEuler.hasDerivWithinAt_integral_prod_Icc`
(`Euler.Torus.Fourier.TruncatedParentAdmissibility`) and the primitive bound
`TorusEuler.hierarchyFiniteWordNorm_phasePrimitive_le`
(`Euler.Torus.Hierarchy.LinearRelayBounds`), which is the third bound of (D.5). The last lemma is
that bound read for the profile itself. Later use:
`TorusEuler.HierarchyTwistedProfile.TransverseResult.timeJet_bound` bounds the time derivatives
of the pressure of the transverse solve by those of its phase derivative, and
`TorusEuler.HierarchyTwistedProfile.PhaseMeanZero.timeJet` restates the second lemma.

## What stays open

Nothing of interest. The lemmas are about one profile; the bounds for the phase derivative of
the pressure are proved in `Euler.Torus.Terminal.TransverseTime`. The factor two is that of
(D.5).
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "I" => Icc (0 : ℝ) T
local notation "Profile" => HierarchyTwistedProfile T k E

/-- The phase derivative, with time and label held fixed: the linear map that sends a profile
`f(t, a, s)` to the profile `∂ₛf`. It is the derivative of the slab in the direction of the
phase. The bound `amplitudeSeminorm_le_phaseDerivative` and the estimates for the pressure of
the transverse solve are stated with it. -/
abbrev phaseDerivative (hT : 0 < T) : Profile →ₗ[ℝ] Profile :=
  directionDerivative hT (0, 0, 1)

/-- At a time `t ∈ [0, T]`, a label `a` and a phase `s`, the value of the profile
`phaseDerivative hT f` is the ordinary derivative at `s` of the function `r ↦ f(t, a, r)`. -/
theorem phaseDerivative_apply (hT : 0 < T) (f : Profile)
    (t : ℝ) (ht : t ∈ I) (a : Vec3) (s : ℝ) :
    (phaseDerivative hT f).val.val.val (t,a,s) =
      deriv (fun r => f.val.val.val (t,a,r)) s := by
  rw [phaseDerivative, directionDerivative_apply hT _ _ ⟨ht, mem_univ _⟩]
  exact eval_phaseDerivative f ⟨ht, mem_univ _⟩

/-- At a time `t ∈ [0, T]` and a label `a`, the function `r ↦ f(t, a, r)` of the phase is
differentiable at every `s`, with derivative the value of `phaseDerivative hT f` at `(t, a, s)`. -/
theorem hasDerivAt_phaseDerivative (hT : 0 < T) (f : Profile)
    (t : ℝ) (ht : t ∈ I) (a : Vec3) (s : ℝ) :
    HasDerivAt (fun r => f.val.val.val (t,a,r))
      ((phaseDerivative hT f).val.val.val (t,a,s)) s := by
  rw [phaseDerivative_apply hT f t ht a s]
  have hs : ContDiff ℝ ∞ (fun r => f.val.val.val (t,a,r)) :=
    (HierarchySmoothProfile.contDiff_labelPhase_slice f.val.val ht).comp
      (contDiff_const.prodMk contDiff_id)
  exact (hs.differentiable (by simp) s).hasDerivAt

variable [CompleteSpace E]

/-- The normalized phase average commutes with a genuine time derivative
also at the two endpoints. In detail: for a profile `f` on `[0, T]`, `T > 0`, with values in a
Banach space, a label `a` and a time `t ∈ [0, T]`, the function that sends `u` to the phase mean
of `s ↦ f(u, a, s)` has, at `t` and within `[0, T]`, the derivative given by the phase mean of
`s ↦ ∂ₜf(t, a, s)`. `phaseMean_timeJet_eq_zero` iterates this. The proof differentiates under
the integral over one period of the phase, which is allowed because `f` and `∂ₜf` are
continuous on the compact set `[0, T] × [0, 1]`. -/
theorem hasDerivWithinAt_phaseMean (hT : 0 < T) (f : Profile)
    (t : ℝ) (ht : t ∈ I) (a : Vec3) :
    HasDerivWithinAt (fun u => phaseMean (fun s => f.val.val.val (u,a,s)))
      (phaseMean (fun s => (timeDerivative hT f).val.val.val (t,a,s))) I t := by
  let F (u s : ℝ) := f.val.val.val (u,a,s)
  let D (u s : ℝ) := (timeDerivative hT f).val.val.val (u,a,s)
  have hcont (g : Profile) : ContinuousOn (fun p : ℝ × ℝ => g.val.val.val (p.1,a,p.2))
      (I ×ˢ (Icc (0 : ℝ) 1)) :=
    (HierarchySmoothProfile.smooth g.val.val).continuousOn.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hd (u : ℝ) (hu : u ∈ I) (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun r => F r s) (D u s) I u := by
    rw [show D u s = derivWithin (fun r => F r s) I u from timeDerivative_apply hT f hu (a,s)]
    have hslice : ContDiffOn ℝ ∞ (fun r => F r s) I :=
      (HierarchySmoothProfile.smooth f.val.val).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun r hr => ⟨hr, mem_univ (a,s)⟩)
    exact (hslice.differentiableOn (by simp) u hu).hasDerivWithinAt
  have h := hasDerivWithinAt_integral_prod_Icc (F := F) (D := D) isCompact_Icc ht
    (hcont f) (hcont (timeDerivative hT f)) hd
  simpa only [phaseMean, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    F, D] using h

/-- Normalization is preserved by every time jet of a smooth twisted profile. In detail: let `f`
be a profile on `[0, T]`, `T > 0`, with values in a Banach space, whose phase mean vanishes at
every time of `[0, T]` and every label. Then for every `i` the phase mean of the time derivative
of order `i` of `f` vanishes at every time of `[0, T]` and every label. The oscillatory profiles
and pressures of the hierarchy have zero phase mean, and the estimates for their time
derivatives need the same for each derivative
(`TransverseResult.timeJet_bound`, `PhaseMeanZero.timeJet`). The proof is an induction on `i`
with `hasDerivWithinAt_phaseMean`: the derivative of the zero function is zero. -/
theorem phaseMean_timeJet_eq_zero (hT : 0 < T) (f : Profile)
    (hmean : ∀ t ∈ I, ∀ a, phaseMean (fun s => f.val.val.val (t, a, s)) = 0)
    (i : ℕ) (t : ℝ) (ht : t ∈ I) (a : Vec3) :
    phaseMean (fun s => (timeJet hT i f).val.val.val (t,a,s)) = 0 := by
  induction i generalizing t with
  | zero => simpa only [timeJet_zero] using hmean t ht a
  | succ i ih =>
    rw [timeJet_succ]
    let g := timeJet hT i f
    have hd := hasDerivWithinAt_phaseMean hT g t ht a
    have hz : HasDerivWithinAt (fun u => phaseMean (fun s => g.val.val.val (u,a,s)))
        0 I t :=
      (hasDerivWithinAt_const t I (0 : E)).congr (fun u hu => ih u hu) (ih t ht)
    exact (hd.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      (hz.derivWithin (uniqueDiffOn_Icc hT t ht))

/-- A mean-zero profile is controlled by its phase derivative with the unit
period primitive constant, including all label and phase words at the same
positive time weight. In detail: let `γ` be continuous and positive on `[t₀, T]` with
`0 ≤ t₀ ≤ T`, and let `f` be a profile on `[0, T]`, with values in a Banach space, whose phase
mean vanishes at every time of `[0, T]` and every label. Then for all `ℓ`, `h` and `n` the
weighted norm `amplitudeSeminorm` of order `n` of `f`, with the weight `1 / γ(t)` on `[t₀, T]`,
is at most twice that of `phaseDerivative hT f`. This is the third bound of (D.5) of the paper,
`‖∂ₛ⁻¹g‖_[n],γ ≤ C ‖g‖_[n],γ`, with `g = ∂ₛf` and `C = 2`.
`TransverseResult.timeJet_bound` uses it for the time derivatives of the pressure of the
transverse solve. The proof writes each weighted time slice of `f` as the primitive of mean
zero of the slice of `∂ₛf` and applies `hierarchyFiniteWordNorm_phasePrimitive_le`. -/
theorem amplitudeSeminorm_le_phaseDerivative (hT : 0 < T) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T))
    (hγ₀ : ∀ t ∈ Icc t₀ T, 0 < γ t) (ℓ h : ℝ) (n : ℕ) (f : Profile)
    (hmean : ∀ t ∈ I, ∀ a, phaseMean (fun s => f.val.val.val (t, a, s)) = 0) :
    amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hγ₀ f ≤
      2 * amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hγ₀ (phaseDerivative hT f) := by
  let A := Icc t₀ T
  have hA : A ⊆ I := Icc_subset_Icc_left ht₀
  let w (t : ℝ) := (γ t)⁻¹
  let u := weightedSlices A w f
  let du := weightedSlices A w (phaseDerivative hT f)
  have hderiv (t : A) (a : Vec3) (s : ℝ) :
      HasDerivAt (fun z => u t (a,z)) (du t (a,s)) s :=
    (hasDerivAt_phaseDerivative hT f t (hA t.property) a s).const_smul (w t)
  have hper (t : A) (a : Vec3) : Function.Periodic (fun z => u t (a,z)) 1 :=
    fun z => congrArg (fun x : E => w t • x) (HierarchyPeriodicProfile.phasePeriodic f.val t a z)
  have hduper (t : A) (a : Vec3) : Function.Periodic (fun z => du t (a,z)) 1 :=
    fun z => congrArg (fun x : E => w t • x)
      (HierarchyPeriodicProfile.phasePeriodic (phaseDerivative hT f).val t a z)
  have hdu (t : A) := weightedSlices_smooth hA w (phaseDerivative hT f) t
  have hdc (t : A) (a : Vec3) : Continuous (fun z => du t (a,z)) :=
    (hdu t).continuous.comp (continuous_const.prodMk continuous_id)
  have hzero (t : A) (a : Vec3) : phaseMean (fun z => du t (a,z)) = 0 :=
    phaseMean_deriv (hderiv t a) (hdc t a) (hper t a)
  have hbase (t : A) (a : Vec3) : phaseMean (fun z => u t (a,z)) = 0 := by
    change phaseMean (fun z => w t • f.val.val.val (t,a,z)) = 0
    rw [phaseMean_const_smul, hmean t (hA t.property) a, smul_zero]
  have hEq : (fun (t : A) (p : Vec3 × ℝ) => phasePrimitive (fun s => du t (p.1,s)) p.2) = u := by
    funext t p
    rw [phasePrimitive_deriv (hderiv t p.1) (hdc t p.1), phaseOscillation, hbase, sub_zero]
  obtain ⟨B, hB⟩ := inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hγ₀
  have hbound := hierarchyFiniteWordNorm_phasePrimitive_le
    (fun i => hierarchyMixedDirection ℓ h i 0) n hdu hduper hzero
    (fun w _ => hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h False w (phaseDerivative hT f)
      hA (fun t => (γ t)⁻¹) hB)
  rw [amplitudeSeminorm_apply, amplitudeSeminorm_apply]
  rw [hEq] at hbound
  exact hbound.2

end

end TorusEuler.HierarchyTwistedProfile
