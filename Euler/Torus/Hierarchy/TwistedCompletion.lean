/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyTwistedCompletion.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ConcreteCompletion
public import Euler.Torus.Hierarchy.ConcreteMean
public import Euler.Torus.Hierarchy.TwistedProfiles

/-!
# The divergence correction on twisted profiles: lattice twist and reflection

The divergence correction `C[V] = d × Q[V]` of a twisted profile is again a twisted profile.
`TorusEuler.HierarchyTwistedProfile.complete` is this map, `V ↦ C[V - ⟨V⟩]`, for a coframe `G` and a
wave vector `κ` that has no phase and vanishes nowhere on the slab. Its phase average is zero when
`G` has no phase either, and by
`TorusEuler.HierarchyTwistedProfile.complete_reflectionOdd_of_phaseMean_zero` it is odd under
`(a, s) ↦ (-a, -s)` when `G` and `κ` are even and `V` is odd with zero average.
`Euler.Torus.Hierarchy.PhysicalSolvers` takes it as the completion of its solvers.

## Motivation

The divergence correction `C[V] = d × Q[V]` of (3.5) (Section 3.1 of the paper) is built from a
primitive in the phase and a derivative in the label. Does it stay in the class of profiles in
which the expansion is computed, and does it keep the symmetry that makes the new velocity odd?
The paper evaluates the oscillatory profiles on one label cell and extends them (after (3.1)),
and it notes that the construction is symmetric under `(a, s) ↦ (-a, -s)` (Section 5.5, before
Proposition 5.4). In Lean a profile is a function on the lift that is invariant under
`(a, s) ↦ (a + n, s + k·n)` for `n ∈ ℤ³`. This module proves that the correction preserves this
invariance, has zero phase average, and is odd under the reflection when its input is. This
gives the third solver of the recursion of the expansion, next to the mean solve and the
transverse solve, and one step of the oddness of the new velocity. Theorem 1.1 asserts that the
solution is odd, so the symmetry has to be kept at every step.

## The idea

The potential `Q[V] = -∂ₛ⁻¹ (κ × V)/|κ|²` is computed at a fixed time and label from the
function `s ↦ V(t, a, s)`. A translation of the label by `n` goes with a translation of the
phase by `k·n`. The wave vector `κ` has no phase and is periodic in the label, and the
primitive of mean zero of a translated function is the translated primitive, because a
primitive of mean zero is unique. So `Q[V]` is invariant under the twisted translations, and so
are its label derivatives and the curl formed with a periodic coframe. For the reflection,
the potential of the phase line `s ↦ -V(-s)` is `s ↦ Q[V](-s)`: the two signs cancel, so the
potential of an odd profile is even. A label derivative of an even profile is odd, so `C[V]`
is odd when the coframe and the wave vector are even, which holds over an odd parent.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.complete`: the divergence correction as a
  map of twisted profiles, `V ↦ C[V - ⟨V⟩]`, for a coframe `G` and a wave vector `κ` that has no
  phase and vanishes nowhere.
* **lemma** `TorusEuler.HierarchyTwistedProfile.twistedPeriodic_complete`: for every twisted
  profile `V`, the correction of period one is invariant under every twisted lattice
  translation.
* **lemma** `TorusEuler.HierarchyTwistedProfile.complete_val_val_of_phaseMean_zero`: if the phase
  average of `V` is zero, the correction is `C[V]` itself
  (`TorusEuler.HierarchySmoothProfile.profileCompletion`).
* **lemma** `TorusEuler.HierarchyTwistedProfile.average_complete`: if `G` and `κ` have no phase,
  the correction of every twisted profile has zero phase average.
* **lemma** `TorusEuler.HierarchyTwistedProfile.complete_reflectionOdd_of_phaseMean_zero`: if `G`
  and `κ` are even under `(a, s) ↦ (-a, -s)` and `V` is odd with zero phase average, then the
  correction of `V` is odd.
* **lemma** `TorusEuler.HierarchySmoothProfile.profileCompletion_reflectionOdd`: the same for
  smooth profiles on the slab, from
  `TorusEuler.HierarchySmoothProfile.profileWavePotential_reflectionEven` (the potential of an odd
  profile is even) and `TorusEuler.HierarchySmoothProfile.profileSlowCurl_reflectionOdd` (the
  label curl of an even potential is odd).
* **lemma** `TorusEuler.wavePotential_neg_reflected`: for a continuous `V` of period one and mean
  zero, the potential of `s ↦ -V(-s)` is `s ↦ Q[V](-s)`.

## Relations

The potential of one phase line is `TorusEuler.wavePotential` (`Euler.Torus.Phase.WaveCompletion`).
The correction on smooth profiles and on profiles of period one, with the divergence identities
of (3.6), is in `Euler.Torus.Hierarchy.ConcreteCompletion`
(`TorusEuler.HierarchyPeriodicProfile.complete`). The twisted profiles and the reflection are in
`Euler.Torus.Hierarchy.TwistedProfiles`. `average_complete` is the twisted form of
`TorusEuler.HierarchyPeriodicProfile.average_complete`.

`complete` is the completion of the solvers over a parent
(`TorusEuler.HierarchyTwistedProfile.physicalSolvers` in `Euler.Torus.Hierarchy.PhysicalSolvers`).
`complete_val_val_of_phaseMean_zero` is used wherever a formula for `C[V_p]` is needed:
`Euler.Torus.Hierarchy.TwistedSourceCancellation`, `Euler.Torus.Hierarchy.TwistedRelayBounds`,
`Euler.Torus.Hierarchy.PhysicalSupport`, `Euler.Torus.Hierarchy.PhysicalGraph` and the leading
waves in `Euler.Torus.Launch.LaterWaveHierarchyInput`. The oddness is used in
`Euler.Torus.Hierarchy.PhysicalApproximation` and for the leading wave.

## What stays open

No estimate is proved here: the bound (5.31) of Lemma 5.5 for `C[V]` is in
`Euler.Torus.Hierarchy.TwistedRelayBounds`. That the coframe and the wave vector of a parent are
even is a hypothesis, supplied from the oddness of the parent. The oddness of the whole
expansion needs in addition the parity of the mean solve and of the transverse solve, which are
in other modules.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace Interval

namespace TorusEuler

private theorem wavePotential_translate_phase (κ : Vec3) {V : ℝ → Vec3}
    (hV : Continuous V) (hper : Function.Periodic V 1) (hmean : phaseMean V = 0) (b : ℝ) :
    wavePotential κ (fun s => V (s + b)) = fun s => wavePotential κ V (s + b) := by
  let I (s : ℝ) := (-(‖κ‖ ^ 2)⁻¹) • cross3 κ (V (s + b))
  have hI : Continuous I := by
    change Continuous (fun s => (-(‖κ‖ ^ 2)⁻¹) • cross3Left κ (V (s + b)))
    exact ((cross3Left κ).continuous.comp (hV.comp (continuous_id.add continuous_const))).const_smul
      (-(‖κ‖ ^ 2)⁻¹ : ℝ)
  have hD (s : ℝ) : HasDerivAt (fun r => wavePotential κ V (r + b)) (I s) s :=
    ((hasDerivAt_wavePotential κ hV (s + b)).scomp s ((hasDerivAt_id s).add_const b))
      |>.congr_deriv (by simp [I])
  have hQm : phaseMean (fun s => wavePotential κ V (s + b)) = 0 := by
    calc
      _ = phaseMean (wavePotential κ V) := by
        unfold phaseMean
        rw [intervalIntegral.integral_comp_add_right]
        simpa only [zero_add, add_comm (1 : ℝ) b] using
          (periodic_wavePotential κ hV hper hmean).intervalIntegral_add_eq b 0
      _ = 0 := phaseMean_wavePotential κ hV
  change phasePrimitive I = _
  rw [phasePrimitive_deriv hD hI]
  funext s
  exact sub_eq_self.mpr hQm

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3}

private theorem phaseMean_centered_twisted (hT : 0 < T) (V : HierarchyTwistedProfile T k Vec3)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) :
    phaseMean (fun r => (V - profilePhaseAverage hT V).val.val.val (t, a, r)) = 0 := by
  let V₀ := V - profilePhaseAverage hT V
  have hid := congrArg Subtype.val
    (HierarchyPeriodicProfile.profilePhaseAverage_idempotent hT V.val)
  change HierarchySmoothProfile.profilePhaseAverage hT
    (HierarchySmoothProfile.profilePhaseAverage hT V.val.val) =
      HierarchySmoothProfile.profilePhaseAverage hT V.val.val at hid
  have hz : HierarchySmoothProfile.profilePhaseAverage hT V₀.val.val = 0 := by
    change HierarchySmoothProfile.profilePhaseAverage hT
      (V.val.val - HierarchySmoothProfile.profilePhaseAverage hT V.val.val) = 0
    rw [map_sub, hid, sub_self]
  have hpt : (t, a, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  change phaseMean (fun r => V₀.val.val.val (t, a, r)) = 0
  rw [← HierarchySmoothProfile.profilePhaseAverage_apply hT V₀.val.val hpt, hz]
  rfl

/-- The periodic completion preserves the lattice twist of the profile: for `T > 0`, twisted
profiles `G`, `κ`, `V` with `κ` independent of the phase and nowhere zero on the slab, and every
`n ∈ ℤ³`, the divergence correction of `V` is invariant under
`(a, s) ↦ (a + n, s + k·n)`. So the correction is again a twisted profile, which the definition
`complete` below needs. The proof shows the invariance of the potential, using that the
primitive of mean zero of a translated phase line is the translated primitive, and then
differentiates in the label. -/
theorem twistedPeriodic_complete (hT : 0 < T)
    (G : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)) (κ V : HierarchyTwistedProfile T k Vec3)
    (hκPhase : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0) (n : Fin 3 → ℤ) :
    Function.Periodic (HierarchyPeriodicProfile.complete hT G.val κ.val hκ V.val).val.val
      (hierarchyLatticeShift k n) := by
  let V₀ := V - profilePhaseAverage hT V
  let Q := HierarchySmoothProfile.profileWavePotential hT κ.val.val hκ V₀.val.val
  let C := HierarchySmoothProfile.profileSlowCurl hT G.val.val Q
  change Function.Periodic C.val (hierarchyLatticeShift k n)
  intro x
  by_cases hx : x ∈ hierarchyProfileSlab T
  · rcases x with ⟨t, a, s⟩
    have ht : t ∈ Icc 0 T := hx.1
    let d := latticeVector n
    let c := ⟪k, d⟫_ℝ
    -- the potential is invariant under the twisted translation
    have hQtw (a : Vec3) (s : ℝ) : Q.val (t, a + d, s + c) = Q.val (t, a, s) := by
      have hpt : (t, a + d, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
      have hκtw : κ.val.val.val (t, a + d, 0) = κ.val.val.val (t, a, 0) := by
        rw [← hκPhase _ hpt c]
        simpa only [zero_add] using twistedSlice κ t a 0 n
      let w := fun r => V₀.val.val.val (t, a + d, r)
      have hW : Continuous w :=
        (HierarchySmoothProfile.contDiff_labelPhase_slice V₀.val.val ht).continuous.comp
          (continuous_const.prodMk continuous_id)
      have hTranslate := congrFun
        (wavePotential_translate_phase (κ.val.val.val (t, a + d, 0)) hW
          (HierarchyPeriodicProfile.phasePeriodic V₀.val t (a + d))
          (phaseMean_centered_twisted hT V ht (a + d)) c) s
      change (HierarchySmoothProfile.profileWavePotential hT κ.val.val hκ V₀.val.val).val
        (t, a + d, s + c) = _
      rw [HierarchySmoothProfile.profileWavePotential_apply hT κ.val.val hκ V₀.val.val ht,
        show Q.val (t, a, s) = _ from
          HierarchySmoothProfile.profileWavePotential_apply hT κ.val.val hκ V₀.val.val ht a s,
        ← hTranslate, hκtw]
      exact congrArg (fun f => wavePotential (κ.val.val.val (t, a, 0)) f s)
        (funext fun r => twistedSlice V₀ t a r n)
    -- hence so is its derivative in the label
    have hD : fderiv ℝ (fun b => Q.val (t, b, s + c)) (a + d) =
        fderiv ℝ (fun b => Q.val (t, b, s)) a := by
      rw [← fderiv_comp_add_right d]
      exact congrArg (fun f : Vec3 → Vec3 => fderiv ℝ f a) (funext fun b => hQtw b s)
    -- and the curl formed with the coframe, which is invariant too
    rw [add_hierarchyLatticeShift]
    change (HierarchySmoothProfile.profileSlowCurl hT G.val.val Q).val (t, a + d, s + c) =
      (HierarchySmoothProfile.profileSlowCurl hT G.val.val Q).val (t, a, s)
    rw [HierarchySmoothProfile.profileSlowCurl_apply hT G.val.val Q ht,
      HierarchySmoothProfile.profileSlowCurl_apply hT G.val.val Q ht,
      hD, twistedSlice G t a s n]
  · rw [HierarchySmoothProfile.eq_zero_outside C
      (fun h => hx (add_hierarchyLatticeShift_mem_slab.mp h)),
      HierarchySmoothProfile.eq_zero_outside C hx]

end HierarchyTwistedProfile

end TorusEuler

namespace TorusEuler

noncomputable section

private theorem phaseMean_wavePotential_reflect (κ : Vec3) {V : ℝ → Vec3} (hV : Continuous V)
    (hper : Function.Periodic V 1) (hmean : phaseMean V = 0) :
    phaseMean (fun s => wavePotential κ V (-s)) = 0 := by
  have hp := periodic_wavePotential κ hV hper hmean
  calc
    phaseMean (fun s => wavePotential κ V (-s)) = phaseMean (wavePotential κ V) := by
      unfold phaseMean
      rw [intervalIntegral.integral_comp_neg, neg_zero]
      simpa only [neg_add_cancel, zero_add] using hp.intervalIntegral_add_eq (-1) 0
    _ = 0 := phaseMean_wavePotential κ hV

/-- The normalized potential of the reversed, negated velocity is the
reversed potential of the original velocity: for a wave vector `κ` and a continuous `V` of
period one with mean zero, the potential of `s ↦ -V(-s)` is `s ↦ Q[V](-s)`. This is the step
that makes the potential of an odd profile even. Both sides have mean zero and the same
derivative, and a primitive of mean zero is unique. -/
theorem wavePotential_neg_reflected (κ : Vec3) {V : ℝ → Vec3} (hV : Continuous V)
    (hper : Function.Periodic V 1) (hmean : phaseMean V = 0) :
    wavePotential κ (fun s => -V (-s)) = fun s => wavePotential κ V (-s) := by
  let D (s : ℝ) := (-(‖κ‖ ^ 2)⁻¹) • cross3 κ (-V (-s))
  have hD : Continuous D := by
    change Continuous (fun s => (-(‖κ‖ ^ 2)⁻¹) • cross3Left κ (-V (-s)))
    exact ((cross3Left κ).continuous.comp (hV.comp continuous_neg).neg).const_smul (-(‖κ‖ ^ 2)⁻¹)
  have hder (s : ℝ) : HasDerivAt (fun r => wavePotential κ V (-r)) (D s) s := by
    refine ((hasDerivAt_wavePotential κ hV (-s)).scomp s (hasDerivAt_neg' s)).congr_deriv ?_
    simp only [D, ← cross3Left_apply, map_neg, neg_one_smul, smul_neg]
  change phasePrimitive D = _
  rw [phasePrimitive_deriv hder hD]
  funext s
  exact sub_eq_self.mpr (phaseMean_wavePotential_reflect κ hV hper hmean)

namespace HierarchySmoothProfile

variable {T : ℝ}

local notation "VP" => HierarchySmoothProfile T Vec3
local notation "VPmap" => HierarchySmoothProfile T (Vec3 →L[ℝ] Vec3)

private theorem localReflectionParity_of_onSlab (sign : ℝ) (f : VP)
    (hf : ∀ x ∈ hierarchyProfileSlab T,
      f.val (hierarchyProfileReflection x) = sign • f.val x) :
    HierarchyProfileReflectionParity sign f.val := by
  intro x
  by_cases hx : x ∈ hierarchyProfileSlab T
  · exact hf x hx
  · rw [eq_zero_outside f (fun h => hx (hierarchyProfileReflection_mem_slab.mp h)),
      eq_zero_outside f hx, smul_zero]

/-- The phase primitive reverses the joint reflection sign of the odd input. -/
theorem profileWavePotential_reflectionEven (hT : 0 < T) (κ V : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0)
    (hκeven : HierarchyProfileReflectionParity 1 κ.val)
    (hVodd : HierarchyProfileReflectionParity (-1) V.val)
    (hper : ∀ t ∈ Icc 0 T, ∀ a, Function.Periodic (fun s => V.val (t, a, s)) 1)
    (hmean : ∀ t ∈ Icc 0 T, ∀ a, phaseMean (fun s => V.val (t, a, s)) = 0) :
    HierarchyProfileReflectionParity 1 (profileWavePotential hT κ hκ V).val := by
  apply localReflectionParity_of_onSlab
  rintro ⟨t, a, s⟩ hx
  have ht : t ∈ Icc 0 T := hx.1
  have hk : κ.val (t, -a, 0) = κ.val (t, a, 0) := by
    simpa only [hierarchyProfileReflection_apply, neg_zero, one_smul] using hκeven (t, a, 0)
  have hV : (fun r => V.val (t, -a, r)) = fun r => -V.val (t, a, -r) := by
    funext r
    simpa only [hierarchyProfileReflection_apply, neg_neg, neg_one_smul] using hVodd (t, a, -r)
  have hVc : Continuous (fun r => V.val (t, a, r)) :=
    (contDiff_labelPhase_slice V ht).continuous.comp (continuous_const.prodMk continuous_id)
  simp only [hierarchyProfileReflection_apply, profileWavePotential_apply hT κ hκ V ht, one_smul]
  rw [hk, hV, wavePotential_neg_reflected _ hVc (hper t ht a) (hmean t ht a)]
  simp only [neg_neg]

/-- A label derivative reverses the joint reflection sign of the even potential. -/
theorem profileSlowCurl_reflectionOdd (hT : 0 < T) (G : VPmap) (Q : VP)
    (hGeven : HierarchyProfileReflectionParity 1 G.val)
    (hQeven : HierarchyProfileReflectionParity 1 Q.val) :
    HierarchyProfileReflectionParity (-1) (profileSlowCurl hT G Q).val := by
  apply localReflectionParity_of_onSlab
  rintro ⟨t, a, s⟩ hx
  have ht : t ∈ Icc 0 T := hx.1
  have hG : G.val (t, -a, -s) = G.val (t, a, s) := by
    simpa only [hierarchyProfileReflection_apply, one_smul] using hGeven (t, a, s)
  have hQ : fderiv ℝ (fun b => Q.val (t, b, -s)) (-a) =
      -fderiv ℝ (fun b => Q.val (t, b, s)) a := by
    apply ContinuousLinearMap.ext
    intro v
    rw [neg_apply, ← profileLabelDerivative Q ht (-a) v (-s),
      ← profileLabelDerivative Q ht a v s]
    simpa only [hierarchyProfileReflection_apply, neg_one_smul] using
      (fderivWithin_hierarchyProfileReflection_of_reversed hT Q hQeven hx
        (d := (0, v, 0)) (by simp))
  simp only [hierarchyProfileReflection_apply, profileSlowCurl_apply hT G Q ht]
  rw [hG, hQ, neg_comp]
  change curlOfDerivativeCLM (-_) = (-1 : ℝ) • curlOfDerivativeCLM _
  rw [map_neg, neg_one_smul]

/-- The actual divergence correction is odd under joint label-phase
reflection when the coframe and covector are even and the input is odd. In detail: let `G` and
`κ` be smooth profiles on the slab that are even under `(a, s) ↦ (-a, -s)`, with `κ` nowhere
zero, and let `V` be odd under this reflection, of period one and of mean zero in the phase.
Then `C[V]` is odd. Over an odd parent the coframe and the wave vector are even, so each
divergence correction of the expansion has the symmetry of its oscillation, which is one step
of the oddness of the new velocity. The proof composes `profileWavePotential_reflectionEven`
with `profileSlowCurl_reflectionOdd`. -/
theorem profileCompletion_reflectionOdd (hT : 0 < T) (G : VPmap) (κ V : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0)
    (hGeven : HierarchyProfileReflectionParity 1 G.val)
    (hκeven : HierarchyProfileReflectionParity 1 κ.val)
    (hVodd : HierarchyProfileReflectionParity (-1) V.val)
    (hper : ∀ t ∈ Icc 0 T, ∀ a, Function.Periodic (fun s => V.val (t, a, s)) 1)
    (hmean : ∀ t ∈ Icc 0 T, ∀ a, phaseMean (fun s => V.val (t, a, s)) = 0) :
    HierarchyProfileReflectionParity (-1) (profileCompletion hT G κ hκ V).val :=
  profileSlowCurl_reflectionOdd hT G _ hGeven
    (profileWavePotential_reflectionEven hT κ V hκ hκeven hVodd hper hmean)

end HierarchySmoothProfile

namespace HierarchyPeriodicProfile

/-- The periodic completion on admissible zero-mean odd input preserves oddness. -/
theorem complete_reflectionOdd_of_phaseMean_zero {T : ℝ} (hT : 0 < T)
    (G : HierarchyPeriodicProfile T (Vec3 →L[ℝ] Vec3)) (κ V : HierarchyPeriodicProfile T Vec3)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val (t, a, 0) ≠ 0)
    (hGeven : HierarchyProfileReflectionParity 1 G.val.val)
    (hκeven : HierarchyProfileReflectionParity 1 κ.val.val)
    (hVodd : HierarchyProfileReflectionParity (-1) V.val.val)
    (hVmean : profilePhaseAverage hT V = 0) :
    HierarchyProfileReflectionParity (-1) (complete hT G κ hκ V).val.val := by
  rw [complete_val_of_phaseMean_zero hT G κ hκ V hVmean]
  apply HierarchySmoothProfile.profileCompletion_reflectionOdd hT G.val κ.val V.val hκ
    hGeven hκeven hVodd (fun t _ a => phasePeriodic V t a)
  intro t ht a
  have hx : (t, a, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  have hzero := congrArg (fun f : HierarchyPeriodicProfile T Vec3 => f.val.val (t, a, 0)) hVmean
  change (HierarchySmoothProfile.profilePhaseAverage hT V.val).val (t, a, 0) = 0 at hzero
  rwa [HierarchySmoothProfile.profilePhaseAverage_apply hT V.val hx] at hzero

end HierarchyPeriodicProfile

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "VPmap" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

/-- The same periodic curl completion, restricted to the lattice-compatible
profiles of the finite hierarchy. For twisted profiles `G` and `κ`, with `κ` independent of the
phase and nowhere zero on the slab, it sends a twisted profile `V` to the divergence correction
`C[V - ⟨V⟩]`, where `⟨V⟩` is the phase average; on profiles of zero average it is `C[V]` of
(3.5). It is the completion of the solvers of the expansion over a parent, which sets
`C_p = C[V_p]` at each level. -/
def complete (hT : 0 < T) (G : VPmap) (κ : VP)
    (hκPhase : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0) (V : VP) : VP :=
  ⟨HierarchyPeriodicProfile.complete hT G.val κ.val hκ V.val,
    fun n => twistedPeriodic_complete hT G κ V hκPhase hκ n⟩

/-- The profile of period one under the twisted completion is the completion of profiles of
period one, `HierarchyPeriodicProfile.complete`. -/
@[simp] theorem complete_val (hT : 0 < T) (G : VPmap) (κ : VP)
    (hκPhase : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0) (V : VP) :
    (complete hT G κ hκPhase hκ V).val =
      HierarchyPeriodicProfile.complete hT G.val κ.val hκ V.val := rfl

/-- On a twisted profile `V` with zero phase average the completion is the divergence correction
`C[V]` itself: its smooth profile is `HierarchySmoothProfile.profileCompletion` of `V`. The
oscillations `V_p` of the expansion have zero phase average, so this gives the formula for
`C_p = C[V_p]` that the support, symmetry and bound statements use. -/
theorem complete_val_val_of_phaseMean_zero (hT : 0 < T) (G : VPmap) (κ : VP)
    (hκPhase : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0) (V : VP)
    (hVmean : profilePhaseAverage hT V = 0) :
    (complete hT G κ hκPhase hκ V).val.val =
      HierarchySmoothProfile.profileCompletion hT G.val.val κ.val.val hκ V.val.val :=
  HierarchyPeriodicProfile.complete_val_of_phaseMean_zero hT G.val κ.val hκ V.val
    (congrArg Subtype.val hVmean)

/-- The lattice-compatible correction has zero phase average.
This supplies the completion law of the finite solver. In detail: if the coframe `G` and the
wave vector `κ` do not depend on the phase and `κ` vanishes nowhere on the slab, then the phase
average of the completion of every twisted profile `V` is zero. This is the field
`average_complete` that `FiniteHierarchySolvers` asks of a completion; in the paper it is the
statement that `C[V]` has zero phase mean. It follows from the same fact for profiles of period
one. -/
theorem average_complete (hT : 0 < T) (G M : VPmap) (κ : VP)
    (hGPhase : HierarchyPeriodicProfile.PhaseIndependent G.val.val)
    (hκPhase : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0) (V : VP) :
    (twistedHierarchyOperators hT G M κ).average (complete hT G κ hκPhase hκ V) = 0 :=
  Subtype.ext (HierarchyPeriodicProfile.average_complete hT G.val M.val κ.val hGPhase hκ V.val)

/-- The completed transverse profile retains joint oddness under the
even coframe and covector of an odd parent. In detail: let `G` and `κ` be even under
`(a, s) ↦ (-a, -s)`, with `κ` independent of the phase and nowhere zero, and let the twisted
profile `V` be odd under this reflection with zero phase average. Then the completion of `V` is
odd. With the parity of the two solves this gives the oddness of every `C_p`, a part of the
symmetry clause of Proposition 5.4 of the paper. It is the statement for profiles of period one,
applied to the underlying profiles. -/
theorem complete_reflectionOdd_of_phaseMean_zero (hT : 0 < T) (G : VPmap) (κ : VP)
    (hκPhase : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0) (V : VP)
    (hGeven : HierarchyProfileReflectionParity 1 G.val.val.val)
    (hκeven : HierarchyProfileReflectionParity 1 κ.val.val.val)
    (hVodd : HierarchyProfileReflectionParity (-1) V.val.val.val)
    (hVmean : profilePhaseAverage hT V = 0) :
    HierarchyProfileReflectionParity (-1) (complete hT G κ hκPhase hκ V).val.val.val :=
  HierarchyPeriodicProfile.complete_reflectionOdd_of_phaseMean_zero hT G.val κ.val V.val
    hκ hGeven hκeven hVodd (congrArg Subtype.val hVmean)

end HierarchyTwistedProfile

end

end TorusEuler
