/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalHierarchyLinearTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.TwistedFastSourceBounds
public import Euler.Torus.Terminal.HierarchyPhaseTime
public import Euler.Torus.Terminal.TimeLeibniz

/-!
# The rules of the profile norms with time derivatives: the linear operations

The norms of a profile with time derivatives, `Σ_{i ≤ q} (Tⁱ/i!) N(∂ₜⁱ f)`, obey the rules of the
norms `N` without them, with the same constants.
`TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_scaledProfileDerivative_le`: the time norm at
the order `n` of a label or phase derivative, scaled by `ℓ` or `h`, is at most the time norm of the
profile at the order `n + 1`. Products with a weight in time on one factor, the phase average and
the phase primitive are treated too. `Euler.Torus.Terminal.HierarchyNonlinearTime`,
`Euler.Torus.Terminal.HierarchyRelayTime` and `Euler.Torus.Terminal.HierarchySourceTime` use these
rules.

## Motivation

Lemma D.1 of the paper gives the rules for the norms `‖·‖_[n]` and `‖·‖_[n],γ` of profiles: a
label or phase derivative costs one order, a product costs a constant, and the phase average
and the primitive of mean zero are bounded. Section 2 of the auxiliary note uses the norms
`J_q(f) = Σ_{i ≤ q} Tⁱ ‖∂ₜⁱ f‖ / i!`, with time derivatives at a fixed label and phase, and says
that Lemma D.1 holds for them with the same costs. Does it? This module proves it for the linear
operations and for products with a coefficient. These rules are the tools of the time estimates
for the expansion, in the proof of the auxiliary theorem on terminal smoothness.

## The idea

A derivative in a label or phase direction, the phase average and the primitive of mean zero
all commute with time derivatives at a fixed label and phase. So the rule of Lemma D.1 holds
for each time derivative of a profile with its original constant, and multiplying by the
weights `Tⁱ / i!` and summing over `i ≤ q` gives the rule for `J_q`. For a product, the Leibniz
rule in time gives a binomial sum, and the weights `Tⁱ / i!` turn it into a convolution, so
`J_q` of a product is at most the spatial constant times the product of the two `J_q`. A weight
in time, such as the reciprocal `1/γ` of the size of the seed, is not differentiated: it
multiplies each time derivative afterwards, and in a product it is placed on one factor. A
profile that vanishes before the activation time has time derivatives that vanish there, so its
norm on the whole time interval is at most its weighted norm from the activation time on, when
`γ ≤ 1`.

## Main results

* **definition** `HierarchyTwistedProfile.scaledProfileDerivative`: the derivative of a profile
  in one of the three label directions multiplied by the label length `ℓ`, or in the phase
  multiplied by the phase length `h`.
* **lemma** `HierarchyTwistedProfile.timeJetSeminorm_scaledProfileDerivative_le`: `J_q` at the
  order `n` of a scaled derivative is at most `J_q` at the order `n + 1` of the profile, for
  every weight in time.
* **lemma** `HierarchyTwistedProfile.timeJetSeminorm_pointwiseBilinear_weighted_le` and
  `HierarchyTwistedProfile.timeJetSeminorm_applyField_weighted_le`: `J_q` with a weight of a
  product, or of a matrix profile applied to a profile, is at most
  `terminalHierarchyProductCost` times the unweighted `J_q` of the first factor times the
  weighted `J_q` of the second.
* **lemma** `HierarchyTwistedProfile.timeJetSeminorm_phasePrimitiveProfile_le`: the primitive of
  mean zero in the phase of a profile with zero phase mean costs the factor `2`.
* **lemma** `HierarchyTwistedProfile.timeJetSeminorm_average_le`: the phase average does not
  increase `J_q`.
* **lemma** `HierarchyTwistedProfile.timeJetSeminorm_le_amplitude_of_inactive`: for a profile
  that vanishes before `t₀` and a weight `γ ≤ 1` on `[t₀, T]`, the unweighted `J_q` is at most
  the `J_q` weighted by `1/γ`.

## Relations

The norms are `HierarchyTwistedProfile.timeJetSeminorm` built on the norms
`boundedWeightSeminorm`, `unweightedSeminorm` and `amplitudeSeminorm` of
`Euler.Torus.Hierarchy.ActualNorms`. The rules without time derivatives are
`TorusEuler.hierarchyFiniteWordNorm_constDerivative_le`,
`HierarchyTwistedProfile.boundedWeightSeminorm_bilinear_le`,
`HierarchyTwistedProfile.boundedWeightSeminorm_average_le` and
`HierarchyTwistedProfile.unweightedSeminorm_le_amplitudeSeminorm_of_inactive`
(`Euler.Torus.Hierarchy`). The passage to time norms uses
`HierarchyTwistedProfile.timeJetSeminorm_le_of_jetwise_le` and
`HierarchyTwistedProfile.timeJetSeminorm_pointwiseBilinear_le`, and the commutation of time
derivatives with the phase operations is in `Euler.Torus.Terminal.HierarchyPhaseTime`. The rules
are used for the advection terms (`Euler.Torus.Terminal.HierarchyNonlinearTime`), for the
divergence correction and the relay term (`Euler.Torus.Terminal.HierarchyRelayTime`) and for
the sources (`Euler.Torus.Terminal.HierarchySourceTime`).

## What stays open

Nothing is assumed about the profiles beyond what the statements say. The quadratic terms of
the expansion and the two inverses are not treated here. The constants are those of the rules
without time derivatives and are not sharp.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- One of the three scaled label directions or the scaled independent phase direction. For
`i = 0, 1, 2` the operator is the derivative of a profile in the label coordinate `i` multiplied
by the label length `ell`, and for `i = 3` it is the derivative in the phase multiplied by the
phase length `h`. These are the derivatives that the norms of Appendix D of the paper measure.
The advection terms and the divergence correction are written with them, so that their bounds
in the time norms follow from the rules of this module. -/
abbrev scaledProfileDerivative (hT : 0 < T) (ell h : ℝ) (i : Fin 4) :
    HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k E :=
  directionDerivative hT (0, hierarchyMixedDirection ell h i 0)

/-- The value of a scaled derivative of a profile at a time `t` of `[0, T]` is the derivative of
the slice of the profile at the time `t`, as a function of label and phase, in the scaled
direction `i`. -/
theorem scaledProfileDerivative_apply (hT : 0 < T) (ell h : ℝ) (i : Fin 4)
    (f : HierarchyTwistedProfile T k E) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
    (scaledProfileDerivative hT ell h i f).val.val.val (t, x) =
      phaseDirectionalDerivative (hierarchyMixedDirection ell h i)
        (fun y => f.val.val.val (t, y)) x := by
  have hx : (t, x) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  rw [scaledProfileDerivative, directionDerivative_apply hT _ _ hx]
  have hf := ((HierarchySmoothProfile.smooth f.val.val).differentiableOn (by simp)
    (t, x) hx).hasFDerivWithinAt
  let I := ContinuousLinearMap.inr ℝ ℝ (Vec3 × ℝ)
  have hi : HasFDerivAt (fun y : Vec3 × ℝ => (t,y)) I x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hslice : fderiv ℝ (fun y => f.val.val.val (t,y)) x =
      (fderivWithin ℝ f.val.val.val (hierarchyProfileSlab T) (t,x)).comp I :=
    (hf.comp_hasFDerivAt x hi (Filter.Eventually.of_forall fun _ => ⟨ht, mem_univ _⟩)).fderiv
  rw [phaseDirectionalDerivative, hslice]
  rfl

/-- Time derivatives at a fixed label and phase commute with the scaled label and phase
derivatives: the time derivative of order `j` of a scaled derivative of a profile is the scaled
derivative of its time derivative of order `j`. -/
theorem timeJet_scaledProfileDerivative (hT : 0 < T) (j : ℕ) (ell h : ℝ) (i : Fin 4)
    (f : HierarchyTwistedProfile T k E) :
    timeJet hT j (scaledProfileDerivative hT ell h i f) =
      scaledProfileDerivative hT ell h i (timeJet hT j f) :=
  timeJet_directionDerivative hT j _ f

/-- A scaled derivative costs one order: the norm of order `n` of a scaled label or phase
derivative of a profile, with a bounded weight `τ` in time on a set `A` of times, is at most the
norm of order `n + 1` of the profile with the same weight. This is the rule for derivatives of
Lemma D.1 of the paper, without time derivatives. -/
theorem boundedWeightSeminorm_scaledProfileDerivative_le (holder : Prop)
    (hT : 0 < T) (ell h : ℝ) (i : Fin 4) (n : ℕ) (f : HierarchyTwistedProfile T k E)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {C : ℝ} (hτ : ∀ t ∈ A, ‖τ t‖ ≤ C) :
    boundedWeightSeminorm holder ell h n hT hA τ hτ (scaledProfileDerivative hT ell h i f) ≤
      boundedWeightSeminorm holder ell h (n + 1) hT hA τ hτ f := by
  let d (j : Fin 4) := hierarchyMixedDirection ell h j 0
  let W := weightedSlices A τ f
  have hB (w : List (Fin 4)) (_ : w ∈ hierarchyAdmissibleWords (Fin 4) (n + 1)) :
      BddAbove (hierarchyJetValues holder (fun j (_ : Vec3 × ℝ) => d j) w W) :=
    hierarchyTwistedMixedWord_bddAbove_weighted hT ell h holder w f hA τ hτ
  have hb := (hierarchyFiniteWordNorm_constDerivative_le holder d
    (weightedSlices_smooth hA τ f) i n hB).2
  have heq : weightedSlices A τ (scaledProfileDerivative hT ell h i f) =
      fun t => phaseDirectionalDerivative (fun _ => d i) (W t) := by
    funext t x
    change τ t • (scaledProfileDerivative hT ell h i f).val.val.val (t, x) =
      fderiv ℝ (τ t • fun y => f.val.val.val (t, y)) x (d i)
    rw [scaledProfileDerivative_apply hT ell h i f (hA t.property), fderiv_const_smul_field]
    rfl
  simp only [boundedWeightSeminorm_apply, heq]
  exact hb

/-- A scaled derivative costs one order in the time norms: for every `q`, the time norm of order
`q` built on the norm of order `n` with a bounded weight `τ`, applied to a scaled label or phase
derivative of a profile, is at most the time norm of order `q` built on the norm of order
`n + 1` with the same weight, applied to the profile. The bounds for the advection terms and for
the divergence correction use it for their one label or phase derivative. The proof applies
`boundedWeightSeminorm_scaledProfileDerivative_le` to each time derivative, which commutes with
the scaled derivative. -/
theorem timeJetSeminorm_scaledProfileDerivative_le (holder : Prop)
    (hT : 0 < T) (q : ℕ) (ell h : ℝ) (i : Fin 4) (n : ℕ) (f : HierarchyTwistedProfile T k E)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {C : ℝ} (hτ : ∀ t ∈ A, ‖τ t‖ ≤ C) :
    timeJetSeminorm hT q (boundedWeightSeminorm holder ell h n hT hA τ hτ)
        (scaledProfileDerivative hT ell h i f) ≤
      timeJetSeminorm hT q (boundedWeightSeminorm holder ell h (n + 1) hT hA τ hτ) f := by
  simpa only [one_mul] using timeJetSeminorm_le_of_jetwise_le hT q _ _ f _ 1 (fun j _ => by
    rw [timeJet_scaledProfileDerivative, one_mul]
    exact boundedWeightSeminorm_scaledProfileDerivative_le holder hT ell h i n _ hA τ hτ)

/-- Spatial multiplication has its existing finite-order constant in the time norm. The value is
the number of derivative words of order at most `n`, times `2 ^ n`, times `2 * ‖B‖`. It is the
constant of the product rule for the norms of order `n` without time derivatives, and the
product rule in the time norms holds with the same constant. -/
def terminalHierarchyProductCost (B : E →L[ℝ] F →L[ℝ] G) (n : ℕ) : ℝ :=
  ((hierarchyAdmissibleWords (Fin 4) n).card : ℝ) * (2 : ℝ) ^ n * (2 * ‖B‖)

/-- The product rule in the time norms, with the weight on the second factor. Let `B` be a
bounded bilinear map and `τ` a bounded weight in time on a set `A` of times. Then the time norm
of order `q`, built on the norm of order `n` with the weight `τ`, of the pointwise product
`B (f, g)` of two profiles is at most `terminalHierarchyProductCost B n` times the unweighted
time norm of `f` on the whole time interval times the weighted time norm of `g`. The bound for
a coefficient applied to a profile is a case of it. The proof uses the convolution inequality
for the Leibniz rule in time and the product rule without time derivatives, with the weight
`1` on the first factor. -/
theorem timeJetSeminorm_pointwiseBilinear_weighted_le (hT : 0 < T) (q : ℕ)
    (B : E →L[ℝ] F →L[ℝ] G) (holder : Prop) (ell h : ℝ) (n : ℕ)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {C : ℝ} (hτ : ∀ t ∈ A, ‖τ t‖ ≤ C)
    (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F) :
    timeJetSeminorm hT q (boundedWeightSeminorm holder ell h n hT hA τ hτ)
        (pointwiseBilinear B f g) ≤ terminalHierarchyProductCost B n *
      (timeJetSeminorm hT q (unweightedSeminorm holder ell h n hT) f *
        timeJetSeminorm hT q (boundedWeightSeminorm holder ell h n hT hA τ hτ) g) := by
  apply timeJetSeminorm_pointwiseBilinear_le hT q B
  · unfold terminalHierarchyProductCost
    positivity
  · intro u v
    have hB := boundedWeightSeminorm_bilinear_le B holder ell h n hT hA
      (fun _ => 1) τ τ (Cf := 1) (fun _ _ => by simp) hτ hτ (fun _ _ => (one_mul _).symm)
      u v (pointwiseBilinear B u v)
      (fun t ht x => pointwiseBilinear_eval B u v ⟨hA ht, mem_univ _⟩)
    have hU := boundedWeightSeminorm_mono_time holder ell h n hT hA
      (Subset.rfl : Icc (0 : ℝ) T ⊆ Icc 0 T) (fun _ => 1) (C := 1) (by simp) u
    let N : Seminorm ℝ (HierarchyTwistedProfile T k F) := boundedWeightSeminorm holder ell h n hT hA τ hτ
    let N₁ : Seminorm ℝ (HierarchyTwistedProfile T k E) := boundedWeightSeminorm holder ell h n hT hA (fun _ => 1) (B := 1) (by simp)
    let C₀ := terminalHierarchyProductCost B n
    have hC₀ : 0 ≤ C₀ := by unfold C₀ terminalHierarchyProductCost; positivity
    calc
      _ ≤ C₀ * (N₁ u * N v) := hB.trans_eq (by dsimp only [C₀, N₁, N, terminalHierarchyProductCost]; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU (apply_nonneg N v)) hC₀

/-- A coefficient applied to a profile, in the time norms. Let `B` be a profile with values in
linear maps and `f` a profile, and let `τ` be a bounded weight in time on a set `A` of times.
Then the time norm of order `q`, built on the norm of order `n` with the weight `τ`, of the
profile `B f` is at most the constant of the product rule times the unweighted time norm of `B`
times the weighted time norm of `f`. This is how the auxiliary note treats coefficient
multipliers: the coefficient is measured without the weight, on the whole time interval. It is
the case of `timeJetSeminorm_pointwiseBilinear_weighted_le` for the application map. -/
theorem timeJetSeminorm_applyField_weighted_le (hT : 0 < T) (q : ℕ)
    (holder : Prop) (ell h : ℝ) (n : ℕ)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {C : ℝ} (hτ : ∀ t ∈ A, ‖τ t‖ ≤ C)
    (B : HierarchyTwistedProfile T k (E →L[ℝ] F)) (f : HierarchyTwistedProfile T k E) :
    timeJetSeminorm hT q (boundedWeightSeminorm holder ell h n hT hA τ hτ) (applyField B f) ≤
      terminalHierarchyProductCost (ContinuousLinearMap.apply ℝ F (E' := E)).flip n *
      (timeJetSeminorm hT q (unweightedSeminorm holder ell h n hT) B *
        timeJetSeminorm hT q (boundedWeightSeminorm holder ell h n hT hA τ hτ) f) := by
  let L := (ContinuousLinearMap.apply ℝ F (E' := E)).flip
  have he : applyField B f = pointwiseBilinear L B f := by
    apply HierarchyTwistedProfile.ext
    intro x hx
    rw [applyField_eval B f hx, pointwiseBilinear_eval L B f hx]
    rfl
  rw [he]
  exact timeJetSeminorm_pointwiseBilinear_weighted_le hT q L holder ell h n hA τ hτ B f

/-- For a profile that is inactive before the activation time, the unweighted time norm is at
most the weighted one. Let `γ` be continuous and positive on `[t₀, T]` with `γ ≤ 1`, and let the
profile `f` vanish at all times of `[0, T]` before `t₀`. Then the time norm of order `q` of `f`
built on the unweighted norm of order `n` on `[0, T]` is at most the time norm built on the norm
weighted by `1/γ` on `[t₀, T]`. So an oscillatory profile, which is bounded in the weighted
norms, can serve as the unweighted factor of a product. The proof uses that all time
derivatives of `f` vanish before `t₀` (`timeJet_zero_of_inactive`) and the comparison of the two
norms without time derivatives. -/
theorem timeJetSeminorm_le_amplitude_of_inactive (hT : 0 < T) (q : ℕ)
    (holder : Prop) (ell h : ℝ) (n : ℕ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hle : ∀ t ∈ Icc t₀ T, γ t ≤ 1) (f : HierarchyTwistedProfile T k E)
    (hzero : ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, f.val.val.val (t,x) = 0) :
    timeJetSeminorm hT q (unweightedSeminorm holder ell h n hT) f ≤
      timeJetSeminorm hT q (amplitudeSeminorm holder ell h n hT ht₀ htT γ hγ hpos) f := by
  simpa only [one_mul] using (timeJetSeminorm_le_of_jetwise_le hT q
    (amplitudeSeminorm holder ell h n hT ht₀ htT γ hγ hpos)
    (unweightedSeminorm holder ell h n hT) f f 1 fun j _ => by
      rw [one_mul]
      exact unweightedSeminorm_le_amplitudeSeminorm_of_inactive holder ell h n hT ht₀ htT
        γ hγ hpos hle (timeJet hT j f) fun _ ht ht' x => timeJet_zero_of_inactive hT f hzero j ht ht' x)

/-- The primitive of mean zero in the phase is bounded in the time norms: for a profile `f` with
zero phase mean at every time and label, the time norm of order `q` of its phase primitive
`phasePrimitiveProfile hT f hf`, built on the supremum norm of order `n` with a bounded weight
`τ`, is at most twice the same time norm of `f`. The potential of the divergence correction is
such a primitive. The proof uses that the primitive commutes with time derivatives
(`timeJet_phasePrimitiveProfile`) and the bound without time derivatives. -/
theorem timeJetSeminorm_phasePrimitiveProfile_le [CompleteSpace E] (hT : 0 < T)
    (q : ℕ) (f : HierarchyTwistedProfile T k E) (hf : PhaseMeanZero f)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {C : ℝ}
    (hτ : ∀ t ∈ A, ‖τ t‖ ≤ C) (ell h : ℝ) (n : ℕ) :
    timeJetSeminorm hT q (boundedWeightSeminorm False ell h n hT hA τ hτ)
        (phasePrimitiveProfile hT f hf) ≤
      2 * timeJetSeminorm hT q (boundedWeightSeminorm False ell h n hT hA τ hτ) f := by
  apply timeJetSeminorm_le_of_jetwise_le
  intro j _
  rw [timeJet_phasePrimitiveProfile]
  exact boundedWeightSeminorm_phasePrimitiveProfile_le hT _ _ hA τ hτ ell h n

/-- The phase average does not increase the time norms: the time norm of order `q` of the phase
average of a profile `f`, built on the supremum norm of order `n` with a bounded weight `τ`, is
at most the same time norm of `f`. The mean sources of the expansion are phase averages and are
bounded with it. The proof uses that the phase average commutes with time derivatives
(`timeJet_profilePhaseAverage`) and the bound without time derivatives. -/
theorem timeJetSeminorm_average_le (hT : 0 < T) (q : ℕ)
    (ell h : ℝ) (n : ℕ)
    (G M : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)) (κ f : HierarchyTwistedProfile T k Vec3)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {C : ℝ} (hτ : ∀ t ∈ A, ‖τ t‖ ≤ C) :
    timeJetSeminorm hT q (boundedWeightSeminorm False ell h n hT hA τ hτ)
        ((twistedHierarchyOperators hT G M κ).average f) ≤
      timeJetSeminorm hT q (boundedWeightSeminorm False ell h n hT hA τ hτ) f := by
  let N : Seminorm ℝ (HierarchyTwistedProfile T k Vec3) := boundedWeightSeminorm False ell h n hT hA τ hτ
  simpa only [one_mul] using timeJetSeminorm_le_of_jetwise_le hT q N N f
    ((twistedHierarchyOperators hT G M κ).average f) 1 (fun j _ => by
      change N (timeJet hT j (profilePhaseAverage hT f)) ≤ _
      rw [timeJet_profilePhaseAverage, one_mul]
      exact boundedWeightSeminorm_average_le ell h n hT G M κ _ hA τ hτ)

end

end TorusEuler.HierarchyTwistedProfile
