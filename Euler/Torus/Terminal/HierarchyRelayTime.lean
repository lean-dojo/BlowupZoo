/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalHierarchyRelayTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.TwistedSelectedRelay
public import Euler.Torus.Terminal.HierarchyLinearTime

/-!
# One term of the divergence correction and of the relay term, in the time norms

One term of the divergence correction or the relay term is a row applied to a label derivative of
the phase primitive of `c f`, with `c` independent of the phase and `f` of zero phase mean.
`TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_relayPrimitiveTerm_le` bounds its time norm at
the order `n` by a constant times that of the row at the order `n` times those of `c` and `f` at
`n + 1`. A weight in time stays on `f`. `Euler.Torus.Terminal.HierarchyRelayAssembly` builds its two
expressions from such terms, and `Euler.Torus.Terminal.HierarchyRelayReadout` sums the bounds.

## Motivation

In the expansion of a step the divergence correction of an oscillatory profile and the relay
term that it leaves (Lemma 5.5 of the paper) are sums of terms of one shape: a coefficient is
applied to a profile, the phase primitive of mean zero is taken, then one label derivative, and
a second coefficient is applied. Section 2 of the auxiliary note observes, in the paragraph on
the sources and the expansion, that these are the only operations in the oscillatory sources,
and concludes that their bounds hold in the norms `J_q` with time derivatives. What is the
bound of one such term in `J_q`? This module defines the term and proves its bound. It is the
unit from which the bounds (5.31) and (5.32) in the time norms are assembled, for the auxiliary
theorem on terminal smoothness.

## The idea

Let `c` be a coefficient that does not depend on the phase and `f` a profile with zero phase
mean. Then `c f` has zero phase mean, so its primitive of mean zero is again a profile. The
term is a second coefficient, a row, applied to the label derivative of this primitive,
multiplied by the label length. Each of the four operations has a rule in the time norms: the
product with a coefficient costs the unweighted time norm of the coefficient and a constant,
the primitive costs the factor `2`, and the scaled label derivative raises the order by one.
Chaining them bounds the term at the order `n` by the profile at the order `n + 1`, with the
inner coefficient measured at the order `n + 1` and the row at the order `n`. A weight in time
stays on the profile throughout.

## Main results

* **definition** `HierarchyTwistedProfile.relayPhasePrimitive`: the phase primitive of mean zero
  of a coefficient independent of the phase applied to a profile with zero phase mean.
* **definition** `HierarchyTwistedProfile.relayPrimitiveTerm`: a row applied to the scaled
  derivative in the label coordinate `i` of that primitive.
* **lemma** `HierarchyTwistedProfile.timeJetSeminorm_relayPrimitiveTerm_le`: `J_q` of the term,
  with a bounded weight in time at the order `n`, is at most twice the product of the constants
  of the product rule at the orders `n` and `n + 1`, times the unweighted `J_q` of the row at
  the order `n`, times the unweighted `J_q` of the inner coefficient at the order `n + 1`, times
  the weighted `J_q` of the profile at the order `n + 1`.
* **lemma** `HierarchyTwistedProfile.PhaseMeanZero.clm_apply`: a coefficient independent of the
  phase preserves the zero phase mean.

## Relations

The rules are `timeJetSeminorm_applyField_weighted_le`,
`timeJetSeminorm_phasePrimitiveProfile_le` and `timeJetSeminorm_scaledProfileDerivative_le` of
`Euler.Torus.Terminal.HierarchyLinearTime`, and the primitive is
`HierarchyTwistedProfile.phasePrimitiveProfile` of `Euler.Torus.Terminal.HierarchyPhaseTime`.
`Euler.Torus.Terminal.HierarchyRelayAssembly` builds the divergence correction and the relay
term from these terms, and `Euler.Torus.Terminal.HierarchyRelayReadout` adds the bounds.

## What stays open

The time norms of the two coefficients appear as factors on the right side. They are bounded in
`Euler.Torus.Terminal.RelayCoefficientProfiles`. The factor `λ⁻¹` of the potential is not part
of the term and is added in `Euler.Torus.Terminal.HierarchyRelayAssembly`.
-/

@[expose] public section

open Set Finset
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A phase-independent coefficient preserves a zero phase mean: if the profile `f` has zero
phase mean at every time and label, and `c` is a profile with values in linear maps that does
not depend on the phase, then `c f` has zero phase mean. It is what allows the phase primitive
of `c f` to be taken. The proof moves the linear map `c (t, a, 0)` out of the integral over a
period. -/
theorem PhaseMeanZero.clm_apply (f : HierarchyTwistedProfile T k E)
    (hf : PhaseMeanZero f) (c : HierarchyTwistedProfile T k (E →L[ℝ] F))
    (hc : HierarchyPeriodicProfile.PhaseIndependent c.val.val) :
    PhaseMeanZero (applyField c f) := by
  intro t ht a
  let L := c.val.val.val (t, a, 0)
  have he : (fun s => (applyField c f).val.val.val (t, a, s)) =
      fun s => L (f.val.val.val (t, a, s)) := by
    funext s
    rw [applyField_eval c f ⟨ht, mem_univ _⟩, hc (t, a, 0) ⟨ht, mem_univ _⟩ s]
  rw [he, phaseMean, L.intervalIntegral_comp_comm, ← phaseMean, hf t ht a, map_zero]
  have hcont : Continuous (fun s => f.val.val.val (t, a, s)) := by
    refine continuousOn_univ.mp ((HierarchySmoothProfile.smooth f.val.val).continuousOn.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn ?_)
    exact fun _ _ => ⟨ht, mem_univ _⟩
  exact hcont.intervalIntegrable _ _

/-- One normalized potential or pressure primitive, after applying its
phase-independent coefficient: the phase primitive of mean zero of `c f`, for a profile `f` with
zero phase mean and a coefficient `c` that does not depend on the phase. The potential of the
divergence correction, its time derivative and the pressure of the transverse equation are
sums of such primitives. -/
def relayPhasePrimitive (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    (hf : PhaseMeanZero f) (c : HierarchyTwistedProfile T k (E →L[ℝ] F))
    (hc : HierarchyPeriodicProfile.PhaseIndependent c.val.val) : HierarchyTwistedProfile T k F :=
  phasePrimitiveProfile hT (applyField c f) (hf.clm_apply f c hc)

/-- The value of `relayPhasePrimitive hT f hf c hc` at a time `t` of `[0, T]`, a label `a` and
a phase `s` is the primitive of mean zero in the phase of `σ ↦ c (t, a, 0) (f (t, a, σ))`,
evaluated at `s`. -/
theorem relayPhasePrimitive_apply (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    (hf : PhaseMeanZero f) (c : HierarchyTwistedProfile T k (E →L[ℝ] F))
    (hc : HierarchyPeriodicProfile.PhaseIndependent c.val.val)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (relayPhasePrimitive hT f hf c hc).val.val.val (t, a, s) =
      phasePrimitive (fun σ => c.val.val.val (t,a,0) (f.val.val.val (t,a,σ))) s := by
  rw [relayPhasePrimitive, phasePrimitiveProfile_apply hT _ _ ht]
  apply congrArg (fun g => phasePrimitive g s)
  funext σ
  rw [applyField_eval c f ⟨ht, mem_univ _⟩, hc (t,a,0) ⟨ht, mem_univ _⟩ σ]

/-- A primitive followed by one of the label derivatives and one coframe row: the profile
`row (ell ∂ᵢ P)`, where `P = relayPhasePrimitive hT f hf c hc` is the phase primitive of `c f`
and `∂ᵢ` is the derivative in the label coordinate `i`. The divergence correction is a sum of
three such terms and the relay term of fifteen
(`WaveRelayTimeCoefficients.completionProfile`, `WaveRelayTimeCoefficients.relayProfile`). -/
def relayPrimitiveTerm (hT : 0 < T) (ell h : ℝ) (i : Fin 3)
    (f : HierarchyTwistedProfile T k E) (hf : PhaseMeanZero f)
    (c : HierarchyTwistedProfile T k (E →L[ℝ] F))
    (hc : HierarchyPeriodicProfile.PhaseIndependent c.val.val)
    (row : HierarchyTwistedProfile T k (F →L[ℝ] G)) : HierarchyTwistedProfile T k G :=
  applyField row (scaledProfileDerivative hT ell h i.castSucc (relayPhasePrimitive hT f hf c hc))

/-- The value of `relayPrimitiveTerm` at a time `t` of `[0, T]` and a point `x` of label and
phase: the row at `(t, x)` applied to the derivative at `x`, in the scaled label direction `i`,
of the phase primitive of `c f` at the time `t`. -/
theorem relayPrimitiveTerm_apply (hT : 0 < T) (ell h : ℝ) (i : Fin 3)
    (f : HierarchyTwistedProfile T k E) (hf : PhaseMeanZero f)
    (c : HierarchyTwistedProfile T k (E →L[ℝ] F))
    (hc : HierarchyPeriodicProfile.PhaseIndependent c.val.val)
    (row : HierarchyTwistedProfile T k (F →L[ℝ] G))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
    (relayPrimitiveTerm hT ell h i f hf c hc row).val.val.val (t, x) =
      row.val.val.val (t, x) (phaseDirectionalDerivative (hierarchyMixedDirection ell h i.castSucc)
        (fun y => phasePrimitive (fun σ => c.val.val.val (t,y.1,0) (f.val.val.val (t,y.1,σ))) y.2) x) := by
  unfold relayPrimitiveTerm
  rw [applyField_eval row _ ⟨ht, mem_univ _⟩, scaledProfileDerivative_apply hT ell h i.castSucc _ ht]
  rw [show (fun y : Vec3 × ℝ => (relayPhasePrimitive hT f hf c hc).val.val.val (t, y)) =
    fun y => phasePrimitive (fun σ => c.val.val.val (t,y.1,0) (f.val.val.val (t,y.1,σ))) y.2
    from funext fun y => relayPhasePrimitive_apply hT f hf c hc ht y.1 y.2]

/-- The factorial time norm of a normalized relay term has the same one
label derivative cost and two linear coefficient factors as the spatial bound. Let `f` be a
profile with zero phase mean, `c` a coefficient independent of the phase, `row` a second
coefficient and `τ` a bounded weight in time on a set `A` of times. Then the time norm of order
`q` of `relayPrimitiveTerm hT ell h i f hf c hc row`, weighted by `τ` at the order `n`, is at
most twice the product of the constants of the product rule at the orders `n` and `n + 1`,
times the unweighted time norm of `row` at the order `n`, times the unweighted time norm of `c`
at the order `n + 1`, times the time norm of `f` weighted by `τ` at the order `n + 1`. The
bounds for the divergence correction and for the relay term in the time norms are sums of this
one. The proof chains the rule for a coefficient, the rule for a scaled label derivative, the
bound for the phase primitive and again the rule for a coefficient. -/
theorem timeJetSeminorm_relayPrimitiveTerm_le (hT : 0 < T) (q : ℕ) (ell h : ℝ) (n : ℕ)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {C : ℝ} (hτ : ∀ t ∈ A, ‖τ t‖ ≤ C)
    (i : Fin 3) (f : HierarchyTwistedProfile T k E) (hf : PhaseMeanZero f)
    (c : HierarchyTwistedProfile T k (E →L[ℝ] F))
    (hc : HierarchyPeriodicProfile.PhaseIndependent c.val.val)
    (row : HierarchyTwistedProfile T k (F →L[ℝ] G)) :
    timeJetSeminorm hT q (boundedWeightSeminorm False ell h n hT hA τ hτ)
        (relayPrimitiveTerm hT ell h i f hf c hc row) ≤
      (2 * (terminalHierarchyProductCost (ContinuousLinearMap.apply ℝ G (E' := F)).flip n) *
        (terminalHierarchyProductCost (ContinuousLinearMap.apply ℝ F (E' := E)).flip (n + 1))) *
        (timeJetSeminorm hT q (unweightedSeminorm False ell h n hT) row *
          timeJetSeminorm hT q (unweightedSeminorm False ell h (n + 1) hT) c) *
        timeJetSeminorm hT q (boundedWeightSeminorm False ell h (n + 1) hT hA τ hτ) f := by
  let prim := relayPhasePrimitive hT f hf c hc
  let coeff := terminalHierarchyProductCost (ContinuousLinearMap.apply ℝ F (E' := E)).flip (n + 1)
  let rowCost := terminalHierarchyProductCost (ContinuousLinearMap.apply ℝ G (E' := F)).flip n
  let Urow := timeJetSeminorm hT q (unweightedSeminorm False ell h n hT) row
  let Uco := timeJetSeminorm hT q (unweightedSeminorm False ell h (n + 1) hT) c
  let Vf := timeJetSeminorm hT q (boundedWeightSeminorm False ell h (n + 1) hT hA τ hτ) f
  have hD := timeJetSeminorm_scaledProfileDerivative_le False hT q ell h i.castSucc n prim hA τ hτ
  have hPrim := timeJetSeminorm_phasePrimitiveProfile_le hT q (applyField c f) (hf.clm_apply f c hc)
    hA τ hτ ell h (n + 1)
  have hV := timeJetSeminorm_applyField_weighted_le hT q False ell h (n + 1) hA τ hτ c f
  calc
    _ ≤ rowCost * (Urow * timeJetSeminorm hT q (boundedWeightSeminorm False ell h n hT hA τ hτ)
        (scaledProfileDerivative hT ell h i.castSucc prim)) :=
      timeJetSeminorm_applyField_weighted_le hT q False ell h n hA τ hτ row _
    _ ≤ rowCost * (Urow * (2 * (coeff * (Uco * Vf)))) := by
      have hr : 0 ≤ rowCost := by unfold rowCost terminalHierarchyProductCost; positivity
      have hs : 0 ≤ Urow := apply_nonneg _ _
      apply mul_le_mul_of_nonneg_left _ hr
      apply mul_le_mul_of_nonneg_left _ hs
      exact hD.trans (hPrim.trans (mul_le_mul_of_nonneg_left hV (by norm_num)))
    _ = _ := by dsimp only [coeff, rowCost, Urow, Uco, Vf]; ring

end

end TorusEuler.HierarchyTwistedProfile
