/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyParentResidualNorm.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.TwistedCoefficientNorms
public import Euler.Torus.Induction.ParentGeometry
public import Euler.Torus.Induction.ParentVelocityEstimates

/-!
# The residual of a stage in the labels has the size of a mean of level two

The residual of a stage of the induction, in the labels of its flow, has size `λ^(-5/2)` at every
order, with `λ` the next frequency.
`TorusEuler.InductiveEulerStage.OnSlab.exists_residualProfile_unweightedSeminorm_bound` gives
constants `C m ≥ 0` with `‖R_U∘X‖_[m] ≤ C m λ^(-5/2)` for every stage on `[0, T]`, `T ≤ 1`, and
every radius `ℓ ≥ 0` with `ℓ (μ⁹)⁶ ≤ 1`, `μ` its frequency. The first frequency is assumed to be at
least one. `Euler.Torus.Induction.ProfileBounds` uses it for the bounds of the profiles of a stage.

## Motivation

The first mean equation of the expansion removes the residual `R_U` of the parent together with
the phase average of the quadratic term of the wave. How large is `R_U∘X` in the norms of
Appendix D? This module proves the bound (5.10) of the paper (Section 5.2) for the stages of the
induction: `‖R_U∘X‖_[m] ≤ C_m λ^(-5/2)` at every order `m`, where `λ` is the frequency of the
next wave. The bound enters the estimate (5.35) of Theorem 5.6 for the mean source of level two.

## The idea

The residual of a stage is supported on frequencies at most `4 μ⁵`, where `μ` is the frequency
of the stage, and its supremum is at most `λ⁻³ ≤ λ^(-5/2)` by the bound (T2) of Theorem 7.1. By
Bernstein's inequality each derivative in the position costs a factor of the order of `D = μ⁹`.
Composition with the flow `X` of the stage, whose label derivatives of order `n` are bounded by
powers of `D`, costs `D⁶` for each label derivative, by the chain rule. The norm of order `m`
gives each label derivative the weight `ℓ`, the radius of the envelope. If `ℓ D⁶ ≤ 1` the weights
pay for these factors, and no power of `D` is left.

## Main results

* **family**
  `TorusEuler.InductiveEulerStage.OnSlab.exists_residualProfile_unweightedSeminorm_bound`:
  there are constants `C_m ≥ 0`, depending on the order only, such that for every stage `n` of
  the induction on a time slab `[0, T]` with `T ≤ 1`, first frequency at least one, and every
  radius `ℓ ≥ 0` with `ℓ (μ⁹)⁶ ≤ 1`, `μ` the frequency of the stage, the profile of the residual
  in the labels satisfies `‖R_U∘X‖_[m] ≤ C_m λ^(-5/2)` for all `m`, with `λ` the frequency of
  stage `n + 1`.

## Relations

The pointwise bounds for the label derivatives of `R_U∘X` are
`TorusEuler.exists_parentResidualLabelJetBounds` (`Euler.Torus.Flow.ParentResidualEstimates`),
which is the composition estimate (5.7) for the residual. The derivatives of the velocity of a
stage are bounded by `TorusEuler.exists_parentVelocityJetBounds`
(`Euler.Torus.Induction.ParentVelocityEstimates`). The passage from pointwise bounds to the norm
is `TorusEuler.HierarchyRelayCoefficientJets.of_parent_power_bound`
(`Euler.Torus.Hierarchy.LinearRelayBounds`) and
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_le_of_labelCoefficientJets`
(`Euler.Torus.Hierarchy.TwistedCoefficientNorms`). The stage on its slab, with the profile
`residualProfile`, is `TorusEuler.InductiveEulerStage.OnSlab`
(`Euler.Torus.Induction.ParentGeometry`). The bound is one of the inputs of the uniform bounds
for the profiles of a stage in `Euler.Torus.Induction.ProfileBounds`.

## What stays open

The statement is for the stages of the induction, whose frequency support, supremum bound for
the residual and bounds for the flow are part of the record of a stage. The constants `C_m` are
not explicit, and nothing is said about their growth in `m`. The smallness `ℓ (μ⁹)⁶ ≤ 1` of the
radius is a hypothesis, which the choice of the envelope in the induction supplies.
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff

namespace TorusEuler.InductiveEulerStage.OnSlab

open HierarchyTwistedProfile

/-- The exact residual profile of the parent in (5.10) has the level-two scale.
The constants depend only on the derivative order. Statement: there are constants `C m ≥ 0`
such that for every stage `s` of the induction on a slab `[0, T]` with `T ≤ 1`, with
`P.frequency 0 ≥ 1`, and every radius `ℓ ≥ 0` with `ℓ * (μ ^ 9) ^ 6 ≤ 1`, where
`μ = P.frequency n` is the frequency of the stage, the profile `d.residualProfile` of the
residual in the labels satisfies `‖R_U∘X‖_[m] ≤ C m * λ ^ (-5/2)` for every order `m`, with
`λ = P.frequency (n + 1)` and the norm of (D.1) with weight one over `[0, T]`. The phase scale
`h` is arbitrary, because the profile does not depend on the phase. The mean equation of level
two has this profile in its source, so the bound gives the first mean its size `λ^(-5/2)`. The
proof bounds the label derivatives of the residual along the flow by `C_j λ^(-5/2) D^(6 j)` with
`D = μ ^ 9`, from the frequency support of the residual and of the velocity, and lets the
weights `ℓ ^ j` pay for the powers of `D`. -/
theorem exists_residualProfile_unweightedSeminorm_bound :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation T : ℝ}
        {s : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3}
        (d : s.OnSlab hT k) {ℓ h : ℝ},
        1 ≤ P.frequency 0 → T ≤ 1 → 0 ≤ ℓ → ℓ * (P.frequency n ^ 9) ^ 6 ≤ 1 →
        ∀ m, unweightedSeminorm False ℓ h m hT d.residualProfile ≤
          C m * P.frequency (n + 1) ^ (-5 / 2 : ℝ) := by
  obtain ⟨V, hV, hVelocityJets⟩ := exists_parentVelocityJetBounds
  obtain ⟨J, hJ, hResidualJets⟩ := exists_parentResidualLabelJetBounds V hV
  let C (m : ℕ) := (hierarchyAdmissibleWords (Fin 4) m).card *
    (∑ j ∈ Finset.range (m + 1), J j)
  refine ⟨C, fun m => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => hJ j), ?_⟩
  intro P n activation T s hT k d ℓ h hBase hT₁ hℓ hScale m
  let f := P.frequency n
  let D := f ^ 9
  let next := P.frequency (n + 1)
  let A := next ^ (-5 / 2 : ℝ)
  have hFreqMono := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge hBase P.frequency_step
  have hf : 1 ≤ f := hBase.trans (hFreqMono (Nat.zero_le n))
  have hNext : 1 ≤ next := hBase.trans (hFreqMono (Nat.zero_le (n + 1)))
  have hD : 1 ≤ D := one_le_pow₀ hf
  have hfD : f ≤ D := le_self_pow₀ hf (by decide : (9 : ℕ) ≠ 0)
  have hFiveD : f ^ 5 ≤ D := pow_le_pow_right₀ hf (by decide : (5 : ℕ) ≤ 9)
  have hA : 0 ≤ A := Real.rpow_nonneg (zero_le_one.trans hNext) _
  -- the hypotheses (5.1) with `D = f ^ 9`: the deformation, its inverse, the gradient
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) (a : Vec3) : ‖fderiv ℝ (s.flow 0 t) a‖ ≤ D :=
    ((d.deformationOn.bounds t ht).2.1 a).2.trans hfD
  have hG (t : ℝ) (ht : t ∈ Icc 0 T) (a : Vec3) :
      ‖fderiv ℝ (s.flow t 0) (s.flow 0 t a)‖ ≤ D :=
    ((d.deformationOn.bounds t ht).2.2 (s.flow 0 t a)).2.trans hfD
  have hGradient (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :
      ‖fderiv ℝ (s.velocity t) x‖ ≤ D := by
    let a := s.flow t 0 x
    have hx : s.flow 0 t a = x := (d.deformationOn.bounds t ht).1.2 x
    have hz : (t, a, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
    have hStrain := d.geometry.mean.norm_strain_le (toUnitTorus a) t ht
    rw [← d.geometry.mean.strain_value _ hz, d.geometry.strain_value _ hz, hx, d.strain_bound]
      at hStrain
    exact hStrain
  -- the velocity and the residual are supported on frequencies at most `4 * D`
  have hVelocityBand (t : ℝ) (ht : t ∈ Icc 0 T) :
      RealTorusFourierBand (4 * D) (s.torusVelocity t) := by
    intro j hj
    apply s.velocity_band t (d.subset ht) j
    exact ((show 2 * f ^ 5 ≤ 4 * D by linarith [zero_le_one.trans hD]).trans_lt hj)
  have hResidualBand (t : ℝ) (ht : t ∈ Icc 0 T) :
      RealTorusFourierBand (4 * D) (d.residualTorus t) :=
    fun j hj => d.residualTorus_band t ht j ((mul_le_mul_of_nonneg_left hFiveD (by norm_num)).trans_lt hj)
  -- the supremum of the residual is at most `next ^ (-5/2)`, the hypothesis (5.6)
  have hR (t : ℝ) (ht : t ∈ Icc 0 T) : ‖d.residualTorus t‖ ≤ A := by
    apply (d.residualTorus_bound t ht).trans
    simpa only [A, next, hierarchyMeanExponent, Nat.cast_ofNat, sub_self, zero_div, mul_zero, sub_zero]
      using parentResidual_invCube_le_parentSmall hNext
  -- the label derivative of order `j` of the residual along the flow: `J j * A * D ^ (6 * j)`
  have hJets := hResidualJets hT hT₁ hD hA d.deformationOn.flow d.smooth_velocity
    (fun t _ => s.periodic_velocity t) hF hG
    (fun j _ i hi hij t ht => hVelocityJets (s.torusVelocity t) hD (hVelocityBand t ht)
      (hGradient t ht) j i (by omega) hij)
    d.residualTorus hR hResidualBand
  let c (t : Icc (0 : ℝ) T) (a : Vec3) :=
    d.residualTorus t (toUnitTorus (s.flow 0 t a))
  have hc (t : Icc (0 : ℝ) T) : ContDiff ℝ ∞ (c t) := (hJets t t.property).1
  have hvalue (t : Icc (0 : ℝ) T) (x : Vec3 × ℝ) :
      d.residualProfile.val.val.val (t, x) = c t x.1 :=
    (d.residualProfile_value (t, x) ⟨t.property, mem_univ _⟩).trans
      (d.residualTorus_value t t.property (s.flow 0 t x.1)).symm
  -- the weights `ℓ ^ j` pay for the powers of `D`, since `ℓ * D ^ 6 ≤ 1`
  have hCoefficient := HierarchyRelayCoefficientJets.of_parent_power_bound
    (h := h) (q := 6) (n := m) hℓ (zero_le_one.trans hD) hA hScale hc
    (fun j _ => hJ j) (fun t j _ a => (hJets t t.property).2 j a)
  exact (unweightedSeminorm_le_of_labelCoefficientJets hT ℓ h m d.residualProfile c
    hvalue hCoefficient).trans_eq (by simp only [C, A, next, mul_assoc])

end TorusEuler.InductiveEulerStage.OnSlab
