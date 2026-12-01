/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.TransverseCosts

/-!
# The joined budget from the parent deformation

The joined budget for `t₀ = τ > 0` is built from Gevrey bounds on the deformation `F` and on
`F_t`, and from the weighted propagator. The variational history problem of §3.4 needs no bound
on the pressure Hessian `H` or on `F_tt` beyond the data of `HistoryData`: the Jacobi equation
`F_tt = -HF` and the upper bound on `H`.

## Main definitions

* `Euler.PacketParentJoinedBudget.sourceJoinedBudget`: the joined transverse budget from the
  parent deformation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

/-! ### The joined budget

Every radius guard is discharged by the fixed polynomial source envelopes, so the construction
is independent of the forcing amplitude and the recursive grade. -/

noncomputable section

namespace Euler.PacketParentJoinedBudget

open Set ContinuousLinearMap Euler.TransversePacketProvider Euler.TransversePacketJoin
  Euler.PacketPiola Euler.PacketCofactor Euler.PacketParentTransverseCosts
  Euler.PacketParentMeanCoercivity Euler.Gevrey Euler.ParameterWordGevrey
  Euler.FixedEvolutionSobolev Euler.SourceForwardCoefficient Euler.LinearFundamentalExistence
  Euler.VolterraConvolution Euler.TimeIntervalRestriction
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (ℝ^3 →ᵇ U →L[ℝ] U) := inferInstance

/-- The joined transverse budget from the parent deformation, its first time derivative, and the
weighted propagator. Every radius guard is discharged by the polynomial envelopes. -/
@[expose] def sourceJoinedBudget (D : Data U) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T) (q : ℕ)
    (Ti R C C₁ Cp : ℝ) (hτ1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ Cp)
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
    (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → EndSpace) x‖ ≤ C * majorant R 0 n)
    (hF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → EndSpace) x‖ ≤ C₁ * majorant R 0 n)
    (g : C(Icc (0 : ℝ) (D.T - τ), ℝ)) (hg : ∀ t, 0 < g t)
    (hg0 : g ⟨0, le_rfl, (sub_pos.mpr hτT).le⟩ = 1)
    (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
    (hsub : D.support ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
    (hprop : ∀ t s : Icc (0 : ℝ) (D.T - τ), s ≤ t → ∀ x : ℝ^3, ‖x‖ ≤ (1 / 2 : ℝ) →
      ‖((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) (D.T - τ) (sub_pos.mpr hτT).le
          (sourceGenerator (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
            (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos
            (D.tail τ hτ.le hτT).frame_lower)).forward t x).comp
        ((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) (D.T - τ) (sub_pos.mpr hτT).le
          (sourceGenerator (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
            (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos
            (D.tail τ hτ.le hτT).frame_lower)).backward s x)‖ ≤ Cp * g t / g s) :
    Budget D τ hτ hτT (Fin 4) q := by
  have hTi0 : 0 ≤ Ti := (inv_nonneg.mpr hτ.le).trans hTi
  have hzero : ∀ t x, ‖D.F.field t x‖ ≤ C := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one, one_pow] using hF 0 t x
  have hhdet : ∀ t x, (operatorMatrix ((D.initial τ hτ hτT.le).F.field t x)).det = 1 :=
    fun t x ↦ hdet (initialInclusion D.T τ hτT.le t) x
  have hfdet : ∀ t x, (operatorMatrix ((D.tail τ hτ.le hτT).F.field t x)).det = 1 :=
    fun t x ↦ hdet (tailInclusion D.T τ hτ.le t) x
  have hhzero : ∀ t x, ‖(D.initial τ hτ hτT.le).F.field t x‖ ≤ C :=
    fun t x ↦ hzero (initialInclusion D.T τ hτT.le t) x
  have hfzero : ∀ t x, ‖(D.tail τ hτ.le hτT).F.field t x‖ ≤ C :=
    fun t x ↦ hzero (tailInclusion D.T τ hτ.le t) x
  have hih : (D.initial τ hτ hτT.le).frameLower⁻¹ ≤ gramInverseEnvelope C := by
    simpa only [gramInverseEnvelope, add_comm] using
      (D.initial τ hτ hτT.le).frameLower_inv_le_of_frame C hhdet hhzero
  have hif : (D.tail τ hτ.le hτT).frameLower⁻¹ ≤ gramInverseEnvelope C := by
    simpa only [gramInverseEnvelope, add_comm] using
      (D.tail τ hτ.le hτT).frameLower_inv_le_of_frame C hfdet hfzero
  have hw := historyCost_bound q τ R C C₁ (D.initial τ hτ hτT.le).frameLower
    hτ.le hτ1 hR hC hC₁ (D.initial τ hτ hτT.le).frameLower_pos hih
  have hs := accelerationCost_bound q R C C₁ (D.initial τ hτ hτT.le).frameLower 1 1
    hR hC hC₁ (D.initial τ hτ hτT.le).frameLower_pos hih zero_le_one le_rfl
  have ht := traceCost_le τ Ti hτ hτ1 hTi
  have hu := accelerationCost_bound q R C C₁ (D.initial τ hτ hτT.le).frameLower (traceCost τ) (Ti+2)
    hR hC hC₁ (D.initial τ hτ hτT.le).frameLower_pos hih (traceCost_nonneg τ hτ.le) ht
  have hf := forwardCost_bound q (D.T-τ) Ti R C C₁ Cp (traceCost τ)
    (sub_pos.mpr hτT).le hR hC hC₁ hCp ht
  have hr := Euler.PacketParentTransverseCosts.radius_guards q τ (D.T-τ) Ti R C C₁ Cp
    hτ.le (sub_pos.mpr hτT).le hTi0 hR hC hC₁ hCp
  have hr0 : 0 ≤ sobolevCoefficientRadius (Fin 4) R+1 :=
    add_nonneg (sobolevCoefficientRadius_nonneg (ι := Fin 4) R hR) zero_le_one
  have hri : 0 ≤ sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C)+1 :=
    add_nonneg (sobolevCoefficientRadius_nonneg (ι := Fin 4) _
      (mul_nonneg (by norm_num) (inverseRadius_nonneg R C hR))) zero_le_one
  refine {
    g := g
    positive := hg
    initial_one := hg0
    neighborhood := Ω
    neighborhood_measurable := hΩ
    neighborhood_open := hΩo
    support_subset := hsub
    neighborhood_halfball := hΩball
    Rc := R
    C₀ := C
    C₁ := C₁
    C := Cp
    Ri := inverseRadius R C
    R := radius q τ (D.T-τ) Ti R C C₁ Cp
    Rc_nonneg := hR
    C₀_nonneg := hC
    C₁_nonneg := hC₁
    C_nonneg := hCp
    history_length := hτ1
    frame_bound := hF
    frameDerivative_bound := hF₁
    history_weak := ?_
    history_strong := ?_
    history_uniform := ?_
    forward_inverse := inverseRadius_bound R C _ hR hif
    forcing_radius := hr.2.2.2.1
    forward_radius := ?_
    propagator := hprop }
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hr0).trans hr.1
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hr0).trans hr.2.1
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) hr0).trans
      hr.2.2.1
  · simpa only [mul_one] using
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hri).trans hr.2.2.2.2

end Euler.PacketParentJoinedBudget

end
