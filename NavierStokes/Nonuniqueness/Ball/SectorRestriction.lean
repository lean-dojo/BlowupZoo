/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.SectorCapture
public import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry.Action
public import PDE.Spaces.Sobolev.GraphSpace.Representatives.Vector.FirstOrder
public import PDE.Spaces.Sobolev.Calculus.Divergence.ZeroBoundary

/-!
# Restriction of zero-boundary sector fields to a smaller ball

A divergence-free field `u ∈ H¹₀(B(0, ρ))³` whose zero extension lies in the sector `odd`
(`NavierStokes.Symmetry.IsInSector`) restricts, for `R ≤ ρ`, to an element of the sector
subspace `sectorSubmodule R odd` of `H¹(B(0, R))³` with the same value and weak gradient on
`B(0, R)` (`exists_sectorSubmodule_restrict`). The sector subspace carries no boundary condition,
so the restriction needs only the weak derivatives on the smaller ball.

Since the compensation vanishes outside `B(0, 32)`, a capture estimate on the sector subspace of
`B(0, 32)` passes to every field of `H¹₀(B(0, ρ))³` in the sector, `ρ ≥ 32`
(`capture_of_sectorSubmodule_capture`): the compensation integrals over `B(0, ρ)` are those of
the restriction over `B(0, 32)`, and the norms of the restriction are at most those of the field.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Metric PDE.Fluid.Stokes.Ball PDE.CoordinateSystems SobolevSpace
  SobolevSpace.GraphSpace NavierStokes.SpectralProfile
open scoped Sobolev RealInnerProductSpace

/-- **Restriction to a smaller ball.** For `R ≤ ρ`, a divergence-free `u ∈ H¹₀(B(0, ρ))³` with
zero extension in the sector `odd` has a restriction in `sectorSubmodule R odd` with the value
and the weak gradient of `u` almost everywhere on `B(0, R)`. -/
theorem exists_sectorSubmodule_restrict {ρ R : ℝ} (hR : R ≤ ρ) (odd : Bool)
    (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) (hdiv : ZeroBoundaryVectorSpace.divergence u = 0)
    (hsec : Symmetry.IsInSector odd (Nonuniqueness.ballField ρ u)) :
    ∃ f : sectorSubmodule R odd,
      (ballValueCLM R f : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (ball (0 : ℝ^3) R)]
        ZeroBoundaryVectorSpace.toLp u ∧
      (ballGradientCLM R f : ℝ^3 → ℝ^(3 * 3)) =ᵐ[volume.restrict (ball (0 : ℝ^3) R)]
        ZeroBoundaryVectorSpace.gradient u := by
  have hsub : ball (0 : ℝ^3) R ⊆ ball 0 ρ := ball_subset_ball hR
  have hle : volume.restrict (ball (0 : ℝ^3) R) ≤ volume.restrict (ball (0 : ℝ^3) ρ) :=
    Measure.restrict_mono hsub le_rfl
  set F := Lp.restrictionCLMOfLE (E := ℝ^3) (p := 2) hle (ZeroBoundaryVectorSpace.toLp u)
  set G := Lp.restrictionCLMOfLE (E := ℝ^(3 * 3)) (p := 2) hle (ZeroBoundaryVectorSpace.gradient u)
  have hF : (F : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (ball (0 : ℝ^3) R)]
      ZeroBoundaryVectorSpace.toLp u := Lp.restrictionCLMOfLE_apply_ae hle _
  have hG : (G : ℝ^3 → ℝ^(3 * 3)) =ᵐ[volume.restrict (ball (0 : ℝ^3) R)]
      ZeroBoundaryVectorSpace.gradient u := Lp.restrictionCLMOfLE_apply_ae hle _
  have hweak : ∀ (i : Fin 3) (j : Fin 3), HasWeakDerivativeOn (ball (0 : ℝ^3) R) [j]
      (fun x ↦ F x i) (fun x ↦ G x (finProdFinEquiv (i, j))) := by
    intro i j
    refine ((ZeroBoundaryVectorSpace.hasWeakDerivativeOn_gradient u i j).mono
      measurableSet_ball hsub).congr_ae ?_ ?_
    · filter_upwards [hF] with x hx
      rw [hx]
    · filter_upwards [hG] with x hx
      rw [hx]
  obtain ⟨V, hV1, hV2⟩ := exists_vectorWkp_of_weakGradient (Ω := ball (0 : ℝ^3) R) F G hweak
  have hval : (vectorWkpValueCLM V : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (ball (0 : ℝ^3) R)]
      ZeroBoundaryVectorSpace.toLp u := hV1.trans hF
  have hgrad : (∇ V : ℝ^3 → ℝ^(3 * 3)) =ᵐ[volume.restrict (ball (0 : ℝ^3) R)]
      ZeroBoundaryVectorSpace.gradient u := hV2.trans hG
  -- the divergence of `u` vanishes almost everywhere
  have hdivae : ∀ᵐ x ∂(volume.restrict (ball (0 : ℝ^3) ρ)),
      ∑ i, ZeroBoundaryVectorSpace.gradient u x (finProdFinEquiv (i, i)) = 0 := by
    have hsum := Lp.coeFn_fun_finsetSum (μ := volume.restrict (ball (0 : ℝ^3) ρ)) Finset.univ
      fun i : Fin 3 ↦ derivCoordCLM i (u i)
    have h0 : ZeroBoundaryVectorSpace.divergence u = ∑ i : Fin 3, derivCoordCLM i (u i) :=
      ZeroBoundaryVectorSpace.divergence_apply u
    rw [hdiv] at h0
    rw [← h0] at hsum
    filter_upwards [hsum, Lp.coeFn_zero ℝ 2 (volume.restrict (ball (0 : ℝ^3) ρ)),
      ZeroBoundaryVectorSpace.gradient_apply_ae u] with x h1 h2 h3
    simp only [h3]
    rw [← h1, h2]
    rfl
  -- the value is the zero extension on the smaller ball
  have hext : (vectorWkpValueCLM V : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (ball (0 : ℝ^3) R)]
      Nonuniqueness.ballField ρ u := by
    filter_upwards [hval, ae_restrict_mem measurableSet_ball] with x hx hmem
    rw [hx, Nonuniqueness.ballField, Set.indicator_of_mem (hsub hmem)]
  have hparity : Symmetry.parity odd = sectorSign odd := by
    cases odd <;> rfl
  refine ⟨⟨toBallH1Field V, mem_sectorSubmodule_iff.mpr ⟨?_, ?_, ?_⟩⟩, hval, hgrad⟩
  · filter_upwards [hgrad, hdivae.filter_mono (ae_mono hle)] with x hx h0
    simp only [ballFieldsCLM_toBallH1Field]
    rw [show (∇ V : ℝ^3 → ℝ^(3 * 3)) x = _ from hx]
    exact h0
  · intro θ
    have hrot := hsec.ae_comp_groupElement θ false
    have hc := (measurePreserving_axisRotation_ball R θ).quasiMeasurePreserving.ae_eq_comp hext
    filter_upwards [hc, hext, ae_restrict_of_ae hrot] with x h1 h2 h3
    simp only [Function.comp_apply, ballFieldsCLM_toBallH1Field] at h1 ⊢
    rw [h1, h2]
    simpa [Symmetry.groupElement_false, axialRotation_apply, Symmetry.parity_false] using h3
  · have hrefl := hsec.ae_comp_groupElement 0 true
    have hc := (measurePreserving_equatorialReflection_ball R).quasiMeasurePreserving.ae_eq_comp
      hext
    filter_upwards [hc, hext, ae_restrict_of_ae hrefl] with x h1 h2 h3
    simp only [Function.comp_apply, ballFieldsCLM_toBallH1Field] at h1 ⊢
    rw [h1, h2, ← hparity]
    simpa [Symmetry.groupElement_true, axialRotation_zero] using h3

/-- The squared `L²(B(0, R))` norm of a function agreeing with an `L²(B(0, ρ))` class on `B(0, R)`
is at most the squared norm of the class, for `R ≤ ρ`. -/
theorem norm_sq_le_of_ae_eq_restrict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ R : ℝ} (hR : R ≤ ρ) (F : Lp E 2 (volume.restrict (ball (0 : ℝ^3) R)))
    (G : Lp E 2 (volume.restrict (ball (0 : ℝ^3) ρ)))
    (hFG : (F : ℝ^3 → E) =ᵐ[volume.restrict (ball (0 : ℝ^3) R)] G) : ‖F‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  rw [← L2.integral_norm_sq_eq_norm_sq, ← L2.integral_norm_sq_eq_norm_sq]
  calc ∫ x in ball (0 : ℝ^3) R, ‖F x‖ ^ 2 = ∫ x in ball (0 : ℝ^3) R, ‖G x‖ ^ 2 :=
        integral_congr_ae (by filter_upwards [hFG] with x hx; rw [hx])
    _ ≤ ∫ x in ball (0 : ℝ^3) ρ, ‖G x‖ ^ 2 := by
        refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun x ↦ by positivity)
          (ball_subset_ball hR).eventuallySubset
        exact (L2.integrable_inner G G).congr
          (Filter.Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)

/-- An integral over `B(0, ρ)`, `ρ ≥ 32`, of a function that vanishes where the compensation
does is the integral over `B(0, 32)`. -/
theorem setIntegral_ball_eq_of_compensation {ρ : ℝ} (hρ : 32 ≤ ρ) (F : ℝ^3 → ℝ)
    (hF : ∀ x, publishedCompensation.cartesianOperator x = 0 → F x = 0) :
    ∫ x in ball (0 : ℝ^3) ρ, F x = ∫ x in ball (0 : ℝ^3) 32, F x := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
    (ball_subset_ball hρ) fun x hx ↦ hF x ?_
  refine publishedCompensation_cartesianOperator_eq_zero_of_le ?_
  have h := hx.2
  rw [mem_ball_zero_iff, not_lt] at h
  exact h

/-- **Transfer of a ball capture estimate.** A capture estimate for the published compensation
on the sector subspace of `B(0, 32)` holds for every divergence-free field of `H¹₀(B(0, ρ))³`,
`ρ ≥ 32`, whose zero extension lies in the sector. -/
theorem capture_of_sectorSubmodule_capture {ρ : ℝ} (hρ : 32 ≤ ρ) {odd : Bool} {m : ℕ}
    (ψbar : Fin m → ℝ^3 → ℝ^3) (μ : Fin m → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hcap : ∀ f : sectorSubmodule 32 odd,
      (∫ x in ball (0 : ℝ^3) 32,
          ⟪publishedCompensation.cartesianOperator x (sectorValue odd f x), sectorValue odd f x⟫) -
        ∑ j, (∫ x in ball (0 : ℝ^3) 32, ⟪sectorValue odd f x,
          publishedCompensation.cartesianOperator x (ψbar j x)⟫) ^ 2 / μ j ≤
      M₁ * ‖sectorGradient odd f‖ ^ 2 + M₂ * ‖sectorValue odd f‖ ^ 2)
    (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3)) (hdiv : ZeroBoundaryVectorSpace.divergence u = 0)
    (hsec : Symmetry.IsInSector odd (Nonuniqueness.ballField ρ u)) :
    (∫ x in ball (0 : ℝ^3) ρ, ⟪publishedCompensation.cartesianOperator x
        (ZeroBoundaryVectorSpace.toLp u x), ZeroBoundaryVectorSpace.toLp u x⟫) -
      ∑ j, (∫ x in ball (0 : ℝ^3) ρ, ⟪ZeroBoundaryVectorSpace.toLp u x,
        publishedCompensation.cartesianOperator x (ψbar j x)⟫) ^ 2 / μ j ≤
      M₁ * ‖ZeroBoundaryVectorSpace.gradient u‖ ^ 2 +
        M₂ * ‖ZeroBoundaryVectorSpace.toLp u‖ ^ 2 := by
  obtain ⟨f, hfv, hfg⟩ := exists_sectorSubmodule_restrict hρ odd u hdiv hsec
  have hquad : ∫ x in ball (0 : ℝ^3) ρ, ⟪publishedCompensation.cartesianOperator x
      (ZeroBoundaryVectorSpace.toLp u x), ZeroBoundaryVectorSpace.toLp u x⟫ =
      ∫ x in ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x (sectorValue odd f x), sectorValue odd f x⟫ := by
    rw [setIntegral_ball_eq_of_compensation hρ _ fun x hx ↦ by
      rw [hx, zero_apply, inner_zero_left]]
    refine integral_congr_ae ?_
    filter_upwards [hfv] with x hx
    rw [show (sectorValue odd f : ℝ^3 → ℝ^3) x = _ from hx]
  have hlin : ∀ j, ∫ x in ball (0 : ℝ^3) ρ, ⟪ZeroBoundaryVectorSpace.toLp u x,
      publishedCompensation.cartesianOperator x (ψbar j x)⟫ =
      ∫ x in ball (0 : ℝ^3) 32, ⟪sectorValue odd f x,
        publishedCompensation.cartesianOperator x (ψbar j x)⟫ := by
    intro j
    rw [setIntegral_ball_eq_of_compensation hρ _ fun x hx ↦ by
      rw [hx, zero_apply, inner_zero_right]]
    refine integral_congr_ae ?_
    filter_upwards [hfv] with x hx
    rw [show (sectorValue odd f : ℝ^3 → ℝ^3) x = _ from hx]
  have hgrad : ‖sectorGradient odd f‖ ^ 2 ≤ ‖ZeroBoundaryVectorSpace.gradient u‖ ^ 2 :=
    norm_sq_le_of_ae_eq_restrict hρ _ _ hfg
  have hval : ‖sectorValue odd f‖ ^ 2 ≤ ‖ZeroBoundaryVectorSpace.toLp u‖ ^ 2 :=
    norm_sq_le_of_ae_eq_restrict hρ _ _ hfv
  rw [hquad]
  simp only [hlin]
  calc _ ≤ M₁ * ‖sectorGradient odd f‖ ^ 2 + M₂ * ‖sectorValue odd f‖ ^ 2 := hcap f
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hgrad hM₁)
        (mul_le_mul_of_nonneg_left hval hM₂)

end NavierStokes.Nonuniqueness.Ball
