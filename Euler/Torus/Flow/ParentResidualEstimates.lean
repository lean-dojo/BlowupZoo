/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ParentResidualEstimates.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.HalfHolderFourierMultiplier
public import Euler.Torus.Flow.CoframeDerivativeBounds
public import Euler.Torus.Flow.HigherVariations
public import Euler.Torus.Fourier.TruncatedParentAdmissibility
public import Euler.Torus.Hierarchy.Exponents
public import Euler.Torus.Hierarchy.SourceBounds

/-!
# The residual of the parent in labels: Bernstein's inequality and the bound (5.10)

By Bernstein's inequality `TorusEuler.exists_bandBernsteinJetBounds`, a field `g` on the torus with
frequencies at most `4 D` and supremum at most `A` has `|∇ᵐg| ≤ K_m A D ^ m`. For a flow `X` with
Jacobian and inverse Jacobian at most `D ≥ 1`, `TorusEuler.exists_parentResidualLabelJetBounds`
bounds the derivative of order `m` of such a field composed with `X` by `C_m A D ^ (6 m)`. The
velocity of `X` is smooth and periodic with `|∇ᵏU| ≤ V_n D ^ k`.
`Euler.Torus.Hierarchy.ParentResidualNorm` applies it to the residual of a stage.

## Motivation

How large is the residual `R_U` of the parent, read along the flow, in the weighted label norm?
The first mean equation of a step removes `R_U ∘ X` together with the quadratic forcing of the
wave (Subsection 5.1 of the paper), so the expansion needs `‖R_U ∘ X‖_[n] ≤ C_n λ^(-5/2)`,
equation (5.10) at the end of Subsection 5.2. The paper obtains it from three facts. The
residual has frequencies at most `4 D`, so Bernstein's inequality (B.1) bounds its derivatives
of order `m` by `C_m D ^ m ‖R_U‖_∞`. The composition bound (5.7) of Proposition 5.1 passes this
to `R_U ∘ X`. And the residual is small, (5.6). This module proves these steps for a
band-limited field and the flow of a smooth periodic velocity.

## The idea

A continuous field on the torus whose Fourier coefficients vanish above the frequency `4 D` is
a trigonometric polynomial, so its lift to `ℝ³` is smooth. It is also its own convolution with
the kernel of a fixed smooth cutoff, rescaled to the frequency `4 D`. Differentiating the
kernel `m` times costs `(4 D) ^ m` times the `L¹` norm of the derivative of order `m` of the
fixed kernel: this is Bernstein's inequality. The label derivatives of order `i` of the flow
cost at most `D ^ (5 i)`, so the composition with the flow turns `D ^ m` into `D ^ (6 m)`. If
the radius `ℓ` of the envelope satisfies `ℓ D ^ 6 ≤ 1`, a derivative weighted by `ℓ` costs
nothing, and the weighted norm of every order is at most a constant times the supremum of the
field. For the residual of a stage this supremum is at most `λ⁻³ ≤ λ^(-5/2)`.

## Main results

* **lemma** `TorusEuler.exists_bandBernsteinJetBounds`: Bernstein's inequality (B.1). There are
  constants `K_m ≥ 0` such that, for every continuous field `g` on the torus with values in `ℝ³`
  and supremum at most `A`, and every `D > 0`: if the Fourier coefficients of `g` vanish at all
  frequencies `ξ ∈ ℤ³` with `|ξ| > 4 D`, then the lift of `g` to `ℝ³` is smooth and
  `|∇ᵐg| ≤ K_m A D ^ m` at every point, for every `m`.
* **all** `TorusEuler.exists_parentResidualLabelJetBounds`: for every nonnegative sequence `V`
  there are constants `C_m ≥ 0` such that, for every flow `X` on `[0, T]`, `0 < T ≤ 1`, of a
  velocity `U` that is smooth and periodic on `[0, T] × ℝ³`, with the Jacobian of `X 0 t` and its
  inverse at most `D ≥ 1` and `|∇ᵏU| ≤ V_n D ^ k` for `2 ≤ k ≤ n`, and for every family `R(t)` of
  continuous fields on the torus with supremum at most `A` and frequencies at most `4 D` for
  `t ∈ [0, T]`: the field `a ↦ R(t)(X 0 t a)` is smooth, and its derivative of order `m` is at
  most `C_m A D ^ (6 m)`.
* **lemma** `TorusEuler.hierarchyFiniteWordNorm_false_label_le_of_iteratedFDeriv`: if the fields
  `f(t, ·)` on `ℝ³` are smooth with `|∇ᵐf| ≤ C_m A D ^ (6 m)` for `m ≤ n`, and `ℓ ≥ 0` with
  `ℓ D ^ 6 ≤ 1`, then the weighted norm `‖f‖_[n]`, the sum over the coordinate derivatives of
  order at most `n` of `ℓ` to the order times the supremum, is finite and at most `A` times a
  sum of the constants `C_m`.
* **lemma** `TorusEuler.parentResidual_invCube_le_parentSmall`: `Λ⁻³ ≤ Λ^(-5/2)` for `Λ ≥ 1`, so
  the bound (T2) of Theorem 7.1 for the residual of a stage gives the hypothesis (5.6) of the
  next step.

## Relations

Bernstein's inequality rests on `TorusEuler.bernstein_lift_of_band` and
`TorusEuler.finiteFourierSum_mFourierCoeff_eq_of_band` (`Euler.Torus.Fourier.CutoffBounds`), with
the kernel `TorusEuler.cutoffSchwartzKernel` (`Euler.Torus.Fourier.Convolution`) of the cutoff
`TorusEuler.dyadicMultiplierCutoff` (`Euler.Torus.Endpoint.HalfHolderFourierMultiplier`). The
bound for the residual uses `TorusEuler.exists_forward_flowJetBounds`
(`Euler.Torus.Flow.HigherVariations`) and `TorusEuler.norm_iteratedFDeriv_parentComposition_le`
(`Euler.Torus.Flow.CoframeDerivativeBounds`). The weighted norm is
`TorusEuler.hierarchyFiniteWordNorm` (`Euler.Torus.Hierarchy.ProductEstimates`) in the
directions `TorusEuler.hierarchyLabelDirection` (`Euler.Torus.Hierarchy.SourceBounds`).

`TorusEuler.InductiveEulerStage.OnSlab.exists_residualProfile_unweightedSeminorm_bound`
(`Euler.Torus.Hierarchy.ParentResidualNorm`) is (5.10) for the residual of a stage, proved from
`exists_parentResidualLabelJetBounds`. Bernstein's inequality is also used for the derivatives
of the velocity of a stage, in `TorusEuler.exists_parentVelocityJetBounds`
(`Euler.Torus.Induction.ParentVelocityEstimates`) and
`Euler.Torus.Induction.StageVelocityJetBounds`, and in
`Euler.Torus.Amplification.LaterPhysicalAmplification`,
`Euler.Torus.Limit.InductiveStages` and `Euler.Torus.Terminal.ParentTimeBand`. The
statement on the weighted norm is used for the coefficients of the mean equation in
`Euler.Torus.Endpoint.MeanCoefficientBudgets`.

## What stays open

That the residual of a stage has frequencies at most `4 D` and supremum at most `λ^(-5/2)`, and
the bounds for the Jacobians and for the derivatives of the velocity, are hypotheses here. The
stages of the induction supply them, clauses (T1) and (T2) of Theorem 7.1. The module does not
put the steps together for a stage: `Euler.Torus.Hierarchy.ParentResidualNorm` does. Bernstein's
inequality is proved for fields with values in `ℝ³`, where Lemma B.1 of the paper allows any
normed space. Its constants are `4 ^ m` times an integral of a fixed kernel and are not
computed. The Hölder form of the weighted norm is not treated here.
-/

@[expose] public section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff SchwartzMap

namespace TorusEuler

noncomputable section

private theorem norm_parentRealPart_le_one : ‖periodicRealPartVector‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [periodicRealPartVector_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm (v i)) _

/-- The Fourier-band Bernstein estimate of Appendix B in Fréchet operator norm. There are
constants `K m ≥ 0` such that, for every continuous field `g` on the torus with values in `Vec3`,
every `D > 0` and every `A ≥ 0` with `‖g‖ ≤ A` in the supremum norm: if the Fourier coefficients
of `g` vanish at every frequency `ξ ∈ ℤ³` with `|ξ| > 4 * D`, then the periodic lift of `g` to
`ℝ³` is smooth, and its derivative of order `m` has norm at most `K m * A * D ^ m` at every
point. This is (B.1) of Lemma B.1 of the paper for vector fields. It bounds the derivatives of
the velocity of a parent and of its residual, whose frequencies are bounded. The proof writes
the lift as a convolution with the rescaled kernel of a fixed smooth cutoff, so `K m` is `4 ^ m`
times the `L¹` norm of the derivative of order `m` of that kernel. -/
theorem exists_bandBernsteinJetBounds : ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
    ∀ (g : C(UnitAddTorus (Fin 3), Vec3)) {D A : ℝ}, 0 < D → 0 ≤ A → ‖g‖ ≤ A →
      (∀ k, 4 * D < ‖latticeVector k‖ →
        mFourierCoeff (fun z => periodicComplexifyVector (g z)) k = 0) →
      ContDiff ℝ ∞ (fun x => g (toUnitTorus x)) ∧
      ∀ m : ℕ, ∀ x : Vec3,
        ‖iteratedFDeriv ℝ m (fun y => g (toUnitTorus y)) x‖ ≤ K m * A * D ^ m := by
  -- `Q` is the kernel of a fixed smooth cutoff, `B m` the `L¹` norm of its derivative of order `m`
  let ψ : Vec3 → ℝ := dyadicMultiplierCutoff
  have hout (ξ : Vec3) (h : 2 < ‖ξ‖) : ψ ξ = 0 := dyadicMultiplierCutoff_zero ξ h.le
  let Q := cutoffSchwartzKernel hout dyadicMultiplierCutoff_smooth
  let B (m : ℕ) : ℝ := ∫ y : Vec3, ‖iteratedFDeriv ℝ m (Q : Vec3 → ℂ) y‖
  have hB (m : ℕ) : 0 ≤ B m := integral_nonneg fun _ => norm_nonneg _
  have hInt (m : ℕ) : Integrable
      (fun y : Vec3 => ‖iteratedFDeriv ℝ m (Q : Vec3 → ℂ) y‖) := by
    simpa only [pow_zero, one_mul] using Q.integrable_pow_mul_iteratedFDeriv volume 0 m
  refine ⟨fun m => (4 : ℝ) ^ m * B m,
    fun m => mul_nonneg (by positivity) (hB m), ?_⟩
  intro g D A hD hA hg hband
  -- the complexification `gC` of `g` has the same bound and the same band
  let gC : C(UnitAddTorus (Fin 3), ComplexEuclideanVec3) :=
    ⟨fun z => periodicComplexifyVector (g z), periodicComplexifyVector.continuous.comp g.continuous⟩
  have hgC : ‖gC‖ ≤ A := (ContinuousMap.norm_le gC hA).mpr fun z => by
    change ‖periodicComplexifyVector (g z)‖ ≤ A
    rw [norm_periodicComplexifyVector]
    exact (g.norm_coe_le_norm z).trans hg
  have hbandC : ∀ k, 4 * D < ‖latticeVector k‖ → mFourierCoeff gC k = 0 := hband
  -- a band-limited field is a finite Fourier sum, hence smooth
  have hC : ContDiff ℝ ∞ (fun x => gC (toUnitTorus x)) := by
    rw [← finiteFourierSum_mFourierCoeff_eq_of_band gC (4 * D) hbandC]
    exact contDiff_lift_finiteFourierSum _ _
  have hRe : (fun x => g (toUnitTorus x)) =
      periodicRealPartVector ∘ (fun x => gC (toUnitTorus x)) :=
    funext fun x => (periodicRealPartVector_complexifyVector (g (toUnitTorus x))).symm
  refine ⟨?_, ?_⟩
  · rw [hRe]
    exact periodicRealPartVector.contDiff.comp hC
  · intro m x
    -- Bernstein's inequality along each tuple of directions gives the operator norm
    have hJet : ‖iteratedFDeriv ℝ m (fun y => gC (toUnitTorus y)) x‖ ≤
        (4 * D) ^ m * B m * A := by
      refine ContinuousMultilinearMap.opNorm_le_bound
        (mul_nonneg (mul_nonneg (by positivity) (hB m)) hA) fun v => ?_
      have hProd : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
      have hDir : (∫ y : Vec3, ‖iteratedFDeriv ℝ m (Q : Vec3 → ℂ) y v‖) ≤
          B m * ∏ i, ‖v i‖ := by
        change _ ≤ (∫ y : Vec3, ‖iteratedFDeriv ℝ m (Q : Vec3 → ℂ) y‖) * _
        rw [← integral_mul_const]
        exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((hInt m).mul_const _) (Eventually.of_forall fun y => (iteratedFDeriv ℝ m
            (Q : Vec3 → ℂ) y).le_opNorm v)
      calc
        _ ≤ (4 * D) ^ m * (∫ y : Vec3, ‖iteratedFDeriv ℝ m (Q : Vec3 → ℂ) y v‖) * ‖gC‖ :=
          bernstein_lift_of_band hout dyadicMultiplierCutoff_smooth dyadicMultiplierCutoff_unit
            hD gC hbandC v x
        _ ≤ (4 * D) ^ m * (B m * ∏ i, ‖v i‖) * A := by
          calc
            _ ≤ (4 * D) ^ m * (B m * ∏ i, ‖v i‖) * ‖gC‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDir (by positivity)) (norm_nonneg _)
            _ ≤ _ := mul_le_mul_of_nonneg_left hgC
              (mul_nonneg (by positivity) (mul_nonneg (hB m) hProd))
        _ = _ := by ring
    -- taking the real part does not increase the norm
    rw [hRe]
    calc
      _ ≤ ‖periodicRealPartVector‖ * ‖iteratedFDeriv ℝ m (fun y => gC (toUnitTorus y)) x‖ :=
        periodicRealPartVector.norm_iteratedFDeriv_comp_left hC.contDiffAt (by simp)
      _ ≤ (4 * D) ^ m * B m * A := by
        exact (mul_le_mul_of_nonneg_right norm_parentRealPart_le_one
          (norm_nonneg _)).trans (by simpa only [one_mul] using hJet)
      _ = _ := by rw [mul_pow]; ring

/-- The physical parent residual pulled back by the actual forward label flow
is smooth and obeys the pointwise form of (5.7), with the scale factor `D ^ (6 * m)`. Precisely,
for every nonnegative sequence `V` there are constants `C m ≥ 0` with the following property.
Let `X` be a flow on `[0, T]`, `0 < T ≤ 1`, of a velocity `U` that is smooth and periodic on
`[0, T] × ℝ³`, let `D ≥ 1` bound the Jacobian of `X 0 t` and its inverse, and let
`‖∇ᵏU‖ ≤ V n * D ^ k` for `2 ≤ k ≤ n`. Let `R t` be continuous fields on the torus that, for
`t ∈ [0, T]`, have supremum norm at most `A` and Fourier coefficients zero at all frequencies of
length above `4 * D`. Then for `t ∈ [0, T]` the field `a ↦ R t (X 0 t a)` is smooth, and its
derivative of order `m` has norm at most `C m * A * D ^ (6 * m)` at every label. With
`A = λ ^ (-5/2)` this is the bound behind (5.10) of the paper, and
`InductiveEulerStage.OnSlab.exists_residualProfile_unweightedSeminorm_bound` applies it to the
residual of a stage. The proof combines Bernstein's inequality for `R t`, the bounds
`exists_forward_flowJetBounds` for the flow, and the composition rule. -/
theorem exists_parentResidualLabelJetBounds (V : ℕ → ℝ) (hV : ∀ m, 0 ≤ V m) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T D A : ℝ}, 0 < T → T ≤ 1 → 1 ≤ D →
        0 ≤ A → IsLabelFlowOn U X (Icc 0 T) →
        ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
        (∀ n ≥ 2, ∀ k, 2 ≤ k → k ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
          ‖iteratedFDeriv ℝ k (U t) x‖ ≤ V n * D ^ k) →
        ∀ R : ℝ → C(UnitAddTorus (Fin 3), Vec3),
          (∀ t ∈ Icc 0 T, ‖R t‖ ≤ A) →
          (∀ t ∈ Icc 0 T, ∀ k, 4 * D < ‖latticeVector k‖ →
            mFourierCoeff (fun z => periodicComplexifyVector (R t z)) k = 0) →
          ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (fun a => R t (toUnitTorus (X 0 t a))) ∧
            ∀ m : ℕ, ∀ a : Vec3,
              ‖iteratedFDeriv ℝ m (fun b => R t (toUnitTorus (X 0 t b))) a‖ ≤
                C m * A * D ^ (6 * m) := by
  obtain ⟨K, hK, hBernstein⟩ := exists_bandBernsteinJetBounds
  obtain ⟨F, hF, hFlow⟩ := exists_forward_flowJetBounds V hV
  let K₀ (m : ℕ) := ∑ i ∈ Finset.range (m + 1), K i
  let F₀ (m : ℕ) := 1 + ∑ i ∈ Finset.range (m + 1), F i
  have hK₀ (m : ℕ) : 0 ≤ K₀ m := Finset.sum_nonneg fun i _ => hK i
  have hF₀ (m : ℕ) : 1 ≤ F₀ m :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hF i)
  let C (m : ℕ) := (m.factorial : ℝ) * K₀ m * (F₀ m) ^ m
  have hC (m : ℕ) : 0 ≤ C m := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK₀ m))
    (pow_nonneg (zero_le_one.trans (hF₀ m)) m)
  refine ⟨C, hC, ?_⟩
  intro U X T D A hT hT₁ hD hA hX hU hPer hJac hInv hVel R hR hBand t ht
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  -- Bernstein's inequality for the residual, and the smoothness of the time slice of the flow
  obtain ⟨hRsmooth, hRjet⟩ := hBernstein (R t) hD₀ hA (hR t ht) (hBand t ht)
  have hXsmooth (m : ℕ) : ContDiff ℝ m (X 0 t) :=
    (hX.labelJets_evolve m hT hU hPer).1 t ht
  have hXinf : ContDiff ℝ ∞ (X 0 t) := contDiff_iff_forall_nat_le.mpr fun m _ => hXsmooth m
  refine ⟨hRsmooth.comp hXinf, fun m a => ?_⟩
  -- the composition rule, with the bounds for the flow and for the residual as its two inputs
  apply norm_iteratedFDeriv_parentComposition_le (hRsmooth.of_le (by simp)) (hXsmooth m)
    a hD (hF₀ m) (hK₀ m) hA
  · intro i hi him
    have hSum : F i ≤ F₀ m := by
      apply le_trans (Finset.single_le_sum (f := F) (fun j _ => hF j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le him)))
      exact le_add_of_nonneg_left zero_le_one
    calc
      _ ≤ F i * D ^ (5 * i - 4) :=
        hFlow hT hT₁ hD hX hU hPer hJac hInv hVel i hi t ht a
      _ ≤ F₀ m * D ^ (5 * i) := mul_le_mul hSum
        (pow_le_pow_right₀ hD (Nat.sub_le _ _)) (pow_nonneg hD₀.le _) (zero_le_one.trans (hF₀ m))
  · intro i him
    have hSum : K i ≤ K₀ m := Finset.single_le_sum (f := K) (fun j _ => hK j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le him))
    exact (hRjet i (X 0 t a)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hSum hA) (pow_nonneg hD₀.le _))

/-- The preceding round's bound (T2) implies the parent-small residual
hypothesis (5.6) at the current frequency: for `Λ ≥ 1`, `Λ ^ (-3) ≤ Λ ^ (-5/2)`, where `-5/2` is
`hierarchyMeanExponent 2`, the exponent of the first mean correction. In Theorem 7.1 of the
paper the residual of the stage `j - 1` is at most `λ_j ^ (-3)`, and the step with the frequency
`λ = λ_j` asks for `λ ^ (-5/2)`. The proof is the monotonicity of a power with base at least
one in its exponent. -/
theorem parentResidual_invCube_le_parentSmall {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Λ ^ (-3 : ℝ) ≤ Λ ^ hierarchyMeanExponent 2 :=
  Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num [hierarchyMeanExponent])

section LabelWord

variable {T G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Each weighted label derivative introduces one factor of the label radius. -/
theorem phaseOperatorWord_hierarchyLabelDirection_eq_smul
    (ell : ℝ) {f : Vec3 → G} (hf : ContDiff ℝ ∞ f) (w : List (Fin 3)) (x : Vec3) :
    phaseOperatorWord (hierarchyLabelDirection ell) w f x =
      ell ^ w.length • spatialDerivativeWord w f x := by
  change phaseOperatorWord (fun i (_ : Vec3) => ell • coordinateDirection i) w f x = _
  simpa only [spatialDerivativeWord, List.map_const', List.prod_replicate] using
    (phaseOperatorWord_scaled_directions (fun _ : Fin 3 => ell)
      (D := fun i (_ : Vec3) => coordinateDirection i) (fun _ => contDiff_const) hf w x)

/-- The small label radius absorbs the factor of the parent scale in each
Fréchet derivative. -/
theorem norm_hierarchyLabelWord_le_of_iteratedFDeriv
    {ell D A C : ℝ} (hell : 0 ≤ ell) (hscale : ell * D ^ 6 ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) {f : Vec3 → G} (hf : ContDiff ℝ ∞ f)
    (w : List (Fin 3)) (x : Vec3)
    (hjet : ‖iteratedFDeriv ℝ w.length f x‖ ≤ C * A * D ^ (6 * w.length)) :
    ‖phaseOperatorWord (hierarchyLabelDirection ell) w f x‖ ≤ C * A := by
  have hD : 0 ≤ D ^ 6 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul]
    exact sq_nonneg _
  have hnorm : ‖spatialDerivativeWord w f x‖ ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
    rw [spatialDerivativeWord_eq_iteratedFDeriv hf]
    simpa only [norm_coordinateDirection, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ w.length f x).le_opNorm (fun i => coordinateDirection (w.get i))
  rw [phaseOperatorWord_hierarchyLabelDirection_eq_smul ell hf w x,
    norm_smul, Real.norm_of_nonneg (pow_nonneg hell _)]
  calc
    _ ≤ ell ^ w.length * ‖iteratedFDeriv ℝ w.length f x‖ :=
      mul_le_mul_of_nonneg_left hnorm (pow_nonneg hell _)
    _ ≤ ell ^ w.length * (C * A * D ^ (6 * w.length)) :=
      mul_le_mul_of_nonneg_left hjet (pow_nonneg hell _)
    _ = (ell * D ^ 6) ^ w.length * (C * A) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (pow_le_one₀ (mul_nonneg hell hD) hscale) (mul_nonneg hC hA)

/-- The pointwise bounds give bounded jet ranges and the finite pure label
derivative norm of Proposition 5.1. Let `f t` be smooth fields on `ℝ³`, and let `ell ≥ 0`,
`ell * D ^ 6 ≤ 1` and `A ≥ 0`. If `‖∇ᵐ(f t)(x)‖ ≤ C m * A * D ^ (6 * m)` for all `m ≤ n`, all `t`
and all `x`, with `C m ≥ 0`, then for every sorted word of at most `n` coordinate directions the
values of the corresponding derivative, weighted by `ell` per derivative, are bounded, and the
finite norm of order `n`, the sum over these words of the suprema, is at most `A` times the sum
of the `C` of the word lengths. This finite norm is `‖f‖_[n]` of the paper for a field without
a phase, so the statement is the step from (5.7) to (5.8).
`Euler.Torus.Endpoint.MeanCoefficientBudgets` uses it for the coefficients of the mean
equation. Each weighted word is bounded by `norm_hierarchyLabelWord_le_of_iteratedFDeriv`. -/
theorem hierarchyFiniteWordNorm_false_label_le_of_iteratedFDeriv
    {ell D A : ℝ} {C : ℕ → ℝ}
    (hell : 0 ≤ ell) (hscale : ell * D ^ 6 ≤ 1) (hA : 0 ≤ A)
    {f : T → Vec3 → G} (hf : ∀ t, ContDiff ℝ ∞ (f t)) (n : ℕ)
    (hC : ∀ m ≤ n, 0 ≤ C m)
    (hjets : ∀ m ≤ n, ∀ t x, ‖iteratedFDeriv ℝ m (f t) x‖ ≤ C m * A * D ^ (6 * m)) :
    (∀ w ∈ hierarchyAdmissibleWords (Fin 3) n,
      BddAbove (hierarchyJetValues False (hierarchyLabelDirection ell) w f)) ∧
    hierarchyFiniteWordNorm False (hierarchyLabelDirection ell) n f ≤
      (∑ w ∈ hierarchyAdmissibleWords (Fin 3) n, C w.length) * A := by
  have hterm (w : List (Fin 3)) (hw : w ∈ hierarchyAdmissibleWords (Fin 3) n) :
      ∀ r ∈ hierarchyJetValues False (hierarchyLabelDirection ell) w f, r ≤ C w.length * A := by
    have hn := (mem_hierarchyAdmissibleWords.mp hw).1
    rintro _ (rfl | ⟨t, x, rfl⟩ | ⟨hfalse, _⟩)
    · exact mul_nonneg (hC _ hn) hA
    · exact norm_hierarchyLabelWord_le_of_iteratedFDeriv hell hscale hA (hC _ hn) (hf t) w x
        (hjets w.length hn t x)
    · exact hfalse.elim
  refine ⟨fun w hw => ⟨C w.length * A, hterm w hw⟩, ?_⟩
  unfold hierarchyFiniteWordNorm
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun w hw => csSup_le ⟨0, Or.inl rfl⟩ (hterm w hw)

end LabelWord

end

end TorusEuler
