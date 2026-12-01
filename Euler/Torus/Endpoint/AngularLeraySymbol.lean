/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AngularLeraySymbol.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Density
public import Euler.Torus.Endpoint.FreezingOperatorBounds
public import Euler.Torus.Fourier.PeriodicMultiplierBounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The symbol of the Leray projection, on vectors and on paths in time

At a frequency `ξ ≠ 0` the Leray projection removes the component along `ξ`, and we define this
symbol for real `ξ`, with a version for paths in time that first subtracts the time mean. The main
estimate is `TorusEuler.exists_angularLeray_jet_bound`: for every `n` there is `D ≥ 1` such that the
`i`-th derivative of the symbol at `ξ ≠ 0` has norm at most `(D / ‖ξ‖) ^ i` for `i ≤ n`.
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` uses it with `n = 5` to bound five derivatives of
`TorusEuler.angularLeray` and `TorusEuler.angularTimeLeray`.

## Motivation

Lemma A.2 of the paper (Appendix A) inverts the operator `v ↦ R (B v)` in Hölder spaces by
freezing the coefficient `B` at a label. The frozen operator is a Fourier multiplier whose symbol
is built from the symbol `r` of the projection `R`. What are these symbols as functions of a real
frequency, and how large are their derivatives? The lemma has two cases: `R = P`, the Leray
projection of fields with values in `ℝ³`, and `R = P Q` for fields with values in the paths
`L²((0, T]; ℝ³)`, where `Q` subtracts the time mean. The lemma serves Theorem A.1 and, through
it, Theorem 4.2, the inverse that selects the mean corrections of the construction.

## The idea

At a frequency `ξ ≠ 0` the Leray projection removes the component along `ξ`, so its symbol is
`r(ξ) v = v - (ξ·v / |ξ|²) ξ`, and at `ξ = 0` it is the identity. This is an orthogonal projection
that depends only on the direction of `ξ`. A function that is homogeneous of degree zero has an
`n`-th derivative that is homogeneous of degree `-n`, and on the unit sphere this derivative is
bounded by compactness. Hence `‖Dⁿ r(ξ)‖ ≤ Cₙ / |ξ|ⁿ`, the form of bound that the kernel estimate
on dyadic annuli needs.

A matrix acts on a path in time by acting at each time, and this action has norm at most the norm
of the matrix. Subtracting the time mean is an orthogonal projection of the path space that
commutes with every such action. The path symbol is the product of the two. So it is again an
orthogonal projection, it is homogeneous of degree zero, and each of its derivatives in `ξ` is at
most as large as the same derivative of `r`.

On an integer frequency the real symbol agrees with the complex Fourier symbol of the Leray
projection, applied to the real and the imaginary part of a coefficient.

## Main results

* **definition** `TorusEuler.angularLeray`: the symbol `ξ ↦ 1 - e ⊗ e`, `e = ξ / |ξ|`, of the
  Leray projection at a real frequency; it is the identity at `ξ = 0`.
* **definition** `TorusEuler.angularTimeLeray`: the symbol of `P Q` on `L²((0, T]; ℝ³)`: subtract
  the time mean, then apply `angularLeray ξ` at each time.
* **lemma** `TorusEuler.angularLeray_isSymmetricProjection` and
  `TorusEuler.angularTimeLeray_isSymmetricProjection`: both symbols are orthogonal projections,
  the second for `T > 0`.
* **lemma** `TorusEuler.exists_angularLeray_jet_bound`: for every order `n` there is `D ≥ 1` with
  `‖Dⁱ r(ξ)‖ ≤ (D / ‖ξ‖)ⁱ` for `r = angularLeray`, all `ξ ≠ 0` and all `i ≤ n`.
* **lemma** `TorusEuler.norm_iteratedFDeriv_angularTimeLeray_le`: for `T > 0` and `ξ ≠ 0`, the
  `i`-th derivative of the path symbol has norm at most that of the `i`-th derivative of
  `angularLeray`.
* **lemma** `TorusEuler.lerayMode_eq_angularLeray_complex_parts`: at an integer frequency `k` the
  complex symbol `lerayMode k` acts on a coefficient in `ℂ³` as `angularLeray` at the real vector
  of `k` acts on its real and imaginary parts.

## Relations

The time integral and the subtraction of the time mean are `TorusEuler.endpointIntegral` and
`TorusEuler.endpointSubtractMean` of `Euler.Torus.Endpoint.Density`, and the complex symbol is
`TorusEuler.lerayMode` of `Euler.Torus.Fourier.TorusLerayModes`.
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` uses the jet bound with `n = 5`, the five
derivatives in the proof of Lemma A.2, together with the comparison of the path symbol and the
identification with `lerayMode`. `Euler.Torus.Endpoint.ConcreteProjection` builds the Leray
projections of the Hölder spaces from the two symbols, `Euler.Torus.Endpoint.MixedProjection`
shows that the weak `L²` projection acts on Fourier coefficients by `angularTimeLeray`, and
`Euler.Torus.Endpoint.ConcreteInverses` passes both symbols to the freezing argument.
`Euler.Torus.Fourier.PressureHessianMultiplier` uses `1 - angularLeray ξ` as the symbol of the
pressure Hessian.

## What stays open

The constant `D` of the jet bound comes from compactness of the unit sphere and is not computed.
Nothing here is an estimate for an operator on functions: the multipliers with these symbols are
bounded on the Hölder space in `Euler.Torus.Endpoint.HalfHolderFourierMultiplier`, and the
inverse of the frozen symbol is treated in `Euler.Torus.Endpoint.FreezingSymbol` and
`Euler.Torus.Endpoint.FreezingOperatorBounds`.
-/

@[expose] public section

open ContinuousLinearMap MeasureTheory Set
open scoped InnerProductSpace ContDiff

namespace TorusEuler

local notation "SpatialOperator" => (Vec3 →L[ℝ] Vec3)
local notation "Punctured" => ({0}ᶜ : Set Vec3)

/-- The Leray projection at a real spatial frequency, with identity at zero: the operator on `ℝ³`
that removes from a vector its component along `ξ`. It is the symbol `r(ξ)` of the projection `P`
in the proof of Lemma A.2, and the frozen multipliers of
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` are built from it. -/
noncomputable def angularLeray (ξ : Vec3) : SpatialOperator :=
  1 - InnerProductSpace.rankOne ℝ (NormedSpace.normalize ξ) (NormedSpace.normalize ξ)

/-- At the zero frequency the symbol is the identity. -/
@[simp] theorem angularLeray_zero : angularLeray 0 = 1 := by
  simp [angularLeray]

/-- The symbol subtracts from `v` its orthogonal projection onto the line of `ξ`. For `ξ = 0`
nothing is subtracted, since the quotient by `‖ξ‖ ^ 2` is then zero. -/
theorem angularLeray_apply (ξ v : Vec3) :
    angularLeray ξ v = v - (⟪ξ, v⟫_ℝ / ‖ξ‖ ^ 2) • ξ := by
  simp only [angularLeray, sub_apply, InnerProductSpace.rankOne_apply,
    NormedSpace.normalize, real_inner_smul_left, smul_smul]
  have h : ‖ξ‖⁻¹ * ⟪ξ, v⟫_ℝ * ‖ξ‖⁻¹ = ⟪ξ, v⟫_ℝ / ‖ξ‖ ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  rw [h]
  rfl

/-- For every frequency `ξ` the symbol `angularLeray ξ` is an orthogonal projection of `ℝ³`: it is
idempotent and symmetric. The freezing argument asks this of the symbol of its projection
(`Euler.Torus.Endpoint.ConcreteInverses`). For `ξ ≠ 0` the symbol is the complement of the
rank-one projection onto the unit vector `ξ / ‖ξ‖`, and for `ξ = 0` it is the identity. -/
theorem angularLeray_isSymmetricProjection (ξ : Vec3) :
    (angularLeray ξ : Vec3 →ₗ[ℝ] Vec3).IsSymmetricProjection := by
  by_cases hξ : ξ = 0
  · subst ξ
    simpa only [angularLeray_zero] using
      (IsStarProjection.one SpatialOperator).isSymmetricProjection
  · exact
      (InnerProductSpace.isStarProjection_rankOne_self (NormedSpace.norm_normalize hξ)).one_sub
        |>.isSymmetricProjection

/-- The symbol has operator norm at most one, as every orthogonal projection has. -/
theorem norm_angularLeray_le (ξ : Vec3) : ‖angularLeray ξ‖ ≤ 1 :=
  (angularLeray_isSymmetricProjection ξ).isStarProjection.norm_le

/-- The symbol is homogeneous of degree zero: it does not change when the frequency is multiplied
by a positive number. -/
theorem angularLeray_pos_smul {c : ℝ} (hc : 0 < c) (ξ : Vec3) :
    angularLeray (c • ξ) = angularLeray ξ := by
  simp [angularLeray, NormedSpace.normalize_smul_of_pos hc]

/-- The symbol is even in the frequency. -/
@[simp] theorem angularLeray_neg (ξ : Vec3) : angularLeray (-ξ) = angularLeray ξ := by
  ext v : 1
  simp [angularLeray_apply, neg_div]

/-- Away from the zero frequency the symbol is of class `Cⁿ` for every `n`, the smooth and the
analytic class included. -/
theorem contDiffOn_angularLeray {n : ℕ∞ω} : ContDiffOn ℝ n angularLeray Punctured := by
  have hnorm : ContDiffOn ℝ n (fun x : Vec3 => ‖x‖) Punctured :=
    fun x hx => (contDiffAt_norm ℝ (by simpa using hx)).contDiffWithinAt
  have hnormalize : ContDiffOn ℝ n (NormedSpace.normalize : Vec3 → Vec3) Punctured := by
    unfold NormedSpace.normalize
    exact (hnorm.inv fun x hx => norm_ne_zero_iff.mpr (by simpa using hx)).smul contDiffOn_id
  let rankOne : Vec3 →L[ℝ] Vec3 →L[ℝ] SpatialOperator := InnerProductSpace.rankOne ℝ
  have houter : ContDiff ℝ n (⇑rankOne) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Vec3) (F := Vec3 →L[ℝ] SpatialOperator) rankOne
  have hcomp := houter.comp_contDiffOn hnormalize
  have hdiag := hcomp.clm_apply hnormalize
  have hconst : ContDiffOn ℝ n (fun _ : Vec3 => (1 : SpatialOperator)) Punctured :=
    contDiffOn_const
  exact hconst.sub hdiag

private theorem angularLeray_contDiffAt {n : ℕ∞ω} {ξ : Vec3} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ n angularLeray ξ :=
  contDiffOn_angularLeray.contDiffAt (isOpen_compl_singleton.mem_nhds (by simpa using hξ))

/-- Positive rescaling of the frequency scales the order-`n` derivative by degree `-n`. -/
theorem iteratedFDeriv_angularLeray_pos_smul (n : ℕ) {c : ℝ} (hc : 0 < c)
    {ξ : Vec3} (hξ : ξ ≠ 0) :
    iteratedFDeriv ℝ n angularLeray ξ =
      c ^ n • iteratedFDeriv ℝ n angularLeray (c • ξ) := by
  let L : SpatialOperator := c • ContinuousLinearMap.id ℝ Vec3
  have hL (x : Vec3) : L x = c • x := rfl
  have hpreimage : L ⁻¹' Punctured = Punctured := by
    ext x
    simp [hL, hc.ne']
  have hcomp : angularLeray ∘ L = angularLeray := by
    funext x
    exact angularLeray_pos_smul hc x
  have hmem : L ξ ∈ Punctured := by
    simp [hL, hc.ne', hξ]
  have hpreUnique : UniqueDiffOn ℝ (L ⁻¹' Punctured) := by
    rw [hpreimage]
    exact isOpen_compl_singleton.uniqueDiffOn
  have h := L.iteratedFDerivWithin_comp_right (n := n) contDiffOn_angularLeray
    isOpen_compl_singleton.uniqueDiffOn hpreUnique hmem le_rfl
  rw [hpreimage, hcomp, hL] at h
  rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_compl_singleton.uniqueDiffOn
      (angularLeray_contDiffAt hξ) (by simpa using hξ),
    iteratedFDerivWithin_eq_iteratedFDeriv isOpen_compl_singleton.uniqueDiffOn
      (angularLeray_contDiffAt (smul_ne_zero hc.ne' hξ))
      (by simpa only [mem_compl_iff, mem_singleton_iff] using smul_ne_zero hc.ne' hξ)] at h
  rw [h]
  ext v : 1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL, _root_.smul_apply]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n angularLeray (c • ξ)).map_smul_univ (fun _ => c) v

private theorem exists_norm_iteratedFDeriv_angularLeray_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Vec3, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ n angularLeray ξ‖ ≤ C / ‖ξ‖ ^ n := by
  have hcont : ContinuousOn (fun ξ => iteratedFDeriv ℝ n angularLeray ξ) Punctured := by
    refine ((contDiffOn_angularLeray (n := n)).continuousOn_iteratedFDerivWithin (m := n)
      le_rfl isOpen_compl_singleton.uniqueDiffOn).congr ?_
    intro x hx
    exact (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_compl_singleton.uniqueDiffOn
      (angularLeray_contDiffAt (by simpa using hx)) hx).symm
  have hsphere : Metric.sphere (0 : Vec3) 1 ⊆ Punctured := by
    intro x hx
    have hxnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    simp [norm_ne_zero_iff.mp (hxnorm.symm ▸ one_ne_zero)]
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Vec3) 1).bddAbove_image (hcont.norm.mono hsphere)
  refine ⟨max 0 C, le_max_left _ _, fun ξ hξ => ?_⟩
  let e := NormedSpace.normalize ξ
  have he1 : ‖e‖ = 1 := NormedSpace.norm_normalize hξ
  have he : e ≠ 0 := norm_ne_zero_iff.mp (he1.symm ▸ one_ne_zero)
  have hesphere : e ∈ Metric.sphere (0 : Vec3) 1 := by simpa [dist_zero_right] using he1
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hξe : ‖ξ‖ • e = ξ := NormedSpace.norm_smul_normalize ξ
  have hscaling := iteratedFDeriv_angularLeray_pos_smul n hnorm he
  rw [hξe] at hscaling
  have hbound : ‖iteratedFDeriv ℝ n angularLeray e‖ ≤ max 0 C :=
    (hC ⟨e, hesphere, rfl⟩).trans (le_max_right _ _)
  apply (le_div_iff₀ (pow_pos hnorm n)).mpr
  rw [mul_comm, ← abs_of_nonneg (pow_nonneg hnorm.le n), ← Real.norm_eq_abs,
    ← norm_smul, ← hscaling]
  exact hbound

/-- The spatial Leray symbol has a uniform quantitative bound through each fixed derivative order:
for every `n` there is a constant `D ≥ 1` such that the `i`-th derivative of `angularLeray` at
`ξ` has norm at most `(D / ‖ξ‖) ^ i`, for every `ξ ≠ 0` and every `i ≤ n`.
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` uses it with `n = 5` to bound the derivatives
of the frozen inverse symbols. The proof bounds the `i`-th derivative on the unit sphere by
compactness and carries the bound to every `ξ ≠ 0` by homogeneity of degree `-i`; the constant
`D` is one plus the sum of the bounds on the sphere. -/
theorem exists_angularLeray_jet_bound (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ξ : Vec3, ξ ≠ 0 → ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i angularLeray ξ‖ ≤ (D / ‖ξ‖) ^ i := by
  choose C hC hbound using exists_norm_iteratedFDeriv_angularLeray_le
  let D : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), C i
  have hD : 1 ≤ D := by
    dsimp only [D]
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (n + 1)) => hC i)]
  refine ⟨D, hD, fun ξ hξ i hi => ?_⟩
  by_cases hi0 : i = 0
  · subst i
    simpa only [norm_iteratedFDeriv_zero, pow_zero] using norm_angularLeray_le ξ
  have hCD : C i ≤ D := by
    have hs := Finset.single_le_sum (f := C) (fun j _ => hC j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    dsimp only [D]
    linarith
  have hCDi : C i ≤ D ^ i := hCD.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hD (Nat.one_le_iff_ne_zero.mpr hi0))
  rw [div_pow]
  exact (hbound i ξ hξ).trans (div_le_div_of_nonneg_right hCDi (by positivity))

/-- An integer Fourier frequency viewed as a vector of real Euclidean coordinates. -/
def realFourierFrequency (k : Fin 3 → ℤ) : Vec3 := WithLp.toLp 2 (fun i => (k i : ℝ))

private theorem realFourierFrequency_norm_sq (k : Fin 3 → ℤ) :
    ‖realFourierFrequency k‖ ^ 2 = frequencyNormSq k := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem realFourierFrequency_inner (k : Fin 3 → ℤ) (v : Vec3) :
    ⟪realFourierFrequency k, v⟫_ℝ = ∑ i, (k i : ℝ) * v.ofLp i := by
  rw [PiLp.inner_apply]
  simp [realFourierFrequency, RCLike.inner_apply, mul_comm]

/-- Restriction of the complex Fourier symbol to real coefficients agrees
with the real angular symbol sampled on the integer lattice. -/
theorem lerayMode_ofRealVector (k : Fin 3 → ℤ) (v : Vec3) :
    lerayMode k (fun i => (v.ofLp i : ℂ)) =
      fun i => ((angularLeray (realFourierFrequency k) v).ofLp i : ℂ) := by
  funext i
  rw [angularLeray_apply, realFourierFrequency_norm_sq, realFourierFrequency_inner]
  simp [lerayMode, frequencyContraction, complexFrequency, realFourierFrequency]

/-- On arbitrary complex mode coefficients the real angular symbol acts
separately on the real and imaginary coordinate vectors: for an integer frequency `k` and a
coefficient `a` in `ℂ³` with real part `u` and imaginary part `v`, the complex Leray symbol
`lerayMode k a` is `r u + i r v`, where `r` is `angularLeray` at the real vector of `k`.
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` uses it to identify the complex extension of
the real symbol with the Fourier symbol of the Leray projection of the `L²` theory. The proof
splits `a` into its two parts and applies `lerayMode_ofRealVector` to each. -/
theorem lerayMode_eq_angularLeray_complex_parts (k : Fin 3 → ℤ) (a : ComplexVec3) :
    let u : Vec3 := WithLp.toLp 2 (fun i => (a i).re)
    let v : Vec3 := WithLp.toLp 2 (fun i => (a i).im)
    lerayMode k a = fun i =>
      ((angularLeray (realFourierFrequency k) u).ofLp i : ℂ) +
        Complex.I * ((angularLeray (realFourierFrequency k) v).ofLp i : ℂ) := by
  intro u v
  have hsplit (i : Fin 3) : a i = (u.ofLp i : ℂ) + Complex.I * (v.ofLp i : ℂ) := by
    change a i = ((a i).re : ℂ) + Complex.I * ((a i).im : ℂ)
    simpa only [mul_comm Complex.I] using (Complex.re_add_im (a i)).symm
  have hcontraction : frequencyContraction k a =
      frequencyContraction k (fun i => (u.ofLp i : ℂ)) +
        Complex.I * frequencyContraction k (fun i => (v.ofLp i : ℂ)) := by
    simp only [frequencyContraction]
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  funext i
  rw [← congrFun (lerayMode_ofRealVector k u) i, ← congrFun (lerayMode_ofRealVector k v) i]
  simp only [lerayMode, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcontraction]
  rw [hsplit i]
  ring

section TimePaths

local notation "TimeMeasure(" T ")" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Paths(" T ")" => Lp Vec3 2 (TimeMeasure(T))
local notation "PathOperator(" T ")" => (Paths(T) →L[ℝ] Paths(T))

/-- A constant spatial operator acts on time paths almost everywhere, and this
lifting is a bounded linear map between the spaces of operators. -/
noncomputable def spatialTimeLift (T : ℝ) : SpatialOperator →L[ℝ] PathOperator(T) :=
  (ContinuousLinearMap.id ℝ SpatialOperator).compLpL₂ 2 (TimeMeasure(T))

/-- The lifted operator applies `A` to the value of the path at almost every time. -/
theorem spatialTimeLift_apply_ae (T : ℝ) (A : SpatialOperator) (v : Paths(T)) :
    ⇑(spatialTimeLift T A v) =ᵐ[TimeMeasure(T)] fun t => A (v t) :=
  A.coeFn_compLpL v

/-- The lifting of spatial operators to operators on paths has norm at most one: the lifted
operator is no larger than the operator on `ℝ³`. -/
theorem norm_spatialTimeLift_le (T : ℝ) : ‖spatialTimeLift T‖ ≤ 1 :=
  (norm_compLpL₂_le (p := 2) (μ := TimeMeasure(T)) (ContinuousLinearMap.id ℝ SpatialOperator)).trans
    ContinuousLinearMap.norm_id_le

private theorem spatialTimeLift_integral (T : ℝ) (A : SpatialOperator) (v : Paths(T)) :
    endpointIntegral T (spatialTimeLift T A v) = A (endpointIntegral T v) := by
  simp only [endpointIntegral_apply]
  rw [integral_congr_ae (spatialTimeLift_apply_ae T A v)]
  exact A.integral_comp_comm ((Lp.memLp v).integrable (by norm_num))

private theorem spatialTimeLift_const (T : ℝ) (A : SpatialOperator) (c : Vec3) :
    spatialTimeLift T A (Lp.const 2 (TimeMeasure(T)) c) =
      Lp.const 2 (TimeMeasure(T)) (A c) := by
  apply Lp.ext
  filter_upwards [spatialTimeLift_apply_ae T A (Lp.const 2 (TimeMeasure(T)) c),
    Lp.coeFn_const 2 (TimeMeasure(T)) c, Lp.coeFn_const 2 (TimeMeasure(T)) (A c)]
    with t ht hc hAc
  exact ht.trans ((congrArg A hc).trans hAc.symm)

/-- The lift of an orthogonal projection of `ℝ³` is an orthogonal projection of the space of
paths `L²((0, T]; ℝ³)`. -/
theorem spatialTimeLift_isSymmetricProjection (T : ℝ) {A : SpatialOperator}
    (hA : (A : Vec3 →ₗ[ℝ] Vec3).IsSymmetricProjection) :
    (spatialTimeLift T A : Paths(T) →ₗ[ℝ] Paths(T)).IsSymmetricProjection := by
  constructor
  · apply LinearMap.ext
    intro v
    change spatialTimeLift T A (spatialTimeLift T A v) = spatialTimeLift T A v
    apply Lp.ext
    filter_upwards [spatialTimeLift_apply_ae T A (spatialTimeLift T A v),
      spatialTimeLift_apply_ae T A v] with t ht hv
    rw [ht, hv]
    exact DFunLike.congr_fun hA.isIdempotentElem (v t)
  · intro v w
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [spatialTimeLift_apply_ae T A v, spatialTimeLift_apply_ae T A w]
      with t hv hw
    change ⟪spatialTimeLift T A v t, w t⟫_ℝ = ⟪v t, spatialTimeLift T A w t⟫_ℝ
    rw [hv, hw]
    exact hA.isSymmetric (v t) (w t)

private theorem inner_path_const_left (T : ℝ) (c : Vec3) (v : Paths(T)) :
    ⟪Lp.const 2 (TimeMeasure(T)) c, v⟫_ℝ = ⟪c, endpointIntegral T v⟫_ℝ := by
  rw [L2.inner_def, endpointIntegral_apply]
  have h : (fun t => ⟪Lp.const 2 (TimeMeasure(T)) c t, v t⟫_ℝ) =ᵐ[TimeMeasure(T)]
      fun t => ⟪c, v t⟫_ℝ := by
    filter_upwards [Lp.coeFn_const 2 (TimeMeasure(T)) c] with t ht
    rw [ht]
    rfl
  rw [integral_congr_ae h]
  exact (innerSL ℝ c).integral_comp_comm ((Lp.memLp v).integrable (by norm_num))

/-- For `T > 0`, subtracting the time mean is an orthogonal projection of the space of paths
`L²((0, T]; ℝ³)`: it is idempotent and symmetric. -/
theorem endpointSubtractMean_isSymmetricProjection {T : ℝ} (hT : 0 < T) :
    ((endpointSubtractMean (E := Vec3) T : PathOperator(T)) :
      Paths(T) →ₗ[ℝ] Paths(T)).IsSymmetricProjection := by
  constructor
  · apply LinearMap.ext
    intro v
    change endpointSubtractMean T (endpointSubtractMean T v) = endpointSubtractMean T v
    rw [endpointSubtractMean_apply, endpointIntegral_subtractMean hT]
    simp
  · intro v w
    change ⟪endpointSubtractMean T v, w⟫_ℝ = ⟪v, endpointSubtractMean T w⟫_ℝ
    have hright : ⟪v, Lp.const 2 (TimeMeasure(T)) (T⁻¹ • endpointIntegral T w)⟫_ℝ =
        ⟪T⁻¹ • endpointIntegral T w, endpointIntegral T v⟫_ℝ :=
      (real_inner_comm _ _).trans (inner_path_const_left T _ v)
    rw [endpointSubtractMean_apply T v, endpointSubtractMean_apply T w, inner_sub_left,
      inner_sub_right, inner_path_const_left, hright,
      real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (endpointIntegral T v) (endpointIntegral T w)]

/-- A spatial operator acting at each time commutes with the subtraction of the time mean. -/
theorem spatialTimeLift_commutes_endpointSubtractMean (T : ℝ) (A : SpatialOperator) :
    Commute (spatialTimeLift T A) (endpointSubtractMean T : PathOperator(T)) := by
  apply ContinuousLinearMap.ext
  intro v
  change spatialTimeLift T A (endpointSubtractMean T v) =
    endpointSubtractMean T (spatialTimeLift T A v)
  rw [endpointSubtractMean_apply T v, endpointSubtractMean_apply T (spatialTimeLift T A v),
    map_sub, spatialTimeLift_const, spatialTimeLift_integral, map_smul]

/-- The symbol for a spatially solenoidal and temporally mean-zero path: the operator on
`L²((0, T]; ℝ³)` that subtracts the time mean of a path and then applies `angularLeray ξ` at each
time. It is the symbol `r(ξ)` of the projection `P Q` in the second case of Lemma A.2, where the
values of the fields are paths in time; `Euler.Torus.Endpoint.ConcreteProjection` and
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` build the path-valued projection and the
frozen multipliers from it. -/
noncomputable def angularTimeLeray (T : ℝ) (ξ : Vec3) : PathOperator(T) :=
  spatialTimeLift T (angularLeray ξ) * endpointSubtractMean T

/-- At almost every time the path symbol applies `angularLeray ξ` to the value of the path with
its time mean subtracted. -/
theorem angularTimeLeray_apply_ae (T : ℝ) (ξ : Vec3) (v : Paths(T)) :
    ⇑(angularTimeLeray T ξ v) =ᵐ[TimeMeasure(T)]
      fun t => angularLeray ξ (endpointSubtractMean T v t) :=
  spatialTimeLift_apply_ae T (angularLeray ξ) (endpointSubtractMean T v)

/-- For `T > 0` every path in the range of the path symbol has time integral zero. -/
theorem endpointIntegral_angularTimeLeray {T : ℝ} (hT : 0 < T) (ξ : Vec3) (v : Paths(T)) :
    endpointIntegral T (angularTimeLeray T ξ v) = 0 := by
  change endpointIntegral T (spatialTimeLift T (angularLeray ξ) (endpointSubtractMean T v)) = 0
  rw [spatialTimeLift_integral, endpointIntegral_subtractMean hT, map_zero]

/-- At the zero frequency the path symbol is the subtraction of the time mean. -/
@[simp] theorem angularTimeLeray_zero (T : ℝ) :
    angularTimeLeray T 0 = endpointSubtractMean T := by
  have h : spatialTimeLift T (1 : SpatialOperator) = 1 := by
    ext1 v
    apply Lp.ext
    exact spatialTimeLift_apply_ae T 1 v
  rw [angularTimeLeray, angularLeray_zero, h, one_mul]

/-- For `T > 0` and every frequency `ξ` the path symbol `angularTimeLeray T ξ` is an orthogonal
projection of `L²((0, T]; ℝ³)`. The freezing argument for path-valued fields asks this of the
symbol of its projection (`Euler.Torus.Endpoint.ConcreteInverses`). The proof: the symbol is the
product of two orthogonal projections that commute, the lift of `angularLeray ξ` and the
subtraction of the time mean. -/
theorem angularTimeLeray_isSymmetricProjection {T : ℝ} (hT : 0 < T) (ξ : Vec3) :
    (angularTimeLeray T ξ : Paths(T) →ₗ[ℝ] Paths(T)).IsSymmetricProjection :=
  ((spatialTimeLift_isSymmetricProjection T (angularLeray_isSymmetricProjection ξ)).isStarProjection.mul
    (endpointSubtractMean_isSymmetricProjection hT).isStarProjection
    (spatialTimeLift_commutes_endpointSubtractMean T (angularLeray ξ))).isSymmetricProjection

/-- Addition on the space of paths `L²((0, T]; ℝ³)` is continuous. The instance is found by
inference and is given a name here. -/
instance angularPathContinuousAdd (T : ℝ) : ContinuousAdd Paths(T) := inferInstance

private noncomputable def timeLerayLift (T : ℝ) : SpatialOperator →L[ℝ] PathOperator(T) :=
  ((mul ℝ (PathOperator(T))).flip (endpointSubtractMean T)).comp (spatialTimeLift T)

private theorem norm_timeLerayLift_le {T : ℝ} (hT : 0 < T) : ‖timeLerayLift T‖ ≤ 1 := by
  have hQ : ‖(endpointSubtractMean T : PathOperator(T))‖ ≤ 1 :=
    (endpointSubtractMean_isSymmetricProjection hT).isStarProjection.norm_le
  apply opNorm_le_bound _ zero_le_one
  intro A
  change ‖spatialTimeLift T A * (endpointSubtractMean T : PathOperator(T))‖ ≤ 1 * ‖A‖
  rw [one_mul]
  calc
    _ ≤ ‖spatialTimeLift T A‖ * ‖(endpointSubtractMean T : PathOperator(T))‖ := norm_mul_le _ _
    _ ≤ ‖spatialTimeLift T A‖ := mul_le_of_le_one_right (norm_nonneg _) hQ
    _ ≤ ‖A‖ := (spatialTimeLift T).le_of_opNorm_le (norm_spatialTimeLift_le T) A |>.trans_eq
      (one_mul ‖A‖)

/-- The path symbol is homogeneous of degree zero in the frequency. -/
theorem angularTimeLeray_pos_smul (T : ℝ) {c : ℝ} (hc : 0 < c) (ξ : Vec3) :
    angularTimeLeray T (c • ξ) = angularTimeLeray T ξ := by
  rw [angularTimeLeray, angularLeray_pos_smul hc, angularTimeLeray]

/-- Away from the zero frequency the path symbol is of class `Cⁿ` for every `n`, as a function
of the frequency with values in the operators on paths. -/
theorem contDiffOn_angularTimeLeray (T : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (angularTimeLeray T) Punctured :=
  (timeLerayLift T).contDiff.comp_contDiffOn contDiffOn_angularLeray

/-- For `T > 0` and `ξ ≠ 0`, the `i`-th derivative in `ξ` of the path symbol has norm at most the
norm of the `i`-th derivative of `angularLeray`. So the bounds of `exists_angularLeray_jet_bound`
hold for the path symbol with the same constant, for every length `T` of the time interval;
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` uses this. The proof: the path symbol is the
image of `angularLeray` under a linear map of operators of norm at most one, and such a map
commutes with differentiation. -/
theorem norm_iteratedFDeriv_angularTimeLeray_le {T : ℝ} (hT : 0 < T)
    (i : ℕ) {ξ : Vec3} (hξ : ξ ≠ 0) :
    ‖iteratedFDeriv ℝ i (angularTimeLeray T) ξ‖ ≤ ‖iteratedFDeriv ℝ i angularLeray ξ‖ := by
  change ‖iteratedFDeriv ℝ i (timeLerayLift T ∘ angularLeray) ξ‖ ≤ _
  have h := (timeLerayLift T).norm_iteratedFDeriv_comp_left
    (angularLeray_contDiffAt (n := i) hξ) le_rfl
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (norm_timeLerayLift_le hT))

end TimePaths

end TorusEuler
