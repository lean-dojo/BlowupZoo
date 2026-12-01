/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointComplexification.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.FreezingSymbol
public import Euler.Torus.Endpoint.PeriodicLerayReal
public import Mathlib.Analysis.Normed.Ring.Units
import PDE.Analysis.MeasureTheory.LpNorm

/-!
# Complex extension of the real coefficient operators of Appendix A

A real operator `A` on `ℝ³` or on `L²(μ; ℝ³)` acts on complex Fourier coefficients by
`A (x + i y) = A x + i A y`. We define this extension for every complexification whose norm splits
as `‖z‖² = ‖x‖² + ‖y‖²`, and the main result is
`TorusEuler.EndpointComplexification.norm_extendOperator`: the extension has the same operator norm
as `A`. `Euler.Torus.Endpoint.FreezingConcreteMultipliers` uses it to carry the bounds for the real
frozen symbols over to their complex extensions.

## Motivation

The frozen symbols in the proof of Lemma A.2 of the paper are real operators on a real Hilbert
space `H`, which is `ℝ³` or the space of paths `L²((0, T]; ℝ³)`. The multiplier estimate on
Hölder fields is proved with Fourier series, whose coefficients are complex. How does a real
operator act on the complex coefficients, and does the passage change its norm, its products or
its inverse? This module answers with a notion of complexification of a real normed space and
its two instances. Lemma A.2 gives Theorem A.1 and through it Theorem 4.2, the inverse that
selects the mean corrections.

## The idea

A complexification of a real normed space `E` is a complex normed space `F` with a real-linear
embedding of `E`, a real part and an imaginary part, such that every `z` in `F` is `x + i y` with
`x`, `y` in `E` and `‖z‖² = ‖x‖² + ‖y‖²`. A real operator `A` on `E` extends to `F` by
`A (x + i y) = A x + i A y`. The extension is complex linear, and because the norm splits
orthogonally it has the same operator norm as `A`. Sums, products and the identity are preserved,
so the frozen symbol `r B r + 1 - r` of real operators extends to the same expression in the
extended operators. The space `ℂ³` with coordinatewise parts is a complexification of `ℝ³`, and
`L²(μ; ℂ³)` is one of `L²(μ; ℝ³)` for every measure `μ`.

The last two lemmas concern Fourier coefficients on the torus. The moment of the real part of a
field against the real character `Re (c e_k)` is half the real part of a combination of the
complex coefficients at `k` and `-k`. So an identity between complex Fourier coefficients at
`k` and `-k` gives the corresponding identity for real moments.

## Main results

* **definition** `TorusEuler.EndpointComplexification`: the data of a complexification `F` of a
  real normed space `E`: embedding, real and imaginary part, the reconstruction `z = x + i y` and
  the identity `‖z‖² = ‖x‖² + ‖y‖²`.
* **definition** `TorusEuler.EndpointComplexification.extendOperator`: the complex-linear
  extension to `F` of a bounded real operator on `E`.
* **lemma** `TorusEuler.EndpointComplexification.norm_extendOperator`: for every complexification
  and every bounded operator `A` on `E`, the extension has the operator norm of `A`.
* **definition** `TorusEuler.EndpointComplexification.extendOperatorCLM`: extension as a bounded
  real-linear map from operators on `E` to operators on `F`.
* **lemma** `TorusEuler.EndpointComplexification.extendOperator_frozenSymbol`: the extension of
  the frozen symbol `r B r + (1 - r)` is the same expression in the extensions of `r` and `B`.
* **definition** `TorusEuler.endpointSpatialComplexification` and
  `TorusEuler.endpointL2Complexification`: the two instances, `ℂ³` over `ℝ³` and `L²(μ; ℂ³)`
  over `L²(μ; ℝ³)` for an arbitrary measure `μ`.
* **lemma** `TorusEuler.realPart_fourierCoeff_pair_transfer`: let `f`, `g` be continuous fields
  on the torus with values in a complex Banach space, `BC` a complex operator and `B` a real
  operator with `Re (BC z) = B (Re z)` for a real-linear map `Re`. If the Fourier coefficients of
  `g` at `k` and `-k` are `BC` of those of `f`, then the moment of `Re g` against `Re (c e_k)` is
  `B` of the moment of `Re f`, for every complex `c`.

## Relations

The frozen symbol is `TorusEuler.frozenSymbol` of `Euler.Torus.Endpoint.FreezingSymbol`. The
maps between `ℝ³` and `ℂ³` are `TorusEuler.periodicComplexifyVector`
(`Euler.Torus.Endpoint.PeriodicLerayL2`) and `TorusEuler.periodicRealPartVector`
(`Euler.Torus.Endpoint.PeriodicLerayReal`). That the squared norm of a class of `L²` is the
integral of its squared pointwise norm is
`MeasureTheory.Lp.norm_sq_eq_integral_norm_sq` of PDEAtlas (`PDE.Analysis.MeasureTheory.LpNorm`,
imported for the proofs only).
`Euler.Torus.Endpoint.FreezingConcreteMultipliers`
extends the real frozen inverses with `extendOperator_frozenSymbol` and `norm_extendOperator`,
and `Euler.Torus.Endpoint.ConcreteProjection` and `Euler.Torus.Endpoint.ConcreteInverses` use the
two instances for the Leray projections and their inverses; the first of them also uses
`realPart_fourierCoeff_pair_transfer`. Outside the folder,
`Euler.Torus.Fourier.PressureHessianMultiplier` uses
`TorusEuler.endpointComplexifySpatialOperator`, and `Euler.Torus.Induction.ParentVelocityEstimates`
and `Euler.Torus.Induction.TruncatedChildStage` extend the Leray symbol with the spatial instance.

## What stays open

Nothing here is an estimate for a multiplier: the module only shows that the complex extension
of an operator loses nothing. The structure asks for the identity `‖z‖² = ‖x‖² + ‖y‖²`, so it
covers complexifications of Hilbert type; the two instances above are the ones the proof uses.
The converse passage, from the real moments of a real field to the complex Fourier coefficients
of its extension, is in `Euler.Torus.Endpoint.RealFourierTransfer`.
-/

@[expose] public section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace TorusEuler

/-- A realization of a complexified real normed space whose norm splits
orthogonally into its real and imaginary parts. The data are a real-linear embedding `ofReal` of
`E` into the complex space `F` and real-linear maps `re`, `im` from `F` to `E`. The axioms say
that `re` and `im` of an embedded vector are the vector and zero, that multiplication by `i`
exchanges the parts with the usual sign, that every `z` is `ofReal (re z) + i • ofReal (im z)`,
and that `‖z‖² = ‖re z‖² + ‖im z‖²`. The real symbols of Lemma A.2 are extended along such a
structure to act on complex Fourier coefficients; `endpointSpatialComplexification` and
`endpointL2Complexification` are its instances. -/
structure EndpointComplexification (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] where
  ofReal : E →L[ℝ] F
  re : F →L[ℝ] E
  im : F →L[ℝ] E
  re_ofReal : ∀ x, re (ofReal x) = x
  im_ofReal : ∀ x, im (ofReal x) = 0
  re_I : ∀ z, re (Complex.I • z) = -im z
  im_I : ∀ z, im (Complex.I • z) = re z
  reconstruct : ∀ z, ofReal (re z) + Complex.I • ofReal (im z) = z
  norm_sq : ∀ z, ‖z‖ ^ 2 = ‖re z‖ ^ 2 + ‖im z‖ ^ 2

namespace EndpointComplexification

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

variable (X : EndpointComplexification E F)

/-- The embedding of the real space into its complexification preserves the norm. -/
theorem norm_ofReal (x : E) : ‖X.ofReal x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [X.norm_sq, X.re_ofReal, X.im_ofReal, norm_zero, zero_pow (by decide), add_zero]

/-- The extension of a real operator `A` to the complexification, as a real-linear map: it
applies `A` to the real part and to the imaginary part. -/
noncomputable def extendReal (A : E →L[ℝ] E) : F →L[ℝ] F :=
  X.ofReal.comp (A.comp X.re) + Complex.I • X.ofReal.comp (A.comp X.im)

private theorem extendReal_apply (A : E →L[ℝ] E) (z : F) :
    X.extendReal A z = X.ofReal (A (X.re z)) + Complex.I • X.ofReal (A (X.im z)) :=
  rfl

private theorem re_extendReal (A : E →L[ℝ] E) (z : F) :
    X.re (X.extendReal A z) = A (X.re z) := by
  rw [extendReal_apply, map_add, X.re_ofReal, X.re_I, X.im_ofReal, neg_zero, add_zero]

private theorem im_extendReal (A : E →L[ℝ] E) (z : F) :
    X.im (X.extendReal A z) = A (X.im z) := by
  rw [extendReal_apply, map_add, X.im_ofReal, X.im_I, X.re_ofReal, zero_add]

private theorem extendReal_I (A : E →L[ℝ] E) (z : F) :
    X.extendReal A (Complex.I • z) = Complex.I • X.extendReal A z := by
  simp only [extendReal_apply, X.re_I, X.im_I, map_neg, smul_add, smul_smul,
    Complex.I_mul_I, neg_one_smul, add_comm]

private theorem complex_smul_parts (c : ℂ) (z : F) :
    c • z = c.re • z + c.im • (Complex.I • z) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul]
  exact congrArg₂ (· + ·)
    (RCLike.real_smul_eq_coe_smul (K := ℂ) c.re z).symm
    (RCLike.real_smul_eq_coe_smul (K := ℂ) c.im (Complex.I • z)).symm

/-- The extension of `A` does not increase norms by more than the factor `‖A‖`. The proof bounds
the real and the imaginary part separately and adds the squares. -/
theorem norm_extendReal_apply_le (A : E →L[ℝ] E) (z : F) :
    ‖X.extendReal A z‖ ≤ ‖A‖ * ‖z‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [X.norm_sq (X.extendReal A z), re_extendReal, im_extendReal, mul_pow, X.norm_sq z]
  calc
    ‖A (X.re z)‖ ^ 2 + ‖A (X.im z)‖ ^ 2 ≤
      (‖A‖ * ‖X.re z‖) ^ 2 + (‖A‖ * ‖X.im z‖) ^ 2 :=
        add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2)
    _ = _ := by ring

/-- Extend a real operator complex-linearly on the given complexification: the bounded
complex-linear operator on `F` that sends `x + i y` to `A x + i A y`. This is how a real symbol of
Lemma A.2 acts on complex Fourier coefficients; `Euler.Torus.Endpoint.FreezingConcreteMultipliers`
and `Euler.Torus.Endpoint.ConcreteProjection` extend the frozen inverses and the Leray symbols
with it. Complex linearity follows from the two rules for the parts of `i • z`. -/
noncomputable def extendOperator (A : E →L[ℝ] E) : F →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := X.extendReal A
      map_add' := (X.extendReal A).map_add
      map_smul' := fun c z => by
        change X.extendReal A (c • z) = c • X.extendReal A z
        rw [complex_smul_parts c z, map_add, map_smul, map_smul, extendReal_I]
        exact (complex_smul_parts c (X.extendReal A z)).symm }
    ‖A‖ (X.norm_extendReal_apply_le A)

/-- The extended operator applies `A` to the real part and to the imaginary part of its
argument and recombines them. -/
theorem extendOperator_apply (A : E →L[ℝ] E) (z : F) :
    X.extendOperator A z = X.ofReal (A (X.re z)) + Complex.I • X.ofReal (A (X.im z)) :=
  rfl

/-- The real part of the extended operator applied to `z` is `A` applied to the real part of
`z`. -/
@[simp] theorem re_extendOperator (A : E →L[ℝ] E) (z : F) :
    X.re (X.extendOperator A z) = A (X.re z) :=
  X.re_extendReal A z

/-- The imaginary part of the extended operator applied to `z` is `A` applied to the imaginary
part of `z`. -/
@[simp] theorem im_extendOperator (A : E →L[ℝ] E) (z : F) :
    X.im (X.extendOperator A z) = A (X.im z) :=
  X.im_extendReal A z

/-- On embedded real vectors the extended operator is `A`. -/
@[simp] theorem extendOperator_ofReal (A : E →L[ℝ] E) (x : E) :
    X.extendOperator A (X.ofReal x) = X.ofReal (A x) := by
  rw [extendOperator_apply, X.re_ofReal, X.im_ofReal, map_zero, map_zero, smul_zero, add_zero]

/-- For every complexification and every bounded operator `A` on the real space, the complex
extension of `A` has the same operator norm as `A`. So the bounds for the real frozen symbols
and their derivatives hold for the complex symbols that the multiplier estimate takes
(`Euler.Torus.Endpoint.FreezingConcreteMultipliers`). The upper bound is
`norm_extendReal_apply_le`; the lower bound tests the extension on embedded real vectors, where
it is `A` and the embedding preserves norms. -/
theorem norm_extendOperator (A : E →L[ℝ] E) :
    ‖X.extendOperator A‖ = ‖A‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (X.norm_extendReal_apply_le A)) ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have h := (X.extendOperator A).le_opNorm (X.ofReal x)
  simpa only [X.extendOperator_ofReal, X.norm_ofReal] using h

/-- The extension of the identity is the identity. -/
@[simp] theorem extendOperator_one : X.extendOperator 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  exact X.reconstruct z

/-- The extension of a sum of operators is the sum of the extensions. -/
@[simp] theorem extendOperator_add (A B : E →L[ℝ] E) :
    X.extendOperator (A + B) = X.extendOperator A + X.extendOperator B := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [extendOperator_apply, _root_.add_apply, map_add, smul_add]
  abel

/-- The extension commutes with multiplication of the operator by a real number. -/
@[simp] theorem extendOperator_smul (c : ℝ) (A : E →L[ℝ] E) :
    X.extendOperator (c • A) = c • X.extendOperator A := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [extendOperator_apply, _root_.smul_apply, map_smul,
    smul_add, smul_comm Complex.I c]

/-- The extension of a composition of operators is the composition of the extensions. -/
@[simp] theorem extendOperator_mul (A B : E →L[ℝ] E) :
    X.extendOperator (A * B) = X.extendOperator A * X.extendOperator B := by
  apply ContinuousLinearMap.ext
  intro z
  change X.extendOperator (A * B) z = X.extendOperator A (X.extendOperator B z)
  nth_rewrite 1 [X.extendOperator_apply]
  rw [X.extendOperator_apply A, X.re_extendOperator, X.im_extendOperator]
  rfl

/-- Complex extension is a norm-preserving real-linear map on operators: `extendOperator` as a
bounded real-linear map from the operators on `E` to the complex-linear operators on `F`. Being
linear and bounded, it commutes with differentiation in a parameter, so a symbol that depends
smoothly on the frequency has an extension that is as smooth with the same derivative bounds;
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` and
`Euler.Torus.Endpoint.MixedProjectionUniform` use it in this way. -/
noncomputable def extendOperatorCLM : (E →L[ℝ] E) →L[ℝ] (F →L[ℂ] F) :=
  LinearMap.mkContinuous
    { toFun := X.extendOperator
      map_add' := X.extendOperator_add
      map_smul' := X.extendOperator_smul }
    1 (fun A => by
      change ‖X.extendOperator A‖ ≤ 1 * ‖A‖
      rw [one_mul, X.norm_extendOperator])

/-- The bounded linear map `extendOperatorCLM` acts as `extendOperator`. -/
@[simp] theorem extendOperatorCLM_apply (A : E →L[ℝ] E) :
    X.extendOperatorCLM A = X.extendOperator A := rfl

/-- The same extension preserves the ring operations on endomorphisms. -/
noncomputable def extendOperatorRingHom : (E →L[ℝ] E) →+* (F →L[ℂ] F) where
  toFun := X.extendOperator
  map_one' := X.extendOperator_one
  map_mul' := X.extendOperator_mul
  map_zero' := X.extendOperatorCLM.map_zero
  map_add' := X.extendOperator_add

end EndpointComplexification

/-- For every complexification of a real inner product space and all bounded operators `r`, `B`,
the extension of the frozen symbol `r B r + (1 - r)` is the same expression in the extensions of
`r` and `B`. `Euler.Torus.Endpoint.FreezingConcreteMultipliers` uses it to write the extension of
the frozen operator through the complex symbols of the projection and of the coefficient. The
proof is the fact that the extension is a ring homomorphism (`extendOperatorRingHom`). -/
theorem EndpointComplexification.extendOperator_frozenSymbol
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (X : EndpointComplexification E F) (r B : E →L[ℝ] E) :
    X.extendOperator (frozenSymbol r B) =
      X.extendOperator r * X.extendOperator B * X.extendOperator r + (1 - X.extendOperator r) := by
  change X.extendOperatorRingHom (r * B * r + (1 - r)) = _
  simp only [map_add, map_mul, map_sub, map_one]
  rfl

noncomputable section

/-- Coordinatewise imaginary part from complex Euclidean velocities. -/
def periodicImagPartVector : ComplexEuclideanVec3 →L[ℝ] Vec3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.piMap fun _ : Fin 3 => Complex.imCLM).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).toContinuousLinearMap)

/-- Each coordinate of the imaginary part vector is the imaginary part of the coordinate. -/
@[simp] theorem periodicImagPartVector_apply (v : ComplexEuclideanVec3) (i : Fin 3) :
    periodicImagPartVector v i = (v i).im := rfl

/-- The squared Euclidean norm of a vector of `ℂ³` is the sum of the squared norms of its real
and imaginary part vectors in `ℝ³`. -/
theorem norm_sq_real_imag_vector (v : ComplexEuclideanVec3) :
    ‖v‖ ^ 2 = ‖periodicRealPartVector v‖ ^ 2 + ‖periodicImagPartVector v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ‖v i‖ ^ 2 = (periodicRealPartVector v i) ^ 2 + (periodicImagPartVector v i) ^ 2
  rw [periodicRealPartVector_apply, periodicImagPartVector_apply, Complex.sq_norm, Complex.normSq_apply]
  ring


/-- The spatial coefficient space uses the usual complexification of Euclidean three-space: `ℂ³`
with the coordinatewise embedding, real part and imaginary part is a complexification of `ℝ³` in
the sense of `EndpointComplexification`. It is the instance for the first case of Lemma A.2,
where the fields have values in `ℝ³`. -/
def endpointSpatialComplexification : EndpointComplexification Vec3 ComplexEuclideanVec3 where
  ofReal := periodicComplexifyVector
  re := periodicRealPartVector
  im := periodicImagPartVector
  re_ofReal x := by
    apply PiLp.ext
    intro i
    simp
  im_ofReal x := by
    apply PiLp.ext
    intro i
    simp
  re_I z := by
    apply PiLp.ext
    intro i
    change (Complex.I * z i).re = -(z i).im
    simp [Complex.mul_re]
  im_I z := by
    apply PiLp.ext
    intro i
    change (Complex.I * z i).im = (z i).re
    simp [Complex.mul_im]
  reconstruct z := by
    apply PiLp.ext
    intro i
    change ((z i).re : ℂ) + Complex.I * ((z i).im : ℂ) = z i
    simpa only [mul_comm Complex.I] using Complex.re_add_im (z i)
  norm_sq := norm_sq_real_imag_vector

section L2Paths

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- The coordinatewise embedding of real vector-valued L² paths. -/
def complexifyL2Vec3 : Lp Vec3 2 μ →L[ℝ] Lp ComplexEuclideanVec3 2 μ :=
  periodicComplexifyVector.compLpL 2 μ

/-- The real part of a complex vector-valued L² path. -/
def realPartL2Vec3 : Lp ComplexEuclideanVec3 2 μ →L[ℝ] Lp Vec3 2 μ :=
  periodicRealPartVector.compLpL 2 μ

/-- The imaginary part of a complex vector-valued L² path. -/
def imagPartL2Vec3 : Lp ComplexEuclideanVec3 2 μ →L[ℝ] Lp Vec3 2 μ :=
  periodicImagPartVector.compLpL 2 μ

/-- The embedding of real `L²` paths complexifies the value at almost every point. -/
theorem complexifyL2Vec3_apply_ae (v : Lp Vec3 2 μ) :
    complexifyL2Vec3 μ v =ᵐ[μ] fun a => periodicComplexifyVector (v a) :=
  periodicComplexifyVector.coeFn_compLpL v

/-- The real part of a complex `L²` path takes the real part of the value at almost every
point. -/
theorem realPartL2Vec3_apply_ae (v : Lp ComplexEuclideanVec3 2 μ) :
    realPartL2Vec3 μ v =ᵐ[μ] fun a => periodicRealPartVector (v a) :=
  periodicRealPartVector.coeFn_compLpL v

/-- The imaginary part of a complex `L²` path takes the imaginary part of the value at almost
every point. -/
theorem imagPartL2Vec3_apply_ae (v : Lp ComplexEuclideanVec3 2 μ) :
    imagPartL2Vec3 μ v =ᵐ[μ] fun a => periodicImagPartVector (v a) :=
  periodicImagPartVector.coeFn_compLpL v

/-- The real part of an embedded real `L²` path is the path. -/
@[simp] theorem realPartL2Vec3_complexify (v : Lp Vec3 2 μ) :
    realPartL2Vec3 μ (complexifyL2Vec3 μ v) = v := by
  apply Lp.ext
  filter_upwards [realPartL2Vec3_apply_ae μ (complexifyL2Vec3 μ v),
    complexifyL2Vec3_apply_ae μ v] with a h₁ h₂
  rw [h₁, h₂]
  apply PiLp.ext
  intro i
  simp

/-- The imaginary part of an embedded real `L²` path is zero. -/
@[simp] theorem imagPartL2Vec3_complexify (v : Lp Vec3 2 μ) :
    imagPartL2Vec3 μ (complexifyL2Vec3 μ v) = 0 := by
  apply Lp.ext
  filter_upwards [imagPartL2Vec3_apply_ae μ (complexifyL2Vec3 μ v),
    complexifyL2Vec3_apply_ae μ v, Lp.coeFn_zero Vec3 2 μ] with a h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  apply PiLp.ext
  intro i
  simp

/-- A complex `L²` path is the embedding of its real part plus `i` times the embedding of its
imaginary part. -/
theorem complexifyL2Vec3_reconstruct (v : Lp ComplexEuclideanVec3 2 μ) :
    complexifyL2Vec3 μ (realPartL2Vec3 μ v) +
      Complex.I • complexifyL2Vec3 μ (imagPartL2Vec3 μ v) = v := by
  apply Lp.ext
  let xr := complexifyL2Vec3 μ (realPartL2Vec3 μ v)
  let xi := complexifyL2Vec3 μ (imagPartL2Vec3 μ v)
  filter_upwards [Lp.coeFn_add xr (Complex.I • xi), Lp.coeFn_smul Complex.I xi,
    complexifyL2Vec3_apply_ae μ (realPartL2Vec3 μ v),
    complexifyL2Vec3_apply_ae μ (imagPartL2Vec3 μ v),
    realPartL2Vec3_apply_ae μ v, imagPartL2Vec3_apply_ae μ v] with a h₁ h₂ h₃ h₄ h₅ h₆
  change (xr + Complex.I • xi) a = v a
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply]
  change xr a = _ at h₃
  change xi a = _ at h₄
  rw [h₃, h₄, h₅, h₆]
  apply PiLp.ext
  intro i
  change (periodicComplexifyVector (periodicRealPartVector (v a))) i +
    Complex.I * (periodicComplexifyVector (periodicImagPartVector (v a))) i = v a i
  simpa only [periodicComplexifyVector_apply, periodicRealPartVector_apply,
    periodicImagPartVector_apply, mul_comm Complex.I] using Complex.re_add_im (v a i)

/-- The real part of `i` times a complex `L²` path is minus its imaginary part. -/
@[simp] theorem realPartL2Vec3_I_smul (v : Lp ComplexEuclideanVec3 2 μ) :
    realPartL2Vec3 μ (Complex.I • v) = -imagPartL2Vec3 μ v := by
  apply Lp.ext
  filter_upwards [realPartL2Vec3_apply_ae μ (Complex.I • v), Lp.coeFn_smul Complex.I v,
    Lp.coeFn_neg (imagPartL2Vec3 μ v), imagPartL2Vec3_apply_ae μ v] with a h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, Pi.smul_apply, Pi.neg_apply, h₄]
  apply PiLp.ext
  intro i
  change (periodicRealPartVector (Complex.I • v a)) i = -periodicImagPartVector (v a) i
  rw [periodicRealPartVector_apply, periodicImagPartVector_apply]
  change (Complex.I * v a i).re = -(v a i).im
  simp [Complex.mul_re]

/-- The imaginary part of `i` times a complex `L²` path is its real part. -/
@[simp] theorem imagPartL2Vec3_I_smul (v : Lp ComplexEuclideanVec3 2 μ) :
    imagPartL2Vec3 μ (Complex.I • v) = realPartL2Vec3 μ v := by
  apply Lp.ext
  filter_upwards [imagPartL2Vec3_apply_ae μ (Complex.I • v), Lp.coeFn_smul Complex.I v,
    realPartL2Vec3_apply_ae μ v] with a h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃]
  apply PiLp.ext
  intro i
  change (periodicImagPartVector (Complex.I • v a)) i = periodicRealPartVector (v a) i
  rw [periodicImagPartVector_apply, periodicRealPartVector_apply]
  change (Complex.I * v a i).im = (v a i).re
  simp [Complex.mul_im]

/-- Squared norm is the sum of the squared real and imaginary path norms. -/
theorem norm_sq_real_imag_L2Vec3 (v : Lp ComplexEuclideanVec3 2 μ) :
    ‖v‖ ^ 2 = ‖realPartL2Vec3 μ v‖ ^ 2 + ‖imagPartL2Vec3 μ v‖ ^ 2 := by
  have hr := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (realPartL2Vec3 μ v))).mp
    (Lp.memLp (realPartL2Vec3 μ v))
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (imagPartL2Vec3 μ v))).mp
    (Lp.memLp (imagPartL2Vec3 μ v))
  rw [Lp.norm_sq_eq_integral_norm_sq, Lp.norm_sq_eq_integral_norm_sq,
    Lp.norm_sq_eq_integral_norm_sq, ← integral_add hr hi]
  apply integral_congr_ae
  filter_upwards [realPartL2Vec3_apply_ae μ v, imagPartL2Vec3_apply_ae μ v] with a hra hia
  rw [hra, hia, norm_sq_real_imag_vector]


/-- Complexification of the vector-valued L² paths with respect to any measure: for every
measure `μ`, the space `L²(μ; ℂ³)` with the pointwise embedding, real part and imaginary part is
a complexification of `L²(μ; ℝ³)` in the sense of `EndpointComplexification`. With `μ` the
Lebesgue measure on `(0, T]` it is the instance for the second case of Lemma A.2, where the
fields have values in paths in time (`Euler.Torus.Endpoint.ConcreteInverses`). -/
def endpointL2Complexification :
    EndpointComplexification (Lp Vec3 2 μ) (Lp ComplexEuclideanVec3 2 μ) where
  ofReal := complexifyL2Vec3 μ
  re := realPartL2Vec3 μ
  im := imagPartL2Vec3 μ
  re_ofReal := realPartL2Vec3_complexify μ
  im_ofReal := imagPartL2Vec3_complexify μ
  re_I := realPartL2Vec3_I_smul μ
  im_I := imagPartL2Vec3_I_smul μ
  reconstruct := complexifyL2Vec3_reconstruct μ
  norm_sq := norm_sq_real_imag_L2Vec3 μ

end L2Paths

/-- Real-linear complex extension on the spatial coefficient operators. -/
def endpointComplexifySpatialOperator :
    (Vec3 →L[ℝ] Vec3) →L[ℝ] (ComplexEuclideanVec3 →L[ℂ] ComplexEuclideanVec3) :=
  endpointSpatialComplexification.extendOperatorCLM

/-- The complex extension of a matrix on `ℝ³` has the same operator norm on `ℂ³`. -/
@[simp] theorem norm_endpointComplexifySpatialOperator (A : Vec3 →L[ℝ] Vec3) :
    ‖endpointComplexifySpatialOperator A‖ = ‖A‖ :=
  endpointSpatialComplexification.norm_extendOperator A

/-- On complexified real vectors the extended matrix is the matrix. -/
@[simp] theorem endpointComplexifySpatialOperator_ofReal
    (A : Vec3 →L[ℝ] Vec3) (v : Vec3) :
    endpointComplexifySpatialOperator A (periodicComplexifyVector v) =
      periodicComplexifyVector (A v) :=
  endpointSpatialComplexification.extendOperator_ofReal A v

/-- The extended matrix acts on the real part of a vector of `ℂ³` as the matrix. -/
@[simp] theorem endpointComplexifySpatialOperator_re
    (A : Vec3 →L[ℝ] Vec3) (v : ComplexEuclideanVec3) :
    periodicRealPartVector (endpointComplexifySpatialOperator A v) = A (periodicRealPartVector v) :=
  endpointSpatialComplexification.re_extendOperator A v

/-- The extended matrix acts on the imaginary part of a vector of `ℂ³` as the matrix. -/
@[simp] theorem endpointComplexifySpatialOperator_im
    (A : Vec3 →L[ℝ] Vec3) (v : ComplexEuclideanVec3) :
    periodicImagPartVector (endpointComplexifySpatialOperator A v) = A (periodicImagPartVector v) :=
  endpointSpatialComplexification.im_extendOperator A v

section RealFourierMoments

local notation "A" => UnitAddTorus (Fin 3)
local notation "ν" => unitTorusMeasure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The real-character moment of the real part uses the two opposite complex
Fourier coefficients. This needs no reality assumption on the input field. -/
theorem realPart_fourierCoeff_pair (Re : E →L[ℝ] F) (f : C(A, E))
    (k : Fin 3 → ℤ) (c : ℂ) :
    (∫ a, (c * mFourier k a).re • Re (f a) ∂ν) =
      (2 : ℝ)⁻¹ • Re (c • mFourierCoeff f (-k) + conj c • mFourierCoeff f k) := by
  let g (a : A) := c • (mFourier k a • f a)
  let h (a : A) := conj c • (mFourier (-k) a • f a)
  have hg : Integrable g ν :=
    (continuous_const.smul ((mFourier k).continuous.smul f.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh : Integrable h ν :=
    (continuous_const.smul ((mFourier (-k)).continuous.smul f.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [mFourierCoeff, neg_neg]
  change _ = (2 : ℝ)⁻¹ • Re
    (c • (∫ a, mFourier k a • f a ∂ν) + conj c • (∫ a, mFourier (-k) a • f a ∂ν))
  rw [← integral_smul c, ← integral_smul (conj c)]
  change _ = (2 : ℝ)⁻¹ • Re ((∫ a, g a ∂ν) + ∫ a, h a ∂ν)
  rw [← integral_add hg hh]
  change _ = (2 : ℝ)⁻¹ • Re (∫ a, (g + h) a ∂ν)
  rw [← Re.integral_comp_comm (hg.add hh), ← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    change _ = (2 : ℝ)⁻¹ • Re (g a + h a)
    have hsum : g a + h a = (2 * (c * mFourier k a).re : ℝ) • f a := by
      change (c • (mFourier k a • f a) + conj c • (mFourier (-k) a • f a)) = _
      rw [smul_smul, smul_smul, ← add_smul, mFourier_neg, ← map_mul, Complex.add_conj]
      exact IsScalarTower.algebraMap_smul (R := ℝ) (M := E) ℂ (2 * (c * mFourier k a).re) (f a)
    rw [hsum, map_smul, smul_smul]
    rw [show (2 : ℝ)⁻¹ * (2 * (c * mFourier k a).re) = (c * mFourier k a).re by ring]

/-- Paired complex-mode compatibility gives the real multiplier formula for
that character when the same real operator supplies both opposite modes. Precisely: let `f`, `g`
be continuous fields on the torus with values in a complex Banach space, `Re` a real-linear map
to a real Banach space, and `BC`, `B` a complex and a real operator with `Re (BC z) = B (Re z)`.
If the Fourier coefficients of `g` at `k` and at `-k` are `BC` applied to those of `f`, then the
integral of `Re g` against the real character `a ↦ Re (c e_k(a))` is `B` applied to the same
integral of `Re f`, for every complex number `c`. `Euler.Torus.Endpoint.ConcreteProjection` uses
it to pass from the Fourier law of a complex multiplier to its action on the real moments of a
real field. The proof writes both moments with `realPart_fourierCoeff_pair`. -/
theorem realPart_fourierCoeff_pair_transfer (Re : E →L[ℝ] F)
    (B : F →L[ℝ] F) (BC : E →L[ℂ] E) (hRe : ∀ z : E, Re (BC z) = B (Re z))
    (f g : C(A, E)) (k : Fin 3 → ℤ) (c : ℂ)
    (hneg : mFourierCoeff g (-k) = BC (mFourierCoeff f (-k)))
    (hpos : mFourierCoeff g k = BC (mFourierCoeff f k)) :
    (∫ a, (c * mFourier k a).re • Re (g a) ∂ν) =
      B (∫ a, (c * mFourier k a).re • Re (f a) ∂ν) := by
  rw [realPart_fourierCoeff_pair Re g, realPart_fourierCoeff_pair Re f, hneg, hpos,
    ← BC.map_smul c, ← BC.map_smul (conj c), ← map_add, hRe, map_smul]

end RealFourierMoments

end

end TorusEuler
