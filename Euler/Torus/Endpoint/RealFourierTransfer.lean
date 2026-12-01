/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointRealFourierTransfer.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.FreezingConcreteMultipliers
public import Euler.Torus.Endpoint.MixedProjection

/-!
# From moments against cosines and sines to complex Fourier coefficients

A real operator `P` on Hölder fields that acts by a symbol `S` on the moments against the real
characters `a ↦ Re(c e^{2πi k·a})` also acts by `S` on complex Fourier coefficients. This is
`TorusEuler.complexifiedHalfHolderFourierCoeff_multiplier_of_realCharacterMoments`: the coefficient
of `P f` at `k` is the complex-linear extension of the symbol at `k` applied to that of `f`.
`Euler.Torus.Endpoint.ConcreteProjection` applies it to the two Leray projections, in
`TorusEuler.endpointStrongSpatialLeray_complexCoefficient` and
`TorusEuler.endpointStrongMixedLeray_complexCoefficient`.

## Motivation

The freezing argument of Lemma A.2 of the paper uses that the projection `ℛ` acts on each
spatial Fourier mode by its symbol `r(n)`. The fields of this library are real: they take
values in a real Hilbert space, `ℝ³` or the paths `L²(I; ℝ³)`, while Fourier coefficients are
complex. In which form must a real operator be known to act by a symbol, so that its complex
Fourier coefficients obey the same law? This module answers it: the law for the moments against
the real characters implies the law for the complex coefficients. It links the two
formulations of the multiplier law of the endpoint problem, the one in which the Leray
projections are constructed and the one in which the freezing argument is stated.

## The idea

Let `f` be a real field on the torus and `e_k(a) = exp(2πi k·a)`. Its Fourier coefficient at
`k` is `∫ conj(e_k) f`. The real part of this coefficient is `∫ cos(2π k·a) f(a) da` and the
imaginary part is `-∫ sin(2π k·a) f(a) da`. Both are moments of `f` against a real character
`a ↦ Re(c e_k(a))`, for `c = 1` and for `c = i`. Suppose that a real bounded operator `B` sends
the moments of `f` at the frequency `k` to those of `g`, for every `c`. The complex-linear
extension of `B` acts on real and imaginary parts separately, so it sends the Fourier
coefficient of `f` at `k` to that of `g`.

## Main results

* **lemma** `TorusEuler.complexifiedHalfHolderFourierCoeff_realCharacterMoments`: for a Hölder
  field `f` on the torus with values in a real Hilbert space, the real and imaginary parts of
  the Fourier coefficient at `k` of its complexification are the moments of `f` against the
  real characters with `c = 1` and with `c = i`.
* **lemma** `TorusEuler.complexifiedHalfHolderFourierCoeff_eq_apply_of_realCharacterMoments`: if
  for every `c` the moment of `g` at `k` is `B` applied to the moment of `f`, then the Fourier
  coefficient of `g` at `k` is the complex extension of `B` applied to that of `f`.
* **lemma** `TorusEuler.complexifiedHalfHolderFourierCoeff_multiplier_of_realCharacterMoments`:
  if a bounded operator `P` on Hölder fields and a symbol `S` satisfy the law on real moments
  for all fields, frequencies and `c`, then the Fourier coefficient of `P f` at `k` is the
  complex extension of `S k` applied to that of `f`, for all `f` and `k`.

## Relations

The complexification of a real space is `TorusEuler.EndpointComplexification`
(`Euler.Torus.Endpoint.Complexification`), the Fourier coefficient of a complexified Hölder
field is `TorusEuler.complexifiedHalfHolderFourierCoeff`
(`Euler.Torus.Endpoint.FreezingConcreteMultipliers`), and the real characters are
`TorusEuler.endpointRealFourierCharacter` (`Euler.Torus.Endpoint.MixedProjection`). The last of
the three lemmas is a corollary of the second, which follows from the first. It is used in
`Euler.Torus.Endpoint.ConcreteProjection` for the two projections of Lemma A.2:
`TorusEuler.endpointStrongSpatialLeray_complexCoefficient` for the Leray projection `ℙ` and
`TorusEuler.endpointStrongMixedLeray_complexCoefficient` for `ℙ𝒬` on fields with values in
paths.

## What stays open

The law on real moments is a hypothesis. For the two projections it is proved in
`Euler.Torus.Endpoint.ConcreteProjection`
(`TorusEuler.endpointStrongSpatialLeray_realCoefficient`,
`TorusEuler.endpointStrongMixedLeray_realCoefficient`). Only the passage from real moments to
complex coefficients is proved, which is the direction that the freezing argument needs.
-/

@[expose] public section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)
local notation "ν" => unitTorusMeasure

variable {H HC : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup HC] [NormedSpace ℂ HC] [CompleteSpace HC]

omit [CompleteSpace H] [CompleteSpace HC] in
private theorem smul_complexification_ofReal (X : EndpointComplexification H HC)
    (c : ℂ) (v : H) :
    c • X.ofReal v = X.ofReal (c.re • v) + Complex.I • X.ofReal (c.im • v) := by
  calc
    _ = (c.re : ℂ) • X.ofReal v + Complex.I • ((c.im : ℂ) • X.ofReal v) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_comm _ Complex.I, mul_smul]
    _ = _ := by
      rw [X.ofReal.map_smul, X.ofReal.map_smul]
      exact congrArg₂ (· + ·)
        (RCLike.real_smul_eq_coe_smul (K := ℂ) c.re (X.ofReal v)).symm
        (congrArg (Complex.I • ·)
          (RCLike.real_smul_eq_coe_smul (K := ℂ) c.im (X.ofReal v)).symm)

/-- The real and imaginary parts of a complexified real field's Fourier
coefficient are its two real-character moments at the same mode.

Let `f` be a Hölder field on the torus with values in a real Hilbert space `H`, complexified
along `X`, and let `k` be a frequency. The real part of the Fourier coefficient at `k` is
`∫ Re(e_k(a)) f(a) da` and the imaginary part is `∫ Re(i e_k(a)) f(a) da`, where
`e_k(a) = exp(2πi k·a)`; these are the integrals of `f` against `cos(2π k·a)` and against
`-sin(2π k·a)`. The transfer of a multiplier law from real moments to complex coefficients
rests on this. The proof splits `conj(e_k(a)) f(a)` into its real and imaginary parts under the
integral. -/
theorem complexifiedHalfHolderFourierCoeff_realCharacterMoments
    (X : EndpointComplexification H HC) (f : HalfHolder Labels H) (k : Fin 3 → ℤ) :
    X.re (complexifiedHalfHolderFourierCoeff X f k) =
      (∫ a, endpointRealFourierCharacter k 1 a • HalfHolder.eval a f ∂ν) ∧
    X.im (complexifiedHalfHolderFourierCoeff X f k) =
      (∫ a, endpointRealFourierCharacter k Complex.I a • HalfHolder.eval a f ∂ν) := by
  let g := continuousHalfHolder (HalfHolder.map X.ofReal f)
  have hint : Integrable (fun a => mFourier (-k) a • g a) ν :=
    ((mFourier (-k)).continuous.smul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint (a : Labels) :
      mFourier (-k) a • g a =
        X.ofReal (endpointRealFourierCharacter k 1 a • HalfHolder.eval a f) +
          Complex.I • X.ofReal
            (endpointRealFourierCharacter k Complex.I a • HalfHolder.eval a f) := by
    change mFourier (-k) a • HalfHolder.eval a (HalfHolder.map X.ofReal f) = _
    rw [HalfHolder.eval_map, smul_complexification_ofReal, mFourier_neg]
    have hre : (conj (mFourier k a)).re = endpointRealFourierCharacter k 1 a := by
      change (conj (mFourier k a)).re = (1 * mFourier k a).re
      rw [Complex.conj_re, one_mul]
    have him : (conj (mFourier k a)).im = endpointRealFourierCharacter k Complex.I a := by
      change (conj (mFourier k a)).im = (Complex.I * mFourier k a).re
      simp only [Complex.conj_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub]
    rw [hre, him]
  change X.re (∫ a, mFourier (-k) a • g a ∂ν) = _ ∧
    X.im (∫ a, mFourier (-k) a • g a ∂ν) = _
  constructor
  · rw [← X.re.integral_comp_comm hint]
    apply integral_congr_ae
    exact ae_of_all _ fun a => by
      change X.re (mFourier (-k) a • g a) = _
      rw [hpoint a, map_add, X.re_ofReal, X.re_I, X.im_ofReal, neg_zero, add_zero]
  · rw [← X.im.integral_comp_comm hint]
    apply integral_congr_ae
    exact ae_of_all _ fun a => by
      change X.im (mFourier (-k) a • g a) = _
      rw [hpoint a, map_add, X.im_ofReal, X.im_I, X.re_ofReal, zero_add]

/-- A real operator acting on real-character moments acts on the complex
coefficient by its complex-linear extension.

Let `f` and `g` be Hölder fields on the torus with values in `H`, `k` a frequency and `B` a
bounded operator on `H`. If for every complex `c` the moment of `g` against the real character
`a ↦ Re(c e_k(a))` is `B` applied to the same moment of `f`, then the Fourier coefficient of the
complexification of `g` at `k` is the complex-linear extension of `B` applied to that of `f`.
Only `c = 1` and `c = i` are used. The multiplier law for an operator is its corollary. The
proof reconstructs both coefficients from their real and imaginary parts. -/
theorem complexifiedHalfHolderFourierCoeff_eq_apply_of_realCharacterMoments
    (X : EndpointComplexification H HC) {f g : HalfHolder Labels H}
    (k : Fin 3 → ℤ) (B : H →L[ℝ] H)
    (h : ∀ c : ℂ,
      (∫ a, endpointRealFourierCharacter k c a • HalfHolder.eval a g ∂ν) =
        B (∫ a, endpointRealFourierCharacter k c a • HalfHolder.eval a f ∂ν)) :
    complexifiedHalfHolderFourierCoeff X g k =
      X.extendOperator B (complexifiedHalfHolderFourierCoeff X f k) := by
  obtain ⟨hfr, hfi⟩ := complexifiedHalfHolderFourierCoeff_realCharacterMoments X f k
  obtain ⟨hgr, hgi⟩ := complexifiedHalfHolderFourierCoeff_realCharacterMoments X g k
  calc
    _ = X.ofReal (X.re (complexifiedHalfHolderFourierCoeff X g k)) +
        Complex.I • X.ofReal (X.im (complexifiedHalfHolderFourierCoeff X g k)) :=
      (X.reconstruct _).symm
    _ = _ := by
      rw [hgr, hgi, h 1, h Complex.I, ← hfr, ← hfi, X.extendOperator_apply]

/-- A multiplier law on real characters implies the complex Fourier law
for the same real half-Hölder operator.

Let `P` be a bounded operator on the Hölder fields with values in `H` and `S` a family of
bounded operators on `H` indexed by `ℝ³`. Suppose that for every field `f`, every frequency
`k` and every complex `c`, the moment of `P f` against `a ↦ Re(c e_k(a))` is `S k` applied to
the same moment of `f`. Then for all `f` and `k` the Fourier coefficient of the
complexification of `P f` at `k` is the complex-linear extension of `S k` applied to that of
`f`. This is the statement that `P` is the Fourier multiplier with symbol `S`, in the form
that the freezing argument of Lemma A.2 of the paper takes as input;
`Euler.Torus.Endpoint.ConcreteProjection` applies it to the two Leray projections. It is
`complexifiedHalfHolderFourierCoeff_eq_apply_of_realCharacterMoments` for `g = P f`. -/
theorem complexifiedHalfHolderFourierCoeff_multiplier_of_realCharacterMoments
    (X : EndpointComplexification H HC)
    (P : HalfHolder Labels H →L[ℝ] HalfHolder Labels H) (S : Vec3 → H →L[ℝ] H)
    (h : ∀ (f : HalfHolder Labels H) (k : Fin 3 → ℤ) (c : ℂ),
      (∫ a, endpointRealFourierCharacter k c a • HalfHolder.eval a (P f) ∂ν) =
        S (latticeVector k) (∫ a, endpointRealFourierCharacter k c a • HalfHolder.eval a f ∂ν))
    (f : HalfHolder Labels H) (k : Fin 3 → ℤ) :
    complexifiedHalfHolderFourierCoeff X (P f) k =
      X.extendOperator (S (latticeVector k)) (complexifiedHalfHolderFourierCoeff X f k) :=
  complexifiedHalfHolderFourierCoeff_eq_apply_of_realCharacterMoments X k _ (h f k)

end
end TorusEuler
