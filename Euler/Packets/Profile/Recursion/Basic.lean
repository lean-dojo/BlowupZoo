/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Grades.Finite.Triangular
public import Euler.Analysis.Curl.PeriodicDerivativeMean
public import Euler.Packets.Residual.Sliced

/-!
# The profile recursion of §3.5

The coefficients of the oscillatory expansion are built grade by grade, following (3.33) to
(3.38). At grade `p ≥ 2` the forcing (3.35) splits as in (3.36) into the known forcing
`f_p^known`, which involves only coefficients of lower grade and the previous corrector `C_{p-1}`,
and the interaction `-(B_p · m) ∂_θ A₁`. The mean inverse turns the angle mean of `f_p^known`
into `B_p` (3.37). The interaction is then added to the high forcing, and the high inverse gives
`A_p` (3.38), with the corrector `C_p = d × Q_p` of (3.33). The linear inverses are abstract
`Operators`, the interface to the analytic constructions of §3.3 and §3.4. The recursion is
defined by strong recursion on `p`, and each step depends only on the strict prefix.

## Main definitions

* `Euler.PacketProfileRecursion.Profile`: the coefficients and pressures of one grade.
* `Euler.PacketProfileRecursion.Operators`: the coefficients and linear inverses of the recursion.
* `Euler.PacketProfileRecursion.knownForce`, `Euler.PacketProfileRecursion.meanForce`,
  `Euler.PacketProfileRecursion.highForce`: the forcings of (3.36) to (3.38).
* `Euler.PacketProfileRecursion.step`: one step of the recursion.
* `Euler.PacketProfileRecursion.profiles`: the profile sequence.

## Main results

* `Euler.PacketPointJets.nonlinearGrade_update`: changing the grade `p` coefficient adds only the
  interaction `(B · m) ∂_θ u₁`.
* `Euler.PacketProfileRecursion.step_congr`: each step depends only on the strict prefix.
* `Euler.PacketProfileRecursion.profiles_eq_step`: above grade one the sequence satisfies the
  recursion.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 to 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2 and 7 to 9.
-/

public section

section

noncomputable section

namespace Euler.PacketPointJets

open Euler.FiniteGrades InnerProductSpace

/-- The fast advection vanishes when its first argument is orthogonal to `m`. -/
theorem fastAdvection_tangent_left (m : ℝ^3) (J K : VectorJet)
    (hJ : ⟪m, J.1⟫_ℝ = 0) : fastAdvection m J K=0 := by
  simp [fastAdvection, hJ]

/-- The fast advection vanishes when its second argument is angle independent. -/
theorem fastAdvection_angleConstant_right (m : ℝ^3) (J K : VectorJet)
    (hK : K.2 angleDirection = 0) : fastAdvection m J K=0 := by
  simp [fastAdvection, hK]

/-- The grade `p` coefficient of the slow advection plus the grade `p + 1` coefficient of the fast
advection. -/
@[expose] def nonlinearGrade (M p : ℕ) (FInv : ℝ^3 →L[ℝ] ℝ^3) (m : ℝ^3)
    (u : ℕ → VectorJet) : ℝ^3 :=
  convolution M (slowAdvection FInv) u u p + convolution M (fastAdvection m) u u (p+1)

/-- Changing the grade `p` coefficient by a transverse `A` and a mean `B` adds only the interaction
`(B · m) ∂_θ u₁` to the nonlinear grade. -/
theorem nonlinearGrade_update (M p : ℕ) (hp : 2 ≤ p) (hMp : p + 1 ≤ M)
    (FInv : ℝ^3 →L[ℝ] ℝ^3) (m : ℝ^3) (u u' : ℕ → VectorJet)
    (A B : VectorJet) (hu0 : u 0 = 0) (hu : ∀ i < p, u' i = u i)
    (hnew : u' p = u p + (A + B)) (hprimary : ⟪m, (u 1).1⟫_ℝ = 0)
    (hA : ⟪m, A.1⟫_ℝ = 0) :
    nonlinearGrade M p FInv m u' = nonlinearGrade M p FInv m u + fastAdvection m B (u 1) := by
  unfold nonlinearGrade
  rw [convolution_strict_congr M p (by omega) (by omega) _ u u' hu0 hu,
    convolution_next_delta M p hp hMp _ u u' (A+B) hu0 hu hnew]
  rw [map_add, LinearMap.add_apply,
    fastAdvection_tangent_left m A (u 1) hA,
    fastAdvection_tangent_left m (u 1) (A+B) hprimary]
  simp only [zero_add, add_zero, add_assoc]

/-- The coefficients below grade `p`, followed by the previous corrector at grade `p`. -/
@[expose]
def history (p : ℕ) (u : ℕ → VectorJet) (previousCorrector : VectorJet) (i : ℕ) : VectorJet :=
  if i<p then u i else if i=p then previousCorrector else 0

/-- The history depends only on the coefficients below grade `p`. -/
private theorem history_congr (p : ℕ) (u v : ℕ → VectorJet) (c : VectorJet)
    (huv : ∀ i < p, u i = v i) : history p u c=history p v c := by
  funext i
  by_cases hi : i<p
  · simp only [history, hi, ite_true, huv i hi]
  · simp only [history, hi, ite_false]

end Euler.PacketPointJets

namespace Euler.PacketProfileRecursion

open Euler.PacketPointJets Set

/-- Vector fields on `(t, x, θ)`. -/
abbrev VectorField := Domain → ℝ^3
/-- Scalar fields on `(t, x, θ)`. -/
abbrev ScalarField := Domain → ℝ

/-- The coefficients of one grade: the high part `A_p`, the mean `B_p`, the corrector `C_p`, and the
two pressures. -/
structure Profile where
  /-- The high coefficient `A_p`. -/
  high : VectorField
  /-- The mean coefficient `B_p`. -/
  mean : VectorField
  /-- The divergence corrector `C_p`. -/
  corrector : VectorField
  /-- The pressure `π_p` of the high coefficient. -/
  highPressure : ScalarField
  /-- The pressure `q̄_p` of the mean coefficient. -/
  meanPressure : ScalarField

/-- The zero profile. -/
instance : Zero Profile := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- The data and solution operators used by the recursion: the time interval, the angle period, the
inverse frame, the strain, the normal, the mean and high inverses, and the curl corrector. -/
structure Operators where
  /-- The time set on which time derivatives are taken. -/
  interval : Set ℝ
  /-- The angle period. -/
  period : ℝ
  /-- The inverse frame `F⁻¹`. -/
  inverseFrame : Domain → ℝ^3 →L[ℝ] ℝ^3
  /-- The strain `M` of the parent flow. -/
  strain : Domain → ℝ^3 →L[ℝ] ℝ^3
  /-- The normal `m` of the phase. -/
  normal : VectorField
  /-- The mean inverse of (3.37), returning the mean coefficient and its pressure. -/
  meanSolve : VectorField → VectorField × ScalarField
  /-- The high inverse of (3.38), returning the high coefficient and its pressure. -/
  highSolve : VectorField → VectorField × ScalarField
  /-- The corrector `A ↦ d × Q` of (3.33). -/
  curlCorrector : VectorField → VectorField

/-- The angle mean `P⁻¹ ∫₀ᴾ f(t, x, θ) dθ`. -/
@[expose] def angleMean (P : ℝ) (f : VectorField) : VectorField :=
  fun z ↦ P⁻¹ • ∫ θ in 0..P, f (z.1, (z.2.1, θ))

/-- The jets of `V_i = A_i + B_i + C_{i-1}` from the stored coefficients. -/
@[expose] def velocityJet (s : Set ℝ) (a : ℕ → Profile) (z : Domain) (i : ℕ) : VectorJet :=
  if i=0 then 0 else slicedJet s (a i).high z+slicedJet s (a i).mean z+
    slicedJet s (a (i-1)).corrector z

/-- The jets entering the known forcing at grade `p`. -/
@[expose] def knownJets (O : Operators) (p : ℕ) (a : ℕ → Profile) (z : Domain) : ℕ → VectorJet :=
  history p (velocityJet O.interval a z) (slicedJet O.interval (a (p-1)).corrector z)

/-- The known forcing `f_p^known` of (3.36). -/
@[expose] def knownForce (O : Operators) (p : ℕ) (a : ℕ → Profile) : VectorField :=
  fun z ↦ -(linearPart (O.strain z) (slicedJet O.interval (a (p-1)).corrector z)+
    slowPressure (O.inverseFrame z) (pressureJet (a (p-1)).highPressure z)+
    nonlinearGrade (p+1) p (O.inverseFrame z) (O.normal z) (knownJets O p a z))

/-- The mean forcing `⟨f_p^known⟩_θ` of (3.36). -/
@[expose] def meanForce (O : Operators) (p : ℕ) (a : ℕ → Profile) : VectorField :=
  angleMean O.period (knownForce O p a)

/-- The mean coefficient `B_p` and its pressure, from the mean inverse. -/
@[expose] def meanResult (O : Operators) (p : ℕ) (a : ℕ → Profile) : VectorField × ScalarField :=
  O.meanSolve (meanForce O p a)

/-- The high forcing: the oscillatory part of `f_p^known` minus `(B_p · m) ∂_θ A₁`. -/
@[expose] def highForce (O : Operators) (p : ℕ) (a : ℕ → Profile) : VectorField :=
  fun z ↦ knownForce O p a z-meanForce O p a z-
    fastAdvection (O.normal z) (slicedJet O.interval (meanResult O p a).1 z)
      (slicedJet O.interval (a 1).high z)

/-- One step of the recursion at grade `p`. -/
@[expose] def step (O : Operators) (p : ℕ) (a : ℕ → Profile) : Profile :=
  let b := meanResult O p a
  let h := O.highSolve (highForce O p a)
  ⟨h.1, b.1, O.curlCorrector h.1, h.2, b.2⟩

/-- The velocity jets below grade `p` depend only on the prefix. -/
private theorem velocityJet_congr (s : Set ℝ) (p : ℕ) (a b : ℕ → Profile)
    (h : ∀ i < p, a i = b i) (z : Domain) (i : ℕ) (hi : i < p) :
    velocityJet s a z i=velocityJet s b z i := by
  by_cases hz : i=0
  · simp only [velocityJet, hz, ite_true]
  · simp only [velocityJet, hz, ite_false, h i hi, h (i-1) (by omega)]

/-- The known jets depend only on the strict prefix. -/
private theorem knownJets_congr (O : Operators) (p : ℕ) (hp : 1 ≤ p) (a b : ℕ → Profile)
    (h : ∀ i < p, a i = b i) (z : Domain) : knownJets O p a z=knownJets O p b z := by
  unfold knownJets
  rw [h (p-1) (by omega)]
  exact history_congr p _ _ _ (fun i hi ↦ velocityJet_congr O.interval p a b h z i hi)

/-- The known forcing depends only on the strict prefix. -/
private theorem knownForce_congr (O : Operators) (p : ℕ) (hp : 1 ≤ p) (a b : ℕ → Profile)
    (h : ∀ i < p, a i = b i) : knownForce O p a=knownForce O p b := by
  funext z
  unfold knownForce
  rw [h (p-1) (by omega), knownJets_congr O p hp a b h z]

/-- For `p ≥ 2` the new profile depends only on the strict prefix. -/
private theorem step_congr (O : Operators) (p : ℕ) (hp : 2 ≤ p) (a b : ℕ → Profile)
    (h : ∀ i < p, a i = b i) : step O p a=step O p b := by
  have hf := knownForce_congr O p (by omega) a b h
  have h₁ := h 1 (by omega)
  have hh : highForce O p a=highForce O p b := by
    funext z
    simp only [highForce, meanResult, meanForce, hf, h₁]
  simp only [step, meanResult, meanForce, hf, hh]

/-- The strong recursion step: zero at grade `0`, the primary at grade `1`, and `step` above. -/
@[expose] def recursionStep (O : Operators) (primary : Profile) (p : ℕ)
    (a : (i : ℕ) → i < p → Profile) : Profile :=
  if p=0 then 0 else if p=1 then primary else
    step O p (fun i ↦ if hi : i<p then a i hi else 0)

/-- The profile sequence. -/
@[expose] def profiles (O : Operators) (primary : Profile) : ℕ → Profile :=
  Nat.strongRec (recursionStep O primary)

/-- Unfolding of the strong recursion. -/
private theorem profiles_unfold (O : Operators) (primary : Profile) (p : ℕ) :
    profiles O primary p=recursionStep O primary p (fun i _ ↦ profiles O primary i) :=
  Nat.strongRec_eq (recursionStep O primary) p

/-- The grade zero profile vanishes. -/
@[simp] theorem profiles_zero (O : Operators) (primary : Profile) : profiles O primary 0=0 := by
  rw [profiles_unfold]
  simp only [recursionStep, ite_true]

/-- The grade one profile is the primary. -/
@[simp] theorem profiles_one (O : Operators) (primary : Profile) : profiles O primary 1=primary :=
    by
  rw [profiles_unfold]
  simp only [recursionStep, one_ne_zero, ite_false, ite_true]

/-- For `p ≥ 2` the profile is one recursion step applied to the sequence. -/
theorem profiles_eq_step (O : Operators) (primary : Profile) (p : ℕ) (hp : 2 ≤ p) :
    profiles O primary p=step O p (profiles O primary) := by
  rw [profiles_unfold]
  simp only [recursionStep, show p ≠ 0 by omega, show p ≠ 1 by omega, ite_false]
  apply step_congr O p hp
  intro i hi
  simp only [dite_eq_left hi]

/-- The mean of the grade `p` profile. -/
theorem profiles_mean (O : Operators) (primary : Profile) (p : ℕ) (hp : 2 ≤ p) :
    (profiles O primary p).mean=(meanResult O p (profiles O primary)).1 := by
  rw [profiles_eq_step O primary p hp]
  rfl

/-- The corrector of the grade `p` profile is the curl corrector of its high part. -/
theorem profiles_corrector (O : Operators) (primary : Profile) (p : ℕ) (hp : 2 ≤ p) :
    (profiles O primary p).corrector=O.curlCorrector (profiles O primary p).high := by
  rw [profiles_eq_step O primary p hp]
  rfl

end Euler.PacketProfileRecursion

end

end
