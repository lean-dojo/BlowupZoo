/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import NavierStokes.Profiles.Residual.Leading.Divergence
public import NavierStokes.Analysis.Volterra.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Explicit positive-order axis matrices

The positive-order inner equations (5.2) to (5.6), written as the first-order system (5.7)
from the proof of Lemma 5.1. The auxiliary unknown `Kₙ = A_X(Uₙ) - Uₙ` replaces the radial
average, and `Wₙ = (φₙ, Uₙ, Kₙ, Πₙ, ∂ξφₙ, ∂ξUₙ)` solves
`∂ξ Wₙ + ξ⁻¹ diag(0, 0, 2, 0, 3, 1) Wₙ = A₀ Wₙ + A₁ ∂η Wₙ + fₙ`.

The matrices come from splitting each positive-order convolution into its two endpoint terms
and a strictly lower-order source, and `A₁` has the sparse block form stated after (5.7). The
complex coefficient fields have the regularity and parity needed by the Volterra solver, and
real parts of complex solutions solve the real system.

## Main definitions

* `A0`, `A1`, `forcing`: the coefficients and source of (5.7).
* `ProfileSystem`: the system (5.7) for a profile vector.
* `profileLowerSource`: the source built from lower-order profile jets.
* `coefficient0`, `coefficient1`, `sourceField`: the coefficient fields from the eleven inputs.

## Main results

* `expanded_iff_positiveOrder`: the expanded equations are the positive-order equations.
* `profileSystem_iff_expanded`: for `ξ ≠ 0`, (5.7) is equivalent to the expanded equations.
* `coefficient0_parity`, `coefficient1_parity`, `sourceField_parity`: parity for the solver.
* `realTrace_solves_system`: real parts of complex solutions solve the real system.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 5.1: the positive-order equations (5.2) to (5.6); the proof of Lemma 5.1, Steps 1 and 2:
  the system (5.7) and the sparse form of `A₁`.
-/

public section

noncomputable section

open Set
open scoped BigOperators ContDiff

namespace NavierStokes.PositiveAxisSystem

/-- The value, first and second radial derivatives, and parameter derivative of a profile at one
point. -/
structure Jet (K : Type*) where
  /-- The value. -/
  value : K
  /-- The first radial derivative. -/
  radial : K
  /-- The second radial derivative. -/
  radial2 : K
  /-- The parameter derivative. -/
  parameter : K

/-- The order-zero jets entering the positive-order coefficients: `φ₀`, `U₀` and `β₀ = V₀/X`. -/
structure BaseJet (K : Type*) where
  /-- The jet of `φ₀`. -/
  phi : Jet K
  /-- The jet of `U₀`. -/
  axial : Jet K
  /-- The value of `β₀ = V₀/X`. -/
  beta : K

/-- The first two entries are the lower-order convective sums minus the
known preceding axial diffusion. The last two give the lower pressure
convolution and the smooth quotient `Ω_(n-1)/X`. -/
structure SourceJet (K : Type*) where
  /-- The angular convective source. -/
  angular : K
  /-- The axial convective source. -/
  axial : K
  /-- The lower pressure convolution. -/
  pressureProduct : K
  /-- The quotient `Ω_(n-1)/X`. -/
  omegaQuotient : K

section Algebra

variable {K : Type*} [Field K] [CharZero K]

/-- The exponent `A = 1/2 + h` of the similarity scaling. -/
@[expose] noncomputable def a (h : K) : K := 1 / 2 + h
/-- The exponent `D = 1/2 - h` of the similarity scaling. -/
@[expose] noncomputable def dScale (h : K) : K := 1 / 2 - h
/-- The edge factor `d = 1 - η²`. -/
@[expose] noncomputable def edge (eta : K) : K := 1 - eta ^ 2
/-- The factor `L = 1 - 2hη²`. -/
@[expose] noncomputable def ell (h eta : K) : K := 1 - 2 * h * eta ^ 2
/-- The angular power `b = -A - 1/2` of (5.3). -/
noncomputable def angularPower (h : K) : K := -a h - 1 / 2
/-- The axial power `c = -A` of (5.4). -/
noncomputable def axialPower (h : K) : K := -a h
/-- The pressure factor `C⁻²` of (5.5). -/
noncomputable def inverseSquare (C : K) : K := (C ^ 2)⁻¹

/-- The time operator `T_a` of (4.2) applied to a jet with power `a`. -/
noncomputable def timeValue (h power eta X : K) (j : Jet K) : K :=
  (-power * j.value + dScale h * eta * j.parameter + X * j.radial) / ell h eta

/-- The axial operator `Z_a` of (4.2) applied to a jet with power `a`. -/
@[expose] noncomputable def axialValue (h power eta X : K) (j : Jet K) : K :=
  (2 * eta * power * j.value + edge eta * j.parameter - 2 * eta * X * j.radial) / ell h eta

/-- The quotient `V_n/X` obtained from (5.2) with `Ubar_n=U_n+K_n`. -/
@[expose] noncomputable def betaValue (h lam eta : K) (u k : Jet K) : K :=
  (2 * eta * (a h - lam) * u.value - 2 * eta * (dScale h + lam) * k.value -
    edge eta * (u.parameter + k.parameter)) / ell h eta

/-- The known part of the pressure equation (5.5): the lower pressure product minus `Ω_(n-1)/(2X)`.
-/
noncomputable def pressureSource (C : K) (s : SourceJet K) : K :=
  inverseSquare C * s.pressureProduct - s.omegaQuotient / 2

/-- The right side of the pressure equation (5.5) at order `n`. -/
@[expose]
noncomputable def pressureValue (C : K) (b : BaseJet K) (s : SourceJet K) (phi : Jet K) : K :=
  2 * inverseSquare C * b.phi.value * phi.value + pressureSource C s

/-- The right side of the angular equation (5.3) at order `n`. -/
@[expose] noncomputable def angularRHS (h lam eta X : K) (b : BaseJet K) (s : SourceJet K)
    (phi u k : Jet K) : K :=
  timeValue h (angularPower h + lam) eta X phi +
  b.beta * (X * phi.radial + phi.value) +
  betaValue h lam eta u k * (X * b.phi.radial + b.phi.value) +
  b.axial.value * axialValue h (angularPower h + lam) eta X phi +
  u.value * axialValue h (angularPower h) eta X b.phi + s.angular

/-- The right side of the axial equation (5.4) at order `n`. -/
@[expose] noncomputable def axialRHS (h lam eta X : K) (b : BaseJet K) (s : SourceJet K)
    (_phi u k p : Jet K) : K :=
  timeValue h (axialPower h + lam) eta X u + b.beta * X * u.radial +
  betaValue h lam eta u k * X * b.axial.radial +
  b.axial.value * axialValue h (axialPower h + lam) eta X u +
  u.value * axialValue h (axialPower h) eta X b.axial +
  axialValue h (-2 * a h + lam) eta X p + s.axial

/-- The four equations remaining after the first two components of W have
been defined as radial derivatives. These are the expanded (5.2) to (5.5). -/
@[expose] def ExpandedEquations (h lam C eta X : K) (b : BaseJet K) (s : SourceJet K)
    (phi u k p : Jet K) : Prop :=
  X * (u.radial + k.radial) + k.value = 0 ∧
  p.radial = pressureValue C b s phi ∧
  2 * (X * phi.radial2 + 2 * phi.radial) = angularRHS h lam eta X b s phi u k ∧
  2 * (X * u.radial2 + u.radial) = axialRHS h lam eta X b s phi u k p

/-- The diagonal `diag(0, 0, 2, 0, 3, 1)` of the singular part of (5.7). -/
@[expose] noncomputable def diagonal : Fin 6 → K := ![0, 0, 2, 0, 3, 1]

/-- The unknown vector `Wₙ = (φₙ, Uₙ, Kₙ, Πₙ, ∂ξφₙ, ∂ξUₙ)` of (5.7), in the variable `ξ = r`. -/
@[expose] noncomputable def jetVector (r : K) (phi u k p : Jet K) : Fin 6 → K :=
  ![phi.value, u.value, k.value, p.value, 2 * r * phi.radial, 2 * r * u.radial]

/-- The `ξ`-derivative of the unknown vector. -/
noncomputable def radialJetVector (r : K) (phi u k p : Jet K) : Fin 6 → K :=
  ![2 * r * phi.radial, 2 * r * u.radial, 2 * r * k.radial, 2 * r * p.radial,
    2 * phi.radial + 4 * r ^ 2 * phi.radial2,
    2 * u.radial + 4 * r ^ 2 * u.radial2]

/-- Only the first four parameter derivatives enter the system. -/
noncomputable def parameterJetVector (phi u k p : Jet K) (q₄ q₅ : K) : Fin 6 → K :=
  ![phi.parameter, u.parameter, k.parameter, p.parameter, q₄, q₅]

/-- The coefficient matrix `A₀` of (5.7). -/
@[expose] noncomputable def A0 (h lam C r eta : K) (b : BaseJet K) : Matrix (Fin 6) (Fin 6) K :=
  let M := 1 - 2 * eta * b.axial.value
  let R := M / ell h eta + b.beta
  let Gphi := r ^ 2 * b.phi.radial + b.phi.value
  let Gu := r ^ 2 * b.axial.radial
  !![0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, -1;
     4 * r * inverseSquare C * b.phi.value, 0, 0, 0, 0, 0;
     2 * (b.beta - (angularPower h + lam) * M / ell h eta),
       2 * (axialValue h (angularPower h) eta (r ^ 2) b.phi +
         2 * eta * (a h - lam) * Gphi / ell h eta),
       -4 * eta * (dScale h + lam) * Gphi / ell h eta, 0, r * R, 0;
     -8 * eta * r ^ 2 * inverseSquare C * b.phi.value / ell h eta,
       2 * (-(axialPower h + lam) * M / ell h eta +
         axialValue h (axialPower h) eta (r ^ 2) b.axial +
         2 * eta * (a h - lam) * Gu / ell h eta),
       -4 * eta * (dScale h + lam) * Gu / ell h eta,
       4 * eta * (-2 * a h + lam) / ell h eta, 0, r * R]

/-- The coefficient matrix `A₁` of `∂η Wₙ` in (5.7), with the sparse block form stated after (5.7).
-/
@[expose] noncomputable def A1 (h r eta : K) (b : BaseJet K) : Matrix (Fin 6) (Fin 6) K :=
  let H := dScale h * eta + edge eta * b.axial.value
  let Gphi := r ^ 2 * b.phi.radial + b.phi.value
  let Gu := r ^ 2 * b.axial.radial
  !![0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     2 * H / ell h eta, -2 * edge eta * Gphi / ell h eta,
       -2 * edge eta * Gphi / ell h eta, 0, 0, 0;
     0, 2 * (H - edge eta * Gu) / ell h eta,
       -2 * edge eta * Gu / ell h eta, 2 * edge eta / ell h eta, 0, 0]

/-- The source `fₙ` of (5.7). -/
@[expose] noncomputable def forcing (h C r eta : K) (s : SourceJet K) : Fin 6 → K :=
  ![0, 0, 0, 2 * r * pressureSource C s, 2 * s.angular,
    2 * s.axial - 4 * eta * r ^ 2 * pressureSource C s / ell h eta]

/-- The right side `A₀ Wₙ + A₁ ∂η Wₙ + fₙ` of (5.7). -/
@[expose] noncomputable def matrixRHS (h lam C r eta : K) (b : BaseJet K) (s : SourceJet K)
    (w v : Fin 6 → K) : Fin 6 → K :=
  (A0 h lam C r eta b).mulVec w + (A1 h r eta b).mulVec v + forcing h C r eta s

/-- The system (5.7) at one point, for the jets of the order-`n` unknowns. -/
def JetSystem (h lam C r eta : K) (b : BaseJet K) (s : SourceJet K)
    (phi u k p : Jet K) (q₄ q₅ : K) : Prop :=
  (fun i ↦ radialJetVector r phi u k p i + diagonal i / r * jetVector r phi u k p i) =
    matrixRHS h lam C r eta b s (jetVector r phi u k p) (parameterJetVector phi u k p q₄ q₅)

/-- Direct multiplication of the displayed matrices reproduces the expanded
right sides, with the pressure radial derivative explicitly substituted. -/
private theorem matrixRHS_jet (h lam C r eta : K) (b : BaseJet K) (s : SourceJet K)
    (phi u k p : Jet K) (q₄ q₅ : K) :
    matrixRHS h lam C r eta b s (jetVector r phi u k p) (parameterJetVector phi u k p q₄ q₅) =
      ![2 * r * phi.radial, 2 * r * u.radial, -2 * r * u.radial,
        2 * r * pressureValue C b s phi,
        2 * angularRHS h lam eta (r ^ 2) b s phi u k,
        2 * axialRHS h lam eta (r ^ 2) b s phi u k {p with radial := pressureValue C b s phi}] := by
  ext i
  fin_cases i <;>
    simp [matrixRHS, A0, A1, forcing, jetVector, parameterJetVector,
      pressureValue, pressureSource, angularRHS, axialRHS, timeValue, axialValue,
      betaValue, div_eq_mul_inv] <;> ring

/-- The row `∂ξ Kₙ + 2Kₙ/ξ = -∂ξ Uₙ` of (5.7) in terms of `X = ξ²`. -/
private theorem average_row_iff {r : K} (hr : r ≠ 0) (ux kx kv : K) :
    2 * r * kx + 2 / r * kv = -(2 * r * ux) ↔ r ^ 2 * (ux + kx) + kv = 0 := by grind

/-- The second-order rows of (5.7) in terms of `X = ξ²`. -/
private theorem second_row_iff {r : K} (hr : r ≠ 0) (v vx rhs : K) (c : K) :
    2 * v + 4 * r ^ 2 * vx + c / r * (2 * r * v) = 2 * rhs ↔
      2 * (r ^ 2 * vx + ((c + 1) / 2) * v) = rhs := by grind

/-- Equivalence with the expanded profile equations, including the average
row and the pressure-row substitution. Only the change of radial coordinate
requires `r≠0`; the matrices themselves are nonsingular at the axis. -/
theorem jetSystem_iff_expanded {h lam C r eta : K} (hr : r ≠ 0)
    (b : BaseJet K) (s : SourceJet K) (phi u k p : Jet K) (q₄ q₅ : K) :
    JetSystem h lam C r eta b s phi u k p q₄ q₅ ↔
      ExpandedEquations h lam C eta (r ^ 2) b s phi u k p := by
  unfold JetSystem
  rw [matrixRHS_jet]
  constructor
  · intro hh
    have h2 := congrFun hh 2
    have h3 := congrFun hh 3
    have h4 := congrFun hh 4
    have h5 := congrFun hh 5
    simp only [radialJetVector, Fin.isValue, Matrix.cons_val, diagonal, jetVector,
      Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, zero_div, zero_mul, add_zero,
      mul_eq_mul_left_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, one_div] at h2 h3 h4 h5
    have hk := (average_row_iff hr _ _ _).mp h2
    have hp : p.radial = pressureValue C b s phi := by grind
    have hphi := (second_row_iff hr phi.radial phi.radial2
      (angularRHS h lam eta (r ^ 2) b s phi u k) 3).mp h4
    have hu := (second_row_iff hr u.radial u.radial2
      (axialRHS h lam eta (r ^ 2) b s phi u k
        {p with radial := pressureValue C b s phi}) 1).mp (by simpa only [one_div] using h5)
    have hpjet : {p with radial := pressureValue C b s phi} = p := by
      cases p
      simp_all
    rw [hpjet] at hu
    refine ⟨hk, hp, ?_, ?_⟩
    · convert! hphi using 1; norm_num
    · convert! hu using 1; norm_num
  · rintro ⟨hk, hp, hphi, hu⟩
    have hpjet : {p with radial := pressureValue C b s phi} = p := by
      cases p
      simp_all
    ext i
    fin_cases i
    · simp [radialJetVector, diagonal, jetVector]
    · simp [radialJetVector, diagonal, jetVector]
    · simpa [radialJetVector, diagonal, jetVector] using (average_row_iff hr _ _ _).mpr hk
    · simp [radialJetVector, diagonal, jetVector, hp]
    · simpa [radialJetVector, diagonal, jetVector] using
        (second_row_iff hr phi.radial phi.radial2 (angularRHS h lam eta (r ^ 2) b s phi u k) 3).mpr
          (by convert! hphi using 1; norm_num)
    · rw [hpjet]
      simpa [radialJetVector, diagonal, jetVector] using
        (second_row_iff hr u.radial u.radial2 (axialRHS h lam eta (r ^ 2) b s phi u k p) 1).mpr
          (by convert! hu using 1; norm_num)


/-- Slow exponent at order `n`. -/
@[expose] noncomputable def slowPower (h : K) (n : ℕ) : K := 2 * (n : K) * h

/-- The coefficient of a Cauchy product at the indicated order. -/
@[expose] noncomputable def convolution (n : ℕ) (F : ℕ → ℕ → K) : K :=
  ∑ i ∈ Finset.range (n + 1), F i (n - i)

/-- Both indices in this sum are strictly below a positive order `n`. -/
@[expose] noncomputable def lowerConvolution (n : ℕ) (F : ℕ → ℕ → K) : K :=
  ∑ i ∈ Finset.range (n - 1), F (i + 1) (n - (i + 1))

omit [CharZero K] in
/-- A Cauchy coefficient of positive order splits into its two endpoint terms and a strictly
 lower-order sum. -/
theorem convolution_split {n : ℕ} (hn : 0 < n) (F : ℕ → ℕ → K) :
    convolution n F = F 0 n + F n 0 + lowerConvolution n F := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  unfold convolution lowerConvolution
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_sub_one]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.sub_zero]
  ring

omit [CharZero K] in
/-- The lower convolution depends only on indices below `n`. -/
theorem lowerConvolution_congr {n : ℕ} {F G : ℕ → ℕ → K}
    (h : ∀ i, i < n → ∀ j, j < n → F i j = G i j) :
    lowerConvolution n F = lowerConvolution n G := by
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  exact h _ (by omega) _ (by omega)

/-- The `(i, j)` term of the angular transport sum in (5.3). -/
@[expose] noncomputable def angularConvection (h eta X : K) (phi u : ℕ → Jet K)
    (beta : ℕ → K) (i j : ℕ) : K :=
  beta i * (X * (phi j).radial + (phi j).value) +
    (u i).value * axialValue h (angularPower h + slowPower h j) eta X (phi j)

/-- The `(i, j)` term of the axial transport sum in (5.4). -/
@[expose] noncomputable def axialConvection (h eta X : K) (u : ℕ → Jet K)
    (beta : ℕ → K) (i j : ℕ) : K :=
  beta i * X * (u j).radial +
    (u i).value * axialValue h (axialPower h + slowPower h j) eta X (u j)

/-- The known functions supplied here are exactly the previous-order axial
viscosities and the smooth extension of the previous radial residual divided
by `X`; no current-order unknown occurs in this source. -/
@[expose] noncomputable def lowerSource (h eta X : K) (n : ℕ) (phi u : ℕ → Jet K)
    (beta : ℕ → K) (previousAngularDiffusion previousAxialDiffusion omegaQuotient : K) :
    SourceJet K where
  angular := lowerConvolution n (angularConvection h eta X phi u beta) - previousAngularDiffusion
  axial := lowerConvolution n (axialConvection h eta X u beta) - previousAxialDiffusion
  pressureProduct := lowerConvolution n (fun i j ↦ (phi i).value * (phi j).value)
  omegaQuotient := omegaQuotient

/-- The order-zero base jet of the given profile sequences. -/
@[expose] noncomputable def baseAtOrderZero (phi u : ℕ → Jet K) (beta : ℕ → K) : BaseJet K :=
  ⟨phi 0, u 0, beta 0⟩

/-- The beta formula is (5.2), with `Ubar=U+K`. -/
theorem betaValue_eq_average_formula (h lam eta : K) (u k : Jet K) :
    betaValue h lam eta u k =
      (2 * eta * u.value - 2 * eta * (dScale h + lam) * (u.value + k.value) -
        edge eta * (u.parameter + k.parameter)) / ell h eta := by
  unfold betaValue a dScale
  congr 1
  ring

omit [CharZero K] in
/-- Replacing `V=X beta` in the angular convection is exact away from the axis. -/
theorem angularConvection_radial_term {X : K} (hX : X ≠ 0) (beta f fx : K) :
    beta * (X * fx + f) = (X * beta) * (fx + f / X) := by grind


/-- Positive-order equations (5.3) to (5.5) before extraction of the endpoint terms.
The average relation is the derivative of `X Ubar = ∫₀ˣ U`, with `K=Ubar-U`.
The beta hypothesis of `expanded_iff_positiveOrder` is the second identity of (5.2). -/
@[expose] def PositiveOrderEquations (h C eta X : K) (n : ℕ) (phi u : ℕ → Jet K)
    (beta : ℕ → K) (k p : Jet K)
    (previousAngularDiffusion previousAxialDiffusion omegaQuotient : K) : Prop :=
  X * ((u n).radial + k.radial) + k.value = 0 ∧
  p.radial = inverseSquare C * convolution n (fun i j ↦ (phi i).value * (phi j).value) -
    omegaQuotient / 2 ∧
  2 * (X * (phi n).radial2 + 2 * (phi n).radial) =
    timeValue h (angularPower h + slowPower h n) eta X (phi n) +
      convolution n (angularConvection h eta X phi u beta) - previousAngularDiffusion ∧
  2 * (X * (u n).radial2 + (u n).radial) =
    timeValue h (axialPower h + slowPower h n) eta X (u n) +
      convolution n (axialConvection h eta X u beta) +
      axialValue h (-2 * a h + slowPower h n) eta X p - previousAxialDiffusion

/-- The expanded equations with order-zero base jets and lower-order source are the positive-order
equations (5.3) to (5.5). -/
theorem expanded_iff_positiveOrder (h C eta X : K) {n : ℕ} (hn : 0 < n)
    (phi u : ℕ → Jet K) (beta : ℕ → K) (k p : Jet K)
    (previousAngularDiffusion previousAxialDiffusion omegaQuotient : K)
    (hbeta : beta n = betaValue h (slowPower h n) eta (u n) k) :
    ExpandedEquations h (slowPower h n) C eta X (baseAtOrderZero phi u beta)
      (lowerSource h eta X n phi u beta previousAngularDiffusion previousAxialDiffusion
        omegaQuotient)
      (phi n) (u n) k p ↔
    PositiveOrderEquations h C eta X n phi u beta k p
      previousAngularDiffusion previousAxialDiffusion omegaQuotient := by
  simp only [ExpandedEquations, PositiveOrderEquations, convolution_split hn, angularRHS,
    axialRHS, pressureValue, pressureSource, baseAtOrderZero, lowerSource, angularConvection,
    axialConvection, slowPower, Nat.cast_zero, mul_zero, zero_mul, add_zero, hbeta]
  ring_nf

end Algebra


section Profiles

open SimilarityProfile

/-- Jets here are Fréchet partial derivatives of real profiles. -/
@[expose] noncomputable def profileJet (f : InnerProfile) (w : InnerPoint) : Jet ℝ :=
  ⟨f w, partialX f w, partialX (partialX f) w, partialEta f w⟩

/-- The `X`-derivative of a `C²` profile is `C¹`. -/
theorem partialX_contDiffAt {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ 2 f w) : ContDiffAt ℝ 1 (partialX f) w := by
  exact (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const

/-- The chain rule for `ξ ↦ f(ξ², η)`. -/
theorem hasDerivAt_squareProfile {f : InnerProfile} {r eta : ℝ}
    (hf : DifferentiableAt ℝ f (r ^ 2, eta)) :
    HasDerivAt (fun s ↦ f (s ^ 2, eta)) (2 * r * partialX f (r ^ 2, eta)) r := by
  have hc := hf.hasFDerivAt.comp_hasDerivAt r
    (((hasDerivAt_id r).pow 2).prodMk (hasDerivAt_const r eta))
  convert! hc using 1
  simp [SimilarityProfile.fderiv_inner_apply]
  ring

/-- The parameter derivative of a profile at fixed `X`. -/
theorem hasDerivAt_parameterProfile {f : InnerProfile} {X eta : ℝ}
    (hf : DifferentiableAt ℝ f (X, eta)) :
    HasDerivAt (fun z ↦ f (X, z)) (partialEta f (X, eta)) eta := by
  have hc := hf.hasFDerivAt.comp_hasDerivAt eta
    ((hasDerivAt_const eta X).prodMk (hasDerivAt_id eta))
  simpa [SimilarityProfile.fderiv_inner_apply, Function.comp_def] using hc

/-- The chain rule for `ξ ↦ 2ξ ∂_X f(ξ², η)`. -/
private theorem hasDerivAt_squareProfile_radial {f : InnerProfile} {r eta : ℝ}
    (hf : ContDiffAt ℝ 2 f (r ^ 2, eta)) :
    HasDerivAt (fun s ↦ 2 * s * partialX f (s ^ 2, eta))
      (2 * partialX f (r ^ 2, eta) + 4 * r ^ 2 * partialX (partialX f) (r ^ 2, eta)) r := by
  have hc := ((hasDerivAt_id r).const_mul 2).mul
    (hasDerivAt_squareProfile ((partialX_contDiffAt hf).differentiableAt (by norm_num)))
  convert! hc using 1
  simp only [id_eq]
  ring

/-- The unknown vector of (5.7) built from four real profiles at `(ξ², η)`. -/
@[expose] noncomputable def profileVector (phi u k p : InnerProfile) (r eta : ℝ) : Fin 6 → ℝ :=
  jetVector r (profileJet phi (r ^ 2, eta)) (profileJet u (r ^ 2, eta))
    (profileJet k (r ^ 2, eta)) (profileJet p (r ^ 2, eta))

/-- The `ξ`-derivative of the profile vector is the radial jet vector. -/
private theorem profileVector_radial {phi u k p : InnerProfile} {r eta : ℝ}
    (hphi : ContDiffAt ℝ 2 phi (r ^ 2, eta)) (hu : ContDiffAt ℝ 2 u (r ^ 2, eta))
    (hk : DifferentiableAt ℝ k (r ^ 2, eta)) (hp : DifferentiableAt ℝ p (r ^ 2, eta)) :
    (fun i ↦ deriv (fun s ↦ profileVector phi u k p s eta i) r) =
      radialJetVector r (profileJet phi (r ^ 2, eta)) (profileJet u (r ^ 2, eta))
        (profileJet k (r ^ 2, eta)) (profileJet p (r ^ 2, eta)) := by
  have hphi' := hphi.differentiableAt (by norm_num)
  have hu' := hu.differentiableAt (by norm_num)
  ext i
  fin_cases i <;> simp only [profileVector, jetVector, profileJet, radialJetVector]
  · exact (hasDerivAt_squareProfile hphi').deriv
  · exact (hasDerivAt_squareProfile hu').deriv
  · exact (hasDerivAt_squareProfile hk).deriv
  · exact (hasDerivAt_squareProfile hp).deriv
  · exact (hasDerivAt_squareProfile_radial hphi).deriv
  · exact (hasDerivAt_squareProfile_radial hu).deriv

/-- The `η`-derivative of the profile vector is the parameter jet vector. -/
private theorem profileVector_parameter {phi u k p : InnerProfile} {r eta : ℝ}
    (hphi : DifferentiableAt ℝ phi (r ^ 2, eta)) (hu : DifferentiableAt ℝ u (r ^ 2, eta))
    (hk : DifferentiableAt ℝ k (r ^ 2, eta)) (hp : DifferentiableAt ℝ p (r ^ 2, eta)) :
    (fun i ↦ deriv (fun z ↦ profileVector phi u k p r z i) eta) =
      parameterJetVector (profileJet phi (r ^ 2, eta)) (profileJet u (r ^ 2, eta))
        (profileJet k (r ^ 2, eta)) (profileJet p (r ^ 2, eta))
        (deriv (fun z ↦ profileVector phi u k p r z 4) eta)
        (deriv (fun z ↦ profileVector phi u k p r z 5) eta) := by
  ext i
  fin_cases i <;> simp only [profileVector, jetVector, profileJet, parameterJetVector]
  · exact (hasDerivAt_parameterProfile hphi).deriv
  · exact (hasDerivAt_parameterProfile hu).deriv
  · exact (hasDerivAt_parameterProfile hk).deriv
  · exact (hasDerivAt_parameterProfile hp).deriv
  · rfl
  · rfl

/-- The displayed first-order system uses derivatives of the
profiles, not independent formal jet variables. -/
@[expose] def ProfileSystem (h lam C r eta : ℝ) (b : BaseJet ℝ) (s : SourceJet ℝ)
    (phi u k p : InnerProfile) : Prop :=
  (fun i ↦ deriv (fun q ↦ profileVector phi u k p q eta i) r +
    diagonal i / r * profileVector phi u k p r eta i) =
      matrixRHS h lam C r eta b s (profileVector phi u k p r eta)
        (fun i ↦ deriv (fun z ↦ profileVector phi u k p r z i) eta)

/-- For `ξ ≠ 0`, the system (5.7) for the profile vector is equivalent to the expanded equations. -/
theorem profileSystem_iff_expanded {h lam C r eta : ℝ} (hr : r ≠ 0)
    (b : BaseJet ℝ) (s : SourceJet ℝ) {phi u k p : InnerProfile}
    (hphi : ContDiffAt ℝ 2 phi (r ^ 2, eta)) (hu : ContDiffAt ℝ 2 u (r ^ 2, eta))
    (hk : DifferentiableAt ℝ k (r ^ 2, eta)) (hp : DifferentiableAt ℝ p (r ^ 2, eta)) :
    ProfileSystem h lam C r eta b s phi u k p ↔
      ExpandedEquations h lam C eta (r ^ 2) b s (profileJet phi (r ^ 2, eta))
        (profileJet u (r ^ 2, eta)) (profileJet k (r ^ 2, eta)) (profileJet p (r ^ 2, eta)) := by
  unfold ProfileSystem
  rw [profileVector_parameter (hphi.differentiableAt (by norm_num))
    (hu.differentiableAt (by norm_num)) hk hp]
  have hdr := profileVector_radial hphi hu hk hp
  simp_rw [show ∀ i, deriv (fun q ↦ profileVector phi u k p q eta i) r =
      radialJetVector r (profileJet phi (r ^ 2, eta)) (profileJet u (r ^ 2, eta))
        (profileJet k (r ^ 2, eta)) (profileJet p (r ^ 2, eta)) i from congrFun hdr]
  exact jetSystem_iff_expanded hr b s _ _ _ _ _ _


/-- The preceding axial viscosity uses the similarity operator twice.
The negative-order term at order zero is zero. -/
@[expose]
noncomputable def precedingDiffusion (h power : ℝ) (F : ℕ → InnerProfile) (n : ℕ) : InnerProfile :=
  if n = 0 then fun _ ↦ 0 else
    Z h (power + slowPower h (n - 1) - dScale h)
      (Z h (power + slowPower h (n - 1)) (F (n - 1)))

/-- The preceding axial diffusion depends only on profiles of lower order. -/
private theorem precedingDiffusion_congr (h power : ℝ) {F G : ℕ → InnerProfile} {n : ℕ}
    (hFG : ∀ j, j < n → F j = G j) :
    precedingDiffusion h power F n = precedingDiffusion h power G n := by
  cases n with
  | zero => rfl
  | succ k => simp [precedingDiffusion, hFG k (Nat.lt_succ_self k)]

/-- Fully specified source from lower-order profile jets and a supplied
regular representative of the preceding `Ω/X`. -/
@[expose] noncomputable def profileLowerSource (h : ℝ) (n : ℕ) (phi u beta : ℕ → InnerProfile)
    (omegaQuotient : InnerProfile) (w : InnerPoint) : SourceJet ℝ :=
  lowerSource h w.2 w.1 n (fun j ↦ profileJet (phi j) w) (fun j ↦ profileJet (u j) w)
    (fun j ↦ beta j w) (precedingDiffusion h (angularPower h) phi n w)
    (precedingDiffusion h (axialPower h) u n w) (omegaQuotient w)

/-- The lower-order source depends only on profiles of lower order. -/
theorem profileLowerSource_congr (h : ℝ) {n : ℕ}
    {phi u beta phi' u' beta' : ℕ → InnerProfile} (omegaQuotient : InnerProfile)
    (hphi : ∀ j, j < n → phi j = phi' j)
    (hu : ∀ j, j < n → u j = u' j) (hbeta : ∀ j, j < n → beta j = beta' j)
    (w : InnerPoint) :
    profileLowerSource h n phi u beta omegaQuotient w =
      profileLowerSource h n phi' u' beta' omegaQuotient w := by
  have ha : lowerConvolution n (angularConvection h w.2 w.1
      (fun j ↦ profileJet (phi j) w) (fun j ↦ profileJet (u j) w) (fun j ↦ beta j w)) =
      lowerConvolution n (angularConvection h w.2 w.1
      (fun j ↦ profileJet (phi' j) w) (fun j ↦ profileJet (u' j) w) (fun j ↦ beta' j w)) := by
    apply lowerConvolution_congr
    intro i hi j hj
    simp only [angularConvection, hphi j hj, hu i hi, hbeta i hi]
  have hb : lowerConvolution n (axialConvection h w.2 w.1
      (fun j ↦ profileJet (u j) w) (fun j ↦ beta j w)) =
      lowerConvolution n (axialConvection h w.2 w.1
      (fun j ↦ profileJet (u' j) w) (fun j ↦ beta' j w)) := by
    apply lowerConvolution_congr
    intro i hi j hj
    simp only [axialConvection, hu i hi, hu j hj, hbeta i hi]
  have hc : lowerConvolution n (fun i j ↦ (profileJet (phi i) w).value *
    (profileJet (phi j) w).value) =
      lowerConvolution n (fun i j ↦ (profileJet (phi' i) w).value *
        (profileJet (phi' j) w).value) := by
    apply lowerConvolution_congr
    intro i hi j hj
    rw [hphi i hi, hphi j hj]
  simp only [profileLowerSource, lowerSource, ha, hb, hc,
    precedingDiffusion_congr h (angularPower h) hphi,
    precedingDiffusion_congr h (axialPower h) hu]

/-- The radial-average difference, with its regular value at the axis. -/
@[expose] noncomputable def averageDefect (u : InnerProfile) : InnerProfile :=
  fun w ↦ ProfileHistories.average u w - u w

/-- Away from the axis, `β` computed from `U` and its radial average defect is the formula (5.2). -/
theorem betaValue_averageDefect (Ω : ProfileHistories.RadialDomain) {u : InnerProfile}
    (hu : ContDiffOn ℝ ∞ u Ω.carrier) (h lam : ℝ) {w : InnerPoint}
    (hw : w ∈ Ω.carrier) (hX : w.1 ≠ 0) :
    betaValue h lam w.2 (profileJet u w) (profileJet (averageDefect u) w) =
      SlowDivergence.radialFlux h lam u w / w.1 := by
  have hua := (hu.contDiffAt (Ω.isOpen.mem_nhds hw)).differentiableAt (by simp)
  have haa := ((ProfileHistories.average_smooth Ω hu).contDiffAt
    (Ω.isOpen.mem_nhds hw)).differentiableAt (by simp)
  have hde : partialEta (averageDefect u) w =
      partialEta (ProfileHistories.average u) w - partialEta u w := by
    change (fderiv ℝ (fun v ↦ ProfileHistories.average u v - u v) w) (0, 1) = _
    rw [fderiv_fun_sub haa hua]
    rfl
  rw [betaValue_eq_average_formula, SlowDivergence.radialFlux_div_radial h lam u hX]
  simp only [profileJet]
  rw [hde]
  simp only [averageDefect, dScale, edge, ell, CoordinateAlgebra.D,
    CoordinateAlgebra.d, CoordinateAlgebra.L]
  simp only [div_eq_mul_inv]
  ring

end Profiles


section ComplexCoefficients

open VolterraAnalyticBounds VolterraParity

/-- The eleven finite input jets are, in order:
`φ₀, ∂Xφ₀, ∂ηφ₀, U₀, ∂XU₀, ∂ηU₀, β₀`, followed by the angular source,
axial source, lower pressure product, and regular quotient `Ω_(n-1)/X`.
Regularity is required of these finite jets, not inferred from
separate smoothness of a lower-order profile. -/
abbrev CoefficientData := Fin 11 → ℝ × ℂ → ℂ

/-- The base jets read from the eleven coefficient inputs. -/
@[expose] noncomputable def coefficientBase (F : CoefficientData) (X : ℝ) (z : ℂ) : BaseJet ℂ :=
  ⟨⟨F 0 (X, z), F 1 (X, z), 0, F 2 (X, z)⟩,
    ⟨F 3 (X, z), F 4 (X, z), 0, F 5 (X, z)⟩, F 6 (X, z)⟩

/-- The source jets read from the eleven coefficient inputs. -/
@[expose] noncomputable def coefficientSource (F : CoefficientData) (X : ℝ) (z : ℂ) : SourceJet ℂ :=
  ⟨F 7 (X, z), F 8 (X, z), F 9 (X, z), F 10 (X, z)⟩

/-- The coefficient field `A₀` built from the coefficient inputs. -/
@[expose] noncomputable def coefficient0 (h lam C : ℂ) (F : CoefficientData) : Coeff :=
  fun r z ↦ A0 h lam C (r : ℂ) z (coefficientBase F (r ^ 2) z)

/-- The coefficient field `A₁` built from the coefficient inputs. -/
@[expose] noncomputable def coefficient1 (h : ℂ) (F : CoefficientData) : Coeff :=
  fun r z ↦ A1 h (r : ℂ) z (coefficientBase F (r ^ 2) z)

/-- The source field `fₙ` built from the coefficient inputs. -/
@[expose] noncomputable def sourceField (h C : ℂ) (F : CoefficientData) : Field :=
  fun r z ↦ forcing h C (r : ℂ) z (coefficientSource F (r ^ 2) z)

/-- `A₁` built from the coefficient inputs has the sparse derivative shape. -/
theorem coefficient1_shape (h : ℂ) (F : CoefficientData) :
    DerivativeShape (coefficient1 h F) := by
  intro r z i j hij
  fin_cases i <;> fin_cases j <;> norm_num [A1] at hij <;> norm_num [coefficient1, A1]

/-- The diagonal of (5.7) is the Volterra exponent vector. -/
theorem diagonal_eq_exponent (i : Fin 6) :
    (diagonal i : ℂ) = (exponent i : ℂ) := by
  fin_cases i <;> norm_num [diagonal, exponent]

/-- `A₀` has the parity required by the Volterra solver. -/
theorem coefficient0_parity (h lam C : ℂ) (F : CoefficientData) :
    CoefficientParity (coefficient0 h lam C F) := by
  intro r z i j
  simp only [coefficient0, neg_sq, Complex.ofReal_neg]
  fin_cases i <;> fin_cases j <;> simp [A0, paritySign, axialValue]

/-- `A₁` has the parity required by the Volterra solver. -/
theorem coefficient1_parity (h : ℂ) (F : CoefficientData) :
    CoefficientParity (coefficient1 h F) := by
  intro r z i j
  simp only [coefficient1, neg_sq, Complex.ofReal_neg]
  fin_cases i <;> fin_cases j <;> simp [A1, paritySign]

/-- The source has the parity required by the Volterra solver. -/
theorem sourceField_parity (h C : ℂ) (F : CoefficientData) :
    ForcingParity (sourceField h C F) := by
  intro r z i
  simp only [sourceField, neg_sq, Complex.ofReal_neg]
  fin_cases i <;> simp [forcing, paritySign]

/-- The real radius `r`, as a complex number, is smooth in `(r, z)`. -/
private theorem ofReal_fst_contDiffAt {n : WithTop ℕ∞} {w : ℝ × ℂ} :
    ContDiffAt ℝ n (fun v : ℝ × ℂ ↦ (v.1 : ℂ)) w :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp w contDiffAt_fst

/-- `L⁻¹ = (1 - 2 h z²)⁻¹` is smooth in `(r, z)` where `L ≠ 0`. -/
private theorem ell_inv_contDiffAt {n : WithTop ℕ∞} {h : ℂ} {w : ℝ × ℂ} (hL : ell h w.2 ≠ 0) :
    ContDiffAt ℝ n (fun v : ℝ × ℂ ↦ (1 - 2 * h * v.2 ^ 2)⁻¹) w := by
  change 1 - 2 * h * w.2 ^ 2 ≠ 0 at hL
  exact (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_snd.pow 2))).inv hL

/-- `L⁻¹ = (1 - 2 h z²)⁻¹` is holomorphic where `L ≠ 0`. -/
private theorem ell_inv_analyticAt {h z : ℂ} (hL : ell h z ≠ 0) :
    AnalyticAt ℂ (fun v : ℂ ↦ (1 - 2 * h * v ^ 2)⁻¹) z := by
  change 1 - 2 * h * z ^ 2 ≠ 0 at hL
  exact (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 2))).inv hL

/-- Smoothness of an unfolded entry of `A₀`, `A₁` or the source, from the input regularity
`hF`, the real-radius regularity `hcoe`, and the reciprocal regularity `hlinv`. -/
local macro "entry_contDiffAt " hF:term:max hlinv:term:max hcoe:term:max : tactic => `(tactic|
  repeat' first
    | exact contDiffAt_const
    | exact $hF _
    | exact contDiffAt_snd
    | exact $hcoe
    | exact $hlinv
    | apply ContDiffAt.add
    | apply ContDiffAt.sub
    | apply ContDiffAt.mul
    | apply ContDiffAt.neg)

/-- `entry_analyticAt hF hlinv` proves that an unfolded entry of `A₀`, `A₁` or the source is
holomorphic in the parameter at `z`: it splits sums, differences, products and negations down to
constants, the inputs (`hF _`), the parameter and `L⁻¹` (`hlinv`). -/
local macro "entry_analyticAt " hF:term:max hlinv:term:max : tactic => `(tactic|
  repeat' first
    | exact analyticAt_const
    | exact $hF _
    | exact analyticAt_id
    | exact $hlinv
    | apply AnalyticAt.fun_add
    | apply AnalyticAt.fun_sub
    | apply AnalyticAt.fun_mul
    | apply AnalyticAt.fun_neg)

/-- `A₀` is `Cⁿ` where its inputs are, pulled back by `ξ ↦ ξ²`, and `L ≠ 0`. -/
theorem coefficient0_contDiffAt_of_pullback {n : WithTop ℕ∞} {h lam C : ℂ} {F : CoefficientData}
    {w : ℝ × ℂ} (hF : ∀ i, ContDiffAt ℝ n (fun v : ℝ × ℂ ↦ F i (v.1 ^ 2, v.2)) w)
    (hL : ell h w.2 ≠ 0) (i j : Fin 6) :
    ContDiffAt ℝ n (fun v : ℝ × ℂ ↦ coefficient0 h lam C F v.1 v.2 i j) w := by
  have hlinv := ell_inv_contDiffAt (n := n) (h := h) (w := w) hL
  have hcoe := ofReal_fst_contDiffAt (n := n) (w := w)
  fin_cases i <;> fin_cases j <;>
    simp only [coefficient0, A0, coefficientBase, Fin.isValue, ell, div_eq_mul_inv, axialValue,
      edge, neg_mul, neg_add_rev, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.mk_one, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val] <;>
    entry_contDiffAt hF hlinv hcoe

/-- `A₁` is `Cⁿ` where its inputs are, pulled back by `ξ ↦ ξ²`, and `L ≠ 0`. -/
theorem coefficient1_contDiffAt_of_pullback {n : WithTop ℕ∞} {h : ℂ} {F : CoefficientData}
    {w : ℝ × ℂ} (hF : ∀ i, ContDiffAt ℝ n (fun v : ℝ × ℂ ↦ F i (v.1 ^ 2, v.2)) w)
    (hL : ell h w.2 ≠ 0) (i j : Fin 6) :
    ContDiffAt ℝ n (fun v : ℝ × ℂ ↦ coefficient1 h F v.1 v.2 i j) w := by
  have hlinv := ell_inv_contDiffAt (n := n) (h := h) (w := w) hL
  have hcoe := ofReal_fst_contDiffAt (n := n) (w := w)
  fin_cases i <;> fin_cases j <;>
    simp only [coefficient1, A1, edge, coefficientBase, Fin.isValue, ell, div_eq_mul_inv,
      neg_mul, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
      Matrix.cons_val] <;>
    entry_contDiffAt hF hlinv hcoe

/-- The source is `Cⁿ` where its inputs are, pulled back by `ξ ↦ ξ²`, and `L ≠ 0`. -/
theorem sourceField_contDiffAt_of_pullback {n : WithTop ℕ∞} {h C : ℂ} {F : CoefficientData}
    {w : ℝ × ℂ} (hF : ∀ i, ContDiffAt ℝ n (fun v : ℝ × ℂ ↦ F i (v.1 ^ 2, v.2)) w)
    (hL : ell h w.2 ≠ 0) (i : Fin 6) :
    ContDiffAt ℝ n (fun v : ℝ × ℂ ↦ sourceField h C F v.1 v.2 i) w := by
  have hlinv := ell_inv_contDiffAt (n := n) (h := h) (w := w) hL
  have hcoe := ofReal_fst_contDiffAt (n := n) (w := w)
  fin_cases i <;>
    simp only [sourceField, forcing, pressureSource, coefficientSource, Fin.isValue,
      div_eq_mul_inv, ell, Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val] <;>
    entry_contDiffAt hF hlinv hcoe

/-- `A₀` is holomorphic in the parameter where its inputs are and `L ≠ 0`. -/
theorem coefficient0_analyticAt {h lam C : ℂ} {F : CoefficientData} {r : ℝ} {z : ℂ}
    (hF : ∀ i, AnalyticAt ℂ (fun v ↦ F i (r ^ 2, v)) z) (hL : ell h z ≠ 0) (i j : Fin 6) :
    AnalyticAt ℂ (fun v ↦ coefficient0 h lam C F r v i j) z := by
  have hlinv := ell_inv_analyticAt (h := h) (z := z) hL
  fin_cases i <;> fin_cases j <;>
    simp only [coefficient0, A0, coefficientBase, Fin.isValue, ell, div_eq_mul_inv, axialValue,
      edge, neg_mul, neg_add_rev, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.mk_one, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val] <;>
    entry_analyticAt hF hlinv

/-- `A₁` is holomorphic in the parameter where its inputs are and `L ≠ 0`. -/
theorem coefficient1_analyticAt {h : ℂ} {F : CoefficientData} {r : ℝ} {z : ℂ}
    (hF : ∀ i, AnalyticAt ℂ (fun v ↦ F i (r ^ 2, v)) z) (hL : ell h z ≠ 0) (i j : Fin 6) :
    AnalyticAt ℂ (fun v ↦ coefficient1 h F r v i j) z := by
  have hlinv := ell_inv_analyticAt (h := h) (z := z) hL
  fin_cases i <;> fin_cases j <;>
    simp only [coefficient1, A1, edge, coefficientBase, Fin.isValue, ell, div_eq_mul_inv,
      neg_mul, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
      Matrix.cons_val] <;>
    entry_analyticAt hF hlinv

/-- The source is holomorphic in the parameter where its inputs are and `L ≠ 0`. -/
theorem sourceField_analyticAt {h C : ℂ} {F : CoefficientData} {r : ℝ} {z : ℂ}
    (hF : ∀ i, AnalyticAt ℂ (fun v ↦ F i (r ^ 2, v)) z) (hL : ell h z ≠ 0) (i : Fin 6) :
    AnalyticAt ℂ (fun v ↦ sourceField h C F r v i) z := by
  have hlinv := ell_inv_analyticAt (h := h) (z := z) hL
  fin_cases i <;>
    simp only [sourceField, forcing, pressureSource, coefficientSource, Fin.isValue,
      div_eq_mul_inv, ell, Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val] <;>
    entry_analyticAt hF hlinv

end ComplexCoefficients


section RealOutput

open VolterraAnalyticBounds

/-- The complexification of a real jet. -/
@[expose] noncomputable def complexJet (j : Jet ℝ) : Jet ℂ :=
  ⟨j.value, j.radial, j.radial2, j.parameter⟩

/-- The complexification of a real base jet. -/
@[expose] noncomputable def complexBase (b : BaseJet ℝ) : BaseJet ℂ :=
  ⟨complexJet b.phi, complexJet b.axial, b.beta⟩

/-- The complexification of a real source jet. -/
@[expose] noncomputable def complexSource (s : SourceJet ℝ) : SourceJet ℂ :=
  ⟨s.angular, s.axial, s.pressureProduct, s.omegaQuotient⟩

/-- At real inputs, `A₀` is the complexification of the real matrix. -/
private theorem A0_ofReal (h lam C r eta : ℝ) (b : BaseJet ℝ) :
    A0 (h : ℂ) (lam : ℂ) (C : ℂ) (r : ℂ) (eta : ℂ) (complexBase b) =
      (A0 h lam C r eta b).map Complex.ofReal := by
  -- Normalize casts once before splitting into the 36 matrix entries.
  simp only [A0, complexBase, complexJet, angularPower, axialPower,
    axialValue, inverseSquare, a, dScale, ell, edge,
    ← Complex.ofReal_zero, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- At real inputs, `A₁` is the complexification of the real matrix. -/
private theorem A1_ofReal (h r eta : ℝ) (b : BaseJet ℝ) :
    A1 (h : ℂ) (r : ℂ) (eta : ℂ) (complexBase b) =
      (A1 h r eta b).map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A1, complexBase, complexJet, Matrix.map, dScale, ell, edge]

/-- At real inputs, the source is the complexification of the real source. -/
private theorem forcing_ofReal (h C r eta : ℝ) (s : SourceJet ℝ) :
    forcing (h : ℂ) (C : ℂ) (r : ℂ) (eta : ℂ) (complexSource s) =
      fun i ↦ ((forcing h C r eta s i : ℝ) : ℂ) := by
  ext i
  fin_cases i <;>
    simp [forcing, complexSource, pressureSource, inverseSquare, ell]

/-- The diagonal is real. -/
private theorem diagonal_ofReal (i : Fin 6) :
    (diagonal i : ℂ) = ((diagonal i : ℝ) : ℂ) := by
  fin_cases i <;> norm_num [diagonal]

/-- Taking real parts commutes with the explicit system at real input jets. -/
private theorem matrixRHS_realPart (h lam C r eta : ℝ) (b : BaseJet ℝ) (s : SourceJet ℝ)
    (w v : Vec) (i : Fin 6) :
    (matrixRHS (h : ℂ) (lam : ℂ) (C : ℂ) (r : ℂ) (eta : ℂ)
      (complexBase b) (complexSource s) w v i).re =
    matrixRHS h lam C r eta b s (fun j ↦ (w j).re) (fun j ↦ (v j).re) i := by
  simp only [matrixRHS, A0_ofReal, A1_ofReal, forcing_ofReal, Pi.add_apply, Complex.add_re]
  simp [Matrix.mulVec, dotProduct, Matrix.map, Complex.mul_re]

/-- The real part of a complex solution at a real parameter. -/
@[expose] noncomputable def realTrace (W : Field) (r eta : ℝ) (i : Fin 6) : ℝ :=
  (W r (eta : ℂ) i).re

/-- A complex solution with real coefficients yields a real solution by
componentwise real part. Both radial and parameter derivatives in the result
are real derivatives; no reality of the chosen complex solution is assumed. -/
theorem realTrace_solves_system (h lam C r eta : ℝ) (b : BaseJet ℝ) (s : SourceJet ℝ)
    (W : Field)
    (hr : ∀ i, DifferentiableAt ℝ (fun q ↦ W q (eta : ℂ) i) r)
    (hz : ∀ i, DifferentiableAt ℂ (fun z ↦ W r z i) (eta : ℂ))
    (hW : ∀ i, deriv (fun q ↦ W q (eta : ℂ) i) r +
      (diagonal i : ℂ) / (r : ℂ) * W r (eta : ℂ) i =
      matrixRHS (h : ℂ) (lam : ℂ) (C : ℂ) (r : ℂ) (eta : ℂ)
        (complexBase b) (complexSource s) (W r (eta : ℂ))
        (fun j ↦ deriv (fun z ↦ W r z j) (eta : ℂ)) i) :
    ∀ i, deriv (fun q ↦ realTrace W q eta i) r +
      (diagonal i : ℝ) / r * realTrace W r eta i =
      matrixRHS h lam C r eta b s (realTrace W r eta)
        (fun j ↦ deriv (fun z ↦ realTrace W r z j) eta) i := by
  have hrd (i : Fin 6) : deriv (fun q ↦ realTrace W q eta i) r =
      (deriv (fun q ↦ W q (eta : ℂ) i) r).re := by
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hr i).hasDerivAt).deriv
  have hzd (i : Fin 6) : deriv (fun z ↦ realTrace W r z i) eta =
      (deriv (fun z ↦ W r z i) (eta : ℂ)).re :=
    (hz i).hasDerivAt.real_of_complex.deriv
  intro i
  have he := congrArg Complex.re (hW i)
  have hc : (diagonal i : ℂ) / (r : ℂ) = (((diagonal i : ℝ) / r : ℝ) : ℂ) := by
    rw [diagonal_ofReal, Complex.ofReal_div]
  rw [Complex.add_re, hc, Complex.mul_re, matrixRHS_realPart] at he
  rw [hrd i]
  simp_rw [hzd]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  exact he

end RealOutput

end NavierStokes.PositiveAxisSystem
