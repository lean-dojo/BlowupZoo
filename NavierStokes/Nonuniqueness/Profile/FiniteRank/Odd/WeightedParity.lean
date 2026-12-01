/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.WeightedTrig
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2QuotientParity
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity

/-!
# Parities of the weighted tables of an odd field

The exact quadrature rules for the energy and residual Gram matrices need the parity of every
weighted table about `β = 0`, `β = π/2`, `θ = 0` and `θ = π/2`. They are the same for every odd
field, since they follow from the layout: the velocity tables are even in `β` about `0` and odd
about `π/2`, and the pressure table is odd about both. The weighted velocity tables are odd
about `β = 0` and even about `β = π/2`, the weighted derivative tables even about `β = 0` and odd
about `β = π/2`; in `θ` the parities are those of the frame components of an odd axisymmetric
field (`velocityParityθ₀`, `velocityParityθπ`, `gradientParityθ₀`, `gradientParityθπ`). The
weighted residual tables are odd about `β = 0` and have the parities of the velocity in `θ`;
about `β = π/2` they have none, since the velocity terms are even and the pressure gradient odd
there.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {N K : ℕ} (A : CandidateCoefficients N K)

/-- Every profile velocity component is odd about `β = 0`. -/
theorem velocityTrig_parityAtβ_zero (k : Fin 3) : ParityAtβ 0 false (A.velocityTrig k) := by
  fin_cases k
  · exact parityAtβ_false_iff.mpr A.radialTrig_isOddAtβ_zero
  · exact parityAtβ_false_iff.mpr A.polarTrig_isOddAtβ_zero
  · exact parityAtβ_false_iff.mpr A.swirlTrig_isOddAtβ_zero

/-- At θ zero, the profile radial velocity is even and the polar and swirl velocities are odd. -/
theorem velocityTrig_parityAtθ_zero (k : Fin 3) :
    ParityAtθ 0 (![true, false, false] k) (A.velocityTrig k) := by
  fin_cases k
  · exact parityAtθ_true_iff.mpr A.radialTrig_isEvenAtθ_zero
  · exact parityAtθ_false_iff.mpr A.polarTrig_isOddAtθ_zero
  · exact parityAtθ_false_iff.mpr A.swirlTrig_isOddAtθ_zero

/-- About `θ = π/2`, the profile radial and swirl velocities are even and the polar velocity is
odd. -/
theorem velocityTrig_parityAtθ_pi_div_two (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (![true, false, true] k) (A.velocityTrig k) := by
  fin_cases k
  · exact parityAtθ_true_iff.mpr A.radialTrig_isEvenAtθ_pi_div_two
  · exact parityAtθ_false_iff.mpr A.polarTrig_isOddAtθ_pi_div_two
  · exact parityAtθ_true_iff.mpr A.swirlTrig_isEvenAtθ_pi_div_two

/-- The profile swirl velocity has no cosine θ coefficients. -/
theorem velocityTrig_swirl_coeff_cos_θ (i : Fin 2) (k : Fin (2 * N + 1 + 1))
    (l : Fin (2 * K + 1)) : (A.velocityTrig 2).coeff i 0 k l = 0 :=
  A.swirlTrig_coeff_cos_θ i k l

end NavierStokes.SpectralProfile.CandidateCoefficients

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Set
open NavierStokes.SpectralProfile.CompactifiedTrig (originGradient weightedOriginGradient
  polarFluxNumerator OriginSupported angularLaplacianNumerator radialDθDivSinθ polarDivSinθ
  swirlDivSinθ drift convection radialLaplacian originAngularLaplacian pressureGradient)

/-- The parities in `θ` about `0` of the frame components of an odd axisymmetric velocity. -/
def velocityParityθ₀ : Fin 3 → Bool := ![true, false, false]

/-- The parities in `θ` about `π/2` of the frame components of an odd axisymmetric velocity. -/
def velocityParityθπ : Fin 3 → Bool := ![false, true, false]

/-- The parities in `θ` about `0` of the frame matrix of the derivative. -/
def gradientParityθ₀ : Fin 3 → Fin 3 → Bool :=
  ![![true, false, false], ![false, true, true], ![false, true, true]]

/-- The parities in `θ` about `π/2` of the frame matrix of the derivative. -/
def gradientParityθπ : Fin 3 → Fin 3 → Bool :=
  ![![false, true, false], ![true, false, true], ![false, true, false]]

namespace OddCoefficients

variable {M L : ℕ} (B : OddCoefficients M L)

/-- Every odd-sector velocity component is even about `β = 0`. -/
theorem velocityTrig_parityAtβ_zero (k : Fin 3) : ParityAtβ 0 true (B.velocityTrig k) := by
  fin_cases k
  · exact parityAtβ_true_iff.mpr B.radialTrig_isEvenAtβ_zero
  · exact parityAtβ_true_iff.mpr B.polarTrig_isEvenAtβ_zero
  · exact parityAtβ_true_iff.mpr B.swirlTrig_isEvenAtβ_zero

/-- Every odd-sector velocity component is odd about `β = π/2`. -/
theorem velocityTrig_parityAtβ_pi_div_two (k : Fin 3) :
    ParityAtβ (Real.pi / 2) false (B.velocityTrig k) := by
  fin_cases k
  · exact parityAtβ_false_iff.mpr B.radialTrig_isOddAtβ_pi_div_two
  · exact parityAtβ_false_iff.mpr B.polarTrig_isOddAtβ_pi_div_two
  · exact parityAtβ_false_iff.mpr B.swirlTrig_isOddAtβ_pi_div_two

/-- At θ zero, the odd-sector radial velocity is even and its polar and swirl velocities are odd. -/
theorem velocityTrig_parityAtθ_zero (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (B.velocityTrig k) := by
  fin_cases k
  · exact parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_zero
  · exact parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_zero
  · exact parityAtθ_false_iff.mpr B.swirlTrig_isOddAtθ_zero

/-- About `θ = π/2`, the odd-sector radial and swirl velocities are odd and the polar velocity is
even. -/
theorem velocityTrig_parityAtθ_pi_div_two (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k) (B.velocityTrig k) := by
  fin_cases k
  · exact parityAtθ_false_iff.mpr B.radialTrig_isOddAtθ_pi_div_two
  · exact parityAtθ_true_iff.mpr B.polarTrig_isEvenAtθ_pi_div_two
  · exact parityAtθ_false_iff.mpr B.swirlTrig_isOddAtθ_pi_div_two

/-! ### Weighted velocity tables -/

/-- Every weighted odd-sector velocity component is odd about `β = 0`. -/
theorem weightedVelocityTrig_parityAtβ_zero (k : Fin 3) :
    ParityAtβ 0 false (B.weightedVelocityTrig k) := by
  have hD := ParityAtβ.divCosβ_zero (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtβ_zero k)
  unfold weightedVelocityTrig
  trig_parity

/-- Every weighted odd-sector velocity component is even about `β = π/2`. -/
theorem weightedVelocityTrig_parityAtβ_pi_div_two (k : Fin 3) :
    ParityAtβ (Real.pi / 2) true (B.weightedVelocityTrig k) := by
  have hD := ParityAtβ.divCosβ_pi_div_two (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtβ_pi_div_two k)
  unfold weightedVelocityTrig
  trig_parity

/-- The weighted velocity retains the componentwise velocity parities about θ zero. -/
theorem weightedVelocityTrig_parityAtθ_zero (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (B.weightedVelocityTrig k) := by
  have hD := ParityAtθ.divCosβ (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtθ_zero k)
  unfold weightedVelocityTrig
  fin_cases k <;> trig_parity

/-- The weighted velocity retains the componentwise velocity parities about `θ = π/2`. -/
theorem weightedVelocityTrig_parityAtθ_pi_div_two (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k) (B.weightedVelocityTrig k) := by
  have hD := ParityAtθ.divCosβ (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtθ_pi_div_two k)
  unfold weightedVelocityTrig
  fin_cases k <;> trig_parity

/-! ### Weighted derivative tables -/

/-- Every weighted gradient entry is even about β zero. -/
theorem weightedGradientTrig_parityAtβ_zero (i j : Fin 3) :
    ParityAtβ 0 true (B.weightedGradientTrig i j) := by
  have hU := B.velocityTrig_originSupported
  have h0 := B.velocityTrig_parityAtβ_zero 0
  have h1 := B.velocityTrig_parityAtβ_zero 1
  have h2 := B.velocityTrig_parityAtβ_zero 2
  have n01 : ParityAtβ 0 true ((B.velocityTrig 0).dθ - B.velocityTrig 1) := by trig_parity
  have n11 : ParityAtβ 0 true ((B.velocityTrig 1).dθ + B.velocityTrig 0) := by trig_parity
  have n21 : ParityAtβ 0 true (B.velocityTrig 2).dθ := by trig_parity
  have n22 : ParityAtβ 0 true (polarFluxNumerator B.velocityTrig) := by
    unfold polarFluxNumerator
    trig_parity
  have q01 := ParityAtβ.of_mul_sin_zero hU.eval_divSinβOfCos_radialDθ_sub n01
  have q02 := ParityAtβ.of_mul_sin_zero hU.eval_divSinβOfCos_swirl h2
  have q11 := ParityAtβ.of_mul_sin_zero hU.eval_divSinβOfCos_polarDθ_add n11
  have q21 := ParityAtβ.of_mul_sin_zero hU.eval_divSinβOfCos_swirlDθ n21
  have q22 := ParityAtβ.of_mul_sin_zero hU.eval_divSinβOfCos_polarFluxNumerator n22
  have c2 := OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ
  have cF := OriginSupported.coeff_cos_θ_divSinβOfCos hU.coeff_cos_θ_polarFluxNumerator
  unfold weightedGradientTrig weightedOriginGradient
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    trig_parity

/-- Every weighted gradient entry is odd about `β = π/2`. -/
theorem weightedGradientTrig_parityAtβ_pi_div_two (i j : Fin 3) :
    ParityAtβ (Real.pi / 2) false (B.weightedGradientTrig i j) := by
  have hU := B.velocityTrig_originSupported
  have h0 := B.velocityTrig_parityAtβ_pi_div_two 0
  have h1 := B.velocityTrig_parityAtβ_pi_div_two 1
  have h2 := B.velocityTrig_parityAtβ_pi_div_two 2
  have n01 : ParityAtβ (Real.pi / 2) false ((B.velocityTrig 0).dθ - B.velocityTrig 1) := by
    trig_parity
  have n11 : ParityAtβ (Real.pi / 2) false ((B.velocityTrig 1).dθ + B.velocityTrig 0) := by
    trig_parity
  have n21 : ParityAtβ (Real.pi / 2) false (B.velocityTrig 2).dθ := by trig_parity
  have n22 : ParityAtβ (Real.pi / 2) false (polarFluxNumerator B.velocityTrig) := by
    unfold polarFluxNumerator
    trig_parity
  have q01 :=
    ParityAtβ.of_mul_sin_pi_div_two hU.eval_divSinβOfCos_radialDθ_sub n01
  have q02 := ParityAtβ.of_mul_sin_pi_div_two hU.eval_divSinβOfCos_swirl h2
  have q11 := ParityAtβ.of_mul_sin_pi_div_two hU.eval_divSinβOfCos_polarDθ_add n11
  have q21 := ParityAtβ.of_mul_sin_pi_div_two hU.eval_divSinβOfCos_swirlDθ n21
  have q22 :=
    ParityAtβ.of_mul_sin_pi_div_two hU.eval_divSinβOfCos_polarFluxNumerator n22
  have c2 := OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ
  have cF := OriginSupported.coeff_cos_θ_divSinβOfCos hU.coeff_cos_θ_polarFluxNumerator
  unfold weightedGradientTrig weightedOriginGradient
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    trig_parity

/-- The weighted gradient has the entrywise θ-zero parities specified by `gradientParityθ₀`. -/
theorem weightedGradientTrig_parityAtθ_zero (i j : Fin 3) :
    ParityAtθ 0 (gradientParityθ₀ i j) (B.weightedGradientTrig i j) := by
  have hU := B.velocityTrig_originSupported
  have h0 := B.velocityTrig_parityAtθ_zero 0
  have h1 := B.velocityTrig_parityAtθ_zero 1
  have h2 := B.velocityTrig_parityAtθ_zero 2
  simp only [velocityParityθ₀, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  have n01 : ParityAtθ 0 false ((B.velocityTrig 0).dθ - B.velocityTrig 1) := by trig_parity
  have n11 : ParityAtθ 0 true ((B.velocityTrig 1).dθ + B.velocityTrig 0) := by trig_parity
  have n21 : ParityAtθ 0 true (B.velocityTrig 2).dθ := by trig_parity
  have n22 : ParityAtθ 0 false (polarFluxNumerator B.velocityTrig) := by
    unfold polarFluxNumerator
    trig_parity
  have q01 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_radialDθ_sub n01
  have q02 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_swirl h2
  have q11 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_polarDθ_add n11
  have q21 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_swirlDθ n21
  have q22 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_polarFluxNumerator n22
  have c2 := OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ
  have cF := OriginSupported.coeff_cos_θ_divSinβOfCos hU.coeff_cos_θ_polarFluxNumerator
  unfold weightedGradientTrig weightedOriginGradient
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      gradientParityθ₀] <;>
    trig_parity

/-- The weighted gradient has the entrywise `θ = π/2` parities specified by `gradientParityθπ`. -/
theorem weightedGradientTrig_parityAtθ_pi_div_two (i j : Fin 3) :
    ParityAtθ (Real.pi / 2) (gradientParityθπ i j) (B.weightedGradientTrig i j) := by
  have hU := B.velocityTrig_originSupported
  have h0 := B.velocityTrig_parityAtθ_pi_div_two 0
  have h1 := B.velocityTrig_parityAtθ_pi_div_two 1
  have h2 := B.velocityTrig_parityAtθ_pi_div_two 2
  simp only [velocityParityθπ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  have n01 : ParityAtθ (Real.pi / 2) true ((B.velocityTrig 0).dθ - B.velocityTrig 1) := by
    trig_parity
  have n11 : ParityAtθ (Real.pi / 2) false ((B.velocityTrig 1).dθ + B.velocityTrig 0) := by
    trig_parity
  have n21 : ParityAtθ (Real.pi / 2) true (B.velocityTrig 2).dθ := by trig_parity
  have n22 : ParityAtθ (Real.pi / 2) false (polarFluxNumerator B.velocityTrig) := by
    unfold polarFluxNumerator
    trig_parity
  have q01 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_radialDθ_sub n01
  have q02 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_swirl h2
  have q11 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_polarDθ_add n11
  have q21 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_swirlDθ n21
  have q22 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_polarFluxNumerator n22
  have c2 := OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ
  have cF := OriginSupported.coeff_cos_θ_divSinβOfCos hU.coeff_cos_θ_polarFluxNumerator
  unfold weightedGradientTrig weightedOriginGradient
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      gradientParityθπ] <;>
    trig_parity

/-! ### Weighted residual tables -/

variable {N K Nβ Nθ : ℕ} (A : SpectralProfile.CandidateCoefficients N K)

/-- With enough modes to contain every product, each residual component is odd about β zero. -/
theorem residualTrig_parityAtβ_zero (eigenvalue μ : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    ParityAtβ 0 false (B.residualTrig A eigenvalue μ k : TrigPoly2 Nβ Nθ ℝ) := by
  have hU := B.velocityTrig_originSupported
  have h0 := B.velocityTrig_parityAtβ_zero 0
  have h1 := B.velocityTrig_parityAtβ_zero 1
  have h2 := B.velocityTrig_parityAtβ_zero 2
  have a0 := A.velocityTrig_parityAtβ_zero 0
  have a1 := A.velocityTrig_parityAtβ_zero 1
  have a2 := A.velocityTrig_parityAtβ_zero 2
  have hP := parityAtβ_false_iff.mpr B.pressureTrig_isOddAtβ_zero
  have sA := A.velocityTrig_swirl_coeff_cos_θ
  have sB := hU.swirl_coeff_cos_θ
  have sB0 := coeff_dθ_zero_of_coeff_one hU.radial_coeff_sin_θ
  have sB1 := hU.polar_coeff_cos_θ
  have hD := ParityAtβ.divCosβ_zero (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtβ_zero k)
  have nL : ParityAtβ 0 true
      (angularLaplacianNumerator B.velocityTrig k) := by
    fin_cases k <;>
      simp only [angularLaplacianNumerator,
        radialDθDivSinθ,
        polarDivSinθ,
        swirlDivSinθ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      trig_parity
  have qL := ParityAtβ.of_mul_sin_zero (hU.eval_divSinβOfCos_angularLaplacianNumerator k) nL
  fin_cases k <;>
    simp only [residualTrig, drift,
      convection,
      radialLaplacian,
      originAngularLaplacian,
      pressureGradient,
      swirlDivSinθ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hD qL ⊢ <;>
    trig_parity

/-- With enough modes to contain every product, the residual has the velocity-component parities
about θ zero. -/
theorem residualTrig_parityAtθ_zero (eigenvalue μ : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k)
      (B.residualTrig A eigenvalue μ k : TrigPoly2 Nβ Nθ ℝ) := by
  have hU := B.velocityTrig_originSupported
  have h0 := B.velocityTrig_parityAtθ_zero 0
  have h1 := B.velocityTrig_parityAtθ_zero 1
  have h2 := B.velocityTrig_parityAtθ_zero 2
  have a0 := A.velocityTrig_parityAtθ_zero 0
  have a1 := A.velocityTrig_parityAtθ_zero 1
  have a2 := A.velocityTrig_parityAtθ_zero 2
  have hP := parityAtθ_true_iff.mpr B.pressureTrig_isEvenAtθ_zero
  have sA := A.velocityTrig_swirl_coeff_cos_θ
  have sB := hU.swirl_coeff_cos_θ
  have sB0 := coeff_dθ_zero_of_coeff_one hU.radial_coeff_sin_θ
  have sB1 := hU.polar_coeff_cos_θ
  have hD := ParityAtθ.divCosβ (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtθ_zero k)
  have nL : ParityAtθ 0 (velocityParityθ₀ k)
      (angularLaplacianNumerator B.velocityTrig k) := by
    fin_cases k <;>
      simp only [angularLaplacianNumerator,
        radialDθDivSinθ,
        polarDivSinθ,
        swirlDivSinθ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      trig_parity
  have qL := ParityAtθ.of_mul_sin (hU.eval_divSinβOfCos_angularLaplacianNumerator k) nL
  fin_cases k <;>
    simp only [residualTrig, drift,
      convection,
      radialLaplacian,
      originAngularLaplacian,
      pressureGradient,
      swirlDivSinθ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hD qL ⊢ <;>
    trig_parity

/-- With enough modes to contain every product, the residual has the velocity-component parities
about `θ = π/2`. -/
theorem residualTrig_parityAtθ_pi_div_two (eigenvalue μ : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k)
      (B.residualTrig A eigenvalue μ k : TrigPoly2 Nβ Nθ ℝ) := by
  have hU := B.velocityTrig_originSupported
  have h0 := B.velocityTrig_parityAtθ_pi_div_two 0
  have h1 := B.velocityTrig_parityAtθ_pi_div_two 1
  have h2 := B.velocityTrig_parityAtθ_pi_div_two 2
  have a0 := A.velocityTrig_parityAtθ_pi_div_two 0
  have a1 := A.velocityTrig_parityAtθ_pi_div_two 1
  have a2 := A.velocityTrig_parityAtθ_pi_div_two 2
  have hP := parityAtθ_false_iff.mpr B.pressureTrig_isOddAtθ_pi_div_two
  have sA := A.velocityTrig_swirl_coeff_cos_θ
  have sB := hU.swirl_coeff_cos_θ
  have sB0 := coeff_dθ_zero_of_coeff_one hU.radial_coeff_sin_θ
  have sB1 := hU.polar_coeff_cos_θ
  have hD := ParityAtθ.divCosβ (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtθ_pi_div_two k)
  have nL : ParityAtθ (Real.pi / 2) (velocityParityθπ k)
      (angularLaplacianNumerator B.velocityTrig k) := by
    fin_cases k <;>
      simp only [angularLaplacianNumerator,
        radialDθDivSinθ,
        polarDivSinθ,
        swirlDivSinθ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      trig_parity
  have qL := ParityAtθ.of_mul_sin (hU.eval_divSinβOfCos_angularLaplacianNumerator k) nL
  fin_cases k <;>
    simp only [residualTrig, drift,
      convection,
      radialLaplacian,
      originAngularLaplacian,
      pressureGradient,
      swirlDivSinθ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hD qL ⊢ <;>
    trig_parity

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
