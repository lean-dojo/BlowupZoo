/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.Reduction
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.GramRules
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.ResidualSplit
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.EnergyPairings

/-!
# The determinant route for a family of odd finite-rank fields

For a family `B : Fin m → OddCoefficients M L` of odd fields with common scale `s`, elements
of the closed span of a dilation test space, and normalizations `σ j`, the fields of the
determinant route are `φ⁰ j = σ j • velocityH1 (B j)` in the weighted energy space
(`oddField`). Their energy Gram matrix is `σ_a σ_b 4π s³ (G_∇ + c G_m)` with the node sums
`gradientNodeSum` and `massNodeSum` of the exact quadrature rules
(`inner_oddField_eq_nodeSums`), their coordinates are `σ_j ∫ g_i · φ_j` for the dual fields
`g_i` (`coordinate_oddField`), and the strong residuals `σ_j R_j`, with `R_j` the
velocity-pressure residual at a profile of the same scale, are square integrable
(`strongResidual`, `memLp_strongResidual`), as are the dual fields on the ball (`ballDual`).

`tG_le_odd` and `det_neg_odd` are the amplification and determinant hypotheses of the
finite-rank determinant criterion for these fields, from enclosures of the node sums, of the dual
integrals `∫ g_a · g_b` and `∫ g_i · φ_j`, and from finite matrix certificates.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open scoped ENNReal Sobolev SobolevSpace.WholeSpaceHilbert RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Determinant

open NavierStokes.Selfsimilar NavierStokes.Stationary FiniteRank

variable (T : DilationTestSpace 3) {c : ℝ} (hc : 0 < c) {m M L : ℕ}
  (B : Fin m → OddCoefficients M L) (hs : ∀ j, 0 < (B j).scale)
  (hmem : ∀ j, (B j).velocityH1 (hs j) ∈ T.space) (σ : Fin m → ℝ)

/-- The fields `φ⁰ j = σ j • velocityH1 (B j)` in the weighted energy space. -/
def oddField (j : Fin m) : T.weighted c :=
  T.weightedEquiv hc ⟨σ j • (B j).velocityH1 (hs j), T.space.smul_mem (σ j) (hmem j)⟩

/-- The energy Gram entries of the fields: `σ_a σ_b (∫ ∇φ_a : ∇φ_b + c ∫ φ_a · φ_b)`. -/
theorem inner_oddField (a b : Fin m) :
    ⟪oddField T hc B hs hmem σ a, oddField T hc B hs hmem σ b⟫ =
      σ a * σ b * ((∫ x, ∑ i : Fin 3, ∑ j : Fin 3,
          PDE.partialDeriv j (fun y ↦ (B a).cartesianVelocity y i) x *
            PDE.partialDeriv j (fun y ↦ (B b).cartesianVelocity y i) x) +
        c * ∫ x, ⟪(B a).cartesianVelocity x, (B b).cartesianVelocity x⟫) := by
  rw [oddField, oddField, T.inner_weightedEquiv hc]
  rw [← massForm_apply, map_smul, map_smul, smul_apply, map_smul,
    map_smul, smul_apply, (B a).gradientForm_velocityH1 (B b) (hs a) (hs b),
    massForm_apply, (B a).massPairing_velocityH1 (B b) (hs a) (hs b)]
  simp only [smul_eq_mul]
  ring

/-- The energy Gram entries as node sums of the exact rules, for a common scale. -/
theorem inner_oddField_eq_nodeSums {s : ℝ} (hss : ∀ j, (B j).scale = s) {N P : ℕ}
    (hN : 2 * M + 3 + 3 < 2 * N) (hLP : 2 * L + 1 ≤ P) (a b : Fin m) :
    ⟪oddField T hc B hs hmem σ a, oddField T hc B hs hmem σ b⟫ =
      σ a * σ b * (4 * Real.pi * s ^ 3 * ((B a).gradientNodeSum (B b) N P +
        c * (B a).massNodeSum (B b) N P)) := by
  have hP : 0 < P := by omega
  have hab : (B b).scale = (B a).scale := (hss b).trans (hss a).symm
  rw [inner_oddField, (B a).integral_gradient_cartesianVelocity_eq_nodes (B b) (hs a) hab hN
    hLP, (B a).integral_inner_cartesianVelocity_eq_nodes (B b) (hs a) hab (N := N) (P := P)
    (by omega) hP (by omega), hss a]
  rw [OddCoefficients.gradientNodeSum, OddCoefficients.massNodeSum]
  ring

/-- The coordinates of the fields: `F i (φ⁰ j) = σ j ∫ g i · φ_j`. -/
theorem coordinate_oddField (g : Fin m → ℝ^3 → ℝ^3) (hg : ∀ i, MemLp (g i) 2 volume)
    (i j : Fin m) :
    coordinate T hc g hg i (oddField T hc B hs hmem σ j) =
      σ j * ∫ x, ⟪g i x, (B j).cartesianVelocity x⟫ := by
  rw [coordinate_apply, oddField, T.weightedMass_weightedEquiv hc]
  simp only [map_smul, inner_smul_right]
  rw [inner_massField_massCLM (hg i) _ ((B j).memLp_two_cartesianVelocity (hs j))
    ((B j).representative_velocityH1 (hs j))]

/-- The strong residuals `σ j R_j` at a profile `A`. -/
def strongResidual {N K : ℕ} (A : SpectralProfile.CandidateCoefficients N K)
    (eigenvalue μ : ℝ) (j : Fin m) : ℝ^3 → ℝ^3 :=
  fun x ↦ σ j • (B j).linearizedPressureResidual A eigenvalue μ x

include hs in
/-- At positive field and candidate scales, every normalized odd-field velocity-pressure residual is
square-integrable, for arbitrary eigenvalue and pressure coefficient. -/
theorem memLp_strongResidual {N K : ℕ} (A : SpectralProfile.CandidateCoefficients N K)
    (hb : 0 < A.scale) (eigenvalue μ : ℝ) (j : Fin m) :
    MemLp (strongResidual B σ A eigenvalue μ j) 2 volume := by
  have h := (B j).memLp_two_linearizedPressureResidual A (hs j) hb eigenvalue μ
  simp only [Measure.restrict_univ] at h
  exact h.const_smul (σ j)

/-! ### Dual fields supported in a ball -/

/-- Dual fields `κ i • 1_{B(0,R)} q i`; for Hou, Wang and Yang `q i = Q ψ̄ i` and
`κ i = λ̄ i ^ (-1/2)` up to the normalization of `ψ̄ i`. -/
def ballDual (R : ℝ) (κ : Fin m → ℝ) (q : Fin m → ℝ^3 → ℝ^3) (i : Fin m) : ℝ^3 → ℝ^3 :=
  fun x ↦ κ i • (Metric.ball (0 : ℝ^3) R).indicator (q i) x

/-- A field square-integrable on the open ball extends by zero and arbitrary scalar normalization to
a globally square-integrable dual field, including empty balls. -/
theorem memLp_ballDual {R : ℝ} (κ : Fin m → ℝ) {q : Fin m → ℝ^3 → ℝ^3}
    (hq : ∀ i, MemLp (q i) 2 (volume.restrict (Metric.ball (0 : ℝ^3) R))) (i : Fin m) :
    MemLp (ballDual R κ q i) 2 volume :=
  ((memLp_indicator_iff_restrict
    (Metric.isOpen_ball (x := (0 : ℝ^3)) (ε := R)).measurableSet.nullMeasurableSet).mpr
    (hq i)).const_smul (κ i)

/-- Pairings of a ball dual field are ball integrals. -/
theorem integral_inner_ballDual_left (R : ℝ) (κ : Fin m → ℝ) (q : Fin m → ℝ^3 → ℝ^3)
    (i : Fin m) (U : ℝ^3 → ℝ^3) :
    ∫ x, ⟪ballDual R κ q i x, U x⟫ = κ i * ∫ x in Metric.ball (0 : ℝ^3) R, ⟪q i x, U x⟫ := by
  have h : (fun x ↦ ⟪ballDual R κ q i x, U x⟫) =
      fun x ↦ κ i * (Metric.ball (0 : ℝ^3) R).indicator (fun y ↦ ⟪q i y, U y⟫) x := by
    funext x
    simp only [ballDual, real_inner_smul_left]
    by_cases hx : x ∈ Metric.ball (0 : ℝ^3) R
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, inner_zero_left]
  rw [h, integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet]

/-- The Gram entries of ball dual fields are ball integrals. -/
theorem integral_inner_ballDual_ballDual (R : ℝ) (κ : Fin m → ℝ) (q : Fin m → ℝ^3 → ℝ^3)
    (i j : Fin m) :
    ∫ x, ⟪ballDual R κ q i x, ballDual R κ q j x⟫ =
      κ i * κ j * ∫ x in Metric.ball (0 : ℝ^3) R, ⟪q i x, q j x⟫ := by
  rw [integral_inner_ballDual_left]
  have h : ∫ x in Metric.ball (0 : ℝ^3) R, ⟪q i x, ballDual R κ q j x⟫ =
      ∫ x in Metric.ball (0 : ℝ^3) R, κ j * ⟪q i x, q j x⟫ :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ by
      simp only [ballDual, Set.indicator_of_mem hx, real_inner_smul_right]
  rw [h, integral_const_mul]
  ring

/-! ### The three hypotheses of the criterion -/

/-- **Amplification bound for the odd fields.** -/
theorem tG_le_odd (g : Fin m → ℝ^3 → ℝ^3) (hg : ∀ i, MemLp (g i) 2 volume) {s : ℝ}
    (hss : ∀ j, (B j).scale = s) {N P : ℕ} (hN : 2 * M + 3 + 3 < 2 * N)
    (hLP : 2 * L + 1 ≤ P) {E₀ Q₀ : Matrix (Fin m) (Fin m) ℝ} {εE εQ gE tG : ℝ}
    (hEsymm : E₀.IsSymm)
    (hE : ∀ a b, |σ a * σ b * (4 * Real.pi * s ^ 3 * ((B a).gradientNodeSum (B b) N P +
      c * (B a).massNodeSum (B b) N P)) - E₀ a b| ≤ εE)
    (hQ : ∀ a b, |(∫ x, ⟪g a x, g b x⟫) - Q₀ a b| ≤ εQ) (hgE : 0 ≤ gE)
    (hcert : ∀ v : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, (gE * (E₀ + ((m : ℝ) * εE) • 1) i j -
      ((E₀ + ((m : ℝ) * εE) • 1) * (Q₀ + ((m : ℝ) * εQ) • 1) * (E₀ + ((m : ℝ) * εE) • 1)) i j) *
        v i * v j)
    (htG : 1 + √(gE * c⁻¹) ≤ tG) (h : T.weighted c) :
    ‖h + reconstruction (oddField T hc B hs hmem σ)
      (coordinateMap (coordinate T hc g hg) h)‖ ≤ tG * ‖h‖ :=
  have hP : 0 < P := by omega
  tG_le T hc g hg _ hEsymm (fun a b ↦ by
    rw [inner_oddField_eq_nodeSums T hc B hs hmem σ hss hN hLP]
    exact hE a b) hQ hgE hcert htG h

/-- **Determinant sign for the odd fields.** -/
theorem det_neg_odd (g : Fin m → ℝ^3 → ℝ^3) (hg : ∀ i, MemLp (g i) 2 volume)
    {X₀ Lf U Pf : Fin m → Fin m → ℤ} {a b c' : ℕ} {f p ε : ℚ}
    (hcheck : CAS.Numerics.detSignCheck X₀ Lf U Pf a b c' f p ε = true)
    (hΛ : ∀ i j, |σ j * (∫ x, ⟪g i x, (B j).cartesianVelocity x⟫) +
      (if i = j then 1 else 0) - (X₀ i j : ℝ) / 2 ^ a| ≤ ε) :
    (1 + coordinateMatrix T hc g hg (oddField T hc B hs hmem σ)).det < 0 :=
  det_neg T hc g hg _ hcheck fun i j ↦ by
    rw [coordinate_oddField]
    exact hΛ i j

end NavierStokes.Nonuniqueness.Determinant
