/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableTarget
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.TableRule

/-!
# The ball integrals of `⟪Q ψ̄_a - P_a, Q ψ̄_b - P_b⟫` from the odd table kernel

At a node of the rule with `40` panels whose flag is `1`, the value `oddTabK a b p i` of the pair
`a ≤ b` is within `oddTabNodeErr` of `8 π² ∫₀^π ⟪Q ψ̄_a - P_a, Q ψ̄_b - P_b⟫ sin θ` at the node
(`oddTab_node_sub_le`), with the frozen tables `P_a = oddTableField 22 (frozenP a)`, and the
diagonal values are at least `-oddTabRE` (`oddTabK_add_nonneg`). Hence the node hypothesis of
`Ball.integral_ball_mem` (`oddTab_hy_of`), the value of the rule against the weighted
pair sums `oddTabPairSum` (`oddTab_value_sub_le`) and the sum of the node errors by
Cauchy-Schwarz over the nodes (`oddTab_errSum_le_of`); `oddTab_hy_diag_of` is the diagonal node
hypothesis in the form of `abs_integral_ball_oddTable_sub_le`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open PDE.CoordinateSystems.Spherical NavierStokes.Nonuniqueness.Determinant
open scoped RealInnerProductSpace

/-- The value of the pair `(a, b)` of the odd table kernel at node `i` of panel `p`. -/
def oddTabK (a b p i : ℕ) : ℝ := tabPairValue 25 (oddTabOut p i) a b

/-- The rounding of the pairings of the odd table kernel. -/
def oddTabRE : ℝ := tableRoundErr 4 4 37

/-- The pointwise error of the rows `w` of the odd table kernel against the frozen tables
(`εt = 76 / 2 ^ 47`, `τ = 24`). -/
def oddTabRho : ℝ := tableRowErr qRowsError oddPsiError (76 / 2 ^ 47) 2 12 24

/-- The error of a pair value with the diagonal values `Ka`, `Kb`. -/
def oddTabNodeErr (Ka Kb : ℝ) : ℝ :=
  oddTabRE + √6 * oddTabRho * (√(Ka + oddTabRE) + √(Kb + oddTabRE)) + 6 * oddTabRho ^ 2

/-- **The odd table kernel at a node of the rule.** -/
theorem oddTab_node_cs {p : ℕ} (hp : p < 40) (i : Fin 32)
    (hflag : slot 128 (25 * (25 + 1)) (oddTabOut p i) = 1) {a b : Fin 25} (hab : a ≤ b) :
    |oddTabK a b p i - sinForm (oddTabX (gramNodeU p i) (gramNodeV 40 i)
        (oddBallT (gramNodeU p i) (gramNodeV 40 i)) a)
        (oddTabX (gramNodeU p i) (gramNodeV 40 i) (oddBallT (gramNodeU p i) (gramNodeV 40 i)) b)| ≤
      oddTabNodeErr (oddTabK a a p i) (oddTabK b b p i) ∧ 0 ≤ oddTabK a a p i + oddTabRE := by
  obtain ⟨-, hv, huv⟩ := gramNode_spec (P := 40) hp i
  have hu := (gramNodeU_bounds p hp i i.isLt).1
  have hvu := (gramNodeU_bounds p hp i i.isLt).2
  set u := gramNodeU p i with hU
  set v := gramNodeV 40 i with hV
  have hflag' : slot 128 (25 * (25 + 1)) (tableNodeOut oddGramData (gramQRows qMatLit u v)
      gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
      (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (oddBallTables u v) (2 ^ 57) (12 * 2 ^ 52)
      (2 ^ 58)) = 1 := hflag
  have h := oddTableNode_cs hv huv (tcOf := oddBallTc u v) (t := oddBallT u v)
    (εt := 76 / 2 ^ 47) (τ := 24) (Dt := 0) (oddBallTables_get u v) (zFits_oddBallTc hu hv hvu)
    (fun a i τ' _ hq ↦ oddBallTc_eq_zero_of_le u v a i τ' hq) (continuous_oddBallT u v)
    (fun a ha i θ _ ↦ abs_tableTrig_oddBallTc_sub_le hv hvu ha i θ)
    (fun a ha i θ _ ↦ abs_oddBallT_le hu hv ha i θ)
    (fun a _ i τ' q hq ↦ abs_oddBallTc_sub_reflect_le u v a i τ' hq) hflag' hab
  obtain ⟨h, hnn⟩ := h
  have hω : ((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56 = 4 := by norm_num
  have hD : (1 : ℝ) + 3 * 1 * 12 + 642 * 0 = 37 := by norm_num
  have h' : |oddTabK a b p i - sinForm (oddTabX u v (oddBallT u v) a)
      (oddTabX u v (oddBallT u v) b)| ≤
      tableRoundErr (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56) (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56)
          (1 + 3 * 1 * 12 + 642 * 0) +
        √6 * (tableRowErr qRowsError oddPsiError (76 / 2 ^ 47) 2 12 24 *
            √(oddTabK a a p i + tableRoundErr (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56)
              (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * 0)) +
          tableRowErr qRowsError oddPsiError (76 / 2 ^ 47) 2 12 24 *
            √(oddTabK b b p i + tableRoundErr (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56)
              (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * 0))) +
        6 * tableRowErr qRowsError oddPsiError (76 / 2 ^ 47) 2 12 24 *
          tableRowErr qRowsError oddPsiError (76 / 2 ^ 47) 2 12 24 := h
  have hnn' : 0 ≤ oddTabK a a p i + tableRoundErr (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56)
      (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * 0) := hnn
  rw [hω, hD] at h' hnn'
  refine ⟨?_, hnn'⟩
  unfold oddTabNodeErr oddTabRE oddTabRho
  convert h' using 1
  ring

/-- **The odd table kernel against the fields.** -/
theorem oddTab_node_sub_le {p : ℕ} (hp : p < 40) (i : Fin 32)
    (hflag : slot 128 (25 * (25 + 1)) (oddTabOut p i) = 1) {a b : Fin 25} (hab : a ≤ b) :
    |oddTabK a b p i - 8 * π ^ 2 * ∫ θ in (0 : ℝ)..π,
        ⟪publishedCompensation.cartesianOperator
            (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)
            (oddApproximateEigenfunction a (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)) -
          oddTableField 22 (frozenP a) (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0),
        publishedCompensation.cartesianOperator
            (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)
            (oddApproximateEigenfunction b (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)) -
          oddTableField 22 (frozenP b) (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)⟫ *
          sin θ| ≤
      oddTabNodeErr (oddTabK a a p i) (oddTabK b b p i) := by
  obtain ⟨-, -, huv⟩ := gramNode_spec (P := 40) hp i
  have hu := (gramNodeU_bounds p hp i i.isLt).1
  have h := (oddTab_node_cs hp i hflag hab).1
  have hX : sinForm (oddTabX (gramNodeU p i) (gramNodeV 40 i)
      (oddBallT (gramNodeU p i) (gramNodeV 40 i)) a)
      (oddTabX (gramNodeU p i) (gramNodeV 40 i) (oddBallT (gramNodeU p i) (gramNodeV 40 i)) b) =
      8 * π ^ 2 * ∫ θ in (0 : ℝ)..π,
        ⟪publishedCompensation.cartesianOperator
            (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)
            (oddApproximateEigenfunction a (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)) -
          oddTableField 22 (frozenP a) (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0),
        publishedCompensation.cartesianOperator
            (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)
            (oddApproximateEigenfunction b (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)) -
          oddTableField 22 (frozenP b) (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)⟫ *
          sin θ := by
    unfold sinForm
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
    rw [sum_mul_oddTabX_eq hu huv a b hθ]
    ring
  rw [← hX]
  exact h

/-- At a valid node with successful flag, adding the internal rounding allowance makes every odd
diagonal table value nonnegative. This justifies the square roots in the pairing error estimate. -/
theorem oddTabK_add_nonneg {p : ℕ} (hp : p < 40) (i : Fin 32)
    (hflag : slot 128 (25 * (25 + 1)) (oddTabOut p i) = 1) (a : Fin 25) :
    0 ≤ oddTabK a a p i + oddTabRE :=
  (oddTab_node_cs hp i hflag (le_refl a)).2

/-- The node values `r² K / (8 π²)` of the pair `(a, b)`. -/
def oddTabY (a b p : ℕ) (i : Fin 32) : ℝ := tabY 25 oddTabOut a b p i

/-- Their errors. -/
def oddTabE (a b p : ℕ) (i : Fin 32) : ℝ :=
  radialRule.panelNode 0 32 40 p i ^ 2 * oddTabNodeErr (oddTabK a a p i) (oddTabK b b p i) /
    (8 * π ^ 2)

/-- **The node values of `r² ∫₀^π ⟪Q ψ̄_a - P_a, Q ψ̄_b - P_b⟫ sin θ` on the rule.** -/
theorem oddTab_hy_of
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut p i) = 1)
    {a b : Fin 25} (hab : a ≤ b) : ∀ p < 40, ∀ i : Fin 32,
      |radialRule.panelNode 0 32 40 p i ^ 2 * (∫ θ in (0 : ℝ)..π,
          ⟪publishedCompensation.cartesianOperator (point (radialRule.panelNode 0 32 40 p i) θ 0)
              (oddApproximateEigenfunction a (point (radialRule.panelNode 0 32 40 p i) θ 0)) -
            oddTableField 22 (frozenP a) (point (radialRule.panelNode 0 32 40 p i) θ 0),
          publishedCompensation.cartesianOperator (point (radialRule.panelNode 0 32 40 p i) θ 0)
              (oddApproximateEigenfunction b (point (radialRule.panelNode 0 32 40 p i) θ 0)) -
            oddTableField 22 (frozenP b) (point (radialRule.panelNode 0 32 40 p i) θ 0)⟫ *
            sin θ) - oddTabY a b p i| ≤ oddTabE a b p i := by
  intro p hp i
  have h := oddTab_node_sub_le hp i (hflags p hp i i.isLt) hab
  rw [← panelNode_eq p hp i] at h
  unfold oddTabY oddTabE
  exact abs_sq_mul_sub_div_le h

/-- **The diagonal node values** in the form of `abs_integral_ball_oddTable_sub_le`:
`r² ∫₀^π ‖Q ψ̄_a - P_a‖² sin θ` within `oddTabE a a p i` of `oddTabY a a p i`. -/
theorem oddTab_hy_diag_of
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut p i) = 1) (a : Fin 25) :
    ∀ p < 40, ∀ i : Fin 32,
      |radialRule.panelNode 0 32 40 p i ^ 2 * (∫ θ in (0 : ℝ)..π,
          ‖compensatedOddEigenfunction publishedCompensation a
              (point (radialRule.panelNode 0 32 40 p i) θ 0) -
            oddTableField 22 (frozenP a) (point (radialRule.panelNode 0 32 40 p i) θ 0)‖ ^ 2 *
            sin θ) - oddTabY a a p i| ≤ oddTabE a a p i := by
  intro p hp i
  have h := oddTab_hy_of hflags (le_refl a) p hp i
  simp only [real_inner_self_eq_norm_sq] at h
  exact h

/-- Slot `k` of the weighted pair rows of the odd table kernel. -/
def oddTabPairSum (k : ℕ) : ℤ := tabPairSum oddTabOut k

/-- **The value of the rule.** -/
theorem oddTab_value_sub_le (a b : ℕ) :
    |2 * π * ballQuadratureValue radialRule 32 40 (oddTabY a b) -
      (((oddTabPairSum (2 * pairIdx 25 a b) : ℤ) : ℝ) +
        π / 2 * (oddTabPairSum (2 * pairIdx 25 a b + 1) : ℤ) / 2 ^ 8) / (4 * π * 2 ^ 168)| ≤
      1280 * 2 ^ 24 / (4 * π * 2 ^ 65) :=
  tab_value_sub_le 25 oddTabOut a b

/-- The odd table kernel's internal pairing-rounding allowance is nonnegative at residual mass cap
four and reflection defect 37. -/
theorem oddTabRE_nonneg : 0 ≤ oddTabRE := by
  unfold oddTabRE tableRoundErr
  positivity

/-- The odd transformed-field row allowance is nonnegative, including the frozen-table approximation
and its magnitude cap twenty-four. -/
theorem oddTabRho_nonneg : 0 ≤ oddTabRho := by
  unfold oddTabRho tableRowErr
  have := qRowsError_nonneg
  have := oddPsiError_nonneg
  positivity

/-- **The node errors on the rule** of the pair `a ≤ b`. -/
theorem oddTab_errSum_le_of
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut p i) = 1) (a b : Fin 25) :
    ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * oddTabE a b p i ≤
      ((oddTabRE + 6 * oddTabRho ^ 2) * (10923 + 1280 / 2 ^ 65) +
        √6 * oddTabRho * (√(10923 + 1280 / 2 ^ 65) *
          √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (oddTabY a a) +
            oddTabRE * (10923 + 1280 / 2 ^ 65)) + √(10923 + 1280 / 2 ^ 65) *
          √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (oddTabY b b) +
            oddTabRE * (10923 + 1280 / 2 ^ 65)))) / (8 * π ^ 2) := by
  have h := tab_errSum_le 25 oddTabOut a b (c := √6 * oddTabRho) (d := 6 * oddTabRho ^ 2)
    oddTabRE_nonneg (mul_nonneg (Real.sqrt_nonneg 6) oddTabRho_nonneg)
    (by have := oddTabRho_nonneg; positivity)
    (fun p hp i ↦ oddTabK_add_nonneg hp i (hflags p hp i i.isLt) a)
    (fun p hp i ↦ oddTabK_add_nonneg hp i (hflags p hp i i.isLt) b)
  have e1 : ∀ p (i : Fin 32), oddTabE a b p i = radialRule.panelNode 0 32 40 p i ^ 2 *
      (oddTabRE + √6 * oddTabRho * (√(tabPairValue 25 (oddTabOut p i) a a + oddTabRE) +
        √(tabPairValue 25 (oddTabOut p i) b b + oddTabRE)) + 6 * oddTabRho ^ 2) /
          (8 * π ^ 2) := by
    intro p i
    unfold oddTabE oddTabNodeErr oddTabK
    ring
  simp only [e1]
  refine h.trans (le_of_eq ?_)
  unfold oddTabY
  ring

end NavierStokes.Nonuniqueness.Ball
