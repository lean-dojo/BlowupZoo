/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableTarget
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.TableRule

/-!
# The ball integrals of `‖Q ψ̄_j - P_j‖²` from the even table kernel

At a node of the rule with `40` panels whose flag is `1` and whose tables pass `evenTabAbsOk`,
the diagonal value `evenTabK j p i` of the field `j` is within `evenTabNodeErr` of
`8 π² ∫₀^π ‖Q ψ̄_j - P_j‖² sin θ` at the node, and it is at least `-evenTabRE`
(`evenTab_node_sub_le`). Hence the node values `evenTabY j p i` of
`r² ∫₀^π ‖Q ψ̄_j - P_j‖² sin θ` with the errors `evenTabE j p i` (`evenTab_hy_of`, the node
hypothesis of `Ball.integral_ball_mem`), the value of the rule against the weighted
pair sums `evenTabPairSum` (`evenTab_value_sub_le`) and the sum of the node errors by
Cauchy-Schwarz over the nodes (`evenTab_errSum_le_of`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open PDE.CoordinateSystems.Spherical NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

/-- The diagonal value of the field `j` of the even table kernel at node `i` of panel `p`. -/
def evenTabK (j p i : ℕ) : ℝ := tabPairValue 19 (evenTabOut p i) j j

/-- The rounding of the pairings of the even table kernel (`ω = 4`, rows `w` within `37` units of
their reflections). -/
def evenTabRE : ℝ := tableRoundErr 4 4 37

/-- The pointwise error of the rows `w` of the even table kernel against the intermediate
tables (`εt = 150 / 2 ^ 47`, `τ = 16`). -/
def evenTabRho : ℝ := tableRowErr qRowsError evenPsiError (150 / 2 ^ 47) 2 12 16

/-- The error of a diagonal value `K` of the even table kernel. -/
def evenTabNodeErr (K : ℝ) : ℝ :=
  evenTabRE + 2 * √6 * evenTabRho * √(K + evenTabRE) + 6 * evenTabRho ^ 2

/-- **The even table kernel at a node of the rule.** If the flag of node `i` of panel `p` is
`1` and the tables there pass `evenTabAbsOk`, the diagonal value of the field `j` is within
`evenTabNodeErr` of `8 π² ∫₀^π ‖Q ψ̄_j - P_j‖² sin θ` at `r = 32 u / v`. -/
theorem evenTab_node_sub_le {p : ℕ} (hp : p < 40) (i : Fin 32)
    (hflag : slot 128 (19 * (19 + 1)) (evenTabOut p i) = 1) (habs : evenTabAbsOk p i = true)
    (j : Fin 19) :
    |evenTabK j p i - 8 * π ^ 2 * ∫ θ in (0 : ℝ)..π,
        ‖publishedCompensation.cartesianOperator
            (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)
            (evenApproximateEigenfunction j (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)) -
          intermediateField j (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)‖ ^ 2 * sin θ| ≤
      evenTabNodeErr (evenTabK j p i) ∧ 0 ≤ evenTabK j p i + evenTabRE := by
  unfold evenTabAbsOk at habs
  obtain ⟨-, hv, huv⟩ := gramNode_spec (P := 40) hp i
  obtain ⟨hu, h15⟩ := gramNodeU_bounds p hp i i.isLt
  have huv' : gramNodeV 40 i ≤ 2 ^ 20 * gramNodeU p i :=
    h15.trans (Nat.mul_le_mul_right _ (by norm_num))
  set u := gramNodeU p i with hU
  set v := gramNodeV 40 i with hV
  have hτ : ∀ a < 19, ∀ k, ∀ θ ∈ Set.Icc 0 π, |evenTableExact u v a k θ| ≤ 16 := by
    intro a ha k θ _
    have h1 := abs_evenTableExact_le hv huv' ha k θ
    have h2 := natAll_eq_true.mp habs a ha
    simp only [Bool.and_eq_true, Nat.ble_eq] at h2
    have h3 : evenTableAbs u v a k ≤ 2 ^ 51 := by
      fin_cases k
      · exact h2.1.1
      · exact h2.1.2
      · exact h2.2
    have h4 : (evenTableAbs u v a k : ℝ) ≤ 2 ^ 51 := by exact_mod_cast h3
    calc _ ≤ (evenTableAbs u v a k : ℝ) / 2 ^ 47 := h1
      _ ≤ 2 ^ 51 / 2 ^ 47 := div_le_div_of_nonneg_right h4 (by positivity)
      _ = 16 := by norm_num
  have hflag' : slot 128 (19 * (19 + 1)) (tableNodeOut evenGramData (gramQRows qMatLit u v)
      gramMomentZ (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
      (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) (evenTableRows u v) (2 ^ 57) (12 * 2 ^ 52)
      (2 ^ 58)) = 1 := hflag
  have h := evenTableNode_cs hv huv (tcOf := evenTableCoef u v) (t := evenTableExact u v)
    (εt := 150 / 2 ^ 47) (τ := 16) (Dt := 0) (evenTableRows_get) (zFits_evenTableCoef hv huv')
    (fun a i τ' _ hq ↦ evenTableCoef_eq_zero_of_le u v a i τ' hq) (continuous_evenTableExact u v)
    (fun a ha i θ _ ↦ abs_tableTrig_evenTableCoef_sub_le hv huv' ha i θ) hτ
    (fun a ha i τ' q hq ↦ abs_evenTableCoef_sub_reflect_le ha i τ' hq) hflag' (le_refl j)
  obtain ⟨h, hnn⟩ := h
  have h' : |evenTabK j p i - sinForm (evenTabX u v (evenTableExact u v) j)
      (evenTabX u v (evenTableExact u v) j)| ≤
      tableRoundErr (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56) (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56)
          (1 + 3 * 1 * 12 + 642 * 0) +
        √6 * (tableRowErr qRowsError evenPsiError (150 / 2 ^ 47) 2 12 16 *
            √(evenTabK j p i + tableRoundErr (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56)
              (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * 0)) +
          tableRowErr qRowsError evenPsiError (150 / 2 ^ 47) 2 12 16 *
            √(evenTabK j p i + tableRoundErr (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56)
              (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * 0))) +
        6 * tableRowErr qRowsError evenPsiError (150 / 2 ^ 47) 2 12 16 *
          tableRowErr qRowsError evenPsiError (150 / 2 ^ 47) 2 12 16 := h
  have hω : ((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56 = 4 := by norm_num
  have hD : (1 : ℝ) + 3 * 1 * 12 + 642 * 0 = 37 := by norm_num
  rw [hω, hD] at h'
  have hX : sinForm (evenTabX u v (evenTableExact u v) j) (evenTabX u v (evenTableExact u v) j) =
      8 * π ^ 2 * ∫ θ in (0 : ℝ)..π,
        ‖publishedCompensation.cartesianOperator (point (32 * u / v) θ 0)
            (evenApproximateEigenfunction j (point (32 * u / v) θ 0)) -
          intermediateField j (point (32 * u / v) θ 0)‖ ^ 2 * sin θ := by
    unfold sinForm
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
    rw [sum_sq_evenTabX_eq hu huv j hθ]
    ring
  have hnn' : 0 ≤ evenTabK j p i + tableRoundErr (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56)
      (((2 ^ 58 : ℕ) : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * 0) := hnn
  rw [hω, hD] at hnn'
  refine ⟨?_, hnn'⟩
  unfold evenTabNodeErr evenTabRE evenTabRho
  rw [← hX]
  convert h' using 1
  ring

/-- The node values `r² K / (8 π²)` of the field `j` for the rule with `40` panels. -/
def evenTabY (j p : ℕ) (i : Fin 32) : ℝ := tabY 19 evenTabOut j j p i

/-- Their errors `r² evenTabNodeErr K / (8 π²)`. -/
def evenTabE (j p : ℕ) (i : Fin 32) : ℝ :=
  radialRule.panelNode 0 32 40 p i ^ 2 * evenTabNodeErr (evenTabK j p i) / (8 * π ^ 2)

/-- **The node values of `r² ∫₀^π ‖Q ψ̄_j - P_j‖² sin θ` on the rule.** If every node passes its
flag and its table bound, at every node of the rule with `40` panels the function
`r² ∫₀^π ‖Q ψ̄_j - P_j‖² (r, θ) sin θ dθ` is within `evenTabE j p i` of `evenTabY j p i`. -/
theorem evenTab_hy_of
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, evenTabAbsOk p i = true) (j : Fin 19) :
    ∀ p < 40, ∀ i : Fin 32,
      |radialRule.panelNode 0 32 40 p i ^ 2 * (∫ θ in (0 : ℝ)..π,
          ‖publishedCompensation.cartesianOperator (point (radialRule.panelNode 0 32 40 p i) θ 0)
              (evenApproximateEigenfunction j (point (radialRule.panelNode 0 32 40 p i) θ 0)) -
            intermediateField j (point (radialRule.panelNode 0 32 40 p i) θ 0)‖ ^ 2 * sin θ) -
        evenTabY j p i| ≤ evenTabE j p i := by
  intro p hp i
  have h := (evenTab_node_sub_le hp i (hflags p hp i i.isLt) (habs p hp i i.isLt) j).1
  rw [← panelNode_eq p hp i] at h
  unfold evenTabY evenTabE
  exact abs_sq_mul_sub_div_le h

/-- Slot `k` of the weighted pair rows of the even table kernel: `∑ₚ ∑ᵢ cₚᵢ Pairₖ(p, i)`. -/
def evenTabPairSum (k : ℕ) : ℤ := tabPairSum evenTabOut k

/-- **The value of the rule.** `2π` times the rule value of the node values of the field `j` is
within `1280 · 2 ^ 24 / (4 π 2 ^ 65)` of `(R + (π / 2) P / 2 ^ 8) / (4 π 2 ^ 168)` for the
weighted pair sums `R`, `P` of its diagonal slots. -/
theorem evenTab_value_sub_le (j : ℕ) :
    |2 * π * ballQuadratureValue radialRule 32 40 (evenTabY j) -
      (((evenTabPairSum (2 * pairIdx 19 j j) : ℤ) : ℝ) +
        π / 2 * (evenTabPairSum (2 * pairIdx 19 j j + 1) : ℤ) / 2 ^ 8) / (4 * π * 2 ^ 168)| ≤
      1280 * 2 ^ 24 / (4 * π * 2 ^ 65) :=
  tab_value_sub_le 19 evenTabOut j j

/-- The even table kernel's internal pairing-rounding allowance is nonnegative at residual mass cap
four and reflection defect 37. -/
theorem evenTabRE_nonneg : 0 ≤ evenTabRE := by
  unfold evenTabRE tableRoundErr
  positivity

/-- The even transformed-field row allowance is nonnegative, including the intermediate-table
approximation and its magnitude cap sixteen. -/
theorem evenTabRho_nonneg : 0 ≤ evenTabRho := by
  unfold evenTabRho tableRowErr
  have := qRowsError_nonneg
  have := evenPsiError_nonneg
  positivity

/-- **The node errors on the rule.** The weighted sum of the node errors of the field `j` is at
most `((rE + 6 ρ²) S + 2 √6 ρ √S √(8 π² V + rE S)) / (8 π²)`, with `S = 10923 + 1280 / 2 ^ 65`
at least the sum of the weights and `V` the value of the rule (Cauchy-Schwarz over the nodes). -/
theorem evenTab_errSum_le_of
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, evenTabAbsOk p i = true) (j : Fin 19) :
    ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * evenTabE j p i ≤
      ((evenTabRE + 6 * evenTabRho ^ 2) * (10923 + 1280 / 2 ^ 65) +
        2 * √6 * evenTabRho * √(10923 + 1280 / 2 ^ 65) *
          √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (evenTabY j) +
            evenTabRE * (10923 + 1280 / 2 ^ 65))) / (8 * π ^ 2) := by
  have hπ := pi_pos
  have h := tab_errSum_le 19 evenTabOut j j (c := √6 * evenTabRho) (d := 6 * evenTabRho ^ 2)
    evenTabRE_nonneg (mul_nonneg (Real.sqrt_nonneg 6) evenTabRho_nonneg)
    (by have := evenTabRho_nonneg; positivity)
    (fun p hp i ↦ (evenTab_node_sub_le hp i (hflags p hp i i.isLt) (habs p hp i i.isLt) j).2)
    (fun p hp i ↦ (evenTab_node_sub_le hp i (hflags p hp i i.isLt) (habs p hp i i.isLt) j).2)
  have e1 : ∀ p (i : Fin 32), evenTabE j p i = radialRule.panelNode 0 32 40 p i ^ 2 *
      (evenTabRE + √6 * evenTabRho * (√(tabPairValue 19 (evenTabOut p i) j j + evenTabRE) +
        √(tabPairValue 19 (evenTabOut p i) j j + evenTabRE)) + 6 * evenTabRho ^ 2) /
          (8 * π ^ 2) := by
    intro p i
    unfold evenTabE evenTabNodeErr evenTabK
    ring
  simp only [e1]
  refine h.trans (le_of_eq ?_)
  unfold evenTabY
  ring

end NavierStokes.Nonuniqueness.Ball
