/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Pressure.H6.Basic

/-!
# Product and pressure costs of a coefficient jet tree

A coefficient jet of order `s` is a tree: the root is a smooth coefficient `A` with sup bound
`A.bound`, and each node of height `q+1` stores the four directional derivatives as jets of height
`q`. The H6 pressure solver attaches to such a tree a multiplier constant `productConstant` and a
pressure constant `pressureConstant c`. Here both are bounded by the explicit recursions
`productCost B` and `pressureCost c B`, which depend only on a uniform bound `B` on every node of
the tree and on the coercivity constant `c`. At each fixed order these costs are polynomials in `B`
and `c⁻¹`, which is what makes the parent-scale bounds uniform.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.CoefficientJetPressureBounds

open Finset Euler.LiftedGradientSpace Euler.SpatialSobolevInverse Euler.JetProductBounds

/-- Recursive bound for the multiplier constant: `productCost B 0 = B` and
`productCost B (q+1) = B + 8·productCost B q`. -/
@[expose] def productCost (B : ℝ) : ℕ → ℝ
  | 0 => B
  | q+1 => B+8*productCost B q

/-- Recursive bound for the pressure constant at coercivity `c`: `pressureCost c B 0 = c⁻¹` and
`pressureCost c B (q+1) = c⁻¹ + 4·p·(1 + productCost B q · p)` with `p = pressureCost c B q`. -/
@[expose] def pressureCost (c B : ℝ) : ℕ → ℝ
  | 0 => c⁻¹
  | q+1 => c⁻¹+4*(pressureCost c B q*(1+productCost B q*pressureCost c B q))

/-- `productCost B q` is nonnegative when `B` is. -/
theorem productCost_nonneg (B : ℝ) (hB : 0 ≤ B) (q : ℕ) : 0 ≤ productCost B q := by
  induction q with
  | zero => exact hB
  | succ q ih => simp only [productCost]; positivity

/-- `pressureCost c B q` is nonnegative for `c > 0` and `B ≥ 0`. -/
theorem pressureCost_nonneg (c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (q : ℕ) :
    0 ≤ pressureCost c B q := by
  induction q with
  | zero => exact inv_nonneg.mpr hc.le
  | succ q ih =>
      have hp := productCost_nonneg B hB q
      simp only [pressureCost]
      positivity

variable {P : ℝ} [Fact (0 < P)] {dirs : Fin 4 → LiftTangent}

/-- `TreeBound K B` says every node of the coefficient jet tree `K` has sup bound at most `B`. -/
def TreeBound {s : ℕ} {A : SmoothCoefficient P} (K : CoefficientJet P dirs s A) (B : ℝ) : Prop :=
  match K with
  | .zero A => (A.bound : ℝ) ≤ B
  | .succ _ lower _ => (A.bound : ℝ) ≤ B ∧ ∀ i, TreeBound (lower i) B

omit [Fact (0 < P)] in
/-- If every level bound `boundLevel P K n`, `n ≤ s`, is at most `B`, then `K` satisfies
`TreeBound K B`. -/
theorem treeBound_of_levels {s : ℕ} {A : SmoothCoefficient P} (K : CoefficientJet P dirs s A)
    (B : ℝ) (hb : ∀ n, n ≤ s → boundLevel P K n ≤ B) : TreeBound K B := by
  induction K with
  | zero A => simpa only [boundLevel,TreeBound] using hb 0 le_rfl
  | @succ s A dA lower hd ih =>
      refine ⟨?_,?_⟩
      · simpa only [boundLevel] using hb 0 (Nat.zero_le _)
      intro i
      apply ih i
      intro n hn
      have hs : boundLevel P (lower i) n ≤ ∑ j : Fin 4, boundLevel P (lower j) n :=
        single_le_sum (fun j _ ↦ boundLevel_nonneg (lower j)) (mem_univ i)
      have hh := hb (n+1) (by omega)
      rw [boundLevel] at hh
      exact hs.trans hh

omit [Fact (0 < P)] in
/-- A tree bound passes to the truncation of a jet of height `s+1` to height `s`. -/
private theorem TreeBound.truncate {s : ℕ} {A : SmoothCoefficient P}
    {K : CoefficientJet P dirs (s + 1) A} {B : ℝ} (hK : TreeBound K B) :
    TreeBound K.truncate B := by
  induction s generalizing A with
  | zero => cases K; exact hK.1
  | succ s ih =>
      cases K with
      | succ dA lower hd =>
          exact ⟨hK.1,fun i ↦ ih (hK.2 i)⟩

omit [Fact (0 < P)] in
/-- Under a tree bound `B`, the multiplier constant of a height-`s` jet is at most
`productCost B s`. -/
private theorem TreeBound.productConstant_le {s : ℕ} {A : SmoothCoefficient P}
    {K : CoefficientJet P dirs s A} {B : ℝ} (hK : TreeBound K B) :
    K.productConstant ≤ productCost B s := by
  induction s generalizing A with
  | zero => cases K; simpa only [CoefficientJet.productConstant,productCost,TreeBound] using hK
  | succ s ih =>
      cases K with
      | succ dA lower hd =>
          rw [CoefficientJet.productConstant,productCost]
          calc
            _ ≤ B+∑ _i : Fin 4, (productCost B s+productCost B s) :=
              add_le_add hK.1 (sum_le_sum (fun i _ ↦
                add_le_add (ih hK.truncate) (ih (hK.2 i))))
            _ = _ := by norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

omit [Fact (0 < P)] in
/-- Under a tree bound `B ≥ 0` and coercivity `c > 0`, the pressure constant of a height-`s` jet
is at most `pressureCost c B s`. -/
theorem TreeBound.pressureConstant_le {s : ℕ} {A : SmoothCoefficient P}
    {K : CoefficientJet P dirs s A} {B : ℝ} (hK : TreeBound K B)
    (c : ℝ) (hc : 0 < c) (hB : 0 ≤ B) : K.pressureConstant c ≤ pressureCost c B s := by
  induction s generalizing A with
  | zero => cases K; rw [CoefficientJet.pressureConstant,pressureCost]
  | succ s ih =>
      cases K with
      | succ dA lower hd =>
          rw [CoefficientJet.pressureConstant,pressureCost]
          let K₀ := (CoefficientJet.succ dA lower hd).truncate
          have hp := ih hK.truncate
          have hp0 : 0 ≤ K₀.pressureConstant c := K₀.pressureConstant_nonneg c hc
          have hP0 := pressureCost_nonneg c B hc hB s
          have hC0 := productCost_nonneg B hB s
          have ht (i : Fin 4) : K₀.pressureConstant c *
              (1 + (lower i).productConstant * K₀.pressureConstant c) ≤
              pressureCost c B s*(1+productCost B s*pressureCost c B s) := by
            have hi := (hK.2 i).productConstant_le
            have hc0 := (lower i).productConstant_nonneg
            exact mul_le_mul hp (add_le_add le_rfl (mul_le_mul hi hp hp0 hC0))
              (by positivity) hP0
          calc
            _ ≤ c⁻¹+∑ _i : Fin 4, pressureCost c B s*(1+productCost B s*pressureCost c B s) :=
              add_le_add le_rfl (sum_le_sum (fun i _ ↦ ht i))
            _ = _ := by norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end Euler.CoefficientJetPressureBounds
