/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperPhysicalStepBudget.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalPressureBounds
public import Euler.Torus.Induction.StageProfileFlowBounds

/-!
# The step constant `C_step = Γ_P D^b` of Subsection 5.6

## Motivation

Can the constants of all estimates of one step be collected into the one constant `C_step`?
Subsection 5.6 of the paper fixes an absolute integer `b` and, for each depth `P`, a number
`Γ_P ≥ 1`, and puts `C_step = Γ_P D^b`. Every bound of Lemmas 5.8, 5.9 and 5.10 is then written
with this one constant, under the one smallness condition (5.43), `C_step λ^(-1/12) ≤ 1`. The
paper asks that `b` be at least as large as the exponents of `D` in the estimates and that `Γ_P`
be large compared with their constants at order two. This module makes that choice: it names
an exponent `b`, lists the inequalities that `Γ_P D^b` must satisfy, and shows that a `Γ_P` with
these inequalities exists for every parent bound `D ≥ 1`.

## The idea

Each estimate of the three lemmas comes out of the working theorems with a bound of the form
`c · Dᵉ`, where `c` depends on the depth and on constants of fixed order, and `e` is a
combination of the radius exponent `a`, of the loss `r` of the hierarchy and of the exponent
`aMean` of the mean pressure. There are finitely many such bounds. Take `b` at least as large as
every `e`, and `Γ` as the sum of the `c`. Since `D ≥ 1`, `c · Dᵉ ≤ Γ · D^b` for each of them. The
same comparison shows that the smallness condition of the step implies the smallness
condition `L⁶ λ^(-1/12) ≤ 1` of Theorem 5.6 with the loss `L = Dʳ`.

## Main results

* **definition** `TorusEuler.paperPhysicalStepExponent`: the exponent
  `b = 6r + 5a + 2·aMean + 160`.
* **definition** `TorusEuler.PaperPhysicalStepBudget`: the list of inequalities that make
  `Γ · D^b` a step constant: `Γ ≥ 1`; `b` is at least the exponents of the hierarchy, of the
  graph reading and of the flow; and `Γ · D^b` dominates the constants of the sup bound for the
  oscillation, of the two parts of the residual, of the gradient at the origin and of the
  three parts of the pressure Hessian.
* **lemma** `TorusEuler.exists_paperPhysicalStepBudget`: for all exponents `a`, `r`, `aMean`, every
  depth and all nonnegative constants of the estimates there is a `Γ` such that the list holds
  for every `D ≥ 1`.
* **lemma** `TorusEuler.PaperPhysicalStepBudget.hierarchySmall`: if the list holds, `D ≥ 1`,
  `λ ≥ 1` and `Γ · D^b · λ^(-1/12) ≤ 1`, then `(Dʳ)⁶ λ^(-1/12) ≤ 1`.

## Relations

The constants that enter the list are defined with the estimates that produce them:
`TorusEuler.profileFlowJetConstant` and `TorusEuler.profileFlowJetPower`
(`Euler.Torus.Induction.StageProfileFlowBounds`) for the flow,
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.higherOscillatoryHessianPrefactor`
(`Euler.Torus.Hierarchy.PhysicalPressureBounds`) and `TorusEuler.pressureHessianMultiplier`
(`Euler.Torus.Fourier.PressureHessianMultiplier`) for the pressure.
`Euler.Torus.Paper.PhysicalLaterStep` chooses `Γ_P` with `exists_paperPhysicalStepBudget`, uses
each inequality of the list for one clause of Lemmas 5.8 to 5.10, and uses `hierarchySmall` to
apply Theorem 5.6. Neither main theorem uses this module; the induction has its own table of
costs.

## What stays open

The module is arithmetic: it contains no estimate of a field. That the quantities named in
the list are the constants of the actual estimates is seen where the list is used, in
`Euler.Torus.Paper.PhysicalLaterStep`. The number `Γ` is a sum of the input constants and is
not evaluated. The exponent `b` depends on `a`, `r` and `aMean`, which are fixed numbers there;
the paper calls `b` absolute.
-/

@[expose] public section

namespace TorusEuler

open HierarchyTwistedProfile.PhysicalApproximationData

noncomputable section

/-- The common step exponent is independent of the expansion depth and
the derivative-order constants: `b = 6r + 5a + 2·aMean + 160`, where `a` is the exponent of the
radius of the envelope, `Dʳ` the loss of the hierarchy and `aMean` the exponent of the mean
pressure estimate. It is the exponent `b` of `C_step = Γ_P D^b` in Subsection 5.6. -/
def paperPhysicalStepExponent (a r aMean : ℕ) : ℕ :=
  6 * r + 5 * a + 2 * aMean + 160

/-- The scalar inputs to the residual, pressure, center, and flow estimates.
The coframe cost for the pressure estimates is `K * D ^ 24`.

With `b = paperPhysicalStepExponent a r aMean`, the record says that `Γ · D^b` is large enough
to serve as the step constant: `Γ ≥ 1`; `b ≥ 6r`, `b ≥ max(a, 1) + 1` and `b` is at least the
exponent of the flow estimate; `Γ` dominates the constant of the flow estimate; and `Γ · D^b`
dominates the constant of the sup bound (5.47) for the oscillation, the two constants of the
residual bound in (5.48) (remainder and switching term), the constant of the error of the
gradient at the origin in (5.50), and the sum of the three constants of the pressure Hessian in
(5.49) (leading pressure, higher oscillatory pressures, mean pressure). -/
structure PaperPhysicalStepBudget (a r aMean depth : ℕ) (C : ℕ → ℝ)
    (L K Clevel Ctail Cprimary Clead Cparent D Γ : ℝ) : Prop where
  gamma_ge_one : 1 ≤ Γ
  hierarchyPower : 6 * r ≤ paperPhysicalStepExponent a r aMean
  graphPower : max a 1 + 1 ≤ paperPhysicalStepExponent a r aMean
  flowPower : max a 1 + (max a 1 + profileFlowJetPower r) + 1 ≤ paperPhysicalStepExponent a r aMean
  flowConstant : 1 + 40 * profileFlowJetConstant C depth Clevel ≤ Γ
  oscillationSup : 2 * ((Finset.Icc 1 depth).card : ℝ) * Clevel * (D ^ r) ^ 2 ≤
    Γ * D ^ paperPhysicalStepExponent a r aMean
  residualTail : 6 * ((((3 : ℝ) * 2 ^ (2 : ℕ) * (2 * L)) ^ (2 : ℕ)) *
    ((4 : ℝ) ^ (2 : ℕ) * Ctail) * D ^ ((max a 1 + 1) * 2)) ≤
    Γ * D ^ paperPhysicalStepExponent a r aMean
  residualPrimary : 6 * ((((3 : ℝ) * 2 ^ (2 : ℕ) * (2 * L)) ^ (2 : ℕ)) *
    Cprimary * D ^ ((max a 1 + 1) * 2 + (a + 27))) ≤
    Γ * D ^ paperPhysicalStepExponent a r aMean
  center : let count := ((Finset.Icc 1 depth).card : ℝ)
    48 * L * (2 * count * Clevel) * D ^ (max a 1 + 1 + 2 * r) +
      24 * L * (count * Clevel) * D ^ (a + 1 + 6 * r) ≤ Γ * D ^ paperPhysicalStepExponent a r aMean
  pressure :
    Clead * D ^ (2 * a + 74) +
      higherOscillatoryHessianPrefactor depth Clevel (D ^ r) (K * D ^ (24 : ℕ)) (D ^ a) D +
      (48 * ‖pressureHessianMultiplier‖ * (13824 * (((Finset.Icc 2 depth).card : ℝ) * Clevel)) *
        (1 + Cparent)) * D ^ (6 * r + 2 * aMean + 2) ≤ Γ * D ^ paperPhysicalStepExponent a r aMean

/-- The fixed-order constants and depth determine one step coefficient,
which works for every parent scale and frequency.

Statement: for all exponents `a`, `r`, `aMean`, every depth, every table `C ≥ 0` and all
nonnegative constants `L`, `K`, `Clevel`, `Ctail`, `Cprimary`, `Clead`, `Cparent`, there is a number
`Γ` such that `PaperPhysicalStepBudget` holds with this `Γ` for every `D ≥ 1`. This is the choice
of `Γ_P` in Subsection 5.6: it does not depend on the parent. `Γ` is the sum of the constants of
the individual estimates, and each power of `D` in them is at most `D^b` because `D ≥ 1`. -/
theorem exists_paperPhysicalStepBudget
    (a r aMean depth : ℕ) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    {L K Clevel Ctail Cprimary Clead Cparent : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hLevel : 0 ≤ Clevel)
    (hTail : 0 ≤ Ctail) (hPrimary : 0 ≤ Cprimary) (hLead : 0 ≤ Clead) (hParent : 0 ≤ Cparent) :
    ∃ Γ : ℝ, ∀ D : ℝ, 1 ≤ D → PaperPhysicalStepBudget a r aMean depth C
      L K Clevel Ctail Cprimary Clead Cparent D Γ := by
  let b := paperPhysicalStepExponent a r aMean
  let count := ((Finset.Icc 1 depth).card : ℝ)
  let count₂ := ((Finset.Icc 2 depth).card : ℝ)
  let F := 1 + 40 * profileFlowJetConstant C depth Clevel
  let A := 2 * count * Clevel
  let Ct := 6 * (((3 : ℝ) * 2 ^ (2 : ℕ) * (2 * L)) ^ (2 : ℕ)) * ((4 : ℝ) ^ (2 : ℕ) * Ctail)
  let Cp := 6 * (((3 : ℝ) * 2 ^ (2 : ℕ) * (2 * L)) ^ (2 : ℕ)) * Cprimary
  let Cc := 48 * L * A + 24 * L * (count * Clevel)
  let Ch := 12 * count₂ * Clevel * K ^ 2 * (8 + 32 * (K + 1))
  let Cm := 48 * ‖pressureHessianMultiplier‖ * (13824 * (count₂ * Clevel)) * (1 + Cparent)
  let P := Clead + Ch + Cm
  let Γ := F + A + Ct + Cp + Cc + P
  have hF : 1 ≤ F := le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_profileFlowJetConstant C hC depth hLevel)))
  have hCount : 0 ≤ count := Nat.cast_nonneg _
  have hCount₂ : 0 ≤ count₂ := Nat.cast_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hCt : 0 ≤ Ct := by dsimp [Ct]; positivity
  have hCp : 0 ≤ Cp := by dsimp [Cp]; positivity
  have hCc : 0 ≤ Cc := by dsimp only [Cc]; positivity
  have hCh : 0 ≤ Ch := by dsimp only [Ch]; positivity
  have hCm : 0 ≤ Cm := by dsimp only [Cm]; positivity
  have hP : 0 ≤ P := add_nonneg (add_nonneg hLead hCh) hCm
  have hFΓ : F ≤ Γ := by dsimp only [Γ]; linarith
  have hAΓ : A ≤ Γ := by dsimp only [Γ]; linarith
  have hCtΓ : Ct ≤ Γ := by dsimp only [Γ]; linarith
  have hCpΓ : Cp ≤ Γ := by dsimp only [Γ]; linarith
  have hCcΓ : Cc ≤ Γ := by dsimp only [Γ]; linarith
  have hPΓ : P ≤ Γ := by dsimp only [Γ]; linarith
  refine ⟨Γ, fun D hD => ?_⟩
  have hD₀ := zero_le_one.trans hD
  have widen {c : ℝ} (hc : 0 ≤ c) {e : ℕ} (he : e ≤ b) :
      c * D ^ e ≤ c * D ^ b :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD he) hc
  have toStep {c : ℝ} (hc : 0 ≤ c) (hcΓ : c ≤ Γ) {e : ℕ} (he : e ≤ b) :
      c * D ^ e ≤ Γ * D ^ b :=
    (widen hc he).trans (mul_le_mul_of_nonneg_right hcΓ (pow_nonneg hD₀ b))
  have ha : max a 1 ≤ a + 1 := max_le (Nat.le_succ _) (Nat.succ_le_succ (Nat.zero_le _))
  have ha₂₄ : max 24 a ≤ a + 24 := max_le (by omega) (by omega)
  refine ⟨hF.trans hFΓ, by unfold paperPhysicalStepExponent; omega,
    by unfold paperPhysicalStepExponent; omega,
    by unfold profileFlowJetPower paperPhysicalStepExponent; omega, hFΓ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul]
    exact toStep hA hAΓ (by dsimp only [b, paperPhysicalStepExponent]; omega)
  · calc
      _ = Ct * D ^ ((max a 1 + 1) * 2) := by dsimp only [Ct]; ring
      _ ≤ _ := toStep hCt hCtΓ (by dsimp only [b, paperPhysicalStepExponent]; omega)
  · calc
      _ = Cp * D ^ ((max a 1 + 1) * 2 + (a + 27)) := by dsimp only [Cp]; ring
      _ ≤ _ := toStep hCp hCpΓ (by dsimp only [b, paperPhysicalStepExponent]; omega)
  · change 48 * L * A * D ^ (max a 1 + 1 + 2 * r) +
      24 * L * (count * Clevel) * D ^ (a + 1 + 6 * r) ≤ Γ * D ^ b
    refine (add_le_add (widen (by positivity) ?_) (widen (by positivity) ?_)).trans ?_
    · dsimp only [b, paperPhysicalStepExponent]; omega
    · dsimp only [b, paperPhysicalStepExponent]; omega
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hCcΓ (pow_nonneg hD₀ b)
  · have hHigher := higherPressure_prefactor_le_parentPower (P := depth) (a := a) (b := r) (c := 1)
      (D := D) (L := 1) hD (mul_nonneg hK (pow_nonneg hD₀ _)) hD₀
      (pow_nonneg hD₀ a) (pow_nonneg hD₀ r) hLevel le_rfl (by rw [pow_one]) le_rfl
      (by rw [one_mul]) le_rfl
    have hHigher' :
        higherOscillatoryHessianPrefactor depth Clevel (D ^ r) (K * D ^ (24 : ℕ)) (D ^ a) D ≤
          Ch * D ^ (max a 1 + 48 + (max 24 a + r)) := by
      simpa only [higherOscillatoryHessianPrefactor, Ch, count₂, mul_one] using hHigher
    have hPress :
        Clead * D ^ (2 * a + 74) +
          higherOscillatoryHessianPrefactor depth Clevel (D ^ r) (K * D ^ (24 : ℕ)) (D ^ a) D +
          Cm * D ^ (6 * r + 2 * aMean + 2) ≤ P * D ^ b := by
      rw [show P = Clead + Ch + Cm from rfl, add_mul, add_mul]
      exact add_le_add (add_le_add
        (widen hLead (by dsimp only [b, paperPhysicalStepExponent]; omega))
        (hHigher'.trans (widen hCh (by dsimp only [b, paperPhysicalStepExponent]; omega))))
        (widen hCm (by dsimp only [b, paperPhysicalStepExponent]; omega))
    exact hPress.trans (mul_le_mul_of_nonneg_right hPΓ (pow_nonneg hD₀ b))

/-- The small-step assumption also supplies the smallness condition for
the hierarchy recurrence with parent loss `D ^ r`.

Statement: if the budget holds, `D ≥ 1`, `freq ≥ 1` and `Γ · D^b · freq^(-1/12) ≤ 1`, which is
(5.43), then `(Dʳ)⁶ freq^(-1/12) ≤ 1`, the hypothesis of Theorem 5.6 with `L = Dʳ`. The paper
notes this after (5.43). It holds because `6r ≤ b` and `Γ ≥ 1`. -/
theorem PaperPhysicalStepBudget.hierarchySmall
    {a r aMean depth : ℕ} {C : ℕ → ℝ}
    {L K Clevel Ctail Cprimary Clead Cparent D Γ freq : ℝ}
    (h : PaperPhysicalStepBudget a r aMean depth C L K Clevel Ctail Cprimary Clead Cparent D Γ)
    (hD : 1 ≤ D) (hf : 1 ≤ freq)
    (hs : Γ * D ^ paperPhysicalStepExponent a r aMean * freq ^ (-1 / 12 : ℝ) ≤ 1) :
    (D ^ r) ^ (6 : ℕ) * freq ^ (-1 / 12 : ℝ) ≤ 1 := by
  rw [← pow_mul, Nat.mul_comm r]
  have hpow := pow_le_pow_right₀ hD h.hierarchyPower
  have hΓ : D ^ paperPhysicalStepExponent a r aMean ≤ Γ * D ^ paperPhysicalStepExponent a r aMean :=
    le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hD) _) h.gamma_ge_one
  exact (mul_le_mul_of_nonneg_right (hpow.trans hΓ) (Real.rpow_nonneg (zero_le_one.trans hf) _)).trans hs

end

end TorusEuler
