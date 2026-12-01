/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.RowPairing.NodePairing
public import NavierStokes.Nonuniqueness.Exact.RowPairing.WeightedSums

/-!
# The pairing of two fields known through tables, from packed rows at the nodes of the period

## Motivation

The pairings `∫ ⟨F, H⟩` over `ℝ³` that (4.78) and (4.87) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) need are, for fields known through tables, sums over the `2N` nodes
`a π / N` of a period of weights times integrals in `θ`
(`IsTableField.integral_inner_eq_sum_integral`); the pairings over the complement of a ball
are the same sums with other weights
(`IsTableField.setIntegral_compl_ball_inner_eq_sum_integral`). A kernel has, at each node, two
triples of packed rows near the rows of the tables, and two integer ends of the weight. Which
integers enclose the pairing?

## The idea

At each node the integral in `θ` is within a radius of the form `pairForm` of the two triples
of rows over the scale `σ_x σ_y 2^r₀` (`abs_integral_sum_mul_sin_sub_pairForm_le`); the radius
depends on the node through the caps of its rows. This holds at every node whatever the
weights are, so it is stated once, for any weights and any nodes
(`exists_sum_nodeIntegral_near_pairForm`), and each exact rule in `β` puts its own weights in.
The weight of the node lies between two ends. The sum of the products is then enclosed by the
integer sums of `WeightedSums.lean`, formed from the ends and the forms
(`sum_mul_mem_of_enclosures`). Nothing else enters: the rule in `β` is exact. When a node
family stores, for each form, two integer ends in the place of the form, the sum of
`exists_nodeIntegral_near_pairForm` is enclosed by the two interval sums
(`sum_mul_mem_of_intervals`) in the same way; that step is one line and is not restated here.

## Main results

* `exists_sum_nodeIntegral_near_pairForm` (scope: all pairs of triples of tables with the
  parities in `θ` of a velocity, all nodes `b a`, `a < n`, all weights `V`, all records with a
  packed row of rounded moments, all packed rows near the rows of the tables at the nodes,
  with caps that may depend on the node): the sum over the nodes of the weight times the
  integral in `θ` is the sum of the weight times a number within the radius of the node of the
  form of the node over `D`.
* `exists_nodeIntegral_near_pairForm` (scope: as the next one, without the ends of the
  weights): the pairing over `ℝ³` is `4π κ³` times the sum over the `2N` nodes of the weight
  `quarterPeriodWeight N a` times a number within `e` of the form of the node over `D`. It is
  the first statement with the rule on the period and one pair of caps.
* `exists_integral_inner_eq_of_velocityRowsNear` (scope: all pairs of fields known through
  tables with the parities of a velocity and one scale, all `N > Mβ + Nβ`, all records with a
  packed row of rounded moments, all packed rows near the rows of the tables at the `2N` nodes,
  all ends of the weights): `∫ ⟨F, H⟩ = 4π κ³ J` for a number `J` between

  `(weightedLower / Dw + c₀ posSum - c₁ negSum) / D - e (absEndSum / Dw + 2N c₁)` and
  `(weightedUpper / Dw + c₁ posSum - c₀ negSum) / D + e (absEndSum / Dw + 2N c₁)`,

  with `D = σ_x σ_y 2^r₀`, the forms `f a = pairForm Mo T S (X a) (Y a)` and
  `e = 3 (ε_x S_y + S_x ε_y + 2 ε_x ε_y + η S_x S_y)`.

## Relations

`IsTableField.integral_inner_eq_sum_integral` (staged, `TableFieldExterior.lean`),
`abs_integral_sum_mul_sin_sub_pairForm_le` (`NodePairing.lean`), `pairForm`
(`NodePrograms.lean`), `sum_mul_mem_of_enclosures`, `sum_mul_mem_of_intervals` with their
programs (`WeightedSums.lean`), `VelocityRowsNear` (`Exact/OddPrograms/RowsNear.lean`). The
ends of the
weights `quarterPeriodWeight (2 NB) a` from a table of words are
`EigenResidual.quarterPeriodWeight_mem_enclosure`
(`ExactCert/EigenResidual/PeriodWeights.lean`), with `c₀`, `c₁` the two ends of `π / (4N)`.
The complement of a ball: `IsTableField.setIntegral_compl_ball_inner_eq_sum_integral` (staged,
`TableFieldExterior.lean`) is a sum over the same nodes with the weights
`intervalPeriodWeight N β₀ (π/2)`, and `exists_sum_nodeIntegral_near_pairForm` with these
weights gives its numbers; the consumer is `ExactCert/OddPairing/ExteriorSums.lean`.

## What stays open

The sums are over the forms of the program, or over stored ends of them, which a kernel
evaluates or tests node by node; no family of nodes is built here, and no program is shown to
give rows near the rows of a table. The pairing over the complement of a ball is not stated
for general fields here: by its hypotheses it would be a near copy of
`exists_nodeIntegral_near_pairForm`, and its proof is the rule and one line.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.RowPairing

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems.Spherical Finset MeasureTheory
open scoped RealInnerProductSpace
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀)
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.OddPrograms

variable {Mβ Mθ Nβ Nθ : ℕ}

/-- **The sum over nodes of weights times the integrals in `θ`, as a sum of numbers near the
forms of the nodes.** Let `p`, `q` be two triples of tables with the parities in `θ` about `0`
of a velocity and componentwise equal parities about `π/2`. Let the record `Mo` have a packed
row of rounded moments (grid `2^-r₀`, distance `η`), and `T ≥ Mθ`, `S ≥ Nθ`, `T + S ≤ Tm`. At
every node `b a`, `a < n`, let `X a`, `Y a` be triples of packed rows near the rows of `p`, `q`
(`VelocityRowsNear`: scales `σx`, `σy`, distances `εx`, `εy`, caps `capx a`, `capy a` of the
node, slot parities with `rx k + ry k + T + S` even, `capx a · capy a · 2^r₀ < 2^(W - 1)`).
Then for every sequence of weights `V` there are numbers `I a` with

`∑_{a < n} V a ∫₀^{π/2} (∑_k p_k q_k)(b a, θ) sin θ dθ = ∑_{a < n} V a · I a`,

each within `3 (εx Sy + Sx εy + 2 εx εy + η Sx Sy)`, `Sx = capx a / σx`, `Sy = capy a / σy`, of
`pairForm Mo T S (X a) (Y a) / (σx σy 2^r₀)`. The numbers are the integrals in `θ`; the bound
is `abs_integral_sum_mul_sin_sub_pairForm_le` at each node. The left side is the sum of the
exact rules in `β` (`IsTableField.integral_inner_eq_sum_integral` with the weights
`quarterPeriodWeight N`, `IsTableField.setIntegral_compl_ball_inner_eq_sum_integral` with the
weights `intervalPeriodWeight N β₀ (π/2)`, both at the nodes `b a = a π / N`, `n = 2N`). -/
theorem exists_sum_nodeIntegral_near_pairForm (Mo : OperatorKernel) {u : ℕ → ℤ} {r₀ : ℕ}
    {η : ℝ} (hW : 0 < Mo.W) (hm : Mo.MomentSpec u r₀ η) {p : Fin 3 → TrigPoly2 Mβ Mθ ℝ}
    {q : Fin 3 → TrigPoly2 Nβ Nθ ℝ} (hp : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (p k))
    (hq : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (q k))
    (hπ : ∀ k, ∃ e, ParityAtθ (Real.pi / 2) e (p k) ∧ ParityAtθ (Real.pi / 2) e (q k))
    {T S : ℕ} (hT : Mθ ≤ T) (hS : Nθ ≤ S) (hTS : T + S ≤ Mo.Tm) {n : ℕ} {b : ℕ → ℝ}
    {X Y : ℕ → ℕ → ℤ} {σx σy εx εy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy) {rx ry : Fin 3 → ℕ}
    {capx capy : ℕ → ℕ}
    (hX : ∀ a < n, VelocityRowsNear Mo.W T σx rx (capx a) (fun k ↦ X a k) p (b a) εx)
    (hY : ∀ a < n, VelocityRowsNear Mo.W S σy ry (capy a) (fun k ↦ Y a k) q (b a) εy)
    (hpar : ∀ k, (rx k + ry k + T + S) % 2 = 0)
    (hfit : ∀ a < n, (capx a : ℤ) * capy a * 2 ^ r₀ < 2 ^ (Mo.W - 1)) (V : ℕ → ℝ) :
    ∃ I : ℕ → ℝ,
      (∑ a : Fin n, V a * ∫ θ in (0 : ℝ)..Real.pi / 2,
          (∑ k, (p k).eval (b a) θ * (q k).eval (b a) θ) * Real.sin θ) =
        ∑ a ∈ range n, V a * I a ∧
      ∀ a < n, |I a - (pairForm Mo T S (X a) (Y a) : ℝ) / (σx * σy * 2 ^ r₀)| ≤
        3 * (εx * (capy a / σy) + capx a / σx * εy + 2 * (εx * εy) +
          η * (capx a / σx * (capy a / σy))) :=
  ⟨fun a ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
      (∑ k, (p k).eval (b a) θ * (q k).eval (b a) θ) * Real.sin θ,
    Fin.sum_univ_eq_sum_range (fun a ↦ V a * ∫ θ in (0 : ℝ)..Real.pi / 2,
      (∑ k, (p k).eval (b a) θ * (q k).eval (b a) θ) * Real.sin θ) n,
    fun a ha ↦ abs_integral_sum_mul_sin_sub_pairForm_le Mo hW hm hp hq hπ hT hS hTS (b a) hσx
      hσy (hX a ha) (hY a ha) hpar (hfit a ha)⟩

/-- **The pairing of two fields known through tables as a sum of numbers near the forms of
the nodes.** Let `F`, `H` be known through the tables `p`, `q` at one scale `κ > 0`, with the
parities in `θ` of a velocity, and `N > Mβ + Nβ`. Let the record `Mo` have a packed row of
rounded moments (grid `2^-r₀`, distance `η`), and `T ≥ Mθ`, `S ≥ Nθ`, `T + S ≤ Tm`. At every
node `a π / N`, `a < 2N`, let `X a`, `Y a` be triples of packed rows near the rows of `p`, `q`
(`VelocityRowsNear`: scales `σx`, `σy`, distances `εx`, `εy`, caps `capx`, `capy`, slot
parities with `rx k + ry k + T + S` even, `capx capy 2^r₀ < 2^(W - 1)`). Then there are
numbers `I a` with `∫ ⟨F, H⟩ = 4π κ³ ∑_{a < 2N} quarterPeriodWeight N a · I a`, each within
`3 (εx Sy + Sx εy + 2 εx εy + η Sx Sy)`, `Sx = capx / σx`, `Sy = capy / σy`, of
`pairForm Mo T S (X a) (Y a) / (σx σy 2^r₀)`: the exact rule in `β`, and at each node the
integral in `θ` against its form. -/
theorem exists_nodeIntegral_near_pairForm (Mo : OperatorKernel) {u : ℕ → ℤ}
    {r₀ : ℕ} {η : ℝ} (hW : 0 < Mo.W) (hm : Mo.MomentSpec u r₀ η) {κ : ℝ} {eπ : Fin 3 → Bool}
    {F H : ℝ^3 → ℝ^3} {p : Fin 3 → TrigPoly2 Mβ Mθ ℝ} {q : Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    (hF : IsTableField κ velocityParityθ₀ eπ F p) (hH : IsTableField κ velocityParityθ₀ eπ H q)
    (hκ : 0 < κ) {N : ℕ} (hN : Mβ + Nβ < N) {T S : ℕ} (hT : Mθ ≤ T) (hS : Nθ ≤ S)
    (hTS : T + S ≤ Mo.Tm) {X Y : ℕ → ℕ → ℤ} {σx σy εx εy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    {rx ry : Fin 3 → ℕ} {capx capy : ℕ}
    (hX : ∀ a < 2 * N,
      VelocityRowsNear Mo.W T σx rx capx (fun k ↦ X a k) p (a * Real.pi / N) εx)
    (hY : ∀ a < 2 * N,
      VelocityRowsNear Mo.W S σy ry capy (fun k ↦ Y a k) q (a * Real.pi / N) εy)
    (hpar : ∀ k, (rx k + ry k + T + S) % 2 = 0)
    (hfit : (capx : ℤ) * capy * 2 ^ r₀ < 2 ^ (Mo.W - 1)) :
    ∃ I : ℕ → ℝ, ∫ x, ⟪F x, H x⟫ =
        4 * Real.pi * κ ^ 3 * ∑ a ∈ range (2 * N), quarterPeriodWeight N a * I a ∧
      ∀ a < 2 * N, |I a - (pairForm Mo T S (X a) (Y a) : ℝ) / (σx * σy * 2 ^ r₀)| ≤
        3 * (εx * (capy / σy) + capx / σx * εy + 2 * (εx * εy) +
          η * (capx / σx * (capy / σy))) := by
  -- the nodes `a π / N` with one pair of caps, and the exact rule in `β` on the period
  obtain ⟨I, hI, hd⟩ := exists_sum_nodeIntegral_near_pairForm Mo hW hm hF.parityθ₀ hH.parityθ₀
    (fun k ↦ ⟨eπ k, hF.parityθπ k, hH.parityθπ k⟩) hT hS hTS (n := 2 * N)
    (b := fun a ↦ a * Real.pi / N) hσx hσy (capx := fun _ ↦ capx) (capy := fun _ ↦ capy) hX hY
    hpar (fun _ _ ↦ hfit) (quarterPeriodWeight N)
  exact ⟨I, (hF.integral_inner_eq_sum_integral hH hκ hN).trans
    (congrArg (fun s ↦ 4 * Real.pi * κ ^ 3 * s) hI), hd⟩

/-- **The pairing of two fields known through tables from packed rows at the nodes of the
period.** Let `F`, `H` be known through the tables `p`, `q` at one scale `κ > 0`, with the
parities in `θ` of a velocity, and `N > Mβ + Nβ`. Let the record `Mo` have a packed row of
rounded moments (grid `2^-r₀`, distance `η`), and `T ≥ Mθ`, `S ≥ Nθ`, `T + S ≤ Tm`. At every
node `a π / N`, `a < 2N`, let `X a`, `Y a` be triples of packed rows near the rows of `p`, `q`
(`VelocityRowsNear`: scales `σx`, `σy`, distances `εx`, `εy`, caps `capx`, `capy`, slot
parities with `rx k + ry k + T + S` even, `capx capy 2^r₀ < 2^(W - 1)`), and let the weight
`quarterPeriodWeight N a` lie between `wl a / Dw + c₀` and `wu a / Dw + c₁`, `Dw > 0`,
`0 ≤ c₀ ≤ c₁`. Then `∫ ⟨F, H⟩ = 4π κ³ J` for a number `J` between the two ends of
`sum_mul_mem_of_enclosures` at the forms `pairForm Mo T S (X a) (Y a)`, the scale
`σx σy 2^r₀` and the radius `3 (εx Sy + Sx εy + 2 εx εy + η Sx Sy)`, `Sx = capx / σx`,
`Sy = capy / σy`. -/
theorem exists_integral_inner_eq_of_velocityRowsNear (Mo : OperatorKernel) {u : ℕ → ℤ}
    {r₀ : ℕ} {η : ℝ} (hW : 0 < Mo.W) (hm : Mo.MomentSpec u r₀ η) {κ : ℝ} {eπ : Fin 3 → Bool}
    {F H : ℝ^3 → ℝ^3} {p : Fin 3 → TrigPoly2 Mβ Mθ ℝ} {q : Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    (hF : IsTableField κ velocityParityθ₀ eπ F p) (hH : IsTableField κ velocityParityθ₀ eπ H q)
    (hκ : 0 < κ) {N : ℕ} (hN : Mβ + Nβ < N) {T S : ℕ} (hT : Mθ ≤ T) (hS : Nθ ≤ S)
    (hTS : T + S ≤ Mo.Tm) {X Y : ℕ → ℕ → ℤ} {σx σy εx εy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    {rx ry : Fin 3 → ℕ} {capx capy : ℕ}
    (hX : ∀ a < 2 * N,
      VelocityRowsNear Mo.W T σx rx capx (fun k ↦ X a k) p (a * Real.pi / N) εx)
    (hY : ∀ a < 2 * N,
      VelocityRowsNear Mo.W S σy ry capy (fun k ↦ Y a k) q (a * Real.pi / N) εy)
    (hpar : ∀ k, (rx k + ry k + T + S) % 2 = 0)
    (hfit : (capx : ℤ) * capy * 2 ^ r₀ < 2 ^ (Mo.W - 1)) {wl wu : ℕ → ℤ} {Dw c₀ c₁ : ℝ}
    (hDw : 0 < Dw) (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (hw : ∀ a < 2 * N, wl a / Dw + c₀ ≤ quarterPeriodWeight N a ∧
      quarterPeriodWeight N a ≤ wu a / Dw + c₁) :
    ∃ J : ℝ, ∫ x, ⟪F x, H x⟫ = 4 * Real.pi * κ ^ 3 * J ∧
      ((weightedLower (2 * N) wl wu (fun a ↦ pairForm Mo T S (X a) (Y a)) : ℝ) / Dw +
            c₀ * posSum (2 * N) (fun a ↦ pairForm Mo T S (X a) (Y a)) -
            c₁ * negSum (2 * N) (fun a ↦ pairForm Mo T S (X a) (Y a))) / (σx * σy * 2 ^ r₀) -
          3 * (εx * (capy / σy) + capx / σx * εy + 2 * (εx * εy) +
            η * (capx / σx * (capy / σy))) *
            (absEndSum (2 * N) wl wu / Dw + (2 * N : ℕ) * c₁) ≤ J ∧
      J ≤ ((weightedUpper (2 * N) wl wu (fun a ↦ pairForm Mo T S (X a) (Y a)) : ℝ) / Dw +
            c₁ * posSum (2 * N) (fun a ↦ pairForm Mo T S (X a) (Y a)) -
            c₀ * negSum (2 * N) (fun a ↦ pairForm Mo T S (X a) (Y a))) / (σx * σy * 2 ^ r₀) +
          3 * (εx * (capy / σy) + capx / σx * εy + 2 * (εx * εy) +
            η * (capx / σx * (capy / σy))) *
            (absEndSum (2 * N) wl wu / Dw + (2 * N : ℕ) * c₁) := by
  obtain ⟨I, hI, hd⟩ := exists_nodeIntegral_near_pairForm Mo hW hm hF hH hκ hN hT hS hTS hσx hσy
    hX hY hpar hfit
  exact ⟨_, hI, sum_mul_mem_of_enclosures (mul_pos (mul_pos hσx hσy) (by positivity)) hDw hc₀ hc
    hd hw⟩

end NavierStokes.Nonuniqueness.Exact.RowPairing
