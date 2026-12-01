/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Constants.Propagate
import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The constants of a cell system of Alpöge and Buckmaster

## Motivation

A certificate of Alpöge and Buckmaster carries many numbers: the constants c₁, c₀ and c₂ of the
a priori estimate (7.18), the constant c_L of (7.21), the bound M and the radius ε of the set in
which the fixed point is found, the bounds δ and δ₀ of the residual (7.23), and more. The
certificate is not released, so Lean knows none of them. But the conditions of a cell system
fix a few constants, the weight w_* = 39/50 and the numbers 3/50, 1000 and 400 (1 + 2⁻¹⁸) of
(B.21) and (B.22), and these force bounds on the others. The paper states them on p. 70: data
that satisfy the conditions have c₁ ≥ 50/3, c₀ > 81.64 and c₂ > 129, hence c_L > 98.3 by (7.21),
M < 0.01695 by (7.25) and ε < 0.0075 by (7.27). This module proves these bounds, and the
theorems that link them, for every cell system and every value of the inputs, and registers
them in the web of constants (`Constants.Web`), so that a better value of one constant shows
what it changes everywhere else.

## The idea

A `CellSystem` bundles data of the seven kinds of
`Breakdown.CellLayerSystem.CellSystemCondition` with a proof of that condition. Each constant of
this module is a bound that every cell system satisfies: `ab.c1.holds v` says that every cell
system has c₁ ≥ v, so it is a lower bound (`lower`), and `ab.M.holds v` says that every cell
system has M ≤ v, an upper bound (`upper`). The inputs are the four numbers that a cell system
fixes and four bounds that its clauses give (`ab.nLambda`, `ab.nGrad`, `ab.nMu`, `ab.cMu`). Each
derivation is a theorem about all values of its inputs: for instance `cL_ge` says that lower
bounds x of c₁ and y of c₀ give the lower bound x + y of c_L. Every constant and condition is
registered `assuming` a cell system, so that the record and the site say next to each proved
value that it holds for every cell system and that Lean knows none. The derivations are read off the
conditions of a cell system: (B.22) in `coerciveL2_ge`, `coercivePin_ge` and
`IsRowInstance.rowBound_ge`, (7.21) in `coerciveTotal_ge` and `transfer_lt`, (7.24) in `size`,
(7.25) in `small_first` and (7.27) in `small_third`. `propagate_constants` then computes the
best bounds and proves each of them, and the five conditions `ab.claim.*` prove the strict
bounds that the paper states on p. 70, with the margin between the paper's rounded number and
the proved bound.

## Main results

* The proved values of the inputs: `w_le` (w_* ≤ 39/50), `keep_le` (3/50), `pin_ge` (1000),
  `tau_ge` (400 (1 + 2⁻¹⁸)), `nLambda_ge`, `nGrad_ge`, `nMu_ge` (all ≥ 0) and `cMu_le` (c_μ ≤ 1).
* The derivations, each for all values of its inputs: `c1_ge` (c₁ from Proposition B.1 and
  (B.22)), `c0_ge`, `c2_ge`, `cL_ge`, `cw_ge` (c_w of (7.15)), `M_le` (from (7.25)), `eps_le`
  (from (7.27)), `delta_le`, `delta0_le` and `ellbar_le` (from (7.24)), `cr_le` (from (7.21)).
* `c1_floor`: every cell system has c₁ ≥ 50/3, the paper's bound, as `c1_ge` at the values of
  the inputs.
* The theorems `NavierStokes.Unforced.certified.ab.*` that `propagate_constants` adds, for every
  cell system: c₀ ≥ 81.6498, c₂ ≥ 129.099, c_L ≥ 98.3164, c_w ≥ 0.300172, M ≤ 0.0169423,
  ε ≤ 0.00748152, δ ≤ 0.000448891, δ₀ ≤ 0.00748152, |ℓ̄ − ℓ(W^a)| ≤ 0.0000579516 and
  c_r ≤ 0.0101713 (the theorems state the rational bounds behind these decimals), and the five
  conditions
  `ab.claim.*`: c₀ > 81.64, c₂ > 129, c_L > 98.3, M < 0.01695 and ε < 0.0075, with margins from
  0.099 for c₂ down to 7.7·10⁻⁶ for M. The command at the end of the module checks this list.

## Relations

Uses `Constants.Propagate` and `NavierStokes.Unforced.CertCell.StatementDefs`, the definitions
that the statement file `ComparatorChallenges/NavierStokesUnforced/CellLayerTheorems.lean` states
its theorems on, with `Breakdown.CoerciveWeak.zero_mem_params`; none of the proofs of the
breakdown is imported. `NavierStokes.Unforced.breakdown_of_cellSystem` derives both breakdown
statements from the same `CellSystemCondition`. The site reads the constants from the record
that `#constants_json` writes.

## What stays open

No cell system is known in Lean: the certificate of the paper is not released. Each bound here
says what the numbers of every cell system must satisfy; as long as no cell system is exhibited,
nothing excludes that there is none, and then the bounds hold vacuously. The numbers that the
conditions do not fix (the period S_max, the number m of (7.6), the constants c₃, b_* and ω, the
bound δ_max, and c₁ itself beyond its floor) are data of the certificate and have no value here.
So (7.25) and (7.27) enter as the derivations `M_le` and `eps_le`, not as conditions with margins
of their own: a margin needs the other numbers of the certificate. (7.26) does not enter at all,
although the Lean proof uses it (`small_second` in `Cert/HeldContracts.lean`): it bounds no
registered constant. The 9-digit
outward rounding of `propagate_constants` would give c₁ ≥ 16.6666666 only, which is why
`c1_floor` proves the exact 50/3.
-/

namespace NavierStokes.Unforced

open Breakdown Breakdown.CertCell Breakdown.CellLayerSystem Breakdown.CoerciveWeak Real

/-- A cell system: data of the seven kinds of `Breakdown.CellLayerSystem.CellSystemCondition`
with a proof that they satisfy that condition. A cell system gives both breakdown statements
(`NavierStokes.Unforced.breakdown_of_cellSystem`); no cell system is known in Lean. -/
structure CellSystem where
  /-- The number of parameters α. -/
  k : ℕ
  /-- The classes of modes. -/
  C : Type
  /-- The number of pieces of the weight ε. -/
  nE : ℕ
  /-- The number of pieces of the weight μ. -/
  nM : ℕ
  /-- The cell data, with the extended certificate `D.cert`. -/
  D : CellLayerData k C nE nM
  /-- The instance data. -/
  X : Instance.InstanceData k C nE nM
  /-- The entries of the cell calculus. -/
  R : CellCalculus.CellCalculusEntry D
  /-- The tree entries. -/
  T : TreeEntry D R
  /-- The entries of the cell layer. -/
  Y : CellLayerEntries D R T
  /-- The numbers of the coercive estimate. -/
  N : CoerciveNumbers
  /-- The entries of the reduction. -/
  B : ReductionEntries k
  /-- The fifteen conditions. -/
  condition : CellSystemCondition D X R T Y N B

namespace CellSystem

variable (s : CellSystem)

/-- The origin of the parameter space is a parameter of every cell system. -/
theorem zero_mem : (0 : Fin s.k → ℝ) ∈ s.D.cert.params :=
  zero_mem_params _ s.condition.certificate.radius_nonneg

/-- The weight of every cell system is `39/50`: its weight function is that constant and equals
the weight. -/
theorem weight_eq : s.D.cert.weight = 39 / 50 := by
  have h := s.condition.shape_valueSets.weight_const 0
  rw [s.condition.cell.weightFn_eq] at h
  exact h.symm

/-- The fraction `c_μ` of the first piece of every cell system lies in `(0, 1)`. -/
theorem cMu_mem : 0 < (s.D.pieces 0).cμ ∧ (s.D.pieces 0).cμ < 1 := by
  have hw := s.condition.cell.instance_entry.weights
  rw [hw.pieces_eq 0 s.zero_mem]
  exact ⟨hw.values.cμ_pos, hw.values.cμ_lt_one⟩

/-- The loss θ = (c₁ + c₀) c_r of (7.20) is nonnegative in every cell system. -/
theorem transferLoss_nonneg : 0 ≤ s.D.cert.transferLoss :=
  mul_nonneg (add_nonneg s.condition.certificate.coerciveL2_nonneg
    s.condition.certificate.rowBound_nonneg) s.condition.certificate.gapSize_nonneg

end CellSystem

/-! ## The numbers that a cell system fixes -/

register_constant ab.w "the weight w_* of the norm (7.14), for every cell system" upper
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hvw s ↦ (hv s).trans hvw) := fun v ↦ ∀ s : CellSystem, s.D.cert.weight ≤ v
register_constant ab.keep "the fraction 3/50 of the weighted norm that the multiplier keeps in \
  (B.20), for every cell system" upper
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hvw s ↦ (hv s).trans hvw) := fun v ↦ ∀ s : CellSystem, s.D.coercivity ≤ v
register_constant ab.pin "the weight 1000 of |ℓ(v)|² in (B.21), for every cell system" lower
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hwv s ↦ hwv.trans (hv s)) := fun v ↦ ∀ s : CellSystem, v ≤ s.D.pinWeight
register_constant ab.tau "the bound 400 (1 + 2⁻¹⁸) of (3/50) τ_k, for the row weights τ_k of \
  (B.11) and (B.22), for every cell system" lower
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hwv s ↦ hwv.trans (hv s)) := fun v ↦ ∀ s : CellSystem, v ≤ s.X.rowWeightMax

constant_source ab.w "Alpöge–Buckmaster, Subsection B.1 and p. 70" printed := 39 / 50
constant_source ab.keep "Alpöge–Buckmaster, (B.20) to (B.22) and p. 70" printed := 3 / 50
constant_source ab.pin "Alpöge–Buckmaster, (B.21), (B.22) and p. 70" printed := 1000
constant_source ab.tau "Alpöge–Buckmaster, (B.22) and p. 70" printed := 400 * (1 + 1 / 2 ^ 18)

/-- Every cell system has the weight w_* = 39/50 (`CellHypothesis.weightFn_eq`). -/
@[bounds ab.w] theorem w_le : ab.w.holds (39 / 50) := fun s ↦ s.weight_eq.le

/-- Every cell system keeps the fraction 3/50 (`CellHypothesis.coercivity_eq`). -/
@[bounds ab.keep] theorem keep_le : ab.keep.holds (3 / 50) := fun s ↦
  s.condition.cell.coercivity_eq.le

/-- Every cell system has the pin weight 1000 (`CellHypothesis.pinWeight_eq`). -/
@[bounds ab.pin] theorem pin_ge : ab.pin.holds 1000 := fun s ↦ s.condition.cell.pinWeight_eq.ge

/-- Every cell system has the row bound 400 (1 + 2⁻¹⁸) (`CellHypothesis.rowWeightMax_eq`). -/
@[bounds ab.tau] theorem tau_ge : ab.tau.holds (400 * (1 + 1 / 2 ^ 18)) := fun s ↦ by
  rw [s.condition.cell.rowWeightMax_eq]
  norm_num

/-! ## The numbers of the weights of the multiplier, Proposition B.1 -/

register_constant ab.nLambda "the bound n_λ of the sum of the weights λ_p in (B.19), for every \
  cell system" lower
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hwv s ↦ hwv.trans (hv s)) := fun v ↦ ∀ s : CellSystem, v ≤ s.N.epsSup
register_constant ab.nGrad "the bound n_∇λ of the sum of the gradients of the weights λ_p in \
  (B.19), for every cell system" lower
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hwv s ↦ hwv.trans (hv s)) := fun v ↦ ∀ s : CellSystem, v ≤ s.N.epsGradSup
register_constant ab.nMu "the number n_μ of the inequality for the weights μ in (B.19), for every \
  cell system" lower
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hwv s ↦ hwv.trans (hv s)) := fun v ↦ ∀ s : CellSystem, v ≤ s.N.ratio
register_constant ab.cMu "the fraction c_μ of ‖v‖_μ² kept in (B.20), for every cell system" upper
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hvw s ↦ (hv s).trans hvw) := fun v ↦ ∀ s : CellSystem, (s.D.pieces 0).cμ ≤ v

constant_source ab.nLambda "Alpöge–Buckmaster, (B.19)"
constant_source ab.nGrad "Alpöge–Buckmaster, (B.19)"
constant_source ab.nMu "Alpöge–Buckmaster, (B.19)"
constant_source ab.cMu "Alpöge–Buckmaster, (B.20)"

/-- The weights λ_p of every cell system sum to a nonnegative bound: at the origin each weight is
the value of a nonnegative chart scalar (`IsWeightValues.eps_nonneg`). -/
@[bounds ab.nLambda] theorem nLambda_ge : ab.nLambda.holds 0 := fun s ↦ by
  have hw := s.condition.cell.instance_entry.weights
  refine le_trans (Finset.sum_nonneg fun β _ ↦ ?_)
    ((s.condition.enclosure_numbers 0 s.zero_mem).eps_sum_le 0)
  rw [hw.pieces_eq 0 s.zero_mem]
  have h := (hw.values.eps_nonneg β 0 0 le_rfl zero_le_one le_rfl zero_le_one).1
  simpa [Instance.WeightValues.pieces, Instance.WeightValues.epsPiece, Instance.ChartScalar.eval,
    CellCert.GivenFields.chartT, CellCert.GivenFields.heightRatio] using h

/-- The gradients of the weights λ_p of every cell system sum to a nonnegative bound: they are
norms. -/
@[bounds ab.nGrad] theorem nGrad_ge : ab.nGrad.holds 0 := fun s ↦
  le_trans (Finset.sum_nonneg fun _ _ ↦ by unfold PieceWeights.wtGrad; positivity)
    ((s.condition.enclosure_numbers 0 s.zero_mem).eps_grad_sum_le 0)

/-- The number n_μ of every cell system is nonnegative. -/
@[bounds ab.nMu] theorem nMu_ge : ab.nMu.holds 0 := fun s ↦
  (s.condition.enclosure_numbers 0 s.zero_mem).ratio_nonneg

/-- The fraction c_μ of every cell system is below 1. -/
@[bounds ab.cMu] theorem cMu_le : ab.cMu.holds 1 := fun s ↦ s.cMu_mem.2.le

/-! ## The constants of the a priori estimate, (7.17) to (7.21) -/

register_constant ab.c1 "the constant c₁ of the a priori estimate (7.18), for every cell system"
  lower
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hwv s ↦ hwv.trans (hv s)) :=
  fun v ↦ ∀ s : CellSystem, v ≤ s.D.cert.coerciveL2
register_constant ab.c0 "the bound c₀ of the fields e_k of the seminorm (7.17), for every cell \
  system" lower
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hwv s ↦ hwv.trans (hv s)) :=
  fun v ↦ ∀ s : CellSystem, v ≤ s.D.cert.rowBound
register_constant ab.c2 "the constant c₂ of |ℓ(v)| in the a priori estimate (7.18), for every \
  cell system" lower
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hwv s ↦ hwv.trans (hv s)) :=
  fun v ↦ ∀ s : CellSystem, v ≤ s.D.cert.coercivePin
register_constant ab.cL "the constant c_L of (7.21), for every cell system" lower
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hwv s ↦ hwv.trans (hv s)) :=
  fun v ↦ ∀ s : CellSystem, v ≤ s.D.cert.coerciveTotal
register_constant ab.cr "the distance c_r of the reference profile from the approximate profile \
  in (7.19), for every cell system" upper
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hvw s ↦ (hv s).trans hvw) :=
  fun v ↦ ∀ s : CellSystem, s.D.cert.gapSize ≤ v

constant_source ab.c1 "Alpöge–Buckmaster, p. 70, from (B.22)" printed := 50 / 3
constant_source ab.c0 "Alpöge–Buckmaster, p. 70, from (B.22)" printed := 81.64
constant_source ab.c2 "Alpöge–Buckmaster, p. 70, from (B.22)" printed := 129
constant_source ab.cL "Alpöge–Buckmaster, p. 70, from (7.21)" printed := 98.3
constant_source ab.cr "Alpöge–Buckmaster, (7.19) and (7.20)"

/-- **c₁ from the weights of the multiplier** (Proposition B.1 and the first inequality of
(B.22)). If every cell system has n_λ ≥ a, n_∇λ ≥ b, n_μ ≥ r, c_μ ≤ u, keeps at most the fraction
c and has weight at most w, with a, b ≥ 0, then every cell system has
c₁ ≥ √((1 + a + b/√w)²/c + r/u)/√c. Proof: each term of `coerciveL2_ge` is monotone, and the
cell system has c_μ, the kept fraction and the weight positive and n_μ ≥ 0. -/
@[derives ab.c1] theorem c1_ge (a b r u c w : ℝ) (ha : ab.nLambda.holds a) (hb : ab.nGrad.holds b)
    (hr : ab.nMu.holds r) (hu : ab.cMu.holds u) (hc : ab.keep.holds c) (hw : ab.w.holds w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    ab.c1.holds (√((1 + a + b / √w) ^ 2 / c + r / u) / √c) := fun s ↦ by
  have hW := s.condition.shape_valueSets.weight_pos
  have hκ := s.condition.cell.instance_entry.rows.coercivity_pos
  have hb' : b / √w ≤ s.N.epsGradSup / √s.D.cert.weight :=
    div_le_div₀ (hb0.trans (hb s)) (hb s) (Real.sqrt_pos.2 hW) (Real.sqrt_le_sqrt (hw s))
  have hA : (1 + a + b / √w) ^ 2 ≤ (1 + s.N.epsSup + s.N.epsGradSup / √s.D.cert.weight) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [ha s]) 2
  have hR : r / u ≤ s.N.ratio / (s.D.pieces 0).cμ :=
    div_le_div₀ (nMu_ge s) (hr s) s.cMu_mem.1 (hu s)
  refine le_trans (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (add_le_add
    (div_le_div₀ (sq_nonneg _) hA hκ (hc s)) hR)) (Real.sqrt_pos.2 hκ)
    (Real.sqrt_le_sqrt (hc s))) s.condition.coerciveL2_ge

/-- **c₁ ≥ 50/3**, the bound that the paper states on p. 70: `c1_ge` at the proved values of its
inputs, where the terms of the weights vanish and the bound is 1/(3/50). -/
@[bounds ab.c1] theorem c1_floor : ab.c1.holds (50 / 3) := by
  have h := c1_ge 0 0 0 1 (3 / 50) (39 / 50) nLambda_ge nGrad_ge nMu_ge cMu_le keep_le w_le
    le_rfl le_rfl
  have e : √((1 + 0 + 0 / √(39 / 50)) ^ 2 / (3 / 50) + 0 / 1) / √(3 / 50) = (50 / 3 : ℝ) := by
    rw [show (1 + 0 + 0 / √(39 / 50)) ^ 2 / (3 / 50) + 0 / 1 = (50 / 3 : ℝ) ^ 2 * (3 / 50) by
      norm_num, Real.sqrt_mul' _ (by norm_num : (0 : ℝ) ≤ 3 / 50),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50 / 3), mul_div_assoc,
      div_self (by positivity : √(3 / 50 : ℝ) ≠ 0), mul_one]
  rwa [e] at h

/-- **c₀ from the row weights** (the third inequality of (B.22)). If every cell system has row
weights up to at least t and keeps at most the fraction c, then every cell system has
c₀ ≥ √(t/c). Proof: `IsRowInstance.rowBound_ge` gives c₀² ≥ τ/c. -/
@[derives ab.c0] theorem c0_ge (t c : ℝ) (ht : ab.tau.holds t) (hc : ab.keep.holds c) :
    ab.c0.holds (√(t / c)) := fun s ↦ by
  have hr := s.condition.cell.instance_entry.rows
  have hτ : 0 ≤ s.X.rowWeightMax := by rw [s.condition.cell.rowWeightMax_eq]; positivity
  calc √(t / c) ≤ √(s.D.cert.rowBound ^ 2) := Real.sqrt_le_sqrt
        ((div_le_div₀ hτ (ht s) hr.coercivity_pos (hc s)).trans hr.rowBound_ge)
    _ = s.D.cert.rowBound := Real.sqrt_sq hr.rowBound_nonneg

/-- **c₂ from the pin weight** (the second inequality of (B.22)). If every cell system has pin
weight at least p and keeps at most the fraction c, then every cell system has c₂ ≥ √(p/c).
Proof: `coercivePin_ge`. -/
@[derives ab.c2] theorem c2_ge (p c : ℝ) (hp : ab.pin.holds p) (hc : ab.keep.holds c) :
    ab.c2.holds (√(p / c)) := fun s ↦
  (Real.sqrt_le_sqrt (div_le_div₀ (by rw [s.condition.cell.pinWeight_eq]; norm_num) (hp s)
    s.condition.cell.instance_entry.rows.coercivity_pos (hc s))).trans
    s.condition.coercivePin_ge

/-- **c_L from c₁ and c₀** (7.21). If every cell system has c₁ ≥ x and c₀ ≥ y, then every cell
system has c_L ≥ x + y. Proof: c₁ + c₀ ≤ (1 − θ) c_L ≤ c_L, since θ ≥ 0 and c_L > 0. -/
@[derives ab.cL] theorem cL_ge (x y : ℝ) (hx : ab.c1.holds x) (hy : ab.c0.holds y) :
    ab.cL.holds (x + y) := fun s ↦ by
  have hc := s.condition.certificate
  nlinarith [hx s, hy s, hc.coerciveTotal_ge, mul_nonneg s.transferLoss_nonneg
    hc.coerciveTotal_pos.le]

/-- **c_r below 1/(c₁ + c₀)** (7.20) and (7.21). If every cell system has c₁ ≥ x and c₀ ≥ y with
x + y > 0, then every cell system has c_r ≤ 1/(x + y). Proof: θ = (c₁ + c₀) c_r < 1. -/
@[derives ab.cr] theorem cr_le (x y : ℝ) (hx : ab.c1.holds x) (hy : ab.c0.holds y)
    (hxy : 0 < x + y) : ab.cr.holds (1 / (x + y)) := fun s ↦ by
  have hc := s.condition.certificate
  have hθ : (s.D.cert.coerciveL2 + s.D.cert.rowBound) * s.D.cert.gapSize < 1 := hc.transfer_lt
  rw [le_div_iff₀ hxy]
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add (hx s) (hy s)) hc.gapSize_nonneg]

/-! ## The bound M and the radius ε, (7.15) and (7.25) to (7.27) -/

register_constant ab.cw "the constant c_w = (4π √w_*)^(-1/2) of (7.15), for every cell system"
  lower
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hwv s ↦ hwv.trans (hv s)) :=
  fun v ↦ ∀ s : CellSystem, v ≤ supBoundFactor s.D.cert.weight
register_constant ab.M "the bound M of sup_θ ‖v(θ)‖ in the set of the fixed point, for every cell \
  system" upper
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hvw s ↦ (hv s).trans hvw) :=
  fun v ↦ ∀ s : CellSystem, s.D.cert.supBound ≤ v
register_constant ab.eps "the number ε of the set ‖(v, β)‖_{w,ω} ≤ 2ε in which the fixed point \
  is found, for every cell system" upper
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hvw s ↦ (hv s).trans hvw) := fun v ↦ ∀ s : CellSystem, s.D.cert.sizeBound ≤ v

constant_source ab.cw "Alpöge–Buckmaster, (7.15)"
constant_source ab.M "Alpöge–Buckmaster, p. 70, from (7.25)" printed := 0.01695
constant_source ab.eps "Alpöge–Buckmaster, p. 70, from (7.27)" printed := 0.0075

/-- **c_w from the weight** (7.15). If every cell system has weight at most w, then every cell
system has c_w ≥ 1/√(2π (2 √w)). Proof: c_w = 1/√(2π (2 √w_*)) decreases in w_* > 0. -/
@[derives ab.cw] theorem cw_ge (w : ℝ) (hw : ab.w.holds w) :
    ab.cw.holds (1 / √(2 * π * (2 * √w))) := fun s ↦ by
  have hW := s.condition.shape_valueSets.weight_pos
  exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hw s)) zero_le_two) (by positivity)))

/-- **M from c_L and c_w** (7.25). If every cell system has c_L ≥ l > 0 and c_w ≥ z > 0, then
every cell system has M ≤ 1/(2 l z). Proof: 2 c_L c_w M < 1. -/
@[derives ab.M] theorem M_le (l z : ℝ) (hl : ab.cL.holds l) (hz : ab.cw.holds z) (hl0 : 0 < l)
    (hz0 : 0 < z) : ab.M.holds (1 / (2 * l * z)) := fun s ↦ by
  have hc := s.condition.certificate
  have h : 2 * l * z ≤ 2 * s.D.cert.coerciveTotal * supBoundFactor s.D.cert.weight :=
    mul_le_mul (by linarith [hl s]) (hz s) hz0.le (by linarith [hl s])
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hc.supBound_pos.le, hc.small_first]

/-- **ε from the weight and M** (7.27). If every cell system has weight at most w and M ≤ m,
then every cell system has ε ≤ √w m/2. Proof: every term of (7.27) is nonnegative, so
4 ε²/w_* ≤ M². -/
@[derives ab.eps] theorem eps_le (w m : ℝ) (hw : ab.w.holds w) (hm : ab.M.holds m) :
    ab.eps.holds (√w * m / 2) := fun s ↦ by
  have hc := s.condition.certificate
  have hW := s.condition.shape_valueSets.weight_pos
  have hP : 0 ≤ s.D.cert.periodMax :=
    (s.condition.shape_valueSets.period_pos 0 s.zero_mem).le.trans (hc.period_le 0 s.zero_mem)
  have hF : 0 ≤ s.D.cert.formBound :=
    (add_nonneg hc.modelFormBound_nonneg hc.formShift_nonneg).trans hc.formBound_ge
  have hΔ : 0 ≤ s.D.cert.defectMax :=
    (hc.defect_nonneg 0 s.zero_mem).1.trans (hc.defect_le 0 s.zero_mem)
  have hcw : 0 ≤ supBoundFactor s.D.cert.weight := by unfold supBoundFactor; positivity
  have hb := hc.actuatorBound_nonneg
  have hω := hc.multiplierWeight_pos
  have hε := hc.sizeBound_nonneg
  have hM := hc.supBound_pos
  have hrest : 0 ≤ 4 * (2 * (s.D.cert.periodMax / s.D.cert.twist) * s.D.cert.formBound) *
      s.D.cert.sizeBound ^ 2 + 4 * (s.D.cert.periodMax / s.D.cert.twist) * s.D.cert.sizeBound *
      (s.D.cert.defectMax + 2 * supBoundFactor s.D.cert.weight * s.D.cert.sizeBound *
        s.D.cert.supBound + 2 * (s.D.cert.actuatorBound / s.D.cert.multiplierWeight) *
          s.D.cert.sizeBound) := by positivity
  have h5 : 4 * (1 / s.D.cert.weight) * s.D.cert.sizeBound ^ 2 ≤ s.D.cert.supBound ^ 2 := by
    linarith [hc.small_third]
  have e : 4 * (1 / s.D.cert.weight) * s.D.cert.sizeBound ^ 2 * s.D.cert.weight =
      4 * s.D.cert.sizeBound ^ 2 := by field_simp
  have hsq : (2 * s.D.cert.sizeBound) ^ 2 ≤ (√s.D.cert.weight * s.D.cert.supBound) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hW.le]
    linarith [mul_le_mul_of_nonneg_right h5 hW.le]
  have h2 : 2 * s.D.cert.sizeBound ≤ √s.D.cert.weight * s.D.cert.supBound :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have h1 : √s.D.cert.weight * s.D.cert.supBound ≤ √w * m :=
    mul_le_mul (Real.sqrt_le_sqrt (hw s)) (hm s) hM.le (Real.sqrt_nonneg _)
  linarith

/-! ## The residual, (7.23) and (7.24) -/

register_constant ab.delta "the bound δ(α) of the residual in (7.23), for every cell system and \
  every parameter α" upper
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hvw s q hq ↦ (hv s q hq).trans hvw) :=
  fun v ↦ ∀ s : CellSystem, ∀ q ∈ s.D.cert.params, s.D.cert.defectBound q ≤ v
register_constant ab.delta0 "the bound δ₀(α) of the seminorm of the residual in (7.23), for every \
  cell system and every parameter α" upper
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hvw s q hq ↦ (hv s q hq).trans hvw) :=
  fun v ↦ ∀ s : CellSystem, ∀ q ∈ s.D.cert.params, s.D.cert.defectRowBound q ≤ v
register_constant ab.ellbar "the gap |ℓ̄(α) − ℓ(W^a_α)| between the prescribed constraint values \
  and those of the approximate profile in (7.24), for every cell system and every parameter α" upper
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  mono (fun _ _ hv hvw s q hq ↦ (hv s q hq).trans hvw) :=
  fun v ↦ ∀ s : CellSystem, ∀ q ∈ s.D.cert.params, vecNorm (s.D.cert.targetGap q) ≤ v

constant_source ab.delta "Alpöge–Buckmaster, (7.23) and (7.24)"
constant_source ab.delta0 "Alpöge–Buckmaster, (7.23) and (7.24)"
constant_source ab.ellbar "Alpöge–Buckmaster, (7.24); ℓ̄ = 0 in Proposition B.14"

/-- The three terms of (7.24) of every cell system at every parameter are nonnegative and add up
to at most ε. -/
theorem CellSystem.size_le (s : CellSystem) {q : Fin s.k → ℝ} (hq : q ∈ s.D.cert.params) :
    0 ≤ s.D.cert.coerciveL2 * s.D.cert.defectBound q ∧ 0 ≤ s.D.cert.defectRowBound q ∧
      0 ≤ s.D.cert.coercivePin * vecNorm (s.D.cert.targetGap q) ∧
      s.D.cert.coerciveL2 * s.D.cert.defectBound q + s.D.cert.defectRowBound q +
        s.D.cert.coercivePin * vecNorm (s.D.cert.targetGap q) ≤ s.D.cert.sizeBound := by
  have hc := s.condition.certificate
  refine ⟨mul_nonneg hc.coerciveL2_nonneg (hc.defect_nonneg q hq).1, (hc.defect_nonneg q hq).2,
    mul_nonneg hc.coercivePin_nonneg (Real.sqrt_nonneg _), ?_⟩
  nlinarith [hc.size q hq, mul_nonneg s.transferLoss_nonneg hc.sizeBound_nonneg]

/-- **δ from c₁ and ε** (7.24). If every cell system has c₁ ≥ x > 0 and ε ≤ m, then every cell
system has δ(α) ≤ m/x at every parameter α. Proof: c₁ δ(α) ≤ (1 − θ) ε ≤ ε. -/
@[derives ab.delta] theorem delta_le (x m : ℝ) (hx : ab.c1.holds x) (hm : ab.eps.holds m)
    (hx0 : 0 < x) : ab.delta.holds (m / x) := fun s q hq ↦ by
  obtain ⟨-, h2, h3, h⟩ := s.size_le hq
  rw [le_div_iff₀ hx0]
  nlinarith [mul_le_mul_of_nonneg_right (hx s) (s.condition.certificate.defect_nonneg q hq).1,
    hm s]

/-- **δ₀ from ε** (7.24). If every cell system has ε ≤ m, then every cell system has δ₀(α) ≤ m
at every parameter α. -/
@[derives ab.delta0] theorem delta0_le (m : ℝ) (hm : ab.eps.holds m) : ab.delta0.holds m :=
  fun s q hq ↦ by
  obtain ⟨h1, -, h3, h⟩ := s.size_le hq
  linarith [hm s]

/-- **The gap |ℓ̄ − ℓ(W^a)| from c₂ and ε** (7.24). If every cell system has c₂ ≥ x > 0 and ε ≤ m,
then every cell system has |ℓ̄(α) − ℓ(W^a_α)| ≤ m/x at every parameter α. -/
@[derives ab.ellbar] theorem ellbar_le (x m : ℝ) (hx : ab.c2.holds x) (hm : ab.eps.holds m)
    (hx0 : 0 < x) : ab.ellbar.holds (m / x) := fun s q hq ↦ by
  obtain ⟨h1, h2, -, h⟩ := s.size_le hq
  have hn : 0 ≤ vecNorm (s.D.cert.targetGap q) := Real.sqrt_nonneg _
  rw [le_div_iff₀ hx0]
  nlinarith [mul_le_mul_of_nonneg_right (hx s) hn, hm s]

/-! ## The bounds that the paper states on p. 70 -/

register_condition ab.claim.c0 "every cell system has c₀ > 81.64, as the paper states on p. 70"
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  := ∀ s : CellSystem, 81.64 < s.D.cert.rowBound
register_condition ab.claim.c2 "every cell system has c₂ > 129, as the paper states on p. 70"
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  := ∀ s : CellSystem, 129 < s.D.cert.coercivePin
register_condition ab.claim.cL "every cell system has c_L > 98.3, as the paper states on p. 70"
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  := ∀ s : CellSystem, 98.3 < s.D.cert.coerciveTotal
register_condition ab.claim.M "every cell system has M < 0.01695, as the paper states on p. 70"
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  := ∀ s : CellSystem, s.D.cert.supBound < 0.01695
register_condition ab.claim.eps "every cell system has ε < 0.0075, as the paper states on p. 70"
  assuming "a cell system: Lean knows none, so the bound may hold vacuously"
  := ∀ s : CellSystem, s.D.cert.sizeBound < 0.0075

/-- c₀ > 81.64 for every cell system, from a lower bound y > 81.64 of c₀. -/
@[closes ab.claim.c0] theorem c0_claim (y : ℝ) (hy : ab.c0.holds y) (h : 81.64 < y) :
    ab.claim.c0.holds := fun s ↦ h.trans_le (hy s)

/-- c₂ > 129 for every cell system, from a lower bound y > 129 of c₂. -/
@[closes ab.claim.c2] theorem c2_claim (y : ℝ) (hy : ab.c2.holds y) (h : 129 < y) :
    ab.claim.c2.holds := fun s ↦ h.trans_le (hy s)

/-- c_L > 98.3 for every cell system, from a lower bound y > 98.3 of c_L. -/
@[closes ab.claim.cL] theorem cL_claim (y : ℝ) (hy : ab.cL.holds y) (h : 98.3 < y) :
    ab.claim.cL.holds := fun s ↦ h.trans_le (hy s)

/-- M < 0.01695 for every cell system, from an upper bound m < 0.01695 of M. -/
@[closes ab.claim.M] theorem M_claim (m : ℝ) (hm : ab.M.holds m) (h : m < 0.01695) :
    ab.claim.M.holds := fun s ↦ (hm s).trans_lt h

/-- ε < 0.0075 for every cell system, from an upper bound m < 0.0075 of ε. -/
@[closes ab.claim.eps] theorem eps_claim (m : ℝ) (hm : ab.eps.holds m) (h : m < 0.0075) :
    ab.claim.eps.holds := fun s ↦ (hm s).trans_lt h

/--
info: ab.c0: NavierStokes.Unforced.certified.ab.c0 : ∀ (s : CellSystem), 408249069 / 5000000 ≤ s.D.cert.rowBound
ab.c2: NavierStokes.Unforced.certified.ab.c2 : ∀ (s : CellSystem), 32274861 / 250000 ≤ s.D.cert.coercivePin
ab.cL: NavierStokes.Unforced.certified.ab.cL : ∀ (s : CellSystem), 1474747207 / 15000000 ≤ s.D.cert.coerciveTotal
ab.cr: NavierStokes.Unforced.certified.ab.cr : ∀ (s : CellSystem), s.D.cert.gapSize ≤ 25428087 / 2500000000
ab.cw: NavierStokes.Unforced.certified.ab.cw : ∀ (s : CellSystem), 60034571 / 200000000 ≤ supBoundFactor s.D.cert.weight
ab.M: NavierStokes.Unforced.certified.ab.M : ∀ (s : CellSystem), s.D.cert.supBound ≤ 169422961 / 10000000000
ab.eps: NavierStokes.Unforced.certified.ab.eps : ∀ (s : CellSystem), s.D.cert.sizeBound ≤ 748151539 / 100000000000
ab.delta: NavierStokes.Unforced.certified.ab.delta : ∀ (s : CellSystem),
  ∀ q ∈ s.D.cert.params, s.D.cert.defectBound q ≤ 112222731 / 250000000000
ab.delta0: NavierStokes.Unforced.certified.ab.delta0 : ∀ (s : CellSystem),
  ∀ q ∈ s.D.cert.params, s.D.cert.defectRowBound q ≤ 748151539 / 100000000000
ab.ellbar: NavierStokes.Unforced.certified.ab.ellbar : ∀ (s : CellSystem),
  ∀ q ∈ s.D.cert.params, vecNorm (s.D.cert.targetGap q) ≤ 115903139 / 2000000000000
ab.claim.c0: NavierStokes.Unforced.certified.ab.claim.c0 : ab.claim.c0.holds, margin 0.0098138
ab.claim.c2: NavierStokes.Unforced.certified.ab.claim.c2 : ab.claim.c2.holds, margin 0.099444
ab.claim.cL: NavierStokes.Unforced.certified.ab.claim.cL : ab.claim.cL.holds, margin 0.0164805
ab.claim.M: NavierStokes.Unforced.certified.ab.claim.M : ab.claim.M.holds, margin 7.7039e-6
ab.claim.eps: NavierStokes.Unforced.certified.ab.claim.eps : ab.claim.eps.holds, margin 1.84846e-5
-/
#guard_msgs in
propagate_constants NavierStokes.Unforced.certified

end NavierStokes.Unforced
