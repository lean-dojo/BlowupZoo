/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ExactRows
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowProgram
public import NavierStokes.Nonuniqueness.Exact.RowPairing.NodePrograms
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2RowParity
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.TableFieldExterior

/-!
# The pairing of two velocity tables at one `β`, from packed rows near their rows in `θ`

## Motivation

The bounds (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) need pairings
`∫ ⟨F, H⟩` of fields known through tables. The rule in `β`
(`IsTableField.integral_inner_eq_sum_integral`) leaves, at each node `β`, the integral over
`[0, π/2]` of `(∑_k p_k q_k)(β, θ) sin θ`. A kernel program does not have the tables at `β`. It
has, for each component, one packed integer row near the row in `θ` of the table
(`VelocityRowsNear`). Which integer of the two triples of packed rows is this integral, and
how far off?

## The idea

A table with the parity in `θ` of a velocity component is one series of its row: a cosine
series for the radial component, a sine series for the other two. The sum of the three products
is a cosine polynomial of even frequencies, so the sine rule on `P + 1` nodes integrates it
exactly, and the integral is a sum of three node sums of products of two series.

The integer rows have no symmetry, so each has a second, wrong series (a cosine row also has a
sine series). The exact row has none, so the wrong series of an integer row is at most its
distance `ε` from the exact row, in the sum of absolute values. With the parities of the
occupied slots the sine rule turns the node sum of the two right series less the node sum of
the two wrong ones into the double sum of the entries against the moments `1 / (1 - u²)`
(`momentGram`). So a node sum of the exact series differs from `± momentGram` of the integer
rows by at most `ε_x S_y + S_x ε_y + 2 ε_x ε_y`, with the sizes `S` of the integer rows.

The double sum is what a kernel computes: one slot of the product of the two packed rows and a
packed row of rounded moments (`OperatorKernel.rowForm`). `pairForm` (`NodePrograms.lean`) is
the cosine slot less the two sine slots.

## Main results

* `abs_nodeMean_sub_le` (scope: all functions, all `P > 0`): two node sums of products of
  functions that are uniformly close.
* `nodeMean_laurentEval_sub`, `abs_laurentEval_not_le_of_shape` (scope: all rows): the sine
  rule on two rows with parities for either kind of series, and the wrong series of a row near
  a row with the shape of the right one.
* `abs_nodeMean_laurentEval_sub_momentGram_le` (scope: all rows, both kinds of series, all
  windows `T + S ≤ 2P`): the node sum of two exact series against `± momentGram` of rows near
  them.
* `laurentShape_velocityLaurentRow`, `eval_eq_laurentEval_velocityLaurentRow` (scope: all
  triples of tables; the second with the parities in `θ` of a velocity): the row of a component
  has the shape of its series, and the table is the series of its row.
* `abs_integral_sum_mul_sin_sub_momentGram_le` (scope: all pairs of triples of tables with
  the parities of a velocity, all `β`, all rows with parities): the integral in `θ` of the
  three products against `sin θ` is within `3 (ε_x S_y + S_x ε_y + 2 ε_x ε_y)` of the signed
  sum of the three `momentGram`.
* `abs_integral_sum_mul_sin_sub_pairForm_le` (scope: all records with a packed row of rounded
  moments, all pairs of triples of tables with the parities of a velocity, all `β`, all
  packed rows near their rows): the integral is within
  `3 (ε_x S_y + S_x ε_y + 2 ε_x ε_y + η S_x S_y)` of `pairForm / (σ_x σ_y 2^r₀)`, with
  `S_x = cap_x / σ_x`, `S_y = cap_y / σ_y`.

## Relations

`VelocityRowsNear`, `velocityLaurentRow` (`Exact/OddPrograms/RowsNear.lean`) and
`CAS.Numerics.PackedRowNear` (staged for SymLean) are the hypotheses on the rows.
`TrigPoly2.integral_sum_mul_mul_sin_eq_rule` (staged, `TableFieldExterior.lean`) is the sine
rule for the tables; `TrigPoly2.ParityAtθ.eval_eq_laurentCos`, `eval_eq_laurentSin`
(staged, `TrigPoly2RowParity.lean`) the series of a row. `nodeMean`, `momentGram`,
`nodeMean_cos_sub_sin`, `abs_nodeMean_le`, `abs_laurentSin_le_of_symm`,
`abs_laurentCos_le_of_anti`, `scaledRow`, `OperatorKernel.abs_rowForm_sub_momentGram_le`,
`abs_sub_div_le_of_abs_sub_mul_le` (`Exact/InverseResidual/OperatorRowProgram.lean`),
`OperatorKernel.MomentSpec`, `rowForm` (`OperatorFormSound.lean`, `OperatorRowPrograms.lean`),
`abs_laurentEval_sub_le_sum` (`OperatorRowPolar.lean`), `abs_laurentEval_le`
(`RowPerturbation.lean`) are those of the even family of (4.77), which pairs a field with
itself (`velNodeForm_le`, `abs_mixNodeForm_sub_le`); this module pairs two fields. `LaurentShape`
is level 8's (`Profile/FiniteRank/Odd/EnergyRows.lean`). The sum over the nodes in `β` is in
`PeriodPairing.lean`. `abs_nodeMean_sub_le`, `nodeMean_laurentEval_sub` and
`abs_nodeMean_laurentEval_sub_momentGram_le` are general and are candidates for PDEAtlas, with
`nodeMean` and `momentGram`.

## What stays open

No program is shown here to give rows near the rows of a table; that is the soundness of the
row program of `Exact/OddPrograms/`. The bound uses the caps of the rows as their sizes.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.RowPairing

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset CAS.Analysis
open CAS.Numerics (zPack PackedRowNear)
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀ LaurentShape)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Determinant (thetaNode)
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.OddPrograms

/-! ### Node sums of the sine rule: two pairs of functions, and series of either kind -/

/-- **Two node sums of products of functions that are close.** If `f`, `f'` are within `δf` and
`g`, `g'` within `δg` at every `θ`, with `|f'| ≤ Sf` and `|g| ≤ Sg`, the node sums of `f g` and
of `f' g'` over the sine rule differ by at most `δf Sg + Sf δg`: the weights are positive and
add up to `1`. -/
theorem abs_nodeMean_sub_le {P : ℕ} (hP : 0 < P) {f g f' g' : ℝ → ℝ} {δf δg Sf Sg : ℝ}
    (hf : ∀ θ, |f θ - f' θ| ≤ δf) (hg : ∀ θ, |g θ - g' θ| ≤ δg) (hf' : ∀ θ, |f' θ| ≤ Sf)
    (hSg : ∀ θ, |g θ| ≤ Sg) :
    |nodeMean P f g - nodeMean P f' g'| ≤ δf * Sg + Sf * δg := by
  have e : nodeMean P f g - nodeMean P f' g' =
      nodeMean P (fun θ ↦ f θ - f' θ) g + nodeMean P f' (fun θ ↦ g θ - g' θ) := by
    unfold nodeMean
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun n _ ↦ by ring
  rw [e]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_nodeMean_le hP hf hSg) (abs_nodeMean_le hP hf' hg))

/-- **The sine rule on two rows with parities, for either kind of series.** For rows with
entries at the slots of the parities `r`, `s` on the windows `T`, `S`, `r + s + T + S` even and
`T + S ≤ 2P`: the node sum of the two series of the kind `c` less the node sum of the two
series of the other kind is `momentGram`, with the sign `+` for cosine series and `-` for sine
series. -/
theorem nodeMean_laurentEval_sub (c : Bool) {P T S r s : ℕ} (hP : 0 < P)
    (hTS : T + S ≤ 2 * P) {φ ψ : ℕ → ℝ} (hφ : HasLaurentParity r φ)
    (hψ : HasLaurentParity s ψ) (hpar : (r + s + T + S) % 2 = 0) :
    nodeMean P (laurentEval c T φ) (laurentEval c S ψ) -
        nodeMean P (laurentEval (!c) T φ) (laurentEval (!c) S ψ) =
      cond c 1 (-1) * momentGram T S φ ψ := by
  have e := nodeMean_cos_sub_sin hP hTS hφ hψ hpar
  cases c
  · change nodeMean P (laurentSin T φ) (laurentSin S ψ) -
      nodeMean P (laurentCos T φ) (laurentCos S ψ) = -1 * momentGram T S φ ψ
    linarith
  · change nodeMean P (laurentCos T φ) (laurentCos S ψ) -
      nodeMean P (laurentSin T φ) (laurentSin S ψ) = 1 * momentGram T S φ ψ
    linarith

/-- **The wrong series of a row near a row with a shape.** If `φ` has the shape of a series of
the kind `c` (symmetric for cosine, antisymmetric for sine), the series of the other kind of any
row `ψ` is at most the `ℓ¹` distance of `ψ` from `φ`, at every `θ`: `φ` has no such series. -/
theorem abs_laurentEval_not_le_of_shape (c : Bool) {T : ℕ} {φ ψ : ℕ → ℝ}
    (h : LaurentShape c T φ) (θ : ℝ) :
    |laurentEval (!c) T ψ θ| ≤ ∑ i ∈ range (2 * T + 1), |ψ i - φ i| := by
  cases c
  · exact abs_laurentCos_le_of_anti h θ
  · exact abs_laurentSin_le_of_symm h θ

/-- **The node sum of two exact series against the moment form of rows near them.** Let `x`,
`y` have the shape of series of the kind `c` on the windows `T`, `S`, `T + S ≤ 2P`. Let `x'`,
`y'` have entries at slots of the parities `r`, `s`, `r + s + T + S` even, lie within `εx`, `εy`
of `x`, `y` in the `ℓ¹` distance, and have sizes at most `Sx`, `Sy`. Then the node sum of the
two series of `x`, `y` differs from `± momentGram T S x' y'` (`+` for cosine series) by at most
`εx Sy + Sx εy + 2 εx εy`. No symmetry of `x'`, `y'` is used. -/
theorem abs_nodeMean_laurentEval_sub_momentGram_le (c : Bool) {P T S r s : ℕ} (hP : 0 < P)
    (hTS : T + S ≤ 2 * P) {x y x' y' : ℕ → ℝ} (hx : LaurentShape c T x)
    (hy : LaurentShape c S y) (hx' : HasLaurentParity r x') (hy' : HasLaurentParity s y')
    (hpar : (r + s + T + S) % 2 = 0) {εx εy Sx Sy : ℝ}
    (hεx : ∑ i ∈ range (2 * T + 1), |x' i - x i| ≤ εx)
    (hεy : ∑ j ∈ range (2 * S + 1), |y' j - y j| ≤ εy)
    (hSx : ∑ i ∈ range (2 * T + 1), |x' i| ≤ Sx) (hSy : ∑ j ∈ range (2 * S + 1), |y' j| ≤ Sy) :
    |nodeMean P (laurentEval c T x) (laurentEval c S y) -
        cond c 1 (-1) * momentGram T S x' y'| ≤ εx * Sy + Sx * εy + 2 * (εx * εy) := by
  have hxx : ∑ i ∈ range (2 * T + 1), |x i - x' i| ≤ εx :=
    (sum_congr rfl fun i _ ↦ abs_sub_comm _ _).le.trans hεx
  have hyy : ∑ j ∈ range (2 * S + 1), |y j - y' j| ≤ εy :=
    (sum_congr rfl fun j _ ↦ abs_sub_comm _ _).le.trans hεy
  -- the size of the exact row `y` from the size of `y'` and the distance
  have hy1 : ∑ j ∈ range (2 * S + 1), |y j| ≤ Sy + εy := by
    refine (sum_le_sum fun j _ ↦ ?_).trans
      ((sum_add_distrib).le.trans (add_le_add hSy hεy))
    have h := abs_sub_abs_le_abs_sub (y j) (y' j)
    rw [abs_sub_comm] at h
    linarith
  -- the right series of the exact rows against those of the near rows
  have hd := abs_nodeMean_sub_le hP (f := laurentEval c T x) (g := laurentEval c S y)
    (f' := laurentEval c T x') (g' := laurentEval c S y')
    (fun θ ↦ (abs_laurentEval_sub_le_sum c T x x' θ).trans hxx)
    (fun θ ↦ (abs_laurentEval_sub_le_sum c S y y' θ).trans hyy)
    (fun θ ↦ (abs_laurentEval_le c T x' θ).trans hSx)
    (fun θ ↦ (abs_laurentEval_le c S y θ).trans hy1)
  -- the wrong series of the near rows are of second order
  have hw := abs_nodeMean_le hP
    (fun θ ↦ (abs_laurentEval_not_le_of_shape c hx (ψ := x') θ).trans hεx)
    (fun θ ↦ (abs_laurentEval_not_le_of_shape c hy (ψ := y') θ).trans hεy)
  rw [← nodeMean_laurentEval_sub c hP hTS hx' hy' hpar]
  obtain ⟨l1, u1⟩ := abs_le.mp hd
  obtain ⟨l2, u2⟩ := abs_le.mp hw
  have e := mul_add εx Sy εy
  rw [abs_le]
  constructor <;> linarith

/-! ### The rows of three tables with the parities of a velocity -/

variable {Mβ Mθ Nβ Nθ : ℕ}

/-- The row of the component `k` of three tables has the shape of its series: symmetric for
the radial component, antisymmetric for the other two (all tables, angles and windows). -/
theorem laurentShape_velocityLaurentRow (p : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (β : ℝ) (T : ℕ)
    (k : Fin 3) : LaurentShape (decide (k = 0)) T (velocityLaurentRow p β T k) := by
  unfold velocityLaurentRow
  by_cases hk : k = 0
  · rw [decide_eq_true hk, ite_eq_left hk]
    exact isLaurentSymm_cosLaurentRowθ (p k) (trigModes β) T
  · rw [decide_eq_false hk, ite_eq_right hk]
    exact isLaurentAnti_sinLaurentRowθ (p k) (trigModes β) T

/-- **A table with the parity in `θ` of a velocity component is the series of its row**: for
three tables with the parities in `θ` about `0` of a velocity and a window `T ≥ Mθ`, the value
of the table `k` at `(β, θ)` is the cosine series (`k = 0`) or the sine series (`k = 1, 2`) of
`velocityLaurentRow p β T k`. -/
theorem eval_eq_laurentEval_velocityLaurentRow {p : Fin 3 → TrigPoly2 Mβ Mθ ℝ}
    (hp : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (p k)) {T : ℕ} (hT : Mθ ≤ T) (β θ : ℝ)
    (k : Fin 3) :
    (p k).eval β θ = laurentEval (decide (k = 0)) T (velocityLaurentRow p β T k) θ := by
  have hpk := hp k
  rw [velocityParityθ₀_eq_decide] at hpk
  unfold velocityLaurentRow
  by_cases hk : k = 0
  · rw [decide_eq_true hk] at hpk ⊢
    rw [ite_eq_left hk]
    exact hpk.eval_eq_laurentCos hT β θ
  · rw [decide_eq_false hk] at hpk ⊢
    rw [ite_eq_right hk]
    exact hpk.eval_eq_laurentSin hT β θ

/-- **The integral in `θ` of the pairing of two velocity tables against the moment forms of
rows near their rows.** Let `p`, `q` be two triples of tables with the parities in `θ` about
`0` of a velocity and componentwise equal parities about `π/2`, and `T ≥ Mθ`, `S ≥ Nθ`. Let the
rows `x' k`, `y' k` have entries at slots of the parities `rx k`, `ry k`, with
`rx k + ry k + T + S` even, lie within `εx`, `εy` of the rows of `p k`, `q k` at `β` in the
`ℓ¹` distance, and have sizes at most `Sx`, `Sy`. Then the integral over `[0, π/2]` of
`(∑_k p_k q_k)(β, θ) sin θ` is within `3 (εx Sy + Sx εy + 2 εx εy)` of
`momentGram (x' 0) (y' 0) - momentGram (x' 1) (y' 1) - momentGram (x' 2) (y' 2)`. -/
theorem abs_integral_sum_mul_sin_sub_momentGram_le {p : Fin 3 → TrigPoly2 Mβ Mθ ℝ}
    {q : Fin 3 → TrigPoly2 Nβ Nθ ℝ} (hp : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (p k))
    (hq : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (q k))
    (hπ : ∀ k, ∃ e, ParityAtθ (Real.pi / 2) e (p k) ∧ ParityAtθ (Real.pi / 2) e (q k))
    {T S : ℕ} (hT : Mθ ≤ T) (hS : Nθ ≤ S) (β : ℝ) {x' y' : Fin 3 → ℕ → ℝ}
    {rx ry : Fin 3 → ℕ} (hx : ∀ k, HasLaurentParity (rx k) (x' k))
    (hy : ∀ k, HasLaurentParity (ry k) (y' k)) (hpar : ∀ k, (rx k + ry k + T + S) % 2 = 0)
    {εx εy Sx Sy : ℝ}
    (hεx : ∀ k, ∑ i ∈ range (2 * T + 1), |x' k i - velocityLaurentRow p β T k i| ≤ εx)
    (hεy : ∀ k, ∑ j ∈ range (2 * S + 1), |y' k j - velocityLaurentRow q β S k j| ≤ εy)
    (hSx : ∀ k, ∑ i ∈ range (2 * T + 1), |x' k i| ≤ Sx)
    (hSy : ∀ k, ∑ j ∈ range (2 * S + 1), |y' k j| ≤ Sy) :
    |(∫ θ in (0 : ℝ)..Real.pi / 2, (∑ k, (p k).eval β θ * (q k).eval β θ) * Real.sin θ) -
        (momentGram T S (x' 0) (y' 0) - momentGram T S (x' 1) (y' 1) -
          momentGram T S (x' 2) (y' 2))| ≤
      3 * (εx * Sy + Sx * εy + 2 * (εx * εy)) := by
  have hP : 0 < T + S + 1 := by omega
  -- the sine rule on `T + S + 2` nodes, as a sum of three node sums of two series
  have hrule : (∫ θ in (0 : ℝ)..Real.pi / 2,
        (∑ k, (p k).eval β θ * (q k).eval β θ) * Real.sin θ) =
      ∑ k : Fin 3, nodeMean (T + S + 1)
        (laurentEval (decide (k = 0)) T (velocityLaurentRow p β T k))
        (laurentEval (decide (k = 0)) S (velocityLaurentRow q β S k)) := by
    rw [TrigPoly2.integral_sum_mul_mul_sin_eq_rule univ p q hP (by omega)
      (fun k _ ↦ ⟨_, hp k, hq k⟩) (fun k _ ↦ hπ k) β]
    unfold nodeMean
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [eval_eq_laurentEval_velocityLaurentRow hp hT, eval_eq_laurentEval_velocityLaurentRow hq hS]
    rfl
  -- each node sum against the moment form of its component, with the sign of its series
  have hk : ∀ k : Fin 3,
      |nodeMean (T + S + 1) (laurentEval (decide (k = 0)) T (velocityLaurentRow p β T k))
            (laurentEval (decide (k = 0)) S (velocityLaurentRow q β S k)) -
          cond (decide (k = 0)) 1 (-1) * momentGram T S (x' k) (y' k)| ≤
        εx * Sy + Sx * εy + 2 * (εx * εy) := fun k ↦
    abs_nodeMean_laurentEval_sub_momentGram_le (decide (k = 0)) hP (by omega)
      (laurentShape_velocityLaurentRow p β T k) (laurentShape_velocityLaurentRow q β S k)
      (hx k) (hy k) (hpar k) (hεx k) (hεy k) (hSx k) (hSy k)
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  rw [show cond (decide ((0 : Fin 3) = 0)) (1 : ℝ) (-1) = 1 from rfl, one_mul] at h0
  rw [show cond (decide ((1 : Fin 3) = 0)) (1 : ℝ) (-1) = -1 from rfl, neg_one_mul,
    sub_neg_eq_add] at h1
  rw [show cond (decide ((2 : Fin 3) = 0)) (1 : ℝ) (-1) = -1 from rfl, neg_one_mul,
    sub_neg_eq_add] at h2
  rw [hrule, Fin.sum_univ_three]
  obtain ⟨l0, u0⟩ := abs_le.mp h0
  obtain ⟨l1, u1⟩ := abs_le.mp h1
  obtain ⟨l2, u2⟩ := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith

/-! ### The kernel form of two triples of packed rows -/

/-- **The integral in `θ` of the pairing of two velocity tables from two triples of packed
rows.** Let the record `Mo` have a packed row of rounded moments (`MomentSpec`, grid `2^-r₀`,
distance `η`), let `p`, `q` be two triples of tables with the parities in `θ` about `0` of a
velocity and componentwise equal parities about `π/2`, and `T ≥ Mθ`, `S ≥ Nθ`, `T + S ≤ Tm`.
Let `X`, `Y` be triples of packed rows of the width of the record near the rows of `p`, `q` at
`β` (`VelocityRowsNear`: scales `σx`, `σy`, distances `εx`, `εy`, caps `capx`, `capy`, slot
parities `rx`, `ry` with `rx k + ry k + T + S` even), with `capx capy 2^r₀ < 2^(W - 1)`. Then

`|∫₀^{π/2} (∑_k p_k q_k)(β, θ) sin θ dθ - pairForm Mo T S X Y / (σx σy 2^r₀)| ≤
  3 (εx Sy + Sx εy + 2 εx εy + η Sx Sy)`, with `Sx = capx / σx`, `Sy = capy / σy`.

The integer is closed and a kernel can evaluate it. -/
theorem abs_integral_sum_mul_sin_sub_pairForm_le (Mo : OperatorKernel) {u : ℕ → ℤ} {r₀ : ℕ}
    {η : ℝ} (hW : 0 < Mo.W) (hm : Mo.MomentSpec u r₀ η) {p : Fin 3 → TrigPoly2 Mβ Mθ ℝ}
    {q : Fin 3 → TrigPoly2 Nβ Nθ ℝ} (hp : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (p k))
    (hq : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (q k))
    (hπ : ∀ k, ∃ e, ParityAtθ (Real.pi / 2) e (p k) ∧ ParityAtθ (Real.pi / 2) e (q k))
    {T S : ℕ} (hT : Mθ ≤ T) (hS : Nθ ≤ S) (hTS : T + S ≤ Mo.Tm) (β : ℝ) {X Y : ℕ → ℤ}
    {σx σy εx εy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy) {rx ry : Fin 3 → ℕ} {capx capy : ℕ}
    (hX : VelocityRowsNear Mo.W T σx rx capx (fun k ↦ X k) p β εx)
    (hY : VelocityRowsNear Mo.W S σy ry capy (fun k ↦ Y k) q β εy)
    (hpar : ∀ k, (rx k + ry k + T + S) % 2 = 0)
    (hfit : (capx : ℤ) * capy * 2 ^ r₀ < 2 ^ (Mo.W - 1)) :
    |(∫ θ in (0 : ℝ)..Real.pi / 2, (∑ k, (p k).eval β θ * (q k).eval β θ) * Real.sin θ) -
        (pairForm Mo T S X Y : ℝ) / (σx * σy * 2 ^ r₀)| ≤
      3 * (εx * (capy / σy) + capx / σx * εy + 2 * (εx * εy) +
        η * (capx / σx * (capy / σy))) := by
  choose c hXc hrc hcapc hεc using hX
  choose d hYd hrd hcapd hεd using hY
  have hXc' : ∀ k : Fin 3, X k = zPack Mo.W (2 * T + 1) (c k) := hXc
  have hYd' : ∀ k : Fin 3, Y k = zPack Mo.W (2 * S + 1) (d k) := hYd
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hm.near Mo.Tm (by omega) (by omega))
  -- the real rows of the integer rows: their parities, distances and sizes
  have hpc : ∀ k, HasLaurentParity (rx k) fun i ↦ (c k i : ℝ) := fun k i hi ↦
    hrc k i fun h0 ↦ hi (by simp only [h0, Int.cast_zero])
  have hpd : ∀ k, HasLaurentParity (ry k) fun j ↦ (d k j : ℝ) := fun k j hj ↦
    hrd k j fun h0 ↦ hj (by simp only [h0, Int.cast_zero])
  have hrow : ∀ (σ : ℝ) (e : ℕ → ℤ) (i : ℕ), scaledRow σ 0 e i = (e i : ℝ) / σ := fun σ e i ↦ by
    unfold scaledRow
    rw [pow_zero, mul_one]
  have hsize : ∀ {σ : ℝ} (_ : 0 < σ) (n : ℕ) (e : ℕ → ℤ) (cap : ℕ),
      ∑ i ∈ range n, |e i| ≤ (cap : ℤ) → ∑ i ∈ range n, |scaledRow σ 0 e i| ≤ cap / σ := by
    intro σ hσ n e cap h
    have h1 : (∑ i ∈ range n, |(e i : ℝ)|) ≤ cap := by exact_mod_cast h
    calc ∑ i ∈ range n, |scaledRow σ 0 e i| = (∑ i ∈ range n, |(e i : ℝ)|) / σ := by
          rw [sum_div]
          exact sum_congr rfl fun i _ ↦ by rw [hrow, abs_div, abs_of_pos hσ]
      _ ≤ cap / σ := div_le_div_of_nonneg_right h1 hσ.le
  have hreal := abs_integral_sum_mul_sin_sub_momentGram_le hp hq hπ hT hS β
    (x' := fun k ↦ scaledRow σx 0 (c k)) (y' := fun k ↦ scaledRow σy 0 (d k))
    (fun k ↦ hasLaurentParity_scaledRow (hpc k) σx 0)
    (fun k ↦ hasLaurentParity_scaledRow (hpd k) σy 0) hpar
    (fun k ↦ (sum_congr rfl fun i _ ↦ by rw [hrow]).le.trans (hεc k))
    (fun k ↦ (sum_congr rfl fun j _ ↦ by rw [hrow]).le.trans (hεd k))
    (fun k ↦ hsize hσx _ _ _ (hcapc k)) (fun k ↦ hsize hσy _ _ _ (hcapd k))
  -- one form of the program against the moment form of its real rows
  have hform : ∀ k : Fin 3,
      |momentGram T S (scaledRow σx 0 (c k)) (scaledRow σy 0 (d k)) -
          (Mo.rowForm T S (X k) (Y k) : ℝ) / (σx * σy * 2 ^ r₀)| ≤
        η * (capx / σx * (capy / σy)) := by
    intro k
    have h := Mo.abs_rowForm_sub_momentGram_le (g := 0) hσx.ne' hσy.ne' hW hTS hm (hpc k)
      (hpd k) (hpar k) (hcapc k) (hcapd k) hfit
    rw [← hXc' k, ← hYd' k, mul_zero, zero_add, pow_zero, div_one, div_one] at h
    have h2 := abs_sub_div_le_of_abs_sub_mul_le (mul_pos hσx hσy) h
    have e1 : (Mo.rowForm T S (X k) (Y k) : ℝ) / 2 ^ r₀ / (σx * σy) =
        (Mo.rowForm T S (X k) (Y k) : ℝ) / (σx * σy * 2 ^ r₀) := by
      rw [div_div, mul_comm (2 ^ r₀ : ℝ)]
    have e2 : η * (((capx : ℤ) : ℝ) * ((capy : ℤ) : ℝ)) / (σx * σy) =
        η * (capx / σx * (capy / σy)) := by
      have hx0 := hσx.ne'
      have hy0 := hσy.ne'
      push_cast
      field_simp
    rwa [e1, e2] at h2
  have h0 : |momentGram T S (scaledRow σx 0 (c 0)) (scaledRow σy 0 (d 0)) -
      (Mo.rowForm T S (X 0) (Y 0) : ℝ) / (σx * σy * 2 ^ r₀)| ≤
        η * (capx / σx * (capy / σy)) := hform 0
  have h1 : |momentGram T S (scaledRow σx 0 (c 1)) (scaledRow σy 0 (d 1)) -
      (Mo.rowForm T S (X 1) (Y 1) : ℝ) / (σx * σy * 2 ^ r₀)| ≤
        η * (capx / σx * (capy / σy)) := hform 1
  have h2 : |momentGram T S (scaledRow σx 0 (c 2)) (scaledRow σy 0 (d 2)) -
      (Mo.rowForm T S (X 2) (Y 2) : ℝ) / (σx * σy * 2 ^ r₀)| ≤
        η * (capx / σx * (capy / σy)) := hform 2
  have hcast : (pairForm Mo T S X Y : ℝ) / (σx * σy * 2 ^ r₀) =
      (Mo.rowForm T S (X 0) (Y 0) : ℝ) / (σx * σy * 2 ^ r₀) -
        (Mo.rowForm T S (X 1) (Y 1) : ℝ) / (σx * σy * 2 ^ r₀) -
        (Mo.rowForm T S (X 2) (Y 2) : ℝ) / (σx * σy * 2 ^ r₀) := by
    have e : pairForm Mo T S X Y = Mo.rowForm T S (X 0) (Y 0) - Mo.rowForm T S (X 1) (Y 1) -
        Mo.rowForm T S (X 2) (Y 2) := rfl
    rw [e]
    push_cast
    ring
  rw [hcast]
  obtain ⟨l, r⟩ := abs_le.mp hreal
  obtain ⟨l0, r0⟩ := abs_le.mp h0
  obtain ⟨l1, r1⟩ := abs_le.mp h1
  obtain ⟨l2, r2⟩ := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith

end NavierStokes.Nonuniqueness.Exact.RowPairing
