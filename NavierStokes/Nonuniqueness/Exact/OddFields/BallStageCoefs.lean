/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallStagePrograms
public import NavierStokes.Nonuniqueness.Exact.OddFields.StageCoefs
public import NavierStokes.Nonuniqueness.Determinant.OddBallVelTablesSpec
import Upstream.SymLean.Numerics.NatSqrtQuotient
import PDE.Analysis.Scalar.ElementaryBounds

/-!
# The numbers of the first stage of a stored odd field at a node of the ball rule

## Motivation

The first stage of a stored odd field at the radius `r = 32 u / v`
(`Exact/OddFields/BallStagePrograms.lean`) multiplies the data row of the term `k` by the
natural number `ballCoef u v M c k`, for the cross matrix `X` behind `Θ_s^v ≤ 33.6` of Hou, Wang
and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 43-44 and p. 46; pp. 40 and 46 for `Θ_s^v`).
How far is this number, minus its offset and over `2^62`, from `cos β` times the number of the
term at the compactified radius `β = arctan (r / 22)`, and how large is it?

## The idea

All numbers come from two kinds of node modes on the grid `2^-62` with the offset `2^82`.

* `cos β cos((2m+1)β)`: level 8's `velBallMode`, within 6 units (`abs_velBallMode_sub_le`).
* `cos β sin(2jβ)`: the rotation sine `j`, within `4j` units of `2^70 sin(2jβ)`
  (`velBallModes_sin_approx`, a case of `abs_slot_rotationRowsStrict_sub_le`), times the
  weight `⌊2^64 cos β⌋`, within 2 units of `2^64 cos β` (`abs_ballCosWeight_sub_le`). The error
  of the product over `2^72` is at most `4 · 302 / 2^8 + 1/2` units, and the division loses one
  more: 7 units in all (`abs_ballSinMode_sub_le`).

The number of a term of the radial component or the swirl is a node mode over `2^10`: its
distance from the mode is at most `7/2^10 + 1` units of `2^-62` (`abs_ballModeCoef_sub_le`).
The number of a term of the polar component is a combination of three node modes with the
weights `6`, `b`, `c` of four times the divergence of a radial mode, over `2^11`: its distance
is at most `7 (6 + b + c) / 2^11 + 1` units (`abs_ballDivCoef_sub_le`), and
`6 + b + c ≤ 4M + 10`. Both are below `ballStageWeight M = (4M+10)/2^8 + 8`. The natural
subtractions of the program are exact because the node modes are near their offsets. A number
is at most `(4M+10) 2^51` plus a few units away from its offset, so it fits a slot of 64 bits
for `M ≤ 300`, and the packed row `ballCoefs` returns it (`ballCoef_eq`).

## Main results

* `Eigenpair.ballMode`, `Eigenpair.ballStageWeight` (definitions; all `M`, all `β`): what the
  term `k` stands for, and the bound of the distance in units of `2^-62`.
* `abs_slot_rotationRowsStrict_sub_le` (scope: all nodes `0 < u`, `0 < v`, all numbers `n` of
  entries with `20 n ≤ 2^70`, all `m < n`): both rotation rows of a ball node.
  `velBallModes_sin_approx` (all `m < 303`) is the sine row of level 8's `velBallModes`, and
  two `example`s give level 8's `velBallModes_approx` and `oddBallModes_approx`.
* `abs_ballCosWeight_sub_le`, `abs_ballSinMode_sub_le` (all nodes, all `j ≤ 302`): the weight
  and the node mode of a sine.
* `abs_ballModeCoef_sub_le`, `abs_ballDivCoef_sub_le` (all node modes within 7 units, all
  natural weights with `6 + b + c ≤ 4M + 10`, `M ≤ 300`): a number from its node modes.
* `abs_ballCoefOf_sub_le`, `natAbs_ballCoefOf_sub_le`, `ballCoefOf_lt` (all `M ≤ 300`, all
  nodes, all components `c : ℕ`, all terms `k < stageCount M c`): the number of a term before
  it is packed.
* `ballCoef_eq` (the same scope): the packed row returns the number.
* `abs_ballCoef_sub_le`, `natAbs_ballCoef_sub_le` (all `M ≤ 300`, all nodes, all components,
  all terms): the two statements that `BallStageSound.lean` uses.
* `abs_ballMode_le` (all `M`, `β`, components, terms): `|ballMode| ≤ (4M+10)/2^11`.
* `ballMode_eq_cos_mul_stageMode` (all `N`, `M`, `a`, `c`, `k`): at a node of the mass rule the
  number of a ball node is `cos β` times `stageMode` with `last = false`.

## Relations

Uses level 8's `velBallModes`, `velBallMode`, `abs_velBallMode_sub_le`
(`Determinant/OddBallVelTables.lean`, `OddBallVelTablesSpec.lean`), `ballBeta`,
`cos_sq_ballBeta`, `oddBallCos_approx`, `oddBallSin_approx`
(`Determinant/OddBallRowsSpec.lean`), SymLean's `rotationIterate_approx`,
`slot_rotationRows_snd`, `rotationRowsStrict_eq` (`CAS/Numerics/RotationIteration.lean`) and
`slot_packed_eq` (`CAS/Numerics/PackedSlots.lean`), and this folder's `abs_natDiv_sub_le`,
`abs_scaledQuotient_sub_le`, `stageCount_eq` (`StageSlots.lean`), `fourDivergence_true`,
`fourDivergence_false`, `abs_fourDivergence_le`, `stageOffset_true`, `stageOffset_node`
(`StageCoefs.lean`). `abs_slot_rotationRowsStrict_sub_le` is the common form of level 8's
`velBallModes_approx` (`OddBallVelTablesSpec.lean`, the cosine row of 303 entries) and
`oddBallModes_approx` (`OddBallRowsSpec.lean`, both rows of 301 entries); two `example`s prove
the links, and level 8's proofs are not edited. `abs_mul_weight_sub_le` is a case of PDEAtlas's
`PDE.Analysis.abs_mul_sub_mul_le_of_le` (`PDE/Analysis/Scalar/ElementaryBounds.lean`).
`abs_ballCosWeight_sub_le` is a case of SymLean's staged `CAS.Numerics.abs_natSqrt_div_sub_le`
(`Upstream/SymLean/Numerics/NatSqrtQuotient.lean`); level 8's
`FiniteRank.abs_ballWeight_sub_le` (`Profile/FiniteRank/IntermediateBallSound.lean`) has the
same argument inline.
`abs_threeMode_sub_le` and `abs_ballDivCoef_sub_le` are the twins of `abs_three_sub_le` and
`abs_threeWord_sub_le` (`StageCoefs.lean`) for modes with the offset `2^82` and an error of 7
units. `BallStageSound.lean` uses `abs_ballCoef_sub_le`, `natAbs_ballCoef_sub_le` and the four
statements `ballMode_sin`, `ballMode_cos`, `ballMode_one_lt`, `ballMode_one_ge`.

## What stays open

The rotation rows have 303 entries, so the statements ask for `M ≤ 300`. The bound
`ballStageWeight M` is not sharp: the proof gives `7 (4M+10) / 2^11 + 1`, and the weight is
within `1` unit where `abs_ballCosWeight_sub_le` states `2`. Level 8's
`FiniteRank.abs_ballWeight_sub_le` is a case of `CAS.Numerics.abs_natSqrt_div_sub_le`
(`a = (121 v²)² 2^158`, `d = 256 u² (121 v² + 256 u²)`), but the link is not proved here: this
module does not import `Profile/FiniteRank/IntermediateBallSound.lean`, and level 8's proof
keeps its own copy of the argument, so that it stays as published.
`abs_slot_rotationRowsStrict_sub_le` is for the base of a ball node and slots of 74 bits; the
statement for every base and precision of SymLean's rounded rotation is not written.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

/-- What the term `k` of the first stage of component `c` stands for at the compactified radius
`β`: `cos β` times the number of `stageMode` in the branch `last = false`, at any `β`. With
`m = k` for the later columns (`k < M`, and every `k` of the swirl) and `m = k - M` for the first
column: `cos β` times the radial mode over `2¹⁰`, and for the polar component `cos β` times four
times the divergence of the mode over `2¹¹`. -/
def ballMode (M : ℕ) (β : ℝ) (c k : ℕ) : ℝ :=
  Real.cos β *
    (if c = 1 then
      (if k < M then fourDivergence false k β / 2 ^ 11 else fourDivergence true (k - M) β / 2 ^ 11)
    else if c = 2 ∨ k < M then Real.sin ((2 * (k : ℝ) + 2) * β) / 2 ^ 10
    else Real.cos ((2 * ((k - M : ℕ) : ℝ) + 1) * β) / 2 ^ 10)

/-- A bound, in units of `2^-62`, of the distance of `ballCoef` minus its offset from
`2^62 · ballMode`, for a field with `M` radial modes. -/
def ballStageWeight (M : ℕ) : ℝ := (4 * (M : ℝ) + 10) / 2 ^ 8 + 8

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics
open NavierStokes.SpectralProfile.Eigenpair (fourDivergence stageMode ballMode ballStageWeight)
open NavierStokes.Nonuniqueness.Determinant (velBallModes velBallMode oddBallDen oddBallCos
  oddBallSin ballBeta oddBallCos_approx oddBallSin_approx cos_sq_ballBeta abs_velBallMode_sub_le)

/-! ### Scalar steps -/

/-- A product of two numbers of absolute value at most `1` is at most `1` in absolute value. By
`mul_le_mul`. -/
private theorem abs_mul_le_one_of_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
    _ = 1 := one_mul _

/-- The scalar step of a weighted mode, in real numbers: if `z` is within `E` of `2^70 F` and
`ω` within 2 of `2^64 κ`, with `|F| ≤ 1` and `|κ| ≤ 1`, then `z ω` is within
`(2^64 + 2) E + 2^71` of `2^134 κ F`. A case of PDEAtlas's bound of the error of a product,
`PDE.Analysis.abs_mul_sub_mul_le_of_le`, with `|2^70 F| ≤ 2^70` and `|ω| ≤ 2^64 + 2`. -/
theorem abs_mul_weight_sub_le {z ω F κ E : ℝ} (hz : |z - 2 ^ 70 * F| ≤ E)
    (hω : |ω - 2 ^ 64 * κ| ≤ 2) (hF : |F| ≤ 1) (hκ : |κ| ≤ 1) :
    |z * ω - 2 ^ 134 * (κ * F)| ≤ (2 ^ 64 + 2) * E + 2 ^ 71 := by
  have hω' : |ω| ≤ 2 ^ 64 + 2 := by
    have h1 : |ω| ≤ |ω - 2 ^ 64 * κ| + |2 ^ 64 * κ| := by
      have h := abs_add_le (ω - 2 ^ 64 * κ) (2 ^ 64 * κ)
      rwa [sub_add_cancel] at h
    have h2 : |(2 : ℝ) ^ 64 * κ| ≤ 2 ^ 64 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
      exact mul_le_of_le_one_right (by positivity) hκ
    linarith
  have hc : |(2 : ℝ) ^ 70 * F| ≤ 2 ^ 70 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 70)]
    exact mul_le_of_le_one_right (by positivity) hF
  have h := PDE.Analysis.abs_mul_sub_mul_le_of_le hz hω hc hω'
  have e : z * ω - 2 ^ 134 * (κ * F) = z * ω - 2 ^ 70 * F * (2 ^ 64 * κ) := by ring
  rw [e]
  exact h.trans (le_of_eq (by ring))

/-- **A node mode of a sine from a rotation slot and the weight.** If the slot `s` is within
`E ≤ 1208` of `2^72 + 2^70 σ` and the weight `W` within 2 of `2^64 κ`, with `|σ| ≤ 1` and
`|κ| ≤ 1`, then `⌊(s W + 2^154 - 2^72 W) / 2^72⌋` is within 7 of `2^82 + 2^62 κ σ`. By
`abs_mul_weight_sub_le`; the natural subtraction is exact because `(s - 2^72) W ≥ -2^154`, and
the division loses at most one unit (`abs_natDiv_sub_le`). -/
theorem abs_shiftedProduct_sub_le {s W : ℕ} {κ σ E : ℝ} (hE : E ≤ 1208)
    (hs : |(s : ℝ) - 2 ^ 72 - 2 ^ 70 * σ| ≤ E) (hW : |(W : ℝ) - 2 ^ 64 * κ| ≤ 2)
    (hσ : |σ| ≤ 1) (hκ : |κ| ≤ 1) :
    |(((s * W + 2 ^ 154 - 2 ^ 72 * W) / 2 ^ 72 : ℕ) : ℝ) - 2 ^ 82 - 2 ^ 62 * (κ * σ)| ≤ 7 := by
  have hprod := abs_mul_weight_sub_le (z := (s : ℝ) - 2 ^ 72) hs hW hσ hκ
  have hκσ := abs_mul_le_one_of_le hκ hσ
  obtain ⟨lp, up⟩ := abs_le.mp hprod
  obtain ⟨lk, -⟩ := abs_le.mp hκσ
  have hle : 2 ^ 72 * W ≤ s * W + 2 ^ 154 :=
    (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith)
  have hN : ((s * W + 2 ^ 154 - 2 ^ 72 * W : ℕ) : ℝ) = ((s : ℝ) - 2 ^ 72) * W + 2 ^ 154 := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hq := abs_natDiv_sub_le (s * W + 2 ^ 154 - 2 ^ 72 * W) (2 ^ 72)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hq
  rw [hN] at hq
  obtain ⟨lq, uq⟩ := abs_le.mp hq
  rw [abs_le]
  constructor <;> linarith

/-- **The number of a term of the radial component or the swirl from its node mode.** If the
node mode `X` is within 7 of `2^82 + 2^62 κ τ`, with `|κ| ≤ 1` and `|τ| ≤ 1`, then
`ballModeCoef X` minus `2^53`, over `2^62`, is within `(7/2^10 + 1) / 2^62` of `κ τ / 2^10`. By
`abs_scaledQuotient_sub_le` with `e = 7` and `d = 2^10`; the natural subtraction of the offsets
is exact because `X ≥ 2^82 - 2^63`. -/
theorem abs_ballModeCoef_sub_le {X : ℕ} {κ τ : ℝ} (hκ : |κ| ≤ 1) (hτ : |τ| ≤ 1)
    (hX : |(X : ℝ) - 2 ^ 82 - 2 ^ 62 * (κ * τ)| ≤ 7) :
    |((ballModeCoef X : ℝ) - 2 ^ 53) / 2 ^ 62 - κ * (τ / 2 ^ 10)| ≤
      (7 / 2 ^ 10 + 1) * (1 / 2 ^ 62) := by
  have ht := abs_mul_le_one_of_le hκ hτ
  obtain ⟨hXl, -⟩ := abs_le.mp hX
  obtain ⟨htl, -⟩ := abs_le.mp ht
  have hXn : 2 ^ 82 ≤ X + 2 ^ 63 := (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith)
  have hle : 2 ^ 72 - 2 ^ 53 ≤ X / 2 ^ 10 := by omega
  have hq := abs_natDiv_sub_le X (2 ^ 10)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hq
  have h := abs_scaledQuotient_sub_le (P := 2 ^ 62) (by positivity) (by positivity) hX hq
  rw [mul_div_cancel_left₀ (κ * τ) (by positivity), mul_div_assoc] at h
  have e : (ballModeCoef X : ℝ) - 2 ^ 53 = ((X / 2 ^ 10 : ℕ) : ℝ) - 2 ^ 82 / 2 ^ 10 := by
    have hc : ballModeCoef X = X / 2 ^ 10 - (2 ^ 72 - 2 ^ 53) := rfl
    rw [hc, Nat.cast_sub hle, Nat.cast_sub (by norm_num)]
    push_cast
    ring
  rw [e]
  exact h

/-- The scalar step for three node modes, in real numbers: if `x₁`, `x₂`, `x₀` are `2^82` plus
numbers within 7 units of `2^62 τ₁`, `2^62 τ₂`, `2^62 τ₀`, and `b, c ≥ 0`, then
`6 x₁ + b x₂ + c (2^83 - x₀)` is `(6 + b + c) 2^82` plus a number within `7 (6 + b + c)` of
`2^62 (6 τ₁ + b τ₂ - c τ₀)`. Twin of the first step of `abs_three_sub_le`. -/
theorem abs_threeMode_sub_le {x₁ x₂ x₀ b c τ₁ τ₂ τ₀ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (e₁ : |x₁ - 2 ^ 82 - 2 ^ 62 * τ₁| ≤ 7) (e₂ : |x₂ - 2 ^ 82 - 2 ^ 62 * τ₂| ≤ 7)
    (e₀ : |x₀ - 2 ^ 82 - 2 ^ 62 * τ₀| ≤ 7) :
    |6 * x₁ + b * x₂ + c * (2 ^ 83 - x₀) - (6 + b + c) * 2 ^ 82 -
        2 ^ 62 * (6 * τ₁ + b * τ₂ - c * τ₀)| ≤ 7 * (6 + b + c) := by
  obtain ⟨l₁, u₁⟩ := abs_le.mp e₁
  obtain ⟨l₂, u₂⟩ := abs_le.mp e₂
  obtain ⟨l₀, u₀⟩ := abs_le.mp e₀
  have b1 := mul_le_mul_of_nonneg_left l₂ hb
  have b2 := mul_le_mul_of_nonneg_left u₂ hb
  have c1 := mul_le_mul_of_nonneg_left l₀ hc
  have c2 := mul_le_mul_of_nonneg_left u₀ hc
  rw [abs_le]
  constructor <;> linarith

/-- A combination `6 τ₁ + b τ₂ - c τ₀` of three numbers of absolute value at most `1` with
`b, c ≥ 0` is at most `6 + b + c` in absolute value. -/
theorem abs_threeTerm_le {b c τ₁ τ₂ τ₀ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h₁ : |τ₁| ≤ 1)
    (h₂ : |τ₂| ≤ 1) (h₀ : |τ₀| ≤ 1) : |6 * τ₁ + b * τ₂ - c * τ₀| ≤ 6 + b + c := by
  obtain ⟨l₁, u₁⟩ := abs_le.mp h₁
  obtain ⟨l₂, u₂⟩ := abs_le.mp h₂
  obtain ⟨l₀, u₀⟩ := abs_le.mp h₀
  have b1 := mul_le_mul_of_nonneg_left l₂ hb
  have b2 := mul_le_mul_of_nonneg_left u₂ hb
  have c1 := mul_le_mul_of_nonneg_left l₀ hc
  have c2 := mul_le_mul_of_nonneg_left u₀ hc
  rw [abs_le]
  constructor <;> linarith

/-- The quotient of a combination of three node modes is not below the offset that the program
subtracts: if `Z` is within `7 S` of `S 2^82 + 2^62 Φ` with `|Φ| ≤ S ≤ A`, `10 ≤ A`, and `q` is
within one of `Z / 2^11`, then `S 2^71 ≤ q + A 2^52`. Linear arithmetic. -/
theorem threeMode_quotient_ge {Z Φ S q A : ℝ} (hX : |Z - S * 2 ^ 82 - 2 ^ 62 * Φ| ≤ 7 * S)
    (hΦ : |Φ| ≤ S) (hq : |q - Z / 2 ^ 11| ≤ 1) (hS : S ≤ A) (hA : 10 ≤ A) :
    S * 2 ^ 71 ≤ q + A * 2 ^ 52 := by
  obtain ⟨lX, -⟩ := abs_le.mp hX
  obtain ⟨lΦ, -⟩ := abs_le.mp hΦ
  obtain ⟨lq, -⟩ := abs_le.mp hq
  linarith

/-- **The number of a term of the polar component from three node modes.** For node modes
`X₁`, `X₂`, `X₀` within 7 units of `2^82 + 2^62 κ σ₁`, `2^82 + 2^62 κ σ₂`, `2^82 + 2^62 κ σ₀`,
with `|κ| ≤ 1` and `|σᵢ| ≤ 1`, natural weights `b`, `c` with `6 + b + c ≤ 4M + 10` and
`M ≤ 300`: the number `ballDivCoef M b c X₁ X₂ X₀`, minus `(4M+10) 2^52` and over `2^62`, is
within `(7 (4M+10) / 2^11 + 1) / 2^62` of `κ (6 σ₁ + b σ₂ - c σ₀) / 2^11`. By
`abs_threeMode_sub_le` and `abs_scaledQuotient_sub_le` with `d = 2^11`; the two natural
subtractions are exact by `threeMode_quotient_ge` and `M ≤ 300`. Twin of
`abs_threeWord_sub_le`. -/
theorem abs_ballDivCoef_sub_le {M b c X₁ X₂ X₀ : ℕ} {κ σ₁ σ₂ σ₀ : ℝ} (hM : M ≤ 300)
    (hbc : 6 + b + c ≤ 4 * M + 10) (hκ : |κ| ≤ 1) (h₁ : |σ₁| ≤ 1) (h₂ : |σ₂| ≤ 1)
    (h₀ : |σ₀| ≤ 1) (e₁ : |(X₁ : ℝ) - 2 ^ 82 - 2 ^ 62 * (κ * σ₁)| ≤ 7)
    (e₂ : |(X₂ : ℝ) - 2 ^ 82 - 2 ^ 62 * (κ * σ₂)| ≤ 7)
    (e₀ : |(X₀ : ℝ) - 2 ^ 82 - 2 ^ 62 * (κ * σ₀)| ≤ 7) :
    |((ballDivCoef M b c X₁ X₂ X₀ : ℝ) - (((4 * M + 10) * 2 ^ 52 : ℕ) : ℝ)) / 2 ^ 62 -
        κ * ((6 * σ₁ + b * σ₂ - c * σ₀) / 2 ^ 11)| ≤
      (7 * (4 * (M : ℝ) + 10) / 2 ^ 11 + 1) * (1 / 2 ^ 62) := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hbcR : (6 : ℝ) + b + c ≤ 4 * M + 10 := by exact_mod_cast hbc
  have t₁ := abs_mul_le_one_of_le hκ h₁
  have t₂ := abs_mul_le_one_of_le hκ h₂
  have t₀ := abs_mul_le_one_of_le hκ h₀
  -- the third mode is at most `2^83`, so its natural subtraction is exact
  have hX0 : X₀ ≤ 2 ^ 83 := by
    obtain ⟨-, u₀⟩ := abs_le.mp e₀
    obtain ⟨-, ut⟩ := abs_le.mp t₀
    exact (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith only [u₀, ut])
  have hX := abs_threeMode_sub_le hb hc e₁ e₂ e₀
  have hΦ := abs_threeTerm_le hb hc t₁ t₂ t₀
  have hq := abs_natDiv_sub_le (6 * X₁ + b * X₂ + c * (2 ^ 83 - X₀)) (2 ^ 11)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hX0, Nat.cast_pow] at hq
  have hdef : ballDivCoef M b c X₁ X₂ X₀ =
      (6 * X₁ + b * X₂ + c * (2 ^ 83 - X₀)) / 2 ^ 11 -
        ((6 + b + c) * 2 ^ 71 - (4 * M + 10) * 2 ^ 52) := rfl
  obtain ⟨Zn, hZn⟩ : ∃ Zn : ℕ, Zn = (6 * X₁ + b * X₂ + c * (2 ^ 83 - X₀)) / 2 ^ 11 := ⟨_, rfl⟩
  rw [← hZn] at hq hdef
  have h := abs_scaledQuotient_sub_le (P := 2 ^ 62) (by positivity) (by positivity) hX hq
  rw [mul_div_cancel_left₀ (6 * (κ * σ₁) + (b : ℝ) * (κ * σ₂) - (c : ℝ) * (κ * σ₀))
    (by positivity)] at h
  -- the natural subtraction of the offsets is exact
  have hA : (10 : ℝ) ≤ 4 * M + 10 := by linarith only [hM0]
  have hge := threeMode_quotient_ge hX hΦ hq hbcR hA
  have hle : (6 + b + c) * 2 ^ 71 ≤ Zn + (4 * M + 10) * 2 ^ 52 :=
    (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith only [hge])
  have hMR : (M : ℝ) ≤ 300 := by exact_mod_cast hM
  have h71 : (4 * M + 10) * 2 ^ 52 ≤ (6 + b + c) * 2 ^ 71 :=
    (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith only [hMR, hb, hc])
  have hnat : ballDivCoef M b c X₁ X₂ X₀ + (6 + b + c) * 2 ^ 71 =
      Zn + (4 * M + 10) * 2 ^ 52 := by
    rw [hdef]
    omega
  have hR : (ballDivCoef M b c X₁ X₂ X₀ : ℝ) + (6 + (b : ℝ) + c) * 2 ^ 71 =
      (Zn : ℝ) + (((4 * M + 10) * 2 ^ 52 : ℕ) : ℝ) := by exact_mod_cast hnat
  have e71 : (6 + (b : ℝ) + c) * 2 ^ 82 / 2 ^ 11 = (6 + (b : ℝ) + c) * 2 ^ 71 := by ring
  have e : (ballDivCoef M b c X₁ X₂ X₀ : ℝ) - (((4 * M + 10) * 2 ^ 52 : ℕ) : ℝ) =
      (Zn : ℝ) - (6 + (b : ℝ) + c) * 2 ^ 82 / 2 ^ 11 := by
    rw [e71]
    exact sub_eq_sub_iff_add_eq_add.mpr hR
  have eτ : (6 * (κ * σ₁) + (b : ℝ) * (κ * σ₂) - (c : ℝ) * (κ * σ₀)) / 2 ^ 11 =
      κ * ((6 * σ₁ + (b : ℝ) * σ₂ - (c : ℝ) * σ₀) / 2 ^ 11) := by ring
  rw [eτ] at h
  rw [e]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact add_le_add (div_le_div_of_nonneg_right (by linarith only [hbcR]) (by positivity)) le_rfl

/-! ### The rotation rows, the weight and the node mode of a sine -/

/-- **Both rotation rows of a ball node.** For all nodes `0 < u`, `0 < v`, every number `n` of
entries with `20 n ≤ 2^70` and every `m < n`: in the rows of the rounded rotation from the base
`oddBallCos u v`, `oddBallSin u v` (`2^72` plus `2^70` times `cos 2β` and `sin 2β`,
`β = ballBeta u v`), the slot `m` of the cosine row is within `4m` units of
`2^72 + 2^70 cos(m · 2β)` and the slot `m` of the sine row within `4m` units of
`2^72 + 2^70 sin(m · 2β)`. By SymLean's `rotationIterate_approx`, which gives both rows and the
fit of the slots. Level 8's `velBallModes` is the case `n = 303` and its `oddBallModes` the case
`n = 301`. -/
theorem abs_slot_rotationRowsStrict_sub_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℕ}
    (hn : 20 * n ≤ 2 ^ 70) (hm : m < n) :
    |(slot 74 m (rotationRowsStrict 70 (2 ^ 72) (oddBallCos u v) (oddBallSin u v) 74 n).1 : ℝ) -
          ((2 ^ 72 : ℕ) : ℝ) - 2 ^ 70 * Real.cos (m * (2 * ballBeta u v))| ≤ (4 * m : ℝ) ∧
      |(slot 74 m (rotationRowsStrict 70 (2 ^ 72) (oddBallCos u v) (oddBallSin u v) 74 n).2 : ℝ) -
          ((2 ^ 72 : ℕ) : ℝ) - 2 ^ 70 * Real.sin (m * (2 * ballBeta u v))| ≤ (4 * m : ℝ) := by
  have h1 : |(oddBallCos u v : ℝ) - ((2 ^ 72 : ℕ) : ℝ) - 2 ^ 70 * Real.cos (2 * ballBeta u v)| ≤
      1 := by rw [show ((2 ^ 72 : ℕ) : ℝ) = 2 ^ 72 by norm_num]; exact oddBallCos_approx hu hv
  have h2 : |(oddBallSin u v : ℝ) - ((2 ^ 72 : ℕ) : ℝ) - 2 ^ 70 * Real.sin (2 * ballBeta u v)| ≤
      1 := by rw [show ((2 ^ 72 : ℕ) : ℝ) = 2 ^ 72 by norm_num]; exact oddBallSin_approx hu hv
  have happ := fun (k : ℕ) (hk : k < n) ↦
    rotationIterate_approx (p := 70) (b := 2 ^ 72) (by norm_num) h1 h2 (k := k) (by omega)
  have hfit : ∀ k < n,
      (rotationIterate 70 (2 ^ 72) (oddBallCos u v) (oddBallSin u v) k).1 < 2 ^ 74 ∧
        (rotationIterate 70 (2 ^ 72) (oddBallCos u v) (oddBallSin u v) k).2 < 2 ^ 74 := by
    intro k hk
    obtain ⟨-, -, h1, h2⟩ := happ k hk
    constructor <;> omega
  rw [rotationRowsStrict_eq, slot_rotationRows_fst hfit hm, slot_rotationRows_snd hfit hm]
  obtain ⟨h1, h2, -, -⟩ := happ m hm
  exact ⟨h1, h2⟩

/-- **The sine row of level 8's rotation rows.** Slot `m < 303` of the second row of
`velBallModes u v` is within `4m` units of `2^72 + 2^70 sin(m · 2β)`, `β = ballBeta u v`, for
all nodes `0 < u`, `0 < v`. The second part of `abs_slot_rotationRowsStrict_sub_le` at
`n = 303`. -/
theorem velBallModes_sin_approx {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {m : ℕ} (hm : m < 303) :
    |(slot 74 m (velBallModes u v).2 : ℝ) - ((2 ^ 72 : ℕ) : ℝ) -
        2 ^ 70 * Real.sin (m * (2 * ballBeta u v))| ≤ (4 * m : ℝ) := by
  unfold velBallModes
  exact (abs_slot_rotationRowsStrict_sub_le hu hv (by norm_num) hm).2

/-- Level 8's statement for the cosine row of `velBallModes` is the first part of
`abs_slot_rotationRowsStrict_sub_le` at `n = 303`. -/
example : type_of% @Determinant.velBallModes_approx := by
  intro u v hu hv m hm
  unfold velBallModes
  exact (abs_slot_rotationRowsStrict_sub_le hu hv (by norm_num) hm).1

/-- Level 8's statement for both rows of `oddBallModes` is
`abs_slot_rotationRowsStrict_sub_le` at `n = 301`. -/
example : type_of% @Determinant.oddBallModes_approx := by
  intro u v hu hv m hm
  unfold Determinant.oddBallModes
  exact abs_slot_rotationRowsStrict_sub_le hu hv (by norm_num) hm

/-- **The weight of a node.** `ballCosWeight u v` is within 2 units of `2^64 cos β`,
`β = ballBeta u v`, for all nodes `0 < u`, `0 < v`: `2^128 cos² β` is the rational number
`2^128 · 121 v² / (121 v² + 256 u²)`, so the weight is the integer square root of the floor of a
quotient, and SymLean's staged `CAS.Numerics.abs_natSqrt_div_sub_le` gives the distance `1`.
The statement keeps the bound `2`, which the later statements use. -/
theorem abs_ballCosWeight_sub_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    |(ballCosWeight u v : ℝ) - 2 ^ 64 * Real.cos (ballBeta u v)| ≤ 2 := by
  have hW : ballCosWeight u v = Nat.sqrt (2 ^ 128 * (121 * (v * v)) / oddBallDen u v) := rfl
  have hcos : 0 < Real.cos (ballBeta u v) := by
    unfold ballBeta
    exact Real.cos_arctan_pos _
  have hex : 2 ^ 64 * Real.cos (ballBeta u v) =
      Real.sqrt (((2 ^ 128 * (121 * (v * v)) : ℕ) : ℝ) / (oddBallDen u v : ℝ)) := by
    have hsq : ((2 ^ 128 * (121 * (v * v)) : ℕ) : ℝ) / (oddBallDen u v : ℝ) =
        (2 ^ 64 * Real.cos (ballBeta u v)) ^ 2 := by
      rw [mul_pow, cos_sq_ballBeta hu hv]
      push_cast
      ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (by positivity) hcos.le)]
  rw [hW, hex]
  exact (abs_natSqrt_div_sub_le (2 ^ 128 * (121 * (v * v))) (oddBallDen u v)).trans
    (by norm_num)

/-- **The node mode of a sine**: for all nodes `0 < u`, `0 < v` and all `j ≤ 302`,
`ballSinMode` of the weight and the sine row of the node is within 7 units of
`2^82 + 2^62 cos β sin(j · 2β)`. By `abs_shiftedProduct_sub_le` with `velBallModes_sin_approx`
(`4j ≤ 1208`) and `abs_ballCosWeight_sub_le`. Twin of level 8's `abs_velBallMode_sub_le`. -/
theorem abs_ballSinMode_sub_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {j : ℕ} (hj : j ≤ 302) :
    |(ballSinMode (ballCosWeight u v) (velBallModes u v).2 j : ℝ) - 2 ^ 82 -
        2 ^ 62 * (Real.cos (ballBeta u v) * Real.sin (j * (2 * ballBeta u v)))| ≤ 7 := by
  have e1 := velBallModes_sin_approx hu hv (m := j) (by omega)
  rw [show ((2 ^ 72 : ℕ) : ℝ) = 2 ^ 72 by norm_num] at e1
  have hjR : (4 * j : ℝ) ≤ 1208 := by
    have hj' : (j : ℝ) ≤ 302 := by exact_mod_cast hj
    linarith
  have hdef : ballSinMode (ballCosWeight u v) (velBallModes u v).2 j =
      (slot 74 j (velBallModes u v).2 * ballCosWeight u v + 2 ^ 154 -
        2 ^ 72 * ballCosWeight u v) / 2 ^ 72 := rfl
  rw [hdef]
  exact abs_shiftedProduct_sub_le hjR e1 (abs_ballCosWeight_sub_le hu hv)
    (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)

/-! ### The program and the numbers with `if` -/

/-- The number of the term `k` before it is packed: for the swirl the number of the sine
`2k + 2`; for the polar component the three sines `2k+2`, `2k+4`, `2k` for `k < M` and the
three cosines of the first column at `k - M` after that; for the radial component the number of
the sine `2k + 2` for `k < M` and of the cosine `2(k - M) + 1` after that. The program with `if`
in place of `cond` on the natural numbers. -/
theorem ballCoefOf_eq (C S W M c k : ℕ) :
    ballCoefOf C S W M c k =
      if c = 2 then ballModeCoef (ballSinMode W S (k + 1))
      else if c = 1 then
        (if k < M then
          ballDivCoef M (2 * k + 3) (2 * k + 1) (ballSinMode W S (k + 1))
            (ballSinMode W S (k + 2)) (ballSinMode W S k)
        else
          ballDivCoef M (2 * (k - M) + 2) (2 * (k - M)) (velBallMode C (k - M))
            (velBallMode C (k - M + 1)) (velBallMode C (k - M - 1)))
      else if k < M then ballModeCoef (ballSinMode W S (k + 1))
      else ballModeCoef (velBallMode C (k - M)) := by
  rw [ballCoefOf]
  by_cases h2 : c = 2
  · rw [ite_eq_left h2, Nat.beq_eq.mpr h2, Bool.cond_true]
  · rw [ite_eq_right h2, Bool.eq_false_iff.mpr (fun h ↦ h2 (Nat.beq_eq.mp h)), Bool.cond_false]
    by_cases h1 : c = 1
    · rw [ite_eq_left h1, Nat.beq_eq.mpr h1, Bool.cond_true]
      by_cases hk : k < M
      · rw [ite_eq_left hk, Nat.blt_eq.mpr hk, Bool.cond_true]
      · rw [ite_eq_right hk, Bool.eq_false_iff.mpr (fun h ↦ hk (Nat.blt_eq.mp h)),
          Bool.cond_false]
    · rw [ite_eq_right h1, Bool.eq_false_iff.mpr (fun h ↦ h1 (Nat.beq_eq.mp h)),
        Bool.cond_false]
      by_cases hk : k < M
      · rw [ite_eq_left hk, Nat.blt_eq.mpr hk, Bool.cond_true]
      · rw [ite_eq_right hk, Bool.eq_false_iff.mpr (fun h ↦ hk (Nat.blt_eq.mp h)),
          Bool.cond_false]

/-- The number of a term of the later kind of the radial component or of the swirl stands for
`cos β sin((2k+2)β) / 2^10`. -/
theorem ballMode_sin {M c k : ℕ} (β : ℝ) (hc : c ≠ 1) (hk : c = 2 ∨ k < M) :
    ballMode M β c k = Real.cos β * (Real.sin ((2 * (k : ℝ) + 2) * β) / 2 ^ 10) := by
  rw [ballMode, ite_eq_right hc, ite_eq_left hk]

/-- The number of a term `k ≥ M` of the radial component stands for
`cos β cos((2(k-M)+1)β) / 2^10`. -/
theorem ballMode_cos {M c k : ℕ} (β : ℝ) (hc : c ≠ 1) (hc2 : c ≠ 2) (hk : M ≤ k) :
    ballMode M β c k = Real.cos β * (Real.cos ((2 * ((k - M : ℕ) : ℝ) + 1) * β) / 2 ^ 10) := by
  rw [ballMode, ite_eq_right hc, ite_eq_right (by omega : ¬(c = 2 ∨ k < M))]

/-- The number of a term `k < M` of the polar component stands for
`cos β · fourDivergence false k β / 2^11`. -/
theorem ballMode_one_lt {M c k : ℕ} (β : ℝ) (hc : c = 1) (hk : k < M) :
    ballMode M β c k = Real.cos β * (fourDivergence false k β / 2 ^ 11) := by
  rw [ballMode, ite_eq_left hc, ite_eq_left hk]

/-- The number of a term `k ≥ M` of the polar component stands for
`cos β · fourDivergence true (k - M) β / 2^11`. -/
theorem ballMode_one_ge {M c k : ℕ} (β : ℝ) (hc : c = 1) (hk : M ≤ k) :
    ballMode M β c k = Real.cos β * (fourDivergence true (k - M) β / 2 ^ 11) := by
  rw [ballMode, ite_eq_left hc, ite_eq_right (by omega : ¬k < M)]

/-- **At a node of the mass rule the number of a ball node is `cos β` times the number of the
mass rule**, for all `N`, `M`, `a`, all components and terms: `ballMode` at `β = a π/(2N)` is
`cos β` times `stageMode N M a false`. The two definitions have the same branches. -/
theorem ballMode_eq_cos_mul_stageMode (N M a c k : ℕ) :
    ballMode M (a * Real.pi / (2 * N)) c k =
      Real.cos (a * Real.pi / (2 * N)) * stageMode N M a false c k := by
  simp only [ballMode, stageMode, Bool.false_eq_true, ↓reduceIte]

/-- `cos β` times a number of absolute value at most `b`, over `P > 0`, is at most `b / P` in
absolute value. -/
private theorem abs_cos_mul_div_le {κ x b P : ℝ} (hκ : |κ| ≤ 1) (hx : |x| ≤ b) (hP : 0 < P) :
    |κ * (x / P)| ≤ b / P := by
  rw [abs_mul, abs_div, abs_of_pos hP]
  calc |κ| * (|x| / P) ≤ 1 * (b / P) :=
        mul_le_mul hκ (div_le_div_of_nonneg_right hx hP.le)
          (div_nonneg (abs_nonneg _) hP.le) (by norm_num)
    _ = b / P := one_mul _

/-- **The numbers `ballMode` are at most `(4M+10) / 2^11`** in absolute value, for every `M`,
every `β`, every component `c` and every term `k < stageCount M c`. By `abs_fourDivergence_le`
for the polar component; a sine or a cosine over `2^10` is at most `2 / 2^11`. -/
theorem abs_ballMode_le {M c k : ℕ} (β : ℝ) (hk : k < stageCount M c) :
    |ballMode M β c k| ≤ (4 * (M : ℝ) + 10) / 2 ^ 11 := by
  rw [stageCount_eq] at hk
  have hκ := Real.abs_cos_le_one β
  by_cases h1 : c = 1
  · have h2 : ¬c = 2 := by omega
    rw [ite_eq_right h2] at hk
    by_cases hkM : k < M
    · rw [ballMode_one_lt β h1 hkM]
      have hR : (k : ℝ) ≤ M := by exact_mod_cast hkM.le
      exact abs_cos_mul_div_le hκ ((abs_fourDivergence_le false k β).trans (by linarith))
        (by positivity)
    · rw [ballMode_one_ge β h1 (by omega : M ≤ k)]
      have hR : ((k - M : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : k - M ≤ M)
      exact abs_cos_mul_div_le hκ ((abs_fourDivergence_le true (k - M) β).trans (by linarith))
        (by positivity)
  · have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have e : (2 : ℝ) / 2 ^ 11 = 1 / 2 ^ 10 := by norm_num
    have hle : (1 : ℝ) / 2 ^ 10 ≤ (4 * (M : ℝ) + 10) / 2 ^ 11 := by
      rw [← e]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    by_cases hs : c = 2 ∨ k < M
    · rw [ballMode_sin β h1 hs]
      exact (abs_cos_mul_div_le hκ (Real.abs_sin_le_one _) (by positivity)).trans hle
    · rw [ballMode_cos β h1 (fun h ↦ hs (Or.inl h)) (by omega : M ≤ k)]
      exact (abs_cos_mul_div_le hκ (Real.abs_cos_le_one _) (by positivity)).trans hle

/-- The two error bounds of the numbers are below `ballStageWeight M`. -/
theorem ballStageWeight_ge (M : ℕ) :
    7 / 2 ^ 10 + 1 ≤ ballStageWeight M ∧
      7 * (4 * (M : ℝ) + 10) / 2 ^ 11 + 1 ≤ ballStageWeight M := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [ballStageWeight]
  constructor <;> linarith

/-! ### The four kinds of numbers at a node -/

/-- The term of the third cosine of the first column: for `m = 0` the weight `2m` is zero, and
for `m ≥ 1` the cosine of the mode `m - 1` of level 8 is `cos((2m-1)β)`. Twin of
`two_mul_cos_pred` for the index `m - 1` of a node mode. -/
theorem two_mul_cos_pred_mode (m : ℕ) (β : ℝ) :
    ((2 * m : ℕ) : ℝ) * Real.cos ((2 * ((m - 1 : ℕ) : ℝ) + 1) * β) =
      2 * (m : ℝ) * Real.cos ((2 * (m : ℝ) - 1) * β) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have e : (2 * ((m - 1 : ℕ) : ℝ) + 1) * β = (2 * (m : ℝ) - 1) * β := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      ring
    rw [e, Nat.cast_mul, Nat.cast_ofNat]

section Node

variable {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
include hu hv

/-- **The number of a sine at a node**: for `k ≤ 301`, the number of the node mode
`cos β sin((2k+2)β)`, minus `2^53` and over `2^62`, is within `(7/2^10 + 1) / 2^62` of
`cos β sin((2k+2)β) / 2^10`. By `abs_ballSinMode_sub_le` at `j = k + 1` and
`abs_ballModeCoef_sub_le`. -/
theorem abs_sinCoef_sub_le {k : ℕ} (hk : k ≤ 301) :
    |((ballModeCoef (ballSinMode (ballCosWeight u v) (velBallModes u v).2 (k + 1)) : ℝ) -
          2 ^ 53) / 2 ^ 62 -
        Real.cos (ballBeta u v) * (Real.sin ((2 * (k : ℝ) + 2) * ballBeta u v) / 2 ^ 10)| ≤
      (7 / 2 ^ 10 + 1) * (1 / 2 ^ 62) := by
  have h := abs_ballSinMode_sub_le hu hv (j := k + 1) (by omega)
  rw [show (((k + 1 : ℕ) : ℝ)) * (2 * ballBeta u v) = (2 * (k : ℝ) + 2) * ballBeta u v by
    push_cast; ring] at h
  exact abs_ballModeCoef_sub_le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) h

/-- **The number of a cosine at a node**: for `m ≤ 301`, the number of level 8's node mode
`cos β cos((2m+1)β)`, minus `2^53` and over `2^62`, is within `(7/2^10 + 1) / 2^62` of
`cos β cos((2m+1)β) / 2^10`. By `abs_velBallMode_sub_le` and `abs_ballModeCoef_sub_le`. -/
theorem abs_cosCoef_sub_le {m : ℕ} (hm : m ≤ 301) :
    |((ballModeCoef (velBallMode (velBallModes u v).1 m) : ℝ) - 2 ^ 53) / 2 ^ 62 -
        Real.cos (ballBeta u v) * (Real.cos ((2 * (m : ℝ) + 1) * ballBeta u v) / 2 ^ 10)| ≤
      (7 / 2 ^ 10 + 1) * (1 / 2 ^ 62) :=
  abs_ballModeCoef_sub_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    ((abs_velBallMode_sub_le hu hv hm).trans (by norm_num))

/-- **The polar number of the later columns at a node**: for `k < M ≤ 300`, the number of the
three sines `2k+2`, `2k+4`, `2k` with the weights `6`, `2k+3`, `-(2k+1)`, minus `(4M+10) 2^52`
and over `2^62`, is within `(7 (4M+10) / 2^11 + 1) / 2^62` of
`cos β · fourDivergence false k β / 2^11`. By `abs_ballSinMode_sub_le` at `j = k+1, k+2, k` and
`abs_ballDivCoef_sub_le`. -/
theorem abs_sinDivCoef_sub_le {M : ℕ} (hM : M ≤ 300) {k : ℕ} (hk : k < M) :
    |((ballDivCoef M (2 * k + 3) (2 * k + 1)
            (ballSinMode (ballCosWeight u v) (velBallModes u v).2 (k + 1))
            (ballSinMode (ballCosWeight u v) (velBallModes u v).2 (k + 2))
            (ballSinMode (ballCosWeight u v) (velBallModes u v).2 k) : ℝ) -
          (((4 * M + 10) * 2 ^ 52 : ℕ) : ℝ)) / 2 ^ 62 -
        Real.cos (ballBeta u v) * (fourDivergence false k (ballBeta u v) / 2 ^ 11)| ≤
      (7 * (4 * (M : ℝ) + 10) / 2 ^ 11 + 1) * (1 / 2 ^ 62) := by
  have h₁ := abs_ballSinMode_sub_le hu hv (j := k + 1) (by omega)
  have h₂ := abs_ballSinMode_sub_le hu hv (j := k + 2) (by omega)
  have h₀ := abs_ballSinMode_sub_le hu hv (j := k) (by omega)
  rw [show (((k + 1 : ℕ) : ℝ)) * (2 * ballBeta u v) = (2 * (k : ℝ) + 2) * ballBeta u v by
    push_cast; ring] at h₁
  rw [show (((k + 2 : ℕ) : ℝ)) * (2 * ballBeta u v) = (2 * (k : ℝ) + 4) * ballBeta u v by
    push_cast; ring] at h₂
  rw [show (k : ℝ) * (2 * ballBeta u v) = 2 * (k : ℝ) * ballBeta u v by ring] at h₀
  have key := abs_ballDivCoef_sub_le (b := 2 * k + 3) (c := 2 * k + 1) hM (by omega)
    (Real.abs_cos_le_one (ballBeta u v)) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    (Real.abs_sin_le_one _) h₁ h₂ h₀
  have cb : ((2 * k + 3 : ℕ) : ℝ) = 2 * (k : ℝ) + 3 := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have cc : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [cb, cc] at key
  rw [fourDivergence_false]
  exact key

/-- **The polar number of the first column at a node**: for `m < M ≤ 300`, the number of the
three cosines `2m+1`, `2m+3`, `2m-1` with the weights `6`, `2m+2`, `-2m`, minus `(4M+10) 2^52`
and over `2^62`, is within `(7 (4M+10) / 2^11 + 1) / 2^62` of
`cos β · fourDivergence true m β / 2^11`. By `abs_velBallMode_sub_le` at `m`, `m + 1`, `m - 1`
and `abs_ballDivCoef_sub_le`. -/
theorem abs_cosDivCoef_sub_le {M : ℕ} (hM : M ≤ 300) {m : ℕ} (hm : m < M) :
    |((ballDivCoef M (2 * m + 2) (2 * m) (velBallMode (velBallModes u v).1 m)
            (velBallMode (velBallModes u v).1 (m + 1))
            (velBallMode (velBallModes u v).1 (m - 1)) : ℝ) -
          (((4 * M + 10) * 2 ^ 52 : ℕ) : ℝ)) / 2 ^ 62 -
        Real.cos (ballBeta u v) * (fourDivergence true m (ballBeta u v) / 2 ^ 11)| ≤
      (7 * (4 * (M : ℝ) + 10) / 2 ^ 11 + 1) * (1 / 2 ^ 62) := by
  have h67 : (6 : ℝ) ≤ 7 := by norm_num
  have h₁ := (abs_velBallMode_sub_le hu hv (m := m) (by omega)).trans h67
  have h₂ := (abs_velBallMode_sub_le hu hv (m := m + 1) (by omega)).trans h67
  have h₀ := (abs_velBallMode_sub_le hu hv (m := m - 1) (by omega)).trans h67
  rw [show (2 * (((m + 1 : ℕ)) : ℝ) + 1) * ballBeta u v = (2 * (m : ℝ) + 3) * ballBeta u v by
    push_cast; ring] at h₂
  have key := abs_ballDivCoef_sub_le (b := 2 * m + 2) (c := 2 * m) hM (by omega)
    (Real.abs_cos_le_one (ballBeta u v)) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    (Real.abs_cos_le_one _) h₁ h₂ h₀
  have cb : ((2 * m + 2 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [cb, two_mul_cos_pred_mode] at key
  rw [fourDivergence_true]
  exact key

end Node

/-! ### The number of a term -/

/-- **The number of a term before it is packed** is within `ballStageWeight M / 2^62` of
`ballMode`: for all `M ≤ 300`, all nodes `0 < u`, `0 < v`, every component `c` and every term
`k < stageCount M c`, the number `ballCoefOf` of the rotation rows and the weight of the node,
minus its offset and over `2^62`, is within `ballStageWeight M / 2^62` of `ballMode` at
`β = ballBeta u v`. By the cases of the program: `abs_sinDivCoef_sub_le` and
`abs_cosDivCoef_sub_le` for the polar component, `abs_sinCoef_sub_le` and `abs_cosCoef_sub_le`
for the radial component and the swirl. A component `c ≥ 3` is treated as the radial one. -/
theorem abs_ballCoefOf_sub_le {M u v : ℕ} (hM : M ≤ 300) (hu : 0 < u) (hv : 0 < v) {c k : ℕ}
    (hk : k < stageCount M c) :
    |((ballCoefOf (velBallModes u v).1 (velBallModes u v).2 (ballCosWeight u v) M c k : ℝ) -
          (stageOffset M false (Nat.beq c 1) : ℝ)) / 2 ^ 62 -
        ballMode M (ballBeta u v) c k| ≤ ballStageWeight M * (1 / 2 ^ 62) := by
  rw [stageCount_eq] at hk
  rw [ballCoefOf_eq]
  have h62 : (0 : ℝ) ≤ 1 / 2 ^ 62 := by positivity
  have hw1 : (7 / 2 ^ 10 + 1) * (1 / 2 ^ 62) ≤ ballStageWeight M * (1 / 2 ^ 62) :=
    mul_le_mul_of_nonneg_right (ballStageWeight_ge M).1 h62
  have hw2 : (7 * (4 * (M : ℝ) + 10) / 2 ^ 11 + 1) * (1 / 2 ^ 62) ≤
      ballStageWeight M * (1 / 2 ^ 62) :=
    mul_le_mul_of_nonneg_right (ballStageWeight_ge M).2 h62
  by_cases h1 : c = 1
  · have h2 : ¬c = 2 := by omega
    rw [ite_eq_right h2] at hk
    rw [ite_eq_right h2, ite_eq_left h1, Nat.beq_eq.mpr h1, stageOffset_true]
    by_cases hkM : k < M
    · rw [ite_eq_left hkM, ballMode_one_lt _ h1 hkM]
      exact (abs_sinDivCoef_sub_le hu hv hM hkM).trans hw2
    · rw [ite_eq_right hkM, ballMode_one_ge _ h1 (by omega : M ≤ k)]
      exact (abs_cosDivCoef_sub_le hu hv hM (by omega : k - M < M)).trans hw2
  · have e53 : ((2 ^ 53 : ℕ) : ℝ) = 2 ^ 53 := by norm_num
    rw [ite_eq_right h1, Bool.eq_false_iff.mpr (fun h ↦ h1 (Nat.beq_eq.mp h)), stageOffset_node,
      e53]
    by_cases h2 : c = 2
    · rw [ite_eq_left h2] at hk
      rw [ite_eq_left h2, ballMode_sin _ h1 (Or.inl h2)]
      exact (abs_sinCoef_sub_le hu hv (by omega : k ≤ 301)).trans hw1
    · rw [ite_eq_right h2] at hk
      rw [ite_eq_right h2]
      by_cases hkM : k < M
      · rw [ite_eq_left hkM, ballMode_sin _ h1 (Or.inr hkM)]
        exact (abs_sinCoef_sub_le hu hv (by omega : k ≤ 301)).trans hw1
      · rw [ite_eq_right hkM, ballMode_cos _ h1 h2 (by omega : M ≤ k)]
        exact (abs_cosCoef_sub_le hu hv (by omega : k - M ≤ 301)).trans hw1

/-- **The size of a number before it is packed**: under the hypotheses of
`abs_ballCoefOf_sub_le` the number minus its offset is at most `2^63` in absolute value. The
number over `2^62` is within `ballStageWeight M / 2^62` of `ballMode`, which is at most
`(4M+10) / 2^11` (`abs_ballMode_le`), and `M ≤ 300`. -/
theorem natAbs_ballCoefOf_sub_le {M u v : ℕ} (hM : M ≤ 300) (hu : 0 < u) (hv : 0 < v) {c k : ℕ}
    (hk : k < stageCount M c) :
    ((ballCoefOf (velBallModes u v).1 (velBallModes u v).2 (ballCosWeight u v) M c k : ℤ) -
        (stageOffset M false (Nat.beq c 1) : ℤ)).natAbs ≤ 2 ^ 63 := by
  have h := abs_ballCoefOf_sub_le hM hu hv hk
  have hm := abs_ballMode_le (ballBeta u v) hk
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ballCoefOf (velBallModes u v).1 (velBallModes u v).2
      (ballCosWeight u v) M c k := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℕ, α = stageOffset M false (Nat.beq c 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ballMode M (ballBeta u v) c k := ⟨_, rfl⟩
  rw [← hR, ← hα, ← ht, ballStageWeight] at h
  rw [← ht] at hm
  rw [← hR, ← hα]
  have hMR : (M : ℝ) ≤ 300 := by exact_mod_cast hM
  have hreal : |(((R : ℤ) - (α : ℤ) : ℤ) : ℝ)| ≤ 2 ^ 63 := by
    push_cast
    obtain ⟨l1, u1⟩ := abs_le.mp h
    obtain ⟨l2, u2⟩ := abs_le.mp hm
    rw [abs_le]
    constructor <;> linarith
  have hint : |(R : ℤ) - (α : ℤ)| ≤ 2 ^ 63 := by exact_mod_cast hreal
  rw [Int.abs_eq_natAbs] at hint
  exact_mod_cast hint

/-- The offset of a node is below `2^63` for `M ≤ 300`: it is `2^53` or `(4M+10) 2^52`. -/
theorem stageOffset_false_lt {M : ℕ} (hM : M ≤ 300) (pol : Bool) :
    stageOffset M false pol < 2 ^ 63 := by
  cases pol
  · rw [stageOffset_node]
    norm_num
  · rw [stageOffset_true]
    omega

/-- **A number fits a slot of 64 bits**: under the hypotheses of `abs_ballCoefOf_sub_le` the
number is below `2^64`. It is within `2^63` of its offset, which is below `2^63`. -/
theorem ballCoefOf_lt {M u v : ℕ} (hM : M ≤ 300) (hu : 0 < u) (hv : 0 < v) {c k : ℕ}
    (hk : k < stageCount M c) :
    ballCoefOf (velBallModes u v).1 (velBallModes u v).2 (ballCosWeight u v) M c k < 2 ^ 64 := by
  have h := natAbs_ballCoefOf_sub_le hM hu hv hk
  have hα := stageOffset_false_lt hM (Nat.beq c 1)
  omega

/-- **The packed row returns the number**: for all `M ≤ 300`, all nodes `0 < u`, `0 < v`, every
component `c` and every term `k < stageCount M c`, the slot `k` of `ballCoefs u v M c` is the
number `ballCoefOf` of the rotation rows and the weight of the node. By SymLean's
`slot_packed_eq` and `ballCoefOf_lt`. -/
theorem ballCoef_eq {M u v : ℕ} (hM : M ≤ 300) (hu : 0 < u) (hv : 0 < v) {c k : ℕ}
    (hk : k < stageCount M c) :
    ballCoef u v M c k =
      ballCoefOf (velBallModes u v).1 (velBallModes u v).2 (ballCosWeight u v) M c k := by
  have hfit : ∀ j < stageCount M c,
      ballCoefOf (velBallModes u v).1 (velBallModes u v).2 (ballCosWeight u v) M c j < 2 ^ 64 :=
    fun j hj ↦ ballCoefOf_lt hM hu hv hj
  change slot 64 k (packSlots 64 (stageCount M c)
    (ballCoefOf (velBallModes u v).1 (velBallModes u v).2 (ballCosWeight u v) M c)) = _
  rw [slot_packed_eq hfit, ite_eq_left hk]

/-! ### The two statements for the first stage -/

/-- **The number of a term of the first stage at a ball node** is within
`ballStageWeight M / 2^62` of `ballMode`: for all `M ≤ 300`, all nodes `0 < u`, `0 < v`, every
component `c` and every term `k < stageCount M c`, the number `ballCoef u v M c k` read from the
packed row, minus its offset `stageOffset M false (c = 1)` and over `2^62`, is within
`ballStageWeight M / 2^62` of `ballMode M β c k` at `β = ballBeta u v`. By `ballCoef_eq` and
`abs_ballCoefOf_sub_le`. -/
theorem abs_ballCoef_sub_le {M u v : ℕ} (hM : M ≤ 300) (hu : 0 < u) (hv : 0 < v) (c : Fin 3)
    {k : ℕ} (hk : k < stageCount M c) :
    |((ballCoef u v M c k : ℝ) - (stageOffset M false (Nat.beq c 1) : ℝ)) / 2 ^ 62 -
        ballMode M (ballBeta u v) c k| ≤ ballStageWeight M * (1 / 2 ^ 62) := by
  rw [ballCoef_eq hM hu hv hk]
  exact abs_ballCoefOf_sub_le hM hu hv hk

/-- **The size of a number of the first stage at a ball node**, for the width condition of the
first stage: under the hypotheses of `abs_ballCoef_sub_le` the number minus its offset is at
most `2^63` in absolute value. By `ballCoef_eq` and `natAbs_ballCoefOf_sub_le`. -/
theorem natAbs_ballCoef_sub_le {M u v : ℕ} (hM : M ≤ 300) (hu : 0 < u) (hv : 0 < v) (c : Fin 3)
    {k : ℕ} (hk : k < stageCount M c) :
    ((ballCoef u v M c k : ℤ) - (stageOffset M false (Nat.beq c 1) : ℤ)).natAbs ≤ 2 ^ 63 := by
  rw [ballCoef_eq hM hu hv hk]
  exact natAbs_ballCoefOf_sub_le hM hu hv hk

end NavierStokes.Nonuniqueness.Exact.OddFields
