/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner
public import NavierStokes.Nonuniqueness.Exact.Compensation.ArctanCheck

/-!
# The numbers of a band of the bound (4.71) inside the ball, from checks on natural numbers

## Motivation

`cell_lower` proves the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) on a
row of cells from the tests of the row, the places of its lines and the numbers of its band
(`BandNumbers`). The numbers of a band are real inequalities about stored integers of `430`
bits and about `π`. Which of them can the kernel decide on natural numbers, and what is left?

## The idea

The bounds of the cells of a band are multiples of `2^366`, so over `44 · 2^430` they are
mantissas over `44 · 2^64`. The four Frobenius sums of `BandNumbers` become inequalities
between natural numbers (`sixNat`), which the kernel decides. The terms of the fourth
derivatives enter through two tables of natural hints, bounded once. One inequality is left
for every band: the margin, with `π` in the losses of `Q`. It is stated with the mantissa of
the shift and `10⁻⁹` for the errors at a point, and FloatLib's `interval` proves it.

## Main results

* `sixNat`, `sixSq_le_of_sixNat` (all six natural numbers and scales): a Frobenius sum of six
  reals from one of six natural numbers.
* `epsBeta_le_of`, `epsTheta_le_of` (one example, the November profile; every entry and every
  mantissa that bounds its hints): the terms of the fourth derivatives against a literal.
* `three_pointError_le` (every bound of the slope up to `2^448`): three errors at a point are
  at most `10⁻⁹`.
* `bandNumbers_of_checks` (every band, all hints): `BandNumbers` from the checks on natural
  numbers and the margin.
* `place_of_lineCheck` (every line `I` and stored coordinate `ρ`): a passing `lineCheck` puts
  the line within `16 / 2⁶⁴` cells of `ρ / 2⁶⁴`.

## Relations

`BandNumbers`, `epsBeta`, `epsTheta`, `compLoss` (`Strain/Inner.lean`), `pointError`
(`Strain/InnerPoints.lean`), `Bands.q_eps` (`ExactCert/Compensation/Final.lean`),
`abs_arctan_sub_le_of_lineCheck` (`Compensation/ArctanCheck.lean`). The generated modules
`Strain/InnerBands.lean` and `Strain/InnerLines.lean` supply the checks of the 28 bands.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Compensation CAS.Numerics
  Set Finset

/-! ### Frobenius sums of natural numbers -/

/-- The square of the Frobenius norm of the symmetric matrix of six natural entries. -/
def sixNat (x : ℕ → ℕ) : ℕ :=
  x 0 ^ 2 + x 3 ^ 2 + x 5 ^ 2 + 2 * (x 1 ^ 2 + x 2 ^ 2 + x 4 ^ 2)

/-- **A Frobenius sum of six reals from one of six natural numbers.** If `|v e| ≤ x e / D` for
the six entries and the Frobenius sum of the `x e` is at most `r²`, the Frobenius sum of the
`v e` is at most `(r / D)²`. -/
theorem sixSq_le_of_sixNat {v : Fin 6 → ℝ} {x : ℕ → ℕ} {D : ℝ} {r : ℕ} (hD : 0 < D)
    (hv : ∀ e : Fin 6, |v e| ≤ (x e : ℝ) / D) (h : sixNat x ≤ r ^ 2) :
    sixSq v ≤ ((r : ℝ) / D) ^ 2 := by
  refine (sixSq_le_of_abs_le hv).trans ?_
  rw [sixSq_div, div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  unfold sixNat at h'
  push_cast at h'
  exact h'

/-- A natural number below a mantissa times `2^366`, over `2^430`, is at most the mantissa
over `2^64`. -/
theorem div_two_pow_le {a f : ℕ} (h : a ≤ f * 2 ^ 366) :
    (a : ℝ) / 2 ^ 430 ≤ (f : ℝ) / 2 ^ 64 := by
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  have hX : (0 : ℝ) < 2 ^ 366 := by positivity
  rw [show (430 : ℕ) = 366 + 64 from rfl, pow_add]
  generalize (2 : ℝ) ^ 366 = X at h' hX ⊢
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### The terms of the fourth derivatives -/

/-- The term of the fourth derivatives in `β` is nonnegative. -/
theorem epsBeta_nonneg (e : Fin 6) : 0 ≤ epsBeta e := by
  have h1 : 0 ≤ fourthBeta e := by
    unfold fourthBeta
    positivity
  have h2 : 0 ≤ mixed e := by
    unfold mixed
    positivity
  have q1 := div_nonneg h1 (by linarith [closureFourthBeta_lt] : (0 : ℝ) ≤ 1 - closureFourthBeta)
  have q2 := div_nonneg h2 (by linarith [closureMixed_lt] : (0 : ℝ) ≤ 1 - closureMixed)
  unfold epsBeta
  generalize fourthBeta e / (1 - closureFourthBeta) = A at q1 ⊢
  generalize mixed e / (1 - closureMixed) = M at q2 ⊢
  positivity

/-- The term of the fourth derivatives in `θ` is nonnegative. -/
theorem epsTheta_nonneg (e : Fin 6) : 0 ≤ epsTheta e := by
  have h1 : 0 ≤ fourthTheta e := by
    unfold fourthTheta
    positivity
  have h2 : 0 ≤ mixed e := by
    unfold mixed
    positivity
  have q1 := div_nonneg h1
    (by linarith [closureFourthTheta_lt] : (0 : ℝ) ≤ 1 - closureFourthTheta)
  have q2 := div_nonneg h2 (by linarith [closureMixed_lt] : (0 : ℝ) ≤ 1 - closureMixed)
  unfold epsTheta
  generalize fourthTheta e / (1 - closureFourthTheta) = A at q1 ⊢
  generalize mixed e / (1 - closureMixed) = M at q2 ⊢
  positivity

/-- The two terms of the fourth derivatives, with the step cancelled and the hints replaced
by mantissas: the common step of `epsBeta_le_of` and `epsTheta_le_of`. -/
theorem eps_le_of {a b f m : ℕ} {s c₁ c₂ : ℝ} (hs : 0 < s) (hc₁ : c₁ < 1) (hc₂ : c₂ < 1)
    (hf : a ≤ f * 2 ^ 366) (hm : b ≤ m * 2 ^ 366) :
    5 / 24 * s ^ 4 * (((a : ℝ) / 2 ^ 430 + 16 / 10 ^ 11) / (44 * s ^ 4) / (1 - c₁)) +
        s ^ 4 / 8 * (((b : ℝ) / 2 ^ 430 + 16 / 10 ^ 11) / (44 * s ^ 4) / (1 - c₂)) ≤
      5 / 24 * (((f : ℝ) / 2 ^ 64 + 16 / 10 ^ 11) / 44 / (1 - c₁)) +
        1 / 8 * (((m : ℝ) / 2 ^ 64 + 16 / 10 ^ 11) / 44 / (1 - c₂)) := by
  have d₁ : 0 < 1 - c₁ := by linarith
  have d₂ : 0 < 1 - c₂ := by linarith
  have b₁ := div_two_pow_le hf
  have b₂ := div_two_pow_le hm
  have g₁ : ((a : ℝ) / 2 ^ 430 + 16 / 10 ^ 11) / 44 / (1 - c₁) ≤
      ((f : ℝ) / 2 ^ 64 + 16 / 10 ^ 11) / 44 / (1 - c₁) :=
    div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add b₁ (le_refl _)) (by norm_num)) d₁.le
  have g₂ : ((b : ℝ) / 2 ^ 430 + 16 / 10 ^ 11) / 44 / (1 - c₂) ≤
      ((m : ℝ) / 2 ^ 64 + 16 / 10 ^ 11) / 44 / (1 - c₂) :=
    div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add b₂ (le_refl _)) (by norm_num)) d₂.le
  generalize (a : ℝ) / 2 ^ 430 = A at g₁ ⊢
  generalize (b : ℝ) / 2 ^ 430 = Bm at g₂ ⊢
  have e₁ : 5 / 24 * s ^ 4 * ((A + 16 / 10 ^ 11) / (44 * s ^ 4) / (1 - c₁)) =
      5 / 24 * ((A + 16 / 10 ^ 11) / 44 / (1 - c₁)) := by
    field_simp
  have e₂ : s ^ 4 / 8 * ((Bm + 16 / 10 ^ 11) / (44 * s ^ 4) / (1 - c₂)) =
      1 / 8 * ((Bm + 16 / 10 ^ 11) / 44 / (1 - c₂)) := by
    field_simp
  rw [e₁, e₂]
  linarith

/-- **The term of the fourth derivatives in `β` against a literal.** If the hints of the
fourth differences in `β` and of the mixed differences of the entry `e` are at most `f · 2^366`
and `m · 2^366`, and the term written with `f / 2⁶⁴`, `m / 2⁶⁴` plus `4 · 10⁻¹¹ / 44` is at
most `H / 2⁸⁰`, then `4 · 10⁻¹¹ / 44 + epsBeta e ≤ H / 2⁸⁰`. -/
theorem epsBeta_le_of {e : Fin 6} {f m H : ℕ} (hf : fourthBetaBound e ≤ f * 2 ^ 366)
    (hm : mixedBound e ≤ m * 2 ^ 366)
    (h : 4 * (1 / (44 * 10 ^ 11)) +
        (5 / 24 * (((f : ℝ) / 2 ^ 64 + 16 / 10 ^ 11) / 44 / (1 - closureFourthBeta)) +
          1 / 8 * (((m : ℝ) / 2 ^ 64 + 16 / 10 ^ 11) / 44 / (1 - closureMixed))) ≤
      (H : ℝ) / 2 ^ 80) :
    4 * (1 / (44 * 10 ^ 11)) + epsBeta e ≤ (H : ℝ) / 2 ^ 80 := by
  have key := eps_le_of meshStep_pos closureFourthBeta_lt closureMixed_lt hf hm
  unfold epsBeta fourthBeta mixed
  exact (add_le_add (le_refl _) key).trans h

/-- **The term of the fourth derivatives in `θ` against a literal.** The twin of
`epsBeta_le_of` with the hints of the fourth differences in `θ`. -/
theorem epsTheta_le_of {e : Fin 6} {f m H : ℕ} (hf : fourthThetaBound e ≤ f * 2 ^ 366)
    (hm : mixedBound e ≤ m * 2 ^ 366)
    (h : 4 * (1 / (44 * 10 ^ 11)) +
        (5 / 24 * (((f : ℝ) / 2 ^ 64 + 16 / 10 ^ 11) / 44 / (1 - closureFourthTheta)) +
          1 / 8 * (((m : ℝ) / 2 ^ 64 + 16 / 10 ^ 11) / 44 / (1 - closureMixed))) ≤
      (H : ℝ) / 2 ^ 80) :
    4 * (1 / (44 * 10 ^ 11)) + epsTheta e ≤ (H : ℝ) / 2 ^ 80 := by
  have key := eps_le_of meshStep_pos closureFourthTheta_lt closureMixed_lt hf hm
  unfold epsTheta fourthTheta mixed
  exact (add_le_add (le_refl _) key).trans h

/-! ### The errors at a point -/

/-- **Three errors at a point are at most `10⁻⁹`**, for every bound of the slope up to
`2^448`: the slots of `G` give `3 · 48 · 10⁻¹¹ / 44`, the place of a line `3 · 16 / 2⁶⁴` times
the slope `2¹⁸ / 352`, and the values of `Q` at most `8 · 10⁻¹¹`. -/
theorem three_pointError_le {s : ℕ} (hs : s ≤ 2 ^ 448) : 3 * pointError s ≤ 1 / 10 ^ 9 := by
  have hq : (Bands.qEps3 : ℝ) ≤ 8 / 10 ^ 11 * 2 ^ 208 := by
    have h : Bands.qEps3 * 10 ^ 11 ≤ 8 * 2 ^ 208 := by cega
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
    linarith
  have he : 3 * evalError ((12 : ℕ) : ℝ) ≤ 8 / 10 ^ 11 := by
    have hp : (0 : ℝ) < 2 ^ 208 := by positivity
    have h1 := Bands.q_eps.trans hq
    exact le_of_mul_le_mul_right h1 hp
  have hslope : (s : ℝ) / (8 * (44 * 2 ^ 430)) ≤ 2 ^ 18 / 352 := by
    have h' := (Nat.cast_le (α := ℝ)).mpr hs
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h'
    have hX : (0 : ℝ) < 2 ^ 366 := by positivity
    rw [show (430 : ℕ) = 366 + 64 from rfl, pow_add]
    rw [show (448 : ℕ) = 366 + 82 from rfl, pow_add] at h'
    generalize (2 : ℝ) ^ 366 = X at h' hX ⊢
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  unfold pointError
  have h16 := mul_le_mul_of_nonneg_left hslope (by positivity : (0 : ℝ) ≤ 16 / 2 ^ 64)
  generalize (s : ℝ) / (8 * (44 * 2 ^ 430)) = sl at h16 ⊢
  generalize evalError ((12 : ℕ) : ℝ) = ev at he ⊢
  norm_num at h16 ⊢
  linarith

/-! ### The numbers of a band -/

/-- **The numbers of a band from checks on natural numbers.** Let `Hβ`, `Hθ` be hints of the
terms of the fourth derivatives (`4 · 10⁻¹¹ / 44 + epsBeta e ≤ Hβ e / 2⁸⁰`, and the same in
`θ`). If the band has one of the two setups of `Q`, its lines lie in the bands `lo, …, hi` of
`Q` with `qD0 ≤ F2n`, `qD1 ≤ E1n` there, its shift is at most `sm · 2^366`, its slope bound at
most `2^448`, the four Frobenius sums of its bounds pass as natural numbers, and the margin
holds with `sm / (44 · 2⁶⁴)` and `10⁻⁹`, then the band has `BandNumbers` with
`c₀ = b0n / 2⁸⁰`, `c₁ = b1n / 2⁸⁰`, `e₀ = e0n / 2⁸⁰`, `e₁ = e1n / 2⁸⁰`. -/
theorem bandNumbers_of_checks {B : InnerBand} {lo hi F2n E1n sm b0n b1n e0n e1n : ℕ}
    {Hβ Hθ : ℕ → ℕ}
    (hHβ : ∀ e : Fin 6, 4 * (1 / (44 * 10 ^ 11)) + epsBeta e ≤ (Hβ e : ℝ) / 2 ^ 80)
    (hHθ : ∀ e : Fin 6, 4 * (1 / (44 * 10 ^ 11)) + epsTheta e ≤ (Hθ e : ℝ) / 2 ^ 80)
    (hsetup : B.setup = Bands.q2049 ∧ B.cells = 2048 ∨ B.setup = Bands.q4097 ∧ B.cells = 4096)
    (hlo : lo ≤ hi) (hhi : hi < 32) (hfirst : 256 * lo ≤ B.firstLine)
    (hlast : B.lastLine ≤ 256 * (hi + 1))
    (hints : ∀ b, lo ≤ b → b ≤ hi → Bands.qD0 b ≤ F2n ∧ Bands.qD1 b ≤ E1n)
    (hshift : B.shift ≤ sm * 2 ^ 366) (hslope : B.slope ≤ 2 ^ 448)
    (hcβ : sixNat (fun e ↦ B.curvBeta e * 2 ^ 16) ≤ (176 * b0n * 2 ^ 366) ^ 2)
    (hcθ : sixNat (fun e ↦ B.curvTheta e * 2 ^ 16) ≤ (176 * b1n * 2 ^ 366) ^ 2)
    (hdβ : sixNat (fun e ↦ B.devBeta e * 2 ^ 16 + 176 * Hβ e * 2 ^ 366) ≤
      (176 * e0n * 2 ^ 366) ^ 2)
    (hdθ : sixNat (fun e ↦ B.devTheta e * 2 ^ 16 + 176 * Hθ e * 2 ^ 366) ≤
      (176 * e1n * 2 ^ 366) ^ 2)
    (hm : (sm : ℝ) / (44 * 2 ^ 64) + 1 / 10 ^ 9 +
        (((b0n : ℝ) / 2 ^ 80 + compLoss F2n B.lastLine * meshStep ^ 2) *
            ((B.width : ℝ) / 2 ^ 64) ^ 2 +
          ((b1n : ℝ) / 2 ^ 80 + compLossθ E1n * meshStep ^ 2) * ((1410 : ℝ) / B.cells) ^ 2) / 8 +
        ((e0n : ℝ) / 2 ^ 80 + (e1n : ℝ) / 2 ^ 80) / 8 ≤ eta1) :
    BandNumbers B lo hi F2n E1n ((b0n : ℝ) / 2 ^ 80) ((b1n : ℝ) / 2 ^ 80) ((e0n : ℝ) / 2 ^ 80)
      ((e1n : ℝ) / 2 ^ 80) := by
  have hX : (0 : ℝ) < 2 ^ 366 := by positivity
  have h430 : (2 : ℝ) ^ 430 = 2 ^ 366 * 2 ^ 64 := by rw [← pow_add]
  -- the mantissa of a Frobenius bound
  have hr : ∀ r : ℕ, ((176 * r * 2 ^ 366 : ℕ) : ℝ) / (176 * (2 ^ 366 * 2 ^ 80)) =
      (r : ℝ) / 2 ^ 80 := fun r ↦ by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    generalize (2 : ℝ) ^ 366 = X at hX ⊢
    field_simp
  -- a bound of a cell over `4 · 44 · 2^430`
  have hc : ∀ c : ℕ, (c : ℝ) / (4 * (44 * 2 ^ 430)) =
      ((c * 2 ^ 16 : ℕ) : ℝ) / (176 * (2 ^ 366 * 2 ^ 80)) := fun c ↦ by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [h430]
    generalize (2 : ℝ) ^ 366 = X at hX ⊢
    field_simp
    ring
  -- a bound of a cell plus a hint of the fourth derivatives
  have hd : ∀ c H : ℕ, (c : ℝ) / (4 * (44 * 2 ^ 430)) + (H : ℝ) / 2 ^ 80 =
      ((c * 2 ^ 16 + 176 * H * 2 ^ 366 : ℕ) : ℝ) / (176 * (2 ^ 366 * 2 ^ 80)) := fun c H ↦ by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [h430]
    generalize (2 : ℝ) ^ 366 = X at hX ⊢
    field_simp
    ring
  have curv : ∀ {c : ℕ → ℕ} {r : ℕ}, sixNat (fun e ↦ c e * 2 ^ 16) ≤ (176 * r * 2 ^ 366) ^ 2 →
      sixSq (fun e : Fin 6 ↦ (c e : ℝ) / (4 * (44 * 2 ^ 430))) ≤ ((r : ℝ) / 2 ^ 80) ^ 2 :=
    fun {c r} h ↦ by
      have key := sixSq_le_of_sixNat (v := fun e : Fin 6 ↦ (c e : ℝ) / (4 * (44 * 2 ^ 430)))
        (x := fun e ↦ c e * 2 ^ 16) (D := 176 * (2 ^ 366 * 2 ^ 80)) (by positivity)
        (fun e ↦ by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (c e : ℝ) / (4 * (44 * 2 ^ 430)))]
          exact (hc (c e)).le) h
      rwa [hr] at key
  have dev : ∀ {c H : ℕ → ℕ} {ε : Fin 6 → ℝ} {r : ℕ}, (∀ e, 0 ≤ ε e) →
      (∀ e : Fin 6, 4 * (1 / (44 * 10 ^ 11)) + ε e ≤ (H e : ℝ) / 2 ^ 80) →
      sixNat (fun e ↦ c e * 2 ^ 16 + 176 * H e * 2 ^ 366) ≤ (176 * r * 2 ^ 366) ^ 2 →
      sixSq (fun e : Fin 6 ↦ (c e : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11)) + ε e) ≤
        ((r : ℝ) / 2 ^ 80) ^ 2 := fun {c H ε r} hε hH h ↦ by
      have key := sixSq_le_of_sixNat
        (v := fun e : Fin 6 ↦ (c e : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11)) + ε e)
        (x := fun e ↦ c e * 2 ^ 16 + 176 * H e * 2 ^ 366) (D := 176 * (2 ^ 366 * 2 ^ 80))
        (by positivity)
        (fun e ↦ by
          have h0 : (0 : ℝ) ≤ (c e : ℝ) / (4 * (44 * 2 ^ 430)) := by positivity
          have h1 := hε e
          have h2 := hH e
          rw [abs_of_nonneg (by positivity), ← hd]
          generalize (c e : ℝ) / (4 * (44 * 2 ^ 430)) = C
          linarith) h
      rwa [hr] at key
  exact
    { setup := hsetup
      lo_le := hlo
      hi_lt := hhi
      first := hfirst
      last := hlast
      hints := hints
      c₀_nonneg := by positivity
      c₁_nonneg := by positivity
      e₀_nonneg := by positivity
      e₁_nonneg := by positivity
      curvβ := curv hcβ
      curvθ := curv hcθ
      devβ := dev epsBeta_nonneg hHβ hdβ
      devθ := dev epsTheta_nonneg hHθ hdθ
      margin := by
        have h1 : (B.shift : ℝ) / (44 * 2 ^ 430) ≤ (sm : ℝ) / (44 * 2 ^ 64) := by
          have h' := (Nat.cast_le (α := ℝ)).mpr hshift
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
          rw [h430]
          generalize (2 : ℝ) ^ 366 = X at h' hX ⊢
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h2 := three_pointError_le hslope
        generalize (B.shift : ℝ) / (44 * 2 ^ 430) = sh at h1 ⊢
        linarith }

/-! ### The place of a line -/

/-- **The place of a line from its check.** If `lineCheck 5632 1410 64 I ρ` passes, the line
`tan β = I / 5632` is within `16 / 2⁶⁴` cells of the mesh `β_j = j π / 2820` of `ρ / 2⁶⁴`
(the check gives `2 / 2⁶⁴`). -/
theorem place_of_lineCheck {I ρ : ℕ} (h : lineCheck 5632 1410 64 I ρ = true) :
    |Real.arctan ((I : ℝ) / 5632) / meshStep - (ρ : ℝ) / 2 ^ 64| ≤ 16 / 2 ^ 64 := by
  have key := abs_arctan_sub_le_of_lineCheck h
  have e : Real.arctan ((I : ℝ) / 5632) / meshStep =
      Real.arctan ((I : ℝ) / ((5632 : ℕ) : ℝ)) * (2 * ((1410 : ℕ) : ℝ)) / Real.pi := by
    unfold meshStep
    push_cast
    field_simp
  rw [e]
  exact key.trans (by norm_num)

end NavierStokes.Nonuniqueness.Exact.November.Strain
