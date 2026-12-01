/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.Evaluation

/-!
# The certificate of a bound of the compensation matrix on the quarter square

## Motivation

Section 7.4 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 67-68) certifies `Q ⪰ 0` and
`λ_max(Q) ≤ 4.47` by a grid computation. When the kernel has run the tests of
`Compensation/Programs.lean` on all lines of all radial bands and all of them pass, what is
proved about the matrix at every point of the quarter square?

## The idea

Two families of passing tests are put together. The tests of the second derivatives on the
lines of the sample grid give the Frobenius norms of `∂tt` and `∂θθ` at the sample nodes of each
band (`Evaluates.frobenius_le_of_lineSecond`): these are the samples of the band estimate of
`Compensation/Bands.lean`. The lower or the upper tests on the lines of the grid of each band
give the bound of the form at the nodes of the band (`Evaluates.le_dotProduct_of_lineLower`,
`Evaluates.dotProduct_le_of_lineUpper`), after the indices of the mesh are written as the
points `k π / (2N)` of the two grids. What is left is one inequality between numbers for the
band of a point. For a lower bound: the threshold of the tests, less three errors of a value
and the interpolation allowance, is at least the bound that is claimed. For an upper bound: the
threshold plus three errors and the allowance is at most that bound.

## Main results

All for every expansion of `300` by `150` coefficients that the setups evaluate, every mesh
`N = B r d = N₁ s`, and all hints (scope: all).

* `second_samples`: the passing tests of the second derivatives as bounds of the Frobenius
  norms at the sample nodes.
* `bandSamples_of_checks`: these tests, with the inequality between the bounds of the bands and
  the global bounds, give the samples of the band estimate (`Expansion.BandSamples`).
* `exists_band_of_certificate`: with such samples, every point of the quarter square lies in a
  band on which passing lower tests give `m₀ |v|² ≤ vᵀ Q v` at the point, for the matrix `Q` of
  the expansion, when `m₀` is at most the threshold of the tests less three errors of a value
  and the interpolation allowance of the band. Passing upper tests give `vᵀ Q v ≤ m₀ |v|²` when
  `m₀` is at least the threshold plus three errors and the allowance.

## Relations

`Expansion.BandSamples.exists_band` (`Compensation/Bands.lean`); the theorems about the tests
are in `Compensation/Evaluation.lean`. The certificate modules of the November `Q` (library of
the certificates) supply the setups, the hints and the passing tests, and
`Expansion.inner_operator_nonneg`, `Expansion.inner_operator_le` carry the result to `ℝ³`.

## What stays open

Nothing here is computed: the passing tests are hypotheses.
-/

@[expose] public section

open CAS.Numerics Finset Matrix Set
open NavierStokes.SpectralProfile PDE.Analysis.Approximation

namespace NavierStokes.Nonuniqueness.Exact.Compensation

variable {E : Expansion 300 150} {B : ℝ} {N Bb r d N₁ sd : ℕ}

/-- **The samples of the second derivatives.** Let a setup be sound for the mesh `N` with the
stride `s`, have `N₁ + 1` angular nodes and evaluate `E` with budget `B`, and let the error
radii `η₀`, `η₁` of the test cover `evalError (600² B)` and `evalError (300² B)`. If the tests of
the second derivatives pass on the lines `(b r + i) d`, `i ≤ r`, of every band `b` with the
bounds `D₀(b)`, `D₁(b)`, then at the sample nodes of band `b` the Frobenius norms of `∂tt` and
`∂θθ` of the matrix are at most `D₀(b) / 2²⁰⁸` and `D₁(b) / 2²⁰⁸`. The nodes are written with
the steps `d π / (2N)` and `s π / (2N)` of the sample grid. -/
theorem second_samples {S : Setup} {num : Fin 6 → ℕ → ℕ → ℤ} (hS : Sound S N sd)
    (hE : Evaluates S E num B) (hcount : S.count = N₁ + 1) {η₀ η₁ : ℕ}
    (hη₀ : evalError (600 ^ 2 * B) ≤ (η₀ : ℝ) / 2 ^ 208)
    (hη₁ : evalError (300 ^ 2 * B) ≤ (η₁ : ℝ) / 2 ^ 208) {D₀ D₁ : ℕ → ℕ}
    (h : ∀ b < Bb, ∀ i ≤ r, S.lineSecond η₀ (D₀ b) η₁ (D₁ b) ((b * r + i) * d) = true) :
    (∀ b < Bb, ∀ i ≤ r, ∀ j ≤ N₁, ∑ i', ∑ j', E.radialSecond.normalizedMatrix
        (((b * r + i : ℕ) : ℝ) * (d * Real.pi / (2 * N))) (j * (sd * Real.pi / (2 * N))) i' j' ^ 2 ≤
          ((D₀ b : ℝ) / 2 ^ 208) ^ 2) ∧
      ∀ b < Bb, ∀ i ≤ r, ∀ j ≤ N₁, ∑ i', ∑ j', E.angularSecond.normalizedMatrix
        (((b * r + i : ℕ) : ℝ) * (d * Real.pi / (2 * N))) (j * (sd * Real.pi / (2 * N))) i' j' ^ 2 ≤
          ((D₁ b : ℝ) / 2 ^ 208) ^ 2 := by
  have e₀ : ∀ b i : ℕ, node N ((b * r + i) * d) =
      ((b * r + i : ℕ) : ℝ) * (d * Real.pi / (2 * N)) := fun b i ↦ by
    unfold node
    push_cast
    ring
  have e₁ : ∀ j : ℕ, node N (j * sd) = (j : ℝ) * (sd * Real.pi / (2 * N)) := fun j ↦ by
    unfold node
    push_cast
    ring
  have key := fun b (hb : b < Bb) i (hi : i ≤ r) j (hj : j ≤ N₁) ↦
    hE.frobenius_le_of_lineSecond hS hη₀ hη₁ (h b hb i hi) (J := j) (by rw [hcount]; omega)
  exact ⟨fun b hb i hi j hj ↦ by rw [← e₀ b i, ← e₁ j]; exact (key b hb i hi j hj).1,
    fun b hb i hi j hj ↦ by rw [← e₀ b i, ← e₁ j]; exact (key b hb i hi j hj).2⟩

/-- The radial node of the grid of a band: the index `b (r d) + i (r d / n)` of the mesh is the
point `b w + i w / n` with the width `w = r d π / (2N)` of a band. -/
theorem node_band {n : ℕ} (hn : 0 < n) (hdiv : n ∣ r * d) (b i : ℕ) :
    node N (b * (r * d) + i * (r * d / n)) =
      (b : ℝ) * (r * (d * Real.pi / (2 * N))) + i * (r * (d * Real.pi / (2 * N)) / n) := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold node
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_div hdiv hn',
    Nat.cast_mul]
  ring

/-- The angular node of the grid of a band: the index `j s` of the mesh `N = nθ s` is the point
`j (π/2) / nθ`. -/
theorem node_angular {nθ s : ℕ} (hN : N = nθ * s) (hNpos : 0 < N) (j : ℕ) :
    node N (j * s) = (j : ℝ) * (Real.pi / 2 / nθ) := by
  have hpos : 0 < nθ * s := hN ▸ hNpos
  have hnθ : (nθ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hpos)).ne'
  have hs : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hpos)).ne'
  unfold node
  rw [hN]
  push_cast
  field_simp

/-- Each step of the sample grid times its number of cells is the quarter period. -/
theorem sample_steps (hBb : 0 < Bb) (hr : 0 < r) (hd : 0 < d) (hN₁ : 0 < N₁) (hsd : 0 < sd)
    (hN : N = Bb * r * d) (hN' : N = N₁ * sd) :
    ((Bb * r : ℕ) : ℝ) * (d * Real.pi / (2 * N)) = Real.pi / 2 ∧
      (N₁ : ℝ) * (sd * Real.pi / (2 * N)) = Real.pi / 2 := by
  have h1 : (Bb : ℝ) ≠ 0 := (Nat.cast_pos.mpr hBb).ne'
  have h2 : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have h3 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have h4 : (N₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN₁).ne'
  have h5 : (sd : ℝ) ≠ 0 := (Nat.cast_pos.mpr hsd).ne'
  constructor
  · rw [hN]
    push_cast
    field_simp
  · rw [hN']
    push_cast
    field_simp

/-- **The samples of the band estimate from the tests of the second derivatives.** Let the mesh
be `N = B r d = N₁ s`, with `B` radial bands of `r` sample cells of `d` mesh steps, and `N₁`
angular sample cells of `s` mesh steps. Suppose that

* a setup that is sound for the mesh with the stride `s` and has `N₁ + 1` angular nodes
  evaluates `E` with budget `B`, and the error radii `η₀`, `η₁` cover `evalError (600² B)` and
  `evalError (300² B)`;
* the tests of the second derivatives pass on the sample lines of every band `b` with the
  bounds `D₀(b)`, `D₁(b)`;
* these bounds are at most `(1 - κ) G₀` and `(1 - κ) G₁`, where `κ < 1` bounds
  `((600 h₀)² + (300 h₁)²) / 8` for the steps `h₀ = d π / (2N)`, `h₁ = s π / (2N)`.

Then the numbers `D₀(b) / 2²⁰⁸`, `D₁(b) / 2²⁰⁸`, `G₀ / 2²⁰⁸`, `G₁ / 2²⁰⁸` are samples of the
second derivatives of the matrix of `E` on the bands (`Expansion.BandSamples`). -/
theorem bandSamples_of_checks (hBb : 0 < Bb) (hr : 0 < r) (hd : 0 < d) (hN₁ : 0 < N₁)
    (hsd : 0 < sd) (hN : N = Bb * r * d) (hN' : N = N₁ * sd)
    {Sd : Setup} {numd : Fin 6 → ℕ → ℕ → ℤ} (hSd : Sound Sd N sd) (hEd : Evaluates Sd E numd B)
    (hcount : Sd.count = N₁ + 1) {η₀ η₁ : ℕ}
    (hη₀ : evalError (600 ^ 2 * B) ≤ (η₀ : ℝ) / 2 ^ 208)
    (hη₁ : evalError (300 ^ 2 * B) ≤ (η₁ : ℝ) / 2 ^ 208) {D₀ D₁ : ℕ → ℕ}
    (hsecond : ∀ b < Bb, ∀ i ≤ r, Sd.lineSecond η₀ (D₀ b) η₁ (D₁ b) ((b * r + i) * d) = true)
    {κ : ℝ} {G₀ G₁ : ℕ}
    (hκ : ((2 * ((300 : ℕ) : ℝ) * (d * Real.pi / (2 * N))) ^ 2 +
      (2 * ((150 : ℕ) : ℝ) * (sd * Real.pi / (2 * N))) ^ 2) / 8 ≤ κ) (hκ1 : κ < 1)
    (hG₀ : ∀ b < Bb, (D₀ b : ℝ) ≤ (1 - κ) * G₀) (hG₁ : ∀ b < Bb, (D₁ b : ℝ) ≤ (1 - κ) * G₁) :
    E.BandSamples Bb r N₁ (d * Real.pi / (2 * N)) (sd * Real.pi / (2 * N)) κ
      ((G₀ : ℝ) / 2 ^ 208) ((G₁ : ℝ) / 2 ^ 208) (fun b ↦ (D₀ b : ℝ) / 2 ^ 208)
      fun b ↦ (D₁ b : ℝ) / 2 ^ 208 := by
  obtain ⟨hh₀, hh₁⟩ := sample_steps hBb hr hd hN₁ hsd hN hN'
  obtain ⟨hT, hΘ⟩ := second_samples hSd hEd hcount hη₀ hη₁ hsecond
  have h2 : (0 : ℝ) < 2 ^ 208 := by positivity
  exact ⟨hBb, hr, hN₁, hh₀, hh₁, hκ, hκ1, fun b _ ↦ by positivity, fun b _ ↦ by positivity,
    hT, hΘ,
    fun b hb ↦ by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hG₀ b hb) h2.le,
    fun b hb ↦ by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hG₁ b hb) h2.le⟩

/-- **The certificate of a bound on the quarter square** (Hou, Wang and Yang, Section 7.4). Let
the second derivatives of the matrix of `E` be sampled on `B` radial bands of `r` sample cells
of `d` steps of the mesh `N` (`Expansion.BandSamples` with the radial step `d π / (2N)`). Let
every band `b` have `n(b)` radial cells that divide the `r d` mesh steps of the band, and
`nθ(b)` angular cells of `sv(b)` mesh steps, `N = nθ(b) sv(b)`. Let it have a setup that is sound
for the mesh with the stride `sv(b)`, has `nθ(b) + 1` angular nodes and evaluates `E` with
budget `B`.

Then every point `(t, θ)` of the quarter square lies in a band `b` with the following two
properties. Here `a = ((S₀(b) + κ Γ₀) k₀² + (S₁(b) + κ Γ₁) k₁²) / 8` is the interpolation
allowance of the band for the steps `k₀ = r d π / (2N n(b))` and `k₁ = (π/2) / nθ(b)` of its
grid, and `Q` is the matrix of `E`.

* If the lower tests pass with a threshold `τ` on the `n(b) + 1` lines of the band and
  `m₀ ≤ τ / 2²⁰⁸ - 3 evalError B - a`, then `m₀ |v|² ≤ vᵀ Q(t, θ) v`.
* If the upper tests pass with a threshold `τ` on these lines and
  `τ / 2²⁰⁸ + 3 evalError B + a ≤ m₀`, then `vᵀ Q(t, θ) v ≤ m₀ |v|²`. -/
theorem exists_band_of_certificate {h₁ κ Γ₀ Γ₁ : ℝ} {S₀ S₁ : ℕ → ℝ}
    (hs : E.BandSamples Bb r N₁ (d * Real.pi / (2 * N)) h₁ κ Γ₀ Γ₁ S₀ S₁) (hN : 0 < N)
    {Sv : ℕ → Setup} {numv : ℕ → Fin 6 → ℕ → ℕ → ℤ} {n nθ sv : ℕ → ℕ}
    (hn : ∀ b < Bb, 0 < n b) (hdiv : ∀ b < Bb, n b ∣ r * d) (hNv : ∀ b < Bb, N = nθ b * sv b)
    (hSv : ∀ b < Bb, Sound (Sv b) N (sv b)) (hEv : ∀ b < Bb, Evaluates (Sv b) E (numv b) B)
    (hcountv : ∀ b < Bb, (Sv b).count = nθ b + 1) {t θ : ℝ} (ht : t ∈ Icc 0 (Real.pi / 2))
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) (v : Fin 3 → ℝ) :
    ∃ b < Bb,
      (∀ (τ : ℕ) (m₀ : ℝ), m₀ ≤ ((τ : ℝ) / 2 ^ 208 - 3 * evalError B) -
          ((S₀ b + κ * Γ₀) * (r * (d * Real.pi / (2 * N)) / n b) ^ 2 +
            (S₁ b + κ * Γ₁) * (Real.pi / 2 / nθ b) ^ 2) / 8 →
        (∀ i ≤ n b, (Sv b).lineLower τ (b * (r * d) + i * (r * d / n b)) = true) →
        m₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ E.normalizedMatrix t θ *ᵥ v) ∧
      ∀ (τ : ℕ) (m₀ : ℝ), ((τ : ℝ) / 2 ^ 208 + 3 * evalError B) +
          ((S₀ b + κ * Γ₀) * (r * (d * Real.pi / (2 * N)) / n b) ^ 2 +
            (S₁ b + κ * Γ₁) * (Real.pi / 2 / nθ b) ^ 2) / 8 ≤ m₀ →
        (∀ i ≤ n b, (Sv b).lineUpper τ (b * (r * d) + i * (r * d / n b)) = true) →
        v ⬝ᵥ E.normalizedMatrix t θ *ᵥ v ≤ m₀ * (v ⬝ᵥ v) := by
  obtain ⟨b, hb, hlow, hupp⟩ :=
    hs.exists_band hn (fun b hb ↦ Nat.pos_of_mul_pos_right (hNv b hb ▸ hN)) v ht hθ
  refine ⟨b, hb, fun τ m₀ hm h ↦ hlow _ m₀ hm fun i hi j hj ↦ ?_,
    fun τ m₀ hm h ↦ hupp _ m₀ hm fun i hi j hj ↦ ?_⟩
  · have key := (hEv b hb).le_dotProduct_of_lineLower (hSv b hb) (h i hi) (J := j)
      (by rw [hcountv b hb]; omega) v
    rwa [node_band (hn b hb) (hdiv b hb), node_angular (hNv b hb) hN] at key
  · have key := (hEv b hb).dotProduct_le_of_lineUpper (hSv b hb) (h i hi) (J := j)
      (by rw [hcountv b hb]; omega) v
    rwa [node_band (hn b hb) (hdiv b hb), node_angular (hNv b hb) hN] at key

end NavierStokes.Nonuniqueness.Exact.Compensation
