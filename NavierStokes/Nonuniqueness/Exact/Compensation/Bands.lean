/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.Quotient

/-!
# The estimate of Section 7.4 on radial bands, and the field on `ℝ³`

## Motivation

Section 7.4 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 67-68) certifies `Q ⪰ 0` and
`λ_max(Q) ≤ 4.47` on the ball from the eigenvalues of the matrix at the nodes of a grid and the
Frobenius norms of its second derivatives. Which finite list of inequalities about a
trigonometric expansion of `Q` proves such a bound at every point of `ℝ³`?

## The idea

The quarter square `[0, π/2]²` in the radial variable `t = π ρ / (2 R₀)` and the polar angle is
cut into radial bands. On every band there are two grids. The Frobenius norms of `∂tt` and
`∂θθ` of the matrix are sampled at the nodes of a grid that is the same for all bands. Their
largest values `S₀(b)`, `S₁(b)` on a band `b` bound the norms on the whole band up to
`κ = ((2M h₀)² + (2L h₁)²) / 8` times global bounds `Γ₀`, `Γ₁`. The global bounds follow from
the same samples by the bound (7.2). The quadratic form of the matrix is bounded at the nodes
of a second grid, with a radial and an angular step chosen for the band, and the interpolation
estimate of Section 7.4 extends the bound to the band. A band where the matrix has little room
or large second derivatives gets a fine grid, and the others a coarse one.

The field on `ℝ³` has this matrix in the spherical frame for `ρ ≤ R₀` and is zero outside.
The polar angle of a point is in `[0, π]`, and the reflection at the equator conjugates the
matrix by signs, so the quarter square carries every value of the quadratic form.

## Main results

* `Expansion.frobenius_le_of_band_samples` (all expansions, with any families and
  coefficients): the Frobenius norm on a band from the samples on all bands.
* `Expansion.BandSamples`, `Expansion.BandSamples.exists_band` (all expansions): with the
  samples of the second derivatives, every point of the quarter square lies in a band on which
  a bound of the quadratic form at the nodes of the grid of the band, from below or from above,
  holds at the point up to the interpolation allowance of the band.
* `Expansion.EquatorSigns`, `Expansion.inner_operator_nonneg`, `Expansion.inner_operator_le`
  (all expansions whose radial families vanish at `t = π/2` and whose matrix the reflection at
  the equator conjugates by signs, all radii `R₀ > 0`): a lower bound `0` and an upper bound of
  the quadratic form on the quarter square are bounds of the field at every point of `ℝ³`.

## Relations

The cell estimate on a rectangle is `PDE.Analysis.Approximation.TrigMatrix`'s
`le_dotProduct_mulVec_of_grid` and `dotProduct_mulVec_le_of_grid`, and the norms come from
`frobenius_le_of_samples` and `Expansion.frobenius_le_of_quadrant_grid`. The frame transfer is
`PDE.CoordinateSystems.Spherical.inner_matrixInFrame`. The certificate modules of the November
`Q` supply the two lists from kernel computations, for `Q̂` with the lower bound `0` ((4.70))
and for `Q` with the upper bound `4.47` ((4.72)).

## What stays open

The bands are uniform in `t` and each band spans the whole range of the angle; blocks in both
variables would need fewer nodes and are not stated.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3), Section 7.4, pp. 67-68.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

open NavierStokes.SpectralProfile PDE.Analysis PDE.Analysis.Approximation Finset Set Matrix
open PDE.CoordinateSystems.Spherical
open scoped RealInnerProductSpace

/-- Every index `a ≤ B r` of a grid of `B` bands of `r` cells lies in a band: `a = b r + i`
with `b < B` and `i ≤ r`. -/
private theorem exists_band {B r a : ℕ} (hB : 0 < B) (hr : 0 < r) (ha : a ≤ B * r) :
    ∃ b < B, ∃ i ≤ r, a = b * r + i := by
  rcases ha.lt_or_eq with h | h
  · exact ⟨a / r, (Nat.div_lt_iff_lt_mul hr).mpr h, a % r, (Nat.mod_lt a hr).le, by
      rw [mul_comm]
      exact (Nat.div_add_mod a r).symm⟩
  · obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    exact ⟨B', Nat.lt_succ_self B', r, le_rfl, by rw [h, Nat.succ_mul]⟩

namespace Expansion

variable {M L : ℕ} (E : Expansion M L)

/-! ### The norms of the second derivatives on a band -/

/-- **The Frobenius norm on a band from samples.** Let `[0, π/2]²` carry a grid of `B r` by `N₁`
cells of sides `h₀`, `h₁`, in `B` radial bands of `r` cells, and let the Frobenius norm of the
matrix of an expansion be at most `S(b)` at the nodes of band `b`. If
`((2M h₀)² + (2L h₁)²) / 8 ≤ κ < 1` and `S(b) ≤ (1 - κ) Γ` for every band, then the norm is at
most `S(b) + κ Γ` on the whole band `b`. The number `Γ` bounds the norm on the plane by (7.2),
and the cell estimate (7.1) with Bernstein's inequality gives the rest. -/
theorem frobenius_le_of_band_samples {B r N₁ : ℕ} (hB : 0 < B) (hr : 0 < r) (hN₁ : 0 < N₁)
    {h₀ h₁ : ℝ} (hh₀ : ((B * r : ℕ) : ℝ) * h₀ = Real.pi / 2) (hh₁ : (N₁ : ℝ) * h₁ = Real.pi / 2)
    {κ Γ : ℝ} (hκ : ((2 * M * h₀) ^ 2 + (2 * L * h₁) ^ 2) / 8 ≤ κ) (hκ1 : κ < 1)
    {S : ℕ → ℝ} (hS : ∀ b < B, 0 ≤ S b)
    (hE : ∀ b < B, ∀ i ≤ r, ∀ j ≤ N₁,
      ∑ i', ∑ j', E.normalizedMatrix (((b * r + i : ℕ) : ℝ) * h₀) (j * h₁) i' j' ^ 2 ≤ S b ^ 2)
    (hΓ : ∀ b < B, S b ≤ (1 - κ) * Γ) {b : ℕ} (hb : b < B) {s θ : ℝ}
    (hs : s ∈ Icc ((b : ℝ) * (r * h₀)) (b * (r * h₀) + r * h₀))
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    ∑ i, ∑ j, E.normalizedMatrix s θ i j ^ 2 ≤ (S b + κ * Γ) ^ 2 := by
  have hpos₀ : 0 < h₀ := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (B * r)) (not_lt.mp h)
    linarith [Real.pi_pos]
  have hpos₁ : 0 < h₁ := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N₁) (not_lt.mp h)
    linarith [Real.pi_pos]
  have hden : ((2 * M * h₀) ^ 2 + (2 * L * h₁) ^ 2) / 8 < 1 := lt_of_le_of_lt hκ hκ1
  have hΓ0 : 0 ≤ Γ :=
    nonneg_of_mul_nonneg_right ((hS 0 hB).trans (hΓ 0 hB)) (sub_pos.mpr hκ1)
  -- the bound (7.2) on the plane
  have hglobal : ∀ u v, ∑ i, ∑ j, E.normalizedMatrix u v i j ^ 2 ≤ Γ ^ 2 := fun u v ↦ by
    have key := E.frobenius_le_of_quadrant_grid (Nat.mul_pos hB hr) hN₁ hh₀ hh₁
      (S := (1 - κ) * Γ) (mul_nonneg (sub_nonneg.mpr hκ1.le) hΓ0)
      (fun a ha c hc ↦ by
        obtain ⟨b', hb', i, hi, rfl⟩ := exists_band hB hr ha
        exact (hE b' hb' i hi c hc).trans (pow_le_pow_left₀ (hS b' hb') (hΓ b' hb') 2))
      hden u v
    refine key.trans (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sub_nonneg.mpr hκ1.le) hΓ0)
      (sub_nonneg.mpr hden.le)) ?_ 2)
    rw [div_le_iff₀ (sub_pos.mpr hden)]
    nlinarith
  -- the cell estimate on the band
  have hloc := PDE.Analysis.Approximation.frobenius_le_of_samples (G := E.normalizedMatrix)
    (x₀ := (b : ℝ) * (r * h₀)) (y₀ := 0) (N₀ := r) (N₁ := N₁) (S := S b) (Γ := Γ)
    (by positivity) (by positivity) hpos₀ hpos₁ hr hN₁ (hS b hb) hΓ0 E.trigMatrix.mem₀
    E.trigMatrix.mem₁ hglobal
    (fun a ha c hc ↦ by
      have e : (b : ℝ) * (r * h₀) + a * h₀ = ((b * r + a : ℕ) : ℝ) * h₀ := by push_cast; ring
      rw [e, zero_add]
      exact hE b hb a ha c hc)
    hs (by rwa [zero_add, hh₁])
  refine hloc.trans (pow_le_pow_left₀
    (add_nonneg (hS b hb) (mul_nonneg (by positivity) hΓ0)) ?_ 2)
  linarith [mul_le_mul_of_nonneg_right hκ hΓ0]

/-! ### The quadratic form on the quarter square -/

/-- **The samples of the second derivatives on radial bands.** The quarter square `[0, π/2]²`
is cut into `B` radial bands of `r` sample cells of width `h₀`, against `N₁` angular sample
cells of width `h₁`. At the sample nodes `((b r + i) h₀, j h₁)` of band `b` the Frobenius norms
of `∂tt` and `∂θθ` of the matrix of `E` are at most `S₀ b` and `S₁ b`, and these are at most
`(1 - κ) Γ₀` and `(1 - κ) Γ₁`, where `κ < 1` bounds `((2M h₀)² + (2L h₁)²) / 8`. -/
structure BandSamples (B r N₁ : ℕ) (h₀ h₁ κ Γ₀ Γ₁ : ℝ) (S₀ S₁ : ℕ → ℝ) : Prop where
  /-- There is a band. -/
  bands : 0 < B
  /-- A band has sample cells. -/
  cells : 0 < r
  /-- There are angular sample cells. -/
  angularCells : 0 < N₁
  /-- The radial sample cells fill the quarter period. -/
  radialStep : ((B * r : ℕ) : ℝ) * h₀ = Real.pi / 2
  /-- The angular sample cells fill the quarter period. -/
  angularStep : (N₁ : ℝ) * h₁ = Real.pi / 2
  /-- `κ` bounds the factor of the cell estimate (7.1) with Bernstein's inequality on a sample
  cell. -/
  factor : ((2 * M * h₀) ^ 2 + (2 * L * h₁) ^ 2) / 8 ≤ κ
  /-- The factor is below `1`. -/
  factor_lt : κ < 1
  /-- The bounds of `∂tt` are nonnegative. -/
  nonneg₀ : ∀ b < B, 0 ≤ S₀ b
  /-- The bounds of `∂θθ` are nonnegative. -/
  nonneg₁ : ∀ b < B, 0 ≤ S₁ b
  /-- The Frobenius norm of `∂tt` at the sample nodes of a band. -/
  radial : ∀ b < B, ∀ i ≤ r, ∀ j ≤ N₁, ∑ i', ∑ j',
    E.radialSecond.normalizedMatrix (((b * r + i : ℕ) : ℝ) * h₀) (j * h₁) i' j' ^ 2 ≤ S₀ b ^ 2
  /-- The Frobenius norm of `∂θθ` at the sample nodes of a band. -/
  angular : ∀ b < B, ∀ i ≤ r, ∀ j ≤ N₁, ∑ i', ∑ j',
    E.angularSecond.normalizedMatrix (((b * r + i : ℕ) : ℝ) * h₀) (j * h₁) i' j' ^ 2 ≤ S₁ b ^ 2
  /-- The bounds of `∂tt` against the global bound. -/
  global₀ : ∀ b < B, S₀ b ≤ (1 - κ) * Γ₀
  /-- The bounds of `∂θθ` against the global bound. -/
  global₁ : ∀ b < B, S₁ b ≤ (1 - κ) * Γ₁

variable {E} in
/-- The band of a point `t`, with the steps of its grid and the bounds of the Frobenius norms of
the second derivatives on it. -/
private theorem BandSamples.exists_band_bounds {B r N₁ : ℕ} {h₀ h₁ κ Γ₀ Γ₁ : ℝ}
    {S₀ S₁ : ℕ → ℝ} (hs : E.BandSamples B r N₁ h₀ h₁ κ Γ₀ Γ₁ S₀ S₁)
    {n nθ : ℕ → ℕ} (hn : ∀ b < B, 0 < n b) (hnθ : ∀ b < B, 0 < nθ b) {t : ℝ}
    (ht : t ∈ Icc 0 (Real.pi / 2)) :
    ∃ b < B, 0 < r * h₀ / n b ∧ 0 < Real.pi / 2 / nθ b ∧ 0 ≤ S₀ b + κ * Γ₀ ∧
      0 ≤ S₁ b + κ * Γ₁ ∧
      t ∈ Icc ((b : ℝ) * (r * h₀)) (b * (r * h₀) + n b * (r * h₀ / n b)) ∧
      (∀ s ∈ Icc ((b : ℝ) * (r * h₀)) (b * (r * h₀) + n b * (r * h₀ / n b)),
        ∀ θ' ∈ Icc (0 : ℝ) (0 + nθ b * (Real.pi / 2 / nθ b)),
          ∑ i, ∑ j, E.radialSecond.normalizedMatrix s θ' i j ^ 2 ≤ (S₀ b + κ * Γ₀) ^ 2) ∧
      ∀ s ∈ Icc ((b : ℝ) * (r * h₀)) (b * (r * h₀) + n b * (r * h₀ / n b)),
        ∀ θ' ∈ Icc (0 : ℝ) (0 + nθ b * (Real.pi / 2 / nθ b)),
          ∑ i, ∑ j, E.angularSecond.normalizedMatrix s θ' i j ^ 2 ≤ (S₁ b + κ * Γ₁) ^ 2 := by
  obtain ⟨hB, hr, hN₁, hh₀, hh₁, hκ, hκ1, hS₀, hS₁, hT, hΘ, hΓ₀, hΓ₁⟩ := hs
  have hpos₀ : 0 < h₀ := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (B * r)) (not_lt.mp h)
    linarith [Real.pi_pos]
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hw : 0 < (r : ℝ) * h₀ := mul_pos hr' hpos₀
  have hΓ₀0 : 0 ≤ Γ₀ :=
    nonneg_of_mul_nonneg_right ((hS₀ 0 hB).trans (hΓ₀ 0 hB)) (sub_pos.mpr hκ1)
  have hΓ₁0 : 0 ≤ Γ₁ :=
    nonneg_of_mul_nonneg_right ((hS₁ 0 hB).trans (hΓ₁ 0 hB)) (sub_pos.mpr hκ1)
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  have hBw : (0 : ℝ) + B * (r * h₀) = Real.pi / 2 := by
    rw [zero_add, ← hh₀]
    push_cast
    ring
  obtain ⟨b, hb, htb⟩ := exists_uniform_cell (x₀ := 0) (x := t) hB hw (by rw [hBw]; exact ht)
  have hnb : (0 : ℝ) < n b := Nat.cast_pos.mpr (hn b hb)
  have hnθb : (0 : ℝ) < nθ b := Nat.cast_pos.mpr (hnθ b hb)
  have e : (n b : ℝ) * (r * h₀ / n b) = r * h₀ := mul_div_cancel₀ _ hnb.ne'
  have eθ : (nθ b : ℝ) * (Real.pi / 2 / nθ b) = Real.pi / 2 := mul_div_cancel₀ _ hnθb.ne'
  refine ⟨b, hb, div_pos hw hnb, div_pos (by positivity) hnθb,
    add_nonneg (hS₀ b hb) (mul_nonneg hκ0 hΓ₀0), add_nonneg (hS₁ b hb) (mul_nonneg hκ0 hΓ₁0),
    ?_, fun s hs θ' hθ' ↦ ?_, fun s hs θ' hθ' ↦ ?_⟩
  · rw [e]
    exact ⟨by linarith [htb.1], by linarith [htb.2]⟩
  · rw [e] at hs
    rw [zero_add, eθ] at hθ'
    exact E.radialSecond.frobenius_le_of_band_samples hB hr hN₁ hh₀ hh₁ hκ hκ1 hS₀ hT hΓ₀ hb hs
      hθ'
  · rw [e] at hs
    rw [zero_add, eθ] at hθ'
    exact E.angularSecond.frobenius_le_of_band_samples hB hr hN₁ hh₀ hh₁ hκ hκ1 hS₁ hΘ hΓ₁ hb hs
      hθ'

variable {E} in
/-- **The estimate of Section 7.4 on radial bands** (Hou, Wang and Yang, pp. 67-68). Let the
second derivatives be sampled as in `BandSamples`, and let every band `b` have a grid of `n(b)`
by `nθ(b)` cells with the steps `k₀ = r h₀ / n(b)` and `k₁ = (π/2) / nθ(b)`. Every point
`(t, θ)` of the quarter square lies in a band `b` with the following two properties, where
`a = ((S₀(b) + κ Γ₀) k₀² + (S₁(b) + κ Γ₁) k₁²) / 8` is the interpolation allowance of the band.

* If `m |x|² ≤ xᵀ Q x` at the nodes `(b r h₀ + i k₀, j k₁)`, `i ≤ n(b)`, `j ≤ nθ(b)`, of the
  grid of the band and `m₀ ≤ m - a`, then `m₀ |x|² ≤ xᵀ Q(t, θ) x`.
* If `xᵀ Q x ≤ m |x|²` at these nodes and `m + a ≤ m₀`, then `xᵀ Q(t, θ) x ≤ m₀ |x|²`.

The paper prints `λmax(Q) ≤ max λmax(Q_{i,j}) + (hs² Dss + hθ² Dθθ) / 8` (p. 67) and applies
"the same additive matrix interpolation estimate" from below (p. 68). Here the grid and the
bounds `Dss`, `Dθθ` are those of the band. -/
theorem BandSamples.exists_band {B r N₁ : ℕ} {h₀ h₁ κ Γ₀ Γ₁ : ℝ} {S₀ S₁ : ℕ → ℝ}
    (hs : E.BandSamples B r N₁ h₀ h₁ κ Γ₀ Γ₁ S₀ S₁) {n nθ : ℕ → ℕ} (hn : ∀ b < B, 0 < n b)
    (hnθ : ∀ b < B, 0 < nθ b) (x : Fin 3 → ℝ) {t θ : ℝ} (ht : t ∈ Icc 0 (Real.pi / 2))
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    ∃ b < B,
      (∀ m m₀ : ℝ, m₀ ≤ m - ((S₀ b + κ * Γ₀) * (r * h₀ / n b) ^ 2 +
          (S₁ b + κ * Γ₁) * (Real.pi / 2 / nθ b) ^ 2) / 8 →
        (∀ i ≤ n b, ∀ j ≤ nθ b, m * (x ⬝ᵥ x) ≤
          x ⬝ᵥ E.normalizedMatrix ((b : ℝ) * (r * h₀) + i * (r * h₀ / n b))
            (j * (Real.pi / 2 / nθ b)) *ᵥ x) →
        m₀ * (x ⬝ᵥ x) ≤ x ⬝ᵥ E.normalizedMatrix t θ *ᵥ x) ∧
      ∀ m m₀ : ℝ, m + ((S₀ b + κ * Γ₀) * (r * h₀ / n b) ^ 2 +
          (S₁ b + κ * Γ₁) * (Real.pi / 2 / nθ b) ^ 2) / 8 ≤ m₀ →
        (∀ i ≤ n b, ∀ j ≤ nθ b,
          x ⬝ᵥ E.normalizedMatrix ((b : ℝ) * (r * h₀) + i * (r * h₀ / n b))
            (j * (Real.pi / 2 / nθ b)) *ᵥ x ≤ m * (x ⬝ᵥ x)) →
        x ⬝ᵥ E.normalizedMatrix t θ *ᵥ x ≤ m₀ * (x ⬝ᵥ x) := by
  obtain ⟨b, hb, hk₀, hk₁, hD₀, hD₁, htb, hTb, hΘb⟩ := hs.exists_band_bounds hn hnθ ht
  have eθ : (0 : ℝ) + nθ b * (Real.pi / 2 / nθ b) = Real.pi / 2 := by
    rw [zero_add, mul_div_cancel₀ _ (Nat.cast_pos.mpr (hnθ b hb)).ne']
  have hxx : 0 ≤ x ⬝ᵥ x := by
    rw [← CAS.Analysis.Matrix.sum_sq_eq_dotProduct]
    exact sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨b, hb, fun m m₀ hm hv ↦ ?_, fun m m₀ hm hv ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right hm hxx).trans
      (E.trigMatrix.le_dotProduct_mulVec_of_grid (hn b hb) (hnθ b hb) hk₀ hk₁ hD₀ hD₁ hTb hΘb x
        (fun i hi j hj ↦ by simpa only [zero_add] using hv i hi j hj) htb (by rwa [eθ]))
  · exact (E.trigMatrix.dotProduct_mulVec_le_of_grid (hn b hb) (hnθ b hb) hk₀ hk₁ hD₀ hD₁ hTb
      hΘb x (fun i hi j hj ↦ by simpa only [zero_add] using hv i hi j hj) htb
      (by rwa [eθ])).trans (mul_le_mul_of_nonneg_right hm hxx)

/-! ### From the quarter square to the field on `ℝ³` -/

/-- The reflection at the equator conjugates the matrix by the signs `d`:
`S(t, π - θ) = D S(t, θ) D` with `D = diag(d)`, `dᵢ = ±1`. -/
def EquatorSigns (d : Fin 3 → ℝ) : Prop :=
  (∀ i, d i ^ 2 = 1) ∧ ∀ t θ i j,
    E.normalizedMatrix t (Real.pi - θ) i j = d i * d j * E.normalizedMatrix t θ i j

/-- Let the radial families vanish at `t = π/2`, let the reflection at the equator conjugate
the matrix by the signs `d`, and let `0 < R₀`. At a radius `ρ ≥ 0` and a polar angle in
`[0, π]` the matrix of the field is zero, or its quadratic form at `w` is the form of the matrix
at a point of the quarter square, at a vector with the same norm. -/
theorem exists_quadrant_form (hdir : E.RadialDirichlet) {R₀ : ℝ} (hR : 0 < R₀) {d : Fin 3 → ℝ}
    (hd : E.EquatorSigns d) {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ : θ ∈ Icc 0 Real.pi) (w : Fin 3 → ℝ) :
    E.matrix R₀ ρ θ = 0 ∨ ∃ t ∈ Icc 0 (Real.pi / 2), ∃ θ' ∈ Icc 0 (Real.pi / 2),
      ∃ y : Fin 3 → ℝ, y ⬝ᵥ y = w ⬝ᵥ w ∧
        w ⬝ᵥ E.matrix R₀ ρ θ *ᵥ w = y ⬝ᵥ E.normalizedMatrix t θ' *ᵥ y := by
  rcases le_or_gt R₀ ρ with hρR | hρR
  · exact Or.inl (E.matrix_eq_zero_of_le hdir hR hρR θ)
  right
  have ht : Real.pi * ρ / (2 * R₀) ∈ Icc 0 (Real.pi / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  rw [E.matrix_eq_normalizedMatrix hρR.le]
  rcases le_or_gt θ (Real.pi / 2) with hθ2 | hθ2
  · exact ⟨_, ht, θ, ⟨hθ.1, hθ2⟩, w, rfl, rfl⟩
  · refine ⟨_, ht, Real.pi - θ, ⟨by linarith [hθ.2], by linarith⟩, fun i ↦ d i * w i, ?_, ?_⟩
    · rw [← CAS.Analysis.Matrix.sum_sq_eq_dotProduct, ← CAS.Analysis.Matrix.sum_sq_eq_dotProduct]
      exact sum_congr rfl fun i _ ↦ by rw [mul_pow, hd.1 i, one_mul]
    · rw [← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec,
        ← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      have h := hd.2 (Real.pi * ρ / (2 * R₀)) (Real.pi - θ) i j
      rw [sub_sub_cancel] at h
      rw [h]
      ring

/-- **A positive semidefinite matrix on the quarter square is a positive semidefinite field on
`ℝ³`.** Let the radial families vanish at `t = π/2` and let the reflection at the equator act by
signs. If `0 ≤ yᵀ S(t, θ) y` for `(t, θ) ∈ [0, π/2]²`, then `⟪Q(x) v, v⟫ ≥ 0` at every point `x`,
for the field `Q` of radius `R₀`. -/
theorem inner_operator_nonneg (hdir : E.RadialDirichlet) {R₀ : ℝ} (hR : 0 < R₀)
    {d : Fin 3 → ℝ} (hd : E.EquatorSigns d)
    (h : ∀ t ∈ Icc 0 (Real.pi / 2), ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ y : Fin 3 → ℝ,
      0 ≤ y ⬝ᵥ E.normalizedMatrix t θ *ᵥ y) (x v : ℝ^3) : 0 ≤ ⟪E.operator R₀ x v, v⟫ := by
  rw [operator, inner_matrixInFrame]
  rcases E.exists_quadrant_form hdir hR hd (θ := polarAngle x) (norm_nonneg x)
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    ((frameBasis (polarAngle x) (azimuthalAngle x)).repr v) with h0 | ⟨t, ht, θ, hθ, y, -, hy⟩
  · rw [h0, zero_mulVec, dotProduct_zero]
  · rw [hy]
    exact h t ht θ hθ y

/-- **An upper bound of the form on the quarter square bounds the field on `ℝ³`.** Under the
hypotheses of `inner_operator_nonneg` on the families, if `yᵀ S(t, θ) y ≤ Λ |y|²` for
`(t, θ) ∈ [0, π/2]²` and `Λ ≥ 0`, then `⟪Q(x) v, v⟫ ≤ Λ |v|²` at every point `x`. -/
theorem inner_operator_le (hdir : E.RadialDirichlet) {R₀ : ℝ} (hR : 0 < R₀) {d : Fin 3 → ℝ}
    (hd : E.EquatorSigns d) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ t ∈ Icc 0 (Real.pi / 2), ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ y : Fin 3 → ℝ,
      y ⬝ᵥ E.normalizedMatrix t θ *ᵥ y ≤ Λ * (y ⬝ᵥ y)) (x v : ℝ^3) :
    ⟪E.operator R₀ x v, v⟫ ≤ Λ * ‖v‖ ^ 2 := by
  rw [operator, inner_matrixInFrame]
  rcases E.exists_quadrant_form hdir hR hd (θ := polarAngle x) (norm_nonneg x)
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    ((frameBasis (polarAngle x) (azimuthalAngle x)).repr v) with h0 | ⟨t, ht, θ, hθ, y, hyy, hy⟩
  · rw [h0, zero_mulVec, dotProduct_zero]
    positivity
  · rw [hy, ← dotProduct_frameBasis_repr_self (polarAngle x) (azimuthalAngle x) v, ← hyy]
    exact h t ht θ hθ y

end Expansion

end NavierStokes.Nonuniqueness.Exact
