/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.BoundaryEquations
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.SphericalBessel.ZeroSequence
public import PDE.Fluid.Stokes.Ball.MeridionalRoots
public import PDE.Fluid.Stokes.Ball.AzimuthalRoots

/-!
# Lemma 5: one root of (6.3) and of (6.4) between consecutive breakpoints

## Motivation

The spectral basis of Hou, Wang and Yang keeps every ball mode whose root is below `100`. How do
we know that a search has found all of these roots? Lemma 5 (arXiv:2509.25116v3, p. 63) answers:
between two consecutive zeros of `J_{l+1/2}` there is exactly one root of (6.3), the same holds
for (6.4) once `γ = √(l(l-1)(l+2))` is added to the zeros, and the first roots are bounded
below.

## The idea

For (6.3), whose left side is `√(2r/π) r j_l'(r)`, Rolle's theorem gives a root between two
zeros of `j_l`, and at a root the derivative has the sign of `(l(l+1) - r²) j_l(r)`, which does
not change on an interval without zeros of `j_l` beyond `√(l(l+1))`. So there is no second root.
For (6.4) the paper divides by `J_{l+1/2}` and by `r² - γ²` and studies
`F_l = R_l - 3/2 + T_l`, which tends to `+∞` and `-∞` at the two ends of each interval and has
`F_l' = -k Q_l(k²) / (k² - γ²)²` at a zero, with a cubic `Q_l` that is positive beyond its root
`s_l`. LeanPDE runs the same argument for the left side of (6.4) itself, which has no poles: it
changes sign across each interval, and at a zero its derivative times `r² - γ²` is
`j_l(r) Q_l(r²)`. This also covers a zero of `J_{l+1/2}` at `γ`, which the paper excludes, and it
shows that `√s_l` and `√(l(l+1))` are never roots, which the paper assumes.

## Main results

All of them hold for every degree `l ≥ 1` (scope: all).

* `existsUnique_root63`, `existsUnique_root64`: one root of (6.3) between consecutive zeros of
  `J_{l+1/2}` on `[0, ∞)`, and one root of (6.4) between consecutive breakpoints.
* `existsUnique_rootPolynomial_root`: `Q_l` has exactly one positive root `s_l`.
* `sqrt_lt_of_lhs64_eq_zero`, `tBound_lt_of_lhs63_eq_zero`: every positive root of (6.4) exceeds
  `√s_l`, and every positive root of (6.3) exceeds `√(l(l+1))`.
* `lhs64_sqrt_ne_zero`, `lhs63_tBound_ne_zero`: the two hypotheses of the lemma always hold.
* `meridionalEquation_eq_mul_meridionalQuotient`,
  `meridionalEquation_eq_zero_iff_meridionalQuotient`, `azimuthalEquation_eq_mul_besselDerivRatio`:
  the paper's `R_l`, `T_l`, `F_l`, and (6.4) in the form `F_l(k) = 0`.
* `hasDerivAt_besselDerivRatio`, `hasDerivAt_meridionalRational`,
  `hasDerivAt_meridionalQuotient_of_eq_zero`: the printed formulas for `R_l'`, `T_l'` and for `F_l'`
  at a zero of `F_l` (p. 78).
* `exists_strictMono_range_eq_besselZeros`, `exists_strictMono_range_eq_breakpoints`: the
  sequences `β_{l,j}` and `β̃_{l,j}` of the statement exist.
* `existsUnique_root_mem_Ioo_succ`: the lemma as printed, for sequences that list the zeros and the
  breakpoints.

## Relations

`existsUnique_root63` and `existsUnique_root64` are
`PDE.Fluid.Stokes.Ball.existsUnique_azimuthal_root_of_consecutive` and
`existsUnique_meridional_root_of_consecutive`, moved to the printed equations by
`lhs63_eq_zero_iff` and `lhs64_eq_zero_iff` of the module `BoundaryEquations`. The cubic is
LeanPDE's `meridionalRootPolynomial`. `existsUnique_root_mem_Ioo_succ` is a corollary of the two
results for consecutive breakpoints, and the existence of the sequences comes from
`Set.exists_strictMono_range_eq` with `infinite_sphericalBesselJ_zeros` and
`finite_sphericalBesselJ_zeros_inter_Iic` (staged in `SphericalBessel/ZeroSequence`). The
derivative of `R_l` comes from the two recurrences `Real.hasDerivAt_besselJ` and
`Real.hasDerivAt_besselJ_sub_one`. The module `RootTable` of this folder has the roots below
`100` degree by degree.

## What stays open

The limits `±∞` of `F_l` at the breakpoints and its expansion at `0` (p. 78) have no separate
statement: in LeanPDE's proof they are the signs of the pole-free function at the breakpoints.
The printed derivative formulas are proved, but the lemma does not go through them. That `γ` is
not a zero of `J_{l+1/2}` is not proved for every `l`; no statement here needs it.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Lemma 5, p. 63; its proof,
  pp. 77-79.
-/

@[expose] public noncomputable section

open Set Real PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball

namespace NavierStokes.Nonuniqueness.Exact.Ball

/-! ### The objects of the statement -/

/-- The zeros `0 = β_{l,0} < β_{l,1} < ⋯` of `J_{l+1/2}` on `[0, ∞)` (Lemma 5, v3 p. 63), as a
set. -/
def besselZeros (l : ℕ) : Set ℝ :=
  {k | 0 ≤ k ∧ besselJ (l + 1 / 2) k = 0}

/-- `γ = √(l (l - 1) (l + 2))` of Lemma 5 (v3, p. 63). -/
def gamma (l : ℕ) : ℝ :=
  √(l * (l - 1) * (l + 2))

/-- `t_l = √(l (l + 1))` of Lemma 5 (v3, p. 63). -/
def tBound (l : ℕ) : ℝ :=
  √(l * (l + 1))

/-- The breakpoints `β̃_{l,j}` of Lemma 5 (v3, p. 63), as a set: the zeros of `J_{l+1/2}` on
`[0, ∞)` together with `γ`. For `l = 1` the point `γ = 0` is already among the zeros, which is
the paper's `β̃_{1,j} = β_{1,j}`. -/
def breakpoints (l : ℕ) : Set ℝ :=
  besselZeros l ∪ {gamma l}

/-- `0` is a zero of `J_{l+1/2}`: the `β_{l,0}` of Lemma 5. -/
theorem zero_mem_besselZeros (l : ℕ) : (0 : ℝ) ∈ besselZeros l :=
  ⟨le_rfl, by rw [besselJ_add_half l le_rfl]; simp⟩

/-- A point `k > 0` is a zero of `J_{l+1/2}` exactly when it is a zero of `j_l`. -/
theorem mem_besselZeros_iff_of_pos (l : ℕ) {k : ℝ} (hk : 0 < k) :
    k ∈ besselZeros l ↔ sphericalBesselJ l k = 0 := by
  change 0 ≤ k ∧ besselJ (l + 1 / 2) k = 0 ↔ _
  rw [besselJ_add_half_eq_zero_iff l hk, and_iff_right hk.le]

/-- For `l ≥ 1` every zero of `J_{l+1/2}` on `[0, ∞)` is a zero of `j_l`. -/
theorem sphericalBesselJ_eq_zero_of_mem_besselZeros {l : ℕ} (hl : 1 ≤ l) {k : ℝ}
    (hk : k ∈ besselZeros l) : sphericalBesselJ l k = 0 := by
  rcases hk.1.eq_or_lt with rfl | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
    exact sphericalBesselJ_succ_zero m
  · exact (mem_besselZeros_iff_of_pos l h).mp hk

/-- `l (l - 1) (l + 2) ≥ 0` for every natural number `l`. -/
theorem gamma_sq_nonneg (l : ℕ) : (0 : ℝ) ≤ l * (l - 1) * (l + 2) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

/-- `γ² = l (l - 1) (l + 2)`. -/
theorem gamma_sq (l : ℕ) : gamma l ^ 2 = l * (l - 1) * (l + 2) :=
  Real.sq_sqrt (gamma_sq_nonneg l)

/-- A point `x ≥ 0` with `x² = l (l - 1) (l + 2)` is `γ`. -/
theorem eq_gamma_of_sq_eq {l : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 = l * (l - 1) * (l + 2)) :
    x = gamma l := by
  rw [gamma, ← h, Real.sqrt_sq hx]

/-- Every breakpoint is nonnegative. -/
theorem nonneg_of_mem_breakpoints {l : ℕ} {x : ℝ} (hx : x ∈ breakpoints l) : 0 ≤ x := by
  rcases hx with hx | rfl
  · exact hx.1
  · exact Real.sqrt_nonneg _

/-- For `l ≥ 1` a breakpoint is a zero of `j_l` or a point with `x² = l (l - 1) (l + 2)`. -/
theorem sphericalBesselJ_eq_zero_or_sq_eq_of_mem_breakpoints {l : ℕ} (hl : 1 ≤ l) {x : ℝ}
    (hx : x ∈ breakpoints l) : sphericalBesselJ l x = 0 ∨ x ^ 2 = l * (l - 1) * (l + 2) := by
  rcases hx with hx | rfl
  · exact Or.inl (sphericalBesselJ_eq_zero_of_mem_besselZeros hl hx)
  · exact Or.inr (gamma_sq l)

/-! ### One root between consecutive breakpoints -/

/-- **Lemma 5, part 2, between any two consecutive zeros** (v3, p. 63). For `l ≥ 1`, if `a < b`
are zeros of `J_{l+1/2}` on `[0, ∞)` with no zero between them, then (6.3) has exactly one root
in `(a, b)`. The proof is the paper's "similar but simpler argument" (p. 79), in LeanPDE's
`existsUnique_azimuthal_root_of_consecutive`: Rolle's theorem for `j_l` gives a root, and at a
root the derivative of `r j_l'(r)` has the sign of `(l(l+1) - r²) j_l(r)`, which is constant on
`(a, b)` beyond `√(l(l+1))`. -/
theorem existsUnique_root63 {l : ℕ} (hl : 1 ≤ l) {a b : ℝ} (hab : a < b)
    (ha : a ∈ besselZeros l) (hb : b ∈ besselZeros l)
    (hne : ∀ x ∈ Ioo a b, x ∉ besselZeros l) : ∃! r, r ∈ Ioo a b ∧ lhs63 l r = 0 :=
  (existsUnique_congr fun _ ↦ and_congr_right fun hr ↦
    lhs63_eq_zero_iff l (ha.1.trans_lt hr.1)).mpr <|
    existsUnique_azimuthal_root_of_consecutive ha.1 hab
      (sphericalBesselJ_eq_zero_of_mem_besselZeros hl ha)
      (sphericalBesselJ_eq_zero_of_mem_besselZeros hl hb) fun x hx h ↦
      hne x hx ((mem_besselZeros_iff_of_pos l (ha.1.trans_lt hx.1)).mpr h)

/-- **Lemma 5, part 1, between any two consecutive breakpoints** (v3, p. 63). For `l ≥ 1`, if
`a < b` are breakpoints (zeros of `J_{l+1/2}` on `[0, ∞)`, or `γ`) with no breakpoint between
them, then (6.4) has exactly one root in `(a, b)`. The lemma assumes that `γ` is not a zero of
`J_{l+1/2}`; this statement does not. The proof is the paper's (pp. 77-79), in LeanPDE's
`existsUnique_meridional_root_of_consecutive`, written for the function
`f = ((l-1)(2l+1) - r²) r j_l + (r² - γ²) j_{l+1}`, a nonzero multiple of the left side of (6.4)
without the poles of the paper's `F_l`: `f` changes sign across `(a, b)`, and at a zero
`f'(r) (r² - γ²) = j_l(r) Q_l(r²)` with `Q_l(r²) > 0`, so all zeros cross in one direction. -/
theorem existsUnique_root64 {l : ℕ} (hl : 1 ≤ l) {a b : ℝ} (hab : a < b)
    (ha : a ∈ breakpoints l) (hb : b ∈ breakpoints l)
    (hne : ∀ x ∈ Ioo a b, x ∉ breakpoints l) : ∃! r, r ∈ Ioo a b ∧ lhs64 l r = 0 := by
  have ha0 := nonneg_of_mem_breakpoints ha
  refine (existsUnique_congr fun _ ↦ and_congr_right fun hr ↦
    lhs64_eq_zero_iff l (ha0.trans_lt hr.1)).mpr <|
    existsUnique_meridional_root_of_consecutive hl ha0 hab
      (Or.inr (sphericalBesselJ_eq_zero_or_sq_eq_of_mem_breakpoints hl ha))
      (sphericalBesselJ_eq_zero_or_sq_eq_of_mem_breakpoints hl hb) (fun x hx h ↦ ?_)
      fun x hx h ↦ ?_
  · exact hne x hx (Or.inl ((mem_besselZeros_iff_of_pos l (ha0.trans_lt hx.1)).mpr h))
  · exact hne x hx (Or.inr (eq_gamma_of_sq_eq (ha0.trans hx.1.le) h))

/-! ### The cubic and the lower bounds -/

/-- **The root `s_l` of Lemma 5** (v3, p. 63): for `l ≥ 1` the cubic
`Q_l(s) = s³ - 4l² s² + l(l-1)(6l² + 11l + 7) s - 3l(l-1)²(l+1)²(l+2)` has exactly one positive
root. For `l ≥ 2` it is strictly increasing with `Q_l(0) < 0` (the paper's `Q_l' > 0`, p. 78);
for `l = 1` it is `s²(s - 4)`, with the positive root `4`. -/
theorem existsUnique_rootPolynomial_root {l : ℕ} (hl : 1 ≤ l) :
    ∃! s : ℝ, 0 < s ∧ meridionalRootPolynomial l s = 0 := by
  rcases hl.eq_or_lt with rfl | hl
  · refine ⟨4, ⟨by norm_num, by rw [meridionalRootPolynomial_one]; norm_num⟩, fun s hs ↦ ?_⟩
    have h := hs.2
    rw [meridionalRootPolynomial_one] at h
    linarith [(mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hs.1.ne')]
  · obtain ⟨s, hs, -, hQ⟩ := exists_meridionalRootPolynomial_eq_zero hl
    exact ⟨s, ⟨hs, hQ⟩, fun t ht ↦
      (meridionalRootPolynomial_strictMono hl).injective (ht.2.trans hQ.symm)⟩

/-- **Lemma 5, part 3, for (6.4), strictly** (v3, p. 63): for `l ≥ 1` every positive root `r` of
(6.4) satisfies `r > √s_l`, where `s_l` is the positive root of `Q_l`. -/
theorem sqrt_lt_of_lhs64_eq_zero {l : ℕ} (hl : 1 ≤ l) {s r : ℝ}
    (hQ : meridionalRootPolynomial l s = 0) (hr : 0 < r) (h : lhs64 l r = 0) : √s < r := by
  rw [Real.sqrt_lt' hr]
  by_contra hle
  have hpos : 0 < meridionalRootPolynomial l (r ^ 2) := by
    by_contra hnp
    exact boundaryFunction_meridional_ne_zero_of_rootPolynomial_nonpos hl hr (not_lt.mp hnp)
      ((lhs64_eq_zero_iff l hr).mp h)
  exact (meridionalRootPolynomial_pos_of_le hl (not_lt.mp hle) hpos).ne' hQ

/-- **Lemma 5, part 3, for (6.3), strictly** (v3, p. 63): every positive root `r` of (6.3)
satisfies `r > t_l = √(l (l + 1))`. -/
theorem tBound_lt_of_lhs63_eq_zero {l : ℕ} {r : ℝ} (hr : 0 < r) (h : lhs63 l r = 0) :
    tBound l < r := by
  rw [tBound, Real.sqrt_lt' hr]
  exact lt_sq_of_azimuthalBoundaryJ_eq_zero hr
    ((boundaryFunction_azimuthal_eq_zero_iff hr).mp ((lhs63_eq_zero_iff l hr).mp h))

/-- The first hypothesis of Lemma 5 always holds: for `l ≥ 1`, `√s_l` is not a root of (6.4).
The paper assumes it (p. 63) and says "We verify that `F_l(√s_l) ≠ 0`" (p. 79). -/
theorem lhs64_sqrt_ne_zero {l : ℕ} (hl : 1 ≤ l) {s : ℝ} (hs : 0 < s)
    (hQ : meridionalRootPolynomial l s = 0) : lhs64 l (√s) ≠ 0 := fun h ↦
  (sqrt_lt_of_lhs64_eq_zero hl hQ (Real.sqrt_pos.mpr hs) h).false

/-- The second hypothesis of Lemma 5 always holds: for `l ≥ 1`, `t_l = √(l (l + 1))` is not a
root of (6.3). The paper assumes it (p. 63). -/
theorem lhs63_tBound_ne_zero {l : ℕ} (hl : 1 ≤ l) : lhs63 l (tBound l) ≠ 0 := fun h ↦
  (tBound_lt_of_lhs63_eq_zero (Real.sqrt_pos.mpr (by positivity)) h).false

/-! ### The functions `R_l`, `T_l` and `F_l` of the paper's proof -/

/-- `R_l(k) = k J'_{l+1/2}(k) / J_{l+1/2}(k)` of the proof of Lemma 5 (v3, p. 78). -/
def besselDerivRatio (l : ℕ) (k : ℝ) : ℝ :=
  k * deriv (besselJ (l + 1 / 2)) k / besselJ (l + 1 / 2) k

/-- `T_l(k) = (k² - l(l-1)) (k² - (l-1)(l+2)) / (k² - l(l-1)(l+2))` of the proof of Lemma 5
(v3, p. 78). -/
def meridionalRational (l : ℕ) (k : ℝ) : ℝ :=
  (k ^ 2 - l * (l - 1)) * (k ^ 2 - (l - 1) * (l + 2)) / (k ^ 2 - l * (l - 1) * (l + 2))

/-- `F_l(k) = R_l(k) - 3/2 + T_l(k)` of the proof of Lemma 5 (v3, p. 78). -/
def meridionalQuotient (l : ℕ) (k : ℝ) : ℝ :=
  besselDerivRatio l k - 3 / 2 + meridionalRational l k

/-- **Equation (6.4) in the form `F_l(k) = 0`** (v3, p. 77): for `k > 0` away from the zeros of
`J_{l+1/2}` and from `γ`, the left side of (6.4) is `(k² - l(l-1)(l+2)) j̃_l(k) F_l(k)`. -/
theorem meridionalEquation_eq_mul_meridionalQuotient (l : ℕ) {k : ℝ} (hk : 0 < k)
    (hJ : besselJ (l + 1 / 2) k ≠ 0) (hγ : k ^ 2 ≠ l * (l - 1) * (l + 2)) :
    lhs64 l k = (k ^ 2 - l * (l - 1) * (l + 2)) * jTilde l k * meridionalQuotient l k := by
  have hγ' : k ^ 2 - l * (l - 1) * (l + 2) ≠ 0 := sub_ne_zero.mpr hγ
  have hP := (Real.rpow_pos_of_pos hk (3 / 2)).ne'
  rw [lhs64, (hasDerivAt_jTilde l hk).deriv, meridionalQuotient, besselDerivRatio,
      meridionalRational,
    (hasDerivAt_besselJ _ hk).deriv, show (l : ℝ) + 1 / 2 + 1 = l + 3 / 2 by ring, jTilde]
  generalize besselJ (l + 1 / 2) k = J at hJ ⊢
  generalize besselJ (l + 3 / 2) k = Jp
  generalize k ^ (3 / 2 : ℝ) = P at hP ⊢
  field_simp
  ring

/-- For `k > 0` away from the zeros of `J_{l+1/2}` and from `γ`, (6.4) holds at `k` exactly when
`F_l(k) = 0`: the form in which the paper proves Lemma 5 (v3, p. 77). -/
theorem meridionalEquation_eq_zero_iff_meridionalQuotient (l : ℕ) {k : ℝ} (hk : 0 < k)
    (hJ : besselJ (l + 1 / 2) k ≠ 0) (hγ : k ^ 2 ≠ l * (l - 1) * (l + 2)) :
    lhs64 l k = 0 ↔ meridionalQuotient l k = 0 := by
  rw [meridionalEquation_eq_mul_meridionalQuotient l hk hJ hγ, mul_eq_zero, or_iff_right]
  exact mul_ne_zero (sub_ne_zero.mpr hγ)
    (div_ne_zero hJ (Real.rpow_pos_of_pos hk _).ne')

/-- **Equation (6.3) in the form `R_l(k) - 1/2 = 0`** (v3, p. 79, "a similar but simpler
argument"): for `k > 0` away from the zeros of `J_{l+1/2}`, the left side of (6.3) is
`J_{l+1/2}(k) (R_l(k) - 1/2)`. -/
theorem azimuthalEquation_eq_mul_besselDerivRatio (l : ℕ) {k : ℝ} (hJ : besselJ (l + 1 / 2) k ≠ 0) :
    lhs63 l k = besselJ (l + 1 / 2) k * (besselDerivRatio l k - 1 / 2) := by
  rw [lhs63, besselDerivRatio, mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hJ]
  ring

/-! ### The derivatives of `R_l`, `T_l` and `F_l` -/

/-- **`R_l'`** of the proof of Lemma 5 (v3, p. 78): where `J_{l+1/2}(k) ≠ 0`, `k > 0`,
`R_l'(k) = -(R_l(k)² + k² - (l + 1/2)²) / k`. This is Bessel's equation as a Riccati equation
for the logarithmic derivative. -/
theorem hasDerivAt_besselDerivRatio (l : ℕ) {k : ℝ} (hk : 0 < k) (hJ : besselJ (l + 1 / 2) k ≠ 0) :
    HasDerivAt (besselDerivRatio l)
        (-(besselDerivRatio l k ^ 2 + k ^ 2 - ((l : ℝ) + 1 / 2) ^ 2) / k) k := by
  have hJd := hasDerivAt_besselJ ((l : ℝ) + 1 / 2) hk
  have hJp := hasDerivAt_besselJ_sub_one ((l : ℝ) + 1 / 2 + 1) hk
  rw [show (l : ℝ) + 1 / 2 + 1 - 1 = l + 1 / 2 by ring] at hJp
  -- near `k`, `R_l(x) = (l + 1/2) - x J_{l+3/2}(x) / J_{l+1/2}(x)`
  have hev : besselDerivRatio l =ᶠ[nhds k] fun x ↦
      ((l : ℝ) + 1 / 2) - x * besselJ (l + 1 / 2 + 1) x / besselJ (l + 1 / 2) x := by
    have hne : ∀ᶠ x in nhds k, besselJ ((l : ℝ) + 1 / 2) x ≠ 0 :=
      hJd.continuousAt.eventually_ne hJ
    filter_upwards [hne, lt_mem_nhds hk] with x hx hx0
    rw [besselDerivRatio, (hasDerivAt_besselJ ((l : ℝ) + 1 / 2) hx0).deriv]
    have hx0' := hx0.ne'
    generalize besselJ ((l : ℝ) + 1 / 2) x = Jx at hx ⊢
    generalize besselJ ((l : ℝ) + 1 / 2 + 1) x = Jpx
    field_simp
  have hg : HasDerivAt (fun x ↦ ((l : ℝ) + 1 / 2) - x * besselJ (l + 1 / 2 + 1) x /
      besselJ (l + 1 / 2) x)
      (-(besselDerivRatio l k ^ 2 + k ^ 2 - ((l : ℝ) + 1 / 2) ^ 2) / k) k := by
    refine ((((hasDerivAt_id k).mul hJp).div hJd hJ).const_sub _).congr_deriv ?_
    rw [besselDerivRatio, hJd.deriv]
    have hk' := hk.ne'
    simp only [Pi.mul_apply, id_eq]
    generalize besselJ ((l : ℝ) + 1 / 2) k = J at hJ ⊢
    generalize besselJ ((l : ℝ) + 1 / 2 + 1) k = Jp
    field_simp
    ring
  exact hg.congr_of_eventuallyEq hev

/-- **`T_l'`** of the proof of Lemma 5 (v3, p. 78): away from `γ`,
`T_l'(k) = 2k (1 - l (l - 1)³ (l + 1)(l + 2) / (k² - l (l - 1)(l + 2))²)`. -/
theorem hasDerivAt_meridionalRational (l : ℕ) {k : ℝ} (hγ : k ^ 2 ≠ l * (l - 1) * (l + 2)) :
    HasDerivAt (meridionalRational l)
      (2 * k * (1 - l * ((l : ℝ) - 1) ^ 3 * (l + 1) * (l + 2) /
        (k ^ 2 - l * (l - 1) * (l + 2)) ^ 2)) k := by
  have hγ' : k ^ 2 - (l : ℝ) * (l - 1) * (l + 2) ≠ 0 := sub_ne_zero.mpr hγ
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * k) k := by
    simpa using hasDerivAt_pow 2 k
  have hN := ((h2.sub_const ((l : ℝ) * (l - 1))).mul (h2.sub_const (((l : ℝ) - 1) * (l + 2))))
  have hD := h2.sub_const ((l : ℝ) * (l - 1) * (l + 2))
  refine (hN.div hD hγ').congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- **`F_l'` at a zero of `F_l`** (v3, p. 78): where `F_l(k) = 0`,
`F_l'(k) = -k Q_l(k²) / (k² - l (l - 1)(l + 2))²` with the cubic `Q_l` of Lemma 5. "When
`F_l(k) = 0`, we have `R_l(k) = 3/2 - T_l(k)`", and the two derivatives combine to this. -/
theorem hasDerivAt_meridionalQuotient_of_eq_zero (l : ℕ) {k : ℝ} (hk : 0 < k)
    (hJ : besselJ (l + 1 / 2) k ≠ 0) (hγ : k ^ 2 ≠ l * (l - 1) * (l + 2))
    (hF : meridionalQuotient l k = 0) :
    HasDerivAt (meridionalQuotient l)
      (-(k * meridionalRootPolynomial l (k ^ 2)) / (k ^ 2 - l * (l - 1) * (l + 2)) ^ 2) k := by
  have hγ' : k ^ 2 - (l : ℝ) * (l - 1) * (l + 2) ≠ 0 := sub_ne_zero.mpr hγ
  have h := ((hasDerivAt_besselDerivRatio l hk hJ).sub_const (3 / 2)).add
      (hasDerivAt_meridionalRational l hγ)
  refine h.congr_deriv ?_
  have hR : besselDerivRatio l k = 3 / 2 - meridionalRational l k := by
    rw [meridionalQuotient] at hF
    linarith
  rw [hR, meridionalRational, meridionalRootPolynomial]
  have hk' := hk.ne'
  field_simp
  ring

/-! ### The sequences of the statement exist -/

/-- The zeros of `J_{l+1/2}` on `[0, ∞)` are infinitely many. -/
theorem infinite_besselZeros (l : ℕ) : (besselZeros l).Infinite := by
  refine (infinite_sphericalBesselJ_zeros l).mono ?_
  rintro x ⟨hx, hjx⟩
  exact (mem_besselZeros_iff_of_pos l hx).mpr hjx

/-- The zeros of `J_{l+1/2}` on `[0, ∞)` are finitely many below every bound. -/
theorem finite_besselZeros_inter_Iic (l : ℕ) (M : ℝ) : (besselZeros l ∩ Iic M).Finite :=
  ((finite_sphericalBesselJ_zeros_inter_Iic l M).insert 0).subset fun x hx ↦ by
    rcases hx.1.1.eq_or_lt with rfl | h
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨⟨h, (mem_besselZeros_iff_of_pos l h).mp hx.1⟩, hx.2⟩

/-- **The sequence `β_{l,j}` of Lemma 5 exists** (v3, p. 63): the zeros of `J_{l+1/2}` on
`[0, ∞)` are the range of a strictly increasing sequence, for every `l`. -/
theorem exists_strictMono_range_eq_besselZeros (l : ℕ) :
    ∃ β : ℕ → ℝ, StrictMono β ∧ range β = besselZeros l :=
  Set.exists_strictMono_range_eq (infinite_besselZeros l) (finite_besselZeros_inter_Iic l)

/-- **The sequence `β̃_{l,j}` of Lemma 5 exists** (v3, p. 63): the zeros of `J_{l+1/2}` on
`[0, ∞)` together with `γ` are the range of a strictly increasing sequence, for every `l`. -/
theorem exists_strictMono_range_eq_breakpoints (l : ℕ) :
    ∃ β : ℕ → ℝ, StrictMono β ∧ range β = breakpoints l :=
  Set.exists_strictMono_range_eq ((infinite_besselZeros l).mono subset_union_left) fun M ↦
    ((finite_besselZeros_inter_Iic l M).union (finite_singleton (gamma l))).subset fun _ hx ↦
      hx.1.elim (fun h ↦ Or.inl ⟨h, hx.2⟩) Or.inr

/-- A sequence that lists the zeros of `J_{l+1/2}` on `[0, ∞)` in increasing order starts at
`0`: the paper's `β_{l,0} = 0`. -/
theorem eq_zero_of_range_eq_besselZeros {l : ℕ} {β : ℕ → ℝ} (hβ : StrictMono β)
    (hβr : range β = besselZeros l) : β 0 = 0 := by
  obtain ⟨j, hj⟩ := hβr ▸ zero_mem_besselZeros l
  have h0 : β 0 ∈ besselZeros l := hβr ▸ mem_range_self 0
  exact le_antisymm (hj ▸ hβ.monotone (Nat.zero_le j)) h0.1

/-! ### The lemma as printed -/

/-- Between two consecutive terms of a strictly increasing sequence there is no point of its
range. -/
theorem notMem_range_of_mem_Ioo_succ {β : ℕ → ℝ} (hβ : StrictMono β) (j : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (β j) (β (j + 1))) : x ∉ range β := by
  rintro ⟨i, rfl⟩
  have h₁ := hβ.lt_iff_lt.mp hx.1
  have h₂ := hβ.lt_iff_lt.mp hx.2
  omega

/-- **Lemma 5** (v3, p. 63). Let `l ≥ 1`, let `β₀ < β₁ < ⋯` list the zeros of `J_{l+1/2}` on
`[0, ∞)` (so `β₀ = 0`), let `β̃₀ < β̃₁ < ⋯` list these zeros together with
`γ = √(l(l-1)(l+2))`, and let `s` be a root of the cubic `Q_l` (the positive root gives the
printed bound). Then

1. (6.4) has exactly one root in every interval `(β̃ⱼ, β̃ⱼ₊₁)`, `j ≥ 0`;
2. (6.3) has exactly one root in every interval `(βⱼ, βⱼ₊₁)`, `j ≥ 0`;
3. every positive root of (6.4) is at least `√s` and every positive root of (6.3) is at least
   `t_l = √(l(l+1))`, which is the printed bound on the first roots `α^Y_{l,1}` and `α^Z_{l,1}`.

The paper assumes in addition that `γ` is none of the `βⱼ` (for `l ≥ 2`), that `√s` is not a
root of (6.4) and that `t_l` is not a root of (6.3). None of the three is needed: the last two
always hold (`lhs64_sqrt_ne_zero`, `lhs63_tBound_ne_zero`), and the proof covers a zero of
`J_{l+1/2}` at `γ`. The lemma is what certifies that a search of these intervals finds every
root below the cutoff. It follows from `existsUnique_root64`, `existsUnique_root63` and the two
strict lower bounds. -/
theorem existsUnique_root_mem_Ioo_succ {l : ℕ} (hl : 1 ≤ l) {β β' : ℕ → ℝ} (hβ : StrictMono β)
    (hβr : range β = besselZeros l) (hβ' : StrictMono β') (hβ'r : range β' = breakpoints l)
    {s : ℝ} (hQ : meridionalRootPolynomial l s = 0) :
    (∀ j, ∃! r, r ∈ Ioo (β' j) (β' (j + 1)) ∧ lhs64 l r = 0) ∧
      (∀ j, ∃! r, r ∈ Ioo (β j) (β (j + 1)) ∧ lhs63 l r = 0) ∧
      (∀ r, 0 < r → lhs64 l r = 0 → √s ≤ r) ∧ ∀ r, 0 < r → lhs63 l r = 0 → tBound l ≤ r :=
  ⟨fun j ↦ existsUnique_root64 hl (hβ' j.lt_succ_self) (hβ'r ▸ mem_range_self j)
      (hβ'r ▸ mem_range_self (j + 1)) fun _ hx ↦ hβ'r ▸ notMem_range_of_mem_Ioo_succ hβ' j hx,
    fun j ↦ existsUnique_root63 hl (hβ j.lt_succ_self) (hβr ▸ mem_range_self j)
      (hβr ▸ mem_range_self (j + 1)) fun _ hx ↦ hβr ▸ notMem_range_of_mem_Ioo_succ hβ j hx,
    fun _ hr h ↦ (sqrt_lt_of_lhs64_eq_zero hl hQ hr h).le,
    fun _ hr h ↦ (tBound_lt_of_lhs63_eq_zero hr h).le⟩

end NavierStokes.Nonuniqueness.Exact.Ball
