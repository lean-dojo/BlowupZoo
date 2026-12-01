/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Lit.BogovskiiPiece
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# A Bogovskii operator on an annulus

Proves `bogovskii_annulus_R2`, the Bogovskii proposition `BogovskiiAnnulusR2`: on every annulus
`r₁ < |x| < r₂` there is a linear right inverse of the divergence on smooth mean zero data that
keeps supports in the annulus and gains one derivative in Sobolev norms. An annulus is not
star-shaped, so the annulus is cut into `N` pieces `piece r₁ r₂ c u`, each the intersection with a
half plane `⟨x, u⟩ > c`, and each piece is star-shaped with respect to a small disc about `t u`
(`piece_starShaped`, using `segment_norm_gt`). `exists_parameters` chooses `N`, `c`, `c'`, `t`
and `ε`, and `AnnulusData` collects the pieces with bumps `φ k` of mass one, transfer bumps `θ k`
in the overlaps and a partition of unity `χ k`. The data `g` splits into pieces of mean zero by
passing the running masses `splitCoeff` along the chain (`split`), and the operator `AnnulusData.B`
sums the one-piece operators `bogPiece` of the parts.

## References

* M. E. Bogovskii, *Solution of the first boundary value problem for the equation of continuity of
  an incompressible medium*, Dokl. Akad. Nauk SSSR 248 (1979), no. 5, 1037–1040 (Russian),
  [Math-Net.Ru](https://www.mathnet.ru/eng/dan43056); English translation in Sov. Math. Dokl. 20
  (1979), 1094–1098. The origin of the operator.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup.Lit

/-- The `k`-th of `N` equally spaced unit directions, at angle `2πk / N`. -/
def pieceDir (N k : ℕ) : R2 := dir (2 * π * k / N)

/-- The piece of the annulus `r₁ < |x| < r₂` cut out by the half plane `⟨x, u⟩ > c`. -/
def piece (r₁ r₂ c : ℝ) (u : R2) : Set R2 := {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂ ∧ c < inner ℝ x u}

/-- The open half plane `⟨x, u⟩ > c`. -/
def halfPlane (c : ℝ) (u : R2) : Set R2 := {x | c < inner ℝ x u}

/-- The closed annulus `r₁ ≤ |x| ≤ r₂`. -/
def closedAnnulus (r₁ r₂ : ℝ) : Set R2 := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}

/-- The running mass `c_k = Σ_{j ≤ k} ∫ χ j g` of the first `k + 1` parts of `g`. -/
def splitCoeff (χ : ℕ → R2 → ℝ) (g : R2 → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ∫ x, χ j x * g x

/-- The `k`-th part of `g` with mean zero: `χ k g - c_k θ k + c_(k-1) θ (k - 1)`, which moves the
running mass onto the transfer bumps `θ`. -/
def split (χ θ : ℕ → R2 → ℝ) (g : R2 → ℝ) (k : ℕ) : R2 → ℝ := fun x ↦
  χ k x * g x - splitCoeff χ g k * θ k x +
    (if k = 0 then 0 else splitCoeff χ g (k - 1) * θ (k - 1) x)

/-- The geometric data of the Bogovskii operator on the annulus `r₁ < |x| < r₂`: `N` pieces `D k`,
bumps `φ k` of mass one about the points `y k` with respect to whose supports the pieces are
star-shaped, transfer bumps `θ k` of mass one in the overlaps `D k ∩ D (k + 1)`, and a smooth
partition of unity `χ k` subordinate to the pieces. -/
structure AnnulusData (r₁ r₂ : ℝ) where
  /-- The number of pieces. -/
  N : ℕ
  /-- The pieces. -/
  D : ℕ → Set R2
  /-- The bumps of Bogovskii's formula, one per piece. -/
  φ : ℕ → R2 → ℝ
  /-- The centres of the bumps `φ k`. -/
  y : ℕ → R2
  /-- The radius of the discs that carry the bumps `φ k`. -/
  ρ : ℝ
  /-- The transfer bumps that carry mass from one piece to the next. -/
  θ : ℕ → R2 → ℝ
  /-- The partition of unity. -/
  χ : ℕ → R2 → ℝ
  /-- There is at least one piece. -/
  N_pos : 0 < N
  /-- The radius is positive. -/
  ρ_pos : 0 < ρ
  /-- Each piece lies in the annulus. -/
  D_sub : ∀ k, k < N → D k ⊆ annulus r₁ r₂
  /-- Each piece is star-shaped with respect to every point of the support of its bump. -/
  D_star : ∀ k, k < N → StarShapedWrt (D k) (tsupport (φ k))
  /-- The bumps are smooth. -/
  φ_smooth : ∀ k, ContDiff ℝ ∞ (φ k)
  /-- Each bump is supported in the disc of radius `ρ` about its centre. -/
  φ_supp : ∀ k, k < N → tsupport (φ k) ⊆ ball (y k) ρ
  /-- Each bump has mass one. -/
  φ_int : ∀ k, k < N → ∫ x, φ k x = 1
  /-- The transfer bumps are smooth. -/
  θ_smooth : ∀ k, ContDiff ℝ ∞ (θ k)
  /-- The transfer bumps have compact support. -/
  θ_cpt : ∀ k, HasCompactSupport (θ k)
  /-- Each transfer bump has mass one. -/
  θ_int : ∀ k, k < N → ∫ x, θ k x = 1
  /-- The transfer bump `θ k` is supported in the piece `D k`. -/
  θ_supp : ∀ k, k < N → tsupport (θ k) ⊆ D k
  /-- The transfer bump `θ k` is also supported in the next piece `D (k + 1)`. -/
  θ_supp' : ∀ k, k + 1 < N → tsupport (θ k) ⊆ D (k + 1)
  /-- The partition functions are smooth. -/
  χ_smooth : ∀ k, ContDiff ℝ ∞ (χ k)
  /-- The partition functions have compact support. -/
  χ_cpt : ∀ k, HasCompactSupport (χ k)
  /-- Inside the annulus, `χ k` is supported in the piece `D k`. -/
  χ_supp : ∀ k, k < N → tsupport (χ k) ∩ annulus r₁ r₂ ⊆ D k
  /-- The partition functions sum to one on the annulus. -/
  χ_sum : ∀ x, x ∈ annulus r₁ r₂ → ∑ k ∈ Finset.range N, χ k x = 1

/-- The Bogovskii operator of the annulus: the sum over the pieces of Bogovskii's formula
`bogPiece (φ k)` applied to the mean zero parts `split χ θ g k`. -/
def AnnulusData.B {r₁ r₂ : ℝ} (d : AnnulusData r₁ r₂) (g : R2 → ℝ) : R2 → R2 := fun x ↦
  ∑ k ∈ Finset.range d.N, bogPiece (d.φ k) (split d.χ d.θ g k) x

/-- A piece is an open subset of the annulus, and a half plane is open and convex. -/
private theorem piece_isOpen (r₁ r₂ c : ℝ) (u : R2) :
    IsOpen (piece r₁ r₂ c u) ∧ piece r₁ r₂ c u ⊆ annulus r₁ r₂ ∧ IsOpen (halfPlane c u) ∧
    Convex ℝ (halfPlane c u) := by
  have hci : Continuous fun x : R2 ↦ inner ℝ x u := continuous_id.inner continuous_const
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hci))
  · intro x hx
    exact ⟨hx.1, hx.2.1⟩
  · exact isOpen_lt continuous_const hci
  · have hlin : IsLinearMap ℝ (fun x : R2 ↦ inner ℝ x u) :=
      ⟨fun x y ↦ inner_add_left x y u, fun a x ↦ real_inner_smul_left x u a⟩
    exact convex_halfSpace_gt hlin c

/-- A segment avoids the inner disc: if `p` and `x` lie outside the closed disc of radius `r` and
`r^2 ≤ ⟨p, x⟩`, then every point of the segment from `p` to `x` lies outside it too. -/
theorem segment_norm_gt (r : ℝ) (hr : 0 ≤ r) (p x : R2) (hp : r < ‖p‖) (hx : r < ‖x‖)
    (hpx : r ^ 2 ≤ inner ℝ p x) (y : R2) (hy : y ∈ segment ℝ p x) : r < ‖y‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  have hn : ‖a • p + b • x‖ ^ 2 = a ^ 2 * ‖p‖ ^ 2 + 2 * (a * b) * inner ℝ p x +
      b ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    ring
  have hp2 : r ^ 2 < ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hx2 : r ^ 2 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hr2 : r ^ 2 = r ^ 2 * (a + b) ^ 2 := by rw [hab]; ring
  have key : r ^ 2 < ‖a • p + b • x‖ ^ 2 := by
    rw [hn]
    rcases ha.eq_or_lt with h0 | ha'
    · subst h0
      have hb1 : b = 1 := by linarith
      subst hb1
      nlinarith
    · nlinarith [mul_pos (pow_pos ha' 2) (sub_pos.2 hp2),
        mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hpx),
        mul_nonneg (sq_nonneg b) (sub_nonneg.2 hx2.le)]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) key

/-- For `p` within `ε` of `t w` with `|w| = 1`: `t - ε ≤ |p| ≤ t + ε` and
`⟨p, u⟩ ≥ t ⟨w, u⟩ - ε |u|`. -/
private theorem closedBall_subset_piece_aux (u w : R2) (hw : ‖w‖ = 1) (t ε : ℝ)
    (ht : 0 < t) (p : R2)
    (hp : p ∈ closedBall (t • w) ε) :
    t - ε ≤ ‖p‖ ∧ ‖p‖ ≤ t + ε ∧ t * inner ℝ w u - ε * ‖u‖ ≤ inner ℝ p u := by
  rw [mem_closedBall, dist_eq_norm] at hp
  have htw : ‖t • w‖ = t := by rw [norm_smul, hw, mul_one, Real.norm_of_nonneg ht.le]
  have h1 : t - ‖p‖ ≤ ‖p - t • w‖ := by
    have h := norm_sub_norm_le (t • w) p
    rwa [htw, norm_sub_rev] at h
  have h2 : ‖p‖ ≤ t + ‖p - t • w‖ := by
    have h := norm_add_le (t • w) (p - t • w)
    rwa [add_sub_cancel, htw] at h
  have h3 : inner ℝ p u = t * inner ℝ w u + inner ℝ (p - t • w) u := by
    rw [← real_inner_smul_left, ← inner_add_left, add_sub_cancel]
  have h4 : |inner ℝ (p - t • w) u| ≤ ‖p - t • w‖ * ‖u‖ := abs_real_inner_le_norm _ _
  refine ⟨by linarith, by linarith, ?_⟩
  rw [h3]
  have h5 := neg_le_of_abs_le h4
  nlinarith [norm_nonneg u, mul_le_mul_of_nonneg_right hp (norm_nonneg u)]

/-- The closed disc of radius `ε` about `t u` lies in the piece when `r₁ < t - ε`, `t + ε < r₂` and
`c < t - ε`. -/
private theorem closedBall_subset_piece (r₁ r₂ c t ε : ℝ) (u : R2) (hu : ‖u‖ = 1) (ht : 0 < t)
    (h1 : r₁ < t - ε) (h2 : t + ε < r₂) (h3 : c < t - ε) :
    closedBall (t • u) ε ⊆ piece r₁ r₂ c u := by
  intro p hp
  obtain ⟨h1', h2', h3'⟩ := closedBall_subset_piece_aux u u hu t ε ht p hp
  rw [real_inner_self_eq_norm_sq, hu] at h3'
  refine ⟨by linarith, by linarith, ?_⟩
  change c < inner ℝ p u
  nlinarith

/-- A piece is star-shaped with respect to the closed disc of radius `ε` about `t u` when that disc
lies in the piece and `r₁^2 + ε r₂ ≤ t c`. -/
theorem piece_starShaped (r₁ r₂ c t ε : ℝ) (u : R2) (hr₁ : 0 < r₁) (hε : 0 < ε)
    (ht : 0 < t) (hball : closedBall (t • u) ε ⊆ piece r₁ r₂ c u) (hkey : r₁ ^ 2 + ε * r₂ ≤ t * c) :
    StarShapedWrt (piece r₁ r₂ c u) (closedBall (t • u) ε) := by
  intro p hp x hx a b ha hb hab
  obtain ⟨hp1, hp2, hp3⟩ := hball hp
  obtain ⟨hx1, hx2, hx3⟩ := hx
  rw [mem_closedBall, dist_eq_norm] at hp
  have hdec : inner ℝ p x = t * inner ℝ x u + inner ℝ (p - t • u) x := by
    rw [real_inner_comm u x, ← real_inner_smul_left, ← inner_add_left, add_sub_cancel]
  have hcs : |inner ℝ (p - t • u) x| ≤ ‖p - t • u‖ * ‖x‖ := abs_real_inner_le_norm _ _
  have hpx : r₁ ^ 2 ≤ inner ℝ p x := by
    rw [hdec]
    have h5 := neg_le_of_abs_le hcs
    nlinarith [norm_nonneg x, mul_le_mul hp hx2.le (norm_nonneg _) hε.le,
      mul_le_mul_of_nonneg_left hx3.le ht.le]
  refine ⟨?_, ?_, ?_⟩
  · exact segment_norm_gt r₁ hr₁.le p x hp1 hx1 hpx _ ⟨a, b, ha, hb, hab, rfl⟩
  · have h := (convex_ball (0 : R2) r₂) (mem_ball_zero_iff.2 hp2)
        (mem_ball_zero_iff.2 hx2) ha hb hab
    exact mem_ball_zero_iff.1 h
  · exact (piece_isOpen r₁ r₂ c u).2.2.2 hp3 hx3 ha hb hab

/-- `⟨dir α, v⟩ = cos α v₀ + sin α v₁`. -/
private theorem dir_inner_aux (α : ℝ) (v : R2) :
    inner ℝ (dir α) v = Real.cos α * v 0 + Real.sin α * v 1 := by
  simp only [dir, e, inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, map_one,
    one_mul]

/-- `⟨dir α, dir β⟩ = cos (α - β)`, `dir` has period `2π`, and every vector is `|x| dir γ` for some
angle `γ`. -/
private theorem dir_inner (α β : ℝ) :
    inner ℝ (dir α) (dir β) = Real.cos (α - β) ∧ dir (α + 2 * π) = dir α ∧
    ∀ x : R2, ∃ γ : ℝ, x = ‖x‖ • dir γ := by
  refine ⟨?_, dir_periodic.1 α, fun x ↦ ?_⟩
  · rw [dir_inner_aux, (dir_apply β).1, (dir_apply β).2.1, Real.cos_sub]
  · set z : ℂ := ⟨x 0, x 1⟩
    have hnorm : ‖z‖ = ‖x‖ := by
      rw [Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      congr 1
      ring
    refine ⟨Complex.arg z, ?_⟩
    have h0 : ‖x‖ * Real.cos (Complex.arg z) = x 0 := by
      rw [← hnorm, Complex.norm_mul_cos_arg]
    have h1 : ‖x‖ * Real.sin (Complex.arg z) = x 1 := by
      rw [← hnorm, Complex.norm_mul_sin_arg]
    ext i
    fin_cases i
    · simp [(dir_apply (Complex.arg z)).1, h0]
    · simp [(dir_apply (Complex.arg z)).2.1, h1]

/-- Every point is within an angle `π / N` of one of the `N` directions:
`|x| cos (π / N) ≤ ⟨x, pieceDir N k⟩` for some `k < N`. -/
theorem angular_cover (N : ℕ) (hN : 0 < N) (x : R2) :
    ∃ k, k < N ∧ ‖x‖ * Real.cos (π / N) ≤ inner ℝ x (pieceDir N k) := by
  obtain ⟨γ, hγ⟩ := (dir_inner 0 0).2.2 x
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNr.ne'
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  set m : ℤ := round (γ * N / (2 * π))
  set q : ℤ := m / N
  have hmod_nonneg : 0 ≤ m % N := Int.emod_nonneg _ hNz
  have hmod_lt : m % N < N := Int.emod_lt_of_pos _ (by exact_mod_cast hN)
  set k : ℕ := (m % N).toNat
  have hkz : (k : ℤ) = m % N := Int.toNat_of_nonneg hmod_nonneg
  refine ⟨k, ?_, ?_⟩
  · have h : (k : ℤ) < N := by rw [hkz]; exact hmod_lt
    exact_mod_cast h
  · have hkR : (k : ℝ) = (m : ℝ) - (N : ℝ) * (q : ℝ) := by
      have h1 : ((k : ℤ) : ℝ) = ((m % N : ℤ) : ℝ) := by rw [hkz]
      rw [Int.cast_natCast, Int.emod_def] at h1
      rw [h1]
      push_cast
      ring
    have hinner : inner ℝ x (pieceDir N k) = ‖x‖ * Real.cos (γ - 2 * π * k / N) := by
      calc inner ℝ x (pieceDir N k) = inner ℝ (‖x‖ • dir γ) (pieceDir N k) := by rw [← hγ]
        _ = ‖x‖ * Real.cos (γ - 2 * π * k / N) := by
          rw [real_inner_smul_left, pieceDir, (dir_inner _ _).1]
    set d : ℝ := γ - 2 * π * m / N with hd
    have hangle : γ - 2 * π * k / N = d + q * (2 * π) := by grind
    have hcos : Real.cos (γ - 2 * π * k / N) = Real.cos d := by
      rw [hangle, Real.cos_add_int_mul_two_pi]
    have hdabs : |d| ≤ π / N := by
      have h1 : |γ * N / (2 * π) - m| ≤ 1 / 2 := abs_sub_round _
      have h2 : d = (2 * π / N) * (γ * N / (2 * π) - m) := by cas
      rw [h2, abs_mul, abs_of_pos (by positivity)]
      calc 2 * π / N * |γ * N / (2 * π) - m| ≤ 2 * π / N * (1 / 2) := by gcongr
        _ = π / N := by ring
    have hle : Real.cos (π / N) ≤ Real.cos d := by
      rw [← Real.cos_abs d]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) ?_ hdabs
      exact div_le_self Real.pi_pos.le (by exact_mod_cast Nat.one_le_of_lt hN)
    rw [hinner, hcos]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg x)

/-- For `s < 1` there is `N > 0` with `s < cos (π / N)`. -/
private theorem exists_parameters_aux (s : ℝ) (hs : s < 1) : ∃ N : ℕ, 0 < N ∧
    s < Real.cos (π / N) := by
  have h1 : Tendsto (fun n : ℕ ↦ π / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat π
  have h2 : Tendsto (fun n : ℕ ↦ Real.cos (π / (n : ℝ))) atTop (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp h1
    rw [Real.cos_zero] at h
    exact h
  have h3 : ∀ᶠ n : ℕ in atTop, s < Real.cos (π / (n : ℝ)) := h2.eventually (lt_mem_nhds hs)
  obtain ⟨N, hN⟩ := (h3.and (eventually_gt_atTop 0)).exists
  exact ⟨N, hN.2, hN.1⟩

/-- The parameters of the cut: there are `N > 0` and `0 < c < c'`, `t > 0`, `ε > 0` with
`r₁^2 / r₂ < c`, `c' < r₁ cos (π / N)`, `r₁ < t - ε`, `t + ε < r₂`, `r₁^2 + ε r₂ ≤ t c` and
`c' < t cos (π / N) - ε`. -/
theorem exists_parameters (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ∃ (N : ℕ) (c c' t ε : ℝ), 0 < N ∧ 0 < c ∧ c < c' ∧ 0 < ε ∧ 0 < t ∧
      r₁ ^ 2 / r₂ < c ∧ c' < r₁ * Real.cos (π / N) ∧ r₁ < t - ε ∧ t + ε < r₂ ∧
      r₁ ^ 2 + ε * r₂ ≤ t * c ∧ c' < t * Real.cos (π / N) - ε := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  set s : ℝ := 2 * r₁ / (r₁ + r₂) with hs_def
  have hs1 : s < 1 := by
    rw [hs_def, div_lt_one (by positivity)]
    linarith
  have hs0 : 0 < s := by rw [hs_def]; positivity
  obtain ⟨N, hN, hκ⟩ := exists_parameters_aux s hs1
  set κ := Real.cos (π / N)
  set t : ℝ := (r₁ + r₂) / 2 with ht_def
  have ht0 : 0 < t := by rw [ht_def]; positivity
  have htr : r₁ < t := by rw [ht_def]; linarith
  set c : ℝ := r₁ * (2 * s + κ) / 3 with hc_def
  set c' : ℝ := r₁ * (s + 2 * κ) / 3 with hc'_def
  have hts : t * (r₁ * s) = r₁ ^ 2 := by grind
  have hsc : r₁ * s < c := by nlinarith
  have hcc' : c < c' := by linarith
  have hc'κ : c' < r₁ * κ := by linarith
  have htκ : r₁ * κ < t * κ := by nlinarith
  have e1pos : 0 < (r₂ - r₁) / 4 := by linarith
  have e2pos : 0 < t * r₁ * (κ - s) / (3 * r₂) := by positivity
  have e3pos : 0 < (t * κ - c') / 2 := by linarith
  set ε : ℝ := min ((r₂ - r₁) / 4) (min (t * r₁ * (κ - s) / (3 * r₂)) ((t * κ - c') / 2))
  have hε0 : 0 < ε := lt_min e1pos (lt_min e2pos e3pos)
  have hε1 : ε ≤ (r₂ - r₁) / 4 := min_le_left _ _
  have hε2 : ε ≤ t * r₁ * (κ - s) / (3 * r₂) := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ (t * κ - c') / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨N, c, c', t, ε, hN, ?_, hcc', hε0, ht0, ?_, hc'κ, ?_, ?_, ?_, ?_⟩
  · have : 0 < r₁ * s := mul_pos hr₁ hs0
    linarith
  · have h1 : r₁ ^ 2 / r₂ < r₁ * s := by
      rw [div_lt_iff₀ hr₂, hs_def]
      have h3 : r₁ * (2 * r₁ / (r₁ + r₂)) * r₂ = r₁ ^ 2 * (2 * r₂ / (r₁ + r₂)) := by ring
      rw [h3]
      nlinarith [pow_pos hr₁ 2]
    linarith
  · rw [ht_def]
    linarith
  · rw [ht_def]
    linarith
  · have h1 : ε * (3 * r₂) ≤ t * r₁ * (κ - s) := (le_div_iff₀ (by positivity)).1 hε2
    have h2 : t * c = r₁ ^ 2 + t * r₁ * (κ - s) / 3 := by grind
    rw [h2]
    nlinarith
  · linarith

/-- The half planes `⟨x, pieceDir N k⟩ > c'` cover the closed annulus when
`c' < r₁ cos (π / N)`. -/
theorem closedAnnulus_subset_cover (r₁ r₂ c' : ℝ) (N : ℕ) (hN : 0 < N) (hr₁ : 0 < r₁) (hc' : 0 < c')
    (hcov : c' < r₁ * Real.cos (π / N)) :
    closedAnnulus r₁ r₂ ⊆ ⋃ k ∈ Finset.range N, halfPlane c' (pieceDir N k) := by
  intro x hx
  obtain ⟨k, hk, hkx⟩ := angular_cover N hN x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  refine ⟨k, hk, ?_⟩
  change c' < inner ℝ x (pieceDir N k)
  have hcos : 0 < Real.cos (π / N) := by nlinarith
  have h1 : r₁ * Real.cos (π / N) ≤ ‖x‖ * Real.cos (π / N) :=
    mul_le_mul_of_nonneg_right hx.1 hcos.le
  linarith

/-- The disc of radius `ε` about the point at radius `t` halfway in angle between two neighbouring
directions lies in both neighbouring pieces. -/
theorem overlap_disc (r₁ r₂ c' t ε : ℝ) (N k : ℕ) (ht : 0 < t)
    (h1 : r₁ < t - ε) (h2 : t + ε < r₂) (h3 : c' < t * Real.cos (π / N) - ε) :
    closedBall (t • dir ((2 * k + 1) * π / N)) ε ⊆
      piece r₁ r₂ c' (pieceDir N k) ∩ piece r₁ r₂ c' (pieceDir N (k + 1)) := by
  have hw : ‖dir ((2 * k + 1) * π / N)‖ = 1 := norm_dir _
  have hu0 : ‖pieceDir N k‖ = 1 := norm_dir _
  have hu1 : ‖pieceDir N (k + 1)‖ = 1 := norm_dir _
  have hi0 : inner ℝ (dir ((2 * k + 1) * π / N)) (pieceDir N k) = Real.cos (π / N) := by
    rw [pieceDir, (dir_inner _ _).1]
    congr 1
    ring
  have hi1 : inner ℝ (dir ((2 * k + 1) * π / N)) (pieceDir N (k + 1)) = Real.cos (π / N) := by
    rw [pieceDir, (dir_inner _ _).1, ← Real.cos_neg (π / N)]
    congr 1
    push_cast
    ring
  intro p hp
  obtain ⟨a0, b0, c0⟩ := closedBall_subset_piece_aux (pieceDir N k) _ hw t ε ht p hp
  obtain ⟨-, -, c1⟩ := closedBall_subset_piece_aux (pieceDir N (k + 1)) _ hw t ε ht p hp
  rw [hi0, hu0] at c0
  rw [hi1, hu1] at c1
  refine ⟨⟨by linarith, by linarith, ?_⟩, ⟨by linarith, by linarith, ?_⟩⟩
  · change c' < inner ℝ p (pieceDir N k)
    linarith
  · change c' < inner ℝ p (pieceDir N (k + 1))
    linarith

/-- A smooth partition of unity on a compact set, subordinate to a finite cover by bounded open
sets, with nonnegative compactly supported functions. -/
private theorem exists_smooth_partition (K : Set R2) (hK : IsCompact K) (N : ℕ) (U : ℕ → Set R2)
    (hU : ∀ k, IsOpen (U k)) (hUb : ∀ k, Bornology.IsBounded (U k))
    (hcov : K ⊆ ⋃ k ∈ Finset.range N, U k) :
    ∃ χ : ℕ → R2 → ℝ, (∀ k, ContDiff ℝ ∞ (χ k) ∧ HasCompactSupport (χ k) ∧ tsupport (χ k) ⊆ U k ∧
      ∀ x, 0 ≤ χ k x) ∧ ∀ x ∈ K, ∑ k ∈ Finset.range N, χ k x = 1 := by
  classical
  have hcov' : K ⊆ ⋃ i : Fin N, U i.val := by
    intro x hx
    have h := hcov hx
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at h
    obtain ⟨k, hk, hkx⟩ := h
    exact Set.mem_iUnion.2 ⟨⟨k, hk⟩, hkx⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ R2)
    hK.isClosed (fun i : Fin N ↦ U i.val) (fun i ↦ hU i.val) hcov'
  refine ⟨fun k ↦ if h : k < N then (f ⟨k, h⟩ : R2 → ℝ) else 0, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only
    by_cases h : k < N
    · rw [dite_eq_left h]
      refine ⟨?_, ?_, hf ⟨k, h⟩, fun x ↦ f.nonneg ⟨k, h⟩ x⟩
      · exact contMDiff_iff_contDiff.1 (f ⟨k, h⟩).contMDiff
      · exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
          ((hUb k).subset (hf ⟨k, h⟩))
    · rw [dite_eq_right h]
      refine ⟨contDiff_const, HasCompactSupport.zero, ?_, fun _ ↦ le_rfl⟩
      rw [tsupport_zero]
      exact Set.empty_subset _
  · have h1 := f.sum_eq_one hx
    rw [finsum_eq_sum_of_fintype] at h1
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (if h : k < N then (f ⟨k, h⟩ : R2 → ℝ) else 0) x) N]
    rw [← h1]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [dite_eq_left i.isLt]

/-- A smooth nonnegative bump of mass one supported in the closed disc of radius `ε / 2` about
`c`. -/
private theorem exists_bump (c : R2) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : R2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ closedBall c (ε / 2) ∧
      (∫ x, φ x = 1) ∧ ∀ x, 0 ≤ φ x := by
  let f : ContDiffBump c := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, ?_, f.integral_normed,
    f.nonneg_normed⟩
  rw [f.tsupport_normed_eq]

/-- Annulus data exist for every annulus `0 < r₁ < r₂`. -/
theorem annulusData_exists (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    Nonempty (AnnulusData r₁ r₂) := by
  obtain ⟨N, c, c', t, ε, hN, hc0, hcc', hε, ht, _, h_c', h1, h2, hkey, h3⟩ :=
    exists_parameters r₁ r₂ hr₁ hr
  have hc'0 : 0 < c' := hc0.trans hcc'
  have hu : ∀ k, ‖pieceDir N k‖ = 1 := fun k ↦ norm_dir _
  have hcos1 : Real.cos (π / N) ≤ 1 := Real.cos_le_one _
  have hct : c < t - ε := by nlinarith [mul_le_mul_of_nonneg_left hcos1 hr₁.le]
  have hball : ∀ k, closedBall (t • pieceDir N k) ε ⊆ piece r₁ r₂ c (pieceDir N k) := fun k ↦
    closedBall_subset_piece r₁ r₂ c t ε (pieceDir N k) (hu k) ht h1 h2 hct
  have hstar : ∀ k, StarShapedWrt (piece r₁ r₂ c (pieceDir N k))
      (closedBall (t • pieceDir N k) ε) :=
    fun k ↦ piece_starShaped r₁ r₂ c t ε (pieceDir N k) hr₁ hε ht (hball k) hkey
  have hmono : ∀ u : R2, piece r₁ r₂ c' u ⊆ piece r₁ r₂ c u :=
    fun u x hx ↦ ⟨hx.1, hx.2.1, hcc'.trans hx.2.2⟩
  choose φ hφ using fun k : ℕ ↦ exists_bump (t • pieceDir N k) ε hε
  choose θ hθ using fun k : ℕ ↦ exists_bump (t • dir ((2 * k + 1) * π / N)) ε hε
  have hK : IsCompact (closedAnnulus r₁ r₂) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : R2)) (r := r₂)).subset
        (fun x hx ↦ mem_closedBall_zero_iff.2 hx.2)
  have hUo : ∀ k, IsOpen (halfPlane c' (pieceDir N k) ∩ ball (0 : R2) (r₂ + 1)) := fun k ↦
    (piece_isOpen r₁ r₂ c' (pieceDir N k)).2.2.1.inter isOpen_ball
  have hUb : ∀ k, Bornology.IsBounded (halfPlane c' (pieceDir N k) ∩ ball (0 : R2) (r₂ + 1)) :=
    fun k ↦ Metric.isBounded_ball.subset Set.inter_subset_right
  have hcovK : closedAnnulus r₁ r₂ ⊆
      ⋃ k ∈ Finset.range N, (halfPlane c' (pieceDir N k) ∩ ball (0 : R2) (r₂ + 1)) := by
    intro x hx
    have h := closedAnnulus_subset_cover r₁ r₂ c' N hN hr₁ hc'0 h_c' hx
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at h ⊢
    obtain ⟨k, hk, hkx⟩ := h
    exact ⟨k, hk, hkx, mem_ball_zero_iff.2 (by linarith [hx.2])⟩
  obtain ⟨χ, hχ, hχsum⟩ := exists_smooth_partition _ hK N _ hUo hUb hcovK
  refine ⟨{
    N := N, ρ := ε, ρ_pos := hε, D := fun k ↦ piece r₁ r₂ c (pieceDir N k), φ := φ,
    y := fun k ↦ t • pieceDir N k, θ := θ, χ := χ, N_pos := hN,
    D_sub := fun k _ ↦ (piece_isOpen r₁ r₂ c (pieceDir N k)).2.1,
    D_star := fun k _ w hw ↦
      hstar k w (closedBall_subset_closedBall (by linarith) ((hφ k).2.2.1 hw)),
    φ_smooth := fun k ↦ (hφ k).1,
    φ_supp := fun k _ ↦ (hφ k).2.2.1.trans (closedBall_subset_ball (by linarith)),
    φ_int := fun k _ ↦ (hφ k).2.2.2.1,
    θ_smooth := fun k ↦ (hθ k).1,
    θ_cpt := fun k ↦ (hθ k).2.1,
    θ_int := fun k _ ↦ (hθ k).2.2.2.1,
    θ_supp := fun k _ ↦ ((hθ k).2.2.1.trans (closedBall_subset_closedBall (by linarith))).trans
      ((overlap_disc r₁ r₂ c' t ε N k ht h1 h2 h3).trans
        (Set.inter_subset_left.trans (hmono _))),
    θ_supp' := fun k _ ↦ ((hθ k).2.2.1.trans (closedBall_subset_closedBall (by linarith))).trans
      ((overlap_disc r₁ r₂ c' t ε N k ht h1 h2 h3).trans
        (Set.inter_subset_right.trans (hmono _))),
    χ_smooth := fun k ↦ (hχ k).1,
    χ_cpt := fun k ↦ (hχ k).2.1,
    χ_supp := fun k _ x hx ↦ ?_,
    χ_sum := fun x hx ↦ hχsum x ⟨hx.1.le, hx.2.le⟩ }⟩
  have hxU := (hχ k).2.2.1 hx.1
  exact ⟨hx.2.1, hx.2.2, hcc'.trans hxU.1⟩

/-- The telescoping sum `Σ_{k ≤ n} (F k - F (k - 1)) = F n`, with `F (-1) = 0`. -/
private theorem split_sum_aux1 (F : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (F k - if k = 0 then 0 else F (k - 1)) = F n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    ring

/-- The parts add up to the data: `Σ_k split χ θ g k = g` when the partition sums to one on the
support of `g` and `g` has mean zero. -/
private theorem split_sum (χ θ : ℕ → R2 → ℝ) (N : ℕ) (hN : 0 < N) (hχ : ∀ k, Continuous (χ k))
    (g : R2 → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hsum : ∀ x ∈ tsupport g, ∑ k ∈ Finset.range N, χ k x = 1) (hg0 : ∫ x, g x = 0) (x : R2) :
    ∑ k ∈ Finset.range N, split χ θ g k x = g x := by
  classical
  have hpt : ∀ y, (∑ k ∈ Finset.range N, χ k y) * g y = g y := by
    intro y
    by_cases hy : y ∈ tsupport g
    · rw [hsum y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hsN : splitCoeff χ g (N - 1) = 0 := by
    unfold splitCoeff
    rw [Nat.sub_add_cancel hN, ← integral_finsetSum]
    · rw [← hg0]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only
      rw [← Finset.sum_mul]
      exact hpt y
    · intro j _
      exact ((hχ j).mul hg).integrable_of_hasCompactSupport hgc.mul_left
  have htel := split_sum_aux1 (fun k ↦ splitCoeff χ g k * θ k x) (N - 1)
  rw [Nat.sub_add_cancel hN] at htel
  rw [Finset.sum_sub_distrib, hsN, zero_mul] at htel
  simp only [split]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hpt x]
  linarith

/-- Each part `split χ θ g k` has mean zero. -/
private theorem split_integral (χ θ : ℕ → R2 → ℝ) (hχ : ∀ k, Continuous (χ k))
    (hθ : ∀ k, Continuous (θ k)) (hθc : ∀ k, HasCompactSupport (θ k)) (hθ1 : ∀ k, ∫ x, θ k x = 1)
    (g : R2 → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) (k : ℕ) :
    ∫ x, split χ θ g k x = 0 := by
  have hig : Integrable (fun x ↦ χ k x * g x) (volume : Measure R2) :=
    ((hχ k).mul hg).integrable_of_hasCompactSupport hgc.mul_left
  have hiθ : ∀ j (c : ℝ), Integrable (fun x ↦ c * θ j x) (volume : Measure R2) := fun j c ↦
    ((hθ j).integrable_of_hasCompactSupport (hθc j)).const_mul c
  have hs : ∀ j, splitCoeff χ g (j + 1) = splitCoeff χ g j + ∫ x, χ (j + 1) x * g x := by
    intro j
    unfold splitCoeff
    rw [Finset.sum_range_succ]
  have h0 : splitCoeff χ g 0 = ∫ x, χ 0 x * g x := by cas
  unfold split
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [↓reduceIte, add_zero]
    rw [integral_sub hig (hiθ 0 _), integral_const_mul, hθ1, h0]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : Integrable (fun x ↦ χ (j + 1) x * g x - splitCoeff χ g (j + 1) * θ (j + 1) x)
        (volume : Measure R2) := hig.sub (hiθ (j + 1) _)
    rw [integral_add h1 (hiθ j _), integral_sub hig (hiθ (j + 1) _),
      integral_const_mul, integral_const_mul, hθ1, hθ1, hs j]
    ring

/-- A multiple of a function is supported in its support. -/
private theorem split_smooth_support_aux (θ : R2 → ℝ) (c : ℝ) :
    tsupport (fun x ↦ c * θ x) ⊆ tsupport θ :=
  tsupport_mul_subset_right

/-- Each part is smooth, compactly supported, and supported in its piece `D k`. -/
private theorem split_smooth_support (χ θ : ℕ → R2 → ℝ) (D : ℕ → Set R2) (N k : ℕ) (hk : k < N)
    (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (hθ : ∀ j, ContDiff ℝ ∞ (θ j))
    (hθc : ∀ j, HasCompactSupport (θ j))
    (hθD : ∀ j, j < N → tsupport (θ j) ⊆ D j) (hθD' : ∀ j, j + 1 < N → tsupport (θ j) ⊆ D (j + 1))
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hχg : tsupport (χ k) ∩ tsupport g ⊆ D k) :
    ContDiff ℝ ∞ (split χ θ g k) ∧ HasCompactSupport (split χ θ g k) ∧
    tsupport (split χ θ g k) ⊆ D k := by
  have h1s : ContDiff ℝ ∞ (fun x ↦ χ k x * g x) := (hχ k).mul hg
  have h1c : HasCompactSupport (fun x ↦ χ k x * g x) := hgc.mul_left
  have h1t : tsupport (fun x ↦ χ k x * g x) ⊆ D k := fun x hx ↦
    hχg ⟨tsupport_mul_subset_left hx, tsupport_mul_subset_right hx⟩
  have h2s : ContDiff ℝ ∞ (fun x ↦ splitCoeff χ g k * θ k x) := contDiff_const.mul (hθ k)
  have h2c : HasCompactSupport (fun x ↦ splitCoeff χ g k * θ k x) := (hθc k).mul_left
  have h2t : tsupport (fun x ↦ splitCoeff χ g k * θ k x) ⊆ D k :=
    (split_smooth_support_aux (θ k) _).trans (hθD k hk)
  set r : R2 → ℝ := fun x ↦ if k = 0 then 0 else splitCoeff χ g (k - 1) * θ (k - 1) x with hr
  have h3 : ContDiff ℝ ∞ r ∧ HasCompactSupport r ∧ tsupport r ⊆ D k := by
    by_cases hk0 : k = 0
    · have : r = 0 := by funext x; simp [hr, hk0]
      rw [this]
      refine ⟨contDiff_zero_fun, HasCompactSupport.zero, ?_⟩
      rw [tsupport_zero]; exact empty_subset _
    · have : r = fun x ↦ splitCoeff χ g (k - 1) * θ (k - 1) x := by funext x; simp [hr, hk0]
      rw [this]
      refine ⟨contDiff_const.mul (hθ (k - 1)), (hθc (k - 1)).mul_left, ?_⟩
      have hk1 : k - 1 + 1 = k := by omega
      have h := hθD' (k - 1) (by omega)
      rw [hk1] at h
      exact (split_smooth_support_aux (θ (k - 1)) _).trans h
  have heq : split χ θ g k = fun x ↦ ((χ k x * g x) - splitCoeff χ g k * θ k x) + r x := by rfl
  rw [heq]
  refine ⟨(h1s.sub h2s).add h3.1, (h1c.sub h2c).add h3.2.1, ?_⟩
  refine (tsupport_add _ _).trans
      (union_subset ((tsupport_sub _ _).trans (union_subset h1t h2t)) h3.2.2)

/-- The running masses are linear in the data. -/
private theorem split_linear_aux (χ : ℕ → R2 → ℝ) (hχ : ∀ k, Continuous (χ k)) (g h : R2 → ℝ)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hh : Continuous h) (hhc : HasCompactSupport h)
    (a b : ℝ) (k : ℕ) :
    splitCoeff χ (a • g + b • h) k = a * splitCoeff χ g k + b * splitCoeff χ h k := by
  unfold splitCoeff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hig : Integrable (fun x ↦ χ j x * g x) (volume : Measure R2) :=
    ((hχ j).mul hg).integrable_of_hasCompactSupport hgc.mul_left
  have hih : Integrable (fun x ↦ χ j x * h x) (volume : Measure R2) :=
    ((hχ j).mul hh).integrable_of_hasCompactSupport hhc.mul_left
  have heq : (fun x ↦ χ j x * (a • g + b • h) x) =
      fun x ↦ a * (χ j x * g x) + b * (χ j x * h x) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, integral_add (hig.const_mul a) (hih.const_mul b), integral_const_mul, integral_const_mul]

/-- The parts are linear in the data. -/
private theorem split_linear (χ θ : ℕ → R2 → ℝ) (hχ : ∀ k, Continuous (χ k)) (g h : R2 → ℝ)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hh : Continuous h) (hhc : HasCompactSupport h)
    (a b : ℝ) (k : ℕ) :
    split χ θ (a • g + b • h) k = a • split χ θ g k + b • split χ θ h k := by
  have hc := split_linear_aux χ hχ g h hg hgc hh hhc a b
  funext x
  simp only [split, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]
  split_ifs <;> ring

/-- A smooth compactly supported function has finite `H^m` norm. -/
private theorem sobolevNorm_lt_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ)
    (f : R2 → F) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) : sobolevNorm m f < ⊤ := by
  unfold sobolevNorm sobolevSeminorm
  refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
  have hc : Continuous (iteratedFDeriv ℝ j f) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  exact (hc.memLp_of_hasCompactSupport (hfc.iteratedFDeriv j)).eLpNorm_lt_top

/-- Each derivative of a smooth compactly supported function is bounded. -/
private theorem sobolevNorm_mul_le_aux1 (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ M := by
  have hc : Continuous (iteratedFDeriv ℝ i χ) :=
    hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (hχc.iteratedFDeriv i)
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

/-- The Leibniz bound in `L^2`: the `L^2` norm of the `n`-th derivative of `χ g` is at most
`Σ_{i ≤ n} (n choose i) M i` times the `H^m` norm of `g`, for `n ≤ m`, when the `i`-th derivative
of `χ` is bounded by `M i`. -/
private theorem sobolevNorm_mul_le_aux2 (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ) (M : ℕ → ℝ)
    (hM0 : ∀ i, 0 ≤ M i) (hM : ∀ i x, ‖iteratedFDeriv ℝ i χ x‖ ≤ M i) (g : R2 → ℝ)
    (hg : ContDiff ℝ ∞ g) (n m : ℕ) (hnm : n ≤ m) :
    sobolevSeminorm n (fun x ↦ χ x * g x) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i) * sobolevNorm m g := by
  have hpt : ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ χ y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * M i) * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
    intro x
    refine (norm_iteratedFDeriv_mul_le hχ hg x (n := n) (by exact_mod_cast le_top)).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := hM i x
    calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖
        ≤ (n.choose i : ℝ) * M i * ‖iteratedFDeriv ℝ (n - i) g x‖ := by gcongr
      _ = ((n.choose i : ℝ) * M i) * ‖iteratedFDeriv ℝ (n - i) g x‖ := by ring
  have hgm : ∀ i, AEStronglyMeasurable (iteratedFDeriv ℝ (n - i) g) (volume : Measure R2) :=
    fun i ↦
      (hg.continuous_iteratedFDeriv (m := n - i)
        (WithTop.coe_le_coe.mpr le_top)).aestronglyMeasurable
  have hfm : AEStronglyMeasurable (iteratedFDeriv ℝ n (fun y ↦ χ y * g y)) (volume : Measure R2) :=
    ((hχ.mul hg).continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).aestronglyMeasurable
  unfold sobolevSeminorm
  calc eLpNorm (iteratedFDeriv ℝ n (fun y ↦ χ y * g y)) 2 volume
      ≤ eLpNorm (fun x ↦ ∑ i ∈ Finset.range (n + 1),
          ((n.choose i : ℝ) * M i) * ‖iteratedFDeriv ℝ (n - i) g x‖) 2
            volume := eLpNorm_mono_real hfm hpt
    _ = eLpNorm (∑ i ∈ Finset.range (n + 1),
          fun x ↦ ((n.choose i : ℝ) * M i) * ‖iteratedFDeriv ℝ (n - i) g x‖) 2 volume := by
        congr 1; funext x; simp only [Finset.sum_apply]
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          eLpNorm (fun x ↦ ((n.choose i : ℝ) * M i) * ‖iteratedFDeriv ℝ (n - i) g x‖) 2 volume :=
        eLpNorm_sum_le one_le_two
    _ = ∑ i ∈ Finset.range (n + 1),
          ENNReal.ofReal ((n.choose i : ℝ) * M i) *
            eLpNorm (iteratedFDeriv ℝ (n - i) g) 2 volume := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (fun x ↦ ((n.choose i : ℝ) * M i) * ‖iteratedFDeriv ℝ (n - i) g x‖) =
          ((n.choose i : ℝ) * M i) • (fun x ↦ ‖iteratedFDeriv ℝ (n - i) g x‖) from rfl,
          eLpNorm_const_smul, eLpNorm_norm _ (hgm i),
            Real.eNorm_eq_ofReal (mul_nonneg (Nat.cast_nonneg _) (hM0 i))]
    _ ≤ ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal ((n.choose i : ℝ) * M i) * sobolevNorm m g :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_right (sobolevNorm_mono g (n - i) m (by omega)).1 _
    _ = ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i) * sobolevNorm m g := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
          (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM0 i))]

/-- Multiplication by a smooth compactly supported function is bounded on `H^m`. -/
private theorem sobolevNorm_mul_le (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (m : ℕ) :
    ∃ C : ℝ≥0, ∀ g : R2 → ℝ, ContDiff ℝ ∞ g →
      sobolevNorm m (fun x ↦ χ x * g x) ≤ C * sobolevNorm m g := by
  choose M hM0 hM using sobolevNorm_mul_le_aux1 χ hχ hχc
  have hK0 : ∀ n, 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i :=
    fun n ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM0 i)
  refine ⟨(∑ n ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i).toNNReal,
    fun g hg ↦ ?_⟩
  calc sobolevNorm m (fun x ↦ χ x * g x)
      = ∑ n ∈ Finset.range (m + 1), sobolevSeminorm n (fun x ↦ χ x * g x) := rfl
    _ ≤ ∑ n ∈ Finset.range (m + 1),
        ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i) * sobolevNorm m g :=
        Finset.sum_le_sum fun n hn ↦ sobolevNorm_mul_le_aux2 χ hχ M hM0 hM g hg n m
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    _ = ENNReal.ofReal (∑ n ∈ Finset.range (m + 1),
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i) * sobolevNorm m g := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hK0 n)]
    _ = _ := rfl

/-- `|∫ χ g| ≤ C |g|_{L^2}` for `g` supported in a fixed closed disc. -/
private theorem integral_mul_le_L2 (χ : R2 → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (R : ℝ) :
    ∃ C : ℝ≥0, ∀ g : R2 → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ closedBall 0 R →
      ENNReal.ofReal |∫ x, χ x * g x| ≤ C * eLpNorm g 2 volume := by
  have hχ2 : MemLp χ 2 (volume : Measure R2) := hχ.memLp_of_hasCompactSupport hχc
  refine ⟨(eLpNorm χ 2 (volume : Measure R2)).toNNReal, fun g hg _ ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hχ2.eLpNorm_lt_top.ne]
  calc ENNReal.ofReal |∫ x, χ x * g x| = ‖∫ x, χ x * g x‖ₑ := by
        rw [← Real.norm_eq_abs, ofReal_norm]
    _ ≤ ∫⁻ x, ‖χ x * g x‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (χ • g) 1 (volume : Measure R2) := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hχ.smul hg.continuous).aestronglyMeasurable]; rfl
    _ ≤ eLpNorm χ 2 volume * eLpNorm g 2 volume :=
        eLpNorm_smul_le_mul_eLpNorm hχ.aestronglyMeasurable hg.continuous.aestronglyMeasurable

/-- A sum of pairings `Σ_j ∫ χ j g` is bounded by the sum of their constants times the `L^2` norm.
-/
private theorem split_sobolev_le_aux1 (χ : ℕ → R2 → ℝ) (E : ℕ → ℝ≥0) (g : R2 → ℝ)
    (hE : ∀ j, ENNReal.ofReal |∫ x, χ j x * g x| ≤ E j * eLpNorm g 2 volume) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, ∫ x, χ j x * g x‖ₑ ≤
      (∑ j ∈ Finset.range n, (E j : ℝ≥0∞)) * eLpNorm g 2 volume := by
  refine (eNorm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact hE j

/-- `|c θ|_{H^m} ≤ A T X` when `|c| ≤ A L`, `L ≤ X` and `|θ|_{H^m} = T`. -/
private theorem split_sobolev_le_aux2 (θ : R2 → ℝ) (hθ : ContDiff ℝ ∞ θ) (m : ℕ) (c : ℝ)
    (A T X L : ℝ≥0∞)
    (hc : ‖c‖ₑ ≤ A * L) (hL : L ≤ X) (hT : sobolevNorm m θ = T) :
    sobolevNorm m (c • θ) ≤ A * T * X := by
  rw [(sobolevNorm_add_smul m θ θ hθ hθ c).2, hT]
  calc ‖c‖ₑ * T ≤ (A * L) * T := by gcongr
    _ ≤ (A * X) * T := by gcongr
    _ = A * T * X := by ring

/-- The parts are bounded on `H^m`: `|split χ θ g k|_{H^m} ≤ C |g|_{H^m}` for smooth `g` supported
in a fixed closed disc. -/
private theorem split_sobolev_le (χ θ : ℕ → R2 → ℝ) (hχ : ∀ j, ContDiff ℝ ∞ (χ j))
    (hχc : ∀ j, HasCompactSupport (χ j)) (hθ : ∀ j, ContDiff ℝ ∞ (θ j))
    (hθc : ∀ j, HasCompactSupport (θ j)) (R : ℝ) (m k : ℕ) :
    ∃ C : ℝ≥0, ∀ g : R2 → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ closedBall 0 R →
      sobolevNorm m (split χ θ g k) ≤ C * sobolevNorm m g := by
  obtain ⟨C₁, hC₁⟩ := sobolevNorm_mul_le (χ k) (hχ k) (hχc k) m
  choose E hE using fun j ↦ integral_mul_le_L2 (χ j) (hχ j).continuous (hχc j) R
  have hT : ∀ j, sobolevNorm m (θ j) = ((sobolevNorm m (θ j)).toNNReal : ℝ≥0∞) := fun j ↦
    (ENNReal.coe_toNNReal (sobolevNorm_lt_top m (θ j) (hθ j) (hθc j)).ne).symm
  refine ⟨C₁ + (∑ j ∈ Finset.range (k + 1), E j) * (sobolevNorm m (θ k)).toNNReal +
    (∑ j ∈ Finset.range k, E j) * (sobolevNorm m (θ (k - 1))).toNNReal, fun g hg hgR ↦ ?_⟩
  set X := sobolevNorm m g
  have hL : eLpNorm g 2 volume ≤ X := by
    rw [← (sobolevSeminorm_zero_one g).1]
    exact (sobolevNorm_mono g 0 m (Nat.zero_le _)).1
  set c₃ : ℝ := if k = 0 then 0 else splitCoeff χ g (k - 1) with hc₃
  have hsplit : split χ θ g k = ((fun x ↦ χ k x * g x) + (-splitCoeff χ g k) • θ k) +
      c₃ • θ (k - 1) := by
    funext x
    simp only [split, hc₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hf1 : ContDiff ℝ ∞ (fun x ↦ χ k x * g x) := (hχ k).mul hg
  have hf2 : ContDiff ℝ ∞ ((-splitCoeff χ g k) • θ k) := by fun_prop
  have hf3 : ContDiff ℝ ∞ (c₃ • θ (k - 1)) := by fun_prop
  have h1 : sobolevNorm m (fun x ↦ χ k x * g x) ≤ C₁ * X := hC₁ g hg
  have h2 : sobolevNorm m ((-splitCoeff χ g k) • θ k) ≤
      (∑ j ∈ Finset.range (k + 1), (E j : ℝ≥0∞)) * (sobolevNorm m (θ k)).toNNReal * X := by
    refine split_sobolev_le_aux2 (θ k) (hθ k) m _ _ _ X (eLpNorm g 2 volume) ?_ hL (hT k)
    rw [eNorm_neg]
    exact split_sobolev_le_aux1 χ E g (fun j ↦ hE j g hg hgR) (k + 1)
  have h3 : sobolevNorm m (c₃ • θ (k - 1)) ≤
      (∑ j ∈ Finset.range k, (E j : ℝ≥0∞)) * (sobolevNorm m (θ (k - 1))).toNNReal * X := by
    refine split_sobolev_le_aux2 (θ (k - 1)) (hθ (k - 1)) m _ _ _ X (eLpNorm g 2 volume) ?_ hL
      (hT (k - 1))
    by_cases hk0 : k = 0
    · simp [hc₃, hk0]
    · have hk1 : k - 1 + 1 = k := by omega
      simp only [hc₃, hk0, ↓reduceIte]
      have h := split_sobolev_le_aux1 χ E g (fun j ↦ hE j g hg hgR) (k - 1 + 1)
      unfold splitCoeff
      rw [hk1] at h ⊢
      exact h
  rw [hsplit]
  calc sobolevNorm m (((fun x ↦ χ k x * g x) + (-splitCoeff χ g k) • θ k) + c₃ • θ (k - 1))
      ≤ sobolevNorm m ((fun x ↦ χ k x * g x) + (-splitCoeff χ g k) • θ k)
          + sobolevNorm m (c₃ • θ (k - 1)) := (sobolevNorm_add_smul m _ _ (hf1.add hf2) hf3 0).1
    _ ≤ (sobolevNorm m (fun x ↦ χ k x * g x) + sobolevNorm m ((-splitCoeff χ g k) • θ k))
          + sobolevNorm m (c₃ • θ (k - 1)) := by
        gcongr
        exact (sobolevNorm_add_smul m _ _ hf1 hf2 0).1
    _ ≤ C₁ * X + (∑ j ∈ Finset.range (k + 1), (E j : ℝ≥0∞)) * (sobolevNorm m (θ k)).toNNReal * X
          + (∑ j ∈ Finset.range k, (E j : ℝ≥0∞)) * (sobolevNorm m (θ (k - 1))).toNNReal * X := by
        gcongr
    _ = _ := by
        push_cast
        ring

/-- Each part of continuous compactly supported data is continuous and compactly supported. -/
private theorem B_linear_aux1 (χ θ : ℕ → R2 → ℝ) (hχ : ∀ k, Continuous (χ k))
    (hθ : ∀ k, Continuous (θ k))
    (hθc : ∀ k, HasCompactSupport (θ k)) (f : R2 → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (k : ℕ) :
    Continuous (split χ θ f k) ∧ HasCompactSupport (split χ θ f k) := by
  set r : R2 → ℝ := fun x ↦ if k = 0 then 0 else splitCoeff χ f (k - 1) * θ (k - 1) x with hr
  have h3 : Continuous r ∧ HasCompactSupport r := by
    by_cases hk0 : k = 0
    · have : r = 0 := by funext x; simp [hr, hk0]
      rw [this]
      exact ⟨continuous_zero, HasCompactSupport.zero⟩
    · have : r = fun x ↦ splitCoeff χ f (k - 1) * θ (k - 1) x := by funext x; simp [hr, hk0]
      rw [this]
      exact ⟨continuous_const.mul (hθ (k - 1)), (hθc (k - 1)).mul_left⟩
  have heq : split χ θ f k = fun x ↦ ((χ k x * f x) - splitCoeff χ f k * θ k x) + r x := by rfl
  rw [heq]
  exact ⟨(((hχ k).mul hf).sub (continuous_const.mul (hθ k))).add h3.1,
    ((hfc.mul_left).sub (hθc k).mul_left).add h3.2⟩

/-- Each bump `φ k` has compact support. -/
private theorem B_linear_aux2 {r₁ r₂ : ℝ} (d : AnnulusData r₁ r₂) (k : ℕ) (hk : k < d.N) :
    HasCompactSupport (d.φ k) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (d.y k) d.ρ) (isClosed_tsupport _)
    ((d.φ_supp k hk).trans ball_subset_closedBall)

/-- The Bogovskii operator of the annulus is linear on smooth data supported in the annulus. -/
private theorem AnnulusData.B_linear {r₁ r₂ : ℝ} (d : AnnulusData r₁ r₂) (g h : R2 → ℝ) (a b : ℝ)
    (hg : IsSmoothSupportedIn (annulus r₁ r₂) g) (hh : IsSmoothSupportedIn (annulus r₁ r₂) h) :
    d.B (a • g + b • h) = a • d.B g + b • d.B h := by
  have hχ : ∀ k, Continuous (d.χ k) := fun k ↦ (d.χ_smooth k).continuous
  have hθ : ∀ k, Continuous (d.θ k) := fun k ↦ (d.θ_smooth k).continuous
  have hgs := B_linear_aux1 d.χ d.θ hχ hθ d.θ_cpt g hg.1.continuous hg.2.1
  have hhs := B_linear_aux1 d.χ d.θ hχ hθ d.θ_cpt h hh.1.continuous hh.2.1
  funext x
  unfold AnnulusData.B
  simp only [Pi.add_apply, Pi.smul_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < d.N := Finset.mem_range.mp hk
  rw [split_linear d.χ d.θ hχ g h hg.1.continuous hg.2.1 hh.1.continuous hh.2.1 a b k,
    bogPiece_linear (d.φ k) (d.φ_smooth k).continuous (B_linear_aux2 d k hk') _ _
      (hgs k).1 (hgs k).2
      (hhs k).1 (hhs k).2 a b]
  simp only [Pi.add_apply, Pi.smul_apply]

/-- The closed support of a finite sum lies in the union of the closed supports. -/
private theorem B_smooth_aux1 {ι : Type*} (s : Finset ι) (f : ι → R2 → R2) :
    tsupport (fun x ↦ ∑ k ∈ s, f k x) ⊆ ⋃ k ∈ s, tsupport (f k) := by
  refine closure_minimal ?_ (isClosed_biUnion_finset fun k _ ↦ isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  by_contra h0
  exact hn (Set.mem_biUnion hk (subset_tsupport _ h0))

/-- Each term `bogPiece (φ k) (split χ θ g k)` is smooth, compactly supported, and supported in the
piece `D k`. -/
private theorem B_smooth_aux3 {r₁ r₂ : ℝ} (d : AnnulusData r₁ r₂) (g : R2 → ℝ)
    (hg : IsSmoothSupportedIn (annulus r₁ r₂) g) (k : ℕ) (hk : k < d.N) :
    ContDiff ℝ ∞ (bogPiece (d.φ k) (split d.χ d.θ g k)) ∧
    HasCompactSupport (bogPiece (d.φ k) (split d.χ d.θ g k)) ∧
    tsupport (bogPiece (d.φ k) (split d.χ d.θ g k)) ⊆ d.D k := by
  have hs := split_smooth_support d.χ d.θ d.D d.N k hk d.χ_smooth d.θ_smooth d.θ_cpt d.θ_supp
    d.θ_supp' g hg.1 hg.2.1 (fun x hx ↦ d.χ_supp k hk ⟨hx.1, hg.2.2 hx.2⟩)
  have ht := bogPiece_tsupport (d.φ k) (split d.χ d.θ g k) (B_linear_aux2 d k hk) hs.2.1 (d.D k)
    (d.D_star k hk) hs.2.2
  exact ⟨bogPiece_contDiff (d.φ k) _ (d.φ_smooth k) (B_linear_aux2 d k hk) hs.1 hs.2.1, ht.1, ht.2⟩

/-- The Bogovskii operator maps smooth data supported in the annulus to smooth fields supported in
the annulus. -/
private theorem AnnulusData.B_smooth {r₁ r₂ : ℝ} (d : AnnulusData r₁ r₂) (g : R2 → ℝ)
    (hg : IsSmoothSupportedIn (annulus r₁ r₂) g) :
    IsSmoothSupportedIn (annulus r₁ r₂) (d.B g) := by
  have hB : d.B g = fun x ↦ ∑ k ∈ Finset.range d.N, bogPiece (d.φ k) (split d.χ d.θ g k) x := rfl
  have hsub : tsupport (d.B g) ⊆ ⋃ k ∈ Finset.range d.N,
      tsupport (bogPiece (d.φ k) (split d.χ d.θ g k)) := by
    rw [hB]; exact B_smooth_aux1 _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hB]
    exact ContDiff.sum fun k hk ↦ (B_smooth_aux3 d g hg k (Finset.mem_range.mp hk)).1
  · exact IsCompact.of_isClosed_subset
      ((Finset.range d.N).isCompact_biUnion fun k hk ↦
        (B_smooth_aux3 d g hg k (Finset.mem_range.mp hk)).2.1)
      (isClosed_tsupport _) hsub
  · refine hsub.trans (Set.iUnion₂_subset fun k hk ↦ ?_)
    exact (B_smooth_aux3 d g hg k (Finset.mem_range.mp hk)).2.2.trans
        (d.D_sub k (Finset.mem_range.mp hk))

/-- A partial derivative of a component of a finite sum of differentiable fields is the sum of the
partials. -/
private theorem B_div_aux2 (s : Finset ℕ) (v : ℕ → R2 → R2) (i : Fin 2) (x : R2)
    (hv : ∀ k ∈ s, Differentiable ℝ (v k)) :
    pd i (fun y ↦ (∑ k ∈ s, v k y) i) x = ∑ k ∈ s, pd i (fun y ↦ (v k y) i) x := by
  have hd : ∀ k ∈ s, DifferentiableAt ℝ (fun y ↦ (v k y) i) x := fun k hk ↦ by fun_prop
  have heq : (fun y ↦ (∑ k ∈ s, v k y) i) = fun y ↦ ∑ k ∈ s, (v k y) i := by norm_num
  unfold pd
  rw [heq, fderiv_fun_sum hd, sum_apply]

/-- The Bogovskii operator inverts the divergence: `div (B g) = g` for smooth mean zero `g`
supported in the annulus. -/
private theorem AnnulusData.B_div {r₁ r₂ : ℝ} (d : AnnulusData r₁ r₂) (g : R2 → ℝ)
    (hg : IsSmoothSupportedIn (annulus r₁ r₂) g) (hg0 : ∫ x, g x = 0) (x : R2) :
    div2 (d.B g) x = g x := by
  have hχ : ∀ k, Continuous (d.χ k) := fun k ↦ (d.χ_smooth k).continuous
  have hθ : ∀ k, Continuous (d.θ k) := fun k ↦ (d.θ_smooth k).continuous
  have hs : ∀ k, k < d.N → ContDiff ℝ ∞ (split d.χ d.θ g k) ∧
      HasCompactSupport (split d.χ d.θ g k) :=
    fun k hk ↦
    let h := split_smooth_support d.χ d.θ d.D d.N k hk d.χ_smooth d.θ_smooth d.θ_cpt d.θ_supp
      d.θ_supp' g hg.1 hg.2.1 (fun x hx ↦ d.χ_supp k hk ⟨hx.1, hg.2.2 hx.2⟩)
    ⟨h.1, h.2.1⟩
  have hv : ∀ k ∈ Finset.range d.N, Differentiable ℝ (bogPiece (d.φ k) (split d.χ d.θ g k)) :=
    fun k hk ↦
    let hk' := Finset.mem_range.mp hk
    (bogPiece_contDiff (d.φ k) _ (d.φ_smooth k) (B_linear_aux2 d k hk') (hs k hk').1
      (hs k hk').2).differentiable (by simp)
  have hint : ∀ k, k < d.N → ∫ y, split d.χ d.θ g k y = 0 := by
    intro k hk
    have hθ'c : ∀ j, Continuous (fun y ↦ if j < d.N then d.θ j y else d.θ 0 y) := fun j ↦ by
      by_cases hj : j < d.N <;> simp only [hj, ↓reduceIte] <;> exact hθ _
    have hθ'cs : ∀ j, HasCompactSupport (fun y ↦ if j < d.N then d.θ j y else d.θ 0 y) := fun j ↦ by
      by_cases hj : j < d.N <;> simp only [hj, ↓reduceIte] <;> exact d.θ_cpt _
    have hθ'1 : ∀ j, ∫ y, (fun j y ↦ if j < d.N then d.θ j y else d.θ 0 y) j y = 1 := fun j ↦ by
      by_cases hj : j < d.N <;> simp only [hj, ↓reduceIte]
      · exact d.θ_int j hj
      · exact d.θ_int 0 d.N_pos
    have heq : split d.χ d.θ g k =
        split d.χ (fun j y ↦ if j < d.N then d.θ j y else d.θ 0 y) g k := by
      funext y
      have hk1 : k - 1 < d.N := by omega
      simp only [split, hk, hk1, ↓reduceIte]
    rw [heq]
    exact split_integral d.χ _ hχ hθ'c hθ'cs hθ'1 g hg.1.continuous hg.2.1 k
  have hB : d.B g = fun y ↦ ∑ k ∈ Finset.range d.N, bogPiece (d.φ k) (split d.χ d.θ g k) y := rfl
  unfold div2
  rw [hB, B_div_aux2 _ _ 0 x hv, B_div_aux2 _ _ 1 x hv, ← Finset.sum_add_distrib]
  have hterm : ∀ k ∈ Finset.range d.N,
      pd 0 (fun y ↦ (bogPiece (d.φ k) (split d.χ d.θ g k) y) 0) x +
        pd 1 (fun y ↦ (bogPiece (d.φ k) (split d.χ d.θ g k) y) 1) x = split d.χ d.θ g k x := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h := div_bogPiece (d.φ k) (split d.χ d.θ g k) (d.φ_smooth k) (B_linear_aux2 d k hk')
      (hs k hk').1 (hs k hk').2 x
    unfold div2 at h
    rw [h, d.φ_int k hk', hint k hk']
    ring
  rw [Finset.sum_congr rfl hterm]
  exact split_sum d.χ d.θ d.N d.N_pos hχ g hg.1.continuous hg.2.1
    (fun y hy ↦ d.χ_sum y (hg.2.2 hy)) hg0 x

/-- The annulus lies in the closed disc of radius `r₂`. -/
private theorem B_bound_aux2 (r₁ r₂ : ℝ) : annulus r₁ r₂ ⊆ closedBall (0 : R2) r₂ := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  exact le_of_lt hx.2

/-- The Sobolev gain of one piece: `|bogPiece (φ k) g|_{H^(m+1)} ≤ C |g|_{H^m}` for smooth `g`
supported in the closed disc of radius `r₂`. -/
private theorem B_bound_aux3 {r₁ r₂ : ℝ} (d : AnnulusData r₁ r₂) (m : ℕ) (k : ℕ) :
    ∃ C : ℝ≥0, k < d.N → ∀ g : R2 → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ closedBall 0 r₂ →
      sobolevNorm (m + 1) (bogPiece (d.φ k) g) ≤ C * sobolevNorm m g := by
  by_cases hk : k < d.N
  · obtain ⟨C, hC⟩ := bogPiece_sobolev (d.φ k) (d.y k) d.ρ (d.φ_smooth k) (d.φ_supp k hk) r₂ m
    exact ⟨C, fun _ ↦ hC⟩
  · exact ⟨0, fun h ↦ absurd h hk⟩

/-- The Sobolev gain of the annulus operator: `|B g|_{H^(m+1)} ≤ C |g|_{H^m}` for smooth mean zero
`g` supported in the annulus. -/
private theorem AnnulusData.B_bound {r₁ r₂ : ℝ} (d : AnnulusData r₁ r₂) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ g : R2 → ℝ, IsSmoothSupportedIn (annulus r₁ r₂) g → ∫ x, g x = 0 →
      sobolevNorm (m + 1) (d.B g) ≤ C * sobolevNorm m g := by
  choose P hP using B_bound_aux3 d m
  choose Q hQ using fun k ↦ split_sobolev_le d.χ d.θ d.χ_smooth d.χ_cpt d.θ_smooth d.θ_cpt r₂ m k
  refine ⟨∑ k ∈ Finset.range d.N, P k * Q k, fun g hg _ ↦ ?_⟩
  have hgR : tsupport g ⊆ closedBall 0 r₂ := hg.2.2.trans (B_bound_aux2 r₁ r₂)
  have hs : ∀ k, k < d.N → ContDiff ℝ ∞ (split d.χ d.θ g k) ∧
      HasCompactSupport (split d.χ d.θ g k) ∧
      tsupport (split d.χ d.θ g k) ⊆ d.D k := fun k hk ↦
    split_smooth_support d.χ d.θ d.D d.N k hk d.χ_smooth d.θ_smooth d.θ_cpt d.θ_supp
      d.θ_supp' g hg.1 hg.2.1 (fun x hx ↦ d.χ_supp k hk ⟨hx.1, hg.2.2 hx.2⟩)
  have hcd : ∀ k ∈ Finset.range d.N, ContDiff ℝ ∞ (bogPiece (d.φ k) (split d.χ d.θ g k)) :=
    fun k hk ↦
    let hk' := Finset.mem_range.mp hk
    bogPiece_contDiff (d.φ k) _ (d.φ_smooth k) (B_linear_aux2 d k hk') (hs k hk').1 (hs k hk').2.1
  calc sobolevNorm (m + 1) (d.B g)
      = sobolevNorm (m + 1) (fun x ↦ ∑ k ∈ Finset.range d.N,
        bogPiece (d.φ k) (split d.χ d.θ g k) x) := rfl
    _ ≤ ∑ k ∈ Finset.range d.N, sobolevNorm (m + 1) (bogPiece (d.φ k) (split d.χ d.θ g k)) :=
        sobolevNorm_sum_le (m + 1) _ _ hcd
    _ ≤ ∑ k ∈ Finset.range d.N, (P k : ℝ≥0∞) * ((Q k : ℝ≥0∞) * sobolevNorm m g) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        refine (hP k hk' _ (hs k hk').1 ((hs k hk').2.2.trans ((d.D_sub k hk').trans
          (B_bound_aux2 r₁ r₂)))).trans ?_
        gcongr
        exact hQ k g hg.1 hgR
    _ = _ := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        push_cast
        rfl

/-- The Bogovskii proposition: every annulus `0 < r₁ < r₂` carries a linear right inverse of the
divergence on smooth mean zero data that keeps supports in the annulus and gains one derivative
in every Sobolev norm. -/
theorem bogovskii_annulus_R2 : BogovskiiAnnulusR2 := by
  intro r₁ r₂ h₁ h₂
  obtain ⟨d⟩ := annulusData_exists r₁ r₂ h₁ h₂
  refine ⟨d.B, fun g h a b hg hh _ _ ↦ d.B_linear g h a b hg hh,
    fun g hg hg0 ↦ ⟨d.B_smooth g hg, fun x ↦ d.B_div g hg hg0 x⟩, fun m ↦ d.B_bound m⟩

end BoussinesqBlowup.Lit
