/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Topology.Order.AtTopBotIxx
public import NavierStokes.Torus.Charts.ChartScales
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Squared partitions on the line and on slow-coordinate grids

Section 6.2 uses a dyadic squared partition `∑_ℓ χ_ℓ(q)² = 1` with `χ_ℓ` supported where
`q/Q_ℓ ∈ [1/2, 2]`, and in each band a product squared partition of the slow variables with mesh
`S^{-3}` whose supports extend one mesh length on each side of a grid point. Both come from one
construction: integer translates of a smooth bump, normalized by the square root of their locally
finite sum of squares. The line masks are rescaled to a grid of mesh `δ` with jet bounds `C δ^{-m}`,
multiplied over coordinates, and pulled back along `-log₂ q` for the dyadic partition. The slow
masks of (6.9) are the product masks at mesh `S_n^{-3}`, read in the coordinates of the chart `C_ℓ`
of Section 6.2.

## Main definitions

* `lineMask`, `gridMask`, `productMask`: squared partitions on the line, on a grid of mesh `δ`,
  and on product grids.
* `dyadicMask`: the dyadic squared partition in `q`.
* `slowMask`, `physicalSlowMask`: the slow masks of (6.9) in chart and physical coordinates.

## Main results

* `lineMask_sum_sq`, `productMask_sum_sq`, `dyadicMask_sum_sq`, `physicalSlowMask_sum_sq`: the
  squares sum to one.
* `dyadicMask_tail_sum_sq`: the tail of the dyadic partition.
* `slowMask_all_jet_bounds`: the jet bounds `C δ^{-m}`.
* `physicalSlowMask_tsupport_subset_physicalBox`: the supports lie in the enlarged boxes.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.2: the squared partitions and the slow cutoffs of equation (6.9).
-/

public section

noncomputable section

namespace NavierStokes.SquaredPartition

open Set Filter Function
open scoped Topology ContDiff BigOperators

/-- One fixed bump: equal to one on `[-1/2, 1/2]`, positive on `(-1, 1)`. -/
def bump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The bump translated to the integer `k`. -/
@[expose] def translatedBump (k : ℤ) (x : ℝ) : ℝ := bump (x - k)

/-- Each translate is smooth. -/
private theorem translatedBump_smooth (k : ℤ) : ContDiff ℝ ∞ (translatedBump k) :=
  bump.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The translate by `k` is supported on `(k - 1, k + 1)`. -/
private theorem translatedBump_support (k : ℤ) :
    support (translatedBump k) = Ioo ((k : ℝ) - 1) ((k : ℝ) + 1) := by
  ext x
  change bump (x - k) ≠ 0 ↔ _
  rw [← mem_support, bump.support_eq]
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, bump, abs_lt, mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The intervals `[k - 1, k + 1]` form a locally finite family. -/
private theorem integer_intervals_locallyFinite :
    LocallyFinite fun k : ℤ ↦ Icc ((k : ℝ) - 1) ((k : ℝ) + 1) :=
  locallyFinite_Icc_of_tendsto (tendsto_atTop_add_const_right _ (-1) tendsto_intCast_atTop_atTop)
    (tendsto_atBot_add_const_right _ 1 (tendsto_intCast_atBot_iff.2 tendsto_id))

/-- The supports of the squared translates are locally finite. -/
private theorem squaredBump_locallyFinite :
    LocallyFinite fun k : ℤ ↦ support (fun x ↦ translatedBump k x ^ 2) :=
  integer_intervals_locallyFinite.subset fun k ↦ by
    rw [support_pow _ two_ne_zero, translatedBump_support]
    exact Ioo_subset_Icc_self

/-- The sum of squares of all translates. -/
@[expose] def denominatorSquared (x : ℝ) : ℝ := ∑ᶠ k : ℤ, translatedBump k x ^ 2

/-- The sum of squares is positive everywhere. -/
private theorem denominatorSquared_pos (x : ℝ) : 0 < denominatorSquared x := by
  apply finsum_pos (fun k ↦ sq_nonneg (translatedBump k x))
  · refine ⟨⌊x⌋, pow_pos ?_ 2⟩
    apply bump.pos_of_mem_ball
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, bump, abs_lt]
    constructor
    · linarith [Int.floor_le x]
    · linarith [Int.lt_floor_add_one x]
  · exact squaredBump_locallyFinite.point_finite x

/-- The line mask: a translate divided by the square root of the sum of squares. -/
@[expose] def lineMask (k : ℤ) (x : ℝ) : ℝ :=
  translatedBump k x / Real.sqrt (denominatorSquared x)

/-- Each line mask is smooth. -/
private theorem lineMask_smooth (k : ℤ) : ContDiff ℝ ∞ (lineMask k) :=
  (translatedBump_smooth k).div
    ((contMDiff_iff_contDiff.1 <| contMDiff_finsum
      (fun k ↦ ((translatedBump_smooth k).pow 2).contMDiff) squaredBump_locallyFinite).sqrt
      (fun x ↦ (denominatorSquared_pos x).ne'))
    (fun x ↦ (Real.sqrt_pos.mpr (denominatorSquared_pos x)).ne')

/-- The line mask at `k` is supported on `(k - 1, k + 1)`. -/
theorem lineMask_support (k : ℤ) :
    support (lineMask k) = Ioo ((k : ℝ) - 1) ((k : ℝ) + 1) := by
  ext x
  rw [← translatedBump_support]
  change translatedBump k x / Real.sqrt (denominatorSquared x) ≠ 0 ↔
    translatedBump k x ≠ 0
  rw [div_ne_zero_iff]
  exact and_iff_left (Real.sqrt_pos.mpr (denominatorSquared_pos x)).ne'

/-- The closed support of the line mask at `k` is `[k - 1, k + 1]`. -/
theorem lineMask_tsupport (k : ℤ) :
    tsupport (lineMask k) = Icc ((k : ℝ) - 1) ((k : ℝ) + 1) := by
  rw [tsupport, lineMask_support, closure_Ioo (by linarith : (k : ℝ) - 1 ≠ k + 1)]

/-- The closed supports of the line masks are locally finite. -/
theorem lineMask_locallyFinite : LocallyFinite fun k ↦ tsupport (lineMask k) := by
  simpa only [lineMask_tsupport] using integer_intervals_locallyFinite

/-- The squares of the line masks sum to one. -/
private theorem lineMask_sum_sq (x : ℝ) : (∑ᶠ k : ℤ, lineMask k x ^ 2) = 1 := by
  simp only [lineMask, div_pow, Real.sq_sqrt (denominatorSquared_pos x).le]
  simp only [div_eq_mul_inv]
  rw [← finsum_mul _ _]
  exact mul_inv_cancel₀ (denominatorSquared_pos x).ne'

/-- All masks are translates of a single normalized profile. -/
private theorem lineMask_eq_translate (k : ℤ) (x : ℝ) :
    lineMask k x = lineMask 0 (x - k) := by
  have h : denominatorSquared (x - k) = denominatorSquared x := by
    unfold denominatorSquared translatedBump
    refine Eq.trans ?_ (finsum_comp_equiv (Equiv.addRight k))
    simp only [Equiv.coe_addRight, Int.cast_add, sub_sub, add_comm]
  simp only [lineMask, translatedBump, Int.cast_zero, sub_zero, h]

/-- The line mask rescaled to mesh `δ`. -/
@[expose] def gridMask (δ : ℝ) (k : ℤ) (x : ℝ) : ℝ := lineMask k (x / δ)

/-- Each grid mask is smooth. -/
theorem gridMask_smooth (δ : ℝ) (k : ℤ) : ContDiff ℝ ∞ (gridMask δ k) :=
  (lineMask_smooth k).comp (contDiff_id.div_const δ)

/-- The grid mask at `k` is supported on `(δk - δ, δk + δ)`. -/
theorem gridMask_support (δ : ℝ) (hδ : 0 < δ) (k : ℤ) :
    support (gridMask δ k) = Ioo (δ * k - δ) (δ * k + δ) := by
  ext x
  change x / δ ∈ support (lineMask k) ↔ _
  rw [lineMask_support]
  simp only [mem_Ioo]
  rw [lt_div_iff₀ hδ, div_lt_iff₀ hδ]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]

/-- The closed support of the grid mask at `k` is `[δk - δ, δk + δ]`. -/
theorem gridMask_tsupport (δ : ℝ) (hδ : 0 < δ) (k : ℤ) :
    tsupport (gridMask δ k) = Icc (δ * k - δ) (δ * k + δ) := by
  rw [tsupport, gridMask_support δ hδ, closure_Ioo (by linarith : δ * k - δ ≠ δ * k + δ)]

/-- Each grid mask has compact support. -/
theorem gridMask_compactSupport (δ : ℝ) (hδ : 0 < δ) (k : ℤ) :
    HasCompactSupport (gridMask δ k) := by
  rw [HasCompactSupport, gridMask_tsupport δ hδ]
  exact isCompact_Icc

/-- The supports of the grid masks are locally finite. -/
private theorem gridMask_locallyFinite (δ : ℝ) :
    LocallyFinite fun k ↦ support (gridMask δ k) := by
  have hl : LocallyFinite fun k ↦ support (lineMask k) :=
    lineMask_locallyFinite.subset fun k ↦ subset_closure
  change LocallyFinite fun k ↦ (fun x : ℝ ↦ x / δ) ⁻¹' support (lineMask k)
  exact hl.preimage_continuous (continuous_id.div_const δ)

/-- The product over coordinates of grid masks at mesh `δ`. -/
@[expose] def productMask {d : ℕ} (δ : ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  ∏ j, gridMask δ (k j) (x j)

/-- Each product mask is smooth. -/
private theorem productMask_smooth {d : ℕ} (δ : ℝ) (k : Fin d → ℤ) :
    ContDiff ℝ ∞ (productMask δ k) :=
  contDiff_prod fun j _ ↦ (gridMask_smooth δ (k j)).comp (contDiff_apply ℝ (fun _ ↦ ℝ) j)

/-- The support of a product mask is the intersection of the coordinate supports. -/
private theorem productMask_support {d : ℕ} (δ : ℝ) (k : Fin d → ℤ) :
    support (productMask δ k) = ⋂ j, (fun x ↦ x j) ⁻¹' support (gridMask δ (k j)) := by
  ext x
  simp [mem_support, productMask, Finset.prod_ne_zero_iff]

/-- The supports of the product masks are locally finite. -/
private theorem productMask_locallyFinite {d : ℕ} (δ : ℝ) :
    LocallyFinite fun k : Fin d → ℤ ↦ support (productMask δ k) := by
  classical
  simp_rw [productMask_support]
  intro x
  choose V hV hfinite using fun j ↦
    (gridMask_locallyFinite δ).preimage_continuous (continuous_apply j) x
  refine ⟨⋂ j, V j, Filter.iInter_mem.mpr hV, (Set.Finite.pi' hfinite).subset ?_⟩
  rintro k ⟨y, hy, hyV⟩ j
  exact ⟨y, mem_iInter.mp hy j, mem_iInter.mp hyV j⟩

/-- The closed support of a product mask lies in the box of half-width `δ` around `δk`. -/
private theorem productMask_tsupport_subset {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (k : Fin d → ℤ) :
    tsupport (productMask δ k) ⊆
      Set.pi univ (fun j ↦ Icc (δ * k j - δ) (δ * k j + δ)) := by
  refine closure_minimal (fun x hx j _ ↦ ?_) (isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed
  have hc : x j ∈ tsupport (gridMask δ (k j)) :=
    subset_closure (mem_iInter.mp ((productMask_support δ k) ▸ hx) j)
  simpa only [gridMask_tsupport δ hδ] using hc

/-- The squares of the product masks sum to one. -/
private theorem productMask_sum_sq {d : ℕ} (δ : ℝ) (x : Fin d → ℝ) :
    (∑ᶠ k : Fin d → ℤ, productMask δ k x ^ 2) = 1 := by
  classical
  let F : Fin d → Finset ℤ := fun j ↦ ((gridMask_locallyFinite δ).point_finite (x j)).toFinset
  have hF (j : Fin d) : support (fun k : ℤ ↦ gridMask δ k (x j) ^ 2) ⊆ F j := by
    intro k hk
    apply ((gridMask_locallyFinite δ).point_finite (x j)).mem_toFinset.mpr
    change gridMask δ k (x j) ≠ 0
    intro hz
    exact hk (by simp [hz])
  have hP : support (fun k : Fin d → ℤ ↦ productMask δ k x ^ 2) ⊆
      Fintype.piFinset F := by
    intro k hk
    apply Fintype.mem_piFinset.mpr
    intro j
    apply hF j
    change gridMask δ (k j) (x j) ^ 2 ≠ 0
    have hp : productMask δ k x ≠ 0 := fun hz ↦ hk (by simp [hz])
    exact pow_ne_zero 2 ((Finset.prod_ne_zero_iff.mp hp) j (Finset.mem_univ j))
  rw [finsum_eq_sum_of_support_subset _ hP]
  simp only [productMask, ← Finset.prod_pow]
  rw [← Finset.prod_univ_sum F (fun j k ↦ gridMask δ k (x j) ^ 2)]
  have hsum (j : Fin d) : (∑ k ∈ F j, gridMask δ k (x j) ^ 2) = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ (hF j)]
    exact lineMask_sum_sq (x j / δ)
  simp_rw [hsum]
  exact Finset.prod_const_one

/-- Compact smooth profiles have a finite bound at every fixed derivative order. -/
theorem exists_uniform_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
  have hb : BddAbove (range fun x ↦ ‖iteratedFDeriv ℝ m f x‖) := by
    apply (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
    exact (hc.iteratedFDeriv m).comp_left norm_zero
  obtain ⟨B, hB⟩ := hb
  exact ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x ↦ (hB (mem_range_self x)).trans (le_max_left _ _)⟩

/-- Full Fréchet jets of a translated rescaling cost one inverse scale per
derivative, with no dependence on the translation. -/
theorem rescale_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {m : ℕ} {C : ℝ}
    (hC : ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C) (a : ℝ) (c x : E) :
    ‖iteratedFDeriv ℝ m (fun y ↦ f (a • y - c)) x‖ ≤ C * |a| ^ m := by
  let g : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hg : ‖g‖ ≤ |a| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a)
    intro y
    simp [g, norm_smul, Real.norm_eq_abs]
  have hs : ContDiff ℝ ∞ (fun y ↦ f (y - c)) := hf.comp (contDiff_id.sub contDiff_const)
  change ‖iteratedFDeriv ℝ m ((fun y ↦ f (y - c)) ∘ g) x‖ ≤ _
  rw [g.iteratedFDeriv_comp_right hs x (mod_cast le_top)]
  calc
    ‖(iteratedFDeriv ℝ m (fun y ↦ f (y - c)) (g x)).compContinuousLinearMap (fun _ ↦ g)‖
        ≤ ‖iteratedFDeriv ℝ m (fun y ↦ f (y - c)) (g x)‖ * ∏ _ : Fin m, ‖g‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ m f (g x - c)‖ * ‖g‖ ^ m := by
      rw [iteratedFDeriv_comp_sub]
      simp
    _ ≤ C * |a| ^ m :=
      mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg g) hg m)
        (pow_nonneg (norm_nonneg g) _) ((norm_nonneg _).trans (hC x))

/-- The dyadic coordinate `-log₂ q`. -/
def logCoordinate (q : ℝ) : ℝ := -Real.log q / Real.log 2

/-- A single compact annular profile; its zero extension is smooth at zero. -/
def dyadicProfile (q : ℝ) : ℝ := if 0 < q then lineMask 0 (logCoordinate q) else 0

/-- The dyadic profile is supported on `(1/2, 2)`. -/
theorem dyadicProfile_support : support dyadicProfile = Ioo (1 / 2 : ℝ) 2 := by
  ext q
  by_cases hq : 0 < q
  · change (if 0 < q then lineMask 0 (logCoordinate q) else 0) ≠ 0 ↔ _
    rw [ite_eq_left hq, ← mem_support, lineMask_support]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp [Real.log_inv]
    simp only [logCoordinate, mem_Ioo, lt_div_iff₀ h2, div_lt_iff₀ h2,
      ← Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 1 / 2) hq,
      ← Real.log_lt_log_iff hq two_pos, hhalf, Int.cast_zero, zero_sub, zero_add]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  · simp only [mem_support, dyadicProfile, ite_eq_right hq, ne_eq, not_true_eq_false, mem_Ioo,
      false_iff, not_and]
    exact fun hl _ ↦ hq (by linarith)

/-- The dyadic profile is smooth. -/
theorem dyadicProfile_smooth : ContDiff ℝ ∞ dyadicProfile := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : 0 < q
  · have heq : dyadicProfile =ᶠ[𝓝 q] fun y ↦ lineMask 0 (logCoordinate y) := by
      filter_upwards [Ioi_mem_nhds hq] with y hy
      exact ite_eq_left hy
    exact ((lineMask_smooth 0).contDiffAt.comp q
      (((Real.contDiffAt_log.mpr hq.ne').neg).div_const (Real.log 2))).congr_of_eventuallyEq heq
  · have heq : dyadicProfile =ᶠ[𝓝 q] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (show q < (1 / 2 : ℝ) by linarith)] with y hy
      exact notMem_support.1 fun h ↦ by
        rw [dyadicProfile_support] at h
        exact hy.not_gt h.1
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- The closed support of the dyadic profile is `[1/2, 2]`. -/
theorem dyadicProfile_tsupport : tsupport dyadicProfile = Icc (1 / 2 : ℝ) 2 := by
  rw [tsupport, dyadicProfile_support, closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 2)]

/-- The dyadic scale `2^{-n}` at an integer index. -/
def integerQ (n : ℤ) : ℝ := (2 : ℝ) ^ (-(n : ℝ))

/-- The dyadic scale is positive. -/
private theorem integerQ_pos (n : ℤ) : 0 < integerQ n := Real.rpow_pos_of_pos (by norm_num) _

/-- `log 2^{-n} = -n log 2`. -/
theorem log_integerQ (n : ℤ) : Real.log (integerQ n) = -(n : ℝ) * Real.log 2 :=
  Real.log_rpow (by norm_num) _

/-- At natural indices the dyadic scale is `Q_n`. -/
theorem integerQ_nat (n : ℕ) : integerQ (n : ℤ) = ChartScales.Q n := by rfl

/-- The dyadic mask `χ_n(q)`, the dyadic profile at `q / 2^{-n}`. -/
def dyadicMask (n : ℤ) (q : ℝ) : ℝ := dyadicProfile (q / integerQ n)

/-- Each dyadic mask is smooth. -/
theorem dyadicMask_smooth (n : ℤ) : ContDiff ℝ ∞ (dyadicMask n) :=
  dyadicProfile_smooth.comp (contDiff_id.div_const _)

/-- For `q > 0` the dyadic mask is the line mask at `n` in the dyadic coordinate. -/
theorem dyadicMask_eq_line (n : ℤ) {q : ℝ} (hq : 0 < q) :
    dyadicMask n q = lineMask n (logCoordinate q) := by
  have hcoord : logCoordinate (q / integerQ n) = logCoordinate q - (n : ℝ) := by
    unfold logCoordinate
    rw [Real.log_div hq.ne' (integerQ_pos n).ne', log_integerQ]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))] ; ring
  unfold dyadicMask dyadicProfile
  rw [ite_eq_left (div_pos hq (integerQ_pos n)), hcoord, ← lineMask_eq_translate]

/-- The dyadic mask at `n` is supported on `(Q_n/2, 2Q_n)`. -/
theorem dyadicMask_support (n : ℤ) :
    support (dyadicMask n) = Ioo (integerQ n / 2) (2 * integerQ n) := by
  ext q
  change q / integerQ n ∈ support dyadicProfile ↔ _
  rw [dyadicProfile_support]
  simp only [mem_Ioo]
  rw [lt_div_iff₀ (integerQ_pos n), div_lt_iff₀ (integerQ_pos n)]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The closed support of the dyadic mask at `n` is `[Q_n/2, 2Q_n]`. -/
theorem dyadicMask_tsupport (n : ℤ) :
    tsupport (dyadicMask n) = Icc (integerQ n / 2) (2 * integerQ n) := by
  rw [tsupport, dyadicMask_support, closure_Ioo (by linarith [integerQ_pos n] :
    integerQ n / 2 ≠ 2 * integerQ n)]

/-- Each dyadic mask has compact support. -/
theorem dyadicMask_compactSupport (n : ℤ) : HasCompactSupport (dyadicMask n) := by
  rw [HasCompactSupport, dyadicMask_tsupport]
  exact isCompact_Icc

/-- For `q > 0` the squares of the dyadic masks sum to one. -/
theorem dyadicMask_sum_sq {q : ℝ} (hq : 0 < q) : (∑ᶠ n : ℤ, dyadicMask n q ^ 2) = 1 := by
  simp_rw [dyadicMask_eq_line _ hq]
  exact lineMask_sum_sq _

/-- The dyadic supports are locally finite on the positive `q` axis. -/
theorem dyadicMask_locallyFinite :
    LocallyFinite fun n : ℤ ↦ support (fun q : Ioi (0 : ℝ) ↦ dyadicMask n q) := by
  have hc : Continuous (fun q : Ioi (0 : ℝ) ↦ logCoordinate q) :=
    ((continuous_subtype_val.log (fun q ↦ q.property.ne')).neg).div_const (Real.log 2)
  have hl : LocallyFinite fun n ↦ support (lineMask n) :=
    lineMask_locallyFinite.subset fun _ ↦ subset_closure
  have h := hl.preimage_continuous hc
  convert! h using 1
  funext n
  ext q
  change dyadicMask n q ≠ 0 ↔ lineMask n (logCoordinate q) ≠ 0
  rw [dyadicMask_eq_line n q.property]

/-- The natural bands form a partition on `0 < q ≤ 1`. -/
private theorem dyadicMask_nat_sum_sq {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (∑ᶠ n : ℕ, dyadicMask (n : ℤ) q ^ 2) = 1 := by
  let f : ℤ → ℝ := fun n ↦ dyadicMask n q ^ 2
  have hrange : ∀ n ∈ support f, n ∈ range (fun j : ℕ ↦ (j : ℤ)) := by
    intro n hn
    have hnonneg : 0 ≤ n := by
      by_contra h
      refine hn ?_
      have hm : logCoordinate q ∉ support (lineMask n) := by
        rw [lineMask_support]
        have hl : logCoordinate q ≥ 0 :=
          div_nonneg (neg_nonneg.mpr (Real.log_nonpos hq.le hq1)) (Real.log_pos one_lt_two).le
        have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        exact fun hm ↦ by linarith [hm.2]
      simp only [f, dyadicMask_eq_line n hq, notMem_support.mp hm]
      simp
    exact ⟨n.toNat, Int.toNat_of_nonneg hnonneg⟩
  calc
    (∑ᶠ n : ℕ, dyadicMask (n : ℤ) q ^ 2) = ∑ᶠ n ∈ range (fun j : ℕ ↦ (j : ℤ)), f n :=
      (finsum_mem_range (f := f) (g := fun j : ℕ ↦ (j : ℤ)) Int.ofNat_injective).symm
    _ = ∑ᶠ n ∈ (univ : Set ℤ), f n := by
      apply finsum_mem_inter_support_eq'
      intro n hn
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hrange n hn⟩
    _ = 1 := by rw [finsum_mem_univ]; exact dyadicMask_sum_sq hq

/-- The bands from `N` on partition the smaller range `0 < q ≤ Q_N`. -/
theorem dyadicMask_tail_sum_sq (N : ℕ) {q : ℝ} (hq : 0 < q) (hqN : q ≤ ChartScales.Q N) :
    (∑ᶠ n : ℕ, dyadicMask ((n + N : ℕ) : ℤ) q ^ 2) = 1 := by
  have hq' : 0 < q / integerQ (N : ℤ) := div_pos hq (integerQ_pos _)
  have hq1' : q / integerQ (N : ℤ) ≤ 1 := by
    apply (div_le_one (integerQ_pos _)).mpr
    simpa only [integerQ_nat] using hqN
  have heq : (fun n : ℕ ↦ dyadicMask ((n + N : ℕ) : ℤ) q ^ 2) =
      fun n : ℕ ↦ dyadicMask (n : ℤ) (q / integerQ (N : ℤ)) ^ 2 := by
    funext n
    simp only [dyadicMask, integerQ, Nat.cast_add, Int.cast_add, neg_add,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), div_div, mul_comm]
  rw [heq]
  exact dyadicMask_nat_sum_sq hq' hq1'

/-- The slow mesh `S_n^{-3}`. -/
@[expose] def nativeSpacing (n : ℕ) : ℝ := (ChartScales.S n ^ 3)⁻¹

/-- The slow mesh is positive. -/
theorem nativeSpacing_pos {n : ℕ} (hn : 1 ≤ n) : 0 < nativeSpacing n :=
  inv_pos.mpr (pow_pos (ChartScales.S_pos hn) _)

/-- The three-coordinate squared partition at slow mesh `S_n^(-3)`. -/
@[expose] def slowMask (n : ℕ) (k : SlotColoring.Grid) (x : SlotColoring.Position) : ℝ :=
  productMask (nativeSpacing n) k x

/-- Each slow mask is smooth. -/
theorem slowMask_smooth (n : ℕ) (k : SlotColoring.Grid) : ContDiff ℝ ∞ (slowMask n k) :=
  productMask_smooth _ _

/-- The closed support of a slow mask lies in the box of half-width one mesh length. -/
theorem slowMask_tsupport_subset {n : ℕ} (hn : 1 ≤ n) (k : SlotColoring.Grid) :
    tsupport (slowMask n k) ⊆ Set.pi univ (fun j ↦
      Icc (nativeSpacing n * k j - nativeSpacing n) (nativeSpacing n * k j + nativeSpacing n)) :=
  productMask_tsupport_subset _ (nativeSpacing_pos hn) _

/-- Every fixed jet costs the fixed power `S^(3m)`, uniformly in all grid nodes. -/
theorem slowMask_all_jet_bounds (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (k : SlotColoring.Grid) (x : SlotColoring.Position),
      ‖iteratedFDeriv ℝ m (slowMask n k) x‖ ≤ C * ChartScales.S n ^ (3 * m) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_jet_bound (productMask_smooth (d := 3) 1 0)
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_closure
      (productMask_tsupport_subset 1 zero_lt_one 0)) m
  refine ⟨C, hC, fun n hn k x ↦ ?_⟩
  let δ := nativeSpacing n
  have hδ : 0 < δ := nativeSpacing_pos hn
  have heq : productMask δ k = fun y ↦ productMask 1 0 (δ⁻¹ • y - fun j ↦ (k j : ℝ)) := by
    funext y
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [gridMask, lineMask_eq_translate]
    simp [gridMask, div_eq_mul_inv, mul_comm]
  unfold slowMask
  rw [heq]
  simpa [δ, abs_inv, abs_of_pos hδ, nativeSpacing, ← pow_mul,
    abs_of_pos (ChartScales.S_pos hn)] using
    rescale_jet_bound (productMask_smooth 1 0) hbound δ⁻¹ (fun j ↦ (k j : ℝ)) x

/-- The coordinate rescalings `x_j ↦ x_j / Q_n^{e_j}`, with the exponents `e = (1/2, D, 1)` of the
chart `C_ℓ` of Section 6.2. -/
@[expose] def slowCoordinates (D : ℝ) (n : ℕ) (x : SlotColoring.Position) : SlotColoring.Position :=
  fun j ↦ x j / ChartScales.Q n ^ SlotColoring.axisExponent D j

/-- The slow mask read in the slow coordinates. -/
@[expose]
def physicalSlowMask (D : ℝ) (n : ℕ) (k : SlotColoring.Grid) (x : SlotColoring.Position) : ℝ :=
  slowMask n k (slowCoordinates D n x)

/-- The squares of the physical slow masks sum to one. -/
theorem physicalSlowMask_sum_sq (D : ℝ) (n : ℕ) (x : SlotColoring.Position) :
    (∑ᶠ k : SlotColoring.Grid, physicalSlowMask D n k x ^ 2) = 1 :=
  productMask_sum_sq _ _

/-- The supports of the physical slow masks are locally finite. -/
theorem physicalSlowMask_locallyFinite (D : ℝ) (n : ℕ) :
    LocallyFinite fun k ↦ support (physicalSlowMask D n k) := by
  have hl : LocallyFinite fun k ↦ support (slowMask n k) :=
    productMask_locallyFinite _
  exact hl.preimage_continuous (continuous_pi fun j ↦ (continuous_apply j).div_const _)

/-- The closed support of a physical slow mask lies in the box of half-width one physical width. -/
private theorem physicalSlowMask_tsupport_smallBox (D : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (k : SlotColoring.Grid) :
    tsupport (physicalSlowMask D n k) ⊆ Set.pi univ (fun j ↦
      Icc (SlotColoring.width D j n * k j - SlotColoring.width D j n)
        (SlotColoring.width D j n * k j + SlotColoring.width D j n)) := by
  apply closure_minimal
  · intro x hx j _
    have hs : slowCoordinates D n x ∈ support (productMask (nativeSpacing n) k) := hx
    rw [productMask_support] at hs
    have hj := mem_iInter.mp hs j
    change x j / ChartScales.Q n ^ SlotColoring.axisExponent D j ∈
      support (gridMask (nativeSpacing n) (k j)) at hj
    rw [gridMask_support _ (nativeSpacing_pos hn)] at hj
    have hp : 0 < ChartScales.Q n ^ SlotColoring.axisExponent D j :=
      Real.rpow_pos_of_pos (ChartScales.Q_pos n) _
    have hlo := (lt_div_iff₀ hp).mp hj.1
    have hhi := (div_lt_iff₀ hp).mp hj.2
    have hw : SlotColoring.width D j n =
        ChartScales.Q n ^ SlotColoring.axisExponent D j * nativeSpacing n := by
      unfold SlotColoring.width
      rw [SlotColoring.spacing_eq_scaled_mesh]
      simp only [ChartScales.Q, nativeSpacing, ChartScales.S, one_div]
    change x j ∈ Icc (SlotColoring.width D j n * k j - SlotColoring.width D j n)
      (SlotColoring.width D j n * k j + SlotColoring.width D j n)
    rw [hw]
    constructor <;> nlinarith
  · exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed

/-- The mask supports lie inside the enlarged boxes colored in `SlotColoring`, for either
pulse sign. -/
theorem physicalSlowMask_tsupport_subset_physicalBox (D : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (k : SlotColoring.Grid) (sign : Bool) :
    tsupport (physicalSlowMask D n k) ⊆ SlotColoring.physicalBox D (n, k, sign) := by
  intro x hx j
  have hj := physicalSlowMask_tsupport_smallBox D hn k hx j (mem_univ j)
  have hp := SlotColoring.width_pos D j hn
  change |x j - SlotColoring.width D j n * (k j : ℝ)| ≤ 2 * SlotColoring.width D j n
  rw [abs_le]
  constructor <;> linarith [hj.1, hj.2]

/-- Pairwise intersections of a locally finite family with locally finite subfamilies are locally
finite. -/
theorem locallyFinite_pair_inter {ι κ X : Type*} [TopologicalSpace X]
    {U : ι → Set X} {V : ι → κ → Set X}
    (hU : LocallyFinite U) (hV : ∀ i, LocallyFinite (V i)) :
    LocallyFinite fun p : ι × κ ↦ U p.1 ∩ V p.1 p.2 := by
  classical
  intro x
  obtain ⟨B, hB, hfB⟩ := hU x
  choose W hW hfW using fun i ↦ hV i x
  let F : Finset ι := hfB.toFinset
  let P : Finset (ι × κ) := F.biUnion fun i ↦ (hfW i).toFinset.image fun k ↦ (i, k)
  refine ⟨B ∩ ⋂ i ∈ F, W i, inter_mem hB ((biInter_finset_mem F).mpr (fun i _ ↦ hW i)),
    P.finite_toSet.subset ?_⟩
  rintro ⟨i, k⟩ ⟨y, ⟨hyU, hyV⟩, hyB, hyW⟩
  have hi : i ∈ F := hfB.mem_toFinset.mpr ⟨y, hyU, hyB⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨i, hi, Finset.mem_image.mpr ⟨k, ?_, rfl⟩⟩
  exact (hfW i).mem_toFinset.mpr ⟨y, hyV, mem_iInter₂.mp hyW i hi⟩

end NavierStokes.SquaredPartition
