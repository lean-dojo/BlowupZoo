/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.TailStatements
public import PDE.Analysis.Calculus.Deriv
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Topology.Continuity

/-!
# An inequality of Hardy type with the constant 2 outside a square of the quarter plane

Outside a square of the quarter plane `r, z > 0`, a `C¹` function `g` of compact support that
vanishes on the line `z = 0` satisfies `2 ∫ g²/ρ² r ≤ ∫ |∇g|² r`, with `ρ² = r² + z²`. The main
result is `Breakdown.CertCell.TailBand.squareExteriorSmoothStatement`: this bound, and a second form
for `g` that vanishes on the axis `r = 0`, with the extra term `g²/r²` on the right. The proof uses
the divergence theorem on rectangles. `Breakdown.CertCell.TailBand.squareExteriorSpaceSmooth_of` and
`Breakdown.CertCell.TailBand.modeSquareInverseSquare_of_smooth` take the statement as their
hypothesis.

## Motivation

On the exterior of a square the cell layer bounds the term `|v|²/ρ²` of a mode by its gradient
with the constant 2 (an exterior condition asks for `inverseSquareConst ≤ 2` there). Where does
this constant come from? This module proves the inequality for `C¹` functions of compact
support of the variables `(r, z)`, in two forms: for a function that vanishes on the line
`z = 0` and for one that vanishes on the axis `r = 0`. It serves the treatment of the exterior
of the mesh in the cell layer (question `unforced`).

## The idea

Write `p = (r, z)` and `ρ² = r² + z²`. The region `planeSquareExterior R` is the set
`r > 0`, `z > 0`, `r > R` or `z > R`. For a vector field `W = (W₁, W₂)` the divergence theorem
on a rectangle expresses `∫ (2 g ∇g·W + g² div W)` by the boundary integrals of `g² W·n`. The
inequality `2 g ∇g·W ≤ |∇g|² r + g² |W|²/r` holds at every point. In the first form take
`W = (-2r²/ρ², r(r² - z²)/(zρ²))`: then `|W|²/r + div W = -2r/ρ²`. In the second form take
`W = ((z² - r²)/ρ², -2rz/ρ²)`: then `div W = -2r/ρ²` and `|W|²/r = 1/r`, which is the origin of
the term `g²/r²` on the right. So the integrand is at most the difference of the two sides of
the claim. The exterior of the square is cut into the rectangles `[0, L] × [R, L]` and
`[R, L] × [ε, R]`, with `L` beyond the support of `g`. The boundary terms on the two inner
sides of the square have the favourable sign, those on the outer sides vanish, and the term on
the axis vanishes. In the first form the term on the line `z = ε` tends to zero with `ε`,
because `|g(r, ε)| ≤ K ε`.

## Main results

* **definition** `Breakdown.CertCell.TailBand.SquareExteriorAxialSmoothStatement`: for `R > 0`
  and every `C¹` function `g` of compact support on `ℝ²` with `g(x, 0) = 0` for all `x`,
  `2 ∫ g²/ρ² r ≤ ∫ (|∂_r g|² + |∂_z g|²) r` over `planeSquareExterior R`.
* **definition** `Breakdown.CertCell.TailBand.SquareExteriorTransverseSmoothStatement`: for
  `g` with `g(0, z) = 0` for all `z` instead,
  `2 ∫ g²/ρ² r ≤ ∫ (|∂_r g|² + |∂_z g|² + g²/r²) r` over the same region.
* **definition** `Breakdown.CertCell.TailBand.SquareExteriorSmoothStatement`: the conjunction
  of the two statements.
* **general lemma** `Breakdown.CertCell.TailBand.squareExteriorAxialSmoothStatement`,
  `Breakdown.CertCell.TailBand.squareExteriorTransverseSmoothStatement`,
  `Breakdown.CertCell.TailBand.squareExteriorSmoothStatement`: the three statements hold.

The module has 29 private lemmas: the divergence theorem on a rectangle, the derivatives of
the two fields `W`, the two pointwise inequalities, and integrability on the region.

## Relations

The region `Breakdown.CertCell.TailBand.planeSquareExterior` and
`Breakdown.CertCell.TailBand.planeRadius` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`, which the module reaches through
`NavierStokes.Unforced.CertCell.TailStatements`. The proposition
`SquareExteriorSmoothStatement` is the hypothesis of
`Breakdown.CertCell.TailBand.squareExteriorSpaceSmooth_of`
(`NavierStokes.Unforced.CertCell.TailSquareTransfer`) and of
`Breakdown.CertCell.TailBand.modeSquareInverseSquare_of_smooth`
(`NavierStokes.Unforced.CertCell.TailSquareModes`).
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` uses the theorem
`squareExteriorSmoothStatement`.

## What stays open

Nothing: the two inequalities are proved as stated, for every `R > 0`. They do not mention the
equations.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace TailBand

/-- The inequality of Hardy type with the constant `2` outside a square, for functions that vanish
on the line `z = 0`, as a proposition. For `0 < R` and every `C¹` function `g` of compact support on
`ℝ × ℝ` with `g (x, 0) = 0` for all `x`, `ENNReal.ofReal 2 * ∫⁻ p in planeSquareExterior R,
ENNReal.ofReal (g p ^ 2 / planeRadius p ^ 2 * p.1) ≤ ∫⁻ p in planeSquareExterior R, ENNReal.ofReal
((fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2) * p.1)`. -/
def SquareExteriorAxialSmoothStatement : Prop :=
  ∀ R : ℝ, 0 < R → ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → (∀ x, g (x, 0) = 0) →
    ENNReal.ofReal 2 * ∫⁻ p in planeSquareExterior R, ENNReal.ofReal (g p ^ 2 / planeRadius p ^ 2 * p.1)
      ≤ ∫⁻ p in planeSquareExterior R,
          ENNReal.ofReal ((fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2) * p.1)

/-- The inequality of Hardy type with the constant `2` outside a square, for functions that vanish
on the axis `r = 0`, as a proposition. For `0 < R` and every `C¹` function `g` of compact support on
`ℝ × ℝ` with `g (0, z) = 0` for all `z`, `ENNReal.ofReal 2 * ∫⁻ p in planeSquareExterior R,
ENNReal.ofReal (g p ^ 2 / planeRadius p ^ 2 * p.1) ≤ ∫⁻ p in planeSquareExterior R, ENNReal.ofReal
((fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2 + g p ^ 2 / p.1 ^ 2) * p.1)`. -/
def SquareExteriorTransverseSmoothStatement : Prop :=
  ∀ R : ℝ, 0 < R → ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → (∀ z, g (0, z) = 0) →
    ENNReal.ofReal 2 * ∫⁻ p in planeSquareExterior R, ENNReal.ofReal (g p ^ 2 / planeRadius p ^ 2 * p.1)
      ≤ ∫⁻ p in planeSquareExterior R,
          ENNReal.ofReal ((fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2 + g p ^ 2 / p.1 ^ 2) * p.1)

/-- The conjunction of `SquareExteriorAxialSmoothStatement` and
`SquareExteriorTransverseSmoothStatement`. These are the two inequalities of Hardy type with the
constant `2` on `planeSquareExterior R`, for `C¹` functions of compact support that vanish on the
line `z = 0` and on the axis `r = 0`. The second has the extra term `g p ^ 2 / p.1 ^ 2` on the
right. -/
def SquareExteriorSmoothStatement : Prop :=
  SquareExteriorAxialSmoothStatement ∧ SquareExteriorTransverseSmoothStatement


private lemma sq_planeRadius (p : ℝ × ℝ) : planeRadius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma measurableSet_exterior (R ε : ℝ) :
    MeasurableSet (planeSquareExterior R ∩ {p : ℝ × ℝ | ε < p.2}) :=
  ((measurableSet_Ioi.prod measurableSet_Ioi).inter
    ((measurableSet_lt measurable_const measurable_fst).union
      (measurableSet_lt measurable_const measurable_snd))).inter
    (measurableSet_lt measurable_const measurable_snd)

private lemma support_bound {g : ℝ × ℝ → ℝ} (hs : HasCompactSupport g) (R : ℝ) :
    ∃ L, R < L ∧ ∀ p : ℝ × ℝ, (L ≤ p.1 ∨ L ≤ p.2) → g p = 0 ∧ fderiv ℝ g p = 0 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hs.isCompact.isBounded
  refine ⟨max r R + 1, by linarith [le_max_right r R], fun p hp => ?_⟩
  have hn : p ∉ tsupport g := by
    intro h
    have h1 : ‖p‖ ≤ r := by simpa using hr h
    have h2 := le_max_left r R
    rcases hp with hp | hp
    · have := (le_abs_self p.1).trans ((Real.norm_eq_abs p.1).symm ▸ norm_fst_le p)
      linarith
    · have := (le_abs_self p.2).trans ((Real.norm_eq_abs p.2).symm ▸ norm_snd_le p)
      linarith
  exact ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn⟩

private lemma split_exterior {φ : ℝ × ℝ → ℝ} {R L ε : ℝ} (hε : 0 ≤ ε) (hεR : ε < R)
    (hz : ∀ p : ℝ × ℝ, (L ≤ p.1 ∨ L ≤ p.2) → φ p = 0)
    (h1 : IntegrableOn φ (Icc (0, R) (L, L))) (h2 : IntegrableOn φ (Icc (R, ε) (L, R))) :
    ∫ p in planeSquareExterior R ∩ {p | ε < p.2}, φ p
      = (∫ p in Icc (0, R) (L, L), φ p) + ∫ p in Icc (R, ε) (L, R), φ p := by
  have e1 : (Ioc 0 L ×ˢ Ioc R L : Set (ℝ × ℝ)) =ᵐ[volume] Icc ((0 : ℝ), R) (L, L) := by
    rw [Icc_prod_eq]
    exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc
  have e2 : (Ioc R L ×ˢ Ioc ε R : Set (ℝ × ℝ)) =ᵐ[volume] Icc (R, ε) (L, R) := by
    rw [Icc_prod_eq]
    exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc
  have hsub : Ioc 0 L ×ˢ Ioc R L ∪ Ioc R L ×ˢ Ioc ε R ⊆ planeSquareExterior R ∩ {p | ε < p.2} := by
    rintro p (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
    · exact ⟨⟨⟨h1, mem_Ioi.2 (by linarith)⟩, Or.inr h3⟩, show ε < p.2 by linarith⟩
    · exact ⟨⟨⟨mem_Ioi.2 (by linarith), mem_Ioi.2 (by linarith)⟩, Or.inl h1⟩, h3⟩
  have hdis : Disjoint (Ioc 0 L ×ˢ Ioc R L : Set (ℝ × ℝ)) (Ioc R L ×ˢ Ioc ε R) :=
    Set.disjoint_left.2 fun p h1 h2 => by linarith [h1.2.1, h2.2.2]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_exterior R ε) hsub ?_,
    setIntegral_union hdis (measurableSet_Ioc.prod measurableSet_Ioc) (h1.congr_set_ae e1)
      (h2.congr_set_ae e2), setIntegral_congr_set e1, setIntegral_congr_set e2]
  rintro p ⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hn⟩
  refine hz p ?_
  by_contra h
  push Not at h
  apply hn
  by_cases hR : R < p.2
  · exact Or.inl ⟨⟨hp1, h.1.le⟩, ⟨hR, h.2.le⟩⟩
  · push Not at hR
    exact Or.inr ⟨⟨hp3.resolve_right (not_lt.2 hR), h.1.le⟩, ⟨hp4, hR⟩⟩

private lemma two_box {g W₁ W₂ D₁ D₂ φ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hg : ContDiff ℝ 1 g) (hW₁ : ContDiffOn ℝ 1 W₁ U) (hW₂ : ContDiffOn ℝ 1 W₂ U)
    (hD₁ : ∀ x ∈ U, HasDerivAt (fun t => W₁ (t, x.2)) (D₁ x) x.1)
    (hD₂ : ∀ x ∈ U, HasDerivAt (fun t => W₂ (x.1, t)) (D₂ x) x.2)
    {R L ε : ℝ} (hε : 0 ≤ ε) (hεR : ε < R) (hRL : R < L)
    (hT : Icc (0, R) (L, L) ⊆ U) (hS : Icc (R, ε) (L, R) ⊆ U)
    (hgL : ∀ p : ℝ × ℝ, (L ≤ p.1 ∨ L ≤ p.2) → g p = 0)
    (hφz : ∀ p : ℝ × ℝ, (L ≤ p.1 ∨ L ≤ p.2) → φ p = 0)
    (hφT : IntegrableOn φ (Icc (0, R) (L, L))) (hφS : IntegrableOn φ (Icc (R, ε) (L, R)))
    (hle : ∀ x ∈ Icc (0, R) (L, L) ∪ Icc (R, ε) (L, R),
      2 * g x * (fderiv ℝ g x (1, 0) * W₁ x + fderiv ℝ g x (0, 1) * W₂ x)
        + g x ^ 2 * (D₁ x + D₂ x) ≤ φ x)
    (haxis : ∀ t, g (0, t) ^ 2 * W₁ (0, t) = 0) :
    -(∫ t in (0)..R, g (t, R) ^ 2 * W₂ (t, R)) - (∫ t in R..L, g (t, ε) ^ 2 * W₂ (t, ε))
        - ∫ t in ε..R, g (R, t) ^ 2 * W₁ (R, t)
      ≤ ∫ p in planeSquareExterior R ∩ {p | ε < p.2}, φ p := by
  have hR : 0 < R := hε.trans_lt hεR
  obtain ⟨iT, eT⟩ := integral_divergence_sq_mul_prod_Icc hU hg hW₁ hW₂ hD₁ hD₂ (hR.le.trans hRL.le) hRL.le hT
  obtain ⟨iS, eS⟩ := integral_divergence_sq_mul_prod_Icc hU hg hW₁ hW₂ hD₁ hD₂ hRL.le hεR.le hS
  have mT := setIntegral_mono_on iT hφT measurableSet_Icc (fun x hx => hle x (Or.inl hx))
  have mS := setIntegral_mono_on iS hφS measurableSet_Icc (fun x hx => hle x (Or.inr hx))
  rw [eT] at mT
  rw [eS] at mS
  rw [split_exterior hε hεR hφz hφT hφS]
  have z1 : ∫ t in (0 : ℝ)..L, g (t, L) ^ 2 * W₂ (t, L) = 0 :=
    intervalIntegral_eq_zero_of_forall_eq_zero fun t => by simp [hgL (t, L) (Or.inr le_rfl)]
  have z2 : ∫ t in R..L, g (L, t) ^ 2 * W₁ (L, t) = 0 :=
    intervalIntegral_eq_zero_of_forall_eq_zero fun t => by simp [hgL (L, t) (Or.inl le_rfl)]
  have z3 : ∫ t in R..L, g (0, t) ^ 2 * W₁ (0, t) = 0 := intervalIntegral_eq_zero_of_forall_eq_zero haxis
  have z4 : ∫ t in ε..R, g (L, t) ^ 2 * W₁ (L, t) = 0 :=
    intervalIntegral_eq_zero_of_forall_eq_zero fun t => by simp [hgL (L, t) (Or.inl le_rfl)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sq_mul_of_continuousOn (c := R) (a := 0) (b := R) hg.continuous hW₂.continuousOn fun t ht => by
      rw [uIcc_of_le hR.le] at ht
      exact hT ⟨⟨ht.1, le_rfl⟩, ⟨by linarith [ht.2], hRL.le⟩⟩)
    (intervalIntegrable_sq_mul_of_continuousOn (c := R) (a := R) (b := L) hg.continuous hW₂.continuousOn fun t ht => by
      rw [uIcc_of_le hRL.le] at ht
      exact hT ⟨⟨by linarith [ht.1], le_rfl⟩, ⟨ht.2, hRL.le⟩⟩)
  rw [z1, z2, z3, ← hsplit] at mT
  rw [z4] at mS
  linarith

lemma measurableSet_square (R : ℝ) : MeasurableSet (planeSquareExterior R) :=
  (measurableSet_Ioi.prod measurableSet_Ioi).inter
    ((measurableSet_lt measurable_const measurable_fst).union
      (measurableSet_lt measurable_const measurable_snd))

private lemma ratio_integrable {R : ℝ} (hR : 0 < R) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) {s : Set (ℝ × ℝ)} (hsm : MeasurableSet s)
    (h0 : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) (hq : ∀ p ∈ s, R ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) :
    IntegrableOn (fun p : ℝ × ℝ => g p ^ 2 / (p.1 ^ 2 + p.2 ^ 2) * p.1) s := by
  obtain ⟨L, -, hL⟩ := support_bound hs R
  obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hs
  have hgm : Measurable g := hg.continuous.measurable
  refine integrableOn_quadrant_of_bounded_of_support hsm (by fun_prop) (L := L) (C := M ^ 2 / R ^ 2 * L) h0
    (fun p hp hpL => ?_) (fun p hp => by simp [(hL p hp).1])
  have hp1 := (h0 p hp).1
  have hq' := hq p hp
  rw [abs_of_nonneg (by positivity)]
  have h1 : g p ^ 2 ≤ M ^ 2 := by
    have := hM p
    rw [Real.norm_eq_abs] at this
    exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  gcongr

private lemma axis_integrable {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g)
    (h0 : ∀ z, g (0, z) = 0) {s : Set (ℝ × ℝ)} (hsm : MeasurableSet s)
    (hs0 : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    IntegrableOn (fun p : ℝ × ℝ => g p ^ 2 / p.1 ^ 2 * p.1) s := by
  obtain ⟨L, hL0, hL⟩ := support_bound hs 0
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hg one_ne_zero
  have hgm : Measurable g := hg.continuous.measurable
  refine integrableOn_quadrant_of_bounded_of_support hsm (by fun_prop) (L := L) (C := (K : ℝ) ^ 2 * L) hs0
    (fun p hp hpL => ?_) (fun p hp => by simp [(hL p hp).1])
  have hp1 := (hs0 p hp).1
  have hb := abs_le_mul_abs_fst_of_lipschitzWith hK h0 p
  rw [abs_of_nonneg hp1] at hb
  rcases hp1.eq_or_lt with h | h
  · rw [← h]
    simp only [mul_zero, abs_zero]
    exact mul_nonneg (sq_nonneg _) hL0.le
  rw [abs_of_nonneg (by positivity)]
  have h1 : g p ^ 2 ≤ ((K : ℝ) * p.1) ^ 2 :=
    sq_le_sq' (by linarith [(abs_le.1 hb).1]) (abs_le.1 hb).2
  calc g p ^ 2 / p.1 ^ 2 * p.1 ≤ ((K : ℝ) * p.1) ^ 2 / p.1 ^ 2 * p.1 := by gcongr
    _ = (K : ℝ) ^ 2 * p.1 := by field_simp
    _ ≤ (K : ℝ) ^ 2 * L := by gcongr

private lemma to_lintegral {R : ℝ} {g F : ℝ × ℝ → ℝ} (hFi : IntegrableOn F (planeSquareExterior R))
    (hNi : IntegrableOn (fun p : ℝ × ℝ => g p ^ 2 / (p.1 ^ 2 + p.2 ^ 2) * p.1) (planeSquareExterior R))
    (hF0 : ∀ p ∈ planeSquareExterior R, 0 ≤ F p)
    (h : 2 * ∫ p in planeSquareExterior R, g p ^ 2 / (p.1 ^ 2 + p.2 ^ 2) * p.1
      ≤ ∫ p in planeSquareExterior R, F p) :
    ENNReal.ofReal 2 * ∫⁻ p in planeSquareExterior R, ENNReal.ofReal (g p ^ 2 / planeRadius p ^ 2 * p.1)
      ≤ ∫⁻ p in planeSquareExterior R, ENNReal.ofReal (F p) := by
  have hQ := measurableSet_square R
  simp_rw [sq_planeRadius]
  rw [← ofReal_integral_eq_lintegral_ofReal hNi (ae_restrict_of_forall_mem hQ fun p hp =>
      mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (le_of_lt hp.1.1)),
    ← ofReal_integral_eq_lintegral_ofReal hFi (ae_restrict_of_forall_mem hQ hF0),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h

private lemma axial_main {R : ℝ} (hR : 0 < R) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (h0 : ∀ x, g (x, 0) = 0) :
    2 * ∫ p in planeSquareExterior R, g p ^ 2 / (p.1 ^ 2 + p.2 ^ 2) * p.1
      ≤ ∫ p in planeSquareExterior R, (fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2) * p.1 := by
  obtain ⟨L, hRL, hL⟩ := support_bound hs R
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hg one_ne_zero
  have hP := integrable_fderiv_sq_add_sq_mul_fst hg hs
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have hW₁ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => -2 * p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)) {p | 0 < p.2} :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx => by
      have : 0 < x.2 := hx
      positivity
  have hW₂ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.1 * (p.1 ^ 2 - p.2 ^ 2) / (p.2 * (p.1 ^ 2 + p.2 ^ 2)))
      {p | 0 < p.2} :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx => by
      have : 0 < x.2 := hx
      positivity
  have hN : ∀ s : Set (ℝ × ℝ), MeasurableSet s → (∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) →
      (∀ p ∈ s, R ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) →
      IntegrableOn (fun p : ℝ × ℝ => (fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2) * p.1
        - 2 * (g p ^ 2 / (p.1 ^ 2 + p.2 ^ 2) * p.1)) s := fun s hsm h0s hqs =>
    hP.integrableOn.sub ((ratio_integrable hR hg hs hsm h0s hqs).const_mul 2)
  have key : ∀ ε, 0 < ε → ε < R → -((L - R) * ((K : ℝ) ^ 2 * ε * L)) ≤
      ∫ p in planeSquareExterior R ∩ {p | ε < p.2},
        ((fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2) * p.1
          - 2 * (g p ^ 2 / (p.1 ^ 2 + p.2 ^ 2) * p.1)) := by
    intro ε hε hεR
    have hT : Icc (0, R) (L, L) ⊆ {p : ℝ × ℝ | 0 < p.2} := fun x hx => hR.trans_le hx.1.2
    have hS : Icc (R, ε) (L, R) ⊆ {p : ℝ × ℝ | 0 < p.2} := fun x hx => hε.trans_le hx.1.2
    refine le_trans ?_ (two_box hU hg hW₁ hW₂ (fun x hx => hasDerivAt_neg_sq_div_sq_add_sq x hx)
      (fun x hx => hasDerivAt_mul_sq_sub_sq_div_mul x hx) hε.le hεR hRL hT hS (fun p hp => (hL p hp).1)
      (fun p hp => by simp [(hL p hp).1, (hL p hp).2])
      (hN _ measurableSet_Icc (fun x hx => ⟨hx.1.1, hR.le.trans hx.1.2⟩)
        (fun x hx => by nlinarith [hx.1.2, sq_nonneg x.1]))
      (hN _ measurableSet_Icc (fun x hx => ⟨hR.le.trans hx.1.1, hε.le.trans hx.1.2⟩)
        (fun x hx => by nlinarith [hx.1.1, sq_nonneg x.2]))
      (fun x hx => ?_) (fun t => by simp))
    swap
    · rcases hx with hx | hx
      · exact young_rational_weights_le hx.1.1 (hR.trans_le hx.1.2)
      · exact young_rational_weights_le (hR.le.trans hx.1.1) (hε.trans_le hx.1.2)
    have hA : ∫ t in (0)..R, g (t, R) ^ 2 * (t * (t ^ 2 - R ^ 2) / (R * (t ^ 2 + R ^ 2))) ≤ 0 := by
      have := intervalIntegral.integral_nonneg (μ := volume) (f := fun t =>
        -(g (t, R) ^ 2 * (t * (t ^ 2 - R ^ 2) / (R * (t ^ 2 + R ^ 2))))) hR.le fun t ht => by
          have h1 : t * (t ^ 2 - R ^ 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ht.1 (by nlinarith [ht.1, ht.2])
          have h2 : t * (t ^ 2 - R ^ 2) / (R * (t ^ 2 + R ^ 2)) ≤ 0 :=
            div_nonpos_iff.2 (Or.inr ⟨h1, by positivity⟩)
          exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h2)
      rw [intervalIntegral.integral_neg] at this
      linarith
    have hC : ∫ t in ε..R, g (R, t) ^ 2 * (-2 * R ^ 2 / (R ^ 2 + t ^ 2)) ≤ 0 := by
      have := intervalIntegral.integral_nonneg (μ := volume) (f := fun t =>
        -(g (R, t) ^ 2 * (-2 * R ^ 2 / (R ^ 2 + t ^ 2)))) hεR.le fun t _ => by
          have h2 : -2 * R ^ 2 / (R ^ 2 + t ^ 2) ≤ 0 :=
            div_nonpos_iff.2 (Or.inr ⟨by nlinarith, by positivity⟩)
          exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h2)
      rw [intervalIntegral.integral_neg] at this
      linarith
    have hB : ∫ t in R..L, g (t, ε) ^ 2 * (t * (t ^ 2 - ε ^ 2) / (ε * (t ^ 2 + ε ^ 2)))
        ≤ (L - R) * ((K : ℝ) ^ 2 * ε * L) := by
      have hi := intervalIntegrable_sq_mul_of_continuousOn (c := ε) (a := R) (b := L) hg.continuous hW₂.continuousOn
        fun t _ => hε
      have := intervalIntegral.integral_mono_on hRL.le hi intervalIntegrable_const
        (fun t ht => show g (t, ε) ^ 2 * (t * (t ^ 2 - ε ^ 2) / (ε * (t ^ 2 + ε ^ 2)))
          ≤ (K : ℝ) ^ 2 * ε * L from by
          have ht0 : 0 ≤ t := hR.le.trans ht.1
          have hb := abs_le_mul_abs_snd_of_lipschitzWith hK h0 (t, ε)
          rw [abs_of_pos hε] at hb
          have hg2 : g (t, ε) ^ 2 ≤ ((K : ℝ) * ε) ^ 2 :=
            sq_le_sq' (by linarith [(abs_le.1 hb).1]) (abs_le.1 hb).2
          have hw : t * (t ^ 2 - ε ^ 2) / (ε * (t ^ 2 + ε ^ 2)) ≤ t / ε := by
            rw [div_le_div_iff₀ (by positivity) hε]
            nlinarith [sq_nonneg ε, sq_nonneg t, mul_nonneg ht0 (sq_nonneg ε)]
          calc g (t, ε) ^ 2 * (t * (t ^ 2 - ε ^ 2) / (ε * (t ^ 2 + ε ^ 2)))
              ≤ g (t, ε) ^ 2 * (t / ε) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
            _ ≤ ((K : ℝ) * ε) ^ 2 * (t / ε) :=
              mul_le_mul_of_nonneg_right hg2 (div_nonneg ht0 hε.le)
            _ = (K : ℝ) ^ 2 * ε * t := by field_simp
            _ ≤ (K : ℝ) ^ 2 * ε * L := by gcongr; exact ht.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      exact this
    dsimp only at hA hB hC ⊢
    linarith
  have hQ := measurableSet_square R
  set εs : ℕ → ℝ := fun n => R / 2 * (1 / ((n : ℝ) + 1)) with hεs
  have hεpos : ∀ n, 0 < εs n := fun n => by positivity
  have hεlt : ∀ n, εs n < R := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [hεs]
    nlinarith
  have hmono : Monotone fun n => planeSquareExterior R ∩ {p : ℝ × ℝ | εs n < p.2} := by
    intro n m hnm p hp
    refine ⟨hp.1, show εs m < p.2 from lt_of_le_of_lt ?_ (show εs n < p.2 from hp.2)⟩
    simp only [hεs]
    gcongr
  have hunion : (⋃ n, planeSquareExterior R ∩ {p : ℝ × ℝ | εs n < p.2}) = planeSquareExterior R := by
    refine Subset.antisymm (iUnion_subset fun n => inter_subset_left) fun p hp => ?_
    have hp2 : 0 < p.2 := hp.1.2
    obtain ⟨n, hn⟩ := exists_nat_gt (R / 2 / p.2)
    refine mem_iUnion.2 ⟨n, hp, ?_⟩
    show R / 2 * (1 / ((n : ℝ) + 1)) < p.2
    rw [div_lt_iff₀ hp2] at hn
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hint := hN _ hQ (fun p hp => ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩) (fun p hp => by
    rcases hp.2 with h | h
    · nlinarith [sq_nonneg p.2]
    · nlinarith [sq_nonneg p.1])
  have ht := tendsto_setIntegral_of_monotone (fun n => measurableSet_exterior R (εs n)) hmono
    (by rw [hunion]; exact hint)
  rw [hunion] at ht
  have hlow := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (-((L - R) * ((K : ℝ) ^ 2 * (R / 2) * L)))
  rw [mul_zero] at hlow
  have h := le_of_tendsto_of_tendsto' hlow ht fun n => by
    have := key (εs n) (hεpos n) (hεlt n)
    simp only [hεs] at this
    linarith
  rw [integral_sub hP.integrableOn ((ratio_integrable hR hg hs hQ
    (fun p hp => ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩) (fun p hp => by
      rcases hp.2 with h | h
      · nlinarith [sq_nonneg p.2]
      · nlinarith [sq_nonneg p.1])).const_mul 2), integral_const_mul] at h
  linarith

private lemma transverse_main {R : ℝ} (hR : 0 < R) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (h0 : ∀ z, g (0, z) = 0) :
    2 * ∫ p in planeSquareExterior R, g p ^ 2 / (p.1 ^ 2 + p.2 ^ 2) * p.1
      ≤ ∫ p in planeSquareExterior R,
          (fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2 + g p ^ 2 / p.1 ^ 2) * p.1 := by
  obtain ⟨L, hRL, hL⟩ := support_bound hs R
  have hP := integrable_fderiv_sq_add_sq_mul_fst hg hs
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1 ^ 2 + p.2 ^ 2} := isOpen_lt continuous_const (by fun_prop)
  have hW₁ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2))
      {p | 0 < p.1 ^ 2 + p.2 ^ 2} :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx => ne_of_gt hx
  have hW₂ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => -2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2))
      {p | 0 < p.1 ^ 2 + p.2 ^ 2} :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx => ne_of_gt hx
  have hF : ∀ s : Set (ℝ × ℝ), MeasurableSet s → (∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) →
      IntegrableOn (fun p : ℝ × ℝ =>
        (fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2 + g p ^ 2 / p.1 ^ 2) * p.1) s :=
    fun s hsm h0s => (hP.integrableOn.add (axis_integrable hg hs h0 hsm h0s)).congr_fun
      (fun p _ => by simp only [Pi.add_apply]; ring) hsm
  have hN : ∀ s : Set (ℝ × ℝ), MeasurableSet s → (∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) →
      (∀ p ∈ s, R ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) →
      IntegrableOn (fun p : ℝ × ℝ =>
        (fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2 + g p ^ 2 / p.1 ^ 2) * p.1
          - 2 * (g p ^ 2 / (p.1 ^ 2 + p.2 ^ 2) * p.1)) s := fun s hsm h0s hqs =>
    (hF s hsm h0s).sub ((ratio_integrable hR hg hs hsm h0s hqs).const_mul 2)
  have hT : Icc (0, R) (L, L) ⊆ {p : ℝ × ℝ | 0 < p.1 ^ 2 + p.2 ^ 2} := fun x hx => by
    have : R ≤ x.2 := hx.1.2
    show 0 < x.1 ^ 2 + x.2 ^ 2
    nlinarith [sq_nonneg x.1]
  have hS : Icc (R, 0) (L, R) ⊆ {p : ℝ × ℝ | 0 < p.1 ^ 2 + p.2 ^ 2} := fun x hx => by
    have : R ≤ x.1 := hx.1.1
    show 0 < x.1 ^ 2 + x.2 ^ 2
    nlinarith [sq_nonneg x.2]
  have hb := two_box hU hg hW₁ hW₂ (fun x hx => hasDerivAt_sub_sq_div_add_sq x hx)
    (fun x hx => hasDerivAt_mul_div_sq_add_sq x hx) le_rfl hR hRL hT hS (fun p hp => (hL p hp).1)
    (fun p hp => by simp [(hL p hp).1, (hL p hp).2])
    (hN _ measurableSet_Icc (fun x hx => ⟨hx.1.1, hR.le.trans hx.1.2⟩)
      (fun x hx => by nlinarith [hx.1.2, sq_nonneg x.1]))
    (hN _ measurableSet_Icc (fun x hx => ⟨hR.le.trans hx.1.1, hx.1.2⟩)
      (fun x hx => by nlinarith [hx.1.1, sq_nonneg x.2]))
    (fun x hx => ?_) (fun t => by simp [h0 t])
  swap
  · have hx1 : 0 ≤ x.1 := by rcases hx with hx | hx; exacts [hx.1.1, hR.le.trans hx.1.1]
    rcases hx1.eq_or_lt with h | h
    · have hgx : g x = 0 := by rw [show x = (0, x.2) from Prod.ext h.symm rfl]; exact h0 _
      simp [hgx, ← h]
    · exact young_unit_rational_weights_le h
  have hA : ∫ t in (0)..R, g (t, R) ^ 2 * (-2 * t * R / (t ^ 2 + R ^ 2)) ≤ 0 := by
    have := intervalIntegral.integral_nonneg (μ := volume) (f := fun t =>
      -(g (t, R) ^ 2 * (-2 * t * R / (t ^ 2 + R ^ 2)))) hR.le fun t ht => by
        have h2 : -2 * t * R / (t ^ 2 + R ^ 2) ≤ 0 :=
          div_nonpos_iff.2 (Or.inr ⟨by nlinarith [ht.1], by positivity⟩)
        exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h2)
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hC : ∫ t in (0)..R, g (R, t) ^ 2 * ((t ^ 2 - R ^ 2) / (R ^ 2 + t ^ 2)) ≤ 0 := by
    have := intervalIntegral.integral_nonneg (μ := volume) (f := fun t =>
      -(g (R, t) ^ 2 * ((t ^ 2 - R ^ 2) / (R ^ 2 + t ^ 2)))) hR.le fun t ht => by
        have h2 : (t ^ 2 - R ^ 2) / (R ^ 2 + t ^ 2) ≤ 0 :=
          div_nonpos_iff.2 (Or.inr ⟨by nlinarith [ht.1, ht.2], by positivity⟩)
        exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h2)
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hB : ∫ t in R..L, g (t, 0) ^ 2 * (-2 * t * 0 / (t ^ 2 + 0 ^ 2)) = 0 :=
    intervalIntegral_eq_zero_of_forall_eq_zero fun t => by simp
  have hQ : planeSquareExterior R ∩ {p : ℝ × ℝ | 0 < p.2} = planeSquareExterior R :=
    inter_eq_left.2 fun p hp => hp.1.2
  rw [hQ] at hb
  dsimp only at hb
  have hq := measurableSet_square R
  rw [integral_sub (hF _ hq fun p hp => ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩)
    ((ratio_integrable hR hg hs hq (fun p hp => ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩) (fun p hp => by
      rcases hp.2 with h | h
      · nlinarith [sq_nonneg p.2]
      · nlinarith [sq_nonneg p.1])).const_mul 2), integral_const_mul] at hb
  linarith

theorem squareExteriorAxialSmoothStatement : SquareExteriorAxialSmoothStatement :=
  fun R hR g hg hs h0 => to_lintegral (integrable_fderiv_sq_add_sq_mul_fst hg hs).integrableOn
    (ratio_integrable hR hg hs (measurableSet_square R) (fun p hp => ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩)
      fun p hp => by
        rcases hp.2 with h | h
        · nlinarith [sq_nonneg p.2]
        · nlinarith [sq_nonneg p.1])
    (fun p hp => mul_nonneg (by positivity) (le_of_lt hp.1.1)) (axial_main hR hg hs h0)

theorem squareExteriorTransverseSmoothStatement : SquareExteriorTransverseSmoothStatement :=
  fun R hR g hg hs h0 => to_lintegral
    (((integrable_fderiv_sq_add_sq_mul_fst hg hs).integrableOn.add (axis_integrable hg hs h0 (measurableSet_square R)
      fun p hp => ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩)).congr_fun
      (fun p _ => by simp only [Pi.add_apply]; ring) (measurableSet_square R))
    (ratio_integrable hR hg hs (measurableSet_square R) (fun p hp => ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩)
      fun p hp => by
        rcases hp.2 with h | h
        · nlinarith [sq_nonneg p.2]
        · nlinarith [sq_nonneg p.1])
    (fun p hp => mul_nonneg (by positivity) (le_of_lt hp.1.1)) (transverse_main hR hg hs h0)

/-- Both forms of the inequality of Hardy type outside a square hold, for every `R > 0`. The proof
pairs `squareExteriorAxialSmoothStatement`, for functions that vanish on the line `z = 0`, with
`squareExteriorTransverseSmoothStatement`, for functions that vanish on the axis `r = 0`. -/
theorem squareExteriorSmoothStatement : SquareExteriorSmoothStatement :=
  ⟨squareExteriorAxialSmoothStatement, squareExteriorTransverseSmoothStatement⟩

end TailBand

end CertCell

end Breakdown
