/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StatementDefs
public import NavierStokes.Unforced.Space.Calculus
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core
public import PDE.Analysis.Calculus.Deriv
public import PDE.Analysis.Complex.Exponential
public import PDE.Analysis.Complex.NormSq
public import PDE.Analysis.MeasureTheory.AlmostEverywhere
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.Topology.Continuity

/-!
# Basic lemmas on the definitions of `FracCell/StatementDefs.lean`: namespace `Breakdown.CellCert.CellAnalysis`

The proofs of the library use the same small facts about cell boxes, cylinder points and the moving
frame again and again, and each is proved once here. The one used most is
`Breakdown.CellCert.CellAnalysis.rect_meas`: for every cell box `K`, the rectangle
`K.rect = Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂` is a measurable set. Others say that this rectangle is
compact (`Breakdown.CellCert.CellAnalysis.rect_compact`) and that the line weight of a cell box is
continuous (`Breakdown.CellCert.CellAnalysis.lineWeight_cont`). More than two hundred modules use at
least one of them, `NavierStokes.Unforced.FracCell.LayoutRowValueVolume` the most.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.FracCell.StatementDefs`
(Definitions of the fractional cell system: data, cell calculus and the twelve conditions) do the
proofs of the library use again and again? This module proves each of them once. The statement
module holds its definitions in the order of the statement file and has no lemma of this kind, so
they are collected here (question `unforced`). This part holds the lemmas whose statement is about a
definition of the namespace `Breakdown.CellCert.CellAnalysis`.

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are
`Breakdown.CellCert.CellAnalysis.CellBox`, `Breakdown.CellCert.CellAnalysis.cylPoint`,
`Breakdown.CellCert.CellAnalysis.CellBox.rect`, `Breakdown.CellCert.CellAnalysis.IsCellBox`,
`Breakdown.CellCert.CellAnalysis.frameVec` and `Breakdown.CellCert.CellAnalysis.CellBox.lineWeight`.

## Main results

* **general lemma** `Breakdown.CellCert.CellAnalysis.rect_meas`: for every cell box `K`, the
  rectangle `K.rect = Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂` is a measurable set (used in 99 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.rect_compact`: for every cell box `K`, the
  rectangle `K.rect = Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂` is compact (used in 63 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.lineWeight_cont`: for every cell box `K`, the
  line weight `K.lineWeight`, which is `r ↦ r` if `K.r₁ = 0` and the constant one otherwise, is
  continuous on `ℝ` (used in 54 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.heightPoly_continuous`: for every
  `B : CellBases` and every `l`, the height polynomial `B.heightPoly l`, which sends `z` to
  `∑ i ∈ Finset.range (l + 1), B.heightCoef l i * z ^ i`, is continuous on `ℝ` (used in 30 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.radialPoly_continuous`: for every
  `B : CellBases` and every `j`, the radial polynomial `B.radialPoly j`, which sends `r` to
  `∑ i ∈ Finset.range (j + 1), B.radialCoef j i * r ^ i`, is continuous on `ℝ` (used in 25 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.cylPoint_add_two_pi`: for all real `r`, `θ`,
  `z`, `cylPoint r (θ + 2 * π) z = cylPoint r θ z`: the point `(r * cos θ, r * sin θ, z)` of `ℝ³`
  does not change when the angle `θ` increases by `2 * π` (used in 24 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.solid_meas`: for every cell box `K`, the set
  `K.solid` of the points `y` of `ℝ³` with `K.r₁ ≤ cylRadius y ≤ K.r₂` and
  `K.z₁ ≤ |cylHeight y| ≤ K.z₂` is measurable (used in 18 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.cyl_norm`: for all real `r`, `θ`, `z`, the
  point `cylPoint r θ z = (r * cos θ, r * sin θ, z)` of `ℝ³` has `‖cylPoint r θ z‖ ≤ 2 * |r| + |z|`
  (used in 17 modules).

There are 132 further lemmas of the same kind. Each has its own docstring.

* **definition** `Breakdown.CellCert.CellAnalysis.BoundedOnRect`,
  `Breakdown.CellCert.CellAnalysis.RectSquare`, `Breakdown.CellCert.CellAnalysis.rectPairing`,
  `Breakdown.CellCert.CellAnalysis.openCore`, `Breakdown.CellCert.CellAnalysis.basisCPair`;
  **general lemma** `Breakdown.CellCert.CellAnalysis.lineWeight_continuous`,
  `Breakdown.CellCert.CellAnalysis.boundedOnRect_rHat`,
  `Breakdown.CellCert.CellAnalysis.BoundedOnRect.mul`,
  `Breakdown.CellCert.CellAnalysis.BoundedOnRect.of_continuous`,
  `Breakdown.CellCert.CellAnalysis.BoundedOnRect.const` and 16 more, in the last section of the
  file: definitions and basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FracCell.StatementDefs`,
`NavierStokes.Unforced.Space.Calculus`, `NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core`,
`PDE.Analysis.Calculus.Deriv`, `PDE.Analysis.Complex.Exponential`, `PDE.Analysis.Complex.NormSq`,
`PDE.Analysis.MeasureTheory.AlmostEverywhere`, `PDE.Analysis.MeasureTheory.Integrability` and
`PDE.Analysis.Topology.Continuity`. 230 modules of the library use at least one of its lemmas;
those that use the most are `NavierStokes.Unforced.FracCell.LayoutRowValueVolume`,
`NavierStokes.Unforced.FracCell.LayoutRowVolumeSplit` and
`NavierStokes.Unforced.FracCell.GivenModelRowshape`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown.CellCert.CellAnalysis

/-- For a cell box `K` with `IsCellBox K`, the number `CellBox.innerRadius K`, which is `1` if
`K.r₁ = 0` and `K.r₁` otherwise, is nonnegative. -/
theorem innerRadius_nonneg {K : CellBox} (hK : IsCellBox K) : 0 ≤ CellBox.innerRadius K := by
  unfold CellBox.innerRadius
  split_ifs
  · norm_num
  · exact hK.r_order.1

/-- For every natural number `m` and integer `n`, `modeNumber m n = n.natAbs * m` as real numbers,
where `modeNumber m n = |azimuth m n|` and `azimuth m n = n * m`. -/
theorem modeNumber_eq (m : ℕ) (n : ℤ) : modeNumber m n = (n.natAbs : ℝ) * m := by
  unfold modeNumber azimuth
  rw [abs_mul, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]

open Filter Topology Matrix MeasureTheory in
open scoped ENNReal in
/-- For every cell box `B`, the line weight `B.lineWeight` is a measurable function on `ℝ`. -/
theorem lw_meas (B : CellBox) : Measurable B.lineWeight := by
  unfold CellBox.lineWeight
  split_ifs
  · exact measurable_id
  · exact measurable_const

section

open MeasureTheory

/-- For a cell box `K` with `IsCellBox K`, every point `p` of `K.rect` has `0 ≤ p.1`. -/
theorem fst_nonneg (K : CellBox) (hK : IsCellBox K) {p : ℝ × ℝ} (hp : p ∈ K.rect) : 0 ≤ p.1 := by
  linarith [hp.1.1, hK.r_order.1]

/-- For a cell box `K` with `IsCellBox K` and every point `p` of `K.rect`, the line weight
`K.lineWeight p.1` is nonnegative. -/
theorem wt_nonneg (K : CellBox) (hK : IsCellBox K) (p : ℝ × ℝ) (hp : p ∈ K.rect) : 0 ≤ K.lineWeight p.1 := by
  unfold CellBox.lineWeight
  split_ifs
  · exact le_trans hK.r_order.1 hp.1.1
  · exact zero_le_one

/-- For a cell box `K` with `IsCellBox K`, almost every point `p` of `K.rect` for Lebesgue measure
has `0 < p.1`. On the rectangle `0 ≤ p.1`, and the line `p.1 = 0` is a null set. -/
theorem ae_rect_pos (K : CellBox) (hK : IsCellBox K) :
    ∀ᵐ p ∂(volume.restrict K.rect), 0 < p.1 := by
  have hline : volume ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hoff : ∀ᵐ p : ℝ × ℝ ∂volume, p ∉ ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)) :=
    measure_eq_zero_iff_ae_notMem.1 hline
  filter_upwards [ae_restrict_of_ae hoff,
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc : MeasurableSet K.rect)] with p hp hm
  have h0 : 0 ≤ p.1 := hK.r_order.1.trans hm.1.1
  have hne : p.1 ≠ 0 := fun h => hp ⟨h, Set.mem_univ _⟩
  exact lt_of_le_of_ne h0 (Ne.symm hne)

/-- The pairing `entryPairing s t = ∑ a, ∑ b, s a b * conj (t a b)` of arrays `Fin 3 → Fin 3 → ℂ`
is additive in its first argument:
`entryPairing (s₁ + s₂) t = entryPairing s₁ t + entryPairing s₂ t`. -/
theorem pairing_add_left (s₁ s₂ t : Fin 3 → Fin 3 → ℂ) : entryPairing (s₁ + s₂) t = entryPairing s₁ t + entryPairing s₂ t := by
  simp only [entryPairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- For all `s₁`, `s₂ : Fin 3 → Fin 3 → ℂ` and every index `i`,
`curlComp (s₁ + s₂) i = curlComp s₁ i + curlComp s₂ i`. -/
theorem curl_add (s₁ s₂ : Fin 3 → Fin 3 → ℂ) (i : Fin 3) : curlComp (s₁ + s₂) i = curlComp s₁ i + curlComp s₂ i := by
  simp only [curlComp, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- For every `Gm : Fin 3 → Fin 3 → ℂ` and all `v₁`, `v₂ : Fin 3 → ℂ`,
`couplingMap Gm (v₁ + v₂) = couplingMap Gm v₁ + couplingMap Gm v₂`. -/
theorem coupling_add (Gm : Fin 3 → Fin 3 → ℂ) (v₁ v₂ : Fin 3 → ℂ) :
    couplingMap Gm (v₁ + v₂) = couplingMap Gm v₁ + couplingMap Gm v₂ := by
  funext i l
  simp only [couplingMap, bracketMat, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Let `μ` be a measure on `ℝ × ℝ`. If every entry `p ↦ s p a b` and every entry `p ↦ w p a` is
almost everywhere strongly measurable for `μ`, then so is `p ↦ pairVec (s p) (w p) j` for
every `j : Fin 12`. Each entry of `pairVec (s p) (w p)` is an entry of `s p` or of `w p`. -/
theorem aesm_pairVec {μ : Measure (ℝ × ℝ)} {s : ℝ × ℝ → Fin 3 → Fin 3 → ℂ} {w : ℝ × ℝ → Fin 3 → ℂ}
    (hs : ∀ a b, AEStronglyMeasurable (fun p => s p a b) μ) (hw : ∀ a, AEStronglyMeasurable (fun p => w p a) μ)
    (j : Fin 12) : AEStronglyMeasurable (fun p => pairVec (s p) (w p) j) μ := by
  unfold pairVec
  split_ifs
  · exact hs _ _
  · exact hw _

/-- For every cell box `K`, the real function `p ↦ K.lineWeight p.1` on `ℝ × ℝ` is continuous. -/
theorem wt_meas (K : CellBox) : Continuous (fun p : ℝ × ℝ => K.lineWeight p.1) := by
  unfold CellBox.lineWeight
  split_ifs <;> fun_prop

/-- For a cell box `K` with `IsCellBox K` and a function `f : ℝ × ℝ → ℝ` with `0 ≤ f p` for every
`p`, `0 ≤ ∫ p in K.rect, p.1 * f p`. The integrand is nonnegative on the rectangle, where
`0 ≤ K.r₁ ≤ p.1`. -/
theorem rect_nonneg_integral {K : CellBox} (hK : IsCellBox K) {f : ℝ × ℝ → ℝ} (hf : ∀ p, 0 ≤ f p) :
    0 ≤ ∫ p in K.rect, p.1 * f p := by
  refine setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) (fun p hp => ?_)
  have h1 : K.r₁ ≤ p.1 := hp.1.1
  exact mul_nonneg (le_trans hK.r_order.1 h1) (hf p)

/-- For a cell box `K` with `IsCellBox K` and every integer `n`, the angular weight
`K.angularWeight n`, which is `0`, `K.r₂⁻¹ ^ 2` or `K.r₂⁻¹`, is nonnegative. -/
theorem angularWeight_nonneg {K : CellBox} (hK : IsCellBox K) (n : ℤ) : 0 ≤ K.angularWeight n := by
  unfold CellBox.angularWeight
  have h2 : 0 ≤ K.r₂ := hK.r_order.1.trans hK.r_order.2.le
  split_ifs <;> positivity

/-- Let `cf a b` be complex numbers for `a`, `b : Fin (d + 1)`. If
`P p = ∑ a, ∑ b, cf a b * p.1 ^ a * p.2 ^ b` for every `p : ℝ × ℝ`, then for every `p`,
`CellBox.heightDeriv P p = ∑ a, ∑ b, cf a b * p.1 ^ a * (b * p.2 ^ (b - 1))`. The sum is
differentiated term by term in the second variable. -/
theorem hderiv_poly {d : ℕ} (cf : Fin (d + 1) → Fin (d + 1) → ℂ) (P : ℝ × ℝ → ℂ)
    (hP : ∀ p : ℝ × ℝ, P p = ∑ a, ∑ b, cf a b * ((p.1 : ℂ) ^ (a : ℕ)) * ((p.2 : ℂ) ^ (b : ℕ))) (p : ℝ × ℝ) :
    CellBox.heightDeriv P p = ∑ a, ∑ b, cf a b * ((p.1 : ℂ) ^ (a : ℕ)) * (((b : ℕ) : ℂ) * (p.2 : ℂ) ^ ((b : ℕ) - 1)) := by
  unfold CellBox.heightDeriv
  have e : (fun z : ℝ => P (p.1, z)) = fun z : ℝ => ∑ a, ∑ b, cf a b * ((p.1 : ℂ) ^ (a : ℕ)) * ((z : ℂ) ^ (b : ℕ)) :=
    funext fun z => hP (p.1, z)
  rw [e]
  refine HasDerivAt.deriv ?_
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  exact ((hasDerivAt_pow (b : ℕ) ((p.2 : ℝ) : ℂ)).comp_ofReal).const_mul (cf a b * ((p.1 : ℂ) ^ (a : ℕ)))

/-- Let `cf a b` be complex numbers for `a`, `b : Fin (d + 1)`. If
`P p = ∑ a, ∑ b, cf a b * p.1 ^ a * p.2 ^ b` for every `p : ℝ × ℝ`, then for every `p`,
`CellBox.radialDeriv P p = ∑ a, ∑ b, cf a b * (a * p.1 ^ (a - 1)) * p.2 ^ b`. The sum is
differentiated term by term in the first variable. -/
theorem rderiv_poly {d : ℕ} (cf : Fin (d + 1) → Fin (d + 1) → ℂ) (P : ℝ × ℝ → ℂ)
    (hP : ∀ p : ℝ × ℝ, P p = ∑ a, ∑ b, cf a b * ((p.1 : ℂ) ^ (a : ℕ)) * ((p.2 : ℂ) ^ (b : ℕ))) (p : ℝ × ℝ) :
    CellBox.radialDeriv P p = ∑ a, ∑ b, cf a b * (((a : ℕ) : ℂ) * (p.1 : ℂ) ^ ((a : ℕ) - 1)) * ((p.2 : ℂ) ^ (b : ℕ)) := by
  unfold CellBox.radialDeriv
  have e : (fun r : ℝ => P (r, p.2)) = fun r : ℝ => ∑ a, ∑ b, cf a b * ((r : ℂ) ^ (a : ℕ)) * ((p.2 : ℂ) ^ (b : ℕ)) :=
    funext fun r => hP (r, p.2)
  rw [e]
  refine HasDerivAt.deriv ?_
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  exact (((hasDerivAt_pow (a : ℕ) ((p.1 : ℝ) : ℂ)).comp_ofReal).const_mul (cf a b)).mul_const _

/-- For every cell box `K`, the line weight `K.lineWeight`, which is `r ↦ r` if `K.r₁ = 0` and the
constant one otherwise, is continuous on `ℝ`. -/
theorem lineWeight_cont (K : CellBox) : Continuous K.lineWeight := by
  unfold CellBox.lineWeight; split_ifs <;> fun_prop

/-- For every cell box `K`, `radialEigen K j` is monotone in `j`: if `j ≤ j'` then
`radialEigen K j ≤ radialEigen K j'`. The value is `j * (j + 2)` or `j * (j + 1)` times the
nonnegative number `(2 / (K.r₂ - K.r₁)) ^ 2`. -/
theorem radial_mono {K : CellBox} {j j' : ℕ} (h : j ≤ j') : radialEigen K j ≤ radialEigen K j' := by
  have hj : (j : ℝ) ≤ j' := by exact_mod_cast h
  unfold radialEigen
  split_ifs <;> gcongr

/-- For every cell box `K`, `heightEigen K l = l * (l + 1) * (2 / (K.z₂ - K.z₁)) ^ 2` is
monotone in `l`: if `l ≤ l'` then `heightEigen K l ≤ heightEigen K l'`. -/
theorem height_mono {K : CellBox} {l l' : ℕ} (h : l ≤ l') : heightEigen K l ≤ heightEigen K l' := by
  have hl : (l : ℝ) ≤ l' := by exact_mod_cast h
  unfold heightEigen
  gcongr

/-- The cylindrical angle `cylAngle y`, the argument of the complex number `y 0 + y 1 * I`, is a
measurable function of `y` in `ℝ³`. -/
theorem cylAngle_meas : Measurable cylAngle := by
  unfold cylAngle
  exact Complex.measurable_arg.comp (by fun_prop)

/-- For all real `r`, `θ`, `z`, the height of the point `cylPoint r θ z` is `z`:
`cylHeight (cylPoint r θ z) = z`. -/
theorem pt_height (r θ z : ℝ) : cylHeight (cylPoint r θ z) = z := by simp [cylHeight, cylPoint]

/-- For every `B : CellBases` and every `j`, the radial polynomial `B.radialPoly j`, which sends
`r` to `∑ i ∈ Finset.range (j + 1), B.radialCoef j i * r ^ i`, is continuous on `ℝ`. -/
theorem radialPoly_continuous (B : CellBases) (j : ℕ) : Continuous (B.radialPoly j) := by
  unfold CellBases.radialPoly; fun_prop

/-- For every `s : Fin 3 → Fin 3 → ℂ` and every index `i`, `‖curlComp s i‖ ≤ ∑ j, ∑ l, ‖s l j‖`.
By the triangle inequality, since each sign `permSign i j l` has norm at most one. -/
theorem curlComp_norm_le (s : Fin 3 → Fin 3 → ℂ) (i : Fin 3) :
    ‖curlComp s i‖ ≤ ∑ j : Fin 3, ∑ l : Fin 3, ‖s l j‖ := by
  unfold curlComp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul]
  calc ‖(permSign i j l : ℂ)‖ * ‖s l j‖ ≤ 1 * ‖s l j‖ :=
        mul_le_mul_of_nonneg_right (sign_norm_le i j l) (norm_nonneg _)
    _ = ‖s l j‖ := one_mul _

/-- For every angle `θ`, the three frame vectors are orthonormal in `ℝ³`: the inner product of
`frameUnit θ i` and `frameUnit θ j` is one if `i = j` and zero otherwise. The nine cases
follow from `sin θ ^ 2 + cos θ ^ 2 = 1`. -/
theorem frame_orth (θ : ℝ) (i j : Fin 3) :
    inner ℝ (frameUnit θ i) (frameUnit θ j) = if i = j then 1 else 0 := by
  have h := Real.sin_sq_add_cos_sq θ
  fin_cases i <;> fin_cases j <;> rw [PiLp.inner_apply] <;>
    simp [frameUnit, radialUnit, angularUnit, axialUnit, Fin.sum_univ_three] <;> nlinarith [h]

/-- For every `B : CellBases` and every `l`, the height polynomial `B.heightPoly l`, which sends
`z` to `∑ i ∈ Finset.range (l + 1), B.heightCoef l i * z ^ i`, is continuous on `ℝ`. -/
theorem heightPoly_continuous (B : CellBases) (l : ℕ) : Continuous (B.heightPoly l) := by
  unfold CellBases.heightPoly; fun_prop

/-- For every cell box `K`, the rectangle `K.rect = Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂` is compact. -/
theorem rect_compact (K : CellBox) : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc

/-- For every cell box `K`, almost every point `p` of `K.rect` for Lebesgue measure lies in the
open rectangle `Ioo K.r₁ K.r₂ ×ˢ Ioo K.z₁ K.z₂` and has `p.1 ≠ 0`. The boundary of the
rectangle and the line `p.1 = 0` are null sets. -/
theorem open_rect_ae (K : CellBox) :
    ∀ᵐ p ∂(volume.restrict K.rect), p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂ ∧ p.1 ≠ 0 := by
  have h : (Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂ : Set (ℝ × ℝ)) =ᵐ[volume] K.rect := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [← Measure.restrict_congr_set h]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo), ae_restrict_of_ae ae_fst_ne_zero]
    with p hp h0
  exact ⟨hp, h0⟩

/-- If `p ↦ p.1 * f p` is integrable on `K.rect` for a function `f : ℝ × ℝ → ℂ`, then the real
function `p ↦ p.1 * (f p).re` is integrable on `K.rect`. It is the real part of the first one. -/
theorem re_integrable (K : CellBox) {f : ℝ × ℝ → ℂ} (h : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * f p) K.rect) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * (f p).re) K.rect := by
  have e := h.re
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at e
  exact e

/-- For every `m : ℕ` and every `y` in `ℝ³`, `cylHeight (SteadyCert.turnStep m y) = cylHeight y`:
the rotation `SteadyCert.turnStep m` about the third axis by the angle `2 * π / m` does not
change the height. -/
theorem turn_height (m : ℕ) (y : Space) : cylHeight (SteadyCert.turnStep m y) = cylHeight y := by
  simp [cylHeight, SteadyCert.turnStep]

/-- For every `m : ℕ` and every `y` in `ℝ³`, `cylRadius (SteadyCert.turnStep m y) = cylRadius y`:
the rotation `SteadyCert.turnStep m` about the third axis by the angle `2 * π / m` does not
change the cylindrical radius. By `sin α ^ 2 + cos α ^ 2 = 1` for `α = 2 * π / m`. -/
theorem turn_radius (m : ℕ) (y : Space) : cylRadius (SteadyCert.turnStep m y) = cylRadius y := by
  unfold cylRadius
  congr 1
  simp only [SteadyCert.turnStep, PiLp.add_apply, PiLp.single_apply]
  simp
  linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi / m)

/-- For every `y` in `ℝ³`, `cylHeight (SteadyCert.mirror y) = -cylHeight y`: the mirror map
changes the sign of the height. -/
theorem cylHeight_mirror (y : Space) : cylHeight (SteadyCert.mirror y) = -cylHeight y := by simp [cylHeight, SteadyCert.mirror]

/-- For every `y` in `ℝ³`, `cylAngle (SteadyCert.mirror y) = cylAngle y`: the mirror map changes
only the coordinate with index `2`, which does not enter the cylindrical angle. -/
theorem cylAngle_mirror (y : Space) : cylAngle (SteadyCert.mirror y) = cylAngle y := by simp [cylAngle, SteadyCert.mirror]

/-- For every field `G` on `ℝ³` of continuous linear maps of `ℝ³`, `modeMat m (-n) G r z a b` is
the complex conjugate of `modeMat m n G r z a b`. The frame entries of `G` are real, so
conjugation under the integral only changes the sign of the phase. -/
theorem modeMat_neg (m : ℕ) (n : ℤ) (G : Space → (Space →L[ℝ] Space)) (r z : ℝ) (a b : Fin 3) :
    modeMat m (-n) G r z a b = (starRingEnd ℂ) (modeMat m n G r z a b) := by
  unfold modeMat
  have h : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [map_mul, intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h, ← integral_conj]
  congr 1
  · rw [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
  · refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I, azimuth]
    push_cast
    ring_nf

/-- For every angle `θ`, every `w : Fin 3 → ℝ` and every index `i`,
`frameVec θ (cartOfFrame θ w) i = w i`, where `cartOfFrame θ w = ∑ a, w a • frameUnit θ a`.
The three cases follow from `sin θ ^ 2 + cos θ ^ 2 = 1`. -/
theorem frameVec_cart (θ : ℝ) (w : Fin 3 → ℝ) (i : Fin 3) : frameVec θ (cartOfFrame θ w) i = w i := by
  have hs := Real.sin_sq_add_cos_sq θ
  fin_cases i <;>
    simp [frameVec, cartOfFrame, Fin.sum_univ_three, frameUnit, radialUnit, angularUnit, axialUnit,
      PiLp.inner_apply] <;>
    first | linear_combination (w 0) * hs | linear_combination (w 1) * hs

/-- For every `u : Fin 3 → ℂ`, `vecSq (conjVec3 u) = vecSq u`: taking the complex conjugate of
each entry does not change the sum of the squared norms. -/
theorem conj_sq (u : Fin 3 → ℂ) : vecSq (conjVec3 u) = vecSq u := by
  simp [vecSq, conjVec3]

/-- For all `s`, `t : Fin 3 → Fin 3 → ℂ`, `‖entryPairing s t‖ ≤ √(sumSq s) * √(sumSq t)`. By the
triangle inequality and Cauchy-Schwarz on the nine entries. -/
theorem pairing_le (s t : Fin 3 → Fin 3 → ℂ) :
    ‖entryPairing s t‖ ≤ Real.sqrt (sumSq s) * Real.sqrt (sumSq t) := by
  unfold entryPairing
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => norm_sum_le _ _).trans ?_
  simp only [norm_mul, RCLike.norm_conj]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x : Fin 3 × Fin 3 => ‖s x.1 x.2‖)
    (fun x => ‖t x.1 x.2‖)
  simp only [Fintype.sum_prod_type] at h
  simpa [sumSq] using h

/-- For all `s`, `t : Fin 3 → Fin 3 → ℂ`, `entryPairing s t` is the complex conjugate of
`entryPairing t s`. -/
theorem pairing_swap (s t : Fin 3 → Fin 3 → ℂ) :
    entryPairing s t = (starRingEnd ℂ) (entryPairing t s) := by
  unfold entryPairing
  simp [map_sum, mul_comm]

/-- The height `cylHeight y = y 2` is a continuous function of `y` in `ℝ³`. -/
theorem cylHeight_cont : Continuous cylHeight := by
  unfold cylHeight
  fun_prop

/-- The cylindrical radius `cylRadius y = √(y 0 ^ 2 + y 1 ^ 2)` is a continuous function of `y` in
`ℝ³`. -/
theorem radius_cont : Continuous cylRadius := by
  unfold cylRadius
  fun_prop

/-- For all real `r`, `θ`, `z`, the curve `s ↦ cylPoint r (θ + s) z` in `ℝ³` has the derivative
`r • angularUnit θ` at `s = 0`. The point is `(r * cos (θ + s), r * sin (θ + s), z)`, and each
coordinate is differentiated. -/
theorem rs_curve_t (r θ z : ℝ) : HasDerivAt (fun s => cylPoint r (θ + s) z) (r • CellAnalysis.angularUnit θ) 0 := by
  have e : (fun s => cylPoint r (θ + s) z) = fun s =>
      (r * Real.cos (θ + s)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (r * Real.sin (θ + s)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + EuclideanSpace.single (2 : Fin 3) z := by
    funext s
    ext i
    fin_cases i <;> simp [cylPoint]
  have e2 : r • CellAnalysis.angularUnit θ = (r * -Real.sin θ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (r * Real.cos θ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + 0 := by
    ext i
    fin_cases i <;> simp [CellAnalysis.angularUnit]
  rw [e, e2]
  exact ((((hasDerivAt_cos_const_add_zero θ).const_mul r).smul_const _).add (((hasDerivAt_sin_const_add_zero θ).const_mul r).smul_const _)).add
    (hasDerivAt_const _ _)

/-- If the cylindrical radius `cylRadius y = √(y 0 ^ 2 + y 1 ^ 2)` of a point `y` of `ℝ³` is
positive, then `cos (cylAngle y) = y 0 / cylRadius y` and
`sin (cylAngle y) = y 1 / cylRadius y`. The angle is the argument of the nonzero complex number
`y 0 + y 1 * I`, and the radius is its norm. -/
theorem rs_angle_trig {y : Space} (hr : 0 < CellAnalysis.cylRadius y) :
    Real.cos (cylAngle y) = y 0 / CellAnalysis.cylRadius y ∧ Real.sin (cylAngle y) = y 1 / CellAnalysis.cylRadius y := by
  have hn : ‖((y 0 : ℂ) + (y 1 : ℂ) * Complex.I)‖ = CellAnalysis.cylRadius y := by
    rw [Complex.norm_add_mul_I]
    rfl
  have hx : ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    rw [← hn] at hr
    exact lt_irrefl _ hr
  unfold cylAngle
  rw [Complex.cos_arg hx, Complex.sin_arg, hn]
  simp

/-- For every angle `θ` and every `u` in `ℝ³`, the vector whose components in the cylindrical frame
at the angle `θ` are `frameVec θ u` is `u` itself:
`cartOfFrame θ (fun i => frameVec θ u i) = u`. Each coordinate is checked with
`sin θ ^ 2 + cos θ ^ 2 = 1`. -/
theorem rs_cart_frameVec (θ : ℝ) (u : Space) : cartOfFrame θ (fun i => frameVec θ u i) = u := by
  have hs := Real.sin_sq_add_cos_sq θ
  ext j
  fin_cases j <;>
    simp [frameVec, cartOfFrame, Fin.sum_univ_three, frameUnit, radialUnit, angularUnit, axialUnit,
      PiLp.inner_apply] <;>
    first | linear_combination (u 0) * hs | linear_combination (u 1) * hs

/-- Adding `s` to the height moves a point along the axis: for all real `r`, `θ`, `z`, `s`,
`cylPoint r θ (z + s) = cylPoint r θ z + s • axialUnit`. -/
theorem rs_curve_z (r θ z s : ℝ) : cylPoint r θ (z + s) = cylPoint r θ z + s • axialUnit := by
  ext i
  fin_cases i <;> simp [cylPoint, axialUnit]

/-- Adding `s` to the radius moves a point along the radial unit vector: for all real `r`, `θ`, `z`,
`s`, `cylPoint (r + s) θ z = cylPoint r θ z + s • radialUnit θ`. -/
theorem rs_curve_r (r θ z s : ℝ) : cylPoint (r + s) θ z = cylPoint r θ z + s • radialUnit θ := by
  ext i
  fin_cases i <;> simp [cylPoint, radialUnit] <;> ring

/-- For `E` in `ℂ`, natural numbers `m` and `β`, an integer `n` and a real `θ`, the product
`exp (-I * azimuth m n * θ) * Re (E * exp (I * azimuth m β * θ))` equals
`(E / 2) * exp (I * (β - n) * m * θ) + (conj E / 2) * exp (-I * (β + n) * m * θ)`, where
`azimuth m n = n * m`. The real part is half the sum of the number and its conjugate. -/
theorem rs_mode_key (m : ℕ) (n : ℤ) (β : ℕ) (E : ℂ) (θ : ℝ) :
    Complex.exp (-(CellAnalysis.azimuth m n * θ : ℝ) * Complex.I) *
      (((E * Complex.exp ((CellAnalysis.azimuth m (β : ℤ) * θ : ℝ) * Complex.I)).re : ℝ) : ℂ) =
      (E / 2) * Complex.exp ((((β - n) * m : ℤ) : ℂ) * Complex.I * θ) +
      ((starRingEnd ℂ) E / 2) * Complex.exp (((-(β + n) * m : ℤ) : ℂ) * Complex.I * θ) := by
  have h2 : (starRingEnd ℂ) (Complex.exp ((CellAnalysis.azimuth m (β : ℤ) * θ : ℝ) * Complex.I)) =
      Complex.exp (-(CellAnalysis.azimuth m (β : ℤ) * θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_conj]
    simp
  rw [Complex.re_eq_add_conj, map_mul, h2]
  have hx : -((CellAnalysis.azimuth m n * θ : ℝ) : ℂ) * Complex.I + ((CellAnalysis.azimuth m (β : ℤ) * θ : ℝ) : ℂ) * Complex.I =
      (((β - n) * m : ℤ) : ℂ) * Complex.I * θ := by
    unfold CellAnalysis.azimuth; push_cast; ring
  have hy : -((CellAnalysis.azimuth m n * θ : ℝ) : ℂ) * Complex.I + -((CellAnalysis.azimuth m (β : ℤ) * θ : ℝ) : ℂ) * Complex.I =
      ((-(β + n) * m : ℤ) : ℂ) * Complex.I * θ := by
    unfold CellAnalysis.azimuth; push_cast; ring
  rw [← hx, ← hy, Complex.exp_add, Complex.exp_add]
  ring

/-- For every angle `θ`, every `u` in `ℝ³` and every index `a`, the component `frameVec θ u a` is
the inner product of `u` with the frame vector `frameUnit θ a`. -/
theorem frameVec_unit (θ : ℝ) (u : Space) (a : Fin 3) : frameVec θ u a = inner ℝ u (frameUnit θ a) := by
  fin_cases a <;> rfl

/-- For every cell box `K` and every `p : ℝ × ℝ`, `K.lineWeight p.1 * CellScalars.rHat K p = p.1`,
where `CellScalars.rHat K p = p.1 / K.lineWeight p.1`. If the weight is zero, then `p.1 = 0`
and both sides are zero. -/
theorem lw_rHat (K : CellBox) (p : ℝ × ℝ) : K.lineWeight p.1 * CellScalars.rHat K p = p.1 := by
  unfold CellScalars.rHat CellBox.lineWeight
  split_ifs with h
  · by_cases hp : p.1 = 0
    · simp [hp]
    · field_simp
  · simp

end

section

open MeasureTheory
open scoped ContDiff

/-- For all indices `b` and `i`, the coordinate `i` of the frame vector `frameUnit t b` is a
periodic function of `t` with period `2 * π`. -/
theorem unit_periodic (b i : Fin 3) : Function.Periodic (fun t => frameUnit t b i) (2 * Real.pi) := by
  intro t
  fin_cases b <;> fin_cases i <;>
    simp [frameUnit, radialUnit, angularUnit, axialUnit, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For all indices `b` and `i`, the coordinate `i` of the frame vector `frameUnit t b` is a
smooth function of `t` (`ContDiff ℝ ∞`). It is `cos t`, `sin t`, `-sin t` or a constant. -/
theorem unit_smooth (b i : Fin 3) : ContDiff ℝ ∞ (fun t => frameUnit t b i) := by
  fin_cases b <;> fin_cases i <;>
    simp [frameUnit, radialUnit, angularUnit, axialUnit]
  all_goals first
    | exact Real.contDiff_cos
    | exact Real.contDiff_sin
    | exact Real.contDiff_sin.neg
    | exact contDiff_const

/-- At every `y` in `ℝ³` with `0 < cylRadius y`, the cylindrical radius `cylRadius` is smooth
(`ContDiffAt ℝ ∞`). The argument `y 0 ^ 2 + y 1 ^ 2` of the square root is not zero at `y`. -/
theorem radius_cdAt {y : Space} (hy : 0 < cylRadius y) : ContDiffAt ℝ ∞ cylRadius y := by
  have hne : y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by
    unfold cylRadius at hy; exact (Real.sqrt_pos.1 hy).ne'
  exact ((((coord_cd 0).pow 2).add ((coord_cd 1).pow 2)).contDiffAt).sqrt hne

end

open MeasureTheory in
open scoped ENNReal in
/-- For every `y` in `ℝ³`, `‖y‖ ≤ cylRadius y + |cylHeight y|`. The square of the norm is
`cylRadius y ^ 2 + cylHeight y ^ 2`, which is at most the square of the right side. -/
theorem norm_le_cyl (y : Space) : ‖y‖ ≤ CellAnalysis.cylRadius y + |CellAnalysis.cylHeight y| := by
  have h0 : 0 ≤ CellAnalysis.cylRadius y := Real.sqrt_nonneg _
  have h1 : CellAnalysis.cylRadius y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : 0 ≤ CellAnalysis.cylRadius y + |CellAnalysis.cylHeight y| := add_nonneg h0 (abs_nonneg _)
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq h2]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, CellAnalysis.cylHeight]
  have h3 : |y 2| ^ 2 = y 2 ^ 2 := sq_abs _
  nlinarith [abs_nonneg (y 2)]

section

open MeasureTheory ComplexConjugate

/-- For every `v : Fin 3 → ℂ`, the sum of squares `vecSq v = ∑ a, ‖v a‖ ^ 2` is nonnegative. -/
theorem vecSq_nonneg (v : Fin 3 → ℂ) : 0 ≤ vecSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For every angle `θ` and every `u` in `ℝ³`, `frameVec θ (-u) = -frameVec θ u`: the three frame
components change sign with the vector. -/
theorem frameVec_neg (θ : ℝ) (u : Space) : frameVec θ (-u) = -frameVec θ u := by
  funext a
  fin_cases a <;> simp [frameVec, inner_neg_left]

/-- For every cell box `K`, the rectangle `K.rect = Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂` is a
measurable set. -/
theorem rect_meas (K : CellBox) : MeasurableSet K.rect := measurableSet_Icc.prod measurableSet_Icc

/-- For every cell box `K`, Lebesgue measure on `ℝ × ℝ` restricted to the rectangle `K.rect` is a
finite measure. -/
theorem rect_finite (K : CellBox) : IsFiniteMeasure (volume.restrict K.rect) :=
  isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

/-- For every `v : Fin 3 → ℂ` and every index `b`, `‖v b‖ ^ 2 ≤ vecSq v`. One term of a sum of
squares is at most the sum. -/
theorem sq_vec_le (v : Fin 3 → ℂ) (b : Fin 3) : ‖v b‖ ^ 2 ≤ vecSq v :=
  Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)

/-- For every `s : Fin 3 → Fin 3 → ℂ` and all indices `i`, `l`, `‖s i l‖ ^ 2 ≤ sumSq s`.
One term of a double sum of squares is at most the sum. -/
theorem entry_sq_le (s : Fin 3 → Fin 3 → ℂ) (i l : Fin 3) : ‖s i l‖ ^ 2 ≤ sumSq s := by
  unfold sumSq
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ b : Fin 3, ‖s i b‖ ^ 2)
    (fun i _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun b => ‖s i b‖ ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ l)

end

section

open MeasureTheory ComplexConjugate Real

/-- For every cell box `K`, almost every point `p` of `K.rect` for Lebesgue measure has `p.1 ≠ 0`.
The line `p.1 = 0` is a null set of `ℝ × ℝ`. -/
theorem fst_ne_ae (K : CellBox) : ∀ᵐ p ∂(volume.restrict K.rect), p.1 ≠ 0 := by
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  have e : {a : ℝ × ℝ | ¬a.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext a; simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- For every cell box `K`, almost every point of `K.rect` for Lebesgue measure lies in the open
rectangle `Ioo K.r₁ K.r₂ ×ˢ Ioo K.z₁ K.z₂`. The two rectangles differ by a null set. -/
theorem open_ae (K : CellBox) :
    ∀ᵐ p ∂(volume.restrict K.rect), p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂ := by
  have h : volume.restrict K.rect = volume.restrict (Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂) :=
    Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc).symm
  rw [h]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

end

open MeasureTheory Filter Set Real in
open scoped ContDiff Topology Convolution in
/-- If a field `H` on `ℝ³` of continuous bilinear maps on `ℝ³` with values in `ℝ³` is almost
everywhere strongly measurable for Lebesgue measure, then so is the field `y ↦ H y axialUnit`
of its values at the axial unit vector. -/
theorem ax_meas {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hH : AEStronglyMeasurable H volume) :
    AEStronglyMeasurable (fun y => H y axialUnit) volume :=
  (continuous_id.clm_apply (continuous_const (y := axialUnit))).comp_aestronglyMeasurable hH

open MeasureTheory Filter Topology Set Real in
open scoped ContDiff ENNReal NNReal Convolution in
/-- The axial unit vector `axialUnit` is the standard basis vector `unitVector 2` of `ℝ³`. -/
theorem axialUnit_eq : axialUnit = unitVector 2 := rfl

section

open MeasureTheory Finset

/-- For every angle `θ` and all continuous linear maps `M`, `K` on `ℝ³`,
`SteadyCert.entryInner M K = ∑ a, ∑ b, frameMat θ M a b * frameMat θ K a b`: the entrywise
inner product can be computed from the entries in the frame at the angle `θ`. Both sides are
expanded in coordinates and compared using `sin θ ^ 2 + cos θ ^ 2 = 1`. -/
theorem frame_entryInner (θ : ℝ) (M K : Space →L[ℝ] Space) :
    SteadyCert.entryInner M K = ∑ a : Fin 3, ∑ b : Fin 3, frameMat θ M a b * frameMat θ K a b := by
  simp only [SteadyCert.entryInner, inner_eq_sum,
    show ∀ (X : Space →L[ℝ] Space) (a b : Fin 3), X (unitVector b) a = entry X a b from fun _ _ _ => rfl]
  simp only [frameMat, inner_eq_sum, apply_sum M, apply_sum K, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, radialUnit, angularUnit, axialUnit, PiLp.add_apply, PiLp.single_apply]
  simp
  linear_combination (-entry M 0 0*entry K 0 0*Real.cos θ^2 - entry M 0 0*entry K 0 0*Real.sin θ^2 - entry M 0 0*entry K 0 0 - entry M 0 1*entry K 0 1*Real.cos θ^2 - entry M 0 1*entry K 0 1*Real.sin θ^2 - entry M 0 1*entry K 0 1 - entry M 0 2*entry K 0 2 - entry M 1 0*entry K 1 0*Real.cos θ^2 - entry M 1 0*entry K 1 0*Real.sin θ^2 - entry M 1 0*entry K 1 0 - entry M 1 1*entry K 1 1*Real.cos θ^2 - entry M 1 1*entry K 1 1*Real.sin θ^2 - entry M 1 1*entry K 1 1 - entry M 1 2*entry K 1 2 - entry M 2 0*entry K 2 0 - entry M 2 1*entry K 2 1) * Real.sin_sq_add_cos_sq θ

/-- If `0 < r`, then for all real `θ` and `z` there is an integer `k` with
`cylAngle (cylPoint r θ z) = θ - k * (2 * π)`. The first two coordinates of the point form
the complex number `r * exp (θ * I)`, whose argument is `θ` reduced to `Set.Ioc (-π) π`. -/
theorem cylAngle_cyl {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    ∃ k : ℤ, cylAngle (CellAnalysis.cylPoint r θ z) = θ - k * (2 * Real.pi) := by
  refine ⟨toIocDiv (mul_pos two_pos Real.pi_pos) (-Real.pi) θ, ?_⟩
  have e : (((CellAnalysis.cylPoint r θ z) 0 : ℝ) : ℂ) + (((CellAnalysis.cylPoint r θ z) 1 : ℝ) : ℂ) * Complex.I =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp [CellAnalysis.cylPoint]
    ring
  unfold cylAngle
  rw [e, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul]

/-- For every cell box `K`, the solid `K.solid` is a closed subset of `ℝ³`. It is the intersection
of four closed sets, each given by an inequality `≤` between continuous functions. -/
theorem solid_isClosed (K : CellBox) : IsClosed K.solid := by
  have hR : Continuous CellAnalysis.cylRadius := by unfold CellAnalysis.cylRadius; fun_prop
  have hH : Continuous CellAnalysis.cylHeight := by unfold CellAnalysis.cylHeight; fun_prop
  simp only [CellBox.solid, Set.ofPred_and]
  exact (isClosed_le continuous_const hR).inter ((isClosed_le hR continuous_const).inter
    ((isClosed_le continuous_const hH.abs).inter (isClosed_le hH.abs continuous_const)))

end

section

open MeasureTheory Finset Filter Topology

/-- For all real `r`, `θ`, `z`, the line `s ↦ cylPoint r θ s` in `ℝ³` has derivative
`axialUnit` at `z`. The line is `s • axialUnit + cylPoint r θ 0`. -/
theorem path_height (r θ z : ℝ) : HasDerivAt (fun s => cylPoint r θ s) axialUnit z := by
  have e : (fun s => cylPoint r θ s) = fun s => s • axialUnit + cylPoint r θ 0 := by
    funext s; ext j; fin_cases j <;> simp [cylPoint, axialUnit]
  rw [e]
  have h := ((hasDerivAt_id z).smul_const axialUnit).add_const (cylPoint r θ 0)
  simpa using h

/-- For all real `r`, `θ`, `z`, the line `s ↦ cylPoint s θ z` in `ℝ³` has derivative
`radialUnit θ` at `r`. The line is `s • radialUnit θ` plus a constant vector. -/
theorem path_radial (r θ z : ℝ) : HasDerivAt (fun s => cylPoint s θ z) (radialUnit θ) r := by
  have e : (fun s => cylPoint s θ z) = fun s => s • radialUnit θ + EuclideanSpace.single 2 z := by
    funext s; ext j; fin_cases j <;> simp [cylPoint, radialUnit]
  rw [e]
  have h := ((hasDerivAt_id r).smul_const (radialUnit θ)).add_const (EuclideanSpace.single 2 z : Space)
  simpa using h

/-- The curve `t ↦ radialUnit t` in `ℝ³` has derivative `angularUnit θ` at every real `θ`. Its
coordinates are `cos t`, `sin t` and `0`. -/
theorem path_radialUnit (θ : ℝ) : HasDerivAt (fun t => radialUnit t) (CellAnalysis.angularUnit θ) θ := by
  have e : (fun t => radialUnit t) = fun t => Real.cos t • (EuclideanSpace.single 0 1 : Breakdown.Space)
      + Real.sin t • (EuclideanSpace.single 1 1 : Breakdown.Space) := by
    funext t; ext j; fin_cases j <;> simp [radialUnit]
  rw [e]
  have h := ((Real.hasDerivAt_cos θ).smul_const (EuclideanSpace.single 0 1 : Breakdown.Space)).add
    ((Real.hasDerivAt_sin θ).smul_const (EuclideanSpace.single 1 1 : Breakdown.Space))
  have e2 : CellAnalysis.angularUnit θ = (-Real.sin θ) • (EuclideanSpace.single 0 1 : Breakdown.Space)
      + Real.cos θ • (EuclideanSpace.single 1 1 : Breakdown.Space) := by
    ext j; fin_cases j <;> simp [CellAnalysis.angularUnit]
  rw [e2]
  exact h

/-- Let `Φ : ℝ → ℝ` have derivative `Φ' t` at every `t`, with `Φ'` continuous, and let
`Φ (2 * π) = Φ 0` and `w = azimuth m k`. Then `∫ t in 0..2 * π, exp (-(w * t) * I) * Φ' t`
equals `w * I * ∫ t in 0..2 * π, exp (-(w * t) * I) * Φ t`. By integration by parts; the
boundary terms cancel because `w` is an integer and `Φ (2 * π) = Φ 0`. -/
theorem mode_of_deriv {Φ Φ' : ℝ → ℝ} (m : ℕ) (k : ℤ) (hd : ∀ t, HasDerivAt Φ (Φ' t) t) (hc : Continuous Φ')
    (hper : Φ (2 * Real.pi) = Φ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m k * t : ℝ) * Complex.I) * (Φ' t : ℂ) =
      ((azimuth m k : ℂ) * Complex.I) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m k * t : ℝ) * Complex.I) * (Φ t : ℂ) := by
  set w : ℝ := azimuth m k with hw
  have hu : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-(w * t : ℝ) * Complex.I))
      (Complex.exp (-(w * t : ℝ) * Complex.I) * (-((w * 1 : ℝ) : ℂ) * Complex.I)) t := fun t =>
    ((((hasDerivAt_id t).const_mul w).ofReal_comp.neg).mul_const Complex.I).cexp
  have hv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Φ t : ℂ)) (Φ' t : ℂ) t := fun t => (hd t).ofReal_comp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * Real.pi)
    (fun t _ => hu t) (fun t _ => hv t)
    ((by fun_prop : Continuous (fun t : ℝ => Complex.exp (-(w * t : ℝ) * Complex.I) *
      (-((w * 1 : ℝ) : ℂ) * Complex.I))).intervalIntegrable _ _)
    ((Complex.continuous_ofReal.comp hc).intervalIntegrable _ _)
  beta_reduce at hibp
  rw [hibp]
  have h2 : Complex.exp (-(w * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
    have : -(((w * (2 * Real.pi) : ℝ)) : ℂ) * Complex.I = ((-(k * m) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hw]; unfold azimuth; push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have h0 : Complex.exp (-(w * 0 : ℝ) * Complex.I) = 1 := by simp
  rw [h2, h0, hper]
  have e : (fun t : ℝ => Complex.exp (-(w * t : ℝ) * Complex.I) * (-((w * 1 : ℝ) : ℂ) * Complex.I) * (Φ t : ℂ)) =
      fun t => (-((w : ℂ) * Complex.I)) * (Complex.exp (-(w * t : ℝ) * Complex.I) * (Φ t : ℂ)) := by
    funext t; push_cast; ring
  rw [e, intervalIntegral.integral_const_mul]
  ring

/-- The curve `t ↦ angularUnit t` in `ℝ³` has derivative `-radialUnit θ` at every real `θ`. Its
coordinates are `-sin t`, `cos t` and `0`. -/
theorem path_angularUnit (θ : ℝ) : HasDerivAt (fun t => angularUnit t) (-CellAnalysis.radialUnit θ) θ := by
  have e : (fun t => angularUnit t) = fun t => (-Real.sin t) • (EuclideanSpace.single 0 1 : Breakdown.Space)
      + Real.cos t • (EuclideanSpace.single 1 1 : Breakdown.Space) := by
    funext t; ext j; fin_cases j <;> simp [angularUnit]
  rw [e]
  have h := ((Real.hasDerivAt_sin θ).neg.smul_const (EuclideanSpace.single 0 1 : Breakdown.Space)).add
    ((Real.hasDerivAt_cos θ).smul_const (EuclideanSpace.single 1 1 : Breakdown.Space))
  have e2 : -CellAnalysis.radialUnit θ = (-Real.cos θ) • (EuclideanSpace.single 0 1 : Breakdown.Space)
      + (-Real.sin θ) • (EuclideanSpace.single 1 1 : Breakdown.Space) := by
    ext j; fin_cases j <;> simp [CellAnalysis.radialUnit]
  rw [e2]
  exact h

end

section

open MeasureTheory Matrix

/-- The map `pairVec`, which lists the nine entries of `s : Fin 3 → Fin 3 → ℂ` row by row and then
the three entries of `v : Fin 3 → ℂ` as a vector `Fin 12 → ℂ`, is additive:
`pairVec (x + y) (u + w) = pairVec x u + pairVec y w`. -/
theorem pairVec_add (x y : Fin 3 → Fin 3 → ℂ) (u w : Fin 3 → ℂ) :
    pairVec (x + y) (u + w) = pairVec x u + pairVec y w := by
  funext j
  simp only [pairVec, Pi.add_apply]
  split_ifs <;> rfl

/-- For every complex `x`, every `s : Fin 3 → Fin 3 → ℂ` and every index `i`,
`curlComp (x • s) i = x * curlComp s i`. -/
theorem curl_smul (x : ℂ) (s : Fin 3 → Fin 3 → ℂ) (i : Fin 3) :
    curlComp (x • s) i = x * curlComp s i := by
  simp only [curlComp, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- For every complex `t`, every `x : Fin 3 → Fin 3 → ℂ` and every `u : Fin 3 → ℂ`,
`pairVec (t • x) (t • u) = t • pairVec x u`. -/
theorem pvec_smul (t : ℂ) (x : Fin 3 → Fin 3 → ℂ) (u : Fin 3 → ℂ) :
    pairVec (t • x) (t • u) = t • pairVec x u := by
  funext j
  simp only [pairVec, Pi.smul_apply]
  split_ifs <;> rfl

/-- For every angle `θ` and every index `a`, the frame vector `frameUnit θ a` of `ℝ³` has norm at
most two. By the triangle inequality and `|cos θ| ≤ 1`, `|sin θ| ≤ 1`. -/
theorem unit_le (θ : ℝ) (a : Fin 3) : ‖frameUnit θ a‖ ≤ 2 := by
  fin_cases a
  · simp only [frameUnit, radialUnit]
    refine (norm_add_le _ _).trans ?_
    simp only [PiLp.norm_single, Real.norm_eq_abs]
    linarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
  · simp only [frameUnit, angularUnit]
    refine (norm_add_le _ _).trans ?_
    simp only [PiLp.norm_single, Real.norm_eq_abs, abs_neg]
    linarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
  · simp [frameUnit, axialUnit]

/-- If `0 ≤ r`, then `cylRadius (cylPoint r θ z) = r` for all real `θ` and `z`. By
`cos θ ^ 2 + sin θ ^ 2 = 1` and `√(r ^ 2) = r`. -/
theorem cyl_radius {r : ℝ} (hr : 0 ≤ r) (θ z : ℝ) : cylRadius (cylPoint r θ z) = r := by
  simp only [cylRadius, cylPoint]
  simp
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ]
  exact Real.sqrt_sq hr

/-- For a cell box `Kb` with `IsCellBox Kb` and every `p` in `Kb.rect`,
`Kb.lineWeight p.1 ≤ C * p.1`, where `C = 1` if `Kb.r₁ = 0` and `C = Kb.r₁⁻¹` otherwise.
In the first case the weight is `p.1`; in the second it is `1` and `Kb.r₁ ≤ p.1`. -/
theorem lineWeight_le_mul (Kb : CellBox) (hK : IsCellBox Kb) {p : ℝ × ℝ} (hp : p ∈ Kb.rect) :
    Kb.lineWeight p.1 ≤ (if Kb.r₁ = 0 then 1 else Kb.r₁⁻¹) * p.1 := by
  unfold CellBox.lineWeight
  split_ifs with h
  · rw [one_mul]
  · have h0 : 0 < Kb.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h)
    rw [inv_mul_eq_div, le_div_iff₀ h0, one_mul]
    exact hp.1.1

/-- The angular unit vector `angularUnit θ = (-sin θ, cos θ, 0)` of `ℝ³` does not change when `θ`
increases by `2 * π`: `angularUnit (θ + 2 * π) = angularUnit θ`. -/
theorem ang_per (θ : ℝ) : angularUnit (θ + 2 * Real.pi) = angularUnit θ := by
  simp only [angularUnit, Real.cos_add_two_pi, Real.sin_add_two_pi]

end

section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

/-- For every `s : Fin 3 → Fin 3 → ℂ` and every `w : Fin 3 → ℂ`, the squared norms of the twelve
entries of `pairVec s w` add up to `sumSq s + vecSq w`. -/
theorem norms_pairVec (s : Fin 3 → Fin 3 → ℂ) (w : Fin 3 → ℂ) :
    ∑ j, ‖pairVec s w j‖ ^ 2 = sumSq s + vecSq w := by
  simp [Fin.sum_univ_succ, pairVec, sumSq, vecSq]
  ring

/-- For every `s : Fin 3 → Fin 3 → ℂ`, `curlComp s 0 = s 2 1 - s 1 2`,
`curlComp s 1 = s 0 2 - s 2 0` and `curlComp s 2 = s 1 0 - s 0 1`. -/
theorem curlComp_eq (s : Fin 3 → Fin 3 → ℂ) :
    curlComp s 0 = s 2 1 - s 1 2 ∧ curlComp s 1 = s 0 2 - s 2 0 ∧ curlComp s 2 = s 1 0 - s 0 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [curlComp, permSign, Fin.sum_univ_three] <;> ring

end

open MeasureTheory Matrix Finset in
/-- For every cell box `K`, the map `p ↦ K.lineWeight p.1` from `ℝ × ℝ` to `ℂ`, the line weight of
the first coordinate seen as a complex number, is continuous. -/
theorem weight_cont (K : CellBox) : Continuous fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) := by
  unfold CellBox.lineWeight
  split_ifs
  · fun_prop
  · fun_prop

open MeasureTheory Matrix Polynomial in
open scoped ContDiff ENNReal in
/-- For every cell box `K`, the solid `K.solid` is a bounded subset of `ℝ³`. Its points `y` have
`cylRadius y ≤ K.r₂` and `|cylHeight y| ≤ K.z₂`, so it lies in the closed ball of radius
`|K.r₂| + |K.z₂|` about the origin. -/
theorem solid_bounded (K : CellBox) : Bornology.IsBounded K.solid := by
  refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := |K.r₂| + |K.z₂|)).subset fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨-, h2, -, h4⟩ := hy
  have hr0 : 0 ≤ CellAnalysis.cylRadius y := Real.sqrt_nonneg _
  have hrr : CellAnalysis.cylRadius y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hz : |CellAnalysis.cylHeight y| ^ 2 = y 2 ^ 2 := by rw [sq_abs]; rfl
  have hz0 : 0 ≤ |CellAnalysis.cylHeight y| := abs_nonneg _
  have ha : CellAnalysis.cylRadius y ≤ |K.r₂| := h2.trans (le_abs_self _)
  have hb : |CellAnalysis.cylHeight y| ≤ |K.z₂| := h4.trans (le_abs_self _)
  have hsum : ∑ i : Fin 3, ‖y i‖ ^ 2 ≤ (|K.r₂| + |K.z₂|) ^ 2 := by
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg K.r₂, abs_nonneg K.z₂]
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i : Fin 3, ‖y i‖ ^ 2) ≤ Real.sqrt ((|K.r₂| + |K.z₂|) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = |K.r₂| + |K.z₂| := Real.sqrt_sq (by positivity)

section

open MeasureTheory Matrix Set

/-- For all real `r`, `θ`, `z`, the coordinate with index `1` of `cylPoint r θ z` is `r * sin θ`. -/
theorem pt1 (r θ z : ℝ) : cylPoint r θ z 1 = r * Real.sin θ := by simp [cylPoint]

/-- For all real `r`, `θ`, `z`, the coordinate with index `0` of `cylPoint r θ z` is `r * cos θ`. -/
theorem pt0 (r θ z : ℝ) : cylPoint r θ z 0 = r * Real.cos θ := by simp [cylPoint]

end

section

open MeasureTheory Polynomial

/-- For every `B : CellBases` and every `j`, the radial polynomial `B.radialPoly j` is
continuously differentiable on `ℝ` (`ContDiff ℝ 1`). -/
theorem rpoly_cd (B : CellBases) (j : ℕ) : ContDiff ℝ 1 (B.radialPoly j) := by
  unfold CellBases.radialPoly; fun_prop

/-- For every cell box `K`, the reference coordinate
`K.refR r = (2 * r - K.r₁ - K.r₂) / (K.r₂ - K.r₁)` is a continuous function of `r`. -/
theorem refR_cont (K : CellBox) : Continuous K.refR := by unfold CellBox.refR; fun_prop

/-- For every `B : CellBases` and every `l`, the height polynomial `B.heightPoly l` is
continuously differentiable on `ℝ` (`ContDiff ℝ 1`). -/
theorem hpoly_cd (B : CellBases) (l : ℕ) : ContDiff ℝ 1 (B.heightPoly l) := by
  unfold CellBases.heightPoly; fun_prop

/-- For every cell box `K`, the reference coordinate
`K.refZ z = (2 * z - K.z₁ - K.z₂) / (K.z₂ - K.z₁)` is a continuous function of `z`. -/
theorem refZ_cont (K : CellBox) : Continuous K.refZ := by unfold CellBox.refZ; fun_prop

end

section

open MeasureTheory Real
open scoped ContDiff

/-- For all real `r`, `θ`, `z`, `cylPoint r θ (-z) = SteadyCert.mirror (cylPoint r θ z)`, where
`SteadyCert.mirror` changes the sign of the coordinate with index `2` of a point of `ℝ³`. -/
theorem cylPoint_mirror (r θ z : ℝ) : cylPoint r θ (-z) = SteadyCert.mirror (cylPoint r θ z) := by
  ext i; fin_cases i <;> simp [cylPoint, SteadyCert.mirror]

/-- For all real `r`, `z`, `θ`, `cylPoint r (θ + 2 * π) z = cylPoint r θ z`: the map
`θ ↦ cylPoint r θ z` has period `2 * π`. -/
theorem cyl_period (r z θ : ℝ) : cylPoint r (θ + 2 * π) z = cylPoint r θ z := by
  simp [cylPoint, Real.cos_add_two_pi, Real.sin_add_two_pi]

end

section

open MeasureTheory Real Set

/-- For every `y` in `ℝ³`, `cylRadius (SteadyCert.mirror y) = cylRadius y`: changing the sign of
the coordinate with index `2` does not change the cylindrical radius. -/
theorem cylRadius_mirror (y : Space) : cylRadius (SteadyCert.mirror y) = cylRadius y := by simp [cylRadius, SteadyCert.mirror]

/-- For every `y` in `ℝ³`, `|cylHeight (SteadyCert.mirror y)| = |cylHeight y|`: the mirror map
changes only the sign of the height. -/
theorem mirror_height (y : Space) : |cylHeight (SteadyCert.mirror y)| = |cylHeight y| := by
  simp [cylHeight, SteadyCert.mirror, abs_neg]

/-- For every cell box `K`, the set `K.solid` of the points `y` of `ℝ³` with
`K.r₁ ≤ cylRadius y ≤ K.r₂` and `K.z₁ ≤ |cylHeight y| ≤ K.z₂` is measurable. The radius
`cylRadius y = √(y 0 ^ 2 + y 1 ^ 2)` and the height `cylHeight y = y 2` are continuous, so the
set is closed. -/
theorem solid_meas (K : CellBox) : MeasurableSet K.solid := by
  have hR : Continuous CellAnalysis.cylRadius := by unfold CellAnalysis.cylRadius; fun_prop
  have hH : Continuous CellAnalysis.cylHeight := by unfold CellAnalysis.cylHeight; fun_prop
  have : IsClosed K.solid := by
    simp only [CellBox.solid, Set.ofPred_and]
    exact (isClosed_le continuous_const hR).inter ((isClosed_le hR continuous_const).inter
      ((isClosed_le continuous_const hH.abs).inter (isClosed_le hH.abs continuous_const)))
  exact this.measurableSet

end

section

open MeasureTheory Set

/-- The map `((r, z), θ) ↦ cylPoint r θ z` from `(ℝ × ℝ) × ℝ` to `ℝ³` is continuous. -/
theorem continuous_cylPoint_joint : Continuous (fun q : (ℝ × ℝ) × ℝ => cylPoint q.1.1 q.2 q.1.2) := by
  unfold cylPoint
  exact (((continuous_euclideanSpace_single 0).comp (by fun_prop)).add ((continuous_euclideanSpace_single 1).comp (by fun_prop))).add
    ((continuous_euclideanSpace_single 2).comp (by fun_prop))

/-- For each `c : Fin 3`, the frame vector `frameUnit θ c` of `ℝ³` is a continuous function of the
angle `θ`. The three vectors are `radialUnit θ`, `angularUnit θ` and `axialUnit`; cosine and
sine are continuous and `axialUnit` is constant. -/
theorem frameUnit_cont (c : Fin 3) : Continuous fun θ : ℝ => frameUnit θ c := by
  fin_cases c
  · show Continuous fun θ : ℝ => radialUnit θ
    exact ((continuous_euclideanSpace_single 0).comp Real.continuous_cos).add ((continuous_euclideanSpace_single 1).comp Real.continuous_sin)
  · show Continuous fun θ : ℝ => angularUnit θ
    exact ((continuous_euclideanSpace_single 0).comp Real.continuous_sin.neg).add
      ((continuous_euclideanSpace_single 1).comp Real.continuous_cos)
  · exact continuous_const

/-- For every angle `θ`, each of the three frame vectors `frameUnit θ c` of `ℝ³` has norm one. -/
theorem frameUnit_norm (θ : ℝ) (c : Fin 3) : ‖frameUnit θ c‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  fin_cases c <;> simp [Fin.sum_univ_three, frameUnit, radialUnit, angularUnit, axialUnit]

/-- For a cell box `K` with `IsCellBox K`, Lebesgue measure on `ℝ × ℝ` restricted to `K.rect` is
at most Lebesgue measure restricted to the open half plane `Ioi 0 ×ˢ univ`. The rectangle
lies in `Ici 0 ×ˢ univ`, which differs from the open half plane by a null set. -/
theorem rect_le (K : CellBox) (hK : IsCellBox K) :
    volume.restrict K.rect ≤ volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  refine Measure.restrict_mono_ae ?_
  have hsub : K.rect ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := fun p hp =>
    ⟨le_trans hK.r_order.1 hp.1.1, trivial⟩
  refine hsub.eventuallySubset.trans ?_
  exact (Measure.set_prod_ae_eq (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm .rfl).subset

/-- For all real `r`, `θ`, `z`, `cylPoint (-r) θ z = cylPoint r (θ + π) z`: changing the sign of
the radius has the same effect as adding `π` to the angle. -/
theorem cyl_neg (r θ z : ℝ) : cylPoint (-r) θ z = cylPoint r (θ + Real.pi) z := by
  simp only [cylPoint, Real.cos_add_pi, Real.sin_add_pi, mul_neg, neg_mul]

/-- The radial unit vector `radialUnit θ = (cos θ, sin θ, 0)` of `ℝ³` does not change when `θ`
increases by `2 * π`: `radialUnit (θ + 2 * π) = radialUnit θ`. -/
theorem radial_per (θ : ℝ) : radialUnit (θ + 2 * Real.pi) = radialUnit θ := by
  simp only [radialUnit, Real.cos_add_two_pi, Real.sin_add_two_pi]

end

section

open MeasureTheory Set
open scoped ContDiff

/-- For all real `r` and `z`, the point `cylPoint r θ z` of `ℝ³` is a continuous function of the
angle `θ`. -/
theorem lp_cyl_cont (r z : ℝ) : Continuous fun θ : ℝ => cylPoint r θ z := by
  unfold cylPoint
  exact (((continuous_euclideanSpace_single 0).comp (continuous_const.mul Real.continuous_cos)).add
    ((continuous_euclideanSpace_single 1).comp (continuous_const.mul Real.continuous_sin))).add continuous_const

/-- For all real `r`, `θ`, `z`, the point `cylPoint r θ z = (r * cos θ, r * sin θ, z)` of `ℝ³` has
`‖cylPoint r θ z‖ ≤ 2 * |r| + |z|`. By the triangle inequality on the three coordinate vectors
and `|cos θ| ≤ 1`, `|sin θ| ≤ 1`. -/
theorem cyl_norm (r θ z : ℝ) : ‖cylPoint r θ z‖ ≤ 2 * |r| + |z| := by
  unfold cylPoint
  refine (norm_add₃_le ..).trans ?_
  simp only [PiLp.norm_single, Real.norm_eq_abs, abs_mul]
  nlinarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ, abs_nonneg r, abs_nonneg (Real.cos θ),
    abs_nonneg (Real.sin θ)]

/-- If `0 < r`, then `cylRadius (cylPoint r θ z) = r` for all real `θ` and `z`. By
`cos θ ^ 2 + sin θ ^ 2 = 1` and `√(r ^ 2) = r`. -/
theorem rad_cyl {r : ℝ} (hr : 0 < r) (θ z : ℝ) : cylRadius (CellAnalysis.cylPoint r θ z) = r := by
  have h0 : (CellAnalysis.cylPoint r θ z) 0 = r * Real.cos θ := by simp [CellAnalysis.cylPoint]
  have h1 : (CellAnalysis.cylPoint r θ z) 1 = r * Real.sin θ := by simp [CellAnalysis.cylPoint]
  unfold cylRadius
  rw [h0, h1, show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ, Real.sqrt_sq hr.le]

/-- For all real `r`, `θ`, `z`, the coordinate with index `2` of `cylPoint r θ z` is `z`. -/
theorem cyl2 (r θ z : ℝ) : (cylPoint r θ z) 2 = z := by simp [cylPoint]

end

open MeasureTheory Set in
open scoped ContDiff ENNReal in
/-- For each index `a`, the vector `![radialUnit θ, angularUnit θ, axialUnit] a` of the
cylindrical frame depends continuously on the angle `θ`. Its coordinates are `Real.cos θ`,
`Real.sin θ`, `-Real.sin θ` or constants. -/
theorem frame_cont (a : Fin 3) :
    Continuous (fun θ : ℝ => (![radialUnit θ, angularUnit θ, axialUnit] : Fin 3 → Space) a) := by
  fin_cases a
  · show Continuous (fun θ : ℝ => radialUnit θ)
    simp only [radialUnit_eq]
    fun_prop
  · show Continuous (fun θ : ℝ => angularUnit θ)
    simp only [angularUnit_eq]
    fun_prop
  · exact continuous_const

open MeasureTheory Set Filter in
open scoped ContDiff in
/-- For all real `r`, `θ`, `z`, `c`, adding the vector `EuclideanSpace.single 2 c = (0, 0, c)` to
`cylPoint r θ z` gives `cylPoint r θ (z + c)`. -/
theorem cyl_shift (r θ z c : ℝ) :
    cylPoint r θ z + EuclideanSpace.single 2 c = cylPoint r θ (z + c) := by
  ext i
  fin_cases i <;> simp [cylPoint]

section

open MeasureTheory Set Filter Topology
open scoped ContDiff Real

/-- Let `H` be a field on `ℝ³` of continuous bilinear maps on `ℝ³` with values in `ℝ³`, almost
everywhere strongly measurable for Lebesgue measure. If
`y ↦ ∑ i, ∑ j, ‖H y (unitVector i) (unitVector j)‖ ^ 2` is integrable, then so is
`y ↦ SteadyCert.entrySq (H y axialUnit)`, the part `i = 2` of that sum. -/
theorem axial_sq {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hm : AEStronglyMeasurable H volume)
    (hi : Integrable (fun y => ∑ i : Fin 3, ∑ j : Fin 3, ‖H y (unitVector i) (unitVector j)‖ ^ 2)) :
    Integrable (fun y => SteadyCert.entrySq (H y axialUnit)) := by
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · unfold SteadyCert.entrySq
    exact Finset.aestronglyMeasurable_sum (f := fun i y => ‖H y axialUnit (unitVector i)‖ ^ 2) Finset.univ
      fun i _ => (((hm.apply_continuousLinearMap axialUnit).apply_continuousLinearMap (unitVector i)).norm.pow 2)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by unfold SteadyCert.entrySq; positivity)]
    unfold SteadyCert.entrySq
    exact Finset.single_le_sum (f := fun i => ∑ j : Fin 3, ‖H y (unitVector i) (unitVector j)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ (2 : Fin 3))

/-- For a cell box `K` with `IsCellBox K`, the rectangle `K.rect` is contained in
`Icc 0 K.r₂ ×ˢ Icc (-K.z₂) K.z₂`. -/
theorem rect_sub (K : CellBox) (hK : IsCellBox K) : K.rect ⊆ Icc 0 K.r₂ ×ˢ Icc (-K.z₂) K.z₂ :=
  prod_mono (Icc_subset_Icc hK.r_order.1 le_rfl) (Icc_subset_Icc (by linarith [hK.z_order.1, hK.z_order.2]) le_rfl)

end

section

open MeasureTheory Set Real

/-- For every continuous bilinear map `T` on `ℝ³` with values in `ℝ³`, all indices `a`, `b`, `c`
and every real `θ`, `frameThird (θ + 2 * π) T a b c = frameThird θ T a b c`. -/
theorem frameThird_per (θ : ℝ) (T : Space →L[ℝ] Space →L[ℝ] Space) (a b c : Fin 3) :
    frameThird (θ + 2 * π) T a b c = frameThird θ T a b c := by
  simp only [frameThird, frameUnit, radialUnit, angularUnit, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For every `s : Fin 3 → Fin 3 → ℂ`, the sum of squares `curlSq s = ∑ i, ‖curlComp s i‖ ^ 2` is
nonnegative. -/
theorem curlSq_nonneg (s : Fin 3 → Fin 3 → ℂ) : 0 ≤ curlSq s := by unfold curlSq; positivity

/-- For every `s : Fin 3 → Fin 3 → ℂ`, the sum of squares `sumSq s = ∑ a, ∑ b, ‖s a b‖ ^ 2` is
nonnegative. -/
theorem sumSq_nonneg (s : Fin 3 → Fin 3 → ℂ) : 0 ≤ sumSq s := by unfold sumSq; positivity

/-- For every `s : Fin 3 → Fin 3 → ℂ`, `curlSq s ≤ 27 * sumSq s`. Each `‖curlComp s i‖` is at most
the sum of the nine norms `‖s a b‖`, and the square of that sum is at most `9 * sumSq s` by
Cauchy-Schwarz. -/
theorem curlSq_le (s : Fin 3 → Fin 3 → ℂ) : curlSq s ≤ 27 * CellAnalysis.sumSq s := by
  have hs : CellAnalysis.sumSq s = ∑ q : Fin 3 × Fin 3, ‖s q.2 q.1‖ ^ 2 := by
    rw [CellAnalysis.sumSq, Finset.sum_comm, ← Finset.univ_product_univ, Finset.sum_product]
  have h1 : ∀ i, ‖CellAnalysis.curlComp s i‖ ^ 2 ≤ 9 * CellAnalysis.sumSq s := by
    intro i
    have hn : ‖CellAnalysis.curlComp s i‖ ≤ ∑ q : Fin 3 × Fin 3, ‖s q.2 q.1‖ := by
      unfold CellAnalysis.curlComp
      rw [← Finset.univ_product_univ, Finset.sum_product]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun l _ => ?_))
      rw [norm_mul, Complex.norm_real]
      have hp : ‖permSign i j l‖ ≤ 1 := by
        unfold permSign; split_ifs <;> simp
      calc ‖permSign i j l‖ * ‖s l j‖ ≤ 1 * ‖s l j‖ :=
            mul_le_mul_of_nonneg_right hp (norm_nonneg _)
        _ = ‖s l j‖ := one_mul _
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3 × Fin 3)))
      (f := fun q => ‖s q.2 q.1‖)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcs
    rw [hs]
    calc ‖CellAnalysis.curlComp s i‖ ^ 2 ≤ (∑ q : Fin 3 × Fin 3, ‖s q.2 q.1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ _ := by exact_mod_cast hcs
  unfold curlSq
  calc ∑ i : Fin 3, ‖CellAnalysis.curlComp s i‖ ^ 2 ≤ ∑ i : Fin 3, 9 * CellAnalysis.sumSq s := Finset.sum_le_sum fun i _ => h1 i
    _ = 27 * CellAnalysis.sumSq s := by simp; ring

/-- For all real `r`, `θ`, `z`, `cylPoint r (θ + 2 * π) z = cylPoint r θ z`: the point
`(r * cos θ, r * sin θ, z)` of `ℝ³` does not change when the angle `θ` increases by `2 * π`. -/
theorem cylPoint_add_two_pi (r θ z : ℝ) : cylPoint r (θ + 2 * π) z = cylPoint r θ z := by
  simp only [cylPoint, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For a cell box `K` with `IsCellBox K`, there is `C ≥ 0` such that every `p` in `K.rect` has
`0 ≤ K.lineWeight p.1` and `K.lineWeight p.1 ≤ C * p.1`. The constant is `1` if `K.r₁ = 0` and
`K.r₁⁻¹` otherwise. -/
theorem weight_le (K : CellBox) (hK : IsCellBox K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K.rect, 0 ≤ K.lineWeight p.1 ∧ K.lineWeight p.1 ≤ C * p.1 := by
  refine ⟨if K.r₁ = 0 then 1 else K.r₁⁻¹, ?_, fun p hp => ?_⟩
  · split_ifs
    · norm_num
    · exact inv_nonneg.2 hK.r_order.1
  · have h1 : K.r₁ ≤ p.1 := hp.1.1
    by_cases h : K.r₁ = 0
    · simp only [CellBox.lineWeight, h, ite_true]
      constructor <;> linarith
    · have hr : 0 < K.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h)
      simp only [CellBox.lineWeight, h, ite_false]
      refine ⟨zero_le_one, ?_⟩
      rw [inv_mul_eq_div, le_div_iff₀ hr]
      linarith

/-- For every natural number `m`, integer `n` and real `θ`, `exp (-(azimuth m n * θ) * I)` has the
same value at `θ + 2 * π` as at `θ`. Since `azimuth m n = n * m` is an integer, the two
exponents differ by an integer multiple of `2 * π * I`. -/
theorem phase_per (m : ℕ) (n : ℤ) (θ : ℝ) :
    Complex.exp (-((CellAnalysis.azimuth m n * (θ + 2 * π) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((CellAnalysis.azimuth m n * θ : ℝ) : ℂ) * Complex.I) := by
  have e : -((CellAnalysis.azimuth m n * (θ + 2 * π) : ℝ) : ℂ) * Complex.I =
      -((CellAnalysis.azimuth m n * θ : ℝ) : ℂ) * Complex.I + ((-(n * (m : ℤ)) : ℤ) : ℂ) * (2 * π * Complex.I) := by
    simp only [CellAnalysis.azimuth]; push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- For every angle `θ`, every continuous bilinear map `M` on `ℝ³` with values in `ℝ³` and all
indices `a`, `b`, `c`, `|frameThird θ M a b c| ≤ ‖M‖`. Here `frameThird θ M a b c` is the
inner product of `M (frameUnit θ c) (frameUnit θ b)` with `frameUnit θ a`, and the frame
vectors have norm at most one. -/
theorem frameThird_bound (θ : ℝ) (M : Space →L[ℝ] Space →L[ℝ] Space) (a b c : Fin 3) :
    |CellAnalysis.frameThird θ M a b c| ≤ ‖M‖ := by
  have h1 : ‖CellAnalysis.frameUnit θ c‖ ≤ 1 := unit_norm θ c
  have h2 : ‖CellAnalysis.frameUnit θ b‖ ≤ 1 := unit_norm θ b
  have h3 : |CellAnalysis.frameThird θ M a b c| ≤ ‖M (CellAnalysis.frameUnit θ c) (CellAnalysis.frameUnit θ b)‖ := inner_unit_bound θ _ a
  refine h3.trans ((M.le_opNorm₂ _ _).trans ?_)
  have h0 := norm_nonneg M
  calc ‖M‖ * ‖CellAnalysis.frameUnit θ c‖ * ‖CellAnalysis.frameUnit θ b‖ ≤ ‖M‖ * 1 * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- For a cell box `K` with `IsCellBox K`, every `p` in `K.rect` and every angle `θ`, the point
`cylPoint p.1 θ p.2` lies in the solid `K.solid`. Its cylindrical radius is `p.1` and the
absolute value of its height is `p.2`, because `0 ≤ p.1` and `0 ≤ p.2`. -/
theorem cyl_solid {K : CellBox} (hK : IsCellBox K) {p : ℝ × ℝ} (hp : p ∈ K.rect) (θ : ℝ) :
    CellAnalysis.cylPoint p.1 θ p.2 ∈ K.solid := by
  have h0 : 0 ≤ p.1 := hK.r_order.1.trans hp.1.1
  have hz : 0 ≤ p.2 := hK.z_order.1.trans hp.2.1
  have hr : CellAnalysis.cylRadius (CellAnalysis.cylPoint p.1 θ p.2) = p.1 := by
    unfold CellAnalysis.cylRadius
    have e : (CellAnalysis.cylPoint p.1 θ p.2) 0 ^ 2 + (CellAnalysis.cylPoint p.1 θ p.2) 1 ^ 2 = p.1 ^ 2 := by
      simp [CellAnalysis.cylPoint]
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [e, Real.sqrt_sq h0]
  have hh : CellAnalysis.cylHeight (CellAnalysis.cylPoint p.1 θ p.2) = p.2 := by simp [CellAnalysis.cylHeight, CellAnalysis.cylPoint]
  simp only [CellBox.solid, Set.mem_ofPred_eq, hr, hh, abs_of_nonneg hz]
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩

end

open MeasureTheory Set Real in
open scoped ContDiff in
/-- For every angle `θ` and all indices `i`, `l`, the sum over the three frame vectors of the
products of their coordinates `i` and `l` is one if `i = l` and zero otherwise:
`∑ a, frameUnit θ a i * frameUnit θ a l = if i = l then 1 else 0`. The nine cases follow from
`cos θ ^ 2 + sin θ ^ 2 = 1`. -/
theorem ts_orth (θ : ℝ) (i l : Fin 3) :
    ∑ a : Fin 3, frameUnit θ a i * frameUnit θ a l = if i = l then 1 else 0 := by
  have h := Real.cos_sq_add_sin_sq θ
  fin_cases i <;> fin_cases l <;>
    simp [Fin.sum_univ_three, frameUnit, radialUnit, angularUnit, axialUnit] <;> nlinarith [h]

section

open MeasureTheory

/-- Let `W : ℝ × ℝ → ℝ` be continuous with `0 ≤ W p` on `K.rect`, `P : ℝ × ℝ → ℂ` continuous, and
`F : ℝ × ℝ → ℂ` almost everywhere strongly measurable on `K.rect` with `W p * ‖F p‖ ^ 2`
integrable there. Then `F - P` is almost everywhere strongly measurable on `K.rect` and
`W p * ‖F p - P p‖ ^ 2` is integrable there, since `‖F - P‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 + 2 * ‖P‖ ^ 2`. -/
theorem subW_int (K : CellBox) (W : ℝ × ℝ → ℝ) (hW : Continuous W) (hW0 : ∀ p ∈ K.rect, 0 ≤ W p)
    (F P : ℝ × ℝ → ℂ) (hF : AEStronglyMeasurable F (volume.restrict K.rect))
    (hF2 : IntegrableOn (fun p => W p * ‖F p‖ ^ 2) K.rect) (hP : Continuous P) :
    AEStronglyMeasurable (fun p => F p - P p) (volume.restrict K.rect) ∧
    IntegrableOn (fun p => W p * ‖F p - P p‖ ^ 2) K.rect := by
  have hm : AEStronglyMeasurable (fun p => F p - P p) (volume.restrict K.rect) := hF.sub hP.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  have hPi : IntegrableOn (fun p => W p * ‖P p‖ ^ 2) K.rect :=
    (hW.mul (hP.norm.pow 2)).continuousOn.integrableOn_compact (rect_compact K)
  refine Integrable.mono' ((hF2.add hPi).const_mul 2) (hW.aestronglyMeasurable.mul (hm.norm.pow 2)) ?_
  refine (ae_restrict_iff' (rect_meas K)).2 (Filter.Eventually.of_forall fun p hp => ?_)
  have hw := hW0 p hp
  rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _))]
  have h1 : ‖F p - P p‖ ≤ ‖F p‖ + ‖P p‖ := norm_sub_le _ _
  have h2 : ‖F p - P p‖ ^ 2 ≤ 2 * ‖F p‖ ^ 2 + 2 * ‖P p‖ ^ 2 := by
    nlinarith [norm_nonneg (F p - P p), norm_nonneg (F p), norm_nonneg (P p), sq_nonneg (‖F p‖ - ‖P p‖)]
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

/-- If `Fw : ℝ × ℝ → ℂ` is integrable on the rectangle `K.rect` and `U : ℝ × ℝ → ℝ` is continuous,
then `p ↦ Fw p * U p` is integrable on `K.rect`. The rectangle is compact. -/
theorem psi_int {K : CellBox} {Fw : ℝ × ℝ → ℂ} (hF : IntegrableOn Fw K.rect) {U : ℝ × ℝ → ℝ}
    (hU : Continuous U) : IntegrableOn (fun p => Fw p * ((U p : ℝ) : ℂ)) K.rect :=
  hF.mul_continuousOn (Complex.continuous_ofReal.comp hU).continuousOn (rect_compact K)

/-- For every cell box `Kb`, the rectangle `Kb.rect` has finite Lebesgue measure:
`volume Kb.rect ≠ ⊤`. -/
theorem rect_fin (Kb : CellBox) : volume Kb.rect ≠ ⊤ :=
  (rect_compact Kb).measure_lt_top.ne

/-- For every angle `θ`, every `M : Fin 3 → Fin 3 → ℝ` and all indices `a`, `b`,
`frameMat θ (cartOpOfFrame θ M) a b = M a b`: the linear map `cartOpOfFrame θ M` on `ℝ³`
has the entries of `M` in the frame at the angle `θ`. The frame vectors are orthonormal. -/
theorem frameMat_cart (θ : ℝ) (M : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : CellAnalysis.frameMat θ (CellAnalysis.cartOpOfFrame θ M) a b = M a b := by
  have hv : CellAnalysis.frameMat θ (CellAnalysis.cartOpOfFrame θ M) a b = inner ℝ (CellAnalysis.cartOpOfFrame θ M (CellAnalysis.frameUnit θ b)) (CellAnalysis.frameUnit θ a) := rfl
  rw [hv]
  unfold CellAnalysis.cartOpOfFrame
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner, real_inner_smul_left, frame_orth]
  simp [Finset.sum_ite_eq']

/-- For every angle `θ` and every `M : Fin 3 → Fin 3 → ℝ`, the operator norm of
`cartOpOfFrame θ M` is at most `∑ a, ∑ b, |M a b|`. By the triangle inequality, since each
of the nine maps `u ↦ ⟪frameUnit θ b, u⟫ • frameUnit θ a` has norm one. -/
theorem cartOp_norm (θ : ℝ) (M : Fin 3 → Fin 3 → ℝ) : ‖cartOpOfFrame θ M‖ ≤ ∑ a, ∑ b, |M a b| := by
  unfold cartOpOfFrame
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, frameUnit_norm, frameUnit_norm,
    Real.norm_eq_abs]
  simp

/-- The components `frameVec θ u` of a vector of `ℝ³` in the cylindrical frame at the angle `θ` are
linear in the vector: `frameVec θ (∑ b, μ b • u b) i = ∑ b, μ b * frameVec θ (u b) i` for real
coefficients `μ b`, vectors `u b` indexed by `Fin N`, and each index `i`. -/
theorem rs_frameVec_sum {N : ℕ} (θ : ℝ) (μ : Fin N → ℝ) (u : Fin N → Space) (i : Fin 3) :
    frameVec θ (∑ b, μ b • u b) i = ∑ b, μ b * frameVec θ (u b) i := by
  simp only [frameVec_unit, sum_inner, real_inner_smul_left]

/-- For every cell box `Kb`, the function `p ↦ CellScalars.rHat Kb p`, which is
`p ↦ p.1 / Kb.lineWeight p.1` on `ℝ × ℝ`, is measurable. -/
theorem rHat_measurable (Kb : CellBox) : Measurable (fun p : ℝ × ℝ => CellScalars.rHat Kb p) := by
  unfold CellScalars.rHat
  exact measurable_fst.div ((lineWeight_cont Kb).measurable.comp measurable_fst)

end

open MeasureTheory ComplexConjugate in
/-- For every vector field `v` on `ℝ³`, every `m : ℕ`, `n : ℤ` and all real `r`, `z`,
`modeVec m n (-v) r z = -modeVec m n v r z`: the angular Fourier coefficients of the frame
components of the field change sign with the field. -/
theorem modeVec_negField (m : ℕ) (n : ℤ) (v : Space → Space) (r z : ℝ) :
    modeVec m n (-v) r z = -modeVec m n v r z := by
  funext a
  simp only [modeVec, Pi.neg_apply, frameVec_neg, Complex.ofReal_neg, mul_neg, intervalIntegral.integral_neg]

section

open MeasureTheory Filter Topology Set Real
open scoped ContDiff ENNReal NNReal Convolution

/-- Let `Icc (min lv ot) (max lv ot) = Icc K.r₁ K.r₂` and let the complex functions `V`, `G0` and
`c * T` be integrable on `K.rect`, where `c p = (p.1 - ot) / (lv - ot)`. Then
`1 / (lv - ot) * V + c * G0` and `1 / (lv - ot) * G0 + c * T` are integrable on
`Icc (min lv ot) (max lv ot) ×ˢ Icc K.z₁ K.z₂`, the compact set `K.rect`. -/
theorem radial_pair {K : CellBox} {V G0 T : ℝ × ℝ → ℂ}
    (hV : IntegrableOn V K.rect) (hG0 : IntegrableOn G0 K.rect) (lv ot : ℝ)
    (hset : Icc (min lv ot) (max lv ot) = Icc K.r₁ K.r₂)
    (hT : IntegrableOn (fun p : ℝ × ℝ => (((p.1 - ot) / (lv - ot) : ℝ) : ℂ) * T p) K.rect) :
    IntegrableOn (fun p : ℝ × ℝ => (((1 / (lv - ot) : ℝ)) : ℂ) * V p + (((p.1 - ot) / (lv - ot) : ℝ) : ℂ) * G0 p)
        (Icc (min lv ot) (max lv ot) ×ˢ Icc K.z₁ K.z₂) ∧
      IntegrableOn (fun p : ℝ × ℝ => (((1 / (lv - ot) : ℝ)) : ℂ) * G0 p + (((p.1 - ot) / (lv - ot) : ℝ) : ℂ) * T p)
        (Icc (min lv ot) (max lv ot) ×ˢ Icc K.z₁ K.z₂) := by
  rw [hset]
  have hc := rect_compact K
  exact ⟨(integrableOn_ofReal_mul_of_continuous hc (B := fun _ => 1 / (lv - ot)) continuous_const hV).add
      (integrableOn_ofReal_mul_of_continuous hc (B := fun p => (p.1 - ot) / (lv - ot)) (by fun_prop) hG0),
    (integrableOn_ofReal_mul_of_continuous hc (B := fun _ => 1 / (lv - ot)) continuous_const hG0).add hT⟩

/-- Let `Icc (min lv ot) (max lv ot) = Icc K.z₁ K.z₂` and let the complex functions `V`, `G2` and
`p ↦ p.1 * T p` be integrable on `K.rect`. With `c p = (p.2 - ot) / (lv - ot)`, the functions
`(1 / (lv - ot) * V + c * G2) * 1` and `p ↦ (1 / (lv - ot) * G2 p + c p * T p) * p.1` are
integrable on `Icc K.r₁ K.r₂ ×ˢ Icc (min lv ot) (max lv ot)`, the compact set `K.rect`. -/
theorem height_pair {K : CellBox} {V G2 T : ℝ × ℝ → ℂ}
    (hV : IntegrableOn V K.rect) (hG2 : IntegrableOn G2 K.rect)
    (hT : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * T p) K.rect) (lv ot : ℝ)
    (hset : Icc (min lv ot) (max lv ot) = Icc K.z₁ K.z₂) :
    IntegrableOn (fun p : ℝ × ℝ => ((((1 / (lv - ot) : ℝ)) : ℂ) * V p
        + (((p.2 - ot) / (lv - ot) : ℝ) : ℂ) * G2 p) * ((1 : ℝ) : ℂ))
        (Icc K.r₁ K.r₂ ×ˢ Icc (min lv ot) (max lv ot)) ∧
      IntegrableOn (fun p : ℝ × ℝ => ((((1 / (lv - ot) : ℝ)) : ℂ) * G2 p
        + (((p.2 - ot) / (lv - ot) : ℝ) : ℂ) * T p) * ((p.1 : ℝ) : ℂ))
        (Icc K.r₁ K.r₂ ×ˢ Icc (min lv ot) (max lv ot)) := by
  rw [hset]
  have hc := rect_compact K
  refine ⟨?_, ?_⟩
  · have h := (integrableOn_ofReal_mul_of_continuous hc (B := fun _ => 1 / (lv - ot)) continuous_const hV).add
      (integrableOn_ofReal_mul_of_continuous hc (B := fun p => (p.2 - ot) / (lv - ot)) (by fun_prop) hG2)
    refine h.congr_fun (fun p _ => ?_) (rect_meas K)
    simp only [Pi.add_apply, Complex.ofReal_one, mul_one]
  · have h := (integrableOn_ofReal_mul_of_continuous hc (B := fun p => 1 / (lv - ot) * p.1) (by fun_prop) hG2).add
      (integrableOn_ofReal_mul_of_continuous hc (B := fun p => (p.2 - ot) / (lv - ot)) (by fun_prop) hT)
    refine h.congr_fun (fun p _ => ?_) (rect_meas K)
    simp only [Pi.add_apply]
    push_cast
    ring

end

section

open MeasureTheory Finset Filter Topology

/-- For all real `r`, `θ`, `z`, the curve `t ↦ cylPoint r t z` in `ℝ³` has derivative
`r • angularUnit θ` at `θ`. The curve is `r • radialUnit t` plus a constant vector. -/
theorem path_angle (r θ z : ℝ) : HasDerivAt (fun t => cylPoint r t z) (r • angularUnit θ) θ := by
  have e : (fun t => cylPoint r t z) = fun t => r • radialUnit t + EuclideanSpace.single 2 z := by
    funext s; ext j; fin_cases j <;> simp [cylPoint, radialUnit]
  rw [e]
  exact ((path_radialUnit θ).const_smul r).add_const _

/-- If a map `g` from `ℝ³` to `ℝ³` has Fréchet derivative `D` at `cylPoint r θ z`, then for every
index `a` the function `s ↦ frameVec θ (g (cylPoint s θ z)) a` has derivative
`frameMat θ D a 0` at `r`. By the chain rule along the line `s ↦ cylPoint s θ z`, whose
derivative is `radialUnit θ`. -/
theorem frame_radial_deriv {g : Space → Space} {D : Space →L[ℝ] Space} {r θ z : ℝ}
    (hg : HasFDerivAt g D (cylPoint r θ z)) (a : Fin 3) :
    HasDerivAt (fun s => frameVec θ (g (cylPoint s θ z)) a) (frameMat θ D a 0) r := by
  have e : (fun s => frameVec θ (g (cylPoint s θ z)) a) = fun s => inner ℝ (g (cylPoint s θ z)) (frameUnit θ a) :=
    funext fun s => frameVec_unit _ _ _
  rw [e]
  have h := (hg.comp_hasDerivAt r (path_radial r θ z)).inner ℝ (hasDerivAt_const r (frameUnit θ a))
  refine h.congr_deriv ?_
  simp only [inner_zero_right, zero_add]
  rfl

/-- If a map `g` from `ℝ³` to `ℝ³` has Fréchet derivative `D` at `cylPoint r θ z`, then for every
index `a` the function `s ↦ frameVec θ (g (cylPoint r θ s)) a` has derivative
`frameMat θ D a 2` at `z`. By the chain rule along the line `s ↦ cylPoint r θ s`, whose
derivative is `axialUnit`. -/
theorem frame_height_deriv {g : Space → Space} {D : Space →L[ℝ] Space} {r θ z : ℝ}
    (hg : HasFDerivAt g D (cylPoint r θ z)) (a : Fin 3) :
    HasDerivAt (fun s => frameVec θ (g (cylPoint r θ s)) a) (frameMat θ D a 2) z := by
  have e : (fun s => frameVec θ (g (cylPoint r θ s)) a) = fun s => inner ℝ (g (cylPoint r θ s)) (frameUnit θ a) :=
    funext fun s => frameVec_unit _ _ _
  rw [e]
  have h := (hg.comp_hasDerivAt z (path_height r θ z)).inner ℝ (hasDerivAt_const z (frameUnit θ a))
  refine h.congr_deriv ?_
  simp only [inner_zero_right, zero_add]
  rfl

/-- For every index `a`, the curve `t ↦ frameUnit t a` in `ℝ³` has a derivative at every real `θ`:
`angularUnit θ` for `a = 0`, `-radialUnit θ` for `a = 1` and `0` for `a = 2`. -/
theorem path_unit (θ : ℝ) (a : Fin 3) :
    HasDerivAt (fun t => frameUnit t a) (![angularUnit θ, -radialUnit θ, 0] a) θ := by
  fin_cases a
  · exact path_radialUnit θ
  · exact path_angularUnit θ
  · exact hasDerivAt_const θ axialUnit

end

open MeasureTheory Matrix in
open scoped ComplexOrder in
/-- For every `s : Fin 3 → Fin 3 → ℂ`, `curlSq s ≤ 2 * sumSq s`. Each `curlComp s i` is a
difference of two entries of `s`, and `‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
theorem curlSq_le_two (s : Fin 3 → Fin 3 → ℂ) : curlSq s ≤ 2 * sumSq s := by
  obtain ⟨h0, h1, h2⟩ := curlComp_eq s
  unfold curlSq sumSq
  simp only [Fin.sum_univ_three]
  rw [h0, h1, h2]
  nlinarith [norm_sub_sq_le_two_mul (s 2 1) (s 1 2), norm_sub_sq_le_two_mul (s 0 2) (s 2 0),
    norm_sub_sq_le_two_mul (s 1 0) (s 0 1), sq_nonneg ‖s 0 0‖, sq_nonneg ‖s 1 1‖, sq_nonneg ‖s 2 2‖]

section

open MeasureTheory Set

/-- For all indices `a`, `b`, `c`, the value `frameThird θ T a b c` is jointly continuous in the
angle `θ` and the continuous bilinear map `T` on `ℝ³` with values in `ℝ³`. The frame vectors
are continuous in `θ`, and evaluation and the inner product are continuous. -/
theorem frameThird_cont (a b c : Fin 3) :
    Continuous fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) => frameThird q.1 q.2 a b c := by
  unfold frameThird
  exact ((continuous_snd.clm_apply ((frameUnit_cont c).comp continuous_fst)).clm_apply
    ((frameUnit_cont b).comp continuous_fst)).inner ((frameUnit_cont a).comp continuous_fst)

/-- For every angle `θ`, every `u` in `ℝ³` and every index `a`, `|frameVec θ u a| ≤ ‖u‖`. By
Cauchy-Schwarz, since `frameVec θ u a` is the inner product of `u` with a vector of norm one. -/
theorem frameVec_abs (θ : ℝ) (u : Space) (a : Fin 3) : |frameVec θ u a| ≤ ‖u‖ := by
  rw [frameVec_unit]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [frameUnit_norm, mul_one]

/-- For each index `a`, the component `frameVec θ u a` is jointly continuous in `(θ, u)` on
`ℝ × ℝ³`. It is the inner product of `u` with `frameUnit θ a`, which is continuous in `θ`. -/
theorem frameVec_cont (a : Fin 3) :
    Continuous fun q : ℝ × Space => frameVec q.1 q.2 a := by
  simp_rw [frameVec_unit]
  exact continuous_snd.inner ((frameUnit_cont a).comp continuous_fst)

end

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellEnergy

open MeasureTheory Matrix in
open scoped ComplexOrder in
/-- Let `IsCellBox K` and `IsCellBases K B` hold, let `g : ℝ × ℝ → ℂ` with `K.lineWeight p.1 * g p`
integrable on `K.rect`, and let `ψ` be in the real span of the `e j l = basisFn B j l`,
`j, l ≤ Q`. Write `⟨f, h⟩ = ∫ p in K.rect, K.lineWeight p.1 * f p * h p`. Then
`⟨g, ψ⟩ = ∑ j l, ⟨ψ, e j l⟩ * B.coef K g j l`, as the `e j l` are orthonormal for `⟨·, ·⟩`. -/
theorem expand (K : CellAnalysis.CellBox) (B : CellAnalysis.CellBases) (_hK : CellAnalysis.IsCellBox K) (hB : CellAnalysis.IsCellBases K B) (Q : ℕ)
    (g : ℝ × ℝ → ℂ) (hg : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * g p) K.rect) (ψ : ℝ × ℝ → ℝ)
    (hψ : ψ ∈ Submodule.span ℝ (Set.range (fun jl : Fin (Q + 1) × Fin (Q + 1) => basisFn B jl.1 jl.2))) :
    ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * g p * (ψ p : ℂ) =
      ∑ jl : Fin (Q + 1) × Fin (Q + 1),
        ((∫ p in K.rect, K.lineWeight p.1 * ψ p * basisFn B jl.1 jl.2 p : ℝ) : ℂ) * B.coef K g jl.1 jl.2 := by
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hψ
  have hwc : Continuous (fun p : ℝ × ℝ => K.lineWeight p.1) := by
    unfold CellAnalysis.CellBox.lineWeight; split_ifs <;> fun_prop
  have hb : ∀ jl : Fin (Q + 1) × Fin (Q + 1), IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * g p *
      ((basisFn B jl.1 jl.2 p : ℝ) : ℂ)) K.rect := fun jl =>
    hg.mul_continuousOn (Complex.continuous_ofReal.comp (basis_continuous B _ _)).continuousOn (CellAnalysis.rect_compact K)
  have hpt : ∀ p : ℝ × ℝ, (K.lineWeight p.1 : ℂ) * g p *
      (((∑ jl, d jl • fun p => basisFn B jl.1 jl.2 p) p : ℝ) : ℂ) =
      ∑ jl : Fin (Q + 1) × Fin (Q + 1), (d jl : ℂ) * ((K.lineWeight p.1 : ℂ) * g p * ((basisFn B jl.1 jl.2 p : ℝ) : ℂ)) := by
    intro p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun jl _ => by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun jl _ => (hb jl).const_mul _)]
  refine Finset.sum_congr rfl fun jl _ => ?_
  rw [integral_const_mul]
  have hpt2 : ∀ p : ℝ × ℝ, K.lineWeight p.1 * (∑ jl', d jl' • fun p => basisFn B jl'.1 jl'.2 p) p *
      basisFn B jl.1 jl.2 p = ∑ jl' : Fin (Q + 1) × Fin (Q + 1),
        d jl' * (K.lineWeight p.1 * basisFn B jl'.1 jl'.2 p * basisFn B jl.1 jl.2 p) := by
    intro p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun jl' _ => by ring
  simp_rw [hpt2]
  rw [integral_finsetSum _ (fun jl' _ => ?_)]
  · have : ∀ jl' : Fin (Q + 1) × Fin (Q + 1), ((jl'.1 : ℕ) = jl.1 ∧ (jl'.2 : ℕ) = jl.2) ↔ jl' = jl := by
      intro jl'
      rw [Fin.val_inj, Fin.val_inj, Prod.ext_iff]
    simp only [integral_const_mul, orth2 K B hB, this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rfl
  · exact ((ContinuousOn.integrableOn_compact (CellAnalysis.rect_compact K)
      ((hwc.mul (basis_continuous B _ _)).mul (basis_continuous B _ _)).continuousOn)).const_mul _

end Breakdown.CellCert.CellEnergy

namespace Breakdown.CellCert.GivenModel

section

open MeasureTheory

/-- For every `m` and every family `P : Fin (J + 1) → CellPoly d`, the function
`harmonicValue m P` on `ℝ³` is measurable. It is the real part of a finite sum of polynomials
in `cylRadius y` and `|cylHeight y|` times phases `exp (c * cylAngle y * I)`, and these three
functions of `y` are measurable. -/
theorem harmonicValue_meas (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → CellPoly d) : Measurable (harmonicValue m P) := by
  unfold harmonicValue
  refine Complex.measurable_re.comp (Finset.measurable_sum _ (fun β _ => ?_))
  refine (measurable_const.mul ?_).mul ?_
  · exact ((evalPoly_cont' (P β)).comp (CellAnalysis.radius_cont.prodMk (continuous_abs.comp CellAnalysis.cylHeight_cont))).measurable
  · have hc : Continuous (fun t : ℝ => Complex.exp (((CellAnalysis.azimuth m ((β : ℕ) : ℤ) * t : ℝ) : ℂ) * Complex.I)) := by fun_prop
    exact hc.measurable.comp CellAnalysis.cylAngle_meas

/-- For every index `a`, the function `y ↦ vectorSign y a` on `ℝ³`, which is `-1` if
`cylHeight y < 0` and `a = 2` and `1` otherwise, is measurable. -/
theorem vectorSign_meas (a : Fin 3) : Measurable fun y => vectorSign y a := by
  unfold vectorSign
  exact Measurable.ite ((measurableSet_lt CellAnalysis.cylHeight_cont.measurable measurable_const).inter
    (MeasurableSet.const _)) measurable_const measurable_const

/-- For a cell mesh `M` and a cell `K`, the piece `M.piece K`, the solid of the box of `K` minus
the solids of the boxes of smaller index, is a measurable subset of `ℝ³`. -/
theorem piece_meas (M : CellMesh) (K : Fin M.cellCount) : MeasurableSet (M.piece K) :=
  (CellAnalysis.solid_meas _).diff (Finset.measurableSet_biUnion _ fun _K' _ => CellAnalysis.solid_meas _)

/-- If `M.box (R.cell b)` is a cell box, `p` is in its rectangle and, when `p.1 = 0`,
`R.harmonic b`, `R.profile b 0 0 l` and `R.profile b 1 0 l` are zero for all `l`, then
`frameVec θ (R.testField m b (cylPoint p.1 θ p.2)) i = Re (E * exp (I * k * θ))`, where
`E = evalPoly (R.profile b i) p.1 p.2`, `k = azimuth m (R.harmonic b)`. By cases on `p.1 = 0`. -/
theorem rs_term_frame {M : CellMesh} {N : ℕ} (R : RowData M N) (m : ℕ) (b : Fin N)
    (hK : CellAnalysis.IsCellBox (M.box (R.cell b))) (p : ℝ × ℝ) (hp : p ∈ (M.box (R.cell b)).rect)
    (hax : p.1 = 0 → R.harmonic b = 0 ∧ ∀ l, R.profile b 0 0 l = 0 ∧ R.profile b 1 0 l = 0)
    (θ : ℝ) (i : Fin 3) :
    CellAnalysis.frameVec θ (R.testField m b (CellAnalysis.cylPoint p.1 θ p.2)) i =
      (GivenModel.evalPoly (R.profile b i) p.1 p.2 * Complex.exp ((CellAnalysis.azimuth m (R.harmonic b : ℤ) * θ : ℝ) * Complex.I)).re := by
  obtain ⟨⟨hr1, hr2⟩, ⟨hz1, hz2⟩⟩ := hp
  have hr0 : 0 ≤ p.1 := le_trans hK.r_order.1 hr1
  have hz0 : 0 ≤ p.2 := le_trans hK.z_order.1 hz1
  have hR : CellAnalysis.cylRadius (CellAnalysis.cylPoint p.1 θ p.2) = p.1 := CellAnalysis.cyl_radius hr0 θ p.2
  have hH : CellAnalysis.cylHeight (CellAnalysis.cylPoint p.1 θ p.2) = p.2 := CellAnalysis.cyl2 _ _ _
  have hmem : CellAnalysis.cylPoint p.1 θ p.2 ∈ (M.box (R.cell b)).solid := by
    show _ ∧ _
    rw [hR, hH, abs_of_nonneg hz0]
    exact ⟨hr1, hr2, hz1, hz2⟩
  unfold RowData.testField
  rw [Set.indicator_of_mem hmem]
  have hvs : ∀ c, GivenModel.vectorSign (CellAnalysis.cylPoint p.1 θ p.2) c = 1 := by
    intro c
    simp [GivenModel.vectorSign, hH, not_lt.2 hz0]
  simp only [hR, hH, abs_of_nonneg hz0, hvs, one_mul]
  rcases eq_or_lt_of_le hr0 with h0 | hpos
  · obtain ⟨hβ, hP⟩ := hax h0.symm
    have hang : CellAnalysis.cylAngle (CellAnalysis.cylPoint p.1 θ p.2) = 0 := by
      simp [CellAnalysis.cylAngle, CellAnalysis.pt0, CellAnalysis.pt1, ← h0]
    have hE0 : GivenModel.evalPoly (R.profile b 0) p.1 p.2 = 0 := by
      rw [← h0]; exact rs_eval_axis _ (fun l => (hP l).1) _
    have hE1 : GivenModel.evalPoly (R.profile b 1) p.1 p.2 = 0 := by
      rw [← h0]; exact rs_eval_axis _ (fun l => (hP l).2) _
    rw [hang, hβ]
    fin_cases i <;>
      simp [CellAnalysis.frameVec, CellAnalysis.cartOfFrame, Fin.sum_univ_three, CellAnalysis.frameUnit, CellAnalysis.radialUnit, CellAnalysis.angularUnit, CellAnalysis.axialUnit,
        PiLp.inner_apply, hE0, hE1, CellAnalysis.azimuth]
  · obtain ⟨j, hj⟩ := CellAnalysis.cylAngle_cyl hpos θ p.2
    rw [hj]
    have hf : CellAnalysis.frameUnit (θ - j * (2 * Real.pi)) = CellAnalysis.frameUnit θ := by
      simp [CellAnalysis.frameUnit, CellAnalysis.radialUnit, CellAnalysis.angularUnit, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    have hc : ∀ w, CellAnalysis.cartOfFrame (θ - j * (2 * Real.pi)) w = CellAnalysis.cartOfFrame θ w := fun w => by
      unfold CellAnalysis.cartOfFrame; rw [hf]
    rw [hc]
    rw [show CellAnalysis.azimuth m (R.harmonic b : ℤ) * (θ - j * (2 * Real.pi)) =
        CellAnalysis.azimuth m (R.harmonic b : ℤ) * θ - ((R.harmonic b * m * j : ℤ) : ℝ) * (2 * Real.pi) by
      unfold CellAnalysis.azimuth; push_cast; ring, exp_ofReal_sub_int_mul_two_pi_mul_I]
    exact CellAnalysis.frameVec_cart θ _ i

end

end Breakdown.CellCert.GivenModel

namespace Breakdown.CellCert.CellAnalysis

open MeasureTheory Finset Filter Topology in
/-- If a map `g` from `ℝ³` to `ℝ³` has Fréchet derivative `D` at `y = cylPoint r θ z`, then for
every index `a` the function `t ↦ frameVec t (g (cylPoint r t z)) a` has derivative
`r * frameMat θ D a 1 + ![frameVec θ (g y) 1, -frameVec θ (g y) 0, 0] a` at `θ`. The second
term comes from the derivative of the frame vector `frameUnit t a`. -/
theorem frame_angle_deriv {g : Space → Space} {D : Space →L[ℝ] Space} {r θ z : ℝ}
    (hg : HasFDerivAt g D (cylPoint r θ z)) (a : Fin 3) :
    HasDerivAt (fun t => frameVec t (g (cylPoint r t z)) a)
      (r * CellAnalysis.frameMat θ D a 1 + ![frameVec θ (g (cylPoint r θ z)) 1, -frameVec θ (g (cylPoint r θ z)) 0, 0] a) θ := by
  have e : (fun t => frameVec t (g (cylPoint r t z)) a) = fun t => inner ℝ (g (cylPoint r t z)) (CellAnalysis.frameUnit t a) :=
    funext fun t => frameVec_unit _ _ _
  rw [e]
  have h := (hg.comp_hasDerivAt θ (path_angle r θ z)).inner ℝ (path_unit θ a)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, map_smul, real_inner_smul_left]
  have e1 : CellAnalysis.frameMat θ D a 1 = inner ℝ (D (CellAnalysis.angularUnit θ)) (CellAnalysis.frameUnit θ a) := rfl
  rw [e1, add_comm]
  congr 1
  fin_cases a
  · rfl
  · show inner ℝ (g (cylPoint r θ z)) (-radialUnit θ) = -frameVec θ (g (cylPoint r θ z)) 0
    rw [inner_neg_right]; rfl
  · show inner ℝ (g (cylPoint r θ z)) 0 = 0
    exact inner_zero_right _

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellFormula

section

open MeasureTheory ComplexConjugate

/-- For a cell layout `L`, a field tuple `x : Assembly.FieldTuple k`, an integer `n` and an index
`a`, `L.velMode n (-x) a = -L.velMode n x a`. Here `L.velMode n x a` is the function
`p ↦ modeVec L.order n x.1 p.1 p.2 a` on `ℝ × ℝ`, built from the first field `x.1` of `x`. -/
theorem velMode_negField (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (n : ℤ) (a : Fin 3) : L.velMode n (-x) a = -L.velMode n x a := by
  funext p
  simp only [CellLayout.velMode, Prod.fst_neg, CellAnalysis.modeVec_negField, Pi.neg_apply]

/-- For a cell layout `L`, a field tuple `x : Assembly.FieldTuple k`, an integer `n` and an index
`a`, `L.pressureGradMode n (-x) a = -L.pressureGradMode n x a`. Here
`L.pressureGradMode n x a` is the function `p ↦ modeVec L.order n x.2.2.2.2 p.1 p.2 a` on
`ℝ × ℝ`, built from the last field `x.2.2.2.2` of `x`. -/
theorem pressureGradMode_negField (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (n : ℤ) (a : Fin 3) :
    L.pressureGradMode n (-x) a = -L.pressureGradMode n x a := by
  funext p
  simp only [CellLayout.pressureGradMode, Prod.snd_neg, CellAnalysis.modeVec_negField, Pi.neg_apply]

end

end Breakdown.CellCert.CellFormula

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellAnalysis

open MeasureTheory in
/-- For a cell box `K` and `x` in `[K.r₁, K.r₂]`, `0 ≤ K.lineWeight x`. -/
theorem lineWeight_nonneg_of_mem (K : CellBox) {x : ℝ} (hx : x ∈ Set.Icc K.r₁ K.r₂) :
    0 ≤ K.lineWeight x := by
  unfold CellBox.lineWeight
  split_ifs
  · linarith [hx.1]
  · norm_num

open MeasureTheory ComplexConjugate in
/-- For a cell box `K` and a point `p` of `K.rect`, `0 ≤ K.lineWeight p.1`. -/
theorem lineWeight_fst_nonneg (K : CellBox) (p : ℝ × ℝ) (hp : p ∈ K.rect) : 0 ≤ K.lineWeight p.1 := by
  unfold CellBox.lineWeight
  split_ifs with h
  · have := hp.1.1
    linarith
  · exact zero_le_one

end Breakdown.CellCert.CellAnalysis

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellAnalysis

section

open MeasureTheory

/-- The integral of `G` against a real function `u` over the rectangle of the cell box `K`:
`rectPairing K G u = ∫ p in K.rect, G p * u p`. -/
def rectPairing (K : CellBox) (G : ℝ × ℝ → ℂ) (u : ℝ × ℝ → ℝ) : ℂ := ∫ p in K.rect, G p * (u p : ℂ)

/-- For a cell box `K`, the line weight `r ↦ K.lineWeight r` is continuous. -/
theorem lineWeight_continuous (K : CellBox) : Continuous (fun r : ℝ => K.lineWeight r) := by
  by_cases h : K.r₁ = 0
  · simp only [CellBox.lineWeight, h, ite_true]; exact continuous_id
  · simp only [CellBox.lineWeight, h, ite_false]; exact continuous_const

end

open MeasureTheory ComplexConjugate in
/-- The product basis function with the pair of indices `jl`, as a complex number:
`basisCPair B jl p = B.radialPoly jl.1 p.1 * B.heightPoly jl.2 p.2`. -/
def basisCPair (B : CellBases) (jl : ℕ × ℕ) (p : ℝ × ℝ) : ℂ := ((B.radialPoly jl.1 p.1 * B.heightPoly jl.2 p.2 : ℝ) : ℂ)

open MeasureTheory Finset in
/-- The open core of the cell box `K` in `ℝ³`: the points `y` with `K.r₁ < cylRadius y < K.r₂` and
`K.z₁ < |cylHeight y| < K.z₂`. -/
def openCore (K : CellBox) : Set Space :=
  {y | K.r₁ < cylRadius y ∧ cylRadius y < K.r₂ ∧ K.z₁ < |cylHeight y| ∧ |cylHeight y| < K.z₂}

open MeasureTheory Set in
open scoped ENNReal NNReal in
/-- `f` is almost everywhere strongly measurable on the rectangle of `K` and `p ↦ p.1 * ‖f p‖ ^ 2`
is integrable on it. -/
def RectSquare (K : CellBox) (f : ℝ × ℝ → ℂ) : Prop :=
  AEStronglyMeasurable f (volume.restrict K.rect) ∧ IntegrableOn (fun p => p.1 * ‖f p‖ ^ 2) K.rect

open MeasureTheory Set Real in
/-- `F` is almost everywhere strongly measurable on the rectangle of `K` and bounded on it: there is
`C` with `‖F p‖ ≤ C` for every `p ∈ K.rect`. -/
def BoundedOnRect (K : CellBox) (F : ℝ × ℝ → ℂ) : Prop :=
  AEStronglyMeasurable F (volume.restrict K.rect) ∧ ∃ C : ℝ, ∀ p ∈ K.rect, ‖F p‖ ≤ C

end Breakdown.CellCert.CellAnalysis

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellAnalysis

section

open MeasureTheory

/-- On the rectangle of `K`, a measurable function `f` with `0 ≤ f ≤ b` at every point, where `b` is
integrable on the rectangle, is integrable on the rectangle. -/
theorem integrableOn_rect_of_le (K : CellBox) {f b : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict K.rect))
    (hb : IntegrableOn b K.rect) (h : ∀ p ∈ K.rect, 0 ≤ f p ∧ f p ≤ b p) : IntegrableOn f K.rect := by
  refine Integrable.mono' hb hf ((ae_restrict_iff' (rect_meas K)).2 (ae_of_all _ (fun p hp => ?_)))
  rw [Real.norm_eq_abs, abs_of_nonneg (h p hp).1]
  exact (h p hp).2

/-- The pairing over the rectangle of `K` is homogeneous in the real test function:
`rectPairing K G (a * u) = a * rectPairing K G u`. -/
theorem rectPairing_smul (K : CellBox) (G : ℝ × ℝ → ℂ) (a : ℝ) (u : ℝ × ℝ → ℝ) :
    rectPairing K G (fun p => a * u p) = a * rectPairing K G u := by
  unfold rectPairing
  rw [← integral_const_mul]
  congr 1; funext p; push_cast; ring

/-- The pairing over the rectangle of `K` is additive in the test function: for `G` integrable on the
rectangle and continuous `u`, `v`,
`rectPairing K G (u + v) = rectPairing K G u + rectPairing K G v`. -/
theorem rectPairing_add (K : CellBox) {G : ℝ × ℝ → ℂ} (hG : IntegrableOn G K.rect) {u v : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) : rectPairing K G (fun p => u p + v p) = rectPairing K G u + rectPairing K G v := by
  unfold rectPairing
  rw [← integral_add (psi_int hG hu) (psi_int hG hv)]
  congr 1; funext p; push_cast; ring

end

section

open MeasureTheory Finset

/-- The set `openCore K` is open. -/
theorem isOpen_openCore (K : CellBox) : IsOpen (openCore K) := by
  have hR : Continuous CellAnalysis.cylRadius := by unfold CellAnalysis.cylRadius; fun_prop
  have hH : Continuous (fun y => |cylHeight y|) := by unfold cylHeight; fun_prop
  exact ((isOpen_lt continuous_const hR).inter ((isOpen_lt hR continuous_const).inter
    ((isOpen_lt continuous_const hH).inter (isOpen_lt hH continuous_const))))

/-- The set `openCore K` is contained in the solid `K.solid`. -/
theorem openCore_subset_solid (K : CellBox) : openCore K ⊆ K.solid := fun _y hy =>
  ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩

end

open MeasureTheory Set in
/-- For a cell box `K`, the function `p ↦ CellScalars.rHat K p` is measurable and bounded on the
rectangle of `K`. -/
theorem boundedOnRect_rHat {K : CellBox} (hK : IsCellBox K) :
    BoundedOnRect K (fun p => ((CellScalars.rHat K p : ℝ) : ℂ)) := by
  refine ⟨(Complex.measurable_ofReal.comp (measurable_fst.div
    ((lineWeight_cont K).measurable.comp measurable_fst))).aestronglyMeasurable, 1 + K.r₂, fun p hp => ?_⟩
  have hr : 0 ≤ p.1 := le_trans hK.r_order.1 hp.1.1
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold CellScalars.rHat CellBox.lineWeight
  split_ifs
  · rcases eq_or_lt_of_le hr with h | h
    · rw [← h]; simp; linarith [hK.r_order.2]
    · rw [div_self h.ne']; simp; linarith [hK.r_order.2]
  · rw [div_one, abs_of_nonneg hr]; linarith [hp.1.2]

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellAnalysis.BoundedOnRect

section

open MeasureTheory Set Real

/-- The product of two functions that are measurable and bounded on the rectangle of `K` is measurable
and bounded on it. -/
theorem mul {K : CellBox} {f g : ℝ × ℝ → ℂ} (hf : BoundedOnRect K f) (hg : BoundedOnRect K g) : BoundedOnRect K (fun p => f p * g p) := by
  obtain ⟨C1, h1⟩ := hf.2
  obtain ⟨C2, h2⟩ := hg.2
  refine ⟨hf.1.mul hg.1, C1 * C2, fun p hp => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h1 p hp) (h2 p hp) (norm_nonneg _) ((norm_nonneg _).trans (h1 p hp))

/-- A continuous function on `ℝ × ℝ` is measurable and bounded on the rectangle of `K`. -/
theorem of_continuous {K : CellBox} {f : ℝ × ℝ → ℂ} (hf : Continuous f) : BoundedOnRect K f :=
  ⟨hf.aestronglyMeasurable, (rect_compact K).exists_bound_of_continuousOn hf.continuousOn⟩

/-- The sum of two functions that are measurable and bounded on the rectangle of `K` is measurable and
bounded on it. -/
theorem add {K : CellBox} {f g : ℝ × ℝ → ℂ} (hf : BoundedOnRect K f) (hg : BoundedOnRect K g) : BoundedOnRect K (fun p => f p + g p) := by
  obtain ⟨C1, h1⟩ := hf.2
  obtain ⟨C2, h2⟩ := hg.2
  exact ⟨hf.1.add hg.1, C1 + C2, fun p hp => (norm_add_le _ _).trans (add_le_add (h1 p hp) (h2 p hp))⟩

/-- The negative of a function that is measurable and bounded on the rectangle of `K` is measurable
and bounded on it. -/
theorem neg {K : CellBox} {f : ℝ × ℝ → ℂ} (hf : BoundedOnRect K f) : BoundedOnRect K (fun p => -f p) := by
  obtain ⟨C1, h1⟩ := hf.2
  exact ⟨hf.1.neg, C1, fun p hp => by rw [norm_neg]; exact h1 p hp⟩

/-- A constant function is measurable and bounded on the rectangle of `K`. -/
theorem const {K : CellBox} (c : ℂ) : BoundedOnRect K (fun _ => c) := ⟨aestronglyMeasurable_const, ‖c‖, fun _ _ => le_rfl⟩

/-- The complex conjugate of a function that is measurable and bounded on the rectangle of `K` is
measurable and bounded on it. -/
theorem conj {K : CellBox} {f : ℝ × ℝ → ℂ} (hf : BoundedOnRect K f) : BoundedOnRect K (fun p => (starRingEnd ℂ) (f p)) := by
  obtain ⟨C1, h1⟩ := hf.2
  exact ⟨Complex.continuous_conj.comp_aestronglyMeasurable hf.1, C1, fun p hp => by
    rw [Complex.norm_conj]; exact h1 p hp⟩

/-- If all entries of `s p` and of `v p` are measurable and bounded on the rectangle of `K`, then so
is each of the twelve components of `pairVec (s p) (v p)`. -/
theorem pairVec {K : CellBox} {s : ℝ × ℝ → Fin 3 → Fin 3 → ℂ} {v : ℝ × ℝ → Fin 3 → ℂ}
    (hs : ∀ a b, BoundedOnRect K (fun p => s p a b)) (hv : ∀ a, BoundedOnRect K (fun p => v p a)) (j : Fin 12) :
    BoundedOnRect K (fun p => CellAnalysis.pairVec (s p) (v p) j) := by
  by_cases h : j.val < 9
  · simp only [CellAnalysis.pairVec, dite_eq_left h]; exact hs _ _
  · simp only [CellAnalysis.pairVec, dite_eq_right h]; exact hv _

end

end Breakdown.CellCert.CellAnalysis.BoundedOnRect

namespace Breakdown.CellCert.CellFormula

open MeasureTheory in
/-- Each basis function `basisVal B j l` of the cell bases `B`, the product of a radial and a height
polynomial, is continuous on `ℝ × ℝ`. -/
theorem continuous_basisVal (B : CellAnalysis.CellBases) (j l : ℕ) : Continuous (basisVal B j l) :=
  Complex.continuous_ofReal.comp
    (((CellAnalysis.radialPoly_continuous B j).comp continuous_fst).mul ((CellAnalysis.heightPoly_continuous B l).comp continuous_snd))

end Breakdown.CellCert.CellFormula

namespace Breakdown.CellCert.CellAnalysis

open MeasureTheory in
/-- For a cell box `K` and a measurable `g`, if `p ↦ p.1 * ‖g p‖²` is integrable on the rectangle of
`K`, then so is `p ↦ K.lineWeight p.1 * ‖g p‖²`. -/
theorem integrableOn_lineWeight_mul_sq (K : CellBox) (hK : IsCellBox K) {g : ℝ × ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict K.rect))
    (hgi : IntegrableOn (fun p => p.1 * ‖g p‖ ^ 2) K.rect) :
    IntegrableOn (fun p => K.lineWeight p.1 * ‖g p‖ ^ 2) K.rect := by
  have hiR := innerRadius_pos K hK
  refine integrableOn_rect_of_le K (((lineWeight_continuous K).comp continuous_fst).aestronglyMeasurable.mul (hg.norm.pow 2)) (hgi.const_mul K.innerRadius⁻¹)
    (fun p hp => ⟨mul_nonneg (wt_nonneg K hK _ hp) (sq_nonneg _), ?_⟩)
  have h1 : K.lineWeight p.1 ≤ K.innerRadius⁻¹ * p.1 := by
    rw [le_inv_mul_iff₀ hiR]
    unfold CellBox.innerRadius CellBox.lineWeight
    split_ifs
    · linarith
    · linarith [hp.1.1]
  calc K.lineWeight p.1 * ‖g p‖ ^ 2 ≤ (K.innerRadius⁻¹ * p.1) * ‖g p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = K.innerRadius⁻¹ * (p.1 * ‖g p‖ ^ 2) := by ring

open MeasureTheory Finset in
/-- At a point `y` of `openCore K` with `cylHeight y > 0`, the part of the solid `K.solid` with
`cylHeight ≥ 0` is a neighbourhood of `y`. -/
theorem solid_inter_upper_mem_nhds (K : CellBox) {y : Space} (hy : y ∈ openCore K) (hh : 0 < CellAnalysis.cylHeight y) :
    K.solid ∩ {z | 0 ≤ CellAnalysis.cylHeight z} ∈ nhds y := by
  have hH : Continuous CellAnalysis.cylHeight := by unfold CellAnalysis.cylHeight; fun_prop
  refine Filter.mem_of_superset (((isOpen_openCore K).inter (isOpen_lt continuous_const hH)).mem_nhds ⟨hy, hh⟩) ?_
  exact fun z hz => ⟨openCore_subset_solid K hz.1, show 0 ≤ CellAnalysis.cylHeight z from le_of_lt hz.2⟩

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellAnalysis.BoundedOnRect

open MeasureTheory Set Real in
/-- A finite sum of functions that are measurable and bounded on the rectangle of `K` is measurable
and bounded on it. -/
theorem sum {K : CellBox} {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℂ} (hf : ∀ i ∈ s, BoundedOnRect K (f i)) :
    BoundedOnRect K (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (K := K) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Breakdown.CellCert.CellAnalysis.BoundedOnRect

namespace Breakdown.CellCert.CellAnalysis

open MeasureTheory Finset in
/-- If the row `c.row a` is Lipschitz with constant `L` on the part of `K.solid` with `cylHeight ≥ 0`,
then at every point `y` of `openCore K` with `cylHeight y > 0` its derivative has norm at most `L`.
-/
theorem norm_fderiv_row_le_of_lipschitzOnWith {k N : ℕ} {c : FracCellData k N} {K : CellBox} {a : Fin N} {L : NNReal}
    (hL : LipschitzOnWith L (c.row a) (K.solid ∩ {y | 0 ≤ cylHeight y})) {y : Space}
    (hy : y ∈ openCore K) (hh : 0 < cylHeight y) : ‖fderiv ℝ (c.row a) y‖ ≤ L :=
  norm_fderiv_le_of_lipschitzOn ℝ (solid_inter_upper_mem_nhds K hy hh) hL

end Breakdown.CellCert.CellAnalysis
