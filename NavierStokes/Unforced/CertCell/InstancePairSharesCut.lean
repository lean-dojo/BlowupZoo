/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.InstancePairStatements
public import NavierStokes.Unforced.CertCell.ModeFlip
public import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# The pairing with a field supported over the cells, cut into one term for each cell

The half plane pairing formula is for a field over one set of the half plane, but the gradient of an
actuator is supported over all the rectangles of the mesh. The main result is
`Breakdown.CertCell.InstancePair.Internal.pairing_eq_sum`: if `HalfPlanePairing` holds, then for a
perturbation with gradient `G` and a pair input `B`,
`pairing G B = 4π ∑_K rectPair m L G B (rect K)`. The sets `rect K` are closed, in the closed
quarter plane, and meet pairwise in null sets. `NavierStokes.Unforced.CertCell.InstancePairShares`
uses it for the actuators and the pins.

## Motivation

The half plane pairing formula is for a field supported over one set of the half plane. A
field such as the gradient of an actuator is supported over the union of the rectangles of
the mesh, and the cell layer wants one term for each cell. The module cuts the field into
pieces, one for each rectangle, and adds the formulas. It serves the pair surrogate of the
cell layer (question `unforced`).

## The idea

Fold a point `y` to `cylFold y = (√(y₁² + y₂²), |y₃|)`. The sets `firstCover K`, the part of
the rectangle `K` that is in no earlier rectangle, are disjoint and cover the union. The cut
field `cutField K B` is `B` on the points that fold into `firstCover K` and zero elsewhere,
and the cut fields add up to `B`. Cutting with a set that is invariant under rotations
commutes with taking modes, and the cut keeps measurability, periodicity, square
integrability and the compatibility with the reflection. So each cut field satisfies the
hypotheses of the half plane pairing, with the set `firstCover K`. Two rectangles meet in a
null set, so `firstCover K` differs from the rectangle of `K` by a null set and the integral
is over the rectangle. Summing over `K` gives the formula.

## Main results

* **all** `Breakdown.CertCell.InstancePair.Internal.pairing_eq_sum`: assume
  `HalfPlanePairing`, a mode class of order `m`, a perturbation with gradient `G`, closed
  sets `rect K` in the closed quarter plane that meet pairwise in null sets, and a pair
  input `B`. Then `pairing G B = 4π ∑_K rectPair m L G B (rect K)`.
* **definition** `Breakdown.CertCell.InstancePair.Internal.PairInput`: the six conditions on
  `B`: measurable, of period one, square integrable over a period, compatible with
  `flipPoint` almost everywhere, with `modeGrad ξ B = 0` almost everywhere on `halfPlane`
  (the set `r > 0`, `z > 0`) for `ξ` off the harmonics of the labels `L`, and zero at the
  points that fold into no `rect K`.
* **definition** `Breakdown.CertCell.InstancePair.Internal.pairing`,
  `Breakdown.CertCell.InstancePair.Internal.rectPair`: the number
  `∫₀¹ ∫ matInner (G σ y) (B σ y) dy dσ`, and the sum over the labels of the real part of
  `∫_S r ∑_{a,b} gradAt m ι G a b · conj(gradAt m ι B a b)`.
* **definition** `Breakdown.CertCell.InstancePair.Internal.cylFold`,
  `Breakdown.CertCell.InstancePair.Internal.firstCover`,
  `Breakdown.CertCell.InstancePair.Internal.cutField`: the fold, the disjoint cover and the
  cut field described above.
* **general lemma** `Breakdown.CertCell.InstancePair.Internal.sum_cutField`: if `B` is zero at the
  points that fold into no `rect K`, then `∑_K cutField rect K B = B`.
* **general lemma** `Breakdown.CertCell.InstancePair.Internal.modeGrad_indicator`: for a set `T`
  that is invariant under rotations about the axis, the mode of `B` cut to `T` is the mode of `B` on
  `T` and zero outside.

There are 24 further lemmas: the fold under rotation and reflection, the cover, null sets
of the plane, and the integrability and additivity of the pairing.

## Relations

`Breakdown.CertCell.InstancePair.HalfPlanePairing` is defined in
`NavierStokes.Unforced.CertCell.InstancePairStatements`; the module also imports
`NavierStokes.Unforced.CertCell.ModeFlip`. `pairing_eq_sum`, `PairInput`, `rectPair` and
`pairing` are used in `NavierStokes.Unforced.CertCell.InstancePairShares`; `PairInput` and
`cylFold` in `NavierStokes.Unforced.CertCell.InstancePairSharesPin` and
`NavierStokes.Unforced.CertCell.InstancePairSurrogate`.

## What stays open

`HalfPlanePairing` is a hypothesis; `NavierStokes.Unforced.CertCell.InstancePairHalfPlane`
proves it.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal ComplexOrder
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace InstancePair

open Instance

namespace Internal

def cylFold (y : Space) : ℝ × ℝ := (Real.sqrt (y 0 ^ 2 + y 1 ^ 2), |y 2|)

def firstCover {n : ℕ} (rect : Fin n → Set (ℝ × ℝ)) (K : Fin n) : Set (ℝ × ℝ) :=
  rect K \ ⋃ (L : Fin n) (_ : L < K), rect L

def cutField {n : ℕ} (rect : Fin n → Set (ℝ × ℝ)) (K : Fin n) (B : ℝ → Space → (Space →L[ℝ] Space)) :
    ℝ → Space → (Space →L[ℝ] Space) :=
  fun σ y => (cylFold ⁻¹' firstCover rect K).indicator (B σ) y

def rectPair (m : ℕ) (L : Finset (ℤ × ℤ)) (G B : ℝ → Space → (Space →L[ℝ] Space)) (S : Set (ℝ × ℝ)) : ℝ :=
  ∑ ι ∈ L, (∫ p in S, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
    CellCalculus.gradAt m ι G a b p * starRingEnd ℂ (CellCalculus.gradAt m ι B a b p)).re

def pairing (G B : ℝ → Space → (Space →L[ℝ] Space)) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, matInner (G σ y) (B σ y)

/-- The six conditions on a pair input `B`, a field of linear maps on space-time, for the labels `L`
and the sets `rect K`. `B` is almost everywhere strongly measurable, of period one, square
integrable over a period and compatible with `flipPoint` almost everywhere. Further,
`modeGrad ξ B 0 (planePoint p) = 0` for almost every `p` in `halfPlane` (the set `r > 0`, `z > 0`)
when `ξ` is off the harmonics of the labels `L`, and `B` is zero at every point `y` with `cylFold y`
in no `rect K`. -/
structure PairInput (m : ℕ) (L : Finset (ℤ × ℤ)) {n : ℕ} (rect : Fin n → Set (ℝ × ℝ))
    (B : ℝ → Space → (Space →L[ℝ] Space)) : Prop where
  meas : AEStronglyMeasurable (fun z : ℝ × Space => B z.1 z.2) volume
  periodic : IsTimePeriodic B
  finite : periodLIntegral (fun σ y => matSq (B σ y)) < ⊤
  flip : ∀ᵐ z : ℝ × Space, ∀ u : Space, B z.1 (flipPoint z.2) u = flipPoint (B z.1 z.2 (flipPoint u))
  modes : ∀ ξ : ℤ × ℤ, (∀ ι ∈ L, labelHarmonic m ι ≠ ξ) →
    ∀ᵐ p : ℝ × ℝ, p ∈ halfPlane → modeGrad ξ B 0 (planePoint p) = 0
  support : ∀ σ y, B σ y ≠ 0 → ∃ K, cylFold y ∈ rect K

theorem continuous_cylFold : Continuous cylFold := by
  unfold cylFold
  fun_prop

theorem cylFold_axialRot (φ : ℝ) (y : Space) : cylFold (axialRot φ y) = cylFold y := by
  unfold cylFold
  rw [rot_coord0, rot_coord1, rot_coord2]
  congr 2
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination (y 0 ^ 2 + y 1 ^ 2) * h

theorem cylFold_flipPoint (y : Space) : cylFold (flipPoint y) = cylFold y := by
  obtain ⟨h0, h1, h2⟩ := flipPoint_coord y
  simp only [cylFold, h0, h1, h2, neg_sq, abs_neg]

theorem cylFold_planePoint {p : ℝ × ℝ} (hp : p ∈ halfPlane) : cylFold (planePoint p) = p := by
  have h0 : planePoint p 0 = p.1 := by simp [planePoint, CellCert.CellAnalysis.cylPoint]
  have h1 : planePoint p 1 = 0 := by simp [planePoint, CellCert.CellAnalysis.cylPoint]
  have h2 : planePoint p 2 = p.2 := by simp [planePoint, CellCert.CellAnalysis.cylPoint]
  have hp1 : 0 < p.1 := hp.1
  have hp2 : 0 < p.2 := hp.2
  simp only [cylFold, h0, h1, h2]
  ext
  · simp [Real.sqrt_sq hp1.le]
  · simp [abs_of_pos hp2]

theorem measurableSet_firstCover {n : ℕ} {rect : Fin n → Set (ℝ × ℝ)} (hc : ∀ K, IsClosed (rect K)) (K : Fin n) :
    MeasurableSet (firstCover rect K) :=
  (hc K).measurableSet.diff (MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun _ => (hc L).measurableSet)

theorem firstCover_subset {n : ℕ} (rect : Fin n → Set (ℝ × ℝ)) (K : Fin n) : firstCover rect K ⊆ rect K :=
  Set.sdiff_subset

theorem firstCover_disjoint {n : ℕ} (rect : Fin n → Set (ℝ × ℝ)) {K K' : Fin n} (h : K ≠ K') {x : ℝ × ℝ}
    (hx : x ∈ firstCover rect K) (hx' : x ∈ firstCover rect K') : False := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact hx'.2 (Set.mem_iUnion₂.2 ⟨K, hlt, hx.1⟩)
  · exact hx.2 (Set.mem_iUnion₂.2 ⟨K', hlt, hx'.1⟩)

theorem exists_firstCover {n : ℕ} (rect : Fin n → Set (ℝ × ℝ)) {K : Fin n} {x : ℝ × ℝ} (hx : x ∈ rect K) :
    ∃ K', x ∈ firstCover rect K' := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun L => x ∈ rect L
  have hs : s.Nonempty := ⟨K, by simp [s, hx]⟩
  refine ⟨s.min' hs, ?_, ?_⟩
  · exact (Finset.mem_filter.1 (s.min'_mem hs)).2
  · intro h
    obtain ⟨L, hL, hxL⟩ := Set.mem_iUnion₂.1 h
    exact absurd (s.min'_le L (by simp [s, hxL])) (not_le.2 hL)

/-- If `B` is zero at every point `y` with `cylFold y` in no `rect K`, then
`∑ K, cutField rect K B σ y = B σ y`. -/
theorem sum_cutField {n : ℕ} (rect : Fin n → Set (ℝ × ℝ)) (B : ℝ → Space → (Space →L[ℝ] Space))
    (hB : ∀ σ y, B σ y ≠ 0 → ∃ K, cylFold y ∈ rect K) (σ : ℝ) (y : Space) :
    ∑ K, cutField rect K B σ y = B σ y := by
  by_cases h0 : B σ y = 0
  · rw [h0]
    refine Finset.sum_eq_zero fun K _ => ?_
    simp only [cutField]
    by_cases hy : y ∈ cylFold ⁻¹' firstCover rect K
    · rw [Set.indicator_of_mem hy, h0]
    · exact Set.indicator_of_notMem hy _
  · obtain ⟨K, hK⟩ := hB σ y h0
    obtain ⟨K', hK'⟩ := exists_firstCover rect hK
    rw [Finset.sum_eq_single K']
    · simp only [cutField]
      exact Set.indicator_of_mem (show y ∈ cylFold ⁻¹' firstCover rect K' from hK') _
    · intro L _ hL
      simp only [cutField]
      exact Set.indicator_of_notMem (show y ∉ cylFold ⁻¹' firstCover rect L from
        fun hy => firstCover_disjoint rect hL hy hK') _
    · intro h
      exact absurd (Finset.mem_univ K') h

open Classical in
/-- For a set `T` that is invariant under rotations about the axis, the mode of `B` cut to `T` is
the mode of `B` on `T` and zero outside. -/
theorem modeGrad_indicator (T : Set Space) (hT : ∀ φ y, axialRot φ y ∈ T ↔ y ∈ T)
    (B : ℝ → Space → (Space →L[ℝ] Space)) (ξ : ℤ × ℤ) (σ : ℝ) (y : Space) :
    modeGrad ξ (fun σ y => T.indicator (B σ) y) σ y = if y ∈ T then modeGrad ξ B σ y else 0 := by
  split_ifs with hy
  · unfold modeGrad
    congr 1
    funext τ φ ij
    beta_reduce
    rw [Set.indicator_of_mem ((hT φ y).2 hy)]
  · funext ij
    simp only [modeGrad, modeAverage, Pi.zero_apply]
    have h : ∀ τ φ, T.indicator (B (σ + τ)) (axialRot φ y) = 0 := fun τ φ =>
      Set.indicator_of_notMem (fun h => hy ((hT φ y).1 h)) _
    simp [h, axialRot_zero_vec]

theorem matSq_zero' : matSq (0 : Space →L[ℝ] Space) = 0 := by
  simp [matSq]

theorem matInner_sum {ι : Type*} (s : Finset ι) (A : Space →L[ℝ] Space) (C : ι → Space →L[ℝ] Space) :
    matInner A (∑ i ∈ s, C i) = ∑ i ∈ s, matInner A (C i) := by
  unfold matInner
  simp only [_root_.sum_apply, inner_sum]
  exact Finset.sum_comm

theorem abs_matInner_le (A C : Space →L[ℝ] Space) : |matInner A C| ≤ matSq A + matSq C := by
  unfold matInner matSq
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := abs_real_inner_le_norm (A (unitVector i)) (C (unitVector i))
  nlinarith [norm_nonneg (A (unitVector i)), norm_nonneg (C (unitVector i)),
    sq_nonneg (‖A (unitVector i)‖ - ‖C (unitVector i)‖)]

theorem integrable_matInner {G C : ℝ → Space → (Space →L[ℝ] Space)}
    (hG : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume)
    (hG2 : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤)
    (hC : AEStronglyMeasurable (fun z : ℝ × Space => C z.1 z.2) volume)
    (hC2 : periodLIntegral (fun σ y => matSq (C σ y)) < ⊤) :
    Integrable (fun z : ℝ × Space => matInner (G z.1 z.2) (C z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
  have hGa : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (matSq (G z.1 z.2)))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
    rw [restrict_eq]
    exact (ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_entrySq.comp_aestronglyMeasurable hG).aemeasurable).restrict
  refine ⟨?_, ?_⟩
  · rw [restrict_eq]
    exact (continuous_matInner.comp_aestronglyMeasurable (hG.prodMk hC)).restrict
  · unfold HasFiniteIntegral
    calc ∫⁻ z, ‖matInner (G z.1 z.2) (C z.1 z.2)‖ₑ ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)
        ≤ ∫⁻ z, (ENNReal.ofReal (matSq (G z.1 z.2)) + ENNReal.ofReal (matSq (C z.1 z.2)))
            ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
          refine lintegral_mono fun z => ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (matSq_nonneg _) (matSq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_matInner_le _ _)
      _ = ∫⁻ z, ENNReal.ofReal (matSq (G z.1 z.2)) ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)
          + ∫⁻ z, ENNReal.ofReal (matSq (C z.1 z.2)) ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) :=
          lintegral_add_left' hGa _
      _ ≤ periodLIntegral (fun σ y => matSq (G σ y)) + periodLIntegral (fun σ y => matSq (C σ y)) :=
          add_le_add (lintegral_prod_le _) (lintegral_prod_le _)
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hG2, hC2⟩

theorem pairing_sum {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hG : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume)
    (hG2 : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤) {n : ℕ}
    (C : Fin n → ℝ → Space → (Space →L[ℝ] Space))
    (hC : ∀ K, AEStronglyMeasurable (fun z : ℝ × Space => C K z.1 z.2) volume)
    (hC2 : ∀ K, periodLIntegral (fun σ y => matSq (C K σ y)) < ⊤) :
    pairing G (fun σ y => ∑ K, C K σ y) = ∑ K, pairing G (C K) := by
  have hI := fun K => integrable_matInner hG hG2 (hC K) (hC2 K)
  unfold pairing
  have h1 : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫ y, matInner (G σ y) (∑ K, C K σ y) = ∑ K, ∫ y, matInner (G σ y) (C K σ y) := by
    have hae : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ∀ K, Integrable (fun y => matInner (G σ y) (C K σ y)) volume :=
      ae_all_iff.2 fun K => (hI K).prod_right_ae
    filter_upwards [hae] with σ hσ
    simp_rw [matInner_sum]
    exact integral_finsetSum _ fun K _ => hσ K
  rw [integral_congr_ae h1]
  exact integral_finsetSum _ fun K _ => (hI K).integral_prod_left

theorem firstCover_ae {n : ℕ} {rect : Fin n → Set (ℝ × ℝ)} (hq : ∀ K, rect K ⊆ Set.Ici 0 ×ˢ Set.Ici 0)
    (hapart : ∀ K K', K ≠ K' → volume (rect K ∩ rect K') = 0) (K : Fin n) :
    (rect K ∩ halfPlane ∩ firstCover rect K : Set (ℝ × ℝ)) =ᵐ[volume] rect K := by
  let N : Set (ℝ × ℝ) := {p | p.1 = 0} ∪ {p | p.2 = 0} ∪ ⋃ (L : Fin n) (_ : L ≠ K), rect K ∩ rect L
  have hN : volume N = 0 :=
    measure_union_null (measure_union_null volume_setOf_fst_eq_zero volume_setOf_snd_eq_zero)
      (measure_iUnion_null fun L => measure_iUnion_null fun h => hapart K L (Ne.symm h))
  refine Filter.eventuallyEqSet_iff.2 ((measure_eq_zero_iff_ae_notMem.1 hN).mono fun p hpN => ?_)
  refine ⟨fun h => h.1.1, fun h => ⟨⟨h, ?_⟩, h, ?_⟩⟩
  · have h0 := hq K h
    have h1 : p.1 ≠ 0 := fun e => hpN (Or.inl (Or.inl e))
    have h2 : p.2 ≠ 0 := fun e => hpN (Or.inl (Or.inr e))
    exact ⟨lt_of_le_of_ne h0.1 (Ne.symm h1), lt_of_le_of_ne h0.2 (Ne.symm h2)⟩
  · intro hU
    obtain ⟨L, hL, hpL⟩ := Set.mem_iUnion₂.1 hU
    exact hpN (Or.inr (Set.mem_iUnion₂.2 ⟨L, ne_of_lt hL, h, hpL⟩))

/-- The pairing with a pair input is `4π` times the sum over the cells of the mode integrals. If
`HalfPlanePairing` holds, then for a mode class of order `m`, a perturbation with gradient `G`,
closed sets `rect K` in the closed quarter plane that meet pairwise in null sets, and a pair input
`B`, `pairing G B = 4π ∑_K rectPair m L G B (rect K)`. The proof cuts `B` into the fields
`cutField rect K B` on the disjoint sets `firstCover rect K` (`sum_cutField`), applies
`HalfPlanePairing` to each cut field, and replaces `firstCover rect K` by `rect K` up to a null set
(`firstCover_ae`). -/
theorem pairing_eq_sum (hhalf : HalfPlanePairing) {m : ℕ} {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hclass : Bridge.IsModeClass Γ m) (hp : IsPerturbation Γ P v G H g)
    {n : ℕ} {rect : Fin n → Set (ℝ × ℝ)} (hq : ∀ K, rect K ⊆ Set.Ici 0 ×ˢ Set.Ici 0)
    (hc : ∀ K, IsClosed (rect K)) (hapart : ∀ K K', K ≠ K' → volume (rect K ∩ rect K') = 0)
    {L : Finset (ℤ × ℤ)} {B : ℝ → Space → (Space →L[ℝ] Space)} (hB : PairInput m L rect B) :
    pairing G B = 4 * Real.pi * ∑ K, rectPair m L G B (rect K) := by
  classical
  have hbT : ∀ K, MeasurableSet (cylFold ⁻¹' firstCover rect K) := fun K =>
    continuous_cylFold.measurable (measurableSet_firstCover hc K)
  have hTrot : ∀ K φ y, axialRot φ y ∈ cylFold ⁻¹' firstCover rect K ↔ y ∈ cylFold ⁻¹' firstCover rect K := by
    intro K φ y
    simp only [Set.mem_preimage, cylFold_axialRot]
  have hCm : ∀ K, AEStronglyMeasurable (fun z : ℝ × Space => cutField rect K B z.1 z.2) volume := by
    intro K
    have e : (fun z : ℝ × Space => cutField rect K B z.1 z.2)
        = (Set.univ ×ˢ (cylFold ⁻¹' firstCover rect K)).indicator (fun z : ℝ × Space => B z.1 z.2) := by
      funext z
      simp only [cutField, Set.indicator_apply, Set.mem_prod, Set.mem_univ, true_and]
    rw [e]
    exact hB.meas.indicator (MeasurableSet.univ.prod (hbT K))
  have hC2 : ∀ K, periodLIntegral (fun σ y => matSq (cutField rect K B σ y)) < ⊤ := by
    intro K
    refine lt_of_le_of_lt ?_ hB.finite
    unfold periodLIntegral
    refine lintegral_mono fun σ => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    simp only [cutField]
    by_cases hy : y ∈ cylFold ⁻¹' firstCover rect K
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, matSq_zero']
      exact matSq_nonneg _
  have hdec : pairing G B = ∑ K, pairing G (cutField rect K B) := by
    have e : B = fun σ y => ∑ K, cutField rect K B σ y := by
      funext σ y
      exact (sum_cutField rect B hB.support σ y).symm
    conv_lhs => rw [e]
    exact pairing_sum hp.measurable_gradient hp.gradient_finite _ hCm hC2
  rw [hdec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hper : IsTimePeriodic (cutField rect K B) := by
    intro σ y
    have e : B (σ + 1) = B σ := funext (hB.periodic σ)
    simp only [cutField, e]
  have hflip : ∀ᵐ z : ℝ × Space, ∀ u : Space,
      cutField rect K B z.1 (flipPoint z.2) u = flipPoint (cutField rect K B z.1 z.2 (flipPoint u)) := by
    filter_upwards [hB.flip] with z hz u
    simp only [cutField]
    by_cases hy : z.2 ∈ cylFold ⁻¹' firstCover rect K
    · have hy' : flipPoint z.2 ∈ cylFold ⁻¹' firstCover rect K := by
        simpa only [Set.mem_preimage, cylFold_flipPoint] using hy
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy, hz u]
    · have hy' : flipPoint z.2 ∉ cylFold ⁻¹' firstCover rect K := by
        simpa only [Set.mem_preimage, cylFold_flipPoint] using hy
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
      simp [flipPoint_zero]
  have hmg : ∀ ξ p, p ∈ halfPlane → modeGrad ξ (cutField rect K B) 0 (planePoint p)
      = if p ∈ firstCover rect K then modeGrad ξ B 0 (planePoint p) else 0 := by
    intro ξ p hp'
    rw [show cutField rect K B = fun σ y => (cylFold ⁻¹' firstCover rect K).indicator (B σ) y from rfl,
      modeGrad_indicator _ (hTrot K)]
    simp only [Set.mem_preimage, cylFold_planePoint hp']
  have hmodes : ∀ ξ : ℤ × ℤ, (∀ ι ∈ L, labelHarmonic m ι ≠ ξ) →
      ∀ᵐ p : ℝ × ℝ, p ∈ halfPlane → modeGrad ξ (cutField rect K B) 0 (planePoint p) = 0 := by
    intro ξ hξ
    filter_upwards [hB.modes ξ hξ] with p hpm hp'
    rw [hmg ξ p hp', hpm hp']
    split_ifs <;> rfl
  have hsupp : ∀ σ y, cutField rect K B σ y ≠ 0 → cylFold y ∈ rect K := by
    intro σ y h
    by_cases hy : y ∈ cylFold ⁻¹' firstCover rect K
    · exact firstCover_subset rect K hy
    · exact absurd (Set.indicator_of_notMem hy _) h
  have hh := hhalf m Γ P L v G H g (cutField rect K B) (rect K) hclass hp (hCm K) hper (hC2 K) hflip hmodes
    hsupp
  unfold pairing
  rw [hh]
  congr 1
  unfold rectPair
  refine Finset.sum_congr rfl fun ι _ => ?_
  congr 1
  have hgr : ∀ p ∈ halfPlane, ∀ a b, CellCalculus.gradAt m ι (cutField rect K B) a b p
      = if p ∈ firstCover rect K then CellCalculus.gradAt m ι B a b p else 0 := by
    intro p hp' a b
    simp only [CellCalculus.gradAt, labelGrad, hmg _ p hp']
    split_ifs <;> rfl
  calc (∫ p in rect K ∩ halfPlane, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
          CellCalculus.gradAt m ι G a b p * starRingEnd ℂ (CellCalculus.gradAt m ι (cutField rect K B) a b p))
      = ∫ p in rect K ∩ halfPlane, (firstCover rect K).indicator (fun p => (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
          CellCalculus.gradAt m ι G a b p * starRingEnd ℂ (CellCalculus.gradAt m ι B a b p)) p := by
        refine setIntegral_congr_fun ((hc K).measurableSet.inter measurableSet_halfPlane) fun p hp' => ?_
        by_cases h : p ∈ firstCover rect K
        · rw [Set.indicator_of_mem h]
          simp only [hgr p hp'.2, h, ite_true]
        · rw [Set.indicator_of_notMem h]
          simp only [hgr p hp'.2, h, ite_false, map_zero, mul_zero, Finset.sum_const_zero]
    _ = ∫ p in rect K ∩ halfPlane ∩ firstCover rect K, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
          CellCalculus.gradAt m ι G a b p * starRingEnd ℂ (CellCalculus.gradAt m ι B a b p) :=
        setIntegral_indicator (measurableSet_firstCover hc K)
    _ = ∫ p in rect K, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
          CellCalculus.gradAt m ι G a b p * starRingEnd ℂ (CellCalculus.gradAt m ι B a b p) :=
        setIntegral_congr_set (firstCover_ae hq hapart K)

end Internal

end InstancePair

end CertCell

end Breakdown
