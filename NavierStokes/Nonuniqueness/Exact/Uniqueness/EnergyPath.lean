/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import NavierStokes.Nonuniqueness.LerayHopfFamily
public import PDE.Analysis.Lp.Functions
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BochnerIntegral
public import PDE.Fluid.NavierStokes.Stationary.StrainPairing
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.WeakGradientField

/-!
# A Leray–Hopf solution as a path in `H¹(ℝ³)³`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3: Definition 1 (p. 2).

## Motivation

Definition 1 gives a Leray–Hopf solution as a function `u(t, x)` with a weak gradient, in
`L^∞_loc([0, T); L²_σ)` and `L²_loc([0, T); H¹_σ)`. The uniqueness theorem of Prodi and Serrin
is proved for paths `t ↦ u(t)` in `H¹(ℝ³)³`. Is the function of Definition 1 such a path?

## The idea

For almost every time the slice `u(t, ·)` is square integrable, has the square integrable weak
gradient `G(t, ·)` and is divergence free, so it is the representative of a divergence-free
element of `H¹(ℝ³)³` (`exists_solenoidal_H1_of_weakGradient`). The path `energyPath u G`
picks this element, and `0` at the other times. Its components are measurable because their
`L²` classes are the sections of a jointly measurable function, and `H¹` is embedded in `L²`
measurably. The mass and the gradient norm of the path are the integrals that Definition 1
writes.

## Main results

* `IsEnergySlice`, `energyPath`: the definitions.
* `IsLerayHopf.ae_exists_isEnergySlice` (**all** Leray–Hopf solutions in the sense of
  `IsLerayHopf`, all `T' < T`): almost every slice on `(0, T')` is in `H¹(ℝ³)³`.
* `IsLerayHopf.aestronglyMeasurable_energyPath` (**all**): the path is measurable.
* `IsEnergySlice.ofReal_norm_massCLM_sq`, `IsEnergySlice.ofReal_norm_gradientCLM_sq`
  (**all** slices): `‖u(t)‖₂² = ∫ |u|²` and `‖∇u(t)‖₂² = ∫ Σⱼ |G(·, j)|²`.

## Relations

Uses the staged `exists_solenoidal_H1_of_weakGradient`, PDEAtlas's
`exists_Lp_Lp_of_lintegral_ne_top` (sections of a jointly measurable function) and
`aestronglyMeasurable_of_wkpBaseCoordinateCLM`, and Mathlib's
`AEStronglyMeasurable.prodMk_left` (slices of a measurable function). `restrict_Ioo_prod_univ`
is level 8's `Statement.volume_restrict_Ioo_prod` for every `T` (the relation is checked in
`scripts/SerrinRelations.lean`). Used by `isWeakSolution_energyPath` and
`prodiSerrinUniqueness`.

## What stays open

The path is defined by a choice at each time; no continuity in time is proved here.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter NavierStokes.Stationary SobolevSpace
  SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "E" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

set_option linter.missingDocs true

/-- `w` is the element of `H¹(ℝ³)³` of the field `f` with weak gradient `g`, and it is
divergence free: its representative is `f` almost everywhere, the representative of `∂ⱼ wᵢ`
is almost everywhere the `i`-th component of `g(·, j)`, and its weak divergence vanishes. -/
def IsEnergySlice (f : ℝ³ → ℝ³) (g : ℝ³ → Fin 3 → ℝ³) (w : E) : Prop :=
  divergenceCLM w = 0 ∧ representative w =ᵐ[volume] f ∧
    ∀ i j, (fun x ↦ gradientRepresentative w x i j) =ᵐ[volume] fun x ↦ g x j i

/-- **The path of a velocity field in `H¹(ℝ³)³`**: at a time `t` where the slice `u(t, ·)`
with gradient `G(t, ·)` is a divergence-free element of `H¹`, that element; at the other
times `0`. -/
def energyPath (u : ℝ → ℝ³ → ℝ³) (G : ℝ → ℝ³ → Fin 3 → ℝ³) (t : ℝ) : E :=
  open scoped Classical in
  if h : ∃ w : E, IsEnergySlice (u t) (G t) w then h.choose else 0

variable {T T' : ℝ} {u₀ : ℝ³ → ℝ³} {u : ℝ → ℝ³ → ℝ³} {G : ℝ → ℝ³ → Fin 3 → ℝ³}

/-- At a time `t` where the slice `u(t, ·)` with gradient `G(t, ·)` is a divergence-free
element of `H¹(ℝ³)³`, the path `energyPath u G` takes such an element. -/
theorem isEnergySlice_energyPath {t : ℝ} (h : ∃ w : E, IsEnergySlice (u t) (G t) w) :
    IsEnergySlice (u t) (G t) (energyPath u G t) := by
  unfold energyPath
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

/-- The slab `(0, T) × ℝ³` carries the product of the restricted Lebesgue measure in time and
the Lebesgue measure in space. Level 8's `Statement.volume_restrict_Ioo_prod` is the case
`T = 1`. -/
theorem restrict_Ioo_prod_univ (T : ℝ) :
    (volume : Measure (ℝ × ℝ³)).restrict (Ioo 0 T ×ˢ univ) =
      (volume.restrict (Ioo 0 T)).prod volume := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The velocity of a Leray–Hopf solution is measurable on `(0, T') × ℝ³` for the product
measure, for `T' ≤ T`. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.aestronglyMeasurable_prod
    (h : IsLerayHopf T u₀ u G) (hT' : T' ≤ T) :
    AEStronglyMeasurable (uncurry u) ((volume.restrict (Ioo 0 T')).prod volume) := by
  rw [← restrict_Ioo_prod_univ]
  exact h.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono (prod_mono (Ioo_subset_Ioo_right hT') subset_rfl) le_rfl)

/-- The gradient of a Leray–Hopf solution is measurable on `(0, T') × ℝ³` for the product
measure, for `T' ≤ T`. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.aestronglyMeasurable_gradient_prod
    (h : IsLerayHopf T u₀ u G) (hT' : T' ≤ T) :
    AEStronglyMeasurable (uncurry G) ((volume.restrict (Ioo 0 T')).prod volume) := by
  rw [← restrict_Ioo_prod_univ]
  exact h.aestronglyMeasurable_gradient.mono_measure
    (Measure.restrict_mono (prod_mono (Ioo_subset_Ioo_right hT') subset_rfl) le_rfl)

/-- The energy inequality without its dissipation: `∫ |u(t)|² ≤ ∫ |u₀|²` at every
`t ∈ [0, T)`. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.lintegral_sq_le
    (h : IsLerayHopf T u₀ u G) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∫⁻ x, ‖u t x‖ₑ ^ 2 ≤ ∫⁻ x, ‖u₀ x‖ₑ ^ 2 := by
  have hE := (le_add_right le_rfl).trans (h.energyInequality t ht)
  rwa [ENNReal.mul_le_mul_iff_right (by simp) (by simp)] at hE

/-- The datum has finite energy. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.lintegral_datum_lt_top
    (h : IsLerayHopf T u₀ u G) : ∫⁻ x, ‖u₀ x‖ₑ ^ 2 < ⊤ := by
  rw [← PDE.Analysis.sq_eLpNorm_two _ _ h.memLp_datum.aestronglyMeasurable]
  exact ENNReal.pow_lt_top h.memLp_datum.eLpNorm_lt_top

/-- Almost every slice of the velocity on `(0, T')` is square integrable. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.ae_memLp_two
    (h : IsLerayHopf T u₀ u G) (hT' : T' ∈ Ioo 0 T) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T'), MemLp (u t) 2 volume := by
  filter_upwards [(h.aestronglyMeasurable_prod hT'.2.le).prodMk_left,
    ae_restrict_mem measurableSet_Ioo] with t htm ht
  have htm' : AEStronglyMeasurable (u t) volume := htm
  have hfin := (h.lintegral_sq_le ⟨ht.1.le, ht.2.trans hT'.2⟩).trans_lt h.lintegral_datum_lt_top
  rw [← PDE.Analysis.sq_eLpNorm_two (u t) volume htm'] at hfin
  change eLpNorm (u t) 2 volume < ⊤
  by_contra hne
  rw [not_lt, top_le_iff] at hne
  rw [hne] at hfin
  simp at hfin

/-- Almost every slice of the gradient on `(0, T')` is square integrable, in each
direction. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.ae_memLp_gradient
    (h : IsLerayHopf T u₀ u G) (hT' : T' ∈ Ioo 0 T) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T'), ∀ j, MemLp (fun x ↦ G t x j) 2 volume := by
  have hGm := h.aestronglyMeasurable_gradient_prod hT'.2.le
  have hj : ∀ j : Fin 3, AEStronglyMeasurable (fun z : ℝ × ℝ³ ↦ uncurry G z j)
      ((volume.restrict (Ioo 0 T')).prod volume) := fun j ↦
    (continuous_apply j).comp_aestronglyMeasurable hGm
  have hsum : AEMeasurable (fun z : ℝ × ℝ³ ↦ ∑ j, ‖uncurry G z j‖ₑ ^ 2)
      ((volume.restrict (Ioo 0 T')).prod volume) :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hj j).eNorm.pow_const 2
  have hfin := ae_lt_top' hsum.lintegral_prod_right' (h.lintegral_gradient_lt_top T' hT').ne
  have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 T'), ∀ j,
      AEStronglyMeasurable (fun x ↦ G t x j) volume :=
    ae_all_iff.mpr fun j ↦ (hj j).prodMk_left
  filter_upwards [hfin, hall] with t ht htm j
  have hle : ∫⁻ x, ‖G t x j‖ₑ ^ 2 ≤ ∫⁻ x, ∑ j, ‖G t x j‖ₑ ^ 2 :=
    lintegral_mono fun x ↦ Finset.single_le_sum (f := fun j ↦ ‖G t x j‖ₑ ^ 2)
      (fun _ _ ↦ zero_le) (Finset.mem_univ j)
  have hlt := hle.trans_lt ht
  rw [← PDE.Analysis.sq_eLpNorm_two _ _ (htm j)] at hlt
  change eLpNorm (fun x ↦ G t x j) 2 volume < ⊤
  by_contra hne
  rw [not_lt, top_le_iff] at hne
  rw [hne] at hlt
  simp at hlt

/-- **Almost every slice of a Leray–Hopf solution is in `H¹(ℝ³)³`.** For `T' < T` and almost
every `t ∈ (0, T')` there is a divergence-free element of `H¹(ℝ³)³` whose representative is
`u(t, ·)` and whose gradient is `G(t, ·)`. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.ae_exists_isEnergySlice
    (h : IsLerayHopf T u₀ u G) (hT' : T' ∈ Ioo 0 T) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T'), ∃ w : E, IsEnergySlice (u t) (G t) w := by
  have hsub : Ioo (0 : ℝ) T' ⊆ Ioo 0 T := Ioo_subset_Ioo_right hT'.2.le
  filter_upwards [h.ae_memLp_two hT', h.ae_memLp_gradient hT',
    ae_restrict_of_ae_restrict_of_subset hsub h.weakGradient,
    ae_restrict_of_ae_restrict_of_subset hsub h.divergenceFree] with t h1 h2 h3 h4
  exact exists_solenoidal_H1_of_weakGradient h1 h2 h3 h4

/-- At almost every time of `(0, T')` the path is the slice of the solution. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.ae_isEnergySlice
    (h : IsLerayHopf T u₀ u G) (hT' : T' ∈ Ioo 0 T) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T'), IsEnergySlice (u t) (G t) (energyPath u G t) :=
  (h.ae_exists_isEnergySlice hT').mono fun _ ht ↦ isEnergySlice_energyPath ht

/-- **The path of a Leray–Hopf solution in `H¹(ℝ³)³` is measurable** on `(0, T')`, for
`T' < T`. Each component has, in `L²`, the sections of the jointly measurable velocity, and
`H¹` embeds measurably in `L²`. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.aestronglyMeasurable_energyPath
    (h : IsLerayHopf T u₀ u G) (hT' : T' ∈ Ioo 0 T) :
    AEStronglyMeasurable (energyPath u G) (volume.restrict (Ioo 0 T')) := by
  have hν : domainMeasure 3 univ = (volume : Measure (ℝ^3)) := Measure.restrict_univ
  have hae : ae (domainMeasure 3 univ) = ae (volume : Measure (ℝ^3)) := by rw [hν]
  have hcomp : ∀ i : Fin 3, AEStronglyMeasurable (fun t ↦ (energyPath u G t).ofLp i)
      (volume.restrict (Ioo 0 T')) := fun i ↦ by
    -- the `L²` classes of the sections of the `i`-th component
    have hg : AEStronglyMeasurable (fun z : ℝ × ℝ^3 ↦ uncurry u z i)
        ((volume.restrict (Ioo 0 T')).prod (domainMeasure 3 univ)) := by
      rw [hν]
      exact (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
        (h.aestronglyMeasurable_prod hT'.2.le)
    have hfin : ∫⁻ t in Ioo 0 T', ∫⁻ x, ‖uncurry u (t, x) i‖ₑ ^ 2 ∂domainMeasure 3 univ ≠ ⊤ := by
      rw [hν]
      refine ((setLIntegral_mono' (g := fun _ ↦ ∫⁻ x, ‖u₀ x‖ₑ ^ 2) measurableSet_Ioo
        fun t ht ↦ ?_).trans_lt ?_).ne
      · refine (lintegral_mono fun x ↦ ?_).trans
          (h.lintegral_sq_le ⟨ht.1.le, ht.2.trans hT'.2⟩)
        refine ENNReal.pow_le_pow_left ?_
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (u t x) i)
      · rw [setLIntegral_const]
        exact ENNReal.mul_lt_top h.lintegral_datum_lt_top (by simp)
    obtain ⟨c, hc, -⟩ := PDE.Analysis.exists_Lp_Lp_of_lintegral_ne_top hg hfin
    refine aestronglyMeasurable_of_wkpBaseCoordinateCLM _ isOpen_univ _
      ((Lp.aestronglyMeasurable c).congr ?_)
    filter_upwards [hc, h.ae_isEnergySlice hT'] with t htc hts
    apply Lp.ext
    rw [Filter.EventuallyEq, hae] at htc ⊢
    filter_upwards [htc, hts.2.1] with x h1 h2
    rw [h1]
    exact (congrFun (congrArg (fun y : ℝ^3 ↦ y.ofLp) h2) i).symm
  exact memLp_zero_iff_aestronglyMeasurable.mp
    (memLp_piLp_iff.mpr fun i ↦ memLp_zero_iff_aestronglyMeasurable.mpr (hcomp i))

/-- The mass of a slice: `‖w‖₂² = ∫ |f|²`. -/
theorem IsEnergySlice.ofReal_norm_massCLM_sq {f : ℝ³ → ℝ³} {g : ℝ³ → Fin 3 → ℝ³} {w : E}
    (hw : IsEnergySlice f g w) : ENNReal.ofReal (‖massCLM w‖ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hint : Integrable (fun x ↦ ‖representative w x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (memLp_representative w).aestronglyMeasurable).mp
      (memLp_representative w)
  rw [← integral_norm_representative_sq, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ sq_nonneg _)]
  refine lintegral_congr_ae (hw.2.1.mono fun x hx ↦ ?_)
  change ENNReal.ofReal (‖representative w x‖ ^ 2) = ‖f x‖ₑ ^ 2
  rw [hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The gradient of a slice: `‖∇w‖₂² = ∫ Σⱼ |g(·, j)|²`. -/
theorem IsEnergySlice.ofReal_norm_gradientCLM_sq {f : ℝ³ → ℝ³} {g : ℝ³ → Fin 3 → ℝ³} {w : E}
    (hw : IsEnergySlice f g w) :
    ENNReal.ofReal (‖gradientCLM w‖ ^ 2) = ∫⁻ x, ∑ j, ‖g x j‖ₑ ^ 2 := by
  have hint : Integrable (fun x ↦ ∑ i, ∑ j, gradientRepresentative w x i j ^ 2) volume :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (memLp_gradientRepresentative w i j).integrable_sq
  rw [← integral_sum_gradientRepresentative_sq, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
  have hall : ∀ᵐ x ∂volume, ∀ i j, gradientRepresentative w x i j = g x j i :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hw.2.2 i j
  refine lintegral_congr_ae (hall.mono fun x hx ↦ ?_)
  have hsum : ∑ i, ∑ j, gradientRepresentative w x i j ^ 2 = ∑ j, ‖g x j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i j, Real.norm_eq_abs, sq_abs]
  change ENNReal.ofReal (∑ i, ∑ j, gradientRepresentative w x i j ^ 2) = ∑ j, ‖g x j‖ₑ ^ 2
  rw [hsum, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end NavierStokes.Nonuniqueness.Exact
