/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Uniqueness.WeakForm
public import PDE.Analysis.MeasureTheory.Lp.MixedSections
public import PDE.Analysis.MeasureTheory.StronglyMeasurable.Product
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Measure.Restriction.Interval

/-!
# The uniqueness theorem of Prodi and Serrin, and the last sentence of Theorem 1

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3: Theorem 1 (p. 1), last
sentence, and the condition (1.3) (p. 2), for which the paper cites Prodi [45] and Serrin [46].

> They just miss the Prodi–Serrin condition that guarantees a unique solution, see (1.3).

## Motivation

The paper uses a classical theorem and does not prove it: a Leray–Hopf solution `u` in
`Lˢ_loc([0, T); L^q(ℝ³))` with `3 < q < ∞`, `2 < s < ∞` and `3/q + 2/s ≤ 1` is the only
Leray–Hopf solution with its datum. Level 8 keeps this as the hypothesis
`ProdiSerrinUniqueness` of `LerayHopfFamily.not_isProdiSerrin`. Is it a theorem for the Definition 1
that Lean uses?

## The idea

Yes. Fix `T' < T`. Both solutions are paths in `H¹(ℝ³)³` on `(0, T')`, weak solutions of the
abstract equation with the energy inequality (`isWeakSolution_energyPath`,
`hasEnergyInequality_energyPath`), and the datum is solenoidal in `L²`. The slices of `u` in
`L^q` form a measurable path whose norm is in `Lˢ(0, T')`, and on a bounded interval `Lˢ`
lies in `L^{2q/(q-3)}`, the exponent with `3/q + 2/s = 1`. So `u` is in the critical class,
and the theorem for paths gives `u(t) = v(t)` in `H¹` at almost every time of `(0, T')`. The
slices then agree almost everywhere. The intervals `(0, T')` exhaust `(0, T)`, and two
measurable functions on `(0, T) × ℝ³` whose slices agree at almost every time agree almost
everywhere.

## Main results

* `IsLerayHopf.exists_isCriticalPath` (**all** Leray–Hopf solutions with (1.3), all `T' < T`):
  the `L^q` path of the solution is in the critical class of the theorem for paths.
* `ae_ae_eq_of_isProdiSerrin` (**all** `T`, all data, all pairs of Leray–Hopf solutions with
  one datum, one of them with (1.3) for any admissible `q` and `s`): at almost every time of
  `(0, T)` the two velocities agree almost everywhere in space.
* `ae_eq_of_isProdiSerrin` (**all** such pairs): the two velocities agree almost everywhere on
  `(0, T) × ℝ³`.
* `energyEquality_of_isProdiSerrin` (**all** Leray–Hopf solutions with (1.3)): the energy
  inequality of Definition 1 is an equality at almost every time.
* `prodiSerrinUniqueness` (**all**): the proposition `ProdiSerrinUniqueness` of level 8.
* `not_isProdiSerrin_of_lerayHopfFamily` (**all** data and sequences with `LerayHopfFamily`): none
  of the solutions satisfies (1.3). This is the last sentence of Theorem 1 with no hypothesis.
* `isLerayHopf_zero`, `isProdiSerrin_zero` (**one example**): the zero solution satisfies the
  hypotheses of `ae_eq_of_isProdiSerrin`, with `u = v = 0`.

## Relations

`prodiSerrinUniqueness` is `NavierStokes.WeakStrong.ae_eq_of_isWeakSolution` (the theorem for
paths, staged for PDEAtlas) applied to the paths of the two solutions, with PDEAtlas's
`ae_eq_prod_of_ae_eq_sections` and the staged `ae_restrict_Ioo_of_forall_Ioo`.
`not_isProdiSerrin_of_lerayHopfFamily` is level 8's `LerayHopfFamily.not_isProdiSerrin` with its
hypothesis discharged. `not_isProdiSerrin_physicalVelocity` and
`exists_lerayHopfFamily_not_isProdiSerrin` reach the same conclusion for the constructed solutions
by computing their mixed norms; here it holds for every sequence with `LerayHopfFamily`, by
uniqueness. Solutions other than zero that are Leray–Hopf in the sense of `IsLerayHopf` are those of
level 8's `exists_lerayHopfFamily`; none of them satisfies (1.3), so the uniqueness theorem is used
for them through its contrapositive.

## What stays open

The endpoint cases of the condition of Prodi and Serrin, `q = 3` with `s = ∞` and `q = ∞`
with `s = 2`, are not in (1.3) and are not covered.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter NavierStokes.Stationary NavierStokes.WeakStrong
  PDE.Analysis.Evolution.WeakStrong SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Topology SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "E" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

set_option linter.missingDocs true

variable {T T' : ℝ} {u₀ : ℝ³ → ℝ³} {u v : ℝ → ℝ³ → ℝ³} {G H : ℝ → ℝ³ → Fin 3 → ℝ³}

/-- **A Leray–Hopf solution with (1.3) is in the critical class.** Let `u` be a Leray–Hopf
solution with `‖u(t)‖_q ∈ Lˢ(0, T')`, where `q > 3`, `s > 2`, `3/q + 2/s ≤ 1` and `T' < T`.
Then there is a measurable path `U` in `L^q(ℝ³; ℝ³)` on `(0, T')` with
`‖U‖_q ∈ L^{2/(1-3/q)}(0, T')`, such that at almost every time `U t` is the class in `L^q` of
the representative of `energyPath u G t`, which is the slice `u(t, ·)`. In the terms of
the theorem for paths: `energyPath u G` is in the critical class with companion `U`.

Proof: PDEAtlas's `exists_mixedLp_sections` gives the path, and `Lˢ ⊆ L^{2/(1-3/q)}` on the
bounded interval since `2/(1-3/q) ≤ s`. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.exists_isCriticalPath
    (h : IsLerayHopf T u₀ u G) (hT' : T' ∈ Ioo 0 T) {q s : ℝ} (hq : 3 < q) (hs : 2 < s)
    (hqs : 3 / q + 2 / s ≤ 1) [Fact (1 ≤ ENNReal.ofReal q)]
    (hfin : eLpNorm (fun t ↦ eLpNorm (u t) (ENNReal.ofReal q) volume) (ENNReal.ofReal s)
      (volume.restrict (Ioo 0 T')) < ⊤) :
    ∃ U : ℝ → Lp ℝ³ (ENNReal.ofReal q) (volume : Measure ℝ³),
      IsCriticalPath (lebesgueClass 3 (ENNReal.ofReal q)) T' (3 / q) (energyPath u G) U := by
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by linarith
  have h1q : 0 < 1 - 3 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq)
  have hσ : 0 < 2 / (1 - 3 / q) := by positivity
  have hσs : 2 / (1 - 3 / q) ≤ s := by
    rw [div_le_iff₀ h1q]
    have h2 : 2 / s ≤ 1 - 3 / q := by linarith
    have h3 := (div_le_iff₀ hs0).mp h2
    linarith
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have : Fact (ENNReal.ofReal q ≠ (⊤ : ℝ≥0∞)) := ⟨ENNReal.ofReal_ne_top⟩
  have : SecondCountableTopology (Lp ℝ³ (ENNReal.ofReal q) (volume : Measure ℝ³)) :=
    Lp.SecondCountableTopology
  -- a jointly measurable version of the velocity, with the same slices
  have hu := h.aestronglyMeasurable_prod hT'.2.le
  have hsec : ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      (fun x ↦ hu.mk (uncurry u) (t, x)) =ᵐ[volume] u t := by
    filter_upwards [Measure.ae_ae_of_ae_prod hu.ae_eq_mk] with t ht
    exact ht.mono fun x hx ↦ hx.symm
  have hfinF : MemLp (fun t ↦ eLpNorm (fun x ↦ hu.mk (uncurry u) (t, x)) (ENNReal.ofReal q)
      volume) (ENNReal.ofReal s) (volume.restrict (Ioo 0 T')) := by
    change eLpNorm _ _ _ < ⊤
    rw [eLpNorm_congr_ae (hsec.mono fun t ht ↦ eLpNorm_congr_ae ht)]
    exact hfin
  obtain ⟨c, hc, -⟩ := exists_mixedLp_sections (μ := volume.restrict (Ioo 0 T'))
    (ν := (volume : Measure ℝ³)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    hu.stronglyMeasurable_mk.measurable hfinF
  refine ⟨fun t ↦ c t, Lp.aestronglyMeasurable c, ?_, ?_⟩
  · have hmem : MemLp (fun t ↦ c t) (ENNReal.ofReal (2 / (1 - 3 / q)))
        (volume.restrict (Ioo 0 T')) :=
      (Lp.memLp c).mono_exponent (ENNReal.ofReal_le_ofReal hσs)
    have hint := (integrable_norm_rpow_iff (Lp.aestronglyMeasurable c)
      (ENNReal.ofReal_pos.mpr hσ).ne' ENNReal.ofReal_ne_top).mpr hmem
    rwa [ENNReal.toReal_ofReal hσ.le] at hint
  · filter_upwards [h.ae_isEnergySlice hT', hsec, hc] with t h1 h2 h3
    exact mem_lebesgueClass.mpr (h1.2.1.trans (h2.symm.trans h3))

/-- **The uniqueness theorem of Prodi and Serrin, slice by slice.** Let `u` and `v` be
Leray–Hopf solutions on `ℝ³ × [0, T)` in the sense of Definition 1 with the same datum `u₀`.
If `u` satisfies the condition (1.3), then at almost every time `t ∈ (0, T)` the velocities
`u(t, ·)` and `v(t, ·)` agree almost everywhere on `ℝ³`.

Proof: on each `(0, T')` with `T' < T` the two paths in `H¹(ℝ³)³` are weak solutions with the
energy inequality, the path of `u` is in the critical class, and the theorem for paths
(`NavierStokes.WeakStrong.ae_eq_of_isWeakSolution`) gives equal paths at almost every time.
The intervals `(0, T')` exhaust `(0, T)`. -/
theorem ae_ae_eq_of_isProdiSerrin (hu : IsLerayHopf T u₀ u G) (hv : IsLerayHopf T u₀ v H)
    (hPS : IsProdiSerrin T u) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t =ᵐ[volume] v t := by
  obtain ⟨q, s, hq, hs, hqs, hfin⟩ := hPS
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  refine ae_restrict_Ioo_of_forall_Ioo fun T' hT' ↦ ?_
  obtain ⟨U, hcp⟩ := hu.exists_isCriticalPath hT' hq hs hqs (hfin T' hT')
  have hpath := NavierStokes.WeakStrong.ae_eq_of_isWeakSolution hq
    (isSolenoidalL2_l2Class hu.memLp_datum hu.divergenceFree_datum)
    (isWeakSolution_energyPath hu hT') (isWeakSolution_energyPath hv hT')
    (hasEnergyInequality_energyPath hu hT') (hasEnergyInequality_energyPath hv hT') hcp
  filter_upwards [hpath, hu.ae_isEnergySlice hT', hv.ae_isEnergySlice hT'] with t ht h1 h2
  have h2' : representative (energyPath u G t) =ᵐ[volume] v t := by
    rw [ht]
    exact h2.2.1
  exact h1.2.1.symm.trans h2'

/-- **The uniqueness theorem of Prodi and Serrin.** Let `u` and `v` be Leray–Hopf solutions on
`ℝ³ × [0, T)` in the sense of Definition 1 with the same datum `u₀`. If `u` satisfies the
condition (1.3), that is `u ∈ Lˢ_loc([0, T); L^q(ℝ³))` for some `3 < q < ∞` and `2 < s < ∞`
with `3/q + 2/s ≤ 1`, then `u = v` almost everywhere on `(0, T) × ℝ³`.

Why it matters: the paper cites this theorem (Prodi 1959, Serrin 1963) for the words "that
guarantees a unique solution" and does not prove it. The proof here is the classical one:
both solutions are tested with each other through the two-time product rule, which gives the
energy inequality of the difference, and Gronwall's lemma closes it
(`ae_ae_eq_of_isProdiSerrin`). Two measurable functions whose slices agree at almost every
time agree almost everywhere (PDEAtlas's `ae_eq_prod_of_ae_eq_sections`). -/
theorem ae_eq_of_isProdiSerrin (hu : IsLerayHopf T u₀ u G) (hv : IsLerayHopf T u₀ v H)
    (hPS : IsProdiSerrin T u) :
    uncurry u =ᵐ[volume.restrict (Ioo 0 T ×ˢ univ)] uncurry v := by
  rw [restrict_Ioo_prod_univ]
  exact ae_eq_prod_of_ae_eq_sections (hu.aestronglyMeasurable_prod le_rfl)
    (hv.aestronglyMeasurable_prod le_rfl) (ae_ae_eq_of_isProdiSerrin hu hv hPS)

/-- **The energy equality under (1.3).** A Leray–Hopf solution on `ℝ³ × [0, T)` that satisfies
the condition (1.3) of Prodi and Serrin has equality in the energy inequality of Definition 1
at almost every time:

`½ ‖u(t)‖²_{L²} + ∫₀ᵗ ‖∇u‖²_{L²} = ½ ‖u_in‖²_{L²}` for almost every `t ∈ (0, T)`.

Why it matters: Definition 1 asks for the inequality only, and a Leray–Hopf solution may lose
energy; under (1.3) it does not. Proof: on each `(0, T')` the path of the solution is in the
critical class, where the cross identity with itself is the energy equality
(`NavierStokes.WeakStrong.energy_equality`), and the intervals `(0, T')` exhaust `(0, T)`. -/
theorem energyEquality_of_isProdiSerrin (hu : IsLerayHopf T u₀ u G) (hPS : IsProdiSerrin T u) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      2⁻¹ * (∫⁻ x, ‖u t x‖ₑ ^ 2) + (∫⁻ s in Ioo 0 t, ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2) =
        2⁻¹ * ∫⁻ x, ‖u₀ x‖ₑ ^ 2 := by
  obtain ⟨q, s, hq, hs, hqs, hfin⟩ := hPS
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  refine ae_restrict_Ioo_of_forall_Ioo fun T' hT' ↦ ?_
  obtain ⟨U, hcp⟩ := hu.exists_isCriticalPath hT' hq hs hqs (hfin T' hT')
  have hE := NavierStokes.WeakStrong.energy_equality hq
    (isSolenoidalL2_l2Class hu.memLp_datum hu.divergenceFree_datum)
    (isWeakSolution_energyPath hu hT') (hasEnergyInequality_energyPath hu hT') hcp
  filter_upwards [hE, hu.ae_lintegral_energy_eq hT'] with t h1 h2
  rw [h2, hu.lintegral_datum_eq, h1]

/-- **The uniqueness theorem of Prodi and Serrin, as level 8 states it.** The proposition
`ProdiSerrinUniqueness`, which `LerayHopfFamily.not_isProdiSerrin` takes as a hypothesis, holds: a
Leray–Hopf solution with (1.3) agrees almost everywhere with every Leray–Hopf solution that
has the same datum. -/
theorem prodiSerrinUniqueness : ProdiSerrinUniqueness :=
  fun _ _ _ _ _ _ hu hv hPS ↦ ae_eq_of_isProdiSerrin hu hv hPS

/-- **The last sentence of Theorem 1, with no hypothesis.** "They just miss the Prodi–Serrin
condition that guarantees a unique solution, see (1.3)": for every datum and every sequence of
solutions with `LerayHopfFamily`, none of the solutions satisfies (1.3). Otherwise it would be the
only Leray–Hopf solution with its datum, and the next solution of the sequence is another
one. -/
theorem not_isProdiSerrin_of_lerayHopfFamily {u₀ : ℝ³ → ℝ³} {u : ℕ → ℝ → ℝ³ → ℝ³}
    (h : LerayHopfFamily u₀ u) (n : ℕ) : ¬ IsProdiSerrin 1 (u n) :=
  h.not_isProdiSerrin prodiSerrinUniqueness n

/-! ### The hypotheses hold together -/

/-- The zero velocity is a Leray–Hopf solution with the zero datum, on every `ℝ³ × [0, T)`
with `T > 0`. With `isProdiSerrin_zero` this is an instance of the hypotheses of
`ae_eq_of_isProdiSerrin` (with `u = v = 0`), so the hypotheses hold together. The instance is
applied in `scripts/SerrinRelations.lean`. -/
theorem isLerayHopf_zero {T : ℝ} (hT : 0 < T) :
    IsLerayHopf T (0 : ℝ³ → ℝ³) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) where
  pos := hT
  memLp_datum := MemLp.zero
  divergenceFree_datum := fun φ _ _ ↦ by simp
  divergenceFree := Eventually.of_forall fun _ φ _ _ ↦ by simp
  aestronglyMeasurable := aestronglyMeasurable_const
  memLp_top_two := fun T' _ ↦ by simp
  weakGradient := Eventually.of_forall fun _ φ _ _ j ↦ by simp
  aestronglyMeasurable_gradient := aestronglyMeasurable_const
  lintegral_gradient_lt_top := fun T' _ ↦ by simp
  weakForm := fun v _ _ _ _ ↦ by simp
  energyInequality := fun t _ ↦ by simp

/-- The zero velocity satisfies the condition (1.3) of Prodi and Serrin. -/
theorem isProdiSerrin_zero (T : ℝ) : IsProdiSerrin T fun _ _ ↦ (0 : ℝ³) :=
  isProdiSerrin_const (f := 0) MemLp.zero T

end NavierStokes.Nonuniqueness.Exact
