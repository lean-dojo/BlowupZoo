/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalSeeleyExtension.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.BorelSeries
public import Euler.Torus.Terminal.BoundaryJetGlue
public import Euler.Torus.Terminal.BoundaryLocalization
public import Euler.Torus.Terminal.ExtensionPartition
public import Euler.Torus.Terminal.PeriodicExtension

/-!
# Smooth extension of a field through the end of a closed time interval

A field that is smooth on a closed time interval times an open set of space extends smoothly to all
times. The main result is `TorusEuler.IsEulerSolution.hasSmoothOffOriginExtension`: a smooth
periodic Euler solution on `[0, T)` whose velocity is smooth on `[0, T] × (ℝ³ ∖ ℤ³)` has a periodic
extension to all times that is smooth off the lattice. The extension comes from Borel's lemma and a
partition of unity, and `Euler.Torus.Terminal.AuxiliaryAssembly` applies the result to the limit
solution.

## Motivation

Away from the singular points the solution of Theorem 1.1 is smooth on the closed time interval
`[0, T]`, with all derivatives in time and space continuous up to `t = T`. Does it extend to a
smooth field beyond `T`? This is the last step of the proof of Theorem 1.1 of the auxiliary note
on terminal smoothness (its Section 3), where the note quotes Seeley's extension theorem, applied
in charts and patched by a partition of unity. This module proves the extension that the theorem
needs: a field that is smooth on a closed time interval times an open set of space extends
smoothly to all times, and for a periodic Euler solution that is smooth up to `T` off the lattice
the extension can be taken periodic. The module serves the auxiliary theorem on terminal
smoothness, not Theorem 1.1 of the paper. Question `euler-singular-time` of the site.

## The idea

Move the final time to `t = 0`. Near a point `(0, x)` of the final slice the time derivatives of
the field at `t = 0`, of every order, are smooth functions of the space variable. Multiply them
by a cutoff in space that equals one near `x`. Borel's lemma with parameters gives a smooth
function `G(t, x)` that has these functions as its time derivatives at `t = 0`. The field for
`t ≤ 0` and `G` for `t > 0` then have the same time derivatives of every order on the slice, and
two smooth fields with this property glue to a smooth field across the slice. Away from the slice
there is nothing to do: before it the field itself is a local extension, after it any smooth
function is. A partition of unity turns the local extensions into one extension, and it keeps
the values on the original set because all local extensions agree with the field there. The
extension to earlier times is the same statement after a reflection of the time. For the Euler
solution a locally finite weighted sum over the translates by the lattice makes the extension
periodic without changing it where it was periodic already.

The module is named after Seeley's theorem, which the note quotes. Seeley's linear extension
operator is not constructed; Borel's lemma is enough for the existence of an extension.

## Main results

* **lemma** `TorusEuler.exists_terminalSmoothExtension`: let `E` be a real normed space of finite
  dimension, `F` a Banach space, `O ⊆ E` open, `a < T`, and `f` smooth on `[a, T] × O`. Then there
  is `g`, smooth on `(a, ∞) × O`, with `g = f` on `[a, T] × O`.
* **lemma** `TorusEuler.exists_smoothExtensionOfClosedTimeSlab`: under the same hypotheses there
  is `g`, smooth on `ℝ × O`, with `g = f` on `[a, T] × O`.
* **definition** `TorusEuler.HasSmoothOffOriginExtension`: for a time `T` and a velocity `u`, there
  is a field `g`, defined for all times, that is smooth on `ℝ × (ℝ³ ∖ ℤ³)`, periodic in space at
  every time, and equal to `u` on `[0, T) × (ℝ³ ∖ ℤ³)`.
* **all** `TorusEuler.IsEulerSolution.hasSmoothOffOriginExtension`: every smooth periodic Euler
  solution `(u, p)` on `[0, T)` whose velocity is smooth on `[0, T] × (ℝ³ ∖ ℤ³)` satisfies
  `HasSmoothOffOriginExtension T u`.

## Relations

The steps are `TorusEuler.exists_terminalBoundaryLocalizedJets`
(`Euler.Torus.Terminal.BoundaryLocalization`) for the cutoff of the time derivatives,
`TorusEuler.exists_terminalBorelExtension` (`Euler.Torus.Terminal.BorelSeries`) for Borel's lemma,
`TorusEuler.contDiffOn_terminalPiecewise_of_timeJets` (`Euler.Torus.Terminal.BoundaryJetGlue`) for
the gluing, `TorusEuler.exists_contDiffOn_extension_of_local`
(`Euler.Torus.Terminal.ExtensionPartition`) for the partition of unity, and
`TorusEuler.exists_spatiallyPeriodic_contDiffOn_extension`
(`Euler.Torus.Terminal.PeriodicExtension`) for the periodization.
`exists_smoothExtensionOfClosedTimeSlab` applies `exists_terminalSmoothExtension` twice, the
second time after a reflection of the time.

`TorusEuler.auxiliaryTerminalSmoothness_of_localTimeStep` (`Euler.Torus.Terminal.AuxiliaryAssembly`)
applies `IsEulerSolution.hasSmoothOffOriginExtension` to the limit solution; its hypothesis there
is `TorusEuler.InductiveEulerStages.terminal_contDiffOn_of_mixed_increment_bounds`. The predicate
`HasSmoothOffOriginExtension` is the last clause of `TorusEuler.AuxiliaryTerminalSmoothness` and is
used in `Euler.Torus.Outline`. `exists_smoothExtensionOfClosedTimeSlab` is also used in the folder
`Paper`, to extend fields of the construction beyond their time slab.

## What stays open

The smoothness of the velocity on `[0, T] × (ℝ³ ∖ ℤ³)`, up to the final time, is a hypothesis of
the last theorem. For the solution of the construction it is proved in
`Euler.Torus.Terminal.MixedStageLimits` from the mixed bounds of the auxiliary note. The
extension is not unique, and nothing is said about an equation for it at the times `t ≥ T`: the
Euler equations hold only before `T`. The extension is not a linear operator of the field, and
no bound for it is proved.
-/

@[expose] public section

open Set Function
open scoped ContDiff

namespace TorusEuler

noncomputable section

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A field that is smooth on `[a, 0] × O`, with `a < 0` and `O` open, has a smooth extension to
`(a, ∞) × O`. The extension equals the field on `(a, 0] × O`. The proof builds an extension near
each point and patches them with `TorusEuler.exists_contDiffOn_extension_of_local`: before the slice
`t = 0` the field itself, after it the zero function, and on the slice the field glued by
`TorusEuler.contDiffOn_terminalPiecewise_of_timeJets` to the function of
`TorusEuler.exists_terminalBorelExtension`. -/
private theorem exists_terminalSmoothExtensionAtZero {a : ℝ} (ha : a < 0)
    {O : Set E} (hO : IsOpen O) {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Icc a 0 ×ˢ O)) :
    ∃ g : ℝ × E → F, ContDiffOn ℝ ∞ g (Ioi a ×ˢ O) ∧
      EqOn g f ((Icc a 0 ×ˢ O) ∩ (Ioi a ×ˢ O)) := by
  -- it is enough to extend near each point; a partition of unity gives one extension
  apply exists_contDiffOn_extension_of_local (isOpen_Ioi.prod hO)
  intro z hz
  -- before the slice `t = 0` the field itself is a local extension
  by_cases hNeg : z.1 < 0
  · refine ⟨Ioo a 0 ×ˢ O, f, isOpen_Ioo.prod hO, ⟨⟨hz.1, hNeg⟩, hz.2⟩, ?_, ?_⟩
    · exact hf.mono (prod_mono (fun _ ht => ⟨ht.1.le, ht.2.le⟩) Subset.rfl)
    · intro w _
      rfl
  -- after the slice the field is not prescribed, so the zero function is a local extension
  by_cases hPos : 0 < z.1
  · refine ⟨Ioi 0 ×ˢ O, fun _ => 0, isOpen_Ioi.prod hO, ⟨hPos, hz.2⟩,
      contDiff_const.contDiffOn, ?_⟩
    intro w hw
    exact (not_lt_of_ge hw.1.1.2 hw.2.1).elim
  -- on the slice: cut off the time derivatives of `f` near the point, and let `G` be the
  -- function of Borel's lemma with these time derivatives at `t = 0`
  have hz₀ : z.1 = 0 := le_antisymm (le_of_not_gt hPos) (le_of_not_gt hNeg)
  obtain ⟨V, hV, hzV, hVO, u, hu, hs, huEq⟩ := exists_terminalBoundaryLocalizedJets ha hO hf hz.2
  obtain ⟨G, hG, hGJet⟩ := exists_terminalBorelExtension u hu hs
  have hLeftSub : Icc a 0 ×ˢ V ⊆ Icc a 0 ×ˢ O := prod_mono Subset.rfl hVO
  have hLeft := hf.mono hLeftSub
  have hRight : ContDiffOn ℝ ∞ G (Ici 0 ×ˢ V) := hG.contDiffOn
  -- `f` and `G` have the same time derivatives of every order on the slice
  have hJets (n : ℕ) (x : E) (hx : x ∈ V) :
      iteratedFDerivWithin ℝ n f (Icc a 0 ×ˢ V) (0, x) (fun _ => (1, 0)) =
        iteratedFDerivWithin ℝ n G (Ici 0 ×ˢ V) (0, x) (fun _ => (1, 0)) := by
    have h0 : (0 : ℝ) ∈ Icc a 0 := ⟨ha.le, le_rfl⟩
    have hRestrict := iteratedFDerivWithin_subset hLeftSub
      ((uniqueDiffOn_Icc ha).prod hV.uniqueDiffOn) ((uniqueDiffOn_Icc ha).prod hO.uniqueDiffOn)
      (hf.of_le (by simp : (n : ℕ∞ω) ≤ ∞)) (show (0, x) ∈ Icc a 0 ×ˢ V from ⟨h0, hx⟩)
    have hSlice : ContDiff ℝ ∞ (fun t : ℝ => G (t, x)) :=
      hG.comp (contDiff_id.prodMk contDiff_const)
    have h0' : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
    have hScalar := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (0 : ℝ))
      (hSlice.contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ ∞)) h0'
    have hEval := iteratedDerivWithin_timeSlice hRight (uniqueDiffOn_Ici (0 : ℝ))
      hV.uniqueDiffOn n h0' hx
    rw [hRestrict, ← hEval, hScalar, hGJet n x]
    exact (huEq n x hx).symm
  -- so `f` for `t ≤ 0` and `G` for `t > 0` glue to a smooth field near the point
  refine ⟨Ioi a ×ˢ V, fun w => if w.1 ≤ 0 then f w else G w, isOpen_Ioi.prod hV,
    ⟨hz.1, hzV⟩, ?_, ?_⟩
  · exact contDiffOn_terminalPiecewise_of_timeJets ha hV hLeft hRight (fun x hx n => hJets n x hx)
  · intro w hw
    exact ite_eq_left hw.1.1.2

/-- A jointly smooth field on a closed time slab extends smoothly through
its right endpoint on the whole open spatial set of the slab.

Let `E` be a real normed space of finite dimension, `F` a Banach space, `O ⊆ E` open and `a < T`.
If `f` is smooth on `[a, T] × O`, with derivatives taken within this set, then there is `g`,
smooth on the open set `(a, ∞) × O`, with `g = f` on all of `[a, T] × O`, the face `t = a`
included.

This is the extension through the final time that the auxiliary note takes from
Seeley's theorem. The proof translates the end point to `t = 0`, where a local extension near
each point is built from Borel's lemma with parameters and glued to `f` along the slice, and a
partition of unity makes one extension from the local ones. At the times `t ≤ a` the function
`g` is set equal to `f`. -/
theorem exists_terminalSmoothExtension {a T : ℝ} (ha : a < T)
    {O : Set E} (hO : IsOpen O) {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Icc a T ×ˢ O)) :
    ∃ g : ℝ × E → F, ContDiffOn ℝ ∞ g (Ioi a ×ˢ O) ∧ EqOn g f (Icc a T ×ˢ O) := by
  let back (z : ℝ × E) : ℝ × E := (z.1 + T, z.2)
  let forward (z : ℝ × E) : ℝ × E := (z.1 - T, z.2)
  have hBack : ContDiff ℝ ∞ back := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hForward : ContDiff ℝ ∞ forward := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hf0 : ContDiffOn ℝ ∞ (f ∘ back) (Icc (a - T) 0 ×ˢ O) := by
    refine hf.comp hBack.contDiffOn ?_
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1], by linarith only [hz.1.2]⟩, hz.2⟩
  obtain ⟨H, hH, hEq⟩ := exists_terminalSmoothExtensionAtZero (sub_neg.mpr ha) hO hf0
  have hMap : MapsTo forward (Ioi a ×ˢ O) (Ioi (a - T) ×ˢ O) := by
    intro z hz
    exact ⟨sub_lt_sub_right hz.1 T, hz.2⟩
  refine ⟨fun z => if a < z.1 then H (forward z) else f z, ?_, ?_⟩
  · exact (hH.comp hForward.contDiffOn hMap).congr (fun z hz => ite_eq_left hz.1)
  · intro z hz
    by_cases hza : a < z.1
    · simp only [ite_eq_left hza]
      have hMem : forward z ∈ (Icc (a - T) 0 ×ˢ O) ∩ (Ioi (a - T) ×ˢ O) :=
        ⟨⟨⟨sub_le_sub_right hz.1.1 T, sub_nonpos.mpr hz.1.2⟩, hz.2⟩, hMap ⟨hza, hz.2⟩⟩
      have hBackForward : back (forward z) = z := Prod.ext (sub_add_cancel _ _) rfl
      simpa only [Function.comp_apply, hBackForward] using hEq hMem
    · exact ite_eq_right hza

/-- Smooth extension in both time directions, retaining agreement at the
left endpoint of the original closed slab.

Let `E` be a real normed space of finite dimension, `F` a Banach space, `O ⊆ E` open and `a < T`.
If `f` is smooth on `[a, T] × O`, then there is `g`, smooth on `ℝ × O`, with `g = f` on
`[a, T] × O`.

The extension of the Euler solution off the lattice is this statement with `O` the complement of
the lattice, and the folder `Paper` uses it to continue fields of the construction beyond their
time slab. The proof extends `f` through `T`, extends the reflected field `(t, x) ↦ f (-t, x)`
through `-a`, and joins the two extensions, which agree with `f` on the slab, by a partition of
unity. -/
theorem exists_smoothExtensionOfClosedTimeSlab {a T : ℝ} (ha : a < T)
    {O : Set E} (hO : IsOpen O) {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Icc a T ×ˢ O)) :
    ∃ g : ℝ × E → F, ContDiffOn ℝ ∞ g (univ ×ˢ O) ∧ EqOn g f (Icc a T ×ˢ O) := by
  obtain ⟨gR, hR, hREq⟩ := exists_terminalSmoothExtension ha hO hf
  let reflect (z : ℝ × E) : ℝ × E := (-z.1, z.2)
  have hReflect : ContDiff ℝ ∞ reflect := contDiff_fst.neg.prodMk contDiff_snd
  have hReflectSlab : MapsTo reflect (Icc (-T) (-a) ×ˢ O) (Icc a T ×ˢ O) := by
    intro z hz
    exact ⟨⟨le_neg_of_le_neg hz.1.2, neg_le_of_neg_le hz.1.1⟩, hz.2⟩
  obtain ⟨gL, hL, hLEq⟩ := exists_terminalSmoothExtension (neg_lt_neg ha) hO
    (hf.comp hReflect.contDiffOn hReflectSlab)
  have hReflectOpen : MapsTo reflect (Iio T ×ˢ O) (Ioi (-T) ×ˢ O) := by
    intro z hz
    exact ⟨mem_Ioi.mpr (neg_lt_neg (mem_Iio.mp hz.1)), hz.2⟩
  have hL' : ContDiffOn ℝ ∞ (gL ∘ reflect) (Iio T ×ˢ O) :=
    hL.comp hReflect.contDiffOn hReflectOpen
  have hLEq' : EqOn (gL ∘ reflect) f (Icc a T ×ˢ O) := by
    intro z hz
    have hz' : reflect z ∈ Icc (-T) (-a) ×ˢ O :=
      ⟨⟨neg_le_neg hz.1.2, neg_le_neg hz.1.1⟩, hz.2⟩
    have hRR : reflect (reflect z) = z := Prod.ext (neg_neg _) rfl
    simpa only [Function.comp_apply, hRR] using hLEq hz'
  have hLocal (z : ℝ × E) (hz : z ∈ univ ×ˢ O) :
      ∃ (W : Set (ℝ × E)) (g : ℝ × E → F),
        IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ EqOn g f ((Icc a T ×ˢ O) ∩ W) := by
    by_cases ht : z.1 < T
    · exact ⟨Iio T ×ˢ O, gL ∘ reflect, isOpen_Iio.prod hO, ⟨ht, hz.2⟩, hL',
        hLEq'.mono inter_subset_left⟩
    · exact ⟨Ioi a ×ˢ O, gR, isOpen_Ioi.prod hO, ⟨ha.trans_le (le_of_not_gt ht), hz.2⟩, hR,
        hREq.mono inter_subset_left⟩
  obtain ⟨g, hg, hgEq⟩ := exists_contDiffOn_extension_of_local (isOpen_univ.prod hO) hLocal
  exact ⟨g, hg, hgEq.mono (subset_inter Subset.rfl (prod_mono (subset_univ _) Subset.rfl))⟩

end

/-- A smooth lift of the torus velocity through the terminal slice on the
punctured torus, agreeing with the solution on its full physical slab.

In words: there is a field `g`, defined for all real times, that is smooth in time and space on
`ℝ × (ℝ³ ∖ ℤ³)`, periodic in space at every time, and equal to `u` at every time of `[0, T)` and
every point off the lattice. This is the conclusion of Theorem 1.1 of the auxiliary note in the
form of the library: the note asks for a smooth extension on a neighborhood of the final slice
off the origin, and here the neighborhood is all of `ℝ × (ℝ³ ∖ ℤ³)`. Nothing is asked of `g` on the
lattice, and no equation is asked of it at the times `t ≥ T`. It is the last clause of
`AuxiliaryTerminalSmoothness`. -/
def HasSmoothOffOriginExtension (T : ℝ) (u : Velocity) : Prop :=
  ∃ g : Velocity,
    ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ offOrigin) ∧
    (∀ t, SpatiallyPeriodic (g t)) ∧
    EqOn (Function.uncurry g) (Function.uncurry u) (Ico 0 T ×ˢ offOrigin)

/-- Every smooth periodic Euler solution `(u, p)` on `[0, T)` whose velocity is smooth on
`[0, T] × (ℝ³ ∖ ℤ³)`, with derivatives taken within this set, has a smooth periodic extension off
the lattice to all times: `HasSmoothOffOriginExtension T u` holds. The hypothesis says that all
derivatives of `u` in time and space off the lattice are continuous up to the final time.

The auxiliary theorem on terminal smoothness applies this to the solution of the construction.
The proof extends `u` from `[0, T] × (ℝ³ ∖ ℤ³)` to all times by
`exists_smoothExtensionOfClosedTimeSlab` and then makes the extension periodic in space, without
changing it at the times of `[0, T)`, where `u` is periodic. Only the positivity of `T` and the
periodicity of the velocity are used from the Euler solution. -/
theorem IsEulerSolution.hasSmoothOffOriginExtension {T : ℝ} {u : Velocity} {p : Pressure}
    (hEuler : IsEulerSolution T u p)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ offOrigin)) :
    HasSmoothOffOriginExtension T u := by
  obtain ⟨g, hg, hAgree⟩ := exists_smoothExtensionOfClosedTimeSlab hEuler.time_pos isOpen_offOrigin hu
  obtain ⟨G, hG, hGEq, hPeriodic⟩ := exists_spatiallyPeriodic_contDiffOn_extension
    isOpen_univ hg (hAgree.mono (prod_mono Ico_subset_Icc_self Subset.rfl)) hEuler.periodic_velocity
  exact ⟨Function.curry G, hG, hPeriodic, hGEq⟩

end TorusEuler
