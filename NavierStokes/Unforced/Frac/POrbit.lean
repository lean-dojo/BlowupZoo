/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StProfile
public import NavierStokes.Unforced.Frac.RExports
public import NavierStokes.Unforced.Frac.PSlice
public import NavierStokes.Unforced.Frac.PFlow
public import NavierStokes.Unforced.FreqTr.Realization
import PDE.Analysis.Complex.Definitions

/-!
# A rotating profile gives an orbit of the fractional framework

## Motivation

The transfer theorem needs an orbit: a continuous curve in `Freq.X` that satisfies the
Duhamel identity in self-similar time and is periodic up to an isometry. This module shows
that the slices of a rotating profile form such a curve. It is the step "from a profile to an
orbit" of the analogue with fractional dissipation (question `unforced`).

## The idea

The curve is `s ↦ embedX (rotatingSlice a U s)`, the profile turned by the angle `-a s`. It
is continuous (`RotatingSliceContinuous`) and not zero, since the embedding of a decay field
that is not zero is not zero. A shift of `s` by `P'` turns the slice by the angle `-a P'`,
and the embedding commutes with rotations; so the curve is periodic up to
`rotX (axialRotation (-a P'))` for every `P' > 0`. For the flow identity between `s'` and
`s`, the self-similar field started at `s'` is a weak solution on
`[0, 1 - e^{-(s - s')}]` (`SelfSimilarWeak`), so a mild solution (`FracMildOfWeak`), and the
embedding of that field is the dilation of the slice. The change to self-similar time
(`ScaledFlowOfMild`) gives the identity.

## Main results

* **all** `Breakdown.fracProfileOrbit_of_weak`: `SelfSimilarWeak` and `FracMildOfWeak α` for
  all `1 < α < 5/4` imply `FracProfileOrbit`: for `1 < α < 5/4`, a rotating profile `(U, P)`
  with rate `a` and unit viscosity, a framework `F` on `Freq.X` whose `G`, `K`, `D` are
  `fracHeatX α`, `fracBilinX α`, `fracDilX α`, and every `P' > 0`, the curve
  `s ↦ embedX (rotatingSlice a U s)` is an orbit of `F` with period `P'` and isometry
  `rotX (axialRotation (-(a * P')))`.
* **all** `Breakdown.fracProfileOrbit_of`: the same with `ScaledFlowOfMild`,
  `RotatingSliceContinuous` and `AxialRotationSpec` as further hypotheses.

The private declaration `rotatingSlice_add_period` is the shift rule of the slices.

## Relations

`Breakdown.FracProfileOrbit` is defined in `NavierStokes.Unforced.Frac.StProfile`. The module
uses `Breakdown.rotatingSliceDecay` and `Breakdown.rotatingSliceContinuous_holds` of
`NavierStokes.Unforced.Frac.PSlice`, `Breakdown.scaledFlowOfMild` of
`NavierStokes.Unforced.Frac.PFlow`, and `Breakdown.Freq.fracEmbedDilate` and
`Breakdown.Freq.fracDilationAlgebra_holds` of the realization. `fracProfileOrbit_of_weak` is
used in `NavierStokes.Unforced.Frac.SpaceExports` and
`NavierStokes.Unforced.Frac.TorusBlowupExports`.

## What stays open

`Breakdown.SelfSimilarWeak` and `Breakdown.Freq.FracMildOfWeak` are hypotheses here; they are
proved in `NavierStokes.Unforced.Frac.PWeak` and `NavierStokes.Unforced.Frac.RMildOfWeak`. The
profile with unit viscosity is a hypothesis of the conclusion.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private theorem rotatingSlice_add_period (h5 : AxialRotationSpec) (a : ℝ) (U : Space → Space)
    (s P' : ℝ) :
    rotatingSlice a U (s + P') =
      pushForward (axialRotation (-(a * P'))) (rotatingSlice a U s) := by
  obtain ⟨-, -, hadd, hsymm, -, -⟩ := h5
  funext y
  simp only [rotatingSlice, pushForward]
  rw [hsymm, hsymm, hsymm, ← hadd, ← hadd]
  have e1 : -(a * P') + -(a * s) = -(a * (s + P')) := by ring
  have e2 : -(-(a * s)) + -(-(a * P')) = -(-(a * (s + P'))) := by ring
  rw [e1, e2]

theorem fracProfileOrbit_of (h1 : SelfSimilarWeak)
    (h2 : ∀ α : ℝ, 1 < α → α < 5 / 4 → Freq.FracMildOfWeak α) (h3 : ScaledFlowOfMild)
    (h4 : RotatingSliceContinuous) (h5 : AxialRotationSpec) : FracProfileOrbit := by
  intro α hα1 hα2 a U P hprof F hG hK hD P' hP'
  have hdec : ∀ s, IsDecayField (rotatingSlice a U s) := fun s =>
    (rotatingSliceDecay α hα1 hα2 a U P hprof s).1
  have hER : Freq.EmbedRot :=
    Freq.embedRot Breakdown.Freq.fieldOpRealized Freq.rotation_holds Freq.embedMem_holds
      Freq.gradCompatible
  have hED : Freq.FracEmbedDilate α :=
    Freq.fracEmbedDilate α (by linarith) (Freq.fracDilationAlgebra_holds α hα1)
      (Freq.decayFieldScale α (by linarith))
  refine ⟨h4 α hα1 hα2 a U P hprof, ?_, hP', ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hprof.nonzero
    refine ⟨0, Freq.embedNeZero Freq.embedNormLinear_holds.1 _ (hdec 0)
      ⟨axialRotation (-(a * 0)) y, ?_⟩⟩
    simpa [rotatingSlice, pushForward] using hy
  · intro s
    show Freq.embedX (rotatingSlice a U (s + P')) =
      Freq.rotX (axialRotation (-(a * P'))) (Freq.embedX (rotatingSlice a U s))
    rw [rotatingSlice_add_period h5, hER _ _ (hdec s)]
  · intro s' s hss
    rcases eq_or_lt_of_le hss with heq | hlt
    · subst heq
      refine ⟨IntervalIntegrable.refl, ?_⟩
      simp [ScaledMildFramework.S, F.D_one, F.G_zero]
    · have hT0 : 0 < 1 - exp (-(s - s')) := by
        rw [sub_pos]
        exact Real.exp_lt_one_iff.mpr (by linarith)
      have hT1 : 1 - exp (-(s - s')) < 1 := by
        have := Real.exp_pos (-(s - s'))
        linarith
      have hw := h1 α hα1 hα2 a U P hprof s' _ hT0 hT1
      have hm := h2 α hα1 hα2 _ 0 _ hT0 hw
      have hm' : F.IsMildOnIcc (fun t => Freq.embedX (selfSimilarField α a U s' t)) 0
          (1 - exp (-(s - s'))) := by
        simp only [ScaledMildFramework.IsMildOnIcc, hG, hK]
        exact hm
      refine h3 Freq.X (dilExponent α) F (fun s => Freq.embedX (rotatingSlice a U s))
        (fun t => Freq.embedX (selfSimilarField α a U s' t)) s' s hlt hm' ?_
      intro r hr
      have hr1 : 0 < (1 - r)⁻¹ := by
        apply inv_pos.mpr
        linarith [hr.2]
      simp only [selfSimilarField, hD]
      exact (hED _ _ hr1 (hdec _)).symm

theorem fracProfileOrbit_of_weak (h1 : SelfSimilarWeak)
    (h2 : ∀ α : ℝ, 1 < α → α < 5 / 4 → Freq.FracMildOfWeak α) : FracProfileOrbit :=
  fracProfileOrbit_of h1 h2 scaledFlowOfMild rotatingSliceContinuous_holds axialRotationSpec

end Breakdown
