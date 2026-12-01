/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.EvenS0
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.EvenS1
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.EvenS2
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.EvenS3
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.EvenS4
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.EvenS5
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.EvenS6
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.EvenS7
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.OddS0
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.OddS1
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.OddS2
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.OddS3
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.OddS4
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.OddS5
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.OddS6
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.OddS7

/-!
# The refined roots of both sectors

`evenRefinedRootCheck` and `oddRefinedRootCheck` join the shards: every mode of the radial tables
passes `refinedRootCheck` at its position.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- All 1257 even radial modes pass the refined root check against their basis-mode
specifications. -/
theorem evenRefinedRootCheck (i : Fin 1257) :
    refinedRootCheck (evenRadialMode i) (evenMode i) = true := by
  obtain ⟨i, hi⟩ := i
  by_cases h0 : i < 160
  · have h := evenRefinedRootCheckS0 ⟨i - 0, by omega⟩
    simp only [show 0 + (i - 0) = i by omega] at h
    exact h
  by_cases h1 : i < 320
  · have h := evenRefinedRootCheckS1 ⟨i - 160, by omega⟩
    simp only [show 160 + (i - 160) = i by omega] at h
    exact h
  by_cases h2 : i < 480
  · have h := evenRefinedRootCheckS2 ⟨i - 320, by omega⟩
    simp only [show 320 + (i - 320) = i by omega] at h
    exact h
  by_cases h3 : i < 640
  · have h := evenRefinedRootCheckS3 ⟨i - 480, by omega⟩
    simp only [show 480 + (i - 480) = i by omega] at h
    exact h
  by_cases h4 : i < 800
  · have h := evenRefinedRootCheckS4 ⟨i - 640, by omega⟩
    simp only [show 640 + (i - 640) = i by omega] at h
    exact h
  by_cases h5 : i < 960
  · have h := evenRefinedRootCheckS5 ⟨i - 800, by omega⟩
    simp only [show 800 + (i - 800) = i by omega] at h
    exact h
  by_cases h6 : i < 1120
  · have h := evenRefinedRootCheckS6 ⟨i - 960, by omega⟩
    simp only [show 960 + (i - 960) = i by omega] at h
    exact h
  have h := evenRefinedRootCheckS7 ⟨i - 1120, by omega⟩
  simp only [show 1120 + (i - 1120) = i by omega] at h
  exact h

/-- All 1260 odd radial modes pass the refined root check, including its special zero-root mode. -/
theorem oddRefinedRootCheck (i : Fin 1260) :
    refinedRootCheck (oddRadialMode i) (oddMode i) = true := by
  obtain ⟨i, hi⟩ := i
  by_cases h0 : i < 160
  · have h := oddRefinedRootCheckS0 ⟨i - 0, by omega⟩
    simp only [show 0 + (i - 0) = i by omega] at h
    exact h
  by_cases h1 : i < 320
  · have h := oddRefinedRootCheckS1 ⟨i - 160, by omega⟩
    simp only [show 160 + (i - 160) = i by omega] at h
    exact h
  by_cases h2 : i < 480
  · have h := oddRefinedRootCheckS2 ⟨i - 320, by omega⟩
    simp only [show 320 + (i - 320) = i by omega] at h
    exact h
  by_cases h3 : i < 640
  · have h := oddRefinedRootCheckS3 ⟨i - 480, by omega⟩
    simp only [show 480 + (i - 480) = i by omega] at h
    exact h
  by_cases h4 : i < 800
  · have h := oddRefinedRootCheckS4 ⟨i - 640, by omega⟩
    simp only [show 640 + (i - 640) = i by omega] at h
    exact h
  by_cases h5 : i < 960
  · have h := oddRefinedRootCheckS5 ⟨i - 800, by omega⟩
    simp only [show 800 + (i - 800) = i by omega] at h
    exact h
  by_cases h6 : i < 1120
  · have h := oddRefinedRootCheckS6 ⟨i - 960, by omega⟩
    simp only [show 960 + (i - 960) = i by omega] at h
    exact h
  have h := oddRefinedRootCheckS7 ⟨i - 1120, by omega⟩
  simp only [show 1120 + (i - 1120) = i by omega] at h
  exact h

end NavierStokes.Nonuniqueness.Ball
