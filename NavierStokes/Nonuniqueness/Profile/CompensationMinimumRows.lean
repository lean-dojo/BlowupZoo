/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows9
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows10
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows11
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows12
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows13
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows14
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows15
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows16
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows17
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumRows18

/-!
# All half-band checks of the compensation lower bound

The certificates `Certificates.CompensationMinimumRows0` to `18` check consecutive ranges of
the `128` half bands; `compensationMinimumRowCheck_all` joins them.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

/-- Every half band passes its checks. -/
theorem compensationMinimumRowCheck_all {h : ℕ} (hh : h < 128) :
    compensationMinimumRowCheck h = true := by
  by_cases h0 : h < 5
  · rw [show h = 0 + (h - 0) by omega]
    exact compensationMinimumRowCheck_range0 ⟨h - 0, by omega⟩
  by_cases h1 : h < 13
  · rw [show h = 5 + (h - 5) by omega]
    exact compensationMinimumRowCheck_range1 ⟨h - 5, by omega⟩
  by_cases h2 : h < 21
  · rw [show h = 13 + (h - 13) by omega]
    exact compensationMinimumRowCheck_range2 ⟨h - 13, by omega⟩
  by_cases h3 : h < 29
  · rw [show h = 21 + (h - 21) by omega]
    exact compensationMinimumRowCheck_range3 ⟨h - 21, by omega⟩
  by_cases h4 : h < 37
  · rw [show h = 29 + (h - 29) by omega]
    exact compensationMinimumRowCheck_range4 ⟨h - 29, by omega⟩
  by_cases h5 : h < 46
  · rw [show h = 37 + (h - 37) by omega]
    exact compensationMinimumRowCheck_range5 ⟨h - 37, by omega⟩
  by_cases h6 : h < 55
  · rw [show h = 46 + (h - 46) by omega]
    exact compensationMinimumRowCheck_range6 ⟨h - 46, by omega⟩
  by_cases h7 : h < 64
  · rw [show h = 55 + (h - 55) by omega]
    exact compensationMinimumRowCheck_range7 ⟨h - 55, by omega⟩
  by_cases h8 : h < 72
  · rw [show h = 64 + (h - 64) by omega]
    exact compensationMinimumRowCheck_range8 ⟨h - 64, by omega⟩
  by_cases h9 : h < 76
  · rw [show h = 72 + (h - 72) by omega]
    exact compensationMinimumRowCheck_range9 ⟨h - 72, by omega⟩
  by_cases h10 : h < 80
  · rw [show h = 76 + (h - 76) by omega]
    exact compensationMinimumRowCheck_range10 ⟨h - 76, by omega⟩
  by_cases h11 : h < 84
  · rw [show h = 80 + (h - 80) by omega]
    exact compensationMinimumRowCheck_range11 ⟨h - 80, by omega⟩
  by_cases h12 : h < 88
  · rw [show h = 84 + (h - 84) by omega]
    exact compensationMinimumRowCheck_range12 ⟨h - 84, by omega⟩
  by_cases h13 : h < 94
  · rw [show h = 88 + (h - 88) by omega]
    exact compensationMinimumRowCheck_range13 ⟨h - 88, by omega⟩
  by_cases h14 : h < 101
  · rw [show h = 94 + (h - 94) by omega]
    exact compensationMinimumRowCheck_range14 ⟨h - 94, by omega⟩
  by_cases h15 : h < 108
  · rw [show h = 101 + (h - 101) by omega]
    exact compensationMinimumRowCheck_range15 ⟨h - 101, by omega⟩
  by_cases h16 : h < 115
  · rw [show h = 108 + (h - 108) by omega]
    exact compensationMinimumRowCheck_range16 ⟨h - 108, by omega⟩
  by_cases h17 : h < 122
  · rw [show h = 115 + (h - 115) by omega]
    exact compensationMinimumRowCheck_range17 ⟨h - 115, by omega⟩
  rw [show h = 122 + (h - 122) by omega]
  exact compensationMinimumRowCheck_range18 ⟨h - 122, by omega⟩

end NavierStokes.SpectralProfile
