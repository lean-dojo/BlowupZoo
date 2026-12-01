/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCoefficients
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCoefficients -- shake: keep

/-!
# Stored coefficient rows of the compensation lower bound: A11, A12, A13

Every stored row equals the row computed from its grid shard, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For entry `A11`, stored radial rows `0 ≤ m < 30` agree with grid
shard `A11_0`, whose signed slots have width `129`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `0`. -/
theorem compensationMinimumCoefficientBlockA11_0_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA11_0 =
      compensationMinimumCoefficientRow 129 (gridLeafA11Block0.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `30 ≤ m < 60` agree with grid
shard `A11_1`, whose signed slots have width `120`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `30`. -/
theorem compensationMinimumCoefficientBlockA11_1_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA11_1 =
      compensationMinimumCoefficientRow 120 (gridLeafA11Block1.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `60 ≤ m < 90` agree with grid
shard `A11_2`, whose signed slots have width `116`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `60`. -/
theorem compensationMinimumCoefficientBlockA11_2_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA11_2 =
      compensationMinimumCoefficientRow 116 (gridLeafA11Block2.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `90 ≤ m < 120` agree with grid
shard `A11_3`, whose signed slots have width `114`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `90`. -/
theorem compensationMinimumCoefficientBlockA11_3_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA11_3 =
      compensationMinimumCoefficientRow 114 (gridLeafA11Block3.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `120 ≤ m < 150` agree with grid
shard `A11_4`, whose signed slots have width `113`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `120`. -/
theorem compensationMinimumCoefficientBlockA11_4_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA11_4 =
      compensationMinimumCoefficientRow 113 (gridLeafA11Block4.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `150 ≤ m < 180` agree with grid
shard `A11_5`, whose signed slots have width `112`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `150`. -/
theorem compensationMinimumCoefficientBlockA11_5_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA11_5 =
      compensationMinimumCoefficientRow 112 (gridLeafA11Block5.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `180 ≤ m < 210` agree with grid
shard `A11_6`, whose signed slots have width `111`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `180`. -/
theorem compensationMinimumCoefficientBlockA11_6_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA11_6 =
      compensationMinimumCoefficientRow 111 (gridLeafA11Block6.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `210 ≤ m < 240` agree with grid
shard `A11_7`, whose signed slots have width `110`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `210`. -/
theorem compensationMinimumCoefficientBlockA11_7_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA11_7 =
      compensationMinimumCoefficientRow 110 (gridLeafA11Block7.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `240 ≤ m < 270` agree with grid
shard `A11_8`, whose signed slots have width `109`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `240`. -/
theorem compensationMinimumCoefficientBlockA11_8_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA11_8 =
      compensationMinimumCoefficientRow 109 (gridLeafA11Block8.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `270 ≤ m < 300` agree with grid
shard `A11_9`, whose signed slots have width `107`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `270`. -/
theorem compensationMinimumCoefficientBlockA11_9_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA11_9 =
      compensationMinimumCoefficientRow 107 (gridLeafA11Block9.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `0 ≤ m < 30` agree with grid
shard `A12_0`, whose signed slots have width `129`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `0`. -/
theorem compensationMinimumCoefficientBlockA12_0_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA12_0 =
      compensationMinimumCoefficientRow 129 (gridLeafA12Block0.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `30 ≤ m < 60` agree with grid
shard `A12_1`, whose signed slots have width `119`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `30`. -/
theorem compensationMinimumCoefficientBlockA12_1_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA12_1 =
      compensationMinimumCoefficientRow 119 (gridLeafA12Block1.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `60 ≤ m < 90` agree with grid
shard `A12_2`, whose signed slots have width `114`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `60`. -/
theorem compensationMinimumCoefficientBlockA12_2_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA12_2 =
      compensationMinimumCoefficientRow 114 (gridLeafA12Block2.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `90 ≤ m < 120` agree with grid
shard `A12_3`, whose signed slots have width `112`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `90`. -/
theorem compensationMinimumCoefficientBlockA12_3_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA12_3 =
      compensationMinimumCoefficientRow 112 (gridLeafA12Block3.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `120 ≤ m < 150` agree with grid
shard `A12_4`, whose signed slots have width `111`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `120`. -/
theorem compensationMinimumCoefficientBlockA12_4_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA12_4 =
      compensationMinimumCoefficientRow 111 (gridLeafA12Block4.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `150 ≤ m < 180` agree with grid
shard `A12_5`, whose signed slots have width `110`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `150`. -/
theorem compensationMinimumCoefficientBlockA12_5_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA12_5 =
      compensationMinimumCoefficientRow 110 (gridLeafA12Block5.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `180 ≤ m < 210` agree with grid
shard `A12_6`, whose signed slots have width `109`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `180`. -/
theorem compensationMinimumCoefficientBlockA12_6_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA12_6 =
      compensationMinimumCoefficientRow 109 (gridLeafA12Block6.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `210 ≤ m < 240` agree with grid
shard `A12_7`, whose signed slots have width `108`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `210`. -/
theorem compensationMinimumCoefficientBlockA12_7_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA12_7 =
      compensationMinimumCoefficientRow 108 (gridLeafA12Block7.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `240 ≤ m < 270` agree with grid
shard `A12_8`, whose signed slots have width `107`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `240`. -/
theorem compensationMinimumCoefficientBlockA12_8_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA12_8 =
      compensationMinimumCoefficientRow 107 (gridLeafA12Block8.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `270 ≤ m < 300` agree with grid
shard `A12_9`, whose signed slots have width `105`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `270`. -/
theorem compensationMinimumCoefficientBlockA12_9_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA12_9 =
      compensationMinimumCoefficientRow 105 (gridLeafA12Block9.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `0 ≤ m < 30` agree with grid
shard `A13_0`, whose signed slots have width `125`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `0`. -/
theorem compensationMinimumCoefficientBlockA13_0_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA13_0 =
      compensationMinimumCoefficientRow 125 (gridLeafA13Block0.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `30 ≤ m < 60` agree with grid
shard `A13_1`, whose signed slots have width `118`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `30`. -/
theorem compensationMinimumCoefficientBlockA13_1_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA13_1 =
      compensationMinimumCoefficientRow 118 (gridLeafA13Block1.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `60 ≤ m < 90` agree with grid
shard `A13_2`, whose signed slots have width `116`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `60`. -/
theorem compensationMinimumCoefficientBlockA13_2_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA13_2 =
      compensationMinimumCoefficientRow 116 (gridLeafA13Block2.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `90 ≤ m < 120` agree with grid
shard `A13_3`, whose signed slots have width `114`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `90`. -/
theorem compensationMinimumCoefficientBlockA13_3_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA13_3 =
      compensationMinimumCoefficientRow 114 (gridLeafA13Block3.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `120 ≤ m < 150` agree with grid
shard `A13_4`, whose signed slots have width `112`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `120`. -/
theorem compensationMinimumCoefficientBlockA13_4_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA13_4 =
      compensationMinimumCoefficientRow 112 (gridLeafA13Block4.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `150 ≤ m < 180` agree with grid
shard `A13_5`, whose signed slots have width `111`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `150`. -/
theorem compensationMinimumCoefficientBlockA13_5_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA13_5 =
      compensationMinimumCoefficientRow 111 (gridLeafA13Block5.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `180 ≤ m < 210` agree with grid
shard `A13_6`, whose signed slots have width `110`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `180`. -/
theorem compensationMinimumCoefficientBlockA13_6_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA13_6 =
      compensationMinimumCoefficientRow 110 (gridLeafA13Block6.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `210 ≤ m < 240` agree with grid
shard `A13_7`, whose signed slots have width `108`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `210`. -/
theorem compensationMinimumCoefficientBlockA13_7_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA13_7 =
      compensationMinimumCoefficientRow 108 (gridLeafA13Block7.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `240 ≤ m < 270` agree with grid
shard `A13_8`, whose signed slots have width `107`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `240`. -/
theorem compensationMinimumCoefficientBlockA13_8_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA13_8 =
      compensationMinimumCoefficientRow 107 (gridLeafA13Block8.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `270 ≤ m < 300` agree with grid
shard `A13_9`, whose signed slots have width `106`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `270`. -/
theorem compensationMinimumCoefficientBlockA13_9_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA13_9 =
      compensationMinimumCoefficientRow 106 (gridLeafA13Block9.getNat r.val) := by
  cega [fast, batch := 30]

end NavierStokes.SpectralProfile
