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
# Stored coefficient rows of the compensation lower bound: A22, A23, A33

Every stored row equals the row computed from its grid shard, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For entry `A22`, stored radial rows `0 ≤ m < 30` agree with grid
shard `A22_0`, whose signed slots have width `129`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `0`. -/
theorem compensationMinimumCoefficientBlockA22_0_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA22_0 =
      compensationMinimumCoefficientRow 129 (gridLeafA22Block0.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A22`, stored radial rows `30 ≤ m < 60` agree with grid
shard `A22_1`, whose signed slots have width `119`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `30`. -/
theorem compensationMinimumCoefficientBlockA22_1_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA22_1 =
      compensationMinimumCoefficientRow 119 (gridLeafA22Block1.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A22`, stored radial rows `60 ≤ m < 90` agree with grid
shard `A22_2`, whose signed slots have width `116`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `60`. -/
theorem compensationMinimumCoefficientBlockA22_2_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA22_2 =
      compensationMinimumCoefficientRow 116 (gridLeafA22Block2.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A22`, stored radial rows `90 ≤ m < 120` agree with grid
shard `A22_3`, whose signed slots have width `114`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `90`. -/
theorem compensationMinimumCoefficientBlockA22_3_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA22_3 =
      compensationMinimumCoefficientRow 114 (gridLeafA22Block3.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A22`, stored radial rows `120 ≤ m < 150` agree with grid
shard `A22_4`, whose signed slots have width `112`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `120`. -/
theorem compensationMinimumCoefficientBlockA22_4_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA22_4 =
      compensationMinimumCoefficientRow 112 (gridLeafA22Block4.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A22`, stored radial rows `150 ≤ m < 180` agree with grid
shard `A22_5`, whose signed slots have width `111`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `150`. -/
theorem compensationMinimumCoefficientBlockA22_5_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA22_5 =
      compensationMinimumCoefficientRow 111 (gridLeafA22Block5.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A22`, stored radial rows `180 ≤ m < 210` agree with grid
shard `A22_6`, whose signed slots have width `110`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `180`. -/
theorem compensationMinimumCoefficientBlockA22_6_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA22_6 =
      compensationMinimumCoefficientRow 110 (gridLeafA22Block6.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A22`, stored radial rows `210 ≤ m < 240` agree with grid
shard `A22_7`, whose signed slots have width `109`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `210`. -/
theorem compensationMinimumCoefficientBlockA22_7_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA22_7 =
      compensationMinimumCoefficientRow 109 (gridLeafA22Block7.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A22`, stored radial rows `240 ≤ m < 270` agree with grid
shard `A22_8`, whose signed slots have width `108`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `240`. -/
theorem compensationMinimumCoefficientBlockA22_8_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA22_8 =
      compensationMinimumCoefficientRow 108 (gridLeafA22Block8.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A22`, stored radial rows `270 ≤ m < 300` agree with grid
shard `A22_9`, whose signed slots have width `106`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `270`. -/
theorem compensationMinimumCoefficientBlockA22_9_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA22_9 =
      compensationMinimumCoefficientRow 106 (gridLeafA22Block9.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A23`, stored radial rows `0 ≤ m < 30` agree with grid
shard `A23_0`, whose signed slots have width `125`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `0`. -/
theorem compensationMinimumCoefficientBlockA23_0_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA23_0 =
      compensationMinimumCoefficientRow 125 (gridLeafA23Block0.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A23`, stored radial rows `30 ≤ m < 60` agree with grid
shard `A23_1`, whose signed slots have width `119`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `30`. -/
theorem compensationMinimumCoefficientBlockA23_1_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA23_1 =
      compensationMinimumCoefficientRow 119 (gridLeafA23Block1.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A23`, stored radial rows `60 ≤ m < 90` agree with grid
shard `A23_2`, whose signed slots have width `116`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `60`. -/
theorem compensationMinimumCoefficientBlockA23_2_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA23_2 =
      compensationMinimumCoefficientRow 116 (gridLeafA23Block2.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A23`, stored radial rows `90 ≤ m < 120` agree with grid
shard `A23_3`, whose signed slots have width `114`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `90`. -/
theorem compensationMinimumCoefficientBlockA23_3_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA23_3 =
      compensationMinimumCoefficientRow 114 (gridLeafA23Block3.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A23`, stored radial rows `120 ≤ m < 150` agree with grid
shard `A23_4`, whose signed slots have width `112`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `120`. -/
theorem compensationMinimumCoefficientBlockA23_4_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA23_4 =
      compensationMinimumCoefficientRow 112 (gridLeafA23Block4.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A23`, stored radial rows `150 ≤ m < 180` agree with grid
shard `A23_5`, whose signed slots have width `111`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `150`. -/
theorem compensationMinimumCoefficientBlockA23_5_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA23_5 =
      compensationMinimumCoefficientRow 111 (gridLeafA23Block5.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A23`, stored radial rows `180 ≤ m < 210` agree with grid
shard `A23_6`, whose signed slots have width `110`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `180`. -/
theorem compensationMinimumCoefficientBlockA23_6_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA23_6 =
      compensationMinimumCoefficientRow 110 (gridLeafA23Block6.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A23`, stored radial rows `210 ≤ m < 240` agree with grid
shard `A23_7`, whose signed slots have width `109`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `210`. -/
theorem compensationMinimumCoefficientBlockA23_7_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA23_7 =
      compensationMinimumCoefficientRow 109 (gridLeafA23Block7.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A23`, stored radial rows `240 ≤ m < 270` agree with grid
shard `A23_8`, whose signed slots have width `108`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `240`. -/
theorem compensationMinimumCoefficientBlockA23_8_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA23_8 =
      compensationMinimumCoefficientRow 108 (gridLeafA23Block8.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A23`, stored radial rows `270 ≤ m < 300` agree with grid
shard `A23_9`, whose signed slots have width `106`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `270`. -/
theorem compensationMinimumCoefficientBlockA23_9_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA23_9 =
      compensationMinimumCoefficientRow 106 (gridLeafA23Block9.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A33`, stored radial rows `0 ≤ m < 30` agree with grid
shard `A33_0`, whose signed slots have width `124`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `0`. -/
theorem compensationMinimumCoefficientBlockA33_0_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA33_0 =
      compensationMinimumCoefficientRow 124 (gridLeafA33Block0.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A33`, stored radial rows `30 ≤ m < 60` agree with grid
shard `A33_1`, whose signed slots have width `116`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `30`. -/
theorem compensationMinimumCoefficientBlockA33_1_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA33_1 =
      compensationMinimumCoefficientRow 116 (gridLeafA33Block1.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A33`, stored radial rows `60 ≤ m < 90` agree with grid
shard `A33_2`, whose signed slots have width `113`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `60`. -/
theorem compensationMinimumCoefficientBlockA33_2_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA33_2 =
      compensationMinimumCoefficientRow 113 (gridLeafA33Block2.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A33`, stored radial rows `90 ≤ m < 120` agree with grid
shard `A33_3`, whose signed slots have width `112`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `90`. -/
theorem compensationMinimumCoefficientBlockA33_3_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA33_3 =
      compensationMinimumCoefficientRow 112 (gridLeafA33Block3.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A33`, stored radial rows `120 ≤ m < 150` agree with grid
shard `A33_4`, whose signed slots have width `110`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `120`. -/
theorem compensationMinimumCoefficientBlockA33_4_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA33_4 =
      compensationMinimumCoefficientRow 110 (gridLeafA33Block4.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A33`, stored radial rows `150 ≤ m < 180` agree with grid
shard `A33_5`, whose signed slots have width `109`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `150`. -/
theorem compensationMinimumCoefficientBlockA33_5_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA33_5 =
      compensationMinimumCoefficientRow 109 (gridLeafA33Block5.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A33`, stored radial rows `180 ≤ m < 210` agree with grid
shard `A33_6`, whose signed slots have width `108`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `180`. -/
theorem compensationMinimumCoefficientBlockA33_6_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA33_6 =
      compensationMinimumCoefficientRow 108 (gridLeafA33Block6.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A33`, stored radial rows `210 ≤ m < 240` agree with grid
shard `A33_7`, whose signed slots have width `107`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `210`. -/
theorem compensationMinimumCoefficientBlockA33_7_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA33_7 =
      compensationMinimumCoefficientRow 107 (gridLeafA33Block7.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A33`, stored radial rows `240 ≤ m < 270` agree with grid
shard `A33_8`, whose signed slots have width `106`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `240`. -/
theorem compensationMinimumCoefficientBlockA33_8_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA33_8 =
      compensationMinimumCoefficientRow 106 (gridLeafA33Block8.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A33`, stored radial rows `270 ≤ m < 300` agree with grid
shard `A33_9`, whose signed slots have width `104`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `270`. -/
theorem compensationMinimumCoefficientBlockA33_9_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlockA33_9 =
      compensationMinimumCoefficientRow 104 (gridLeafA33Block9.getNat r.val) := by
  cega [fast, batch := 30]

end NavierStokes.SpectralProfile
