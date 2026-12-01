/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationVertexCoefficients
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.CompensationVertexCoefficients -- shake: keep

/-!
# Stored coefficient rows of the compensation vertex cover: A11, A12, A13

Every stored row equals the row computed from its grid shard, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For entry `A11`, stored radial rows `0 ≤ m < 30` agree with grid
shard `A11_0`, whose signed slots have width `129`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `0`. -/
theorem compensationVertexCoefficientBlockA11_0_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_0 =
      compensationVertexCoefficientRow 129 (gridLeafA11Block0.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `30 ≤ m < 60` agree with grid
shard `A11_1`, whose signed slots have width `120`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `30`. -/
theorem compensationVertexCoefficientBlockA11_1_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_1 =
      compensationVertexCoefficientRow 120 (gridLeafA11Block1.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `60 ≤ m < 90` agree with grid
shard `A11_2`, whose signed slots have width `116`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `60`. -/
theorem compensationVertexCoefficientBlockA11_2_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_2 =
      compensationVertexCoefficientRow 116 (gridLeafA11Block2.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `90 ≤ m < 120` agree with grid
shard `A11_3`, whose signed slots have width `114`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `90`. -/
theorem compensationVertexCoefficientBlockA11_3_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_3 =
      compensationVertexCoefficientRow 114 (gridLeafA11Block3.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `120 ≤ m < 150` agree with grid
shard `A11_4`, whose signed slots have width `113`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `120`. -/
theorem compensationVertexCoefficientBlockA11_4_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_4 =
      compensationVertexCoefficientRow 113 (gridLeafA11Block4.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `150 ≤ m < 180` agree with grid
shard `A11_5`, whose signed slots have width `112`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `150`. -/
theorem compensationVertexCoefficientBlockA11_5_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_5 =
      compensationVertexCoefficientRow 112 (gridLeafA11Block5.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `180 ≤ m < 210` agree with grid
shard `A11_6`, whose signed slots have width `111`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `180`. -/
theorem compensationVertexCoefficientBlockA11_6_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_6 =
      compensationVertexCoefficientRow 111 (gridLeafA11Block6.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `210 ≤ m < 240` agree with grid
shard `A11_7`, whose signed slots have width `110`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `210`. -/
theorem compensationVertexCoefficientBlockA11_7_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_7 =
      compensationVertexCoefficientRow 110 (gridLeafA11Block7.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `240 ≤ m < 270` agree with grid
shard `A11_8`, whose signed slots have width `109`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `240`. -/
theorem compensationVertexCoefficientBlockA11_8_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_8 =
      compensationVertexCoefficientRow 109 (gridLeafA11Block8.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A11`, stored radial rows `270 ≤ m < 300` agree with grid
shard `A11_9`, whose signed slots have width `107`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `270`. -/
theorem compensationVertexCoefficientBlockA11_9_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_9 =
      compensationVertexCoefficientRow 107 (gridLeafA11Block9.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `0 ≤ m < 30` agree with grid
shard `A12_0`, whose signed slots have width `129`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `0`. -/
theorem compensationVertexCoefficientBlockA12_0_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_0 =
      compensationVertexCoefficientRow 129 (gridLeafA12Block0.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `30 ≤ m < 60` agree with grid
shard `A12_1`, whose signed slots have width `119`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `30`. -/
theorem compensationVertexCoefficientBlockA12_1_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_1 =
      compensationVertexCoefficientRow 119 (gridLeafA12Block1.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `60 ≤ m < 90` agree with grid
shard `A12_2`, whose signed slots have width `114`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `60`. -/
theorem compensationVertexCoefficientBlockA12_2_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_2 =
      compensationVertexCoefficientRow 114 (gridLeafA12Block2.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `90 ≤ m < 120` agree with grid
shard `A12_3`, whose signed slots have width `112`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `90`. -/
theorem compensationVertexCoefficientBlockA12_3_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_3 =
      compensationVertexCoefficientRow 112 (gridLeafA12Block3.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `120 ≤ m < 150` agree with grid
shard `A12_4`, whose signed slots have width `111`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `120`. -/
theorem compensationVertexCoefficientBlockA12_4_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_4 =
      compensationVertexCoefficientRow 111 (gridLeafA12Block4.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `150 ≤ m < 180` agree with grid
shard `A12_5`, whose signed slots have width `110`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `150`. -/
theorem compensationVertexCoefficientBlockA12_5_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_5 =
      compensationVertexCoefficientRow 110 (gridLeafA12Block5.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `180 ≤ m < 210` agree with grid
shard `A12_6`, whose signed slots have width `109`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `180`. -/
theorem compensationVertexCoefficientBlockA12_6_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_6 =
      compensationVertexCoefficientRow 109 (gridLeafA12Block6.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `210 ≤ m < 240` agree with grid
shard `A12_7`, whose signed slots have width `108`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `210`. -/
theorem compensationVertexCoefficientBlockA12_7_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_7 =
      compensationVertexCoefficientRow 108 (gridLeafA12Block7.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `240 ≤ m < 270` agree with grid
shard `A12_8`, whose signed slots have width `107`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `240`. -/
theorem compensationVertexCoefficientBlockA12_8_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_8 =
      compensationVertexCoefficientRow 107 (gridLeafA12Block8.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A12`, stored radial rows `270 ≤ m < 300` agree with grid
shard `A12_9`, whose signed slots have width `105`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `270`. -/
theorem compensationVertexCoefficientBlockA12_9_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_9 =
      compensationVertexCoefficientRow 105 (gridLeafA12Block9.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `0 ≤ m < 30` agree with grid
shard `A13_0`, whose signed slots have width `125`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `0`. -/
theorem compensationVertexCoefficientBlockA13_0_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_0 =
      compensationVertexCoefficientRow 125 (gridLeafA13Block0.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `30 ≤ m < 60` agree with grid
shard `A13_1`, whose signed slots have width `118`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `30`. -/
theorem compensationVertexCoefficientBlockA13_1_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_1 =
      compensationVertexCoefficientRow 118 (gridLeafA13Block1.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `60 ≤ m < 90` agree with grid
shard `A13_2`, whose signed slots have width `116`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `60`. -/
theorem compensationVertexCoefficientBlockA13_2_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_2 =
      compensationVertexCoefficientRow 116 (gridLeafA13Block2.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `90 ≤ m < 120` agree with grid
shard `A13_3`, whose signed slots have width `114`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `90`. -/
theorem compensationVertexCoefficientBlockA13_3_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_3 =
      compensationVertexCoefficientRow 114 (gridLeafA13Block3.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `120 ≤ m < 150` agree with grid
shard `A13_4`, whose signed slots have width `112`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `120`. -/
theorem compensationVertexCoefficientBlockA13_4_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_4 =
      compensationVertexCoefficientRow 112 (gridLeafA13Block4.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `150 ≤ m < 180` agree with grid
shard `A13_5`, whose signed slots have width `111`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `150`. -/
theorem compensationVertexCoefficientBlockA13_5_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_5 =
      compensationVertexCoefficientRow 111 (gridLeafA13Block5.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `180 ≤ m < 210` agree with grid
shard `A13_6`, whose signed slots have width `110`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `180`. -/
theorem compensationVertexCoefficientBlockA13_6_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_6 =
      compensationVertexCoefficientRow 110 (gridLeafA13Block6.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `210 ≤ m < 240` agree with grid
shard `A13_7`, whose signed slots have width `108`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `210`. -/
theorem compensationVertexCoefficientBlockA13_7_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_7 =
      compensationVertexCoefficientRow 108 (gridLeafA13Block7.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `240 ≤ m < 270` agree with grid
shard `A13_8`, whose signed slots have width `107`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `240`. -/
theorem compensationVertexCoefficientBlockA13_8_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_8 =
      compensationVertexCoefficientRow 107 (gridLeafA13Block8.getNat r.val) := by
  cega [fast, batch := 30]

/-- For entry `A13`, stored radial rows `270 ≤ m < 300` agree with grid
shard `A13_9`, whose signed slots have width `106`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `270`. -/
theorem compensationVertexCoefficientBlockA13_9_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_9 =
      compensationVertexCoefficientRow 106 (gridLeafA13Block9.getNat r.val) := by
  cega [fast, batch := 30]

end NavierStokes.SpectralProfile
