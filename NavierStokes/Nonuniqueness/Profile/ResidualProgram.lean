/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualFactorBounds
public import NavierStokes.Nonuniqueness.Profile.ResidualFactorModes
public import NavierStokes.Nonuniqueness.Profile.ThetaNodeRowTablesCos
public import NavierStokes.Nonuniqueness.Profile.ThetaNodeRowTablesSin

/-!
# The per-row program of the residual rule

At the `β` node `j` the program evaluates each of the 26 factors of the node formula at the
613 nodes in `θ` as one packed number (`residualFactorRow`): the parameters of the three-stage
sum `factorRow` are selected by the factor index (`residualFactorSpec`), the `β` coefficients
are read from the stored trigonometric words, the data rows are those of the candidate and the
conversion and node rows are the stored `θ` tables. The definition names the first two stages of
a factor by the first factor that has them, so that the kernel forms the 14 different first and
the 16 different second stages once in a row check, and `residualFactorRow_def` states it as
`factorRow` on the parameters of the factor. Every slot of the result is within
`2 ^ -156` of the factor table of the data arrays evaluated with the stored modes in `β` and
`θ` (`abs_approxEval_sub_residualFactorRow_0` to `_25`). The statements hold for every number
of modes `M < 2 ^ 14` with `(M + 1) (2M + 1)^2 2^63 < 2^98`, every `β` node count and every data
rows whose slots are bounded by `2 ^ 125` (`PackedRows`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig

/-- The coefficient array of `M'` packed data rows of 150 slots of width 224 over `2 ^ 120`. -/
def rowArray (M' : ℕ) (row : ℕ → ℕ) (m : Fin M') (l : Fin 150) : ℚ :=
  (signedSlot 224 l (row m) : ℚ) / 2 ^ 120

/-- The real residual coefficient array is the signed 224-bit row decoding divided by `2^120`. -/
theorem cast_rowArray {M' : ℕ} {row : ℕ → ℕ} (m : Fin M') (l : Fin 150) :
    ((rowArray M' row m l : ℚ) : ℝ) = (signedSlot 224 l (row m) : ℝ) / 2 ^ 120 := by
  simp [rowArray]

/-- `M'` packed data rows of 150 slots of width 224, with slots bounded by `2 ^ 125`. -/
def PackedRows (M' : ℕ) (row : ℕ → ℕ) : Prop :=
  (∀ m < M', row m < 2 ^ (224 * 150)) ∧
    ∀ m < M', ∀ l < 150, (signedSlot 224 l (row m)).natAbs ≤ 2 ^ 125

/-- The rows `thetaConvRow` below `150` as an array, for compiled code. -/
def thetaConvRowArray : Array ℕ :=
  Array.ofFn (n := 150) fun i ↦ thetaConvRow i

/-- `thetaConvRow` read from the array below `150`. -/
def thetaConvRowFast (i : ℕ) : ℕ :=
  if h : i < thetaConvRowArray.size then thetaConvRowArray[i]
  else thetaConvRow i

/-- Compiled code reads `thetaConvRow` from the array; kernel checks are unchanged. -/
@[csimp] theorem thetaConvRow_eq_thetaConvRowFast :
    @thetaConvRow = @thetaConvRowFast := by
  funext i
  unfold thetaConvRowFast
  split_ifs with h
  · simp [thetaConvRowArray]
  · rfl

/-- The rows `quotientConversionRow150` below `150` as an array, for compiled code. -/
def quotientConversionRow150Array : Array ℕ :=
  Array.ofFn (n := 150) fun i ↦ quotientConversionRow150 i

/-- `quotientConversionRow150` read from the array below `150`. -/
def quotientConversionRow150Fast (i : ℕ) : ℕ :=
  if h : i < quotientConversionRow150Array.size then quotientConversionRow150Array[i]
  else quotientConversionRow150 i

/-- Compiled code reads `quotientConversionRow150` from the array; kernel checks are unchanged. -/
@[csimp] theorem quotientConversionRow150_eq_quotientConversionRow150Fast :
    @quotientConversionRow150 = @quotientConversionRow150Fast := by
  funext i
  unfold quotientConversionRow150Fast
  split_ifs with h
  · simp [quotientConversionRow150Array]
  · rfl

/-- The rows `thetaSwirlRow` below `150` as an array, for compiled code. -/
def thetaSwirlRowArray : Array ℕ :=
  Array.ofFn (n := 150) fun i ↦ thetaSwirlRow i

/-- `thetaSwirlRow` read from the array below `150`. -/
def thetaSwirlRowFast (i : ℕ) : ℕ :=
  if h : i < thetaSwirlRowArray.size then thetaSwirlRowArray[i]
  else thetaSwirlRow i

/-- Compiled code reads `thetaSwirlRow` from the array; kernel checks are unchanged. -/
@[csimp] theorem thetaSwirlRow_eq_thetaSwirlRowFast :
    @thetaSwirlRow = @thetaSwirlRowFast := by
  funext i
  unfold thetaSwirlRowFast
  split_ifs with h
  · simp [thetaSwirlRowArray]
  · rfl

/-- The rows `thetaIdentityRow` below `150` as an array, for compiled code. -/
def thetaIdentityRowArray : Array ℕ :=
  Array.ofFn (n := 150) fun i ↦ thetaIdentityRow i

/-- `thetaIdentityRow` read from the array below `150`. -/
def thetaIdentityRowFast (i : ℕ) : ℕ :=
  if h : i < thetaIdentityRowArray.size then thetaIdentityRowArray[i]
  else thetaIdentityRow i

/-- Compiled code reads `thetaIdentityRow` from the array; kernel checks are unchanged. -/
@[csimp] theorem thetaIdentityRow_eq_thetaIdentityRowFast :
    @thetaIdentityRow = @thetaIdentityRowFast := by
  funext i
  unfold thetaIdentityRowFast
  split_ifs with h
  · simp [thetaIdentityRowArray]
  · rfl

/-- A product stays below a strict bound when its first natural factor decreases from `M+1` to
`M`. -/
theorem mul_lt_of_succ_mul_lt {M R K : ℕ} (h : (M + 1) * R < K) : M * R < K :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ M)) h

/-- The parameters of the packed evaluation (`factorRow`) of one factor: the number of data
rows, the `β` coefficients, the data rows, the width, count and rows of the conversion stage, its
shift, the two integer factors of the third stage and its node rows. -/
structure FactorSpec where
  /-- The number of data rows. -/
  rows : ℕ
  /-- The `β` coefficients of the data rows, biased by `betaBias`. -/
  coef : ℕ → ℕ
  /-- The data rows. -/
  data : ℕ → ℕ
  /-- The slot width of the conversion stage. -/
  width : ℕ
  /-- The number of slots of the conversion rows. -/
  count : ℕ
  /-- The conversion rows. -/
  conv : ℕ → ℕ
  /-- The shift after the conversion stage. -/
  shift : ℕ
  /-- The first integer factor of the third stage: node row `k` is weighted by `cp k - cn k`. -/
  cp : ℕ → ℕ
  /-- The second integer factor of the third stage, subtracted from `cp`. -/
  cn : ℕ → ℕ
  /-- The node rows of the third stage. -/
  node : ℕ → ℕ

/-- The parameters of the factor `t` (in the order of the node formula) at the `β` row `j`. -/
def residualFactorSpec (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) :
    FactorSpec :=
  match t with
  | 0 => ⟨M, betaCoefSin N M lit j, radRow, 840, 151, thetaConvRow, 600,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaCosRow (2 * k)⟩
  | 1 => ⟨M, betaCoefDCos N M lit j, radRow, 840, 151, thetaConvRow, 600,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaCosRow (2 * k)⟩
  | 2 => ⟨M, betaCoefDDSin N M lit j, radRow, 840, 151, thetaConvRow, 600,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaCosRow (2 * k)⟩
  | 3 => ⟨M, betaCoefSin N M lit j, radRow, 840, 151, thetaConvRow, 600,
      fun _ ↦ 0, fun k ↦ 2 * k, fun k ↦ storedThetaSinRow (2 * k)⟩
  | 4 => ⟨M, betaCoefQ N M lit j, radRow, 840, 151, thetaConvRow, 600,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaCosRow (2 * k)⟩
  | 5 => ⟨M, betaCoefQ N M lit j, radRow, 840, 151, thetaConvRow, 600,
      fun _ ↦ 0, fun k ↦ 2 * k, fun k ↦ storedThetaSinRow (2 * k)⟩
  | 6 => ⟨M, betaCoefQ N M lit j, radRow, 856, 150, quotientConversionRow150, 600,
      fun _ ↦ 0, fun _ ↦ 1, fun k ↦ storedThetaCosRow (2 * k + 1)⟩
  | 7 => ⟨M, betaCoefQ N M lit j, radRow, 856, 150, quotientConversionRow150, 600,
      fun k ↦ 2 * k + 1, fun _ ↦ 0, fun k ↦ storedThetaSinRow (2 * k + 1)⟩
  | 8 => ⟨M + 1, betaCoefSin N M lit j, polRow, 840, 151, thetaConvRow, 600,
      fun k ↦ 2 * k, fun _ ↦ 0, fun k ↦ storedThetaSinRow (2 * k)⟩
  | 9 => ⟨M + 1, betaCoefDCos N M lit j, polRow, 840, 151, thetaConvRow, 600,
      fun k ↦ 2 * k, fun _ ↦ 0, fun k ↦ storedThetaSinRow (2 * k)⟩
  | 10 => ⟨M + 1, betaCoefDDSin N M lit j, polRow, 840, 151, thetaConvRow, 600,
      fun k ↦ 2 * k, fun _ ↦ 0, fun k ↦ storedThetaSinRow (2 * k)⟩
  | 11 => ⟨M + 1, betaCoefSin N M lit j, polRow, 840, 151, thetaConvRow, 600,
      fun k ↦ 4 * k ^ 2, fun _ ↦ 0, fun k ↦ storedThetaCosRow (2 * k)⟩
  | 12 => ⟨M + 1, betaCoefQ N M lit j, polRow, 856, 150, quotientConversionRow150, 600,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaCosRow (2 * k + 1)⟩
  | 13 => ⟨M + 1, betaCoefQ N M lit j, polRow, 856, 150, quotientConversionRow150, 600,
      fun _ ↦ 0, fun k ↦ 2 * k + 1, fun k ↦ storedThetaSinRow (2 * k + 1)⟩
  | 14 => ⟨M + 1, betaCoefQ N M lit j, polRow, 856, 150, quotientConversionRow150, 600,
      fun _ ↦ 0, fun k ↦ (2 * k + 1) ^ 2, fun k ↦ storedThetaCosRow (2 * k + 1)⟩
  | 15 => ⟨M, betaCoefSin N M lit j, swRow, 240, 150, thetaIdentityRow, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaSinRow (2 * k + 1)⟩
  | 16 => ⟨M, betaCoefDCos N M lit j, swRow, 240, 150, thetaIdentityRow, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaSinRow (2 * k + 1)⟩
  | 17 => ⟨M, betaCoefDDSin N M lit j, swRow, 240, 150, thetaIdentityRow, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaSinRow (2 * k + 1)⟩
  | 18 => ⟨M, betaCoefSin N M lit j, swRow, 240, 150, thetaIdentityRow, 0,
      fun k ↦ 2 * k + 1, fun _ ↦ 0, fun k ↦ storedThetaCosRow (2 * k + 1)⟩
  | 19 => ⟨M, betaCoefSin N M lit j, swRow, 240, 150, thetaSwirlRow, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaCosRow (2 * k)⟩
  | 20 => ⟨M, betaCoefQ N M lit j, swRow, 240, 150, thetaSwirlRow, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaCosRow (2 * k)⟩
  | 21 => ⟨M, betaCoefQ N M lit j, swRow, 240, 150, thetaSwirlRow, 0,
      fun _ ↦ 0, fun k ↦ 2 * k, fun k ↦ storedThetaSinRow (2 * k)⟩
  | 22 => ⟨M, betaCoefQ N M lit j, swRow, 240, 150, thetaSwirlRow, 0,
      fun _ ↦ 0, fun k ↦ 4 * k ^ 2, fun k ↦ storedThetaCosRow (2 * k)⟩
  | 23 => ⟨M, betaCoefCos N M lit j, prRow, 240, 150, thetaIdentityRow, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaCosRow (2 * k)⟩
  | 24 => ⟨M, betaCoefDSinNeg N M lit j, prRow, 240, 150, thetaIdentityRow, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ storedThetaCosRow (2 * k)⟩
  | 25 => ⟨M, betaCoefCos N M lit j, prRow, 240, 150, thetaIdentityRow, 0,
      fun _ ↦ 0, fun k ↦ 2 * k, fun k ↦ storedThetaSinRow (2 * k)⟩
  | _ => ⟨0, fun _ ↦ 0, fun _ ↦ 0, 0, 0, fun _ ↦ 0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The second stage of `factorRow` on a first-stage row `H` of `q₁` slots of width `w₁`: the
conversion rows `K` (`q₂` slots of width `w₂`) combined with the slots of `H`. -/
def factorRowConv (w₁ q₁ H w₂ q₂ : ℕ) (K : ℕ → ℕ) : ℕ :=
  packedRowCombination w₂ q₂ q₁ (slotBias w₁) (fun l ↦ slot w₁ l H) K

/-- The third stage of `factorRow` on a second-stage row `Y` of `q₂` slots of width `w₂`: the
shift by `e`, then the node rows `G` (`q₃` slots of width `w₃`) with the factors `cp - cn` and the
coefficient bias `α₃`. -/
def factorRowNodes (w₂ q₂ Y e w₃ q₃ α₃ : ℕ) (cp cn G : ℕ → ℕ) : ℕ :=
  packedRowCombination w₃ q₃ q₂ α₃
    (fun k ↦ factorCoefficient α₃ (cp k) (cn k) (2 ^ (w₂ - 1 - e)) (slotShift w₂ e k Y)) G

/-- `factorRow` is its third stage on its second stage on its first stage. -/
theorem factorRow_eq_factorRowNodes (w₁ q₁ n₁ α₁ : ℕ) (R D : ℕ → ℕ) (w₂ q₂ : ℕ) (K : ℕ → ℕ)
    (e w₃ q₃ α₃ : ℕ) (cp cn G : ℕ → ℕ) :
    factorRow w₁ q₁ n₁ α₁ R D w₂ q₂ K e w₃ q₃ α₃ cp cn G =
      factorRowNodes w₂ q₂ (factorRowConv w₁ q₁ (packedRowCombination w₁ q₁ n₁ α₁ R D) w₂ q₂ K)
        e w₃ q₃ α₃ cp cn G := rfl

/-- The first stage of the factor `t` at the `β` row `j`: its data rows combined with its `β`
coefficients, one packed row of 150 slots of width 224. -/
def residualFactorStage (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : ℕ :=
  packedRowCombination 224 150 (residualFactorSpec N M lit radRow polRow swRow prRow j t).rows
    (betaBias M) (residualFactorSpec N M lit radRow polRow swRow prRow j t).coef
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).data

/-- The second stage of the factor `t` on a first-stage row `H`: the conversion rows of `t`
combined with the slots of `H`. -/
def residualFactorConv (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j t H : ℕ) : ℕ :=
  factorRowConv 224 150 H (residualFactorSpec N M lit radRow polRow swRow prRow j t).width
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).count
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).conv

/-- The third stage of the factor `t` on a second-stage row `Y`: the shift of `t`, then its node
rows with its integer factors, one packed row of 613 slots of width 352. -/
def residualFactorNodes (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j t Y : ℕ) : ℕ :=
  factorRowNodes (residualFactorSpec N M lit radRow polRow swRow prRow j t).width
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).count Y
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).shift 352 613 (2 ^ 272)
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).cp
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).cn
    (residualFactorSpec N M lit radRow polRow swRow prRow j t).node

/-- The row of the factor `t` with its first stage read as that of the factor `a` and its second
stage as that of the factor `b` on it. -/
def residualFactorRowVia (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j t b a : ℕ) : ℕ :=
  residualFactorNodes N M lit radRow polRow swRow prRow j t
    (residualFactorConv N M lit radRow polRow swRow prRow j b
      (residualFactorStage N M lit radRow polRow swRow prRow j a))

/-- The packed values at the 613 nodes in `θ` of the factor `t` at the `β` row `j`: `factorRow` on
the parameters of the factor (`residualFactorRow_def`). Factors with the same data rows and `β`
coefficients have the same first stage, and those among them with the same conversion rows have
the same second stage. Each branch names the two stages by the first factor that has them, so
that the stages which several factors share are the same closed terms: the kernel caches
reductions by term and forms each of them once in a row check, 14 first and 16 second stages for
the 26 factors. -/
def residualFactorRow (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : ℕ :=
  match t with
  | 0 => residualFactorRowVia N M lit radRow polRow swRow prRow j 0 0 0
  | 1 => residualFactorRowVia N M lit radRow polRow swRow prRow j 1 1 1
  | 2 => residualFactorRowVia N M lit radRow polRow swRow prRow j 2 2 2
  | 3 => residualFactorRowVia N M lit radRow polRow swRow prRow j 3 0 0
  | 4 => residualFactorRowVia N M lit radRow polRow swRow prRow j 4 4 4
  | 5 => residualFactorRowVia N M lit radRow polRow swRow prRow j 5 4 4
  | 6 => residualFactorRowVia N M lit radRow polRow swRow prRow j 6 6 4
  | 7 => residualFactorRowVia N M lit radRow polRow swRow prRow j 7 6 4
  | 8 => residualFactorRowVia N M lit radRow polRow swRow prRow j 8 8 8
  | 9 => residualFactorRowVia N M lit radRow polRow swRow prRow j 9 9 9
  | 10 => residualFactorRowVia N M lit radRow polRow swRow prRow j 10 10 10
  | 11 => residualFactorRowVia N M lit radRow polRow swRow prRow j 11 8 8
  | 12 => residualFactorRowVia N M lit radRow polRow swRow prRow j 12 12 12
  | 13 => residualFactorRowVia N M lit radRow polRow swRow prRow j 13 12 12
  | 14 => residualFactorRowVia N M lit radRow polRow swRow prRow j 14 12 12
  | 15 => residualFactorRowVia N M lit radRow polRow swRow prRow j 15 15 15
  | 16 => residualFactorRowVia N M lit radRow polRow swRow prRow j 16 16 16
  | 17 => residualFactorRowVia N M lit radRow polRow swRow prRow j 17 17 17
  | 18 => residualFactorRowVia N M lit radRow polRow swRow prRow j 18 15 15
  | 19 => residualFactorRowVia N M lit radRow polRow swRow prRow j 19 19 15
  | 20 => residualFactorRowVia N M lit radRow polRow swRow prRow j 20 20 20
  | 21 => residualFactorRowVia N M lit radRow polRow swRow prRow j 21 20 20
  | 22 => residualFactorRowVia N M lit radRow polRow swRow prRow j 22 20 20
  | 23 => residualFactorRowVia N M lit radRow polRow swRow prRow j 23 23 23
  | 24 => residualFactorRowVia N M lit radRow polRow swRow prRow j 24 24 24
  | 25 => residualFactorRowVia N M lit radRow polRow swRow prRow j 25 23 23
  | _ => residualFactorRowVia N M lit radRow polRow swRow prRow j t t t

/-- `residualFactorRow` is `factorRow` on the parameters of the factor, for every factor index:
the stages that a branch of the definition names are those of the factor itself. -/
theorem residualFactorRow_def (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j t =
      factorRow 224 150 (residualFactorSpec N M lit radRow polRow swRow prRow j t).rows (betaBias M)
        (residualFactorSpec N M lit radRow polRow swRow prRow j t).coef
        (residualFactorSpec N M lit radRow polRow swRow prRow j t).data
        (residualFactorSpec N M lit radRow polRow swRow prRow j t).width
        (residualFactorSpec N M lit radRow polRow swRow prRow j t).count
        (residualFactorSpec N M lit radRow polRow swRow prRow j t).conv
        (residualFactorSpec N M lit radRow polRow swRow prRow j t).shift 352 613 (2 ^ 272)
        (residualFactorSpec N M lit radRow polRow swRow prRow j t).cp
        (residualFactorSpec N M lit radRow polRow swRow prRow j t).cn
        (residualFactorSpec N M lit radRow polRow swRow prRow j t).node := by
  unfold residualFactorRow
  split <;> exact (factorRow_eq_factorRowNodes ..).symm

/-- Factor 0 selects radial sine coefficients, the 151-term radial conversion and even cosine nodes;
the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_0 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 0 =
      factorRow 224 150 M (betaBias M) (betaCoefSin N M lit j) radRow 840 151
      thetaConvRow 600 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 1 selects radial first β-derivative coefficients, the 151-term radial conversion and even
cosine nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_1 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 1 =
      factorRow 224 150 M (betaBias M) (betaCoefDCos N M lit j) radRow 840 151
      thetaConvRow 600 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 2 selects radial second β-derivative coefficients, the 151-term radial conversion and
even cosine nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_2 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 2 =
      factorRow 224 150 M (betaBias M) (betaCoefDDSin N M lit j) radRow 840 151
      thetaConvRow 600 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 3 selects radial sine coefficients and negative `2k` angular weights at even sine nodes;
the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_3 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 3 =
      factorRow 224 150 M (betaBias M) (betaCoefSin N M lit j) radRow 840 151
      thetaConvRow 600 352 613 (2 ^ 272) (fun _ ↦ 0) (fun k ↦ 2 * k)
      (fun k ↦ slot (352 * 613) (2 * k) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- Factor 4 selects radial quotient β coefficients, the 151-term radial conversion and even cosine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_4 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 4 =
      factorRow 224 150 M (betaBias M) (betaCoefQ N M lit j) radRow 840 151
      thetaConvRow 600 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 5 selects radial quotient β coefficients and negative `2k` angular weights at even sine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_5 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 5 =
      factorRow 224 150 M (betaBias M) (betaCoefQ N M lit j) radRow 840 151
      thetaConvRow 600 352 613 (2 ^ 272) (fun _ ↦ 0) (fun k ↦ 2 * k)
      (fun k ↦ slot (352 * 613) (2 * k) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- Factor 6 selects radial quotient β coefficients and negative quotient-conversion weights at odd
cosine nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_6 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 6 =
      factorRow 224 150 M (betaBias M) (betaCoefQ N M lit j) radRow 856 150
      quotientConversionRow150 600 352 613 (2 ^ 272) (fun _ ↦ 0) (fun _ ↦ 1)
      (fun k ↦ slot (352 * 613) (2 * k + 1) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 7 selects radial quotient β coefficients and positive `2k+1` quotient-conversion weights
at odd sine nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_7 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 7 =
      factorRow 224 150 M (betaBias M) (betaCoefQ N M lit j) radRow 856 150
      quotientConversionRow150 600 352 613 (2 ^ 272) (fun k ↦ 2 * k + 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k + 1) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- Factor 8 selects the extra-row polar sine coefficients and `2k` angular weights at even sine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_8 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 8 =
      factorRow 224 150 (M + 1) (betaBias M) (betaCoefSin N M lit j) polRow 840 151
      thetaConvRow 600 352 613 (2 ^ 272) (fun k ↦ 2 * k) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- Factor 9 selects the extra-row polar first β derivative and `2k` angular weights at even sine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_9 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 9 =
      factorRow 224 150 (M + 1) (betaBias M) (betaCoefDCos N M lit j) polRow 840 151
      thetaConvRow 600 352 613 (2 ^ 272) (fun k ↦ 2 * k) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- Factor 10 selects the extra-row polar second β derivative and `2k` angular weights at even sine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_10 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 10 =
      factorRow 224 150 (M + 1) (betaBias M) (betaCoefDDSin N M lit j) polRow 840 151
      thetaConvRow 600 352 613 (2 ^ 272) (fun k ↦ 2 * k) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- Factor 11 selects the extra-row polar sine coefficients and `4k²` angular weights at even cosine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_11 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 11 =
      factorRow 224 150 (M + 1) (betaBias M) (betaCoefSin N M lit j) polRow 840 151
      thetaConvRow 600 352 613 (2 ^ 272) (fun k ↦ 4 * k ^ 2) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 12 selects the extra-row polar quotient β coefficients and positive quotient-conversion
weights at odd cosine nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_12 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 12 =
      factorRow 224 150 (M + 1) (betaBias M) (betaCoefQ N M lit j) polRow 856 150
      quotientConversionRow150 600 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k + 1) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 13 selects the extra-row polar quotient β coefficients and negative `2k+1`
quotient-conversion weights at odd sine nodes; the resulting row contains 613 θ-node slots of width
352. -/
theorem residualFactorRow_13 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 13 =
      factorRow 224 150 (M + 1) (betaBias M) (betaCoefQ N M lit j) polRow 856 150
      quotientConversionRow150 600 352 613 (2 ^ 272) (fun _ ↦ 0) (fun k ↦ 2 * k + 1)
      (fun k ↦ slot (352 * 613) (2 * k + 1) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- Factor 14 selects the extra-row polar quotient β coefficients and negative `(2k+1)²`
quotient-conversion weights at odd cosine nodes; the resulting row contains 613 θ-node slots of
width 352. -/
theorem residualFactorRow_14 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 14 =
      factorRow 224 150 (M + 1) (betaBias M) (betaCoefQ N M lit j) polRow 856 150
      quotientConversionRow150 600 352 613 (2 ^ 272) (fun _ ↦ 0) (fun k ↦ (2 * k + 1) ^ 2)
      (fun k ↦ slot (352 * 613) (2 * k + 1) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 15 selects swirl sine coefficients and identity conversion at odd sine nodes; the
resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_15 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 15 =
      factorRow 224 150 M (betaBias M) (betaCoefSin N M lit j) swRow 240 150
      thetaIdentityRow 0 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k + 1) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- Factor 16 selects swirl first β-derivative coefficients and identity conversion at odd sine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_16 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 16 =
      factorRow 224 150 M (betaBias M) (betaCoefDCos N M lit j) swRow 240 150
      thetaIdentityRow 0 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k + 1) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- Factor 17 selects swirl second β-derivative coefficients and identity conversion at odd sine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_17 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 17 =
      factorRow 224 150 M (betaBias M) (betaCoefDDSin N M lit j) swRow 240 150
      thetaIdentityRow 0 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k + 1) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- Factor 18 selects swirl sine coefficients and `2k+1` derivative weights at odd cosine nodes; the
resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_18 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 18 =
      factorRow 224 150 M (betaBias M) (betaCoefSin N M lit j) swRow 240 150
      thetaIdentityRow 0 352 613 (2 ^ 272) (fun k ↦ 2 * k + 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k + 1) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 19 selects swirl sine coefficients and the sine-quotient conversion at even cosine nodes;
the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_19 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 19 =
      factorRow 224 150 M (betaBias M) (betaCoefSin N M lit j) swRow 240 150
      thetaSwirlRow 0 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 20 selects swirl quotient β coefficients and the sine-quotient conversion at even cosine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_20 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 20 =
      factorRow 224 150 M (betaBias M) (betaCoefQ N M lit j) swRow 240 150
      thetaSwirlRow 0 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 21 selects swirl quotient β coefficients and negative `2k` quotient weights at even sine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_21 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 21 =
      factorRow 224 150 M (betaBias M) (betaCoefQ N M lit j) swRow 240 150
      thetaSwirlRow 0 352 613 (2 ^ 272) (fun _ ↦ 0) (fun k ↦ 2 * k)
      (fun k ↦ slot (352 * 613) (2 * k) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- Factor 22 selects swirl quotient β coefficients and negative `4k²` quotient weights at even
cosine nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_22 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 22 =
      factorRow 224 150 M (betaBias M) (betaCoefQ N M lit j) swRow 240 150
      thetaSwirlRow 0 352 613 (2 ^ 272) (fun _ ↦ 0) (fun k ↦ 4 * k ^ 2)
      (fun k ↦ slot (352 * 613) (2 * k) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 23 selects pressure cosine coefficients and identity conversion at even cosine nodes; the
resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_23 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 23 =
      factorRow 224 150 M (betaBias M) (betaCoefCos N M lit j) prRow 240 150
      thetaIdentityRow 0 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 24 selects pressure β-derivative coefficients and identity conversion at even cosine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_24 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 24 =
      factorRow 224 150 M (betaBias M) (betaCoefDSinNeg N M lit j) prRow 240 150
      thetaIdentityRow 0 352 613 (2 ^ 272) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ slot (352 * 613) (2 * k) thetaCosLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaCosRow_eq]

/-- Factor 25 selects pressure cosine coefficients and negative `2k` derivative weights at even sine
nodes; the resulting row contains 613 θ-node slots of width 352. -/
theorem residualFactorRow_25 (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j 25 =
      factorRow 224 150 M (betaBias M) (betaCoefCos N M lit j) prRow 240 150
      thetaIdentityRow 0 352 613 (2 ^ 272) (fun _ ↦ 0) (fun k ↦ 2 * k)
      (fun k ↦ slot (352 * 613) (2 * k) thetaSinLiteral) := by
  simp only [residualFactorRow_def, residualFactorSpec, storedThetaSinRow_eq]

/-- The factors whose `β` coefficients are the quotients by `sin β`. -/
def residualFactorIsQ (t : ℕ) : Bool :=
  [4, 5, 6, 7, 12, 13, 14, 20, 21, 22].contains t

/-- The factor row `t` with the quotient coefficients read from a given prefix row `P`. -/
@[noinline] def residualFactorRowOfPrefix (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ)
    (j t P : ℕ) : ℕ :=
  let s := residualFactorSpec N M lit radRow polRow swRow prRow j t
  factorRow 224 150 s.rows (betaBias M)
    (if residualFactorIsQ t then betaCoefQOfPrefix M P else s.coef) s.data s.width s.count
    s.conv s.shift 352 613 (2 ^ 272) s.cp s.cn s.node

/-- `residualFactorRow` with the prefix row of the quotient coefficients computed once and
passed as a value, for compiled code. -/
def residualFactorRowFast (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : ℕ :=
  residualFactorRowOfPrefix N M lit radRow polRow swRow prRow j t
    (if residualFactorIsQ t then betaQuotientPrefix N M lit j else 0)

/-- Compiled code evaluates `residualFactorRow` as `residualFactorRowFast`; proofs and kernel
checks are unchanged. -/
@[csimp] theorem residualFactorRow_eq_residualFactorRowFast :
    @residualFactorRow = @residualFactorRowFast := by
  funext N M lit radRow polRow swRow prRow j t
  rw [residualFactorRow_def]
  unfold residualFactorRowFast residualFactorRowOfPrefix
  split_ifs with h
  · have ht : t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 20 ∨ t = 21 ∨
        t = 22 := by simpa [residualFactorIsQ] using h
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 0 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_0 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |(radialTable (rowArray M radRow)).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 0) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_0]
  refine abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefSin_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_radial (rowArray M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_radialId l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_rowArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 1 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_1 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((radialTable (rowArray M radRow)).dβ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 1) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_1]
  refine abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefDCos_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_dβ_radial (rowArray M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_radialId l hn
  simp only at hθ
  have hβ := betaCoefDCos_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_rowArray, hθ, show derivModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefDCos N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 2 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_2 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((radialTable (rowArray M radRow)).dβ.dβ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 2) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_2]
  refine abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefDDSin_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_dβ_dβ_radial (rowArray M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_radialId l hn
  simp only at hθ
  have hβ := betaCoefDDSin_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_rowArray, hθ, show derivModes (derivModes (betaModesOf N lit j)) 1 (2 * ↑m + 1) =
    ((betaCoefDDSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 3 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_3 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((radialTable (rowArray M radRow)).dθ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 3) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_3]
  refine abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefSin_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by omega))
  rw [approxEval_dθ_radial (rowArray M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_radialDθ l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_rowArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 4 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_4 {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |(divSinβ (radialTable (rowArray M radRow))).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 4) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_4]
  refine abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_divSinβ_radial (rowArray M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_radialId l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_rowArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 5 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_5 {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((divSinβ (radialTable (rowArray M radRow))).dθ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 5) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_5]
  refine abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by omega))
  rw [approxEval_dθ_divSinβ_radial (rowArray M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_radialDθ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_rowArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 6 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_6 {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |(divSinθ (divSinβ (radialTable (rowArray M radRow))).dθ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 6) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_6]
  refine abs_sub_factorRow_qcn_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_radialDθDivSinβθ (rowArray M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_radialQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_rowArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 7 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_7 {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((divSinθ (divSinβ (radialTable (rowArray M radRow))).dθ).dθ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 7) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_7]
  refine abs_sub_factorRow_qcn_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by omega) (by norm_num))
  rw [approxEval_dθ_radialDθDivSinβθ (rowArray M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_radialDθQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_rowArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 8 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_8 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hpol : PackedRows (M + 1) polRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |(polarTable (rowArray (M + 1) polRow)).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 8) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_8]
  refine abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefSin_sub_le j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by omega) (by norm_num))
  rw [approxEval_polar (rowArray (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_polarId l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_rowArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 9 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_9 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hpol : PackedRows (M + 1) polRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((polarTable (rowArray (M + 1) polRow)).dβ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 9) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_9]
  refine abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefDCos_sub_le (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by omega) (by norm_num))
  rw [approxEval_dβ_polar (rowArray (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_polarId l hn
  simp only at hθ
  have hβ := betaCoefDCos_sub (N := N) (lit := lit) (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_rowArray, hθ, show derivModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefDCos N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 10 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_10 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hpol : PackedRows (M + 1) polRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((polarTable (rowArray (M + 1) polRow)).dβ.dβ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 10) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_10]
  refine abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefDDSin_sub_le (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by omega) (by norm_num))
  rw [approxEval_dβ_dβ_polar (rowArray (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_polarId l hn
  simp only at hθ
  have hβ := betaCoefDDSin_sub (N := N) (lit := lit) (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_rowArray, hθ, show derivModes (derivModes (betaModesOf N lit j)) 1 (2 * ↑m + 1) =
    ((betaCoefDDSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 11 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_11 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hpol : PackedRows (M + 1) polRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((polarTable (rowArray (M + 1) polRow)).dθ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 11) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_11]
  refine abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefSin_sub_le j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by nlinarith) (by norm_num))
  rw [approxEval_dθ_polar (rowArray (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_polarDθ l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_rowArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 12 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_12 {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hpol : PackedRows (M + 1) polRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |(divSinθ (divSinβ (polarTable (rowArray (M + 1) polRow)))).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 12) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_12]
  refine abs_sub_factorRow_qcn_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_polarDivSinβθ (rowArray (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_polarQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_rowArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 13 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_13 {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hpol : PackedRows (M + 1) polRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((divSinθ (divSinβ (polarTable (rowArray (M + 1) polRow)))).dθ).approxEval
        (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 13) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_13]
  refine abs_sub_factorRow_qcn_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by omega))
  rw [approxEval_dθ_polarDivSinβθ (rowArray (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_polarDθQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_rowArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 14 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_14 {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hpol : PackedRows (M + 1) polRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((divSinθ (divSinβ (polarTable (rowArray (M + 1) polRow)))).dθ.dθ).approxEval
        (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 14) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_14]
  refine abs_sub_factorRow_qcn_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by nlinarith))
  rw [approxEval_dθ_dθ_polarDivSinβθ (rowArray (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_polarDθDθQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_rowArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 15 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_15 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hsw : PackedRows M swRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |(swirlTable (rowArray M swRow)).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 15) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_15]
  refine abs_sub_factorRow_id_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefSin_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_swirl (rowArray M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_swirlId l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_rowArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 16 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_16 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hsw : PackedRows M swRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((swirlTable (rowArray M swRow)).dβ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 16) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_16]
  refine abs_sub_factorRow_id_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefDCos_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_dβ_swirl (rowArray M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_swirlId l hn
  simp only at hθ
  have hβ := betaCoefDCos_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_rowArray, hθ, show derivModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefDCos N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 17 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_17 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hsw : PackedRows M swRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((swirlTable (rowArray M swRow)).dβ.dβ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 17) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_17]
  refine abs_sub_factorRow_id_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefDDSin_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_dβ_dβ_swirl (rowArray M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_swirlId l hn
  simp only at hθ
  have hβ := betaCoefDDSin_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_rowArray, hθ, show derivModes (derivModes (betaModesOf N lit j)) 1 (2 * ↑m + 1) =
    ((betaCoefDDSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 18 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_18 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hsw : PackedRows M swRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((swirlTable (rowArray M swRow)).dθ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 18) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_18]
  refine abs_sub_factorRow_id_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefSin_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by omega) (by norm_num))
  rw [approxEval_dθ_swirl (rowArray M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_swirlDθ l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_rowArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 19 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_19 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hsw : PackedRows M swRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |(divSinθ (swirlTable (rowArray M swRow))).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 19) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_19]
  refine abs_sub_factorRow_swq_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefSin_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_swirlDivSinθ (rowArray M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_swirlQ l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_rowArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 20 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_20 {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hsw : PackedRows M swRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |(divSinθ (divSinβ (swirlTable (rowArray M swRow)))).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 20) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_20]
  refine abs_sub_factorRow_swq_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_swirlDivSinβθ (rowArray M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_swirlQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_rowArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 21 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_21 {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hsw : PackedRows M swRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((divSinθ (divSinβ (swirlTable (rowArray M swRow)))).dθ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 21) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_21]
  refine abs_sub_factorRow_swq_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by omega))
  rw [approxEval_dθ_swirlDivSinβθ (rowArray M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_swirlDθQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_rowArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 22 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_22 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hsw : PackedRows M swRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((divSinθ (divSinβ (swirlTable (rowArray M swRow)))).dθ.dθ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 22) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  -- `M ≥ 2 ^ 14` would make the left side of `hRb` at least `2 ^ 107`.
  have hM : M < 2 ^ 14 := by
    by_contra h
    have h1 : 2 ^ 14 ≤ M + 1 := by have := not_lt.1 h; omega
    have h2 : 2 ^ 30 ≤ (2 * M + 1) ^ 2 :=
      calc 2 ^ 30 = (2 ^ 15) ^ 2 := by norm_num
        _ ≤ (2 * M + 1) ^ 2 := Nat.pow_le_pow_left (by have := not_lt.1 h; omega) 2
    have h3 : 2 ^ 14 * (2 ^ 30 * 2 ^ 63) ≤ (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
    exact absurd hRb (not_lt.2 (le_trans (by norm_num) h3))
  rw [residualFactorRow_22]
  refine abs_sub_factorRow_swq_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by nlinarith))
  rw [approxEval_dθ_dθ_swirlDivSinβθ (rowArray M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_swirlDθDθQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_rowArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 23 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_23 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hpr : PackedRows M prRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |(pressureTable (rowArray M prRow)).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 23) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_23]
  refine abs_sub_factorRow_id_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpr.1 hpr.2
    (fun m hm ↦ natAbs_betaCoefCos_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_pressure (rowArray M prRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_pressureId l hn
  simp only at hθ
  have hβ := betaCoefCos_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_rowArray, hθ, show betaModesOf N lit j 0 (2 * ↑m + 1) =
    ((betaCoefCos N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 24 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_24 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hpr : PackedRows M prRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((pressureTable (rowArray M prRow)).dβ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 24) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_24]
  refine abs_sub_factorRow_id_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpr.1 hpr.2
    (fun m hm ↦ natAbs_betaCoefDSinNeg_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by norm_num))
  rw [approxEval_dβ_pressure (rowArray M prRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_pressureId l hn
  simp only at hθ
  have hβ := betaCoefDSinNeg_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_rowArray, hθ, show derivModes (betaModesOf N lit j) 0 (2 * ↑m + 1) =
    ((betaCoefDSinNeg N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The packed row of factor 25 is within `2 ^ -156` of its table with replaced modes. -/
theorem abs_approxEval_sub_residualFactorRow_25 {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hpr : PackedRows M prRow) (j : ℕ) {n : ℕ} (hn : n < 613) :
    |((pressureTable (rowArray M prRow)).dθ).approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j 25) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  rw [residualFactorRow_25]
  refine abs_sub_factorRow_id_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpr.1 hpr.2
    (fun m hm ↦ natAbs_betaCoefCos_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (by norm_num) (by omega))
  rw [approxEval_dθ_pressure (rowArray M prRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := thetaForm_pressureDθ l hn
  simp only at hθ
  have hβ := betaCoefCos_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_rowArray, hθ, show betaModesOf N lit j 0 (2 * ↑m + 1) =
    ((betaCoefCos N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

end NavierStokes.SpectralProfile
