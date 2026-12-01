/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QTables.QBudget
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EntryError
public meta import NavierStokes.Nonuniqueness.Ball.QTables.QBudget

/-!
# Coefficient budgets of the Gram integrand

The derivative bounds of the Gram integrand weight the radial modes `m`, `m'` of two
compensation entries with their rates. For every radial mode `m` the table `gramQTable` holds a
budget `qₘ ≥ ∑ₙ |qₛₘₙ|` common to the six stored entries `s`, in units of `2 ^ (-40)`, checked
against the absolute row sums of the grid numerators (`gramQTable_check`,
`sum_abs_publishedCompensation_coefficient_le`).

With `π < 3927 / 1250` the rate `201 / 32 + (2m + 2) π / 64` is below `x_m / 40000` for the
natural number `x_m = 251250 + 3927 (m + 1)`. The double sums of the derivative bounds with base
rate `201 / 16 = 2 / 32 + 2 · 25 / 4` are therefore at most the natural sums
`∑ₘ ∑ₘ' qₘ qₘ' (x_m + x_m') ^ e` over `2 ^ 80 · 40000 ^ e` (`gramWeight_le`), which the kernel
evaluates by two loops over the table: at most `1.7 · 10 ^ 109` for `e = 64` and `2400` for
`e = 1` (`gramWeight_64_le`, `gramWeight_one_le`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics NavierStokes.SpectralProfile Finset

/-! ### Loops over a literal table -/

/-- The sum `f m t₀ + f (m + 1) t₁ + ⋯` over the entries `t₀, t₁, …` of a list, by `List.rec`
with natural addition. -/
def tableSum (f : ℕ → ℕ → ℕ) (T : List ℕ) (m : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0)
    (fun t _ ih m ↦ Nat.add (f m t) (ih (Nat.succ m))) T m

/-- One step of `tableSum`. -/
theorem tableSum_cons (f : ℕ → ℕ → ℕ) (t : ℕ) (T : List ℕ) (m : ℕ) :
    tableSum f (t :: T) m = f m t + tableSum f T (m + 1) := rfl

/-- `tableSum f T m = ∑_{j < |T|} f (m + j) T_j`. -/
theorem tableSum_eq (f : ℕ → ℕ → ℕ) (T : List ℕ) (m : ℕ) :
    tableSum f T m = ∑ j ∈ range T.length, f (m + j) (T.getD j 0) := by
  induction T generalizing m with
  | nil => rfl
  | cons t T ih =>
    rw [tableSum_cons, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm (f m t)]
    refine congrArg₂ _ (sum_congr rfl fun j _ ↦ ?_) rfl
    rw [show m + (j + 1) = m + 1 + j by ring]

/-- The test `p m t₀ && p (m + 1) t₁ && ⋯` over the entries of a list. -/
def tableAll (p : ℕ → ℕ → Bool) (T : List ℕ) (m : ℕ) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
    (fun t _ ih m ↦ p m t && ih (Nat.succ m)) T m

/-- A passed `tableAll` test holds at every entry. -/
theorem tableAll_spec {p : ℕ → ℕ → Bool} {T : List ℕ} {m : ℕ} (h : tableAll p T m = true)
    {j : ℕ} (hj : j < T.length) : p (m + j) (T.getD j 0) = true := by
  induction T generalizing m j with
  | nil => exact absurd hj (Nat.not_lt_zero j)
  | cons t T ih =>
    change (p m t && tableAll p T (m + 1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa using h.1
    · have := ih h.2 (j := j) (by simpa using hj)
      rw [show m + 1 + j = m + (j + 1) by ring] at this
      simpa using this

/-! ### The budgets of the radial modes -/

/-- The budgets `qₘ` of the radial modes `m = 0, …, 299`, in units of `2 ^ (-40)`: for every
stored entry `s`, `∑ₙ |qₛₘₙ| ≤ qₘ` (`sum_abs_publishedCompensation_coefficient_le`). -/
def gramQTable : List ℕ := [
  3462582065297, 2133314718834, 1598428994714, 1335802479358, 1061240736479, 531918964454,
  640612872772, 539144339765, 168070440513, 437137840810, 281520824661, 216787840379,
  324885847212, 132179592308, 203875790146, 195055573959, 89495076054, 145948563460,
  102156757725, 69659251020, 96118172976, 50007356122, 54633648383, 55978439689,
  28845359640, 35652355367, 28237229303, 19522769285, 22529587479, 18718865891,
  14957021764, 15936167033, 12871978344, 12566600020, 11765490624, 9095820948,
  10413679720, 8288467811, 8099688122, 7721402303, 6277590953, 6995136147,
  4964852646, 5644154309, 5004599212, 3782192066, 4793728158, 2888994303,
  4065098372, 2946834522, 2977804668, 3304688333, 1833016530, 3076435139,
  1873488271, 2416431148, 2273903337, 1626144757, 2303687744, 1444806404,
  1941014823, 1606090896, 1500849459, 1681028869, 1125718547, 1535023302,
  1182011651, 1281112354, 1287636270, 1053515232, 1190646267, 1006848026,
  1090344619, 979632476, 966210169, 1012646149, 893722908, 937585501,
  823215526, 796199906, 805911178, 793438081, 730568723, 750026173,
  674639810, 681998035, 692924443, 546871524, 684538967, 559970134,
  563161506, 552859129, 426466856, 584552700, 447227091, 506105333,
  429884155, 372638509, 503928450, 360074777, 456057889, 332210610,
  343130476, 408477696, 288392586, 399187052, 270257119, 321009628,
  326361198, 247520732, 332183475, 238812473, 288023974, 274728011,
  238311790, 266778821, 219863563, 237421457, 237309675, 228749560,
  217681382, 212531759, 189296970, 210209096, 191419282, 183298400,
  200816245, 171605399, 194429356, 154440204, 165190502, 171912986,
  150862050, 179153476, 157556282, 155753476, 139974880, 121028532,
  156659592, 146991887, 145241344, 117401324, 101593783, 134464801,
  124358252, 132143156, 101348754, 101412872, 113652128, 100954633,
  116476980, 89317813, 96438558, 101791151, 82157062, 94923404,
  79113021, 93134081, 83545167, 74309777, 77617038, 73014277,
  84583147, 66521995, 70966049, 65335407, 68367248, 73560550,
  57717515, 61557738, 61050415, 61481709, 61746409, 57750491,
  52576214, 59532564, 53882333, 50238138, 54905291, 52971876,
  55467813, 44945997, 45486236, 50298020, 52856784, 48215249,
  41048128, 42618224, 44001317, 51841275, 45699503, 39023736,
  38186347, 41253462, 44779399, 39933867, 37265922, 35948595,
  41287591, 36003394, 32562791, 34956580, 33870415, 37559039,
  27960064, 30416023, 31043989, 32694088, 32000692, 26301355,
  29704028, 27525568, 31124843, 24534947, 22381570, 27108320,
  25175261, 27050270, 19437797, 22109227, 23561105, 22985279,
  21822921, 19170631, 21226353, 20595442, 19856769, 15946309,
  17131823, 19381626, 17917281, 16145700, 14231373, 15584821,
  17416887, 15384719, 12494632, 13182044, 14532389, 15368830,
  12785746, 10997729, 12651846, 13156415, 13078082, 10147730,
  10520448, 11572568, 11693924, 10531075, 8503856, 10113743,
  10390964, 10453816, 7946624, 8504794, 9307859, 9219811,
  8460401, 6730266, 8385116, 7993879, 8037652, 6735898,
  6351834, 7616090, 6633992, 6672430, 5121568, 5922967,
  6366442, 5309476, 5021488, 4016226, 5109714, 4809803,
  4089294, 3715574, 3343273, 4084970, 3389883, 2785697,
  2656434, 2656928, 2866208, 2213748, 1970452, 1875901,
  1866986, 1746230, 1260428, 1176864, 1115525, 1004127,
  773309, 512016, 439085, 324956, 158857, 0]

/-- The table has one budget per radial mode. -/
theorem gramQTable_length : gramQTable.length = 300 := by
  decide +kernel

/-- The budget `qₘ` of radial mode `m`. -/
noncomputable def gramQBudget (m : ℕ) : ℝ := (gramQTable.getD m 0 : ℝ) / 2 ^ 40

/-- The table check: `∑ₙ |qₛₘₙ| ≤ qₘ 2 ^ 88` for the grid numerators of every stored entry
`s` and radial mode `m`. -/
theorem gramQTable_check :
    ∀ s : Fin 6, tableAll (fun m t ↦ Nat.ble (qAbsSum s m) (t * 2 ^ 88)) gramQTable 0 = true := by
  cega [fast, batch := 1]

/-- **The coefficient budgets.** `∑ₙ |qₛₘₙ| ≤ qₘ` for every stored entry `s` of the published
compensation. -/
theorem sum_abs_publishedCompensation_coefficient_le (s : Fin 6) (m : Fin 300) :
    ∑ n, |publishedCompensation.coefficient s m n| ≤ gramQBudget m := by
  have hchk := tableAll_spec (gramQTable_check s) (j := m) (by rw [gramQTable_length]; exact m.isLt)
  rw [zero_add, Nat.ble_eq] at hchk
  have h1 : (qAbsSum s m : ℝ) ≤ (gramQTable.getD m 0 : ℝ) * 2 ^ 88 := by exact_mod_cast hchk
  rw [qAbsSum_eq s m.isLt] at h1
  calc ∑ n : Fin 150, |publishedCompensation.coefficient s m n|
      = ∑ n : Fin 150, |(qNum s m n : ℝ)| / 2 ^ 128 := by
        refine sum_congr rfl fun n _ ↦ ?_
        rw [publishedCompensation_coefficient_qNum, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
    _ = (∑ n ∈ range 150, |(qNum s m n : ℝ)|) / 2 ^ 128 := by
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ |(qNum s m n : ℝ)| / 2 ^ 128) 150, sum_div]
    _ ≤ (gramQTable.getD m 0 : ℝ) * 2 ^ 88 / 2 ^ 128 :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = gramQBudget m := by
        unfold gramQBudget
        ring

/-! ### The weighted double sums -/

/-- The numerator `x_m = 251250 + 3927 (m + 1)` of the bound `x_m / 40000` of
`201 / 32 + (2m + 2) π / 64`, half the base rate plus the rate of radial mode `m`. -/
def gramRateNat (m : ℕ) : ℕ := Nat.add 251250 (Nat.mul 3927 (Nat.succ m))

/-- `∑ₘ ∑ₘ' qₘ qₘ' (x_m + x_m') ^ e` in natural numbers, `x_m = gramRateNat m`. -/
def gramWeightNat (e : ℕ) : ℕ :=
  tableSum (fun m t ↦ Nat.mul t (tableSum (fun m' t' ↦
    Nat.mul t' (Nat.pow (Nat.add (gramRateNat m) (gramRateNat m')) e)) gramQTable 0))
    gramQTable 0

/-- The kernel evaluation of the double sum of order `64`. -/
theorem gramWeightNat_64_le : gramWeightNat 64 ≤ 17 * 10 ^ 108 * 2 ^ 80 * 40000 ^ 64 := by
  decide +kernel

/-- The kernel evaluation of the double sum of order `1`. -/
theorem gramWeightNat_one_le : gramWeightNat 1 ≤ 2400 * 2 ^ 80 * 40000 := by
  decide +kernel

/-- The double sums of the derivative bounds of the Gram integrand with base rate `201 / 16` are
the natural sums `gramWeightNat` over `2 ^ 80 · 40000 ^ e`. -/
theorem gramWeight_le (e : ℕ) :
    ∑ m : Fin 300, ∑ m' : Fin 300, gramQBudget m * gramQBudget m' *
      (2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * Real.pi / 64 +
        (2 * (m' : ℝ) + 2) * Real.pi / 64) ^ e ≤
      (gramWeightNat e : ℝ) / (2 ^ 80 * 40000 ^ e) := by
  have hpi := Real.pi_lt_d4
  have hT (m : ℕ) : (0 : ℝ) ≤ gramQTable.getD m 0 := Nat.cast_nonneg _
  have hterm (m m' : ℕ) : gramQBudget m * gramQBudget m' *
      (2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * Real.pi / 64 +
        (2 * (m' : ℝ) + 2) * Real.pi / 64) ^ e ≤
      (gramQTable.getD m 0 : ℝ) * ((gramQTable.getD m' 0 : ℝ) *
        ((gramRateNat m : ℝ) + gramRateNat m') ^ e) / (2 ^ 80 * 40000 ^ e) := by
    have h0 : 0 ≤ 2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * Real.pi / 64 +
        (2 * (m' : ℝ) + 2) * Real.pi / 64 := by positivity
    have h1 : 2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * Real.pi / 64 +
        (2 * (m' : ℝ) + 2) * Real.pi / 64 ≤ ((gramRateNat m : ℝ) + gramRateNat m') / 40000 := by
      have hm : (0 : ℝ) ≤ 2 * (m : ℝ) + 2 := by positivity
      have hm' : (0 : ℝ) ≤ 2 * (m' : ℝ) + 2 := by positivity
      have e1 := mul_le_mul_of_nonneg_left hpi.le hm
      have e2 := mul_le_mul_of_nonneg_left hpi.le hm'
      simp only [gramRateNat, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
      push_cast
      norm_num at e1 e2 ⊢
      linarith
    have hp := pow_le_pow_left₀ h0 h1 e
    rw [div_pow] at hp
    unfold gramQBudget
    calc (gramQTable.getD m 0 : ℝ) / 2 ^ 40 * ((gramQTable.getD m' 0 : ℝ) / 2 ^ 40) *
          (2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * Real.pi / 64 +
            (2 * (m' : ℝ) + 2) * Real.pi / 64) ^ e
        ≤ (gramQTable.getD m 0 : ℝ) / 2 ^ 40 * ((gramQTable.getD m' 0 : ℝ) / 2 ^ 40) *
          (((gramRateNat m : ℝ) + gramRateNat m') ^ e / 40000 ^ e) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by
          field_simp
  calc _ ≤ ∑ m ∈ range 300, ∑ m' ∈ range 300,
        (gramQTable.getD m 0 : ℝ) * ((gramQTable.getD m' 0 : ℝ) *
          ((gramRateNat m : ℝ) + gramRateNat m') ^ e) / (2 ^ 80 * 40000 ^ e) := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ ∑ m' : Fin 300, gramQBudget m * gramQBudget m' *
          (2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * Real.pi / 64 +
            (2 * (m' : ℝ) + 2) * Real.pi / 64) ^ e) 300]
        refine sum_le_sum fun m _ ↦ ?_
        rw [Fin.sum_univ_eq_sum_range (fun m' ↦ gramQBudget m * gramQBudget m' *
          (2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * Real.pi / 64 +
            (2 * (m' : ℝ) + 2) * Real.pi / 64) ^ e) 300]
        exact sum_le_sum fun m' _ ↦ hterm m m'
    _ = (gramWeightNat e : ℝ) / (2 ^ 80 * 40000 ^ e) := by
        unfold gramWeightNat
        simp only [tableSum_eq, gramQTable_length, zero_add, Nat.mul_eq, Nat.pow_eq, Nat.add_eq]
        push_cast
        rw [sum_div]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [mul_sum, sum_div]

/-- The double sum of order `64` is at most `1.7 · 10 ^ 109`. -/
theorem gramWeight_64_le :
    ∑ m : Fin 300, ∑ m' : Fin 300, gramQBudget m * gramQBudget m' *
      (2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * Real.pi / 64 +
        (2 * (m' : ℝ) + 2) * Real.pi / 64) ^ 64 ≤ 17 * 10 ^ 108 := by
  refine (gramWeight_le 64).trans ?_
  have h : (gramWeightNat 64 : ℝ) ≤ 17 * 10 ^ 108 * 2 ^ 80 * 40000 ^ 64 := by
    exact_mod_cast gramWeightNat_64_le
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The double sum of order `1` is at most `2400`. -/
theorem gramWeight_one_le :
    ∑ m : Fin 300, ∑ m' : Fin 300, gramQBudget m * gramQBudget m' *
      (2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * Real.pi / 64 +
        (2 * (m' : ℝ) + 2) * Real.pi / 64) ^ 1 ≤ 2400 := by
  refine (gramWeight_le 1).trans ?_
  have h : (gramWeightNat 1 : ℝ) ≤ 2400 * 2 ^ 80 * 40000 := by
    exact_mod_cast gramWeightNat_one_le
  rw [div_le_iff₀ (by positivity)]
  linarith

end NavierStokes.Nonuniqueness.Ball
