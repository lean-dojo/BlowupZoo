/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.AngularRows
public import CAS.Numerics.PackedSignedWindows

/-!
# Angular rows from windows of packed products

`angularRowShared` reads the slots of each of the `150` angular values one by one. Here every
part of the row is one window of a packed product, so that the `150` values cost a few big-number
operations and one rounding per slot. For a run with weights `w = packedConvolution J J' u v`
(`N = J + J'` slots):
- the plus parts of the reversed row are slots `N, …, N + 149` of `w` times the reversed plus
  moment row (as in `angularRowShared`);
- the minus parts are slots `N - 2, …, N + 147` of the reversed weights (`runWeightsRev`, the
  product of the reversed factors) times the forward minus moment row (`minusRowFwd72`, a window
  of `momentTableFwd72`);
- the `π` parts are windows of the weights (`downRow`) and of the reversed weights (`upRow`).
The positive and negative parts of all values are two packed rows, their difference plus
`2 ^ 499` in every slot one subtraction (`angularRowZ`), checked by one guard check and
compacted to `136`-bit slots by one shift per slot (`compactRow`). `angularRowCert` returns the
row when its checks pass and `0` otherwise, and `angularRowCert_spec`: a nonzero
`angularRowCert` is `angularModeRow`, with `angularModeCheck`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball PDE.Analysis Finset

/-! ### Forward minus rows -/

/-- The biased moments `biasedCosMoment 72 (2 (t - 512))`, `t < 1024`, in `500`-bit slots. -/
def momentTableFwd72 : ℕ := packSlots 500 1024 fun t ↦ biasedCosMoment 72 (2 * ((t : ℤ) - 512))

/-- The row `j ↦ minusMomentRow 72 d L j`, `j < M`, read from `momentTableFwd72` when possible. -/
def minusRowFwd72 (d : ℤ) (L M : ℕ) : ℕ :=
  if d % 2 = 0 ∧ 0 ≤ 513 - (L : ℤ) + d / 2 ∧ 513 - (L : ℤ) + d / 2 + M ≤ 1024 then
    momentTableFwd72 / 2 ^ (500 * (513 - (L : ℤ) + d / 2).toNat) % 2 ^ (500 * M)
  else if d % 2 ≠ 0 then constSlots 500 M (2 ^ (72 + 1))
  else packSlots 500 M fun j ↦ minusMomentRow 72 d L j

/-- The forward difference-moment window packs the intended 72-bit moments for every integer offset
and window size, including odd-parity and out-of-table fallbacks. -/
theorem minusRowFwd72_eq (d : ℤ) (L M : ℕ) :
    minusRowFwd72 d L M = packSlots 500 M fun j ↦ minusMomentRow 72 d L j := by
  unfold minusRowFwd72
  split_ifs with h₁ h₂
  · have hlt : momentTableFwd72 / 2 ^ (500 * (513 - (L : ℤ) + d / 2).toNat) % 2 ^ (500 * M) <
        2 ^ (500 * M) := Nat.mod_lt _ (by positivity)
    rw [← packSlots_slot hlt]
    refine packSlots_congr fun j hj ↦ ?_
    rw [slot_mod_two_pow hj, slot_div_two_pow, momentTableFwd72,
      slot_packed_eq (fun t _ ↦ biasedCosMoment_lt (by norm_num) _)]
    simp only [show j + (513 - (L : ℤ) + d / 2).toNat < 1024 by omega, ↓reduceIte]
    unfold minusMomentRow
    congr 1
    push_cast
    omega
  · rw [constSlots_eq (by norm_num)]
    refine packSlots_congr fun j hj ↦ ?_
    unfold minusMomentRow
    rw [biasedCosMoment_odd 72 (by omega)]
  · rfl

/-! ### Runs with reversed weights -/

/-- The packed weights `packedConvolution J J' u v` of a run, by one product. -/
def runWeights (J J' : ℕ) (u v : ℕ → ℕ) : ℕ := Nat.mul (packSlots 500 J u) (packSlots 500 J' v)

/-- The reversed weights of a run, by one product of the reversed factors. -/
def runWeightsRev (J J' : ℕ) (u v : ℕ → ℕ) : ℕ :=
  Nat.mul (packSlots 500 J fun i ↦ u (J - 1 - i)) (packSlots 500 J' fun j ↦ v (J' - 1 - j))

/-- The data of one run for the packed evaluation: its sign, length `N = J + J'`, the product of
the reversed weights with the forward minus row, the product of the weights with the reversed
plus row, the bias of the moments times the weight sum, the weights and reversed weights, and the
frequency offset and kind of the run. -/
structure AngRunP where
  /-- The sign of the run: `true` if it is added, `false` if it is subtracted. -/
  sign : Bool
  /-- The length `N = J + J'` of the run. -/
  N : ℕ
  /-- The product of the reversed run weights with the forward minus moment row. -/
  pmF : ℕ
  /-- The product of the run weights with the reversed plus moment row. -/
  pp : ℕ
  /-- The bias `2 ^ (72 + 1)` of the moments times the weight sum of the run. -/
  bw : ℕ
  /-- The packed weights of the run (`runWeights`). -/
  wts : ℕ
  /-- The reversed weights of the run (`runWeightsRev`). -/
  wtsR : ℕ
  /-- The frequency offset of the run (`f 0` in `angRunP`). -/
  c : ℤ
  /-- The kind of the run: `true` when exactly one of its factors comes from `angularSinCoeff`. -/
  s : Bool

/-- The packed run data of the run with weights `packedConvolution J J' u v`. -/
def angRunP (sign : Bool) (e : Fin 6) (J J' : ℕ) (u v : ℕ → ℕ) (f : ℕ → ℤ) (s : Bool) :
    AngRunP :=
  let w := runWeights J J' u v
  let wr := runWeightsRev J J' u v
  ⟨sign, J + J', Nat.mul wr (minusRowFwd72 (f 0 - modeOffset e) 150 (J + J' + 150)),
    Nat.mul w (plusRowRev72 (f 0 + modeOffset e) (J + J' + 150)),
    Nat.mul (2 ^ (72 + 1)) (weightFast J J' u v), w, wr, f 0, s⟩

/-- The runs of `angRuns` in packed form. -/
def angRunsP (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : List AngRunP :=
  match angularFactorKind k i, angularFactorKind k' j with
  | 0, 0 =>
    [angRunP true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularCoeff l)
        (angularCoeff l') (plusFreq (l % 2) (l' % 2)) false,
      angRunP true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularCoeff l)
        (reverseCoeffs (l' / 2 + 1) (angularCoeff l')) (minusFreq (l' / 2 + 1) (l % 2) (l' % 2))
        false]
  | 0, 1 =>
    [angRunP false (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularCoeff l)
        (angularSinCoeff l') (plusFreq (l % 2) (l' % 2)) true,
      angRunP true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularCoeff l)
        (reverseCoeffs (l' / 2 + 1) (angularSinCoeff l')) (minusFreq (l' / 2 + 1) (l % 2) (l' % 2))
        true]
  | 1, 0 =>
    [angRunP false (compensationSlot i j) (l' / 2 + 1) (l / 2 + 1) (angularCoeff l')
        (angularSinCoeff l) (plusFreq (l' % 2) (l % 2)) true,
      angRunP true (compensationSlot i j) (l' / 2 + 1) (l / 2 + 1) (angularCoeff l')
        (reverseCoeffs (l / 2 + 1) (angularSinCoeff l)) (minusFreq (l / 2 + 1) (l' % 2) (l % 2))
        true]
  | 1, 1 =>
    [angRunP true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularSinCoeff l)
        (reverseCoeffs (l' / 2 + 1) (angularSinCoeff l')) (minusFreq (l' / 2 + 1) (l % 2) (l' % 2))
        false,
      angRunP false (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularSinCoeff l)
        (angularSinCoeff l') (plusFreq (l % 2) (l' % 2)) false]
  | _, _ => []

/-- The `π` weights `pickDown` of the `150` angular modes, reversed. -/
def downRow (r : AngRunP) (D₀ : ℤ) : ℕ :=
  if D₀ % 2 = 0 then signedWindow 500 r.wts (D₀ / 2 - 149) 150 else 0

/-- The `π` weights `pickUp` of the `150` angular modes, reversed. -/
def upRow (r : AngRunP) (D₀ : ℤ) : ℕ :=
  if D₀ % 2 = 0 then signedWindow 500 r.wtsR ((r.N : ℤ) - 151 - D₀ / 2) 150 else 0

/-- The rational parts of a run against the `150` angular modes, reversed, as a pair of rows. -/
def runRatRow (e : Fin 6) (r : AngRunP) : ℕ × ℕ :=
  match r.s, modeIsSin e with
  | false, false =>
    (Nat.add (signedWindow 500 r.pmF ((r.N : ℤ) - 2) 150) (signedWindow 500 r.pp r.N 150),
      constSlots 500 150 (Nat.mul 2 r.bw))
  | true, true =>
    (Nat.add (signedWindow 500 r.pmF ((r.N : ℤ) - 2) 150) (constSlots 500 150 r.bw),
      Nat.add (signedWindow 500 r.pp r.N 150) (constSlots 500 150 r.bw))
  | _, _ => (0, 0)

/-- The `π` parts of a run against the `150` angular modes, reversed, as a pair of rows. -/
def runPiRow (e : Fin 6) (r : AngRunP) : ℕ × ℕ :=
  match r.s, modeIsSin e with
  | false, true =>
    (Nat.add (downRow r (1 - r.c - modeOffset e)) (upRow r (-1 - r.c + modeOffset e)),
      Nat.add (downRow r (-1 - r.c - modeOffset e)) (upRow r (1 - r.c + modeOffset e)))
  | true, false =>
    (Nat.add (downRow r (1 - r.c - modeOffset e)) (upRow r (1 - r.c + modeOffset e)),
      Nat.add (downRow r (-1 - r.c - modeOffset e)) (upRow r (-1 - r.c + modeOffset e)))
  | _, _ => (0, 0)

/-- The sum of the signed rows of a list of at most two runs. -/
def rowsSum (part : AngRunP → ℕ × ℕ) (rs : List AngRunP) : ℕ × ℕ :=
  match rs with
  | [r₁, r₂] => signedPair r₁.sign (part r₁) + signedPair r₂.sign (part r₂)
  | _ => 0

/-- Slot `q` is `P + 2 ^ 499 - Q` for the positive and negative parts `P`, `Q` of angular mode
`149 - q`. -/
def angularRowZ (e : Fin 6) (rs : List AngRunP) : ℕ :=
  let rat := rowsSum (runRatRow e) rs
  let pi := rowsSum (runPiRow e) rs
  Nat.sub (Nat.add (Nat.add rat.1 (Nat.mul (piFixed 71).toNat pi.1)) (biasRow 500 150))
    (Nat.add rat.2 (Nat.mul (piFixed 71).toNat pi.2))

/-- One step of `compactRow`: the low `64` bits of the current slot shifted by `g` go to slot `q`
of `136` bits, and the row moves down one slot of `500` bits. -/
def compactStep (g q : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.shiftRight s.1 500,
    Nat.add s.2 (Nat.shiftLeft (Nat.land (Nat.shiftRight s.1 g) (2 ^ 64 - 1)) (Nat.mul 136 q)))

/-- Bits `g, …, g + 63` of each of the first `150` slots of `500` bits of `x`, in slots of `136`
bits. -/
def compactRow (g x : ℕ) : ℕ := (Nat.rec (motive := fun _ ↦ ℕ × ℕ) (x, 0) (compactStep g) 150).2

/-- The checks of `angularRowPacked`: the rounding bit `g` leaves `64` bits in a slot, the weight
sums of the runs lie below `2 ^ 422`, and every angular value, before rounding, lies within
`2 ^ (62 + g)` (one guard check of the biased differences). -/
def angularRowPackedCheck (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) :
    Bool :=
  let rs := angRunsP k l k' l' i j
  Nat.ble (20 + 2 * (l + l') + 64) 500 && rs.all (fun r ↦ Nat.blt r.bw (2 ^ 495)) &&
    signedGuardCheck 500 (63 + (20 + 2 * (l + l'))) 150 (angularRowZ (compensationSlot i j) rs)

/-- The angular row of a block pair and frame slot pair from packed windows: the biased
differences plus the rounding and output offsets, compacted to `136`-bit slots. -/
def angularRowPacked (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : ℕ :=
  compactRow (20 + 2 * (l + l'))
    (Nat.sub (Nat.add (angularRowZ (compensationSlot i j) (angRunsP k l k' l' i j))
      (constSlots 500 150 (2 ^ (20 + 2 * (l + l') - 1) + 2 ^ (63 + (20 + 2 * (l + l'))))))
      (biasRow 500 150))

/-- The angular row when its checks pass, `0` otherwise, with the runs and the biased differences
computed once. -/
def angularRowCert (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : ℕ :=
  let g := 20 + 2 * (l + l')
  let rs := angRunsP k l k' l' i j
  let z := angularRowZ (compensationSlot i j) rs
  if Nat.ble (g + 64) 500 && rs.all (fun r ↦ Nat.blt r.bw (2 ^ 495)) &&
      signedGuardCheck 500 (63 + g) 150 z then
    compactRow g (Nat.sub (Nat.add z (constSlots 500 150 (2 ^ (g - 1) + 2 ^ (63 + g))))
      (biasRow 500 150))
  else 0

/-- The angular certificate returns the packed rounded row when its capacity, weight and signed-slot
checks pass, and zero otherwise. -/
theorem angularRowCert_eq (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) :
    angularRowCert k l k' l' i j =
      if angularRowPackedCheck k l k' l' i j then angularRowPacked k l k' l' i j else 0 := rfl

/-! ### The packed weights -/

/-- Each nonnegative convolution coefficient is bounded by the total product of the factor sums,
including coefficients outside the convolution support. -/
theorem packedConvolution_le_weightFast (J J' : ℕ) (u v : ℕ → ℕ) (k : ℕ) :
    packedConvolution J J' u v k ≤ weightFast J J' u v := by
  rw [weightFast, natSum_eq_sum, natSum_eq_sum, ← sum_packedConvolution]
  by_cases hk : k < J + J'
  · exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hk)
  · rw [packedConvolution_eq_zero u v (by omega)]
    exact Nat.zero_le _

/-- If the total run weight fits 500 bits, multiplying the packed factors exposes each convolution
coefficient without carries; the trailing and out-of-support slots are zero. -/
theorem slot_runWeights {J J' : ℕ} {u v : ℕ → ℕ} (hW : weightFast J J' u v < 2 ^ 500) (k : ℕ) :
    slot 500 k (runWeights J J' u v) =
      if k + 1 < J + J' then packedConvolution J J' u v k else 0 := by
  unfold runWeights
  rw [Nat.mul_eq, packSlots_mul_packSlots,
    slot_packed_eq (fun q _ ↦ (packedConvolution_le_weightFast J J' u v q).trans_lt hW)]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact packedConvolution_eq_zero u v (by omega)
  · omega
  · rfl

/-- Under the same 500-bit total-weight bound, multiplying the reversed factors exposes the
convolution coefficients in reverse order, with zero outside their support. -/
theorem slot_runWeightsRev {J J' : ℕ} {u v : ℕ → ℕ} (hW : weightFast J J' u v < 2 ^ 500)
    (p : ℕ) : slot 500 p (runWeightsRev J J' u v) =
      if p + 1 < J + J' then packedConvolution J J' u v (J + J' - 2 - p) else 0 := by
  unfold runWeightsRev
  have hW' : ∀ q < J + J', packedConvolution J J' (fun i ↦ u (J - 1 - i))
      (fun j ↦ v (J' - 1 - j)) q < 2 ^ 500 := by
    intro q hq
    by_cases h : q + 2 ≤ J + J'
    · rw [packedConvolution_reverse_factors u v h]
      exact (packedConvolution_le_weightFast J J' u v _).trans_lt hW
    · rw [packedConvolution_eq_zero _ _ (by omega)]
      positivity
  rw [Nat.mul_eq, packSlots_mul_packSlots, slot_packed_eq hW']
  split_ifs with h₁ h₂ h₂
  · exact packedConvolution_reverse_factors u v (by omega)
  · exact packedConvolution_eq_zero _ _ (by omega)
  · omega
  · rfl

/-- A uniformly bounded nonnegative row has every shifted weighted sum bounded by that row bound
times the total weight. -/
theorem sum_mul_row_le {N : ℕ} (wt row : ℕ → ℕ) {B : ℕ} (hrow : ∀ t, row t ≤ B) (q : ℕ) :
    ∑ k ∈ range N, wt k * row (k + q) ≤ (∑ k ∈ range N, wt k) * B := by
  rw [sum_mul]
  exact sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ (hrow _)

/-- Slot `N - 2 + q` of the reversed weights times a forward row is `∑ₖ wₖ row (k + q)`. -/
theorem slot_runWeightsRev_mul {J J' : ℕ} (hJ : 1 ≤ J) (hJ' : 1 ≤ J') {u v row : ℕ → ℕ}
    (hrow : ∀ t, row t ≤ 2 ^ 74) (hW : weightFast J J' u v * 2 ^ 74 < 2 ^ 500) {M q : ℕ}
    (hq : q + (J + J' - 1) ≤ M) :
    slot 500 (J + J' - 2 + q) (Nat.mul (runWeightsRev J J' u v) (packSlots 500 M row)) =
      ∑ k ∈ range (J + J'), packedConvolution J J' u v k * row (k + q) := by
  have hK : J + J' = (J + J' - 1) + 1 := by omega
  have hrev : runWeightsRev J J' u v =
      packSlots 500 (J + J' - 1) fun i ↦ packedConvolution J J' u v (J + J' - 1 - 1 - i) := by
    unfold runWeightsRev
    rw [Nat.mul_eq, packSlots_mul_packSlots, hK, packSlots_succ,
      packedConvolution_eq_zero _ _ (by omega), zero_mul, add_zero, ← hK]
    refine packSlots_congr fun i hi ↦ ?_
    rw [packedConvolution_reverse_factors u v (by omega)]
    congr 1
  have hsum : ∑ i ∈ range (J + J' - 1), packedConvolution J J' u v (J + J' - 1 - 1 - i) ≤
      weightFast J J' u v := by
    rw [sum_range_reflect (fun i ↦ packedConvolution J J' u v i) (J + J' - 1), weightFast,
      natSum_eq_sum, natSum_eq_sum, ← sum_packedConvolution]
    exact sum_le_sum_of_subset (range_mono (by omega))
  rw [hrev, Nat.mul_eq, packSlots_mul_packSlots,
    slot_packed_eq (fun p _ ↦ (packedConvolution_le _ _ _ _ _ hrow p).trans_lt
      ((Nat.mul_le_mul_right _ hsum).trans_lt hW)), ite_eq_left (by omega),
    show J + J' - 2 + q = J + J' - 1 - 1 + q by omega,
    packedConvolution_reverse_eq (J + J' - 1) M (packedConvolution J J' u v) row (by omega)]
  conv_rhs => rw [hK, sum_range_succ, packedConvolution_eq_zero u v (by omega)]
  rw [zero_mul, add_zero]

/-! ### Packed runs against the runs they replace -/

/-- A run of `angRunsP` against the run of `angRuns` it replaces, for frame slot `e`: equal data,
the minus parts and `π` weights read from the packed products, and the bounds of the parts. -/
structure RunRel (e : Fin 6) (r : AngRun) (r' : AngRunP) : Prop where
  /-- The packed run preserves the original run's addition or subtraction flag. -/
  sign : r'.sign = r.sign
  /-- The packed and original runs have the same convolution length N. -/
  N : r'.N = r.N
  /-- The run length is at least two, so its N - 2 window offset is nonnegative. -/
  N2 : 2 ≤ r.N
  /-- The packed run preserves the original signed frequency offset c. -/
  c : r'.c = r.c
  /-- The packed run preserves whether exactly one angular factor is a sine factor. -/
  s : r'.s = r.s
  /-- The packed run has the same moment-bias correction bw as the original run. -/
  bw : r'.bw = r.bw
  /-- The product giving the plus moments is unchanged by the packed representation. -/
  pp : r'.pp = r.pp
  /-- For q < 150, the 500-bit minus-product digit at N - 2 + q equals the original digit at N +
  149 - q. -/
  pm : ∀ q < 150, slot 500 (r.N - 2 + q) r'.pmF = slot 500 (r.N + 149 - q) r.pm
  /-- For every integer frequency offset D₀ and q < 150, downRow stores pickDown at the reversed
  index 149 - q. -/
  down : ∀ (D₀ : ℤ), ∀ q < 150,
    slot 500 q (downRow r' D₀) = pickDown r.N (fun k ↦ slot 500 k r.wts) D₀ (149 - q)
  /-- For every integer frequency offset D₀ and q < 150, upRow stores pickUp at the reversed
  index 149 - q. -/
  up : ∀ (D₀ : ℤ), ∀ q < 150,
    slot 500 q (upRow r' D₀) = pickUp r.N (fun k ↦ slot 500 k r.wts) D₀ (149 - q)
  /-- Both rational-part accumulators at each angular mode n < 150 are bounded by 4 * bw. -/
  ratLe : ∀ n < 150, (runRat e r n).1 ≤ 4 * r.bw ∧ (runRat e r n).2 ≤ 4 * r.bw
  /-- At every angular mode n < 150, each π-part accumulator multiplied by 2^73 is bounded by 2
  * bw. -/
  piLe : ∀ n < 150, 2 ^ 73 * (runPi e r n).1 ≤ 2 * r.bw ∧ 2 ^ 73 * (runPi e r n).2 ≤ 2 * r.bw

set_option exponentiation.threshold 600 in
/-- Inside a 150-slot signed window, extraction reads the original 500-bit digit at the shifted
address, using zero when that address is negative. -/
theorem slot_signedWindow {x : ℕ} {st : ℤ} {q : ℕ} (hq : q < 150) :
    slot 500 q (signedWindow 500 x st 150) =
      if 0 ≤ st + q then slot 500 (st + q).toNat x else 0 := by
  rw [signedWindow_eq, slot_packed_eq (fun k _ ↦ by
    split_ifs
    · exact slot_lt _ _ _
    · positivity), ite_eq_left hq]

/-- If both rational moment-product pieces are at most twice the run bias weight, either natural
part of their sum/difference is at most four times that weight. -/
theorem runRat_le {e : Fin 6} {r : AngRun} {B : ℕ}
    (hpm : ∀ n < 150, slot 500 (r.N + 150 - 1 - (150 - 1 - n)) r.pm ≤ 2 * B)
    (hpp : ∀ n < 150, slot 500 (r.N + 150 - 1 - n) r.pp ≤ 2 * B) (hbw : r.bw = B) {n : ℕ}
    (hn : n < 150) : (runRat e r n).1 ≤ 4 * B ∧ (runRat e r n).2 ≤ 4 * B := by
  have h₁ := hpm n hn
  have h₂ := hpp n hn
  unfold runRat
  rw [hbw]
  generalize r.s = s
  generalize modeIsSin e = t
  cases s <;> cases t <;> simp only [Nat.add_eq, Nat.mul_eq] <;> omega

/-- Bounding each upward and downward frequency lookup by `W` bounds either natural part of the
run's π-contribution by `2*W`. -/
theorem runPi_le {e : Fin 6} {r : AngRun} {W : ℕ}
    (hd : ∀ D₀ n, pickDown r.N (fun k ↦ slot 500 k r.wts) D₀ n ≤ W)
    (hu : ∀ D₀ n, pickUp r.N (fun k ↦ slot 500 k r.wts) D₀ n ≤ W) (n : ℕ) :
    (runPi e r n).1 ≤ 2 * W ∧ (runPi e r n).2 ≤ 2 * W := by
  have e₁ := hd (1 - r.c - modeOffset e) n
  have e₂ := hd (-1 - r.c - modeOffset e) n
  have e₃ := hu (1 - r.c + modeOffset e) n
  have e₄ := hu (-1 - r.c + modeOffset e) n
  unfold runPi
  generalize r.s = s
  generalize modeIsSin e = t
  cases s <;> cases t <;> simp only [Nat.add_eq] <;> omega

set_option exponentiation.threshold 600 in
/-- For nonempty factors and run bias weight below `2^495`, the packed-window run matches the
original run, including signs, reversed lookups and bounds preventing cross-slot carries. -/
theorem angRun_relation (sign : Bool) (e : Fin 6) {J J' : ℕ} (hJ : 1 ≤ J) (hJ' : 1 ≤ J')
    (u v : ℕ → ℕ) (f : ℕ → ℤ) (s : Bool) (hb : (angRunP sign e J J' u v f s).bw < 2 ^ 495) :
    RunRel e (angRun sign e J J' u v f s) (angRunP sign e J J' u v f s) := by
  have hb' : weightFast J J' u v < 2 ^ 422 := by
    change Nat.mul (2 ^ (72 + 1)) (weightFast J J' u v) < 2 ^ 495 at hb
    rw [Nat.mul_eq] at hb
    have : 2 ^ 495 = 2 ^ (72 + 1) * 2 ^ 422 := by norm_num
    rw [this] at hb
    exact Nat.lt_of_mul_lt_mul_left hb
  have hW : weightFast J J' u v * 2 ^ 74 < 2 ^ 500 := by
    calc weightFast J J' u v * 2 ^ 74 < 2 ^ 422 * 2 ^ 74 :=
          Nat.mul_lt_mul_of_pos_right hb' (by positivity)
      _ ≤ 2 ^ 500 := by norm_num
  have hW1 : weightFast J J' u v < 2 ^ 500 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _
    (by positivity)) hW
  have hwts : (angRun sign e J J' u v f s).wts = runWeights J J' u v := rfl
  have hwF (k : ℕ) : slot 500 k (angRun sign e J J' u v f s).wts =
      if k + 1 < J + J' then packedConvolution J J' u v k else 0 := by
    rw [hwts, slot_runWeights hW1]
  -- slots of the old products as sums
  have hpmOld (q : ℕ) (hq : q < 150) : slot 500 (J + J' + 149 - q)
      (angRun sign e J J' u v f s).pm = ∑ k ∈ range (J + J'),
        packedConvolution J J' u v k * minusMomentRow 72 (f 0 - modeOffset e) 150 (k + q) := by
    change slot 500 _ (runProductRev J J' u v (minusRowRev72 _ 150 (J + J' + 150))) = _
    rw [minusRowRev72_eq, ← runProductFast_minus (by norm_num : 72 + 2 < 500), ← runProduct_conv]
    have := slot_runProduct (w := 72) (Wd := 500) (N := J + J') (L := 150)
      (wt := packedConvolution J J' u v) (row := minusMomentRow 72 (f 0 - modeOffset e) 150)
      (fun t ↦ biasedCosMoment_le 72 _) (by rw [scaledWeight_conv]; exact hW) hq
    rwa [show J + J' + 150 - 1 - q = J + J' + 149 - q by omega] at this
  have hppOld (n : ℕ) (hn : n < 150) : slot 500 (J + J' + 150 - 1 - n)
      (angRun sign e J J' u v f s).pp = ∑ k ∈ range (J + J'),
        packedConvolution J J' u v k * plusMomentRow 72 (f 0 + modeOffset e) (k + n) := by
    change slot 500 _ (runProductRev J J' u v (plusRowRev72 _ (J + J' + 150))) = _
    rw [plusRowRev72_eq, ← runProductFast_plus (by norm_num : 72 + 2 < 500) _ _ 150,
      ← runProduct_conv]
    exact slot_runProduct (w := 72) (Wd := 500) (N := J + J') (L := 150)
      (wt := packedConvolution J J' u v) (row := plusMomentRow 72 (f 0 + modeOffset e))
      (fun t ↦ biasedCosMoment_le 72 _) (by rw [scaledWeight_conv]; exact hW) hn
  have hsumW : ∑ k ∈ range (J + J'), packedConvolution J J' u v k = weightFast J J' u v := by
    rw [weightFast, natSum_eq_sum, natSum_eq_sum, sum_packedConvolution]
  have hbw : (angRun sign e J J' u v f s).bw = 2 ^ 73 * weightFast J J' u v := rfl
  have hprod (row : ℕ → ℕ) (hrow : ∀ t, row t ≤ 2 ^ 74) (q : ℕ) :
      ∑ k ∈ range (J + J'), packedConvolution J J' u v k * row (k + q) ≤
        2 * (angRun sign e J J' u v f s).bw := by
    rw [hbw]
    calc _ ≤ (∑ k ∈ range (J + J'), packedConvolution J J' u v k) * 2 ^ 74 :=
          sum_mul_row_le _ _ hrow q
      _ = 2 * (2 ^ 73 * weightFast J J' u v) := by rw [hsumW]; ring
  have hpick (k : ℕ) : slot 500 k (angRun sign e J J' u v f s).wts ≤ weightFast J J' u v := by
    rw [hwF]
    split_ifs
    · exact packedConvolution_le_weightFast J J' u v k
    · exact Nat.zero_le _
  have hdown (N : ℕ) (D₀ : ℤ) (n : ℕ) :
      pickDown N (fun k ↦ slot 500 k (angRun sign e J J' u v f s).wts) D₀ n ≤
        weightFast J J' u v := by
    unfold pickDown
    split_ifs <;> first | exact hpick _ | exact Nat.zero_le _
  have hup (N : ℕ) (D₀ : ℤ) (n : ℕ) :
      pickUp N (fun k ↦ slot 500 k (angRun sign e J J' u v f s).wts) D₀ n ≤
        weightFast J J' u v := by
    unfold pickUp
    split_ifs <;> first | exact hpick _ | exact Nat.zero_le _
  refine ⟨rfl, rfl, by change 2 ≤ J + J'; omega, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- minus parts
    intro q hq
    change slot 500 (J + J' - 2 + q) (Nat.mul (runWeightsRev J J' u v)
      (minusRowFwd72 (f 0 - modeOffset e) 150 (J + J' + 150))) = _
    rw [minusRowFwd72_eq, slot_runWeightsRev_mul (row := minusMomentRow 72 (f 0 - modeOffset e) 150)
      hJ hJ' (fun t ↦ biasedCosMoment_le 72 _) hW (by omega)]
    exact (hpmOld q hq).symm
  · -- π weights read downwards
    intro D₀ q hq
    change slot 500 q (if D₀ % 2 = 0 then signedWindow 500 (runWeights J J' u v) (D₀ / 2 - 149)
      150 else 0) = pickDown (J + J') _ D₀ (149 - q)
    unfold pickDown
    by_cases hD : D₀ % 2 = 0
    · simp only [hD, true_and, ↓reduceIte, slot_signedWindow hq, hwF, slot_runWeights hW1]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    · simp only [hD, false_and, ↓reduceIte, slot_eq, Nat.zero_div, Nat.zero_mod]
  · -- π weights read upwards
    intro D₀ q hq
    change slot 500 q (if D₀ % 2 = 0 then signedWindow 500 (runWeightsRev J J' u v)
      (((J + J' : ℕ) : ℤ) - 151 - D₀ / 2) 150 else 0) = pickUp (J + J') _ D₀ (149 - q)
    unfold pickUp
    by_cases hD : D₀ % 2 = 0
    · simp only [hD, ↓reduceIte, slot_signedWindow hq, hwF, slot_runWeightsRev hW1]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    · simp only [hD, ↓reduceIte, slot_eq, Nat.zero_div, Nat.zero_mod]
  · -- bounds of the rational parts
    intro n hn
    refine runRat_le (e := e) (r := angRun sign e J J' u v f s) (B := 2 ^ 73 * weightFast J J' u v)
      (fun n hn ↦ ?_) (fun n hn ↦ ?_) rfl hn
    · have h₁ := hprod (minusMomentRow 72 (f 0 - modeOffset e) 150)
        (fun t ↦ biasedCosMoment_le 72 _) (149 - n)
      rw [← hpmOld (149 - n) (by omega), hbw,
        show J + J' + 149 - (149 - n) = J + J' + 150 - 1 - (150 - 1 - n) by omega] at h₁
      exact h₁
    · have h₂ := hprod (plusMomentRow 72 (f 0 + modeOffset e)) (fun t ↦ biasedCosMoment_le 72 _) n
      rw [← hppOld n hn, hbw] at h₂
      exact h₂
  · -- bounds of the π parts
    intro n _
    have h := runPi_le (e := e) (r := angRun sign e J J' u v f s) (W := weightFast J J' u v)
      (hdown _) (hup _) n
    rw [hbw]
    constructor
    · calc 2 ^ 73 * (runPi e (angRun sign e J J' u v f s) n).1 ≤
            2 ^ 73 * (2 * weightFast J J' u v) := Nat.mul_le_mul_left _ h.1
        _ = 2 * (2 ^ 73 * weightFast J J' u v) := by ring
    · calc 2 ^ 73 * (runPi e (angRun sign e J J' u v f s) n).2 ≤
            2 ^ 73 * (2 * weightFast J J' u v) := Nat.mul_le_mul_left _ h.2
        _ = 2 * (2 ^ 73 * weightFast J J' u v) := by ring

/-! ### Rows of the runs -/

/-- `(f q).1` and `(f q).2`, `q < 150`, as two packed rows. -/
def packPair (f : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  (packSlots 500 150 fun q ↦ (f q).1, packSlots 500 150 fun q ↦ (f q).2)

/-- Choosing the sign of a positive/negative pair commutes with packing its 150 component pairs. -/
theorem signedPair_packPair (b : Bool) (f : ℕ → ℕ × ℕ) :
    signedPair b (packPair f) = packPair fun q ↦ signedPair b (f q) := by
  cases b <;> simp only [signedPair, packPair, Bool.false_eq_true, ↓reduceIte, Prod.swap_prod_mk,
    Prod.fst_swap, Prod.snd_swap]

/-- Packing positive and negative rows commutes with componentwise addition, as a polynomial packing
identity. -/
theorem packPair_add (f g : ℕ → ℕ × ℕ) :
    packPair f + packPair g = packPair fun q ↦ f q + g q := by
  simp only [packPair, Prod.mk_add_mk, packSlots_add, Prod.fst_add, Prod.snd_add]

/-- Packing 150 zero positive/negative pairs gives the zero pair of rows. -/
theorem packPair_zero : packPair (fun _ ↦ 0) = 0 := by
  simp only [packPair, Prod.fst_zero, Prod.snd_zero, packSlots_zero, Prod.mk_zero_zero]

/-- Two sign-compatible packed runs reconstruct the reversed 150-value row of their abstract signed
run sum. -/
theorem rowsSum_pair {part' : AngRunP → ℕ × ℕ} {part : AngRun → ℕ → ℕ × ℕ} {r₁ r₂ : AngRun}
    {r₁' r₂' : AngRunP} (hs₁ : r₁'.sign = r₁.sign) (hs₂ : r₂'.sign = r₂.sign)
    (h₁ : part' r₁' = packPair fun q ↦ part r₁ (149 - q))
    (h₂ : part' r₂' = packPair fun q ↦ part r₂ (149 - q)) :
    rowsSum part' [r₁', r₂'] = packPair fun q ↦ runsSum part [r₁, r₂] (149 - q) := by
  simp only [rowsSum, runsSum, hs₁, hs₂, h₁, h₂, signedPair_packPair, packPair_add]

/-- Related runs have the same rational positive/negative values: the packed row places output
frequency `149 - q` in slot `q`. -/
theorem runRatRow_eq {e : Fin 6} {r : AngRun} {r' : AngRunP} (h : RunRel e r r') :
    runRatRow e r' = packPair fun q ↦ runRat e r (149 - q) := by
  have h2 := h.N2
  have hpm : signedWindow 500 r'.pmF ((r'.N : ℤ) - 2) 150 =
      packSlots 500 150 fun q ↦ slot 500 (r.N + 150 - 1 - (150 - 1 - (149 - q))) r.pm := by
    rw [signedWindow_eq]
    refine packSlots_congr fun q hq ↦ ?_
    rw [h.N, ite_eq_left (by omega), show ((r.N : ℤ) - 2 + q).toNat = r.N - 2 + q by omega,
      h.pm q hq]
    congr 1
    omega
  have hpp : signedWindow 500 r'.pp (r'.N : ℤ) 150 =
      packSlots 500 150 fun q ↦ slot 500 (r.N + 150 - 1 - (149 - q)) r.pp := by
    rw [signedWindow_eq, h.pp, h.N]
    refine packSlots_congr fun q hq ↦ ?_
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  have hc (c : ℕ) : constSlots 500 150 c = packSlots 500 150 fun _ ↦ c :=
    constSlots_eq (by norm_num) _ _
  unfold runRatRow packPair
  rw [h.s, h.bw, hpm, hpp]
  unfold runRat
  generalize r.s = s
  generalize modeIsSin e = t
  cases s <;> cases t <;> simp only [hc, Nat.add_eq, Nat.mul_eq, packSlots_add, packSlots_zero]

/-- Related runs have the same π-part positive/negative values, read in reverse output-frequency
order from the packed weight windows. -/
theorem runPiRow_eq {e : Fin 6} {r : AngRun} {r' : AngRunP} (h : RunRel e r r') :
    runPiRow e r' = packPair fun q ↦ runPi e r (149 - q) := by
  have hd (D₀ : ℤ) : downRow r' D₀ =
      packSlots 500 150 fun q ↦ pickDown r.N (fun k ↦ slot 500 k r.wts) D₀ (149 - q) := by
    have hlt : downRow r' D₀ < 2 ^ (500 * 150) := by
      unfold downRow
      split_ifs
      · exact signedWindow_lt _ _ _ _
      · positivity
    calc downRow r' D₀ = packSlots 500 150 fun q ↦ slot 500 q (downRow r' D₀) :=
          (packSlots_slot hlt).symm
      _ = _ := packSlots_congr fun q hq ↦ h.down D₀ q hq
  have hu (D₀ : ℤ) : upRow r' D₀ =
      packSlots 500 150 fun q ↦ pickUp r.N (fun k ↦ slot 500 k r.wts) D₀ (149 - q) := by
    have hlt : upRow r' D₀ < 2 ^ (500 * 150) := by
      unfold upRow
      split_ifs
      · exact signedWindow_lt _ _ _ _
      · positivity
    calc upRow r' D₀ = packSlots 500 150 fun q ↦ slot 500 q (upRow r' D₀) :=
          (packSlots_slot hlt).symm
      _ = _ := packSlots_congr fun q hq ↦ h.up D₀ q hq
  unfold runPiRow packPair
  rw [h.s, h.c]
  simp only [hd, hu]
  unfold runPi
  generalize r.s = s
  generalize modeIsSin e = t
  cases s <;> cases t <;> simp only [Nat.add_eq, packSlots_add, packSlots_zero]

/-- The runs of `angRuns` and `angRunsP` correspond, with their weight bounds. -/
theorem angRunsP_rel (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3)
    (hW : (angRunsP k l k' l' i j).all (fun r ↦ Nat.blt r.bw (2 ^ 495)) = true) :
    (angRuns k l k' l' i j = [] ∧ angRunsP k l k' l' i j = [] ∧
        angularWeightFast k l k' l' i j = 0) ∨
      ∃ r₁ r₂ r₁' r₂', angRuns k l k' l' i j = [r₁, r₂] ∧ angRunsP k l k' l' i j = [r₁', r₂'] ∧
        RunRel (compensationSlot i j) r₁ r₁' ∧ RunRel (compensationSlot i j) r₂ r₂' ∧
        r₁.bw < 2 ^ 495 ∧ r₂.bw < 2 ^ 495 ∧
        2 ^ 73 * angularWeightFast k l k' l' i j = r₁.bw + r₂.bw := by
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angRunsP, angRuns, angularWeightFast, collectedAngularSum, h₁, h₂, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.blt_eq] at hW ⊢
  all_goals first
    | (left; simp; done)
    | exact Or.inr ⟨_, _, _, _, rfl, rfl,
        angRun_relation _ _ (by omega) (by omega) _ _ _ _ hW.1,
        angRun_relation _ _ (by omega) (by omega) _ _ _ _ hW.2, hW.1, hW.2,
        by simp only [angRun, id, Nat.mul_eq]; ring⟩

/-- The positive part of angular mode `n` from the runs. -/
def runsPos (e : Fin 6) (rs : List AngRun) (n : ℕ) : ℕ :=
  (runsSum (runRat e) rs n).1 + (piFixed 71).toNat * (runsSum (runPi e) rs n).1

/-- The negative part of angular mode `n` from the runs. -/
def runsNeg (e : Fin 6) (rs : List AngRun) (n : ℕ) : ℕ :=
  (runsSum (runRat e) rs n).2 + (piFixed 71).toNat * (runsSum (runPi e) rs n).2

set_option exponentiation.threshold 600 in
/-- For matched empty or two-run representations with bounded run weights, the positive and negative
parts fit below `2^499`; each 500-bit digit is their difference plus that bias, without
borrowing between digits. -/
theorem slot_angularRowZ {e : Fin 6} {rs : List AngRun} {rs' : List AngRunP}
    (hrel : (rs = [] ∧ rs' = []) ∨ ∃ r₁ r₂ r₁' r₂', rs = [r₁, r₂] ∧ rs' = [r₁', r₂'] ∧
      RunRel e r₁ r₁' ∧ RunRel e r₂ r₂' ∧ r₁.bw < 2 ^ 495 ∧ r₂.bw < 2 ^ 495) {q : ℕ}
    (hq : q < 150) :
    runsPos e rs (149 - q) < 2 ^ 499 ∧ runsNeg e rs (149 - q) < 2 ^ 499 ∧
      slot 500 q (angularRowZ e rs') =
        runsPos e rs (149 - q) + 2 ^ 499 - runsNeg e rs (149 - q) := by
  have hpi : (piFixed 71).toNat ≤ 2 ^ 73 := le_of_lt (by decide +kernel)
  have hrows : rowsSum (runRatRow e) rs' = packPair (fun q ↦ runsSum (runRat e) rs (149 - q)) ∧
      rowsSum (runPiRow e) rs' = packPair (fun q ↦ runsSum (runPi e) rs (149 - q)) := by
    rcases hrel with ⟨rfl, rfl⟩ | ⟨r₁, r₂, r₁', r₂', rfl, rfl, h₁, h₂, -, -⟩
    · exact ⟨packPair_zero.symm, packPair_zero.symm⟩
    · exact ⟨rowsSum_pair h₁.sign h₂.sign (runRatRow_eq h₁) (runRatRow_eq h₂),
        rowsSum_pair h₁.sign h₂.sign (runPiRow_eq h₁) (runPiRow_eq h₂)⟩
  have hbound : ∀ n < 150, runsPos e rs n < 2 ^ 499 ∧ runsNeg e rs n < 2 ^ 499 := by
    intro n hn
    rcases hrel with ⟨rfl, rfl⟩ | ⟨r₁, r₂, r₁', r₂', rfl, rfl, h₁, h₂, hb₁, hb₂⟩
    · simp only [runsPos, runsNeg, runsSum, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
      constructor <;> positivity
    · obtain ⟨a₁, a₁'⟩ := h₁.ratLe n hn
      obtain ⟨a₂, a₂'⟩ := h₂.ratLe n hn
      obtain ⟨p₁, p₁'⟩ := h₁.piLe n hn
      obtain ⟨p₂, p₂'⟩ := h₂.piLe n hn
      have m (x : ℕ) : (piFixed 71).toNat * x ≤ 2 ^ 73 * x := Nat.mul_le_mul_right _ hpi
      have m₁ := m (runPi e r₁ n).1
      have m₁' := m (runPi e r₁ n).2
      have m₂ := m (runPi e r₂ n).1
      have m₂' := m (runPi e r₂ n).2
      unfold runsPos runsNeg runsSum signedPair
      cases hs₁ : r₁.sign <;> cases hs₂ : r₂.sign <;>
        simp only [hs₁, hs₂, Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add,
          Prod.fst_swap, Prod.snd_swap, mul_add] <;>
        constructor <;> omega
  obtain ⟨hP, hQ⟩ := hbound (149 - q) (by omega)
  refine ⟨hP, hQ, ?_⟩
  have hbias : biasRow 500 150 = packSlots 500 150 fun _ ↦ 2 ^ 499 := by
    rw [biasRow_eq_packSlots, slotBias_eq]
    norm_num
  have hA : Nat.add (Nat.add (rowsSum (runRatRow e) rs').1
      (Nat.mul (piFixed 71).toNat (rowsSum (runPiRow e) rs').1)) (biasRow 500 150) =
        packSlots 500 150 fun q ↦ runsPos e rs (149 - q) + 2 ^ 499 := by
    rw [hrows.1, hrows.2, hbias]
    simp only [packPair, Nat.add_eq, Nat.mul_eq, mul_packSlots, packSlots_add, runsPos]
  have hB : Nat.add (rowsSum (runRatRow e) rs').2
      (Nat.mul (piFixed 71).toNat (rowsSum (runPiRow e) rs').2) =
        packSlots 500 150 fun q ↦ runsNeg e rs (149 - q) := by
    rw [hrows.1, hrows.2]
    simp only [packPair, Nat.add_eq, Nat.mul_eq, mul_packSlots, packSlots_add, runsNeg]
  have hZ : angularRowZ e rs' = packSlots 500 150 fun q ↦
      runsPos e rs (149 - q) + 2 ^ 499 - runsNeg e rs (149 - q) := by
    unfold angularRowZ
    simp only
    rw [hA, hB, Nat.sub_eq]
    exact packSlots_sub fun q hq ↦ by have := (hbound (149 - q) (by omega)).2; omega
  rw [hZ, slot_packed_eq (fun q hq ↦ by
    have := hbound (149 - q) (by omega); omega), ite_eq_left hq]

set_option exponentiation.threshold 600 in
/-- One compaction step discards the lowest 500-bit input digit and appends its selected 64-bit
window to output slot `q` of width 136. -/
theorem compactStep_eq (g q : ℕ) (s : ℕ × ℕ) :
    compactStep g q s = (s.1 / 2 ^ 500, s.2 + s.1 / 2 ^ g % 2 ^ 64 * 2 ^ (136 * q)) := by
  unfold compactStep
  change (s.1 >>> 500, s.2 + ((s.1 >>> g) &&& (2 ^ 64 - 1)) <<< (136 * q)) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq]

set_option exponentiation.threshold 600 in
/-- Compaction packs the selected 64-bit window of each of the first 150 width-500 input slots into
width-136 output slots. -/
theorem compactRow_eq (g x : ℕ) :
    compactRow g x = packSlots 136 150 fun q ↦ x / 2 ^ (500 * q + g) % 2 ^ 64 := by
  have key : ∀ m, Nat.rec (motive := fun _ ↦ ℕ × ℕ) (x, 0) (compactStep g) m =
      (x / 2 ^ (500 * m), packSlots 136 m fun q ↦ x / 2 ^ (500 * q + g) % 2 ^ 64) := by
    intro m
    induction m with
    | zero => simp [packSlots_eq_sum]
    | succ m ih =>
      change compactStep g m (Nat.rec (motive := fun _ ↦ ℕ × ℕ) (x, 0) (compactStep g) m) = _
      rw [ih, compactStep_eq, packSlots_succ, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        ← pow_add, ← pow_add]
      congr 3
  unfold compactRow
  rw [key]

/-- When the selected 64-bit window stays inside one 500-bit slot, extracting it from the whole
integer agrees with extracting it from that slot alone. -/
theorem div_two_pow_mod_eq {x g q : ℕ} (hg : g + 64 ≤ 500) :
    x / 2 ^ (500 * q + g) % 2 ^ 64 = slot 500 q x / 2 ^ g % 2 ^ 64 := by
  rw [slot_eq, pow_add, ← Nat.div_div_eq_div_mul]
  set y := x / 2 ^ (500 * q)
  have hy : y = y % 2 ^ 500 + 2 ^ g * (2 ^ (500 - g) * (y / 2 ^ 500)) := by
    rw [← mul_assoc, ← pow_add, show g + (500 - g) = 500 by omega]
    exact (Nat.mod_add_div y _).symm
  conv_lhs => rw [hy]
  rw [Nat.add_mul_div_left _ _ (by positivity),
    show 500 - g = 64 + (436 - g) by omega, pow_add, mul_assoc, Nat.add_mul_mod_self_left]

/-- For `q < 150` and a window fitting inside 500 bits, output slot `q` is exactly the selected
64-bit window of input slot `q`. -/
theorem slot_compactRow {g x : ℕ} (hg : g + 64 ≤ 500) {q : ℕ} (hq : q < 150) :
    slot 136 q (compactRow g x) = slot 500 q x / 2 ^ g % 2 ^ 64 := by
  rw [compactRow_eq, slot_packed_eq (fun k _ ↦ (Nat.mod_lt _ (by positivity)).trans
    (Nat.pow_lt_pow_right (by norm_num) (by norm_num))), ite_eq_left hq, div_two_pow_mod_eq hg]

/-- The encoded angular value combines the positive and negative run parts with rounding offset
`2^(g-1)` and the output bias before division by `2^g`. -/
theorem tValue_eq_runs (e : Fin 6) (g : ℕ) (rs : List AngRun) (n : ℕ) :
    tValue e g rs n = (runsPos e rs n + 2 ^ (g - 1) + 2 ^ (63 + g) - runsNeg e rs n) / 2 ^ g :=
  rfl

set_option exponentiation.threshold 600 in
/-- A nonzero `angularRowCert` is the angular row `angularModeRow`, and `angularModeCheck`
holds. -/
theorem angularRowCert_spec {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ} {i j : Fin 3}
    (h : angularRowCert k l k' l' i j ≠ 0) :
    angularRowCert k l k' l' i j = angularModeRow k l k' l' i j ∧
      angularModeCheck k l k' l' i j = true := by
  rw [angularRowCert_eq] at h ⊢
  by_cases hc : angularRowPackedCheck k l k' l' i j = true
  swap
  · simp [hc] at h
  simp only [hc, ↓reduceIte]
  have hc' := hc
  unfold angularRowPackedCheck at hc'
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc'
  obtain ⟨⟨hg64, hW⟩, hguard⟩ := hc'
  have hrel := angRunsP_rel k l k' l' i j hW
  have hrel' : (angRuns k l k' l' i j = [] ∧ angRunsP k l k' l' i j = []) ∨
      ∃ r₁ r₂ r₁' r₂', angRuns k l k' l' i j = [r₁, r₂] ∧ angRunsP k l k' l' i j = [r₁', r₂'] ∧
        RunRel (compensationSlot i j) r₁ r₁' ∧ RunRel (compensationSlot i j) r₂ r₂' ∧
        r₁.bw < 2 ^ 495 ∧ r₂.bw < 2 ^ 495 := by
    rcases hrel with ⟨h₁, h₂, -⟩ | ⟨r₁, r₂, r₁', r₂', h₁, h₂, h₃, h₄, h₅, h₆, -⟩
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨r₁, r₂, r₁', r₂', h₁, h₂, h₃, h₄, h₅, h₆⟩
  have hg1 : 19 + 2 * (l + l') = (20 + 2 * (l + l')) - 1 := by omega
  have hg2 : 83 + 2 * (l + l') = 63 + (20 + 2 * (l + l')) := by omega
  have p₁ : (2 : ℕ) ^ (20 + 2 * (l + l')) = 2 * 2 ^ ((20 + 2 * (l + l')) - 1) := by
    rw [← pow_succ']; congr 1; omega
  have p₂ : (2 : ℕ) ^ (63 + (20 + 2 * (l + l'))) = 2 * 2 ^ (62 + (20 + 2 * (l + l'))) := by
    rw [← pow_succ', show 62 + (20 + 2 * (l + l')) + 1 = 63 + (20 + 2 * (l + l')) by omega]
  have p₃ : (2 : ℕ) ^ (62 + (20 + 2 * (l + l'))) = 2 ^ 62 * 2 ^ (20 + 2 * (l + l')) := pow_add _ _ _
  have hgpos : 0 < (2 : ℕ) ^ ((20 + 2 * (l + l')) - 1) := by positivity
  have p₄ : (2 : ℕ) ^ (63 + (20 + 2 * (l + l'))) ≤ 2 ^ 499 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the guard check bounds the differences
  have hfit (q : ℕ) (hq : q < 150) : runsNeg (compensationSlot i j) (angRuns k l k' l' i j) (149 -
      q) ≤ runsPos (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) + 2 ^ (62 + (20 + 2 *
          (l + l'))) ∧
      runsPos (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) + 2 ^ (62 + (20 + 2 * (l +
          l'))) < runsNeg (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) + 2 ^ (63 + (20
              + 2 * (l + l'))) := by
    obtain ⟨-, hQ, hz⟩ := slot_angularRowZ hrel' hq
    have hf := fitsSlot_of_signedGuardCheck (by omega) hguard hq
    unfold FitsSlot signedSlot at hf
    rw [hz] at hf
    rw [show slotBias 500 = 2 ^ 499 by rw [slotBias_eq]; norm_num,
      show slotBias (63 + (20 + 2 * (l + l'))) = 2 ^ (62 + (20 + 2 * (l + l'))) by
        rw [show 63 + (20 + 2 * (l + l')) = (62 + (20 + 2 * (l + l'))) + 1 by omega,
            slotBias_succ]] at hf
    have hcast : (((runsPos (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) + 2 ^ 499 -
        runsNeg (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) : ℕ) : ℤ)) =
        runsPos (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) + 2 ^ 499 - runsNeg
            (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast] at hf
    obtain ⟨hf₁, hf₂⟩ := hf
    push_cast at hf₁ hf₂
    constructor
    · zify
      linarith
    · zify
      linarith
  have hzr : (angularRowZ (compensationSlot i j) (angRunsP k l k' l' i j)) = packSlots 500 150 fun
      q ↦
      runsPos (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) + 2 ^ 499 - runsNeg
          (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) := by
    have hlt : (angularRowZ (compensationSlot i j) (angRunsP k l k' l' i j)) < 2 ^ (500 * 150) :=
        lt_of_signedGuardCheck hguard
    rw [← packSlots_slot hlt]
    exact packSlots_congr fun q hq ↦ (slot_angularRowZ hrel' hq).2.2
  have hZ₂ : Nat.sub (Nat.add (angularRowZ (compensationSlot i j) (angRunsP k l k' l' i j))
      (constSlots 500 150 (2 ^ ((20 + 2 * (l + l')) - 1) + 2 ^ (63 + (20 + 2 * (l + l'))))))
      (biasRow 500 150) = packSlots 500 150 fun q ↦
        runsPos (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) + (2 ^ ((20 + 2 * (l +
            l')) - 1) + 2 ^ (63 + (20 + 2 * (l + l')))) - runsNeg (compensationSlot i j) (angRuns k
                l k' l' i j) (149 - q) := by
    rw [hzr, constSlots_eq (by norm_num), biasRow_eq_packSlots,
      show slotBias 500 = 2 ^ 499 by rw [slotBias_eq]; norm_num, Nat.add_eq, packSlots_add,
      Nat.sub_eq, packSlots_sub fun q hq ↦ by
        have := (hfit q hq).1; have := (slot_angularRowZ hrel' hq).2.1; omega]
    refine packSlots_congr fun q hq ↦ ?_
    have := (hfit q hq).1
    have := (slot_angularRowZ hrel' hq).2.1
    omega
  -- the values and checks slot by slot
  have key (q : ℕ) (hq : q < 150) :
      slot 136 q (angularRowPacked k l k' l' i j) = tValue (compensationSlot i j) (20 + 2 * (l +
          l')) (angRuns k l k' l' i j) (149 - q) ∧
      (Nat.blt (Nat.add (Nat.add (runsSum (runRat (compensationSlot i j)) (angRuns k l k' l' i j)
          (149 - q)).2
          (Nat.mul (piFixed 71).toNat (runsSum (runPi (compensationSlot i j)) (angRuns k l k' l' i
              j) (149 - q)).2)) (2 ^ (20 + 2 * (l + l'))))
        (Nat.add (Nat.add (Nat.add (runsSum (runRat (compensationSlot i j)) (angRuns k l k' l' i j)
            (149 - q)).1
          (Nat.mul (piFixed 71).toNat (runsSum (runPi (compensationSlot i j)) (angRuns k l k' l' i
              j) (149 - q)).1))
          (2 ^ (19 + 2 * (l + l')))) (2 ^ (83 + 2 * (l + l')))) &&
        Nat.blt (tValue (compensationSlot i j) (20 + 2 * (l + l')) (angRuns k l k' l' i j) (149 -
            q)) (2 ^ 64 - 1)) = true := by
    obtain ⟨-, hQ, -⟩ := slot_angularRowZ hrel' hq
    obtain ⟨hf₁, hf₂⟩ := hfit q hq
    have hnum : runsPos (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) + (2 ^ ((20 + 2 *
        (l + l')) - 1) + 2 ^ (63 + (20 + 2 * (l + l')))) - runsNeg (compensationSlot i j) (angRuns
            k l k' l' i j) (149 - q) <
        (2 ^ 64 - 1) * 2 ^ (20 + 2 * (l + l')) := by omega
    have hdiv : (runsPos (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) + (2 ^ ((20 + 2 *
        (l + l')) - 1) + 2 ^ (63 + (20 + 2 * (l + l')))) -
        runsNeg (compensationSlot i j) (angRuns k l k' l' i j) (149 - q)) / 2 ^ (20 + 2 * (l + l'))
            < 2 ^ 64 - 1 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr hnum
    have h1 : slot 136 q (angularRowPacked k l k' l' i j) = slot 500 q (Nat.sub (Nat.add
        (angularRowZ (compensationSlot i j) (angRunsP k l k' l' i j))
        (constSlots 500 150 (2 ^ ((20 + 2 * (l + l')) - 1) + 2 ^ (63 + (20 + 2 * (l + l'))))))
            (biasRow 500 150)) / 2 ^ (20 + 2 * (l + l')) % 2 ^ 64 :=
      slot_compactRow hg64 hq
    have hval : slot 136 q (angularRowPacked k l k' l' i j) = (runsPos (compensationSlot i j)
        (angRuns k l k' l' i j) (149 - q) +
        (2 ^ ((20 + 2 * (l + l')) - 1) + 2 ^ (63 + (20 + 2 * (l + l')))) - runsNeg
            (compensationSlot i j) (angRuns k l k' l' i j) (149 - q)) / 2 ^ (20 + 2 * (l + l')) :=
                by
      rw [h1, hZ₂, slot_packed_eq (fun q hq ↦ by
          have := (hfit q hq).2; have := (slot_angularRowZ hrel' hq).2.1; omega), ite_eq_left hq,
        Nat.mod_eq_of_lt (by omega)]
    rw [hval, tValue_eq_runs]
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.add_eq, Nat.mul_eq, hg1, hg2]
    have eP : (runsSum (runRat (compensationSlot i j)) (angRuns k l k' l' i j) (149 - q)).1 +
        (piFixed 71).toNat * (runsSum (runPi (compensationSlot i j)) (angRuns k l k' l' i j) (149 -
            q)).1 = runsPos (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) := rfl
    have eQ : (runsSum (runRat (compensationSlot i j)) (angRuns k l k' l' i j) (149 - q)).2 +
        (piFixed 71).toNat * (runsSum (runPi (compensationSlot i j)) (angRuns k l k' l' i j) (149 -
            q)).2 = runsNeg (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) := rfl
    rw [eP, eQ]
    generalize runsPos (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) = P at *
    generalize runsNeg (compensationSlot i j) (angRuns k l k' l' i j) (149 - q) = Q at *
    refine ⟨by rw [← Nat.add_assoc], by omega, ?_⟩
    rw [Nat.add_assoc P]
    exact hdiv
  have hshared : angularRowSharedCheck k l k' l' i j = true := by
    unfold angularRowSharedCheck
    refine natAll_eq_true.mpr fun n hn ↦ ?_
    have := (key (149 - n) (by omega)).2
    rwa [show 149 - (149 - n) = n by omega] at this
  have hcheck : angularRowCheck k l k' l' i j = true := by
    rw [← angularRowSharedCheck_eq]
    exact hshared
  refine ⟨?_, ?_⟩
  · rw [← angularModeRowNat_eq hcheck, ← angularRowShared_eq]
    have hlt : angularRowPacked k l k' l' i j < 2 ^ (136 * 150) := by
      unfold angularRowPacked
      rw [compactRow_eq]
      exact packSlots_lt fun q _ ↦ (Nat.mod_lt _ (by positivity)).trans
        (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    rw [← packSlots_slot hlt]
    exact packSlots_congr fun q hq ↦ (key q hq).1
  · unfold angularModeCheck
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq]
    refine ⟨?_, natAll_eq_true.mpr fun n hn ↦ ?_⟩
    · rcases hrel with ⟨-, -, h0⟩ | ⟨r₁, r₂, r₁', r₂', -, -, -, -, h₅, h₆, h₇⟩
      · rw [h0]
        positivity
      · have : angularWeightFast k l k' l' i j < 2 ^ 423 := by
          have h8 : 2 ^ 73 * angularWeightFast k l k' l' i j < 2 ^ 73 * 2 ^ 423 := by
            rw [h₇]
            calc r₁.bw + r₂.bw < 2 ^ 495 + 2 ^ 495 := by omega
              _ ≤ 2 ^ 73 * 2 ^ 423 := by norm_num
          exact Nat.lt_of_mul_lt_mul_left h8
        calc angularWeightFast k l k' l' i j * 2 ^ 74 < 2 ^ 423 * 2 ^ 74 :=
              Nat.mul_lt_mul_of_pos_right this (by positivity)
          _ ≤ 2 ^ 500 := by norm_num
    · simp only [Nat.blt_eq]
      exact (angularModeNat_eq (natAll_eq_true.mp hcheck n hn)).1

end NavierStokes.Nonuniqueness.Ball
