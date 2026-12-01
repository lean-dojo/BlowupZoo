/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.LogTable.Series
public import DeGregorio.Certificates.Residual.LogTable.Anchors
public import CAS.Numerics.PairChecks
public import CAS.Numerics.Tactic
public meta import DeGregorio.Certificates.Residual.LogTable.Anchors

/-!
# One stored midpoint logarithm, checked in natural arithmetic

The stored endpoints of the 33 anchors are multiples of `2⁻¹⁴⁴`; their numerators are packed in
slots of 145 bits (`anchorLoPack`, `anchorHiPack`, checked once against `anchors`). For an entry
`i` with stored code `v`, `logEntryCheck i v` reduces the argument `(2 i + 1) / 1600` or its
inverse, replays the short series in natural numbers, and compares the anchored endpoints with the
stored interval `[v / 2⁹⁶ - 8, (v + 8) / 2⁹⁶ - 8]` on the grid of 144 bits. A successful check is
the stored logarithm check `midpointLogCheck anchors i v` (`midpointLogCheck_of_logEntryCheck`).
-/

@[expose] public section

namespace DeGregorio.Certificates.Residual.LogTable

open CAS.Numerics CAS.Continuum RationalInterval

/-- The lower endpoint of anchor `a`, in units of `2⁻¹⁴⁴`. -/
def anchorLoUnits (a : ℕ) : ℕ :=
  cond (Nat.beq a 0) 0 <|
  cond (Nat.beq a 1) 686230919263430552381013397110509709295616 <|
  cond (Nat.beq a 2) 1351974243885594180441989626301176522735616 <|
  cond (Nat.beq a 3) 1998417917629004580060490991214894069579776 <|
  cond (Nat.beq a 4) 2626649466882454506252267751242346631528448 <|
  cond (Nat.beq a 5) 3237667008952712143689367676217357823377408 <|
  cond (Nat.beq a 6) 3832388792023449613987520140073832105902080 <|
  cond (Nat.beq a 7) 4411661495710462219122724367372963641556992 <|
  cond (Nat.beq a 8) 4976267480553434932281740781878240813776896 <|
  cond (Nat.beq a 9) 5526931142217338996228042160156737634566144 <|
  cond (Nat.beq a 10) 6064324499890416523217037755053638647021568 <|
  cond (Nat.beq a 11) 6589072127029840252987523577636408195547136 <|
  cond (Nat.beq a 12) 7101755515195822921567033191585152763953152 <|
  cond (Nat.beq a 13) 7602916947435889438534008533120587445305344 <|
  cond (Nat.beq a 14) 8093062945913568888108047786849166434500608 <|
  cond (Nat.beq a 15) 8572667348733586811020047715020840502296576 <|
  cond (Nat.beq a 16) 9042174062814846875438287545716985391218688 <|
  cond (Nat.beq a 17) 9501999532898378540181807758864930662514688 <|
  cond (Nat.beq a 18) 9952534961106869864563481563756481627553792 <|
  cond (Nat.beq a 19) 10394148306700441055880277172018161913954304 <|
  cond (Nat.beq a 20) 10827186091642854588308744161847606696214528 <|
  cond (Nat.beq a 21) 11251975034176244660369571170189631924731904 <|
  cond (Nat.beq a 22) 11668823529697301381690555296959332022747136 <|
  cond (Nat.beq a 23) 12078022995749257853848773973463393577730048 <|
  cond (Nat.beq a 24) 12479849095822808892403057549528277406711808 <|
  cond (Nat.beq a 25) 12874562854838296489425807685790817497120768 <|
  cond (Nat.beq a 26) 13262411677614093179949392622211375514517504 <|
  cond (Nat.beq a 27) 13643630280273106908154322291356378641465344 <|
  cond (Nat.beq a 28) 14018441543368281807720028327595226204995584 <|
  cond (Nat.beq a 29) 14387057294491803651495107371863476921171968 <|
  cond (Nat.beq a 30) 14749679027248765306172676280267020085231616 <|
  cond (Nat.beq a 31) 15106498562705263398655325300770628333207552 <|
    15457698658747239244624307340191624150908928

/-- The upper endpoint of anchor `a`, in units of `2⁻¹⁴⁴`. -/
def anchorHiUnits (a : ℕ) : ℕ :=
  cond (Nat.beq a 0) 0 <|
  cond (Nat.beq a 1) 686230919263430552381013397110514004262912 <|
  cond (Nat.beq a 2) 1351974243885594180441989626301180817702912 <|
  cond (Nat.beq a 3) 1998417917629004580060490991214898364547072 <|
  cond (Nat.beq a 4) 2626649466882454506252267751242350926495744 <|
  cond (Nat.beq a 5) 3237667008952712143689367676217362118344704 <|
  cond (Nat.beq a 6) 3832388792023449613987520140073836400869376 <|
  cond (Nat.beq a 7) 4411661495710462219122724367372967936524288 <|
  cond (Nat.beq a 8) 4976267480553434932281740781878245108744192 <|
  cond (Nat.beq a 9) 5526931142217338996228042160156741929533440 <|
  cond (Nat.beq a 10) 6064324499890416523217037755053642941988864 <|
  cond (Nat.beq a 11) 6589072127029840252987523577636412490514432 <|
  cond (Nat.beq a 12) 7101755515195822921567033191585157058920448 <|
  cond (Nat.beq a 13) 7602916947435889438534008533120591740272640 <|
  cond (Nat.beq a 14) 8093062945913568888108047786849170729467904 <|
  cond (Nat.beq a 15) 8572667348733586811020047715020844797263872 <|
  cond (Nat.beq a 16) 9042174062814846875438287545716989686185984 <|
  cond (Nat.beq a 17) 9501999532898378540181807758864934957481984 <|
  cond (Nat.beq a 18) 9952534961106869864563481563756485922521088 <|
  cond (Nat.beq a 19) 10394148306700441055880277172018166208921600 <|
  cond (Nat.beq a 20) 10827186091642854588308744161847610991181824 <|
  cond (Nat.beq a 21) 11251975034176244660369571170189636219699200 <|
  cond (Nat.beq a 22) 11668823529697301381690555296959336317714432 <|
  cond (Nat.beq a 23) 12078022995749257853848773973463397872697344 <|
  cond (Nat.beq a 24) 12479849095822808892403057549528281701679104 <|
  cond (Nat.beq a 25) 12874562854838296489425807685790821792088064 <|
  cond (Nat.beq a 26) 13262411677614093179949392622211379809484800 <|
  cond (Nat.beq a 27) 13643630280273106908154322291356382936432640 <|
  cond (Nat.beq a 28) 14018441543368281807720028327595230499962880 <|
  cond (Nat.beq a 29) 14387057294491803651495107371863481216139264 <|
  cond (Nat.beq a 30) 14749679027248765306172676280267024380198912 <|
  cond (Nat.beq a 31) 15106498562705263398655325300770632628174848 <|
    15457698658747239244624307340191628445876224

/-- The anchor numerators match the certified anchors. -/
private theorem anchorUnits_checked : ∀ a : Fin 33,
    (anchors a).lo * ((2 ^ 144 : ℕ) : ℚ) = anchorLoUnits a.val ∧
      (anchors a).hi * ((2 ^ 144 : ℕ) : ℚ) = anchorHiUnits a.val := by
  cega [fast]

private theorem anchorUnits_lt : natAll 33 (fun a ↦
    Nat.blt (anchorLoUnits a) (2 ^ 145) && Nat.blt (anchorHiUnits a) (2 ^ 145)) = true := by
  cega [fast]

/-- The lower anchor numerators in slots of 145 bits. -/
def anchorLoPack : ℕ := packSlots 145 33 anchorLoUnits

/-- The upper anchor numerators in slots of 145 bits. -/
def anchorHiPack : ℕ := packSlots 145 33 anchorHiUnits

private theorem slot_anchorLoPack {a : ℕ} (ha : a < 33) :
    slot 145 a anchorLoPack = anchorLoUnits a := by
  have h : ∀ k < 33, anchorLoUnits k < 2 ^ 145 := fun k hk ↦ by
    have := natAll_spec anchorUnits_lt hk
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1
  rw [anchorLoPack, slot_packed_eq h, ite_eq_left ha]

private theorem slot_anchorHiPack {a : ℕ} (ha : a < 33) :
    slot 145 a anchorHiPack = anchorHiUnits a := by
  have h : ∀ k < 33, anchorHiUnits k < 2 ^ 145 := fun k hk ↦ by
    have := natAll_spec anchorUnits_lt hk
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.2
  rw [anchorHiPack, slot_packed_eq h, ite_eq_left ha]

/-- The lower numerator of anchor `a`, read from its slot. -/
def anchorLoUnit (a : ℕ) : ℕ := slot 145 a anchorLoPack

/-- The upper numerator of anchor `a`, read from its slot. -/
def anchorHiUnit (a : ℕ) : ℕ := slot 145 a anchorHiPack

private theorem anchors_lo_eq {a : ℕ} (ha : a < 33) :
    (anchors ⟨a, ha⟩).lo = (anchorLoUnit a : ℚ) / 2 ^ 144 := by
  rw [anchorLoUnit, slot_anchorLoPack ha, ← (anchorUnits_checked ⟨a, ha⟩).1]
  push_cast
  field_simp
  norm_num

private theorem anchors_hi_eq {a : ℕ} (ha : a < 33) :
    (anchors ⟨a, ha⟩).hi = (anchorHiUnit a : ℚ) / 2 ^ 144 := by
  rw [anchorHiUnit, slot_anchorHiPack ha, ← (anchorUnits_checked ⟨a, ha⟩).2]
  push_cast
  field_simp
  norm_num

/-- The anchored lower endpoint of `log (N / D)` in units of `2⁻¹⁴⁴`, as a pair of natural
numbers standing for their difference. -/
def natLargeLower (N D : ℕ) : ℕ × ℕ :=
  (Nat.add (Nat.add (anchorLoUnit (natAnchor N D)) (Nat.mul 2 (natShortSeries N D).1.1))
      (Nat.mul (natScale N D) (anchorLoUnit 32)),
    Nat.mul 2 (natShortSeries N D).2)

/-- The anchored upper endpoint of `log (N / D)` in units of `2⁻¹⁴⁴`. -/
def natLargeUpper (N D : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (anchorHiUnit (natAnchor N D)) (Nat.mul 2 (natShortSeries N D).1.2))
      (Nat.mul 2 (natShortSeries N D).2)) (Nat.mul (natScale N D) (anchorHiUnit 32))

/-- The reduced argument of `N / D` lies in `[1, 2)`. -/
def natLargeRange (N D : ℕ) : Bool :=
  Nat.ble (natShortDen N D) (Nat.mul 32 N) && Nat.blt (Nat.mul 32 N) (Nat.mul 2 (natShortDen N D))

/-- The anchored logarithm of `N / D` has the endpoints of the natural replay. -/
private theorem anchoredLogLargeInterval_units {N D : ℕ} (hD : 0 < D) (h : natLargeRange N D = true)
    {x : ℚ} (hx : 0 < x) (hxe : x = (N : ℚ) / D) :
    (anchoredLogLargeInterval anchors x hx).lo * 2 ^ 144 =
        ((natLargeLower N D).1 : ℚ) - (natLargeLower N D).2 ∧
      (anchoredLogLargeInterval anchors x hx).hi * 2 ^ 144 = (natLargeUpper N D : ℚ) := by
  simp only [natLargeRange, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨hlo, hhi⟩ := anchoredLogLargeInterval_eq anchors hD h.1 h.2 hx hxe
  have h32lo : (anchors 32).lo = (anchorLoUnit 32 : ℚ) / 2 ^ 144 :=
    anchors_lo_eq (a := 32) (by norm_num)
  have h32hi : (anchors 32).hi = (anchorHiUnit 32 : ℚ) / 2 ^ 144 :=
    anchors_hi_eq (a := 32) (by norm_num)
  rw [hlo, hhi, anchors_lo_eq, anchors_hi_eq, h32lo, h32hi]
  simp only [natLargeLower, natLargeUpper, Nat.add_eq, Nat.mul_eq]
  push_cast
  constructor <;> ring

/-- The natural check of the stored code `v` of entry `i`: the argument `(2 i + 1) / 1600` is
inverted below one, its reduced argument lies in `[1, 2)`, and the anchored endpoints lie in the
stored interval `[v / 2⁹⁶ - 8, (v + 8) / 2⁹⁶ - 8]`, compared on the grid of 144 bits. -/
def logEntryCheck (i v : ℕ) : Bool :=
  cond (Nat.blt i 800)
    (natLargeRange 1600 (2 * i + 1) &&
      Nat.ble (Nat.add (Nat.shiftLeft v 48) (natLargeUpper 1600 (2 * i + 1)))
        (Nat.shiftLeft 8 144) &&
      Nat.ble (Nat.add (Nat.shiftLeft 8 144) (natLargeLower 1600 (2 * i + 1)).2)
        (Nat.add (Nat.shiftLeft (Nat.add v 8) 48) (natLargeLower 1600 (2 * i + 1)).1))
    (natLargeRange (2 * i + 1) 1600 &&
      Nat.ble (Nat.add (Nat.shiftLeft v 48) (natLargeLower (2 * i + 1) 1600).2)
        (Nat.add (Nat.shiftLeft 8 144) (natLargeLower (2 * i + 1) 1600).1) &&
      Nat.ble (Nat.add (natLargeUpper (2 * i + 1) 1600) (Nat.shiftLeft 8 144))
        (Nat.shiftLeft (Nat.add v 8) 48))

/-- **A natural check certifies the stored logarithm.** -/
theorem midpointLogCheck_of_logEntryCheck {i v : ℕ} (hi : i < 16000)
    (h : logEntryCheck i v = true) : midpointLogCheck anchors i v = true := by
  have hq : midpointLogArgument ⟨i, hi⟩ = ((2 * i + 1 : ℕ) : ℚ) / ((1600 : ℕ) : ℚ) := by
    unfold midpointLogArgument
    push_cast
    ring
  have hV : ((Nat.shiftLeft v 48 : ℕ) : ℚ) = (v : ℚ) * 2 ^ 48 := by
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    push_cast
    ring
  have hW : ((Nat.shiftLeft (Nat.add v 8) 48 : ℕ) : ℚ) = ((v : ℚ) + 8) * 2 ^ 48 := by
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.add_eq]
    push_cast
    ring
  have hC : ((Nat.shiftLeft 8 144 : ℕ) : ℚ) = 8 * 2 ^ 144 := by
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    push_cast
    ring
  unfold midpointLogCheck
  simp only [hi, ↓reduceDIte, decide_eq_true_eq]
  unfold anchoredLogInterval
  change (v : ℚ) / 2 ^ 96 - 8 ≤ _ ∧ _ ≤ ((v : ℚ) + 8) / 2 ^ 96 - 8
  by_cases hlow : i < 800
  · have hq1 : midpointLogArgument ⟨i, hi⟩ < 1 := by
      rw [hq, div_lt_one (by norm_num)]
      exact_mod_cast (show 2 * i + 1 < 1600 by omega)
    simp only [hq1, ↓reduceIte, neg_lo, neg_hi]
    rw [logEntryCheck, show Nat.blt i 800 = true from Nat.blt_eq.mpr hlow, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨hR, h1⟩, h2⟩ := h
    obtain ⟨hlo, hhi⟩ := anchoredLogLargeInterval_units (N := 1600) (D := 2 * i + 1) (by omega)
      hR (x := (midpointLogArgument ⟨i, hi⟩)⁻¹) (inv_pos.mpr (by rw [hq]; positivity))
      (by rw [hq, inv_div])
    have k1 : (((Nat.add (Nat.shiftLeft v 48) (natLargeUpper 1600 (2 * i + 1))) : ℕ) : ℚ) ≤
        ((Nat.shiftLeft 8 144 : ℕ) : ℚ) := by exact_mod_cast h1
    have k2 : (((Nat.add (Nat.shiftLeft 8 144) (natLargeLower 1600 (2 * i + 1)).2) : ℕ) : ℚ) ≤
        ((Nat.add (Nat.shiftLeft (Nat.add v 8) 48) (natLargeLower 1600 (2 * i + 1)).1 : ℕ) :
          ℚ) := by exact_mod_cast h2
    simp only [Nat.add_eq, Nat.cast_add] at k1 k2
    rw [hV, hC] at k1
    rw [hW, hC] at k2
    constructor <;> linarith
  · have hq1 : ¬midpointLogArgument ⟨i, hi⟩ < 1 := by
      rw [hq, not_lt, le_div_iff₀ (by norm_num), one_mul]
      exact_mod_cast (show 1600 ≤ 2 * i + 1 by omega)
    simp only [hq1, ↓reduceIte]
    rw [logEntryCheck, show Nat.blt i 800 = false from
      Bool.eq_false_iff.mpr fun hb ↦ hlow (Nat.blt_eq.mp hb), Bool.cond_false] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨hR, h1⟩, h2⟩ := h
    obtain ⟨hlo, hhi⟩ := anchoredLogLargeInterval_units (N := 2 * i + 1) (D := 1600) (by omega)
      hR (x := midpointLogArgument ⟨i, hi⟩) (by rw [hq]; positivity) hq
    have k1 : (((Nat.add (Nat.shiftLeft v 48) (natLargeLower (2 * i + 1) 1600).2) : ℕ) : ℚ) ≤
        ((Nat.add (Nat.shiftLeft 8 144) (natLargeLower (2 * i + 1) 1600).1 : ℕ) : ℚ) := by
      exact_mod_cast h1
    have k2 : (((Nat.add (natLargeUpper (2 * i + 1) 1600) (Nat.shiftLeft 8 144)) : ℕ) : ℚ) ≤
        ((Nat.shiftLeft (Nat.add v 8) 48 : ℕ) : ℚ) := by exact_mod_cast h2
    simp only [Nat.add_eq, Nat.cast_add] at k1 k2
    rw [hV, hC] at k1
    rw [hW, hC] at k2
    constructor <;> linarith

end DeGregorio.Certificates.Residual.LogTable
