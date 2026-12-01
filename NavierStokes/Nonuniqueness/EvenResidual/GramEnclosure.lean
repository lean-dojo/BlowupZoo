/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.GramBlocksStored
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.Tactic

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.EvenResidual.GramBlocksStored -- shake: keep

/-!
# Certified enclosures of the even kernel sums

The kernel sum of an even field `a < 19` is `2^-152` times a sum over the nodes of
`τ_i v_i + C_i p_i + 2 M_i m_i`, whose three parts cancel to about ten digits. With the exact
integer node sums of the blocks (`evGramBlocksSpec`) and `π ∈ [piLower, piUpper]` every sum is
enclosed to `2^-49`:

* `abs_evKernelGram_sub_le`: `|evKernelGram a - evGramCenter a / 2^80| ≤ 2^31 / 2^80`;
* `abs_evKernelDefectSum_sub_le`: the same for the signed defect sum;
* `evKernelDefectAbs_le`: `evKernelDefectAbs a ≤ evDefAbsHi a / 2^80`.

The centers are computed during elaboration from the block totals (`evGramCenterPack`) and the
kernel checks each enclosure as a rational inequality (`evGramEntryOk`, `evDefEntryOk`,
`evDefAbsOk`).
-/

@[expose] public noncomputable section

open CAS.Continuum.RationalInterval (piLower piUpper)

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics PDE.Analysis Finset NavierStokes.Nonuniqueness.Determinant

/-- The block total of the term `s` of the field `a`. -/
def evGramTot (s a : ℕ) : ℤ := gramTotal evGramBlockLitN fun l ↦ evGramBlockS l s a

/-- The center `2^80 (piLower A + B) / 2^152` of an even kernel sum, rounded. -/
def evGramCenterOf (V P X : ℤ) : ℤ :=
  round ((piLower * gramCoefA V P + gramCoefB X) / ((2 ^ 72 : ℕ) : ℚ))

/-- The even kernel sum with totals `V, P, X, EP, EX` is within `r / 2^80` of `c / 2^80`. -/
def evGramEntryOk (V P X EP EX c r : ℤ) : Bool :=
  decide (|piLower * gramCoefA V P + gramCoefB X - c * ((2 ^ 72 : ℕ) : ℚ)| +
    (piUpper - piLower) * |gramCoefA V P| + gramEntryErr EP EX ≤ r * ((2 ^ 72 : ℕ) : ℚ))

/-- The center `2^80 (piLower α - β / piLower) / 2^152` of an even defect sum, rounded. -/
def evDefCenterOf (P Q : ℤ) : ℤ :=
  round ((piLower * defCoefA P - defCoefB Q / piLower) / ((2 ^ 72 : ℕ) : ℚ))

/-- The even defect sum with totals `P, Q, EP, EQ` is within `r / 2^80` of `c / 2^80`. -/
def evDefEntryOk (P Q EP EQ c r : ℤ) : Bool :=
  decide (|piLower * defCoefA P - defCoefB Q / piLower - c * ((2 ^ 72 : ℕ) : ℚ)| +
    (piUpper - piLower) * |defCoefA P| + |defCoefB Q| * (1 / piLower - 1 / piUpper) + defErr EP EQ ≤
      r * ((2 ^ 72 : ℕ) : ℚ))

/-- The bound `2^80 piUpper RP / (4 · 1806 · 2^222)` of an even absolute defect sum, rounded up. -/
def evDefAbsOf (RP : ℤ) : ℤ :=
  ⌈piUpper * (RP : ℚ) / ((4 * 1806 * 2 ^ 222 : ℕ) : ℚ) * ((2 ^ 80 : ℕ) : ℚ)⌉

/-- The even absolute defect sum with total `RP` is at most `u / 2^80`. -/
def evDefAbsOk (RP u : ℤ) : Bool :=
  decide (piUpper * (RP : ℚ) / ((4 * 1806 * 2 ^ 222 : ℕ) : ℚ) ≤ u / ((2 ^ 80 : ℕ) : ℚ))

/-- The centers of the even kernel sums (slot `a`), of the defect sums (slot `19 + a`) and the
bounds of the absolute defect sums (slot `38 + a`), in signed slots of `128` bits. -/
def evGramCenterPack : ℕ :=
  CAS.Numerics.natSum 19 fun a ↦
    Nat.shiftLeft ((evGramCenterOf (evGramTot 0 a) (evGramTot 1 a) (evGramTot 2 a) +
      2 ^ 127).toNat) (128 * a) +
    Nat.shiftLeft ((evDefCenterOf (evGramTot 1 a) (evGramTot 5 a) + 2 ^ 127).toNat)
      (128 * (19 + a)) +
    Nat.shiftLeft ((evDefAbsOf (evGramTot 7 a) + 2 ^ 127).toNat) (128 * (38 + a))

/-- The stored centers and bounds. -/
def evGramCenterLit : ℕ := nat_literal% evGramCenterPack

/-- The center of the even kernel sum of `a`, at the scale `2^80`. -/
def evGramCenter (a : ℕ) : ℤ := signedSlot 128 a evGramCenterLit

/-- The center of the signed defect sum of `a`, at the scale `2^80`. -/
def evDefCenter (a : ℕ) : ℤ := signedSlot 128 (19 + a) evGramCenterLit

/-- The upper bound of the absolute defect sum of `a`, at the scale `2^80`. -/
def evDefAbsHi (a : ℕ) : ℤ := signedSlot 128 (38 + a) evGramCenterLit

/-- The radius of every enclosure, at the scale `2^80`. -/
def evGramRad : ℕ := 2 ^ 31

/-! ### The kernel checks -/

/-- For all nineteen fields, the stored Gram and signed-defect centers pass their rational enclosure
checks with radius `2^31` at scale `2^80`, and the absolute-defect upper bound passes its
one-sided check. -/
theorem evGramEntries_check : ∀ a : Fin 19,
    evGramEntryOk (evGramTot 0 a) (evGramTot 1 a) (evGramTot 2 a) (evGramTot 3 a)
      (evGramTot 4 a) (evGramCenter a) evGramRad = true ∧
    evDefEntryOk (evGramTot 1 a) (evGramTot 5 a) (evGramTot 3 a) (evGramTot 6 a)
      (evDefCenter a) evGramRad = true ∧
    evDefAbsOk (evGramTot 7 a) (evDefAbsHi a) = true := by
  cega [batch := 5]

/-! ### The enclosures from the checks -/

/-- An approximation `π A + B` of `2^152 G` with error `π E₁ + E₂` and a passing check enclose
`G`. -/
theorem abs_sub_le_of_evGramEntryOk {G : ℝ} {V P X EP EX c r : ℤ} (hEP : 0 ≤ EP)
    (hG : |2 ^ 152 * G - (Real.pi / (4 * 1806) * ((V : ℝ) + (P : ℝ) / 2 ^ 124) +
        (X : ℝ) / (2 * 1806 * 2 ^ 100))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) + (EX : ℝ) / (2 * 1806 * 2 ^ 100))
    (h : evGramEntryOk V P X EP EX c r = true) : |G - (c : ℝ) / 2 ^ 80| ≤ (r : ℝ) / 2 ^ 80 := by
  have hq := of_decide_eq_true h
  have hR := (Rat.cast_le (K := ℝ)).mpr hq
  have e72 : (((2 ^ 72 : ℕ) : ℚ) : ℝ) = 2 ^ 72 := by norm_num
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_abs, Rat.cast_intCast, e72,
    cast_gramCoefA, cast_gramCoefB, cast_gramEntryErr] at hR
  set A : ℝ := ((V : ℝ) * 2 ^ 124 + P) / (4 * 1806 * 2 ^ 124)
  set B : ℝ := (X : ℝ) / (2 * 1806 * 2 ^ 100)
  set lo : ℝ := ((piLower : ℚ) : ℝ)
  set hi : ℝ := ((piUpper : ℚ) : ℝ)
  have hπl : lo < Real.pi := piLo_lt_pi
  have hπh : Real.pi < hi := pi_lt_piHi
  have hEP' : (0 : ℝ) ≤ EP := by exact_mod_cast hEP
  have hA : Real.pi / (4 * 1806) * ((V : ℝ) + (P : ℝ) / 2 ^ 124) = Real.pi * A := by
    simp only [A]; ring
  rw [hA] at hG
  have key : 2 ^ 152 * G - (c : ℝ) * 2 ^ 72 = (2 ^ 152 * G - (Real.pi * A + B)) +
      (Real.pi - lo) * A + (lo * A + B - (c : ℝ) * 2 ^ 72) := by ring
  have h1 : |(Real.pi - lo) * A| ≤ (hi - lo) * |A| := by
    rw [abs_mul, abs_of_pos (by linarith)]
    gcongr
  have h2 : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) ≤
      hi * ((2 ^ 63 + 1) * (EP : ℝ) / (4 * 1806 * 2 ^ 124)) := by
    have : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) =
        Real.pi * ((2 ^ 63 + 1) * (EP : ℝ) / (4 * 1806 * 2 ^ 124)) := by ring
    rw [this]
    gcongr
  have hT : |2 ^ 152 * G - (c : ℝ) * 2 ^ 72| ≤ (r : ℝ) * 2 ^ 72 := by
    rw [key]
    refine (abs_add_three _ _ _).trans ?_
    have hs := add_le_add (add_le_add (hG.trans (add_le_add_left h2 _)) h1)
      (le_refl |lo * A + B - (c : ℝ) * 2 ^ 72|)
    refine hs.trans ?_
    linarith
  have e : G - (c : ℝ) / 2 ^ 80 = (2 ^ 152 * G - (c : ℝ) * 2 ^ 72) / 2 ^ 152 := by
    rw [eq_div_iff (by positivity)]
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 152), div_le_iff₀ (by positivity)]
  calc _ ≤ (r : ℝ) * 2 ^ 72 := hT
    _ = (r : ℝ) / 2 ^ 80 * 2 ^ 152 := by ring

/-- An approximation `π α - β / π` of `2^152 G` with error `π E₁ + E₂ / π` and a passing check
enclose `G`. -/
theorem abs_sub_le_of_evDefEntryOk {G : ℝ} {P Q EP EQ c r : ℤ} (hEP : 0 ≤ EP) (hEQ : 0 ≤ EQ)
    (hG : |2 ^ 152 * G - (Real.pi / (4 * 1806) * ((P : ℝ) / 2 ^ 124) -
        4 * 1806 / Real.pi * ((Q : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) +
        4 * 1806 / Real.pi * ((EQ : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)))
    (h : evDefEntryOk P Q EP EQ c r = true) : |G - (c : ℝ) / 2 ^ 80| ≤ (r : ℝ) / 2 ^ 80 := by
  have hq := of_decide_eq_true h
  have hR := (Rat.cast_le (K := ℝ)).mpr hq
  have e72 : (((2 ^ 72 : ℕ) : ℚ) : ℝ) = 2 ^ 72 := by norm_num
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_abs,
    Rat.cast_intCast, Rat.cast_one, e72, cast_defCoefA, cast_defCoefB, cast_defErr] at hR
  set α : ℝ := (P : ℝ) / (4 * 1806 * 2 ^ 124)
  set β : ℝ := 4 * 1806 * (Q : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)
  set lo : ℝ := ((piLower : ℚ) : ℝ)
  set hi : ℝ := ((piUpper : ℚ) : ℝ)
  have hπl : lo < Real.pi := piLo_lt_pi
  have hπh : Real.pi < hi := pi_lt_piHi
  have hlo : 0 < lo := piLo_pos
  have hπ := Real.pi_pos
  have hEP' : (0 : ℝ) ≤ EP := by exact_mod_cast hEP
  have hEQ' : (0 : ℝ) ≤ EQ := by exact_mod_cast hEQ
  have hA : Real.pi / (4 * 1806) * ((P : ℝ) / 2 ^ 124) -
      4 * 1806 / Real.pi * ((Q : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) =
        Real.pi * α - β / Real.pi := by
    simp only [α, β]
    field_simp
  rw [hA] at hG
  have key : 2 ^ 152 * G - (c : ℝ) * 2 ^ 72 = (2 ^ 152 * G - (Real.pi * α - β / Real.pi)) +
      (Real.pi - lo) * α - β * (1 / Real.pi - 1 / lo) + (lo * α - β / lo - (c : ℝ) * 2 ^ 72) := by
    field_simp
    ring
  have h1 : |(Real.pi - lo) * α| ≤ (hi - lo) * |α| := by
    rw [abs_mul, abs_of_pos (by linarith)]
    gcongr
  have h1' : |β * (1 / Real.pi - 1 / lo)| ≤ |β| * (1 / lo - 1 / hi) := by
    have hd : 1 / Real.pi - 1 / lo < 0 := by
      rw [sub_neg]
      exact one_div_lt_one_div_of_lt hlo hπl
    rw [abs_mul, abs_of_neg hd]
    have : 1 / hi ≤ 1 / Real.pi := (one_div_lt_one_div_of_lt hπ hπh).le
    gcongr
    linarith
  have h2 : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) ≤
      hi * ((2 ^ 63 + 1) * (EP : ℝ) / (4 * 1806 * 2 ^ 124)) := by
    have : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * (EP : ℝ)) =
        Real.pi * ((2 ^ 63 + 1) * (EP : ℝ) / (4 * 1806 * 2 ^ 124)) := by ring
    rw [this]
    gcongr
  have h3 : 4 * 1806 / Real.pi * ((EQ : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) ≤
      4 * 1806 / lo * ((EQ : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) := by
    gcongr
  have hT : |2 ^ 152 * G - (c : ℝ) * 2 ^ 72| ≤ (r : ℝ) * 2 ^ 72 := by
    rw [key]
    have h4 := abs_add_le ((2 ^ 152 * G - (Real.pi * α - β / Real.pi)) + (Real.pi - lo) * α -
      β * (1 / Real.pi - 1 / lo)) (lo * α - β / lo - (c : ℝ) * 2 ^ 72)
    have h5 := abs_sub ((2 ^ 152 * G - (Real.pi * α - β / Real.pi)) + (Real.pi - lo) * α)
      (β * (1 / Real.pi - 1 / lo))
    have h6 := abs_add_le (2 ^ 152 * G - (Real.pi * α - β / Real.pi)) ((Real.pi - lo) * α)
    linarith
  have e : G - (c : ℝ) / 2 ^ 80 = (2 ^ 152 * G - (c : ℝ) * 2 ^ 72) / 2 ^ 152 := by
    rw [eq_div_iff (by positivity)]
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 152), div_le_iff₀ (by positivity)]
  calc _ ≤ (r : ℝ) * 2 ^ 72 := hT
    _ = (r : ℝ) / 2 ^ 80 * 2 ^ 152 := by ring

/-! ### The kernel sums as node sums -/

/-- The scaled even kernel Gram sum is approximated by the totals of the velocity, pressure and
mixed integer node terms; the summed pressure and mixed rounding allowances bound its error. -/
theorem abs_evKernelGram_sub_approx (a : ℕ) :
    |2 ^ 152 * evKernelGram a - (Real.pi / (4 * 1806) *
        (((∑ i : Fin 1807, evNodeV i a : ℤ) : ℝ) + ((∑ i : Fin 1807, evNodeP i a : ℤ) : ℝ) /
          2 ^ 124) + ((∑ i : Fin 1807, evNodeX i a : ℤ) : ℝ) / (2 * 1806 * 2 ^ 100))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * ((∑ i : Fin 1807, evNodeEP i a : ℤ) : ℝ)) +
        ((∑ i : Fin 1807, evNodeEX i a : ℤ) : ℝ) / (2 * 1806 * 2 ^ 100) := by
  have h1 : 2 ^ 152 * evKernelGram a = ∑ i : Fin 1807,
      (splitTau 1806 i * evLitVel i a + splitPress 1 1806 i * evLitPress i a +
        splitMix 1 1806 i * (2 * evLitMix i a)) := by
    rw [evKernelGram, mul_sum]
    exact sum_congr rfl fun i _ ↦ by field_simp
  have h2 : Real.pi / (4 * 1806) * (((∑ i : Fin 1807, evNodeV i a : ℤ) : ℝ) +
      ((∑ i : Fin 1807, evNodeP i a : ℤ) : ℝ) / 2 ^ 124) +
      ((∑ i : Fin 1807, evNodeX i a : ℤ) : ℝ) / (2 * 1806 * 2 ^ 100) =
      ∑ i : Fin 1807, (Real.pi / (4 * 1806) * (evNodeV i a + evNodeP i a / 2 ^ 124) +
        evNodeX i a / (2 * 1806 * 2 ^ 100)) := by
    push_cast
    simp only [mul_add, mul_sum, sum_div, sum_add_distrib]
  have h3 : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 *
      ((∑ i : Fin 1807, evNodeEP i a : ℤ) : ℝ)) +
      ((∑ i : Fin 1807, evNodeEX i a : ℤ) : ℝ) / (2 * 1806 * 2 ^ 100) =
      ∑ i : Fin 1807, (Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * evNodeEP i a) +
        evNodeEX i a / (2 * 1806 * 2 ^ 100)) := by
    push_cast
    simp only [mul_sum, sum_div, sum_add_distrib]
  rw [h1, h2, h3, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ abs_evGramTerm_sub_le i a)

/-- The scaled signed defect sum is approximated by its pressure and reciprocal-weight totals, with
separate summed error allowances for the direct-π and reciprocal-π contributions. -/
theorem abs_evKernelDefectSum_sub_approx (a : ℕ) :
    |2 ^ 152 * evKernelDefectSum a - (Real.pi / (4 * 1806) *
        (((∑ i : Fin 1807, evNodeP i a : ℤ) : ℝ) / 2 ^ 124) - 4 * 1806 / Real.pi *
          (((∑ i : Fin 1807, evNodeQ i a : ℤ) : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * ((∑ i : Fin 1807, evNodeEP i a : ℤ) : ℝ)) +
        4 * 1806 / Real.pi *
          (((∑ i : Fin 1807, evNodeEQ i a : ℤ) : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) := by
  have h1 : 2 ^ 152 * evKernelDefectSum a = ∑ i : Fin 1807,
      splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i * evLitPress i a := by
    rw [evKernelDefectSum, mul_sum]
    exact sum_congr rfl fun i _ ↦ by field_simp
  have h2 : Real.pi / (4 * 1806) * (((∑ i : Fin 1807, evNodeP i a : ℤ) : ℝ) / 2 ^ 124) -
      4 * 1806 / Real.pi *
        (((∑ i : Fin 1807, evNodeQ i a : ℤ) : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) =
      ∑ i : Fin 1807, (Real.pi / (4 * 1806) * (evNodeP i a / 2 ^ 124) -
        4 * 1806 / Real.pi * (evNodeQ i a / (2 * (2 * 1806 * 2 ^ 100) ^ 2))) := by
    push_cast
    simp only [mul_sum, sum_div, sum_sub_distrib]
  have h3 : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 *
      ((∑ i : Fin 1807, evNodeEP i a : ℤ) : ℝ)) + 4 * 1806 / Real.pi *
        (((∑ i : Fin 1807, evNodeEQ i a : ℤ) : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) =
      ∑ i : Fin 1807, (Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * evNodeEP i a) +
        4 * 1806 / Real.pi * (evNodeEQ i a / (2 * (2 * 1806 * 2 ^ 100) ^ 2))) := by
    push_cast
    simp only [mul_sum, sum_div, sum_add_distrib]
  rw [h1, h2, h3, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ abs_evDefectTerm_sub_le i a)

private theorem evNodeEP_nonneg (i a : ℕ) : 0 ≤ evNodeEP i a :=
  mul_nonneg (nodeH_pos i).le (abs_nonneg _)

private theorem evNodeEQ_nonneg (i : Fin 1807) (a : ℕ) : 0 ≤ evNodeEQ i a := by
  have h1 := nodeHInv_nonneg i
  have h2 := sinGap_nonneg (n := 1806 - i) (by omega)
  have h3 := sinMid_nonneg (1806 - i)
  unfold evNodeEQ
  positivity

/-- For `s < 8` and `a < 19` the node terms `evNodeTerm s i a` sum over the `1807` nodes to
`evGramTot s a`, the total of the stored block sums. The proof is `sum_evNodeTerm_eq` applied to
`evGramBlocksSpec`, which joins the kernel checks of the 37 blocks. -/
private theorem evTot_eq {s a : ℕ} (hs : s < 8) (ha : a < 19) :
    ∑ i : Fin 1807, evNodeTerm s i a = evGramTot s a :=
  sum_evNodeTerm_eq evGramBlocksSpec hs ha

/-! ### The enclosures -/

/-- **The even kernel sums.** For `a < 19`, `evKernelGram a` lies within `2^-49` of the stored
center `evGramCenter a / 2^80`. -/
theorem abs_evKernelGram_sub_le {a : ℕ} (ha : a < 19) :
    |evKernelGram a - (evGramCenter a : ℝ) / 2 ^ 80| ≤ (evGramRad : ℝ) / 2 ^ 80 := by
  have h := (evGramEntries_check ⟨a, ha⟩).1
  have hG := abs_evKernelGram_sub_approx a
  have e0 := evTot_eq (s := 0) (by norm_num) ha
  have e1 := evTot_eq (s := 1) (by norm_num) ha
  have e2 := evTot_eq (s := 2) (by norm_num) ha
  have e3 := evTot_eq (s := 3) (by norm_num) ha
  have e4 := evTot_eq (s := 4) (by norm_num) ha
  simp only [evNodeTerm] at e0 e1 e2 e3 e4
  rw [e0, e1, e2, e3, e4] at hG
  have hEP : 0 ≤ evGramTot 3 a := by
    rw [← e3]
    exact sum_nonneg fun i _ ↦ evNodeEP_nonneg i a
  have := abs_sub_le_of_evGramEntryOk hEP hG h
  rwa [Int.cast_natCast] at this

/-- **The even signed defect sums.** -/
theorem abs_evKernelDefectSum_sub_le {a : ℕ} (ha : a < 19) :
    |evKernelDefectSum a - (evDefCenter a : ℝ) / 2 ^ 80| ≤ (evGramRad : ℝ) / 2 ^ 80 := by
  have h := (evGramEntries_check ⟨a, ha⟩).2.1
  have hG := abs_evKernelDefectSum_sub_approx a
  have e1 := evTot_eq (s := 1) (by norm_num) ha
  have e5 := evTot_eq (s := 5) (by norm_num) ha
  have e3 := evTot_eq (s := 3) (by norm_num) ha
  have e6 := evTot_eq (s := 6) (by norm_num) ha
  simp only [evNodeTerm] at e1 e5 e3 e6
  rw [e1, e5, e3, e6] at hG
  have hEP : 0 ≤ evGramTot 3 a := by
    rw [← e3]
    exact sum_nonneg fun i _ ↦ evNodeEP_nonneg i a
  have hEQ : 0 ≤ evGramTot 6 a := by
    rw [← e6]
    exact sum_nonneg fun i _ ↦ evNodeEQ_nonneg i a
  have := abs_sub_le_of_evDefEntryOk hEP hEQ hG h
  rwa [Int.cast_natCast] at this

/-- **The even absolute defect sums.** -/
theorem evKernelDefectAbs_le {a : ℕ} (ha : a < 19) :
    evKernelDefectAbs a ≤ (evDefAbsHi a : ℝ) / 2 ^ 80 := by
  have h := of_decide_eq_true (evGramEntries_check ⟨a, ha⟩).2.2
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast, Nat.cast_pow,
    Nat.cast_ofNat] at hR
  have e7 := evTot_eq (s := 7) (by norm_num) ha
  simp only [evNodeTerm] at e7
  rw [← e7] at hR
  push_cast at hR
  have hπh := pi_lt_piHi
  have hterm : ∀ i : Fin 1807,
      |splitDefect (splitTau 1806) (splitPress 1 1806) (splitMix 1 1806) i| *
        |(evLitPress i a : ℝ)| / 2 ^ 152 ≤ Real.pi / (4 * 1806 * 2 ^ 222) * evNodeRP i a := by
    intro i
    have hd := abs_splitDefect_one_le i
    rw [splitTau_eq] at hd
    have e : Real.pi / (4 * 1806 * 2 ^ 222) * (evNodeRP i a : ℝ) =
        (defRatio i : ℝ) / 2 ^ 70 * (Real.pi / (4 * 1806) * nodeH i) * |(evLitPress i a : ℝ)| /
          2 ^ 152 := by
      rw [evNodeRP]
      push_cast
      ring
    rw [e]
    gcongr
  calc evKernelDefectAbs a
      ≤ ∑ i : Fin 1807, Real.pi / (4 * 1806 * 2 ^ 222) * evNodeRP i a :=
        sum_le_sum fun i _ ↦ hterm i
    _ = Real.pi / (4 * 1806 * 2 ^ 222) * ∑ i : Fin 1807, (evNodeRP i a : ℝ) := by rw [mul_sum]
    _ ≤ ((piUpper : ℚ) : ℝ) / (4 * 1806 * 2 ^ 222) * ∑ i : Fin 1807, (evNodeRP i a : ℝ) := by
        have : 0 ≤ ∑ i : Fin 1807, (evNodeRP i a : ℝ) := sum_nonneg fun i _ ↦ by
          have : (0 : ℤ) ≤ evNodeRP i a :=
            mul_nonneg (mul_nonneg (by positivity) (nodeH_pos i).le) (abs_nonneg _)
          exact_mod_cast this
        gcongr
    _ ≤ evDefAbsHi a / 2 ^ 80 := by
        convert hR using 1
        ring

end NavierStokes.Nonuniqueness.EvenResidual
