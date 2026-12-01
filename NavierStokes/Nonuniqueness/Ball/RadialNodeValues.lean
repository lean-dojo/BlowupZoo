/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialModeIndex
public import NavierStokes.Nonuniqueness.Ball.RadialRule
public import CAS.Numerics.PackedRounding

/-!
# The radial factors at the nodes of the radial quadrature

The radial quadrature on `[0, 32]` uses `radialRule` on `24` panels; its node `i` on panel `p`
is `r = 32 (2p + 1 + ξᵢ) / 48`, so `s = r / 32 = radialNodeU p i / radialNodeV i` with
natural numerator and denominator (`radialNode_spec`). At each node,
`evenRadialNodeValue c p i` rounds the packed values of all even modes to signed 80-bit slots of
`2 ^ 48` times component `c` of their reduced radial factors, by one divide-and-conquer pass
(`roundRowByHalving`); `abs_evenRadialNodeValue_sub_le` bounds every slot by one half plus the
packed-evaluation and root-perturbation errors divided by `2 ^ 264`. The odd modes have the
same (`oddRadialNodeValue`, `abs_oddRadialNodeValue_sub_le`). With the frame weights,
`abs_basisFrameRadial_evenNode_sub_le` and `abs_basisFrameRadial_oddNode_sub_le` give the frame
coefficients of the basis functions at the nodes from the stored values.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics CAS.Continuum

/-- The node values are on the grid `2 ^ -radialNodeBits`. -/
abbrev radialNodeBits : ℕ := 48
/-- The shift from the packed values, on the grid `2 ^ -(240 + 72)`, to the node values. -/
abbrev radialNodeShift : ℕ := 264
/-- The slot width of the node values. -/
abbrev radialNodeWidth : ℕ := 80

/-- The numerator of `s` at node `i` of panel `p`. -/
def radialNodeU (p i : ℕ) : ℕ :=
  ((2 * (p : ℤ) + 1) * ((radialRuleNodes.getD i 0).den : ℤ) + (radialRuleNodes.getD i 0).num).toNat

/-- The denominator of `s` at node `i` of every panel. -/
def radialNodeV (i : ℕ) : ℕ := 48 * (radialRuleNodes.getD i 0).den

/-- `radialNodeU p i / radialNodeV i` is the node `i` of panel `p` of the radial rule on
`[0, 32]`, divided by `32`, and lies in `[0, 1]`. -/
theorem radialNode_spec {p : ℕ} (hp : p < 24) (i : Fin 32) :
    ((radialNodeU p i : ℝ) / radialNodeV i = radialRule.panelNode 0 32 24 p i / 32) ∧
      0 < radialNodeV i ∧ radialNodeU p i ≤ radialNodeV i := by
  set ξ : ℚ := radialRuleNodes.getD i 0 with hξ
  have hnode : radialRule.node i = ξ := rfl
  have hmem := radialRule_valid.mem_Icc i
  rw [hnode] at hmem
  have hden : (0 : ℤ) < ξ.den := by exact_mod_cast ξ.den_pos
  have hξR : (ξ : ℝ) = (ξ.num : ℝ) / ξ.den := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hdenR : (0 : ℝ) < ξ.den := by exact_mod_cast ξ.den_pos
  have hnum_lo : -(ξ.den : ℤ) ≤ ξ.num := by
    have h1 : (-1 : ℝ) ≤ ξ.num / ξ.den := hξR ▸ hmem.1
    rw [le_div_iff₀ hdenR] at h1
    have : (-(ξ.den : ℝ)) ≤ ξ.num := by linarith
    exact_mod_cast this
  have hnum_hi : ξ.num ≤ (ξ.den : ℤ) := by
    have h1 : (ξ.num : ℝ) / ξ.den ≤ 1 := hξR ▸ hmem.2
    rw [div_le_iff₀ hdenR] at h1
    have : (ξ.num : ℝ) ≤ ξ.den := by linarith
    exact_mod_cast this
  have hU : ((radialNodeU p i : ℕ) : ℤ) = (2 * (p : ℤ) + 1) * ξ.den + ξ.num := by
    unfold radialNodeU
    rw [← hξ, Int.toNat_of_nonneg (by nlinarith)]
  have hUR : (radialNodeU p i : ℝ) = (2 * (p : ℝ) + 1) * ξ.den + ξ.num := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) hU
    push_cast at this
    exact this
  have hVR : (radialNodeV i : ℝ) = 48 * ξ.den := by
    unfold radialNodeV; rw [← hξ]; push_cast; ring
  refine ⟨?_, by unfold radialNodeV; rw [← hξ]; positivity, ?_⟩
  · rw [hUR, hVR, HermiteRule.panelNode, HermiteRule.panelPoint, HermiteRule.panelPoint, hnode,
      hξR]
    field_simp
    push_cast
    ring
  · have : ((radialNodeU p i : ℕ) : ℤ) ≤ ((radialNodeV i : ℕ) : ℤ) := by
      rw [hU]
      unfold radialNodeV
      rw [← hξ]
      push_cast
      have hp' : (p : ℤ) ≤ 23 := by omega
      nlinarith
    exact_mod_cast this

/-- Reduction to the first `n` slots makes every slot at index at least `n` vanish. -/
theorem slot_mod_two_pow_of_le {w n k : ℕ} (hk : n ≤ k) (x : ℕ) :
    slot w k (x % 2 ^ (w * n)) = 0 := by
  rw [slot_eq, Nat.div_eq_of_lt, Nat.zero_mod]
  calc x % 2 ^ (w * n) < 2 ^ (w * n) := Nat.mod_lt _ (by positivity)
    _ ≤ 2 ^ (w * k) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hk)

set_option exponentiation.threshold 512 in
/-- The radial node error is below `2 ^ 300`. -/
theorem radialNodeError_lt : radialNodeError < 2 ^ 300 := by
  unfold radialNodeError
  norm_num

/-- Rounding the packed values of `n ≤ 2048` modes whose signed slots are below `2 ^ 335`. -/
theorem abs_roundRow_sub_le {n : ℕ} (hn : n ≤ 2048) {x : ℕ}
    (hx : ∀ k < n, |(signedSlot radialSlotWidth k x : ℝ)| < 2 ^ 335) {k : ℕ} (hk : k < n) :
    |(signedSlot radialNodeWidth k
        (roundRowByHalving radialSlotWidth radialNodeWidth radialNodeShift 11
          (Nat.mod x (Nat.pow 2 (radialSlotWidth * n)))) : ℝ) -
      (signedSlot radialSlotWidth k x : ℝ) / 2 ^ radialNodeShift| ≤ 1 / 2 := by
  set x' := Nat.mod x (Nat.pow 2 (radialSlotWidth * n)) with hx'
  have hx'eq : x' = x % 2 ^ (radialSlotWidth * n) := rfl
  have hfit (j : ℕ) (hj : j < n) := roundSlotBiased_fits (w := radialSlotWidth) (o :=
      radialNodeWidth)
    (s := radialNodeShift) (b := 71) (x := slot radialSlotWidth j x) (by norm_num) (by norm_num)
    (by
      have h := hx j hj
      unfold signedSlot at h
      push_cast at h
      exact h)
  have hall : ∀ j < 2 ^ 11, roundSlotBiased radialSlotWidth radialNodeWidth radialNodeShift (slot
      radialSlotWidth j x') <
      2 ^ radialNodeWidth := by
    intro j hj
    by_cases hjn : j < n
    · rw [hx'eq, slot_mod_two_pow hjn]
      exact (hfit j hjn).2
    · rw [hx'eq, slot_mod_two_pow_of_le (not_lt.mp hjn)]
      decide
  have hslot := (slot_roundRowByHalving 11 hall).2 k (by omega)
  have hkx : slot radialSlotWidth k x' = slot radialSlotWidth k x := by
    rw [hx'eq, slot_mod_two_pow hk]
  rw [hkx] at hslot
  have h := abs_roundSlotBiased_sub_le (w := radialSlotWidth) (o := radialNodeWidth) (s :=
      radialNodeShift)
    (x := slot radialSlotWidth k x) (by norm_num) (by norm_num) (hfit k hk).1
  unfold signedSlot
  rw [hslot]
  push_cast at h ⊢
  exact h

/-- The rounded radial values of the even modes, component `c`, at node `i` of panel `p`:
signed 80-bit slots of `2 ^ radialNodeBits` times the reduced radial factors. -/
def evenRadialNodeValue (c p i : ℕ) : ℕ :=
  roundRowByHalving radialSlotWidth radialNodeWidth radialNodeShift 11
    (Nat.mod (evenRadialNodeRowStored c (radialNodeU p i) (radialNodeV i))
      (Nat.pow 2 (radialSlotWidth * 1257)))

/-- The rounded radial values of the odd modes, component `c`, at node `i` of panel `p`. -/
def oddRadialNodeValue (c p i : ℕ) : ℕ :=
  roundRowByHalving radialSlotWidth radialNodeWidth radialNodeShift 11
    (Nat.mod (oddRadialNodeRowStored c (radialNodeU p i) (radialNodeV i))
      (Nat.pow 2 (radialSlotWidth * 1260)))

/-- A value rounded from `z / 2 ^ radialNodeShift`, with `z` within `e` of `2 ^ (radialPowerBits +
radialCoeffBits) R`, is within `1 / 2 + e / 2 ^ radialNodeShift` of `2 ^ radialNodeBits R`. -/
theorem abs_radialRound_sub_le {out z R e : ℝ} (h₁ : |out - z / 2 ^ radialNodeShift| ≤ 1 / 2)
    (h₂ : |z - 2 ^ (radialPowerBits + radialCoeffBits) * R| ≤ e) :
    |out - 2 ^ radialNodeBits * R| ≤ 1 / 2 + e / 2 ^ radialNodeShift := by
  have hpow : (2 : ℝ) ^ (radialPowerBits + radialCoeffBits) = 2 ^ radialNodeBits * 2 ^
      radialNodeShift := by
    rw [← pow_add]; norm_num [radialPowerBits, radialCoeffBits]
  have hD : (0 : ℝ) < 2 ^ radialNodeShift := by positivity
  have h₃ : |z / 2 ^ radialNodeShift - 2 ^ radialNodeBits * R| ≤ e / 2 ^ radialNodeShift := by
    rw [show z / 2 ^ radialNodeShift - 2 ^ radialNodeBits * R = (z - 2 ^ (radialPowerBits +
        radialCoeffBits) * R) /
      2 ^ radialNodeShift by rw [hpow]; field_simp, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right h₂ hD.le
  calc |out - 2 ^ radialNodeBits * R| ≤ |out - z / 2 ^ radialNodeShift| + |z / 2 ^ radialNodeShift
      - 2 ^ radialNodeBits * R| := abs_sub_le _ _ _
    _ ≤ 1 / 2 + e / 2 ^ radialNodeShift := add_le_add h₁ h₃

set_option exponentiation.threshold 512 in
/-- A value within the radial node error of `2 ^ (radialPowerBits + radialCoeffBits) R`, with
`|R| ≤ 2 ^ 22`, is below `2 ^ 335` in absolute value. -/
theorem abs_radialSlot_lt {z R : ℝ} (h : |z - 2 ^ (radialPowerBits + radialCoeffBits) * R| ≤
    radialNodeError) (hR : |R| ≤ 2 ^ 22) : |z| < 2 ^ 335 := by
  have hE := radialNodeError_lt
  have hpow : (2 : ℝ) ^ (radialPowerBits + radialCoeffBits) = 2 ^ 312 := by
    norm_num [radialPowerBits, radialCoeffBits]
  rw [hpow] at h
  have h1 : |2 ^ 312 * R| ≤ 2 ^ 312 * 2 ^ 22 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 312)]
    gcongr
  calc |z| ≤ |z - 2 ^ 312 * R| + |2 ^ 312 * R| := by
        have := abs_add_le (z - 2 ^ 312 * R) (2 ^ 312 * R); rwa [sub_add_cancel] at this
    _ ≤ 2 ^ 300 + 2 ^ 312 * 2 ^ 22 := add_le_add (h.trans hE.le) h1
    _ < 2 ^ 335 := by norm_num

/-- The rounded radial values of the even modes at the quadrature nodes, against the reduced
radial factors at the exact roots. -/
theorem abs_evenRadialNodeValue_sub_le {c : ℕ} (hc : c ≤ 1) {p : ℕ} (hp : p < 24) (i : Fin 32)
    (k : Fin 1257) :
    |(signedSlot radialNodeWidth k (evenRadialNodeValue c p i) : ℝ) - 2 ^ radialNodeBits *
        radialFactorReduced (evenRadialMode k) (evenRoot k) c
          (radialRule.panelNode 0 32 24 p i / 32)| ≤
      1 / 2 + (radialNodeError + 2 ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
        radialRootLipschitz (evenRadialMode k) ((evenRadialMode k).root radialRootExponent)
          radialRootError c)) / 2 ^ radialNodeShift := by
  obtain ⟨hs, hv, huv⟩ := radialNode_spec hp i
  have hs₀ : (0 : ℝ) ≤ (radialNodeU p i : ℝ) / radialNodeV i := by positivity
  have hs₁ : (radialNodeU p i : ℝ) / radialNodeV i ≤ 1 :=
    (div_le_one (by exact_mod_cast hv)).mpr (by exact_mod_cast huv)
  have hbound : ∀ j < 1257, |(signedSlot radialSlotWidth j
      (evenRadialNodeRowStored c (radialNodeU p i) (radialNodeV i)) : ℝ)| < 2 ^ 335 := by
    intro j hj
    have h := abs_evenRadialNodeRow_sub_le c hv huv hj
    rw [← evenRadialNodeRowStored_eq hc] at h
    exact abs_radialSlot_lt h
      (abs_radialFactorReduced_root_le (evenRadialMode_check ⟨j, hj⟩) c hs₀ hs₁)
  have hround := abs_roundRow_sub_le (n := 1257) (by norm_num) hbound k.isLt
  have hexact := abs_evenRadialNodeRowStored_sub_le hc hv huv k
  rw [hs] at hexact
  exact abs_radialRound_sub_le hround hexact

/-- The rounded radial values of the odd modes at the quadrature nodes, against the reduced
radial factors at the exact roots. -/
theorem abs_oddRadialNodeValue_sub_le {c : ℕ} (hc : c ≤ 1) {p : ℕ} (hp : p < 24) (i : Fin 32)
    (k : Fin 1260) :
    |(signedSlot radialNodeWidth k (oddRadialNodeValue c p i) : ℝ) - 2 ^ radialNodeBits *
        radialFactorReduced (oddRadialMode k) (oddRoot k) c
          (radialRule.panelNode 0 32 24 p i / 32)| ≤
      1 / 2 + (radialNodeError + 2 ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
        radialRootLipschitz (oddRadialMode k) ((oddRadialMode k).root radialRootExponent)
          radialRootError c)) / 2 ^ radialNodeShift := by
  obtain ⟨hs, hv, huv⟩ := radialNode_spec hp i
  have hs₀ : (0 : ℝ) ≤ (radialNodeU p i : ℝ) / radialNodeV i := by positivity
  have hs₁ : (radialNodeU p i : ℝ) / radialNodeV i ≤ 1 :=
    (div_le_one (by exact_mod_cast hv)).mpr (by exact_mod_cast huv)
  have hbound : ∀ j < 1260, |(signedSlot radialSlotWidth j
      (oddRadialNodeRowStored c (radialNodeU p i) (radialNodeV i)) : ℝ)| < 2 ^ 335 := by
    intro j hj
    have h := abs_oddRadialNodeRow_sub_le c hv huv hj
    rw [← oddRadialNodeRowStored_eq hc] at h
    exact abs_radialSlot_lt h
      (abs_radialFactorReduced_root_le (oddRadialMode_check ⟨j, hj⟩) c hs₀ hs₁)
  have hround := abs_roundRow_sub_le (n := 1260) (by norm_num) hbound k.isLt
  have hexact := abs_oddRadialNodeRowStored_sub_le hc hv huv k
  rw [hs] at hexact
  exact abs_radialRound_sub_le hround hexact

/-- The frame coefficient `j` of the even basis function `i` at node `i'` of panel `p`, from the
rounded node values: the weight `radialFrameWeight` times the stored value over `2 ^
    radialNodeBits`, within
the weight times the error of `abs_evenRadialNodeValue_sub_le` over `2 ^ radialNodeBits`. -/
theorem abs_basisFrameRadial_evenNode_sub_le {p : ℕ} (hp : p < 24) (i' : Fin 32) (k : Fin 1257)
    (j : Fin 3) :
    |basisFrameRadial 32 (evenMode k).kind (evenMode k).degree (evenRoot k)
        (radialRule.panelNode 0 32 24 p i') j -
      radialFrameWeight (evenMode k).kind (evenRoot k) j *
        ((signedSlot radialNodeWidth k (evenRadialNodeValue (min (radialFrameComponent (evenMode
            k).kind j) 1)
          p i') : ℝ) / 2 ^ radialNodeBits)| ≤
      |radialFrameWeight (evenMode k).kind (evenRoot k) j| *
        ((1 / 2 + (radialNodeError + 2 ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
          radialRootLipschitz (evenRadialMode k) ((evenRadialMode k).root radialRootExponent)
            radialRootError
            (min (radialFrameComponent (evenMode k).kind j) 1))) / 2 ^ radialNodeShift) / 2 ^
                radialNodeBits) := by
  rw [basisFrameRadial_evenRoot_eq]
  set wt := radialFrameWeight (evenMode k).kind (evenRoot k) j
  by_cases hw : wt = 0
  · simp [hw]
  have hc : radialFrameComponent (evenMode k).kind j ≤ 1 := by
    rcases hk : (evenMode k).kind with _ | _
    · fin_cases j
      · simp [radialFrameComponent]
      · simp [radialFrameComponent]
      · exfalso; apply hw; simp [wt, hk, radialFrameWeight]
    · simp [radialFrameComponent]
  rw [min_eq_left hc]
  have h := abs_evenRadialNodeValue_sub_le hc hp i' k
  have h39 : (0 : ℝ) < 2 ^ radialNodeBits := by positivity
  rw [← mul_sub, abs_mul]
  gcongr
  rw [show radialFactorReduced (evenRadialMode k) (evenRoot k)
      (radialFrameComponent (evenMode k).kind j) (radialRule.panelNode 0 32 24 p i' / 32) -
      (signedSlot radialNodeWidth k (evenRadialNodeValue (radialFrameComponent (evenMode k).kind
          j) p i') : ℝ) /
        2 ^ radialNodeBits = -(((signedSlot radialNodeWidth k (evenRadialNodeValue
            (radialFrameComponent (evenMode k).kind j)
          p i') : ℝ) - 2 ^ radialNodeBits * radialFactorReduced (evenRadialMode k) (evenRoot k)
            (radialFrameComponent (evenMode k).kind j) (radialRule.panelNode 0 32 24 p i' / 32)) /
              2 ^ radialNodeBits) by field_simp; ring, abs_neg, abs_div, abs_of_pos h39]
  exact div_le_div_of_nonneg_right h h39.le

/-- The frame coefficient `j` of the odd basis function `i` at node `i'` of panel `p`, from the
rounded node values: the weight `radialFrameWeight` times the stored value over `2 ^
    radialNodeBits`, within
the weight times the error of `abs_oddRadialNodeValue_sub_le` over `2 ^ radialNodeBits`. -/
theorem abs_basisFrameRadial_oddNode_sub_le {p : ℕ} (hp : p < 24) (i' : Fin 32) (k : Fin 1260)
    (j : Fin 3) :
    |basisFrameRadial 32 (oddMode k).kind (oddMode k).degree (oddRoot k)
        (radialRule.panelNode 0 32 24 p i') j -
      radialFrameWeight (oddMode k).kind (oddRoot k) j *
        ((signedSlot radialNodeWidth k (oddRadialNodeValue (min (radialFrameComponent (oddMode
            k).kind j) 1)
          p i') : ℝ) / 2 ^ radialNodeBits)| ≤
      |radialFrameWeight (oddMode k).kind (oddRoot k) j| *
        ((1 / 2 + (radialNodeError + 2 ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
          radialRootLipschitz (oddRadialMode k) ((oddRadialMode k).root radialRootExponent)
            radialRootError
            (min (radialFrameComponent (oddMode k).kind j) 1))) / 2 ^ radialNodeShift) / 2 ^
                radialNodeBits) := by
  rw [basisFrameRadial_oddRoot_eq]
  set wt := radialFrameWeight (oddMode k).kind (oddRoot k) j
  by_cases hw : wt = 0
  · simp [hw]
  have hc : radialFrameComponent (oddMode k).kind j ≤ 1 := by
    rcases hk : (oddMode k).kind with _ | _
    · fin_cases j
      · simp [radialFrameComponent]
      · simp [radialFrameComponent]
      · exfalso; apply hw; simp [wt, hk, radialFrameWeight]
    · simp [radialFrameComponent]
  rw [min_eq_left hc]
  have h := abs_oddRadialNodeValue_sub_le hc hp i' k
  have h39 : (0 : ℝ) < 2 ^ radialNodeBits := by positivity
  rw [← mul_sub, abs_mul]
  gcongr
  rw [show radialFactorReduced (oddRadialMode k) (oddRoot k)
      (radialFrameComponent (oddMode k).kind j) (radialRule.panelNode 0 32 24 p i' / 32) -
      (signedSlot radialNodeWidth k (oddRadialNodeValue (radialFrameComponent (oddMode k).kind j)
          p i') : ℝ) /
        2 ^ radialNodeBits = -(((signedSlot radialNodeWidth k (oddRadialNodeValue
            (radialFrameComponent (oddMode k).kind j)
          p i') : ℝ) - 2 ^ radialNodeBits * radialFactorReduced (oddRadialMode k) (oddRoot k)
            (radialFrameComponent (oddMode k).kind j) (radialRule.panelNode 0 32 24 p i' / 32)) /
              2 ^ radialNodeBits) by field_simp; ring, abs_neg, abs_div, abs_of_pos h39]
  exact div_le_div_of_nonneg_right h h39.le

/-! ### Widened node rows for the assembly

`wideNodeRow row n` re-encodes the `n` slots of a rounded node row as the value plus `2 ^ 61`
in `210`-bit slots, the slot width of the assembly; `nodeRowCert` keeps it only when every value
lies below `2 ^ 61` in absolute value (`signedGuardCheck`), and is `0` otherwise. -/

/-- The value plus `2 ^ 61` of an 80-bit slot biased by `2 ^ 79`. -/
def nodeFactor (x : ℕ) : ℕ := Nat.sub x (2 ^ 79 - 2 ^ 61)

/-- The slots of a rounded node row as the value plus `2 ^ 61` in `210`-bit slots. -/
def wideNodeRow (row n : ℕ) : ℕ := packSlots 210 n fun a ↦ nodeFactor (slot 80 a row)

/-- The widened row when every value is below `2 ^ 61` in absolute value, else `0`. -/
def nodeRowCert (row n : ℕ) : ℕ :=
  if signedGuardCheck 80 62 n row then wideNodeRow row n else 0

end NavierStokes.Nonuniqueness.Ball
