/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.NodeRounding
public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.QData
public import NavierStokes.Nonuniqueness.Ball.QGram.QRowsError
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeFieldError
public import NavierStokes.Nonuniqueness.Ball.QGram.FieldRowsError

/-!
# The kernel value of a node against the pairing of its rows

At a node `s = u / v` of the Gram rule the kernel `gramNodeOut` runs on the sector data
`oddGramData` (or `evenGramData`), the entry rows `gramQRows qMatLit u v` and the moment row
`gramMomentZ`. These inputs satisfy `NodeInputs` (`oddNodeInputs`, `evenNodeInputs`): the entry
rows are the doubled two-sided rows `qHat u v` and the moment row is `momentFixed48`. When the flag
of the output is `1`, the two parts of every pair are within `gramNodeErr` of the pairing
`nodePairing` of the rounded field rows (`gramNodeOut_pair`, `abs_pairModel_sub_le`), with `α`,
`β` and `γ` the caps of the node over `2 ^ 56` and `2 ^ 52`: the field rows are within one unit of
their reflections since the angular rows are exactly two-sided (`angCoeff56_reflect`,
`psiCoeff_reflect`), and the sums of absolute values of the field rows are those of the pairing
rows (`sum_abs_uCoeff`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball

/-- Every stored 48-bit cosine moment numerator has magnitude at most `2^49`, including the central
frequency and indices outside the kernel window. -/
theorem abs_momentFixed48_le (r : ℕ) : |momentFixed48 r| ≤ 2 ^ 49 := by
  unfold momentFixed48
  generalize (if 798 ≤ r then r - 798 else 798 - r) = k
  simp only []
  split_ifs with h1 h2
  · simp
  · norm_num
  · have hk : 2 ≤ k := by omega
    have hk2 : 3 ≤ k * k - 1 := by
      have : 4 ≤ k * k := by nlinarith
      omega
    have hq : (2 ^ 49 + (k * k - 1) / 2) / (k * k - 1) ≤ 2 ^ 49 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have : (k * k - 1) / 2 ≤ k * k - 1 := Nat.div_le_self _ _
      nlinarith
    rw [abs_neg, Int.abs_natCast]
    have h := Nat.cast_le (α := ℤ) |>.mpr hq
    push_cast at h
    exact h

/-- The 199 rounded angular coefficients are exactly symmetric for cosine rows and antisymmetric for
sine rows about position 99. Their construction inserts signs after rounding, so there is no
reflection defect here. -/
theorem angCoeff56_reflect (isSin : Bool) (l : ℕ) {q : ℕ} (hq : q < 199) :
    angCoeff56 isSin l (198 - q) =
      if isSin then -angCoeff56 isSin l q else angCoeff56 isSin l q := by
  rcases lt_trichotomy q 99 with h | rfl | h
  · have h1 : ¬99 ≤ q := by omega
    have h2 : 99 ≤ 198 - q := by omega
    have h3 : 198 - q - 99 = 99 - q := by omega
    unfold angCoeff56
    simp only [h1, h2, h3, ↓reduceIte]
    cases isSin
    · simp
    · simp only [↓reduceIte]
      split_ifs <;> simp
  · cases isSin <;> simp [angCoeff56]
  · have h1 : 99 ≤ q := by omega
    have h2 : ¬99 ≤ 198 - q := by omega
    have h3 : 99 - (198 - q) = q - 99 := by omega
    unfold angCoeff56
    simp only [h1, h2, h3, ↓reduceIte]
    cases isSin
    · simp
    · simp only [↓reduceIte]
      split_ifs <;> simp

/-- Each group contribution has the reflection symmetry of its frame component: radial coefficients
are symmetric and tangential coefficients antisymmetric about position 99. -/
theorem psiTerm_reflect (F row0 row1 : ℕ) (cwOf : ModeGroup → ℕ → ℤ) (g : ModeGroup)
    (I : Fin 3) (a : ℕ) {q : ℕ} (hq : q < 199) :
    psiTerm F row0 row1 cwOf angA0Of angA1Of g I a (198 - q) =
      if compIsSin I then -psiTerm F row0 row1 cwOf angA0Of angA1Of g I a q
      else psiTerm F row0 row1 cwOf angA0Of angA1Of g I a q := by
  have h0 := angCoeff56_reflect false g.degree hq
  have h1 := angCoeff56_reflect true g.degree hq
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  unfold psiTerm angA0Of angA1Of
  fin_cases I
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, compIsSin, ne_eq, not_true_eq_false,
      decide_false, Bool.false_eq_true, h0]
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, compIsSin, ne_eq,
      not_false_eq_true, decide_true, h1]
    split_ifs <;> ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, compIsSin, ne_eq,
      not_false_eq_true, decide_true, h1]
    split_ifs <;> ring

/-- Summing arbitrary groups preserves the exact reflection symmetry of each unrounded field
component, independently of node validity or coefficient bounds. -/
theorem psiCoeff_reflect (L : List (ModeGroup × ℤ × ℤ × ℤ)) (F row0 row1 : ℕ)
    (cwOf : ModeGroup → ℕ → ℤ) (I : Fin 3) (a : ℕ) {q : ℕ} (hq : q < 199) :
    psiCoeff L F row0 row1 cwOf angA0Of angA1Of I a (198 - q) =
      if compIsSin I then -psiCoeff L F row0 row1 cwOf angA0Of angA1Of I a q
      else psiCoeff L F row0 row1 cwOf angA0Of angA1Of I a q := by
  unfold psiCoeff
  induction L with
  | nil => simp
  | cons gc L ih =>
    simp only [List.map_cons, List.sum_cons, psiTerm_reflect F row0 row1 cwOf gc.1 I a hq, ih]
    split_ifs <;> ring

/-- The rounded field rows are within one unit of their reflections. -/
theorem psiModel_reflect_le (D : GramData) (row0 row1 : ℕ) (cwOf : ModeGroup → ℕ → ℤ)
    (a : ℕ) (I : Fin 3) {q : ℕ} (hq : q < 199) :
    |(psiModel D row0 row1 cwOf angA0Of angA1Of a I q : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf angA0Of angA1Of a I (198 - q) : ℝ)
        else (psiModel D row0 row1 cwOf angA0Of angA1Of a I (198 - q) : ℝ))| ≤ 1 := by
  unfold psiModel
  rw [ite_eq_left hq, ite_eq_left (by omega : 198 - q < 199)]
  exact abs_zShift_reflect_le (g := 56) (by norm_num)
    (c := fun q ↦ psiCoeff D.groups D.F row0 row1 cwOf angA0Of angA1Of I a q)
    (fun q hq ↦ psiCoeff_reflect D.groups D.F row0 row1 cwOf I a hq) hq

/-! ### Sums of absolute values -/

/-- The absolute mass of the 597-slot forward packing is exactly the sum of the absolute masses of
its three 199-slot component rows. -/
theorem sum_abs_uCoeff (pa : Fin 3 → ℕ → ℤ) :
    ∑ x ∈ range 597, |uCoeff pa x| = ∑ I : Fin 3, ∑ q ∈ range 199, |pa I q| := by
  have e0 : ∑ x ∈ range 199, |uCoeff pa x| = ∑ q ∈ range 199, |pa 0 q| :=
    sum_congr rfl fun q hq ↦ by unfold uCoeff; rw [ite_eq_left (mem_range.mp hq)]
  have e1 : ∑ x ∈ range 199, |uCoeff pa (199 + x)| = ∑ q ∈ range 199, |pa 1 q| := by
    refine sum_congr rfl fun q hq ↦ ?_
    have hq := mem_range.mp hq
    unfold uCoeff
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 199 + q - 199 = q by omega]
  have e2 : ∑ x ∈ range 199, |uCoeff pa (199 + 199 + x)| = ∑ q ∈ range 199, |pa 2 q| := by
    refine sum_congr rfl fun q hq ↦ ?_
    have hq := mem_range.mp hq
    unfold uCoeff
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show 199 + 199 + q - 398 = q by omega]
  rw [show (597 : ℕ) = 199 + 199 + 199 from rfl, sum_range_add, sum_range_add, Fin.sum_univ_three,
    e0, e1, e2]

/-! ### The node rows read below the modes -/

/-- Truncating a node row above its first `N` signed 80-bit digits preserves every mode value with
index below `N`. -/
theorem nodeValue_mod {row N k : ℕ} (hk : k < N) :
    nodeValue (row % 2 ^ (80 * N)) k = nodeValue row k := by
  unfold nodeValue signedSlot
  rw [slot_mod_two_pow hk]

/-- Truncating a node row above mode `N-1` leaves a group contraction unchanged when the whole group
lies below `N`. -/
theorem uRound_mod {row N F : ℕ} {cw : ℕ → ℤ} {g : ModeGroup} (hg : g.start + g.size ≤ N)
    (a : ℕ) : uRound (row % 2 ^ (80 * N)) F cw g a = uRound row F cw g a := by
  unfold uRound groupSumCoeff
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [nodeValue_mod (by have := mem_range.mp hk; omega)]

/-- Truncating both radial node rows above `N` modes preserves all field coefficients when every
contributing group ends by `N`. -/
theorem psiCoeff_mod {L : List (ModeGroup × ℤ × ℤ × ℤ)} {N F row0 row1 : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} (hL : ∀ gc ∈ L, gc.1.start + gc.1.size ≤ N)
    (I : Fin 3) (a q : ℕ) :
    psiCoeff L F (row0 % 2 ^ (80 * N)) (row1 % 2 ^ (80 * N)) cwOf A0Of A1Of I a q =
      psiCoeff L F row0 row1 cwOf A0Of A1Of I a q := by
  unfold psiCoeff
  congr 1
  refine List.map_congr_left fun gc hgc ↦ ?_
  unfold psiTerm
  rw [uRound_mod (hL gc hgc), uRound_mod (hL gc hgc)]

/-- Every odd group ends within the 1,260-mode array, permitting truncation of node rows to
precisely that many digits. -/
theorem oddGramGroupData_end : ∀ gc ∈ oddGramGroupData, gc.1.start + gc.1.size ≤ 1260 := by
  intro gc hgc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgc
  have hok := oddGroupList_ok
  simp only [Bool.and_eq_true] at hok
  exact (groupFactsOk_mem hok.2 hg).2.2.2.1

/-- Every even group ends within the 1,257-mode array, permitting truncation of node rows to
precisely that many digits. -/
theorem evenGramGroupData_end : ∀ gc ∈ evenGramGroupData, gc.1.start + gc.1.size ≤ 1257 := by
  intro gc hgc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgc
  have hok := evenGroupList_ok
  simp only [Bool.and_eq_true] at hok
  exact (groupFactsOk_mem hok.2 hg).2.2.2.1

/-! ### The inputs of a node -/

/-- The literal coefficient-matrix family agrees as a function of entry and orientation with the
computed 64-bit matrices. -/
theorem qMatLit_eq_fun : qMatLit = fun s rev ↦ qMatrix64 s rev := funext₂ qMatLit_eq

/-- A positive node denominator and two rows fitting 1,260 signed mode slots supply all structural
input conditions for the 25-field odd Gram kernel. This establishes input validity before the
node guards are applied. -/
theorem oddNodeInputs {u v row0 row1 : ℕ} (hv : 0 < v) (h0 : row0 < 2 ^ (80 * 1260))
    (h1 : row1 < 2 ^ (80 * 1260)) :
    NodeInputs oddGramData 1260 (gramQRows qMatLit u v) gramMomentZ row0 row1 oddCwOf angA0Of
      angA1Of (qHat u v) momentFixed48 where
  sf := rfl
  f_pos := by norm_num [oddGramData]
  f_lt := by norm_num [oddGramData]
  n_le := le_refl _
  rows0 := h0
  rows1 := h1
  groups := by
    intro gc hgc
    have hD : oddGramData.groups = oddGramGroupData := oddGramGroupLits_eq
    rw [hD] at hgc
    exact oddGramGroupData_ok gc hgc
  ngroups := by
    have hD : oddGramData.groups = oddGramGroupData := oddGramGroupLits_eq
    rw [hD, oddGramGroupData, List.length_map]
    decide
  q_eq := fun s ↦ by rw [qMatLit_eq_fun]; exact gramQRows_get hv s
  q_fits := fun s ↦ zFits_qHat hv s
  q_supp := fun s _ hx ↦ qHat_eq_zero u v s hx
  μ_eq := gramMomentZ_eq
  μ_le := abs_momentFixed48_le

/-- A positive node denominator and two rows fitting 1,257 signed mode slots supply all structural
input conditions for the 19-field even Gram kernel, with its padded 20-slot field stride. -/
theorem evenNodeInputs {u v row0 row1 : ℕ} (hv : 0 < v) (h0 : row0 < 2 ^ (80 * 1257))
    (h1 : row1 < 2 ^ (80 * 1257)) :
    NodeInputs evenGramData 1257 (gramQRows qMatLit u v) gramMomentZ row0 row1 evenCwOf angA0Of
      angA1Of (qHat u v) momentFixed48 where
  sf := rfl
  f_pos := by norm_num [evenGramData]
  f_lt := by norm_num [evenGramData]
  n_le := by norm_num [evenGramData]
  rows0 := h0
  rows1 := h1
  groups := by
    intro gc hgc
    have hD : evenGramData.groups = evenGramGroupData := evenGramGroupLits_eq
    rw [hD] at hgc
    exact evenGramGroupData_ok gc hgc
  ngroups := by
    have hD : evenGramData.groups = evenGramGroupData := evenGramGroupLits_eq
    rw [hD, evenGramGroupData, List.length_map]
    decide
  q_eq := fun s ↦ by rw [qMatLit_eq_fun]; exact gramQRows_get hv s
  q_fits := fun s ↦ zFits_qHat hv s
  q_supp := fun s _ hx ↦ qHat_eq_zero u v s hx
  μ_eq := gramMomentZ_eq
  μ_le := abs_momentFixed48_le

/-! ### Continuity and sizes -/

/-- Every angular mode of each of the six compensation entries is continuous in the angle. -/
theorem continuous_compensationAngularMode (s : Fin 6) (n : ℕ) :
    Continuous (compensationAngularMode s n) := by
  unfold compensationAngularMode
  fin_cases s <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

/-- At a fixed radial argument, each normalized published compensation entry is continuous in the
angle because its coefficient expansion is finite. -/
theorem continuous_normalizedEntry (s : Fin 6) (t : ℝ) :
    Continuous (publishedCompensation.normalizedEntry s t) := by
  have h : publishedCompensation.normalizedEntry s t = fun θ ↦ ∑ m ∈ range 300,
      ∑ n ∈ range 150, (qNum s m n : ℝ) / 2 ^ 128 * compensationRadialMode s m t *
        compensationAngularMode s n θ := funext fun θ ↦ normalizedEntry_eq_sum s t θ
  rw [h]
  exact continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun n _ ↦
    continuous_const.mul (continuous_compensationAngularMode s n)

/-- Each odd field frame component is continuous in the angle at every fixed radius, including radii
outside the ball. -/
theorem continuous_oddFrame (a : Fin 25) (r : ℝ) (I : Fin 3) :
    Continuous fun θ ↦ oddFrame a r θ I := by
  unfold oddFrame
  exact continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (continuous_const.mul (continuous_basisFrameAngular _ _ I))

/-- Each even field frame component is continuous in the angle at every fixed radius, including
radii outside the ball. -/
theorem continuous_evenFrame (a : Fin 19) (r : ℝ) (I : Fin 3) :
    Continuous fun θ ↦ evenFrame a r θ I := by
  unfold evenFrame
  exact continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (continuous_const.mul (continuous_basisFrameAngular _ _ I))

/-- A crude bound of the pairing of a field with itself by the sizes of its rows. -/
theorem nodePairing_self_le {Qc : Fin 6 → ℕ → ℤ} {p : Fin 3 → ℕ → ℤ} {α γ : ℝ}
    (hγ0 : 0 ≤ γ) (hα : ∀ θ, ∑ I, |fieldTrig p I θ| ≤ α)
    (hγ : ∀ s θ, |entryTrig Qc s θ| ≤ γ) :
    nodePairing Qc p p ≤ 6 * (γ * α) ^ 2 := by
  rw [nodePairing_eq_integral]
  have hrow : ∀ i θ, |nodeRow Qc p i θ| ≤ γ * α := by
    intro i θ
    unfold nodeRow
    calc |∑ I, entryTrig Qc (compensationSlot i I) θ * fieldTrig p I θ|
        ≤ ∑ I, |entryTrig Qc (compensationSlot i I) θ * fieldTrig p I θ| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ I, γ * |fieldTrig p I θ| := sum_le_sum fun I _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hγ _ θ) (abs_nonneg _)
      _ = γ * ∑ I, |fieldTrig p I θ| := (mul_sum _ _ _).symm
      _ ≤ γ * α := mul_le_mul_of_nonneg_left (hα θ) hγ0
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) π, (∑ i, nodeRow Qc p i θ * nodeRow Qc p i θ) * sin θ ≤
      3 * (γ * α) ^ 2 * sin θ := by
    intro θ hθ
    have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    refine mul_le_mul_of_nonneg_right ?_ hs
    calc ∑ i, nodeRow Qc p i θ * nodeRow Qc p i θ ≤ ∑ _i : Fin 3, (γ * α) ^ 2 :=
          sum_le_sum fun i _ ↦ by
            have h2 : nodeRow Qc p i θ * nodeRow Qc p i θ = |nodeRow Qc p i θ| ^ 2 := by
              rw [sq_abs, sq]
            rw [h2]
            exact pow_le_pow_left₀ (abs_nonneg _) (hrow i θ) 2
      _ = 3 * (γ * α) ^ 2 := by simp
  have hc : Continuous fun θ ↦ (∑ i, nodeRow Qc p i θ * nodeRow Qc p i θ) * sin θ :=
    (continuous_finsetSum _ fun i _ ↦
      (continuous_nodeRow Qc p i).mul (continuous_nodeRow Qc p i)).mul continuous_sin
  calc ∫ θ in (0 : ℝ)..π, (∑ i, nodeRow Qc p i θ * nodeRow Qc p i θ) * sin θ
      ≤ ∫ θ in (0 : ℝ)..π, 3 * (γ * α) ^ 2 * sin θ :=
        intervalIntegral.integral_mono_on pi_pos.le (hc.intervalIntegrable _ _)
          ((continuous_const.mul continuous_sin).intervalIntegrable _ _) hpt
    _ = 6 * (γ * α) ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
        ring

/-- A total absolute numerator mass of at most `α * 2^56` bounds the sum of magnitudes of the three
synthesized field components by `α` at every angle. -/
theorem sum_abs_fieldTrig_le {p : Fin 3 → ℕ → ℤ} {α : ℝ}
    (h : ∑ I : Fin 3, ∑ q ∈ range 199, |(p I q : ℝ)| ≤ α * 2 ^ 56) (θ : ℝ) :
    ∑ I, |fieldTrig p I θ| ≤ α := by
  have h1 : ∀ I, |fieldTrig p I θ| ≤ (∑ q ∈ range 199, |(p I q : ℝ)|) / 2 ^ 56 := by
    intro I
    refine (abs_trigSum_le_sum_abs _ _ _ _).trans (le_of_eq ?_)
    rw [sum_div]
    refine sum_congr rfl fun q _ ↦ ?_
    unfold fieldReal
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
  calc ∑ I, |fieldTrig p I θ| ≤ ∑ I : Fin 3, (∑ q ∈ range 199, |(p I q : ℝ)|) / 2 ^ 56 :=
        sum_le_sum fun I _ ↦ h1 I
    _ = (∑ I : Fin 3, ∑ q ∈ range 199, |(p I q : ℝ)|) / 2 ^ 56 := (sum_div _ _ _).symm
    _ ≤ α := by rw [div_le_iff₀ (by positivity)]; exact h

/-! ### The error of one node -/

/-- The compensation-row error budget is nonnegative, as required when it weights field perturbation
estimates. -/
theorem qRowsError_nonneg : 0 ≤ qRowsError := by
  unfold qRowsError
  have := rhoError_nonneg
  positivity

/-- The odd field-row error budget is nonnegative, including its node, angular and rounding
contributions. -/
theorem oddPsiError_nonneg : 0 ≤ oddPsiError := by
  unfold oddPsiError
  have := nodeEta_nonneg
  positivity

/-- The even field-row error budget is nonnegative, including its node, angular and rounding
contributions. -/
theorem evenPsiError_nonneg : 0 ≤ evenPsiError := by
  unfold evenPsiError
  have := nodeEta_nonneg
  positivity

/-- The bound `εQ α + 3 (γ + εQ) εψ` of the rows of the fields at a node of the odd sector. -/
def oddNodeS : ℝ := qRowsError * 2 + 3 * (12 + qRowsError) * oddPsiError

/-- The bound `εQ α + 3 (γ + εQ) εψ` of the rows of the fields at a node of the even sector. -/
def evenNodeS : ℝ := qRowsError * 2 + 3 * (12 + qRowsError) * evenPsiError

/-- The error of one node of the odd sector: the rounding of the kernel and the errors of the
entry and field rows. -/
def oddNodeErr : ℝ :=
  gramNodeErr 2 2 12 + (√6 * (2 * oddNodeS * √(6 * (12 * 2) ^ 2)) + 6 * oddNodeS ^ 2)

/-- The error of one node of the even sector. -/
def evenNodeErr : ℝ :=
  gramNodeErr 2 2 12 + (√6 * (2 * evenNodeS * √(6 * (12 * 2) ^ 2)) + 6 * evenNodeS ^ 2)

/-- The integer forward-row cap `2^57` yields a real numerator mass cap `2 * 2^56` for the three
components, corresponding to normalized absolute mass two. -/
theorem psi_l1_real {f : Fin 3 → ℕ → ℤ}
    (h : ∑ x ∈ range 597, |uCoeff f x| ≤ ((2 ^ 57 : ℕ) : ℤ)) :
    ∑ I : Fin 3, ∑ q ∈ range 199, |(f I q : ℝ)| ≤ 2 * 2 ^ 56 := by
  rw [sum_abs_uCoeff] at h
  have h' := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h'
  linarith [show (2 : ℝ) ^ 57 = 2 * 2 ^ 56 by norm_num]

/-- The integer entry-row cap `12 * 2^52` gives the same bound after casting the coefficient sum to
the reals, corresponding to normalized absolute mass twelve. -/
theorem entry_l1_real {g : ℕ → ℤ} (h : ∑ x ∈ range 601, |g x| ≤ ((12 * 2 ^ 52 : ℕ) : ℤ)) :
    ∑ x ∈ range 601, |(g x : ℝ)| ≤ 12 * 2 ^ 52 := by
  have h' := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h'
  exact h'.trans (le_of_eq (by norm_num))

/-- A field synthesized from truncated node rows equals the synthesis of the untruncated group
coefficients rounded by 56 bits, provided all groups lie within the retained modes. -/
theorem fieldTrig_psiModel_mod {D : GramData} {L : List (ModeGroup × ℤ × ℤ × ℤ)} {N F : ℕ}
    {row0 row1 : ℕ} {cwOf : ModeGroup → ℕ → ℤ} (hDg : D.groups = L) (hDF : D.F = F)
    (hL : ∀ gc ∈ L, gc.1.start + gc.1.size ≤ N) (c : ℕ) (I : Fin 3) (θ : ℝ) :
    fieldTrig (psiModel D (row0 % 2 ^ (80 * N)) (row1 % 2 ^ (80 * N)) cwOf angA0Of angA1Of c)
        I θ =
      trigSum 99 (fun q ↦ (zShift 56 (psiCoeff L F row0 row1 cwOf angA0Of angA1Of I c q) : ℝ) /
        2 ^ 56) (compIsSin I) θ := by
  unfold fieldTrig
  refine trigSum_congr (fun q hq ↦ ?_) _ θ
  unfold fieldReal psiModel
  rw [ite_eq_left (by omega), hDg, hDF, psiCoeff_mod hL]

/-- Kernel rounding error and the bilinear row-perturbation estimate combine by the triangle
inequality. Bounding both self-pairings by `6*(12*2)^2` replaces their square roots with one
common constant. -/
theorem node_combine {K NP T Na Nb e s : ℝ} (hround : |K - NP| ≤ e)
    (hB3 : |NP - T| ≤ √6 * (s * √Nb + s * √Na) + 6 * s * s) (hNa : Na ≤ 6 * (12 * 2) ^ 2)
    (hNb : Nb ≤ 6 * (12 * 2) ^ 2) (hs : 0 ≤ s) :
    |K - T| ≤ e + (√6 * (2 * s * √(6 * (12 * 2) ^ 2)) + 6 * s ^ 2) := by
  have hsa := Real.sqrt_le_sqrt hNa
  have hsb := Real.sqrt_le_sqrt hNb
  have h6 : 0 ≤ √6 := Real.sqrt_nonneg _
  have key : √6 * (s * √Nb + s * √Na) ≤ √6 * (2 * s * √(6 * (12 * 2) ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ h6
    nlinarith [mul_le_mul_of_nonneg_left hsa hs, mul_le_mul_of_nonneg_left hsb hs]
  calc |K - T| ≤ |K - NP| + |NP - T| := abs_sub_le _ _ _
    _ ≤ e + (√6 * (s * √Nb + s * √Na) + 6 * s * s) := add_le_add hround hB3
    _ ≤ e + (√6 * (2 * s * √(6 * (12 * 2) ^ 2)) + 6 * s ^ 2) := by nlinarith [key]

/-- At `0 ≤ u/v ≤ 1`, a successful odd node flag certifies every ordered upper-triangular field
pairing against its physical angular integral at radius `32*u/v`. The encoded rational and `π/2`
parts are normalized by `2^104`, and the integral carries the factor `4*psiScale^2`. -/
theorem oddNode_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v)
    (hflag : slot 128 (25 * (25 + 1)) (gramNodeOut oddGramData (gramQRows qMatLit u v)
      gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
      (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (2 ^ 57) (12 * 2 ^ 52)) = 1)
    {a b : Fin 25} (hab : a ≤ b) :
    |(signedSlot 128 (2 * pairIdx 25 a b) (gramNodeOut oddGramData (gramQRows qMatLit u v)
          gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
          (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (2 ^ 57) (12 * 2 ^ 52)) : ℝ) / 2 ^ 104 +
        π / 2 * (signedSlot 128 (2 * pairIdx 25 a b + 1) (gramNodeOut oddGramData
          (gramQRows qMatLit u v) gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
          (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (2 ^ 57) (12 * 2 ^ 52)) : ℝ) / 2 ^ 104 -
      4 * psiScale ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, (∑ j, publishedCompensation.normalizedEntry (compensationSlot i j)
              (u * π / (2 * v)) θ * oddFrame a (32 * u / v) θ j) *
          (∑ k, publishedCompensation.normalizedEntry (compensationSlot i k)
              (u * π / (2 * v)) θ * oddFrame b (32 * u / v) θ k)) * sin θ| ≤
      oddNodeErr := by
  have hr0 : oddRadialValueAt 0 u v % 2 ^ (80 * 1260) < 2 ^ (80 * 1260) :=
    Nat.mod_lt _ (by positivity)
  have hr1 : oddRadialValueAt 1 u v % 2 ^ (80 * 1260) < 2 ^ (80 * 1260) :=
    Nat.mod_lt _ (by positivity)
  have hin := oddNodeInputs (u := u) hv hr0 hr1
  have hb : (b : ℕ) < oddGramData.nFields := b.isLt
  have hab' : (a : ℕ) ≤ b := hab
  obtain ⟨hR, hP⟩ := gramNodeOut_pair hin hflag hab' hb
  obtain ⟨hγZ, hαZ⟩ := gramNodeOut_l1 hin hflag
  have hR' : signedSlot 128 (2 * pairIdx 25 a b) (gramNodeOut oddGramData
      (gramQRows qMatLit u v) gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
      (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (2 ^ 57) (12 * 2 ^ 52)) = _ := hR
  have hP' : signedSlot 128 (2 * pairIdx 25 a b + 1) (gramNodeOut oddGramData
      (gramQRows qMatLit u v) gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
      (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (2 ^ 57) (12 * 2 ^ 52)) = _ := hP
  rw [hR', hP']
  have hαR : ∀ c < 25, ∑ I : Fin 3, ∑ q ∈ range 199,
      |(psiModel oddGramData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) oddCwOf angA0Of angA1Of c I q : ℝ)| ≤
        2 * 2 ^ 56 := fun c hc ↦ psi_l1_real (hαZ c hc)
  have hγR : ∀ s, ∑ x ∈ range 601, |(qHat u v s x : ℝ)| ≤ 12 * 2 ^ 52 :=
    fun s ↦ entry_l1_real (hγZ s)
  have hround := abs_pairModel_sub_le (D := oddGramData)
    (row0 := oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
    (row1 := oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (cwOf := oddCwOf) (A0Of := angA0Of)
    (A1Of := angA1Of) (Qc := qHat u v) (μc := momentFixed48) (a := a) (b := b) (α := 2) (β := 2)
    (γ := 12) (isTwoSided_qHat u v) (fun k _ ↦ abs_momentFixed48_sub_le k)
    (fun I _ hq ↦ psiModel_reflect_le _ _ _ _ _ I hq)
    (fun J _ hn ↦ psiModel_reflect_le _ _ _ _ _ J hn)
    (hαR a a.isLt) (hαR b b.isLt) hγR
  have hD : oddGramData.groups = oddGramGroupData := oddGramGroupLits_eq
  have hfield : ∀ (c : Fin 25) (I : Fin 3) (θ : ℝ),
      |fieldTrig (psiModel oddGramData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) oddCwOf angA0Of angA1Of c) I θ -
        psiScale * oddFrame c (32 * u / v) θ I| ≤ oddPsiError := by
    intro c I θ
    rw [fieldTrig_psiModel_mod hD rfl oddGramGroupData_end]
    exact abs_trigSum_oddPsi_sub_le hv huv c I θ
  have hentry : ∀ s θ, |entryTrig (qHat u v) s θ -
      2 * publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ| ≤ qRowsError :=
    fun s θ ↦ abs_trigSum_qHat_sub_le hv s θ
  have hαθ : ∀ (c : Fin 25) θ, ∑ I, |fieldTrig (psiModel oddGramData
      (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
      oddCwOf angA0Of angA1Of c) I θ| ≤ 2 :=
    fun c θ ↦ sum_abs_fieldTrig_le (hαR c c.isLt) θ
  have hγθ : ∀ s θ, |entryTrig (qHat u v) s θ| ≤ 12 := fun s θ ↦
    (abs_trigSum_qHat_le u v s θ).trans (by rw [div_le_iff₀ (by positivity)]; exact hγR s)
  have hB3 := abs_nodePairing_sub_le (cψ := psiScale)
    (E := fun s θ ↦ publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ)
    (fa := fun θ I ↦ oddFrame a (32 * u / v) θ I) (fb := fun θ I ↦ oddFrame b (32 * u / v) θ I)
    (fun s ↦ continuous_normalizedEntry s _) (fun I ↦ continuous_oddFrame a _ I)
    (fun I ↦ continuous_oddFrame b _ I) hentry (hfield a) (hfield b) (hαθ a) (hαθ b) hγθ
  beta_reduce at hB3
  have hNa := nodePairing_self_le (by norm_num) (hαθ a) hγθ
  have hNb := nodePairing_self_le (by norm_num) (hαθ b) hγθ
  have hS : 0 ≤ oddNodeS := by
    unfold oddNodeS
    have := qRowsError_nonneg
    have := oddPsiError_nonneg
    positivity
  exact node_combine hround hB3 hNa hNb hS

/-- At `0 ≤ u/v ≤ 1`, a successful even node flag certifies every ordered upper-triangular field
pairing against its physical angular integral at radius `32*u/v`. The encoded rational and `π/2`
parts are normalized by `2^104`, and the integral carries the factor `4*psiScale^2`. -/
theorem evenNode_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v)
    (hflag : slot 128 (19 * (19 + 1)) (gramNodeOut evenGramData (gramQRows qMatLit u v)
      gramMomentZ (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
      (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) (2 ^ 57) (12 * 2 ^ 52)) = 1)
    {a b : Fin 19} (hab : a ≤ b) :
    |(signedSlot 128 (2 * pairIdx 19 a b) (gramNodeOut evenGramData (gramQRows qMatLit u v)
          gramMomentZ (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
          (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) (2 ^ 57) (12 * 2 ^ 52)) : ℝ) / 2 ^ 104 +
        π / 2 * (signedSlot 128 (2 * pairIdx 19 a b + 1) (gramNodeOut evenGramData
          (gramQRows qMatLit u v) gramMomentZ (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
          (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) (2 ^ 57) (12 * 2 ^ 52)) : ℝ) / 2 ^ 104 -
      4 * psiScale ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, (∑ j, publishedCompensation.normalizedEntry (compensationSlot i j)
              (u * π / (2 * v)) θ * evenFrame a (32 * u / v) θ j) *
          (∑ k, publishedCompensation.normalizedEntry (compensationSlot i k)
              (u * π / (2 * v)) θ * evenFrame b (32 * u / v) θ k)) * sin θ| ≤
      evenNodeErr := by
  have hr0 : evenRadialValueAt 0 u v % 2 ^ (80 * 1257) < 2 ^ (80 * 1257) :=
    Nat.mod_lt _ (by positivity)
  have hr1 : evenRadialValueAt 1 u v % 2 ^ (80 * 1257) < 2 ^ (80 * 1257) :=
    Nat.mod_lt _ (by positivity)
  have hin := evenNodeInputs (u := u) hv hr0 hr1
  have hb : (b : ℕ) < evenGramData.nFields := b.isLt
  have hab' : (a : ℕ) ≤ b := hab
  obtain ⟨hR, hP⟩ := gramNodeOut_pair hin hflag hab' hb
  obtain ⟨hγZ, hαZ⟩ := gramNodeOut_l1 hin hflag
  have hR' : signedSlot 128 (2 * pairIdx 19 a b) (gramNodeOut evenGramData
      (gramQRows qMatLit u v) gramMomentZ (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
      (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) (2 ^ 57) (12 * 2 ^ 52)) = _ := hR
  have hP' : signedSlot 128 (2 * pairIdx 19 a b + 1) (gramNodeOut evenGramData
      (gramQRows qMatLit u v) gramMomentZ (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
      (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) (2 ^ 57) (12 * 2 ^ 52)) = _ := hP
  rw [hR', hP']
  have hαR : ∀ c < 19, ∑ I : Fin 3, ∑ q ∈ range 199,
      |(psiModel evenGramData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) evenCwOf angA0Of angA1Of c I q : ℝ)| ≤
        2 * 2 ^ 56 := fun c hc ↦ psi_l1_real (hαZ c hc)
  have hγR : ∀ s, ∑ x ∈ range 601, |(qHat u v s x : ℝ)| ≤ 12 * 2 ^ 52 :=
    fun s ↦ entry_l1_real (hγZ s)
  have hround := abs_pairModel_sub_le (D := evenGramData)
    (row0 := evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
    (row1 := evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) (cwOf := evenCwOf) (A0Of := angA0Of)
    (A1Of := angA1Of) (Qc := qHat u v) (μc := momentFixed48) (a := a) (b := b) (α := 2) (β := 2)
    (γ := 12) (isTwoSided_qHat u v) (fun k _ ↦ abs_momentFixed48_sub_le k)
    (fun I _ hq ↦ psiModel_reflect_le _ _ _ _ _ I hq)
    (fun J _ hn ↦ psiModel_reflect_le _ _ _ _ _ J hn)
    (hαR a a.isLt) (hαR b b.isLt) hγR
  have hD : evenGramData.groups = evenGramGroupData := evenGramGroupLits_eq
  have hfield : ∀ (c : Fin 19) (I : Fin 3) (θ : ℝ),
      |fieldTrig (psiModel evenGramData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) evenCwOf angA0Of angA1Of c) I θ -
        psiScale * evenFrame c (32 * u / v) θ I| ≤ evenPsiError := by
    intro c I θ
    rw [fieldTrig_psiModel_mod hD rfl evenGramGroupData_end]
    exact abs_trigSum_evenPsi_sub_le hv huv c I θ
  have hentry : ∀ s θ, |entryTrig (qHat u v) s θ -
      2 * publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ| ≤ qRowsError :=
    fun s θ ↦ abs_trigSum_qHat_sub_le hv s θ
  have hαθ : ∀ (c : Fin 19) θ, ∑ I, |fieldTrig (psiModel evenGramData
      (evenRadialValueAt 0 u v % 2 ^ (80 * 1257)) (evenRadialValueAt 1 u v % 2 ^ (80 * 1257))
      evenCwOf angA0Of angA1Of c) I θ| ≤ 2 :=
    fun c θ ↦ sum_abs_fieldTrig_le (hαR c c.isLt) θ
  have hγθ : ∀ s θ, |entryTrig (qHat u v) s θ| ≤ 12 := fun s θ ↦
    (abs_trigSum_qHat_le u v s θ).trans (by rw [div_le_iff₀ (by positivity)]; exact hγR s)
  have hB3 := abs_nodePairing_sub_le (cψ := psiScale)
    (E := fun s θ ↦ publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ)
    (fa := fun θ I ↦ evenFrame a (32 * u / v) θ I) (fb := fun θ I ↦ evenFrame b (32 * u / v) θ I)
    (fun s ↦ continuous_normalizedEntry s _) (fun I ↦ continuous_evenFrame a _ I)
    (fun I ↦ continuous_evenFrame b _ I) hentry (hfield a) (hfield b) (hαθ a) (hαθ b) hγθ
  beta_reduce at hB3
  have hNa := nodePairing_self_le (by norm_num) (hαθ a) hγθ
  have hNb := nodePairing_self_le (by norm_num) (hαθ b) hγθ
  have hS : 0 ≤ evenNodeS := by
    unfold evenNodeS
    have := qRowsError_nonneg
    have := evenPsiError_nonneg
    positivity
  exact node_combine hround hB3 hNa hNb hS
/-! ### The sizes of the node errors -/

/-- The rational upper bound `2.4495` for `√6` is used to turn the node perturbation estimate into a
rational error budget. -/
theorem sqrt_six_le : √6 ≤ 24495 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-- The common square-root self-pairing bound is at most `58.79`, allowing the final node error to
be estimated rationally. -/
theorem sqrt_3456_le : √(6 * (12 * 2) ^ 2) ≤ 5879 / 100 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-- For field absolute-mass caps two and entry cap twelve, internal kernel rounding contributes at
most `4 * 10^-12`. -/
theorem gramNodeErr_two_le : gramNodeErr 2 2 12 ≤ 4 / 10 ^ 12 := by
  refine (gramNodeErr_le (by norm_num) (by norm_num)).trans ?_
  norm_num

/-- The combined entry and field perturbation factor of an odd node is at most `377 * 10^-14`. -/
theorem oddNodeS_le : oddNodeS ≤ 377 / 10 ^ 14 := by
  have h1 := qRowsError_le
  have h2 := oddPsiError_le
  have h3 := qRowsError_nonneg
  have h4 := oddPsiError_nonneg
  unfold oddNodeS
  nlinarith

/-- The combined entry and field perturbation factor of an even node is at most `1457 * 10^-14`. -/
theorem evenNodeS_le : evenNodeS ≤ 1457 / 10 ^ 14 := by
  have h1 := qRowsError_le
  have h2 := evenPsiError_le
  have h3 := qRowsError_nonneg
  have h4 := evenPsiError_nonneg
  unfold evenNodeS
  nlinarith

/-- A nonnegative upper bound for the row-perturbation factor gives a rational upper bound for total
node error, using the common kernel error and the two square-root estimates. -/
theorem node_err_le {s S : ℝ} (hs : 0 ≤ s) (hS : s ≤ S) :
    gramNodeErr 2 2 12 + (√6 * (2 * s * √(6 * (12 * 2) ^ 2)) + 6 * s ^ 2) ≤
      4 / 10 ^ 12 + (24495 / 10000 * (2 * S * (5879 / 100)) + 6 * S ^ 2) := by
  have h6 := sqrt_six_le
  have h3 := sqrt_3456_le
  have h60 : 0 ≤ √6 := Real.sqrt_nonneg _
  have h30 : 0 ≤ √(6 * (12 * 2) ^ 2) := Real.sqrt_nonneg _
  have hA : 2 * s * √(6 * (12 * 2) ^ 2) ≤ 2 * S * (5879 / 100) :=
    mul_le_mul (by linarith) h3 h30 (by linarith)
  have hB : √6 * (2 * s * √(6 * (12 * 2) ^ 2)) ≤ 24495 / 10000 * (2 * S * (5879 / 100)) :=
    mul_le_mul h6 hA (by positivity) (by norm_num)
  have hC : s ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs hS 2
  have := gramNodeErr_two_le
  linarith

/-- **The error of a node of the odd sector** is at most `1.1 · 10 ^ (-9)`. -/
theorem oddNodeErr_le : oddNodeErr ≤ 11 / 10 ^ 10 := by
  have hs : 0 ≤ oddNodeS := by
    unfold oddNodeS
    have := qRowsError_nonneg
    have := oddPsiError_nonneg
    positivity
  refine (node_err_le hs oddNodeS_le).trans ?_
  norm_num

/-- **The error of a node of the even sector** is at most `4.3 · 10 ^ (-9)`. -/
theorem evenNodeErr_le : evenNodeErr ≤ 43 / 10 ^ 10 := by
  have hs : 0 ≤ evenNodeS := by
    unfold evenNodeS
    have := qRowsError_nonneg
    have := evenPsiError_nonneg
    positivity
  refine (node_err_le hs evenNodeS_le).trans ?_
  norm_num

end NavierStokes.Nonuniqueness.Ball
