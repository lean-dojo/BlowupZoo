/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableChain
public import NavierStokes.Nonuniqueness.Ball.QGram.TableCS

/-!
# The table kernel at a node, by Cauchy-Schwarz

The value `tabPairValue n out a b = R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of a pair of a kernel output
pairs the trigonometric rows `W_a`, `W_b` of the kernel up to the rounding `rE` of the pairings,
and the rows are within `ρ` of the targets `X_a`, `X_b` pointwise
(`evenTableNode_facts`, `oddTableNode_facts`). With the Cauchy-Schwarz inequality of `sinForm`
(`abs_sub_sinForm_le_of_approx`) the value of every pair `a ≤ b` is within
`rE + √6 ρ (√(K_aa + rE) + √(K_bb + rE)) + 6 ρ²` of `∫₀^π ⟪X_a, X_b⟫ sin θ`, with the diagonal
values `K_cc` of the same output (`evenTableNode_cs`, `oddTableNode_cs`). Against a table close to
the field the size of `X` is small, and so is this error, unlike a bound by the coefficient sums
of the rows.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball

/-- The value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of the pair `(a, b)` of a kernel output of `n`
fields. -/
def tabPairValue (n out a b : ℕ) : ℝ :=
  (signedSlot 128 (2 * pairIdx n a b) out : ℝ) / 2 ^ 104 +
    π / 2 * (signedSlot 128 (2 * pairIdx n a b + 1) out : ℝ) / 2 ^ 112

/-- **Three pairings against approximations.** If `Kab`, `Ka`, `Kb` are within `rab`, `ra`, `rb`
of the forms of `(Wa, Wb)`, `(Wa, Wa)`, `(Wb, Wb)` and `W` is within `ρ` of `X` componentwise on
`[0, π]`, then `Kab` is within `rab + √6 (ρb √(Ka + ra) + ρa √(Kb + rb)) + 6 ρa ρb` of the form of
`(Xa, Xb)`. -/
theorem abs_sub_sinForm_le_of_approx {Wa Wb Xa Xb : Fin 3 → ℝ → ℝ}
    (hWa : ∀ i, Continuous (Wa i)) (hWb : ∀ i, Continuous (Wb i))
    (hXa : ∀ i, Continuous (Xa i)) (hXb : ∀ i, Continuous (Xb i))
    {Kab Ka Kb rab ra rb ρa ρb : ℝ} (hab : |Kab - sinForm Wa Wb| ≤ rab)
    (ha : |Ka - sinForm Wa Wa| ≤ ra) (hb : |Kb - sinForm Wb Wb| ≤ rb)
    (hpa : ∀ i, ∀ θ ∈ Set.Icc 0 π, |Wa i θ - Xa i θ| ≤ ρa)
    (hpb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |Wb i θ - Xb i θ| ≤ ρb) :
    |Kab - sinForm Xa Xb| ≤ rab + √6 * (ρb * √(Ka + ra) + ρa * √(Kb + rb)) + 6 * ρa * ρb := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have hρa : 0 ≤ ρa := (abs_nonneg _).trans (hpa 0 0 h0)
  have hρb : 0 ≤ ρb := (abs_nonneg _).trans (hpb 0 0 h0)
  have hcs := abs_sinForm_sub_le_of_abs_le hWa hWb hXa hXb hpa hpb
  have sa : √(sinForm Wa Wa) ≤ √(Ka + ra) :=
    Real.sqrt_le_sqrt (by linarith [(abs_le.mp ha).1])
  have sb : √(sinForm Wb Wb) ≤ √(Kb + rb) :=
    Real.sqrt_le_sqrt (by linarith [(abs_le.mp hb).1])
  have m : √6 * (ρb * √(sinForm Wa Wa) + ρa * √(sinForm Wb Wb)) ≤
      √6 * (ρb * √(Ka + ra) + ρa * √(Kb + rb)) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left sa hρb)
      (mul_le_mul_of_nonneg_left sb hρa)) (Real.sqrt_nonneg _)
  calc |Kab - sinForm Xa Xb| ≤ |Kab - sinForm Wa Wb| + |sinForm Wa Wb - sinForm Xa Xb| :=
        abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- The trigonometric rows `w` of the even table kernel at the node `s = u / v` for the field
`c`, with the table coefficients `tcOf`. -/
def evenTabW (u v : ℕ) (tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ) (c : ℕ) : Fin 3 → ℝ → ℝ :=
  fun i θ ↦ wTrig (wCoeff (qHat u v) (psiModel evenGramData
    (evenRadialValueAt 0 u v % 2 ^ (80 * 1257)) (evenRadialValueAt 1 u v % 2 ^ (80 * 1257))
    evenCwOf angA0Of angA1Of c) (tcOf c)) i θ

/-- The target `X_c = √(2π) (σ⁻¹ Q ψ̄_c - t_c)` of the field `c` at the node `s = u / v`, in the
frame. -/
def evenTabX (u v : ℕ) (t : ℕ → Fin 3 → ℝ → ℝ) (c : Fin 19) : Fin 3 → ℝ → ℝ :=
  fun i θ ↦ tableTarget (fun s θ ↦ publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ)
    psiScale (fun θ I ↦ evenFrame c (32 * u / v) θ I) (t c) i θ

/-- **The facts of one pair of the even table kernel.** -/
theorem evenTableNode_facts {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) {tab : ℕ → TableRows}
    {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {t : ℕ → Fin 3 → ℝ → ℝ} {εt τ Dt : ℝ} {wc : ℕ}
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0)
    (hterr : ∀ a < 19, ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig (tcOf a) i θ - t a i θ| ≤ εt)
    (hτ : ∀ a < 19, ∀ i, ∀ θ ∈ Set.Icc 0 π, |t a i θ| ≤ τ)
    (hrefl : ∀ a < 19, ∀ i τ', ∀ q < 601, |(tcOf a i τ' q : ℝ) -
      (if τ' then -(tcOf a i τ' (600 - q) : ℝ) else (tcOf a i τ' (600 - q) : ℝ))| ≤ Dt)
    (hflag : slot 128 (19 * (19 + 1)) (tableNodeOut evenGramData (gramQRows qMatLit u v)
      gramMomentZ (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
      (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) tab (2 ^ 57) (12 * 2 ^ 52) wc) = 1)
    {a b : Fin 19} (hab : a ≤ b) :
    |tabPairValue 19 (tableNodeOut evenGramData (gramQRows qMatLit u v) gramMomentZ
        (evenRadialValueAt 0 u v % 2 ^ (80 * 1257)) (evenRadialValueAt 1 u v % 2 ^ (80 * 1257))
        tab (2 ^ 57) (12 * 2 ^ 52) wc) a b - sinForm (evenTabW u v tcOf a) (evenTabW u v tcOf b)| ≤
      tableRoundErr ((wc : ℝ) / 2 ^ 56) ((wc : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * Dt) ∧
    ∀ i, ∀ θ ∈ Set.Icc 0 π, |evenTabW u v tcOf a i θ - evenTabX u v t a i θ| ≤
      tableRowErr qRowsError evenPsiError εt 2 12 τ := by
  have hr0 : evenRadialValueAt 0 u v % 2 ^ (80 * 1257) < 2 ^ (80 * 1257) :=
    Nat.mod_lt _ (by positivity)
  have hr1 : evenRadialValueAt 1 u v % 2 ^ (80 * 1257) < 2 ^ (80 * 1257) :=
    Nat.mod_lt _ (by positivity)
  have hin := evenNodeInputs (u := u) hv hr0 hr1
  have hb : (b : ℕ) < evenGramData.nFields := b.isLt
  have hab' : (a : ℕ) ≤ b := hab
  obtain ⟨hR, hP⟩ := tableNodeOut_pair hin htab htfit htsupp hflag hab' hb
  obtain ⟨-, -, hγZ, hαZ, hwZ⟩ := tableNodeOut_bounds hin htab htfit htsupp hflag
  have hD : evenGramData.groups = evenGramGroupData := evenGramGroupLits_eq
  have hfield : ∀ (c : Fin 19) (I : Fin 3), ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel evenGramData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) evenCwOf angA0Of angA1Of c) I θ -
        psiScale * evenFrame c (32 * u / v) θ I| ≤ evenPsiError := by
    intro c I θ _
    rw [fieldTrig_psiModel_mod hD rfl evenGramGroupData_end]
    exact abs_trigSum_evenPsi_sub_le hv huv c I θ
  have hαR : ∀ c < 19, ∑ I : Fin 3, ∑ q ∈ range 199,
      |(psiModel evenGramData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) evenCwOf angA0Of angA1Of c I q : ℝ)| ≤
        2 * 2 ^ 56 := fun c hc ↦ psi_l1_real (hαZ c hc)
  have hγR : ∀ s, ∑ x ∈ range 601, |(qHat u v s x : ℝ)| ≤ 12 * 2 ^ 52 :=
    fun s ↦ entry_l1_real (hγZ s)
  refine ⟨?_, fun i θ hθ ↦ ?_⟩
  · have hR' : signedSlot 128 (2 * pairIdx 19 a b) (tableNodeOut evenGramData
        (gramQRows qMatLit u v) gramMomentZ (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) tab (2 ^ 57) (12 * 2 ^ 52) wc) = _ := hR
    have hP' : signedSlot 128 (2 * pairIdx 19 a b + 1) (tableNodeOut evenGramData
        (gramQRows qMatLit u v) gramMomentZ (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) tab (2 ^ 57) (12 * 2 ^ 52) wc) = _ := hP
    unfold tabPairValue sinForm evenTabW
    rw [hR', hP']
    have hpb : ∀ (J : Fin 3), ∀ q < 199,
        |(psiModel evenGramData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
          (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) evenCwOf angA0Of angA1Of b J q : ℝ) -
        (if compIsSin J then -(psiModel evenGramData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
          (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) evenCwOf angA0Of angA1Of b J (198 - q) : ℝ)
        else (psiModel evenGramData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
          (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) evenCwOf angA0Of angA1Of b J
            (198 - q) : ℝ))| ≤ 1 :=
      fun J q hq ↦ psiModel_reflect_le _ _ _ _ _ J hq
    have hDw := fun i τ' x (hx : x < 799) ↦ abs_wCoeff_reflect_le (isTwoSided_qHat u v) hγR hpb
      (hrefl b b.isLt) i τ' hx
    exact abs_tablePair_sub_integral_le (fun k _ ↦ abs_momentFixed48_sub_le k)
      (wCoeff_799 _ _ _) (sum_abs_wCoeff_real (hwZ a a.isLt)) (sum_abs_wCoeff_real (hwZ b b.isLt))
      hDw
  · exact abs_wTrig_sub_tableTarget_le (isTwoSided_qHat u v)
      (fun s ↦ abs_trigSum_qHat_sub_le hv s θ) (fun I ↦ hfield a I θ hθ)
      (sum_abs_fieldTrig_le (hαR a a.isLt) θ) (fun s ↦ abs_entryTrig_le_of_sum hγR s θ)
      (fun i ↦ hterr a a.isLt i θ hθ) (fun i ↦ hτ a a.isLt i θ hθ) i

/-- **The even table kernel at a node, by Cauchy-Schwarz.** When the flag of the kernel against
tables within `εt` of continuous functions `t a` (bounded by `τ`, rows within `Dt` units of their
reflections) is `1`, the value of every pair `a ≤ b` is within
`rE + √6 ρ (√(K_aa + rE) + √(K_bb + rE)) + 6 ρ²` of `∫₀^π ⟪X_a, X_b⟫ sin θ`, with `K_cc` the
diagonal values of the kernel, `ρ` the pointwise error of its rows and `rE` the rounding of its
pairings. -/
theorem evenTableNode_cs {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) {tab : ℕ → TableRows}
    {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {t : ℕ → Fin 3 → ℝ → ℝ} {εt τ Dt : ℝ} {wc : ℕ}
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0) (htc : ∀ a i, Continuous (t a i))
    (hterr : ∀ a < 19, ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig (tcOf a) i θ - t a i θ| ≤ εt)
    (hτ : ∀ a < 19, ∀ i, ∀ θ ∈ Set.Icc 0 π, |t a i θ| ≤ τ)
    (hrefl : ∀ a < 19, ∀ i τ', ∀ q < 601, |(tcOf a i τ' q : ℝ) -
      (if τ' then -(tcOf a i τ' (600 - q) : ℝ) else (tcOf a i τ' (600 - q) : ℝ))| ≤ Dt)
    (hflag : slot 128 (19 * (19 + 1)) (tableNodeOut evenGramData (gramQRows qMatLit u v)
      gramMomentZ (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
      (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) tab (2 ^ 57) (12 * 2 ^ 52) wc) = 1)
    {a b : Fin 19} (hab : a ≤ b) :
    let out := tableNodeOut evenGramData (gramQRows qMatLit u v) gramMomentZ
      (evenRadialValueAt 0 u v % 2 ^ (80 * 1257)) (evenRadialValueAt 1 u v % 2 ^ (80 * 1257))
      tab (2 ^ 57) (12 * 2 ^ 52) wc
    let rE := tableRoundErr ((wc : ℝ) / 2 ^ 56) ((wc : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * Dt)
    let ρ := tableRowErr qRowsError evenPsiError εt 2 12 τ
    |tabPairValue 19 out a b - sinForm (evenTabX u v t a) (evenTabX u v t b)| ≤
      rE + √6 * (ρ * √(tabPairValue 19 out a a + rE) + ρ * √(tabPairValue 19 out b b + rE)) +
        6 * ρ * ρ ∧ 0 ≤ tabPairValue 19 out a a + rE := by
  intro out rE ρ
  obtain ⟨hab', hpa⟩ := evenTableNode_facts hv huv htab htfit htsupp hterr hτ hrefl hflag hab
  obtain ⟨haa, -⟩ := evenTableNode_facts hv huv htab htfit htsupp hterr hτ hrefl hflag
    (le_refl a)
  obtain ⟨hbb, hpb⟩ := evenTableNode_facts hv huv htab htfit htsupp hterr hτ hrefl hflag
    (le_refl b)
  have cW : ∀ c i, Continuous (evenTabW u v tcOf c i) := fun c i ↦ continuous_wTrig _ i
  have cX : ∀ (c : Fin 19) i, Continuous (evenTabX u v t c i) := fun c i ↦
    continuous_tableTarget (fun s ↦ continuous_normalizedEntry s _)
      (fun I ↦ continuous_evenFrame c _ I) (htc c) psiScale i
  have h := abs_sub_sinForm_le_of_approx (cW a) (cW b) (cX a) (cX b) hab' haa hbb hpa hpb
  have h0 := sinForm_self_nonneg (evenTabW u v tcOf a)
  have hnn : 0 ≤ tabPairValue 19 (tableNodeOut evenGramData (gramQRows qMatLit u v) gramMomentZ
      (evenRadialValueAt 0 u v % 2 ^ (80 * 1257)) (evenRadialValueAt 1 u v % 2 ^ (80 * 1257))
      tab (2 ^ 57) (12 * 2 ^ 52) wc) a a +
      tableRoundErr ((wc : ℝ) / 2 ^ 56) ((wc : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * Dt) := by
    linarith [(abs_le.mp haa).1]
  exact ⟨h, hnn⟩

/-- The trigonometric rows `w` of the odd table kernel at the node `s = u / v` for the field
`c`, with the table coefficients `tcOf`. -/
def oddTabW (u v : ℕ) (tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ) (c : ℕ) : Fin 3 → ℝ → ℝ :=
  fun i θ ↦ wTrig (wCoeff (qHat u v) (psiModel oddGramData
    (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
    oddCwOf angA0Of angA1Of c) (tcOf c)) i θ

/-- The target `X_c = √(2π) (σ⁻¹ Q ψ̄_c - t_c)` of the field `c` at the node `s = u / v`, in the
frame. -/
def oddTabX (u v : ℕ) (t : ℕ → Fin 3 → ℝ → ℝ) (c : Fin 25) : Fin 3 → ℝ → ℝ :=
  fun i θ ↦ tableTarget (fun s θ ↦ publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ)
    psiScale (fun θ I ↦ oddFrame c (32 * u / v) θ I) (t c) i θ

/-- **The facts of one pair of the odd table kernel.** -/
theorem oddTableNode_facts {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) {tab : ℕ → TableRows}
    {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {t : ℕ → Fin 3 → ℝ → ℝ} {εt τ Dt : ℝ} {wc : ℕ}
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0)
    (hterr : ∀ a < 25, ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig (tcOf a) i θ - t a i θ| ≤ εt)
    (hτ : ∀ a < 25, ∀ i, ∀ θ ∈ Set.Icc 0 π, |t a i θ| ≤ τ)
    (hrefl : ∀ a < 25, ∀ i τ', ∀ q < 601, |(tcOf a i τ' q : ℝ) -
      (if τ' then -(tcOf a i τ' (600 - q) : ℝ) else (tcOf a i τ' (600 - q) : ℝ))| ≤ Dt)
    (hflag : slot 128 (25 * (25 + 1)) (tableNodeOut oddGramData (gramQRows qMatLit u v)
      gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
      (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) tab (2 ^ 57) (12 * 2 ^ 52) wc) = 1)
    {a b : Fin 25} (hab : a ≤ b) :
    |tabPairValue 25 (tableNodeOut oddGramData (gramQRows qMatLit u v) gramMomentZ
        (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
        tab (2 ^ 57) (12 * 2 ^ 52) wc) a b - sinForm (oddTabW u v tcOf a) (oddTabW u v tcOf b)| ≤
      tableRoundErr ((wc : ℝ) / 2 ^ 56) ((wc : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * Dt) ∧
    ∀ i, ∀ θ ∈ Set.Icc 0 π, |oddTabW u v tcOf a i θ - oddTabX u v t a i θ| ≤
      tableRowErr qRowsError oddPsiError εt 2 12 τ := by
  have hr0 : oddRadialValueAt 0 u v % 2 ^ (80 * 1260) < 2 ^ (80 * 1260) :=
    Nat.mod_lt _ (by positivity)
  have hr1 : oddRadialValueAt 1 u v % 2 ^ (80 * 1260) < 2 ^ (80 * 1260) :=
    Nat.mod_lt _ (by positivity)
  have hin := oddNodeInputs (u := u) hv hr0 hr1
  have hb : (b : ℕ) < oddGramData.nFields := b.isLt
  have hab' : (a : ℕ) ≤ b := hab
  obtain ⟨hR, hP⟩ := tableNodeOut_pair hin htab htfit htsupp hflag hab' hb
  obtain ⟨-, -, hγZ, hαZ, hwZ⟩ := tableNodeOut_bounds hin htab htfit htsupp hflag
  have hD : oddGramData.groups = oddGramGroupData := oddGramGroupLits_eq
  have hfield : ∀ (c : Fin 25) (I : Fin 3), ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel oddGramData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) oddCwOf angA0Of angA1Of c) I θ -
        psiScale * oddFrame c (32 * u / v) θ I| ≤ oddPsiError := by
    intro c I θ _
    rw [fieldTrig_psiModel_mod hD rfl oddGramGroupData_end]
    exact abs_trigSum_oddPsi_sub_le hv huv c I θ
  have hαR : ∀ c < 25, ∑ I : Fin 3, ∑ q ∈ range 199,
      |(psiModel oddGramData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) oddCwOf angA0Of angA1Of c I q : ℝ)| ≤
        2 * 2 ^ 56 := fun c hc ↦ psi_l1_real (hαZ c hc)
  have hγR : ∀ s, ∑ x ∈ range 601, |(qHat u v s x : ℝ)| ≤ 12 * 2 ^ 52 :=
    fun s ↦ entry_l1_real (hγZ s)
  refine ⟨?_, fun i θ hθ ↦ ?_⟩
  · have hR' : signedSlot 128 (2 * pairIdx 25 a b) (tableNodeOut oddGramData
        (gramQRows qMatLit u v) gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) tab (2 ^ 57) (12 * 2 ^ 52) wc) = _ := hR
    have hP' : signedSlot 128 (2 * pairIdx 25 a b + 1) (tableNodeOut oddGramData
        (gramQRows qMatLit u v) gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) tab (2 ^ 57) (12 * 2 ^ 52) wc) = _ := hP
    unfold tabPairValue sinForm oddTabW
    rw [hR', hP']
    have hpb : ∀ (J : Fin 3), ∀ q < 199,
        |(psiModel oddGramData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
          (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) oddCwOf angA0Of angA1Of b J q : ℝ) -
        (if compIsSin J then -(psiModel oddGramData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
          (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) oddCwOf angA0Of angA1Of b J (198 - q) : ℝ)
        else (psiModel oddGramData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
          (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) oddCwOf angA0Of angA1Of b J
            (198 - q) : ℝ))| ≤ 1 :=
      fun J q hq ↦ psiModel_reflect_le _ _ _ _ _ J hq
    have hDw := fun i τ' x (hx : x < 799) ↦ abs_wCoeff_reflect_le (isTwoSided_qHat u v) hγR hpb
      (hrefl b b.isLt) i τ' hx
    exact abs_tablePair_sub_integral_le (fun k _ ↦ abs_momentFixed48_sub_le k)
      (wCoeff_799 _ _ _) (sum_abs_wCoeff_real (hwZ a a.isLt)) (sum_abs_wCoeff_real (hwZ b b.isLt))
      hDw
  · exact abs_wTrig_sub_tableTarget_le (isTwoSided_qHat u v)
      (fun s ↦ abs_trigSum_qHat_sub_le hv s θ) (fun I ↦ hfield a I θ hθ)
      (sum_abs_fieldTrig_le (hαR a a.isLt) θ) (fun s ↦ abs_entryTrig_le_of_sum hγR s θ)
      (fun i ↦ hterr a a.isLt i θ hθ) (fun i ↦ hτ a a.isLt i θ hθ) i

/-- **The odd table kernel at a node, by Cauchy-Schwarz.** When the flag of the kernel against
tables within `εt` of continuous functions `t a` (bounded by `τ`, rows within `Dt` units of their
reflections) is `1`, the value of every pair `a ≤ b` is within
`rE + √6 ρ (√(K_aa + rE) + √(K_bb + rE)) + 6 ρ²` of `∫₀^π ⟪X_a, X_b⟫ sin θ`, with `K_cc` the
diagonal values of the kernel, `ρ` the pointwise error of its rows and `rE` the rounding of its
pairings. -/
theorem oddTableNode_cs {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) {tab : ℕ → TableRows}
    {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {t : ℕ → Fin 3 → ℝ → ℝ} {εt τ Dt : ℝ} {wc : ℕ}
    (htab : ∀ a i τ, (tab a).get i τ = zPack 128 601 (tcOf a i τ))
    (htfit : ∀ a i τ, ZFits 128 601 (tcOf a i τ))
    (htsupp : ∀ a i τ x, 601 ≤ x → tcOf a i τ x = 0) (htc : ∀ a i, Continuous (t a i))
    (hterr : ∀ a < 25, ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig (tcOf a) i θ - t a i θ| ≤ εt)
    (hτ : ∀ a < 25, ∀ i, ∀ θ ∈ Set.Icc 0 π, |t a i θ| ≤ τ)
    (hrefl : ∀ a < 25, ∀ i τ', ∀ q < 601, |(tcOf a i τ' q : ℝ) -
      (if τ' then -(tcOf a i τ' (600 - q) : ℝ) else (tcOf a i τ' (600 - q) : ℝ))| ≤ Dt)
    (hflag : slot 128 (25 * (25 + 1)) (tableNodeOut oddGramData (gramQRows qMatLit u v)
      gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
      (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) tab (2 ^ 57) (12 * 2 ^ 52) wc) = 1)
    {a b : Fin 25} (hab : a ≤ b) :
    let out := tableNodeOut oddGramData (gramQRows qMatLit u v) gramMomentZ
      (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
      tab (2 ^ 57) (12 * 2 ^ 52) wc
    let rE := tableRoundErr ((wc : ℝ) / 2 ^ 56) ((wc : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * Dt)
    let ρ := tableRowErr qRowsError oddPsiError εt 2 12 τ
    |tabPairValue 25 out a b - sinForm (oddTabX u v t a) (oddTabX u v t b)| ≤
      rE + √6 * (ρ * √(tabPairValue 25 out a a + rE) + ρ * √(tabPairValue 25 out b b + rE)) +
        6 * ρ * ρ ∧ 0 ≤ tabPairValue 25 out a a + rE := by
  intro out rE ρ
  obtain ⟨hab', hpa⟩ := oddTableNode_facts hv huv htab htfit htsupp hterr hτ hrefl hflag hab
  obtain ⟨haa, -⟩ := oddTableNode_facts hv huv htab htfit htsupp hterr hτ hrefl hflag
    (le_refl a)
  obtain ⟨hbb, hpb⟩ := oddTableNode_facts hv huv htab htfit htsupp hterr hτ hrefl hflag
    (le_refl b)
  have cW : ∀ c i, Continuous (oddTabW u v tcOf c i) := fun c i ↦ continuous_wTrig _ i
  have cX : ∀ (c : Fin 25) i, Continuous (oddTabX u v t c i) := fun c i ↦
    continuous_tableTarget (fun s ↦ continuous_normalizedEntry s _)
      (fun I ↦ continuous_oddFrame c _ I) (htc c) psiScale i
  have h := abs_sub_sinForm_le_of_approx (cW a) (cW b) (cX a) (cX b) hab' haa hbb hpa hpb
  have h0 := sinForm_self_nonneg (oddTabW u v tcOf a)
  have hnn : 0 ≤ tabPairValue 25 (tableNodeOut oddGramData (gramQRows qMatLit u v) gramMomentZ
      (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
      tab (2 ^ 57) (12 * 2 ^ 52) wc) a a +
      tableRoundErr ((wc : ℝ) / 2 ^ 56) ((wc : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * Dt) := by
    linarith [(abs_le.mp haa).1]
  exact ⟨h, hnn⟩

end NavierStokes.Nonuniqueness.Ball
