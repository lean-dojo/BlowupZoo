/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.CrossChain
public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Determinant.OddBallVelTablesSpec

/-!
# The cross kernel against the frozen odd velocities, with scaled inputs

The cross kernel runs on the entry rows scaled by `2 ^ (-3)` (`velQ`) and the velocity rows of a
kernel `K` scaled by `2 ^ (-6)` (`velPhi K`, `NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes`).
The rounded entries are two-sided and within `qRowsError / 8 + 601 / 2 ^ 53` of twice the entries
over `8` (`abs_entryTrig_velQc_sub_le`), the rounded tables keep their reflections and are within
`2 ^ (-39) + 601 / 2 ^ 48` of the tables over `64` (`abs_tableTrig_velTc_sub_le`). When the flag is
`1`, the pair `(a, b)` is within `tableNodeErr` of `∫₀^π ⟪X_a, X_b⟫ sin θ` for the targets of the
scaled inputs (`velCrossNode_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients)

/-- Their slots. -/
def velQc (u v : ℕ) (s : Fin 6) (x : ℕ) : ℤ := if x < 601 then rdivSym 3 (qHat u v s x) else 0

/-- Their slots. -/
def velTc (K : ResidualKernel) (u v b : ℕ) (i : Fin 3) (τ : Bool) (x : ℕ) : ℤ :=
  if x < 601 then rdivSym 6 (velBallTc K u v b i τ x) else 0

/-- For a positive node denominator, each scaled compensation entry is the signed 601-slot packing
obtained by symmetric rounding of its doubled coefficients by three bits. -/
theorem velQ_get {u v : ℕ} (hv : 0 < v) (s : Fin 6) :
    (velQ u v).get s = zPack 128 601 (velQc u v s) := by
  have hq : ∀ s, (gramQRows qMatLit u v).get s = zPack 128 601 (qHat u v s) := fun s ↦ by
    rw [qMatLit_eq_fun]; exact gramQRows_get hv s
  have h : ∀ s, zRoundSym 128 601 3 ((gramQRows qMatLit u v).get s) =
      zPack 128 601 (velQc u v s) := by
    intro s
    rw [hq s, zRoundSym_zPack (by norm_num) (by norm_num) fun x _ ↦
      (abs_qHat_le hv s x).trans_lt (by norm_num)]
    exact zPack_congr fun x hx ↦ by simp only [velQc, hx, ↓reduceIte]
  rw [← h s]
  exact Six.get_mapRows _ _ s

/-- The compensation coefficients scaled by `1/8` and rounded with symmetric ties remain within
signed 128-bit slots. -/
theorem zFits_velQc {u v : ℕ} (hv : 0 < v) (s : Fin 6) : ZFits 128 601 (velQc u v s) := by
  intro x hx
  have h := zFits_rdivSym (s := 3) (by norm_num) (by norm_num) (zFits_qHat (u := u) hv s) x hx
  simp only [velQc, hx, ↓reduceIte]
  exact h

/-- The scaled compensation row is explicitly zero from position 601 onward, independently of node
validity. -/
theorem velQc_eq_zero (u v : ℕ) (s : Fin 6) {x : ℕ} (hx : 601 ≤ x) : velQc u v s x = 0 := by
  simp only [velQc, show ¬(x < 601) by omega, ↓reduceIte]

/-- A positive denominator and two fitting odd radial rows provide the structural input conditions
for the cross kernel with symmetrically scaled compensation entries. -/
theorem velNodeInputs {u v row0 row1 : ℕ} (hv : 0 < v) (h0 : row0 < 2 ^ (80 * 1260))
    (h1 : row1 < 2 ^ (80 * 1260)) :
    NodeInputs oddGramData 1260 (velQ u v) gramMomentZ row0 row1 oddCwOf angA0Of angA1Of
      (velQc u v) momentFixed48 where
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
  q_eq := velQ_get hv
  q_fits := zFits_velQc hv
  q_supp := fun s _ hx ↦ velQc_eq_zero u v s hx
  μ_eq := gramMomentZ_eq
  μ_le := abs_momentFixed48_le

/-- Symmetric rounding by three bits preserves the exact signed reflection symmetry of the doubled
compensation rows about position 300. -/
theorem isTwoSided_velQc (u v : ℕ) (s : Fin 6) :
    IsTwoSided 300 (entryIsSin s) fun x ↦ (velQc u v s x : ℝ) := by
  have h := isTwoSided_rdivSym (s := 3) (by norm_num) (isTwoSided_qHat u v s)
  intro q hq
  have e1 : ∀ x ≤ 600, (velQc u v s x : ℝ) = (rdivSym 3 (qHat u v s x) : ℝ) := fun x hx ↦ by
    simp only [velQc, show x < 601 by omega, ↓reduceIte]
  have h' := h q hq
  simp only at h' ⊢
  rw [e1 _ (by omega), e1 _ (by omega)]
  exact h'

/-- **The scaled entries.** -/
theorem abs_entryTrig_velQc_sub_le {u v : ℕ} (hv : 0 < v) (s : Fin 6) (θ : ℝ) :
    |entryTrig (velQc u v) s θ -
        2 * (publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ / 8)| ≤
      qRowsError / 8 + 601 / 2 / 2 ^ 52 := by
  have h1 := abs_trigSum_rdivSym_sub_le 300 (s := 3) (by norm_num) 52 (qHat u v s) (entryIsSin s) θ
  have h2 := abs_trigSum_qHat_sub_le (u := u) hv s θ
  have e : entryTrig (velQc u v) s θ =
      trigSum 300 (fun x ↦ (rdivSym 3 (qHat u v s x) : ℝ) / 2 ^ 52) (entryIsSin s) θ := by
    unfold entryTrig entryReal trigSum
    refine sum_congr rfl fun x hx ↦ ?_
    simp only [velQc, show x < 601 by have := mem_range.mp hx; omega, ↓reduceIte]
  rw [e]
  set A := trigSum 300 (fun x ↦ (rdivSym 3 (qHat u v s x) : ℝ) / 2 ^ 52) (entryIsSin s) θ
  set B := trigSum 300 (fun x ↦ (qHat u v s x : ℝ) / 2 ^ 52) (entryIsSin s) θ
  set E := publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ
  have h3 : |B / 2 ^ 3 - 2 * (E / 8)| ≤ qRowsError / 8 := by
    rw [show B / 2 ^ 3 - 2 * (E / 8) = (B - 2 * E) / 8 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    exact div_le_div_of_nonneg_right h2 (by norm_num)
  have h1' : |A - B / 2 ^ 3| ≤ 601 / 2 / 2 ^ 52 := by
    refine h1.trans (le_of_eq ?_)
    norm_num
  calc _ ≤ |A - B / 2 ^ 3| + |B / 2 ^ 3 - 2 * (E / 8)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- Each scaled velocity table component is the signed 601-slot packing of its coefficients
symmetrically rounded by six bits, for any kernel data and indices. -/
theorem velPhi_get (K : ResidualKernel) (u v b : ℕ) (i : Fin 3) (τ : Bool) :
    (velPhi K u v b).get i τ = zPack 128 601 (velTc K u v b i τ) := by
  have h : zRoundSym 128 601 6 ((velBallTables K u v b).get i τ) =
      zPack 128 601 (velTc K u v b i τ) := by
    rw [velBallTables_get, zRoundSym_zPack (by norm_num) (by norm_num) fun x _ ↦
      (abs_velBallTc_le K u v b i τ x).trans_lt (by norm_num)]
    exact zPack_congr fun x hx ↦ by simp only [velTc, hx, ↓reduceIte]
  rw [← h]
  exact TableRows.get_mapRows _ _ i τ

/-- The velocity table coefficients scaled by `1/64` and rounded symmetrically fit signed 128-bit
slots. -/
theorem zFits_velTc (K : ResidualKernel) (u v b : ℕ) (i : Fin 3) (τ : Bool) :
    ZFits 128 601 (velTc K u v b i τ) := by
  intro x hx
  have h := zFits_rdivSym (s := 6) (by norm_num) (by norm_num) (zFits_velBallTc K u v b i τ) x hx
  simp only [velTc, hx, ↓reduceIte]
  exact h

/-- The scaled velocity table row is explicitly zero from position 601 onward. -/
theorem velTc_eq_zero (K : ResidualKernel) (u v b : ℕ) (i : Fin 3) (τ : Bool) {x : ℕ}
    (hx : 601 ≤ x) : velTc K u v b i τ x = 0 := by
  simp only [velTc, show ¬(x < 601) by omega, ↓reduceIte]

/-- **The scaled tables.** -/
theorem abs_tableTrig_velTc_sub_le {K : ResidualKernel} {B : ℕ → OddCoefficients 300 150}
    (hK : IsVelData K B) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {b : ℕ} (hb : b < 25) (i : Fin 3)
    (θ : ℝ) :
    |tableTrig (velTc K u v b) i θ - velBallT B u v b i θ / 64| ≤ 1 / 2 ^ 39 + 601 / 2 ^ 48 := by
  have h0 := abs_tableTrig_velBallTc_sub_le hK hu hv hb i θ
  have hc : ∀ τ, trigSum 300 (fun q ↦ (velTc K u v b i τ q : ℝ) / 2 ^ 48) τ θ =
      trigSum 300 (fun q ↦ (rdivSym 6 (velBallTc K u v b i τ q) : ℝ) / 2 ^ 48) τ θ := by
    intro τ
    unfold trigSum
    refine sum_congr rfl fun x hx ↦ ?_
    simp only [velTc, show x < 601 by have := mem_range.mp hx; omega, ↓reduceIte]
  have hf := abs_trigSum_rdivSym_sub_le 300 (s := 6) (by norm_num) 48 (velBallTc K u v b i false)
    false θ
  have ht := abs_trigSum_rdivSym_sub_le 300 (s := 6) (by norm_num) 48 (velBallTc K u v b i true)
    true θ
  unfold tableTrig at h0 ⊢
  rw [hc false, hc true]
  set Tc := trigSum 300 (fun q ↦ (rdivSym 6 (velBallTc K u v b i false q) : ℝ) / 2 ^ 48) false θ
  set Ts := trigSum 300 (fun q ↦ (rdivSym 6 (velBallTc K u v b i true q) : ℝ) / 2 ^ 48) true θ
  set Tc0 := trigSum 300 (fun q ↦ (velBallTc K u v b i false q : ℝ) / 2 ^ 48) false θ
  set Ts0 := trigSum 300 (fun q ↦ (velBallTc K u v b i true q : ℝ) / 2 ^ 48) true θ
  have e1 : (2 * (300 : ℕ) + 1 : ℝ) = 601 := by norm_num
  rw [e1] at hf ht
  have h0' : |(Tc0 + Ts0) / 64 - velBallT B u v b i θ / 64| ≤ 1 / 2 ^ 33 / 64 := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    exact div_le_div_of_nonneg_right h0 (by norm_num)
  have e2 : Tc + Ts - velBallT B u v b i θ / 64 =
      (Tc - Tc0 / 2 ^ 6) + (Ts - Ts0 / 2 ^ 6) + ((Tc0 + Ts0) / 64 - velBallT B u v b i θ / 64) := by
    ring
  rw [e2]
  calc _ ≤ |Tc - Tc0 / 2 ^ 6| + |Ts - Ts0 / 2 ^ 6| +
        |(Tc0 + Ts0) / 64 - velBallT B u v b i θ / 64| := by
        have h1 := abs_add_le ((Tc - Tc0 / 2 ^ 6) + (Ts - Ts0 / 2 ^ 6))
          ((Tc0 + Ts0) / 64 - velBallT B u v b i θ / 64)
        have h2 := abs_add_le (Tc - Tc0 / 2 ^ 6) (Ts - Ts0 / 2 ^ 6)
        linarith
    _ ≤ 601 / 2 / 2 ^ 48 + 601 / 2 / 2 ^ 48 + 1 / 2 ^ 33 / 64 := by linarith
    _ = 1 / 2 ^ 39 + 601 / 2 ^ 48 := by norm_num

/-- Velocity tables satisfying `IsVelData` retain exact cosine/sine reflection symmetry after
scaling by `1/64`: symmetric rounding introduces no reflection defect. -/
theorem abs_velTc_sub_reflect_le {K : ResidualKernel} {B : ℕ → OddCoefficients 300 150}
    (hK : IsVelData K B) (u v b : ℕ) (i : Fin 3) (τ : Bool) {q : ℕ} (hq : q < 601) :
    |(velTc K u v b i τ q : ℝ) - (if τ then -(velTc K u v b i τ (600 - q) : ℝ)
      else (velTc K u v b i τ (600 - q) : ℝ))| ≤ 0 := by
  have h := abs_velBallTc_sub_reflect_le hK u v b i τ hq
  have h0 : (velBallTc K u v b i τ q : ℝ) = (if τ then -(velBallTc K u v b i τ (600 - q) : ℝ)
      else (velBallTc K u v b i τ (600 - q) : ℝ)) := by
    have := abs_nonneg ((velBallTc K u v b i τ q : ℝ) -
      (if τ then -(velBallTc K u v b i τ (600 - q) : ℝ) else (velBallTc K u v b i τ (600 - q) : ℝ)))
    linarith [abs_eq_zero.mp (le_antisymm h this)]
  simp only [velTc, hq, show 600 - q < 601 by omega, ↓reduceIte]
  cases τ
  · simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    have : velBallTc K u v b i false q = velBallTc K u v b i false (600 - q) := by exact_mod_cast h0
    rw [this, sub_self, abs_zero]
  · simp only [↓reduceIte] at h0 ⊢
    have : velBallTc K u v b i true q = -velBallTc K u v b i true (600 - q) := by exact_mod_cast h0
    rw [this, rdivSym_neg (by norm_num)]
    push_cast
    simp

/-- **The cross kernel at a node against the frozen velocities.** -/
theorem velCrossNode_sub_le {K : ResidualKernel} {B : ℕ → OddCoefficients 300 150}
    (hK : IsVelData K B) {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) {wc : ℕ}
    (hflag : slot 128 (2 * (25 * 25)) (crossNodeOut oddGramData (velQ u v) gramMomentZ
      (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
      (velPhi K u v) 25 (2 ^ 57) (12 * 2 ^ 52) wc) = 1)
    (a : Fin 25) {b : ℕ} (hb : b < 25) :
    |(signedSlot 128 (2 * (a * 25 + b)) (crossNodeOut oddGramData (velQ u v) gramMomentZ
          (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
          (velPhi K u v) 25 (2 ^ 57) (12 * 2 ^ 52) wc) : ℝ) / 2 ^ 104 +
        π / 2 * (signedSlot 128 (2 * (a * 25 + b) + 1) (crossNodeOut oddGramData (velQ u v)
          gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
          (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (velPhi K u v) 25 (2 ^ 57) (12 * 2 ^ 52)
          wc) : ℝ) / 2 ^ 112 -
      ∫ θ in (0 : ℝ)..π, (∑ i, tableTarget
          (fun s θ ↦ publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ / 8) psiScale
          (fun θ I ↦ oddFrame a (32 * u / v) θ I) (fun _ _ ↦ 0) i θ *
        tableTarget (fun s θ ↦ publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ / 8)
          psiScale (fun _ _ ↦ 0) (fun i θ ↦ velBallT B u v b i θ / 64) i θ) * sin θ| ≤
      tableNodeErr (qRowsError / 8 + 601 / 2 / 2 ^ 52) oddPsiError (1 / 2 ^ 39 + 601 / 2 ^ 48) 2 0
        12 0 (1000 / 64) ((wc : ℝ) / 2 ^ 56) ((wc : ℝ) / 2 ^ 56) (1 + 3 * 1 * 12 + 642 * 0) := by
  have hv : 0 < v := by omega
  have hr0 : oddRadialValueAt 0 u v % 2 ^ (80 * 1260) < 2 ^ (80 * 1260) :=
    Nat.mod_lt _ (by positivity)
  have hr1 : oddRadialValueAt 1 u v % 2 ^ (80 * 1260) < 2 ^ (80 * 1260) :=
    Nat.mod_lt _ (by positivity)
  have hin := velNodeInputs (u := u) hv hr0 hr1
  have ha : (a : ℕ) < oddGramData.nFields := a.isLt
  have htab := velPhi_get K u v
  have htfit := zFits_velTc K u v
  have htsupp : ∀ b i τ x, 601 ≤ x → velTc K u v b i τ x = 0 :=
    fun b i τ _ hx ↦ velTc_eq_zero K u v b i τ hx
  obtain ⟨hR, hP⟩ := crossNodeOut_pair hin htab htfit htsupp hflag ha hb
  obtain ⟨-, -, -, hγZ, hαZ, hwaZ, hwbZ⟩ := crossNodeOut_bounds hin htab htfit htsupp hflag
  have hR' : signedSlot 128 (2 * (a * 25 + b)) (crossNodeOut oddGramData (velQ u v) gramMomentZ
      (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
      (velPhi K u v) 25 (2 ^ 57) (12 * 2 ^ 52) wc) = _ := hR
  have hP' : signedSlot 128 (2 * (a * 25 + b) + 1) (crossNodeOut oddGramData (velQ u v)
      gramMomentZ (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
      (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (velPhi K u v) 25 (2 ^ 57) (12 * 2 ^ 52) wc) =
      _ := hP
  rw [hR', hP']
  have hD : oddGramData.groups = oddGramGroupData := oddGramGroupLits_eq
  have hfield : ∀ (I : Fin 3), ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel oddGramData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) oddCwOf angA0Of angA1Of a) I θ -
        psiScale * oddFrame a (32 * u / v) θ I| ≤ oddPsiError := by
    intro I θ _
    rw [fieldTrig_psiModel_mod hD rfl oddGramGroupData_end]
    exact abs_trigSum_oddPsi_sub_le hv huv a I θ
  have hαR : ∑ I : Fin 3, ∑ q ∈ range 199,
      |(psiModel oddGramData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) oddCwOf angA0Of angA1Of a I q : ℝ)| ≤
        2 * 2 ^ 56 := psi_l1_real (hαZ a a.isLt)
  have hγR : ∀ s, ∑ x ∈ range 601, |(velQc u v s x : ℝ)| ≤ 12 * 2 ^ 52 :=
    fun s ↦ entry_l1_real (hγZ s)
  have hψ0 := oddPsiError_nonneg
  have hεt : (0 : ℝ) ≤ 1 / 2 ^ 39 + 601 / 2 ^ 48 := by positivity
  exact abs_tablePair_sub_le_of_reflect (isTwoSided_velQc u v)
    (fun s ↦ (continuous_normalizedEntry s _).div_const 8) (fun I ↦ continuous_oddFrame a _ I)
    (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
    (fun i ↦ (continuous_velBallT B u v b i).div_const 64)
    (fun s θ _ ↦ abs_entryTrig_velQc_sub_le hv s θ) hfield
    (fun I θ _ ↦ by rw [fieldTrig_zero]; simpa using hψ0)
    (fun θ _ ↦ sum_abs_fieldTrig_le hαR θ)
    (fun θ _ ↦ by simp [fieldTrig_zero]) hγR
    (fun i θ _ ↦ by rw [tableTrig_zero]; simpa using hεt)
    (fun i θ _ ↦ abs_tableTrig_velTc_sub_le hK hu hv hb i θ)
    (fun i θ _ ↦ by simp)
    (fun i θ _ ↦ by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      exact div_le_div_of_nonneg_right (abs_velBallT_le hK hb i θ) (by norm_num))
    (sum_abs_wCoeff_real (hwaZ a a.isLt)) (sum_abs_wCoeff_real (hwbZ b hb)) (fun J q _ ↦ by simp)
    (fun i τ q hq ↦ abs_velTc_sub_reflect_le hK u v b i τ hq)

end NavierStokes.Nonuniqueness.Ball
