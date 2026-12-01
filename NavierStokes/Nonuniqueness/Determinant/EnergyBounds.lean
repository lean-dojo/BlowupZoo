/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.EnergyKernel
public import PDE.Analysis.Matrix.BilinearError

/-!
# From the kernel rows to the energy rows of the fields

The data rows, the angular rows and the moment row of an `EnergyKernel` encode `F` odd fields when
their slots are `2^P` times the coefficients in the odd cosines (`DataSpec`), within `1` of
`2^{qK}` times the angular families (`RowsSpec`), and within `η 2^{r₀}` of `2^{r₀}` times the
moments (`MomentSpec`). Then at every node the kernel row `ξ` of a field is within an ℓ¹ distance
`δ` of `2^e` times its exact row, `e = 62 + qK + P`, with `δ` independent of the node
(`sum_abs_xi_sub_le`), and the Gram value of two fields is within an explicit bound of
`2^{2e + r₀}` times the sine-rule pairing of their exact rows (`abs_laurentGram_sub_gram_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis CAS.Numerics Finset FiniteRank

/-- Every odd cosine mode has magnitude at most one at every real β, uniformly in its mode index. -/
theorem abs_cosMode_le (m : ℕ) (β : ℝ) : |cosMode m β| ≤ 1 := Real.abs_cos_le_one _

/-- The finite trigonometric expression for the tangent-weighted cosine mode has magnitude at most
`2*m+1`, without dividing by a cosine near an endpoint. -/
theorem abs_cosModeTan_le (m : ℕ) (β : ℝ) : |cosModeTan m β| ≤ 2 * (m : ℝ) + 1 := by
  induction m with
  | zero => simpa [cosModeTan] using Real.abs_sin_le_one β
  | succ n ih =>
    simp only [cosModeTan]
    have h1 := Real.abs_sin_le_one ((2 * (n : ℝ) + 1) * β)
    have h2 := Real.abs_sin_le_one ((2 * (n : ℝ) + 3) * β)
    calc _ ≤ |cosModeTan n β| + |Real.sin ((2 * (n : ℝ) + 1) * β)| +
          |Real.sin ((2 * (n : ℝ) + 3) * β)| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
      _ ≤ (2 * n + 1) + 1 + 1 := by gcongr
      _ = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- The doubled weighted cosine transform has magnitude at most `2*m+2`, obtained from its three
neighboring cosine frequencies. -/
theorem abs_two_mul_cosModeWeighted_le (m : ℕ) (β : ℝ) :
    |2 * cosModeWeighted m β| ≤ 2 * (m : ℝ) + 2 := by
  rw [cosModeWeighted_eq]
  have h1 := Real.abs_cos_le_one ((2 * (m : ℝ) - 1) * β)
  have h2 := Real.abs_cos_le_one ((2 * (m : ℝ) + 1) * β)
  have h3 := Real.abs_cos_le_one ((2 * (m : ℝ) + 3) * β)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [show 2 * ((-(m : ℝ) * Real.cos ((2 * (m : ℝ) - 1) * β) - Real.cos ((2 * (m : ℝ) + 1) * β) +
      ((m : ℝ) + 1) * Real.cos ((2 * (m : ℝ) + 3) * β)) / 2) =
      -(m : ℝ) * Real.cos ((2 * (m : ℝ) - 1) * β) - Real.cos ((2 * (m : ℝ) + 1) * β) +
      ((m : ℝ) + 1) * Real.cos ((2 * (m : ℝ) + 3) * β) by ring]
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  obtain ⟨c1, c2⟩ := abs_le.mp h3
  rw [abs_le]
  constructor <;> nlinarith

/-- Every transform of the first stage is at most `2m + 2` in absolute value. -/
theorem abs_energyTransform_le (tr m : ℕ) (β : ℝ) :
    |energyTransform tr m β| ≤ 2 * (m : ℝ) + 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases tr with _ | _ | tr
  · exact (abs_cosMode_le m β).trans (by linarith)
  · exact (abs_cosModeTan_le m β).trans (by linarith)
  · exact abs_two_mul_cosModeWeighted_le m β


variable {M L : ℕ}

/-- The coefficients of the three sources in the odd cosines: radial, doubled polar stencil,
swirl. -/
def srcCoeff (B : OddCoefficients M L) (src : ℕ) (l : Fin L) (m : ℕ) : ℝ :=
  match src with
  | 0 => cFormOf l (fun k ↦ B.radial k l) m
  | 1 => cFormOf l (fun k : Fin (M + 1) ↦ polarStencil l (fun k ↦ B.radial k l) k) m
  | _ => cFormOf 1 (fun k ↦ B.swirl k l) m

/-- The number of coefficients of a source. -/
def srcRows (M src : ℕ) : ℕ := if src = 1 then M + 2 else M + 1

/-- Each of the nine first-stage programs contracts the appropriate source coefficients with one of
the three transforms; the polar source has one extra radial coefficient. -/
theorem energyStageOne_eq_srcCoeff (B : OddCoefficients M L) {v : ℕ} (hv : v < 9) (l : Fin L)
    (β : ℝ) : energyStageOne B v l β =
      ∑ m ∈ range (srcRows M (v / 3)), srcCoeff B (v / 3) l m * energyTransform (v % 3) m β := by
  have h3 : v / 3 < 3 := by omega
  interval_cases hv' : v / 3 <;> simp only [energyStageOne, srcRows, srcCoeff, hv'] <;> rfl

/-- The β-independent bound `∑_m |d_m| (2m+2)` of a first-stage value. -/
def stageBound (B : OddCoefficients M L) (v : ℕ) (l : Fin L) : ℝ :=
  ∑ m ∈ range (srcRows M (v / 3)), |srcCoeff B (v / 3) l m| * (2 * m + 2)

/-- The coefficient-weighted sum of transform bounds controls a first-stage value uniformly in β. -/
theorem abs_energyStageOne_le (B : OddCoefficients M L) {v : ℕ} (hv : v < 9) (l : Fin L)
    (β : ℝ) : |energyStageOne B v l β| ≤ stageBound B v l := by
  rw [energyStageOne_eq_srcCoeff B hv]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_energyTransform_le _ m β) (abs_nonneg _)

namespace EnergyKernel

/-- The data rows encode the fields `B a`, `a < F`, at the scale `2^P`. -/
structure DataSpec (K : EnergyKernel) (B : ℕ → OddCoefficients M L) (P : ℕ) : Prop where
  /-- The kernel radial-mode parameter agrees with that of the odd fields. -/
  hM : K.M = M
  /-- The kernel angular-column count agrees with that of the odd fields. -/
  hL : K.L = L
  /-- For each field below `F` and source below three, slot `L*a+l` is exactly the source
  coefficient scaled by `2^P`, over all source rows. -/
  data : ∀ a < K.F, ∀ src < 3, ∀ l : Fin L, ∀ m < srcRows M src,
    (signedSlot K.w₁ (L * a + l) (K.data src m) : ℝ) = 2 ^ P * srcCoeff (B a) src l m

variable {K : EnergyKernel} {B : ℕ → OddCoefficients M L} {P : ℕ}

/-- A valid stored trigonometric table makes each kernel transform approximate `2^62` times its real
transform within `2*m+2` numerator units, at every node and radial index. -/
theorem modeVal_sound (hN : 0 < K.N) (hT : StoredTrig K.N K.lit) {tr : ℕ} (htr : tr < 3)
    (j m : ℕ) :
    |(K.modeVal tr j m : ℝ) - 2 ^ 62 * energyTransform tr m (j * Real.pi / (2 * K.N))| ≤
      2 * (m : ℝ) + 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  interval_cases tr
  · exact (modeValC_sound hN hT j m).trans (by linarith)
  · exact (modeValT_sound hN hT j m).trans (by linarith)
  · have h := modeValW_sound hN hT j m
    simp only [modeVal, energyTransform]
    rw [show (2 : ℝ) ^ 62 * (2 * cosModeWeighted m (j * Real.pi / (2 * K.N))) =
      2 ^ 63 * cosModeWeighted m (j * Real.pi / (2 * K.N)) by ring]
    exact h

/-- The first-stage values are `2^{62 + P}` times the first-stage vectors of the fields, within
`2^P ∑_m |d_m| (2m+2)`. -/
theorem abs_stageValue_sub_le (hD : K.DataSpec B P) (hN : 0 < K.N) (hT : StoredTrig K.N K.lit)
    {a : ℕ} (ha : a < K.F) {v : ℕ} (hv : v < 9) (j : ℕ) (l : Fin L) :
    |(K.stageValue v j (L * a + l) : ℝ) -
        2 ^ (62 + P) * energyStageOne (B a) v l (j * Real.pi / (2 * K.N))| ≤
      2 ^ P * stageBound (B a) v l := by
  have hnr : K.nrows (v / 3) = srcRows M (v / 3) := by
    simp only [nrows, srcRows, hD.hM]
  rw [energyStageOne_eq_srcCoeff (B a) hv, stageValue, hnr, stageBound, mul_sum, mul_sum]
  push_cast
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
  rw [hD.data a ha (v / 3) (by omega) l m (mem_range.mp hm)]
  have h := modeVal_sound hN hT (tr := v % 3) (by omega) j m
  rw [show (K.modeVal (v % 3) j m : ℝ) * (2 ^ P * srcCoeff (B a) (v / 3) l m) -
      2 ^ (62 + P) * (srcCoeff (B a) (v / 3) l m * energyTransform (v % 3) m
        (j * Real.pi / (2 * K.N))) =
      2 ^ P * srcCoeff (B a) (v / 3) l m * ((K.modeVal (v % 3) j m : ℝ) -
        2 ^ 62 * energyTransform (v % 3) m (j * Real.pi / (2 * K.N))) by rw [pow_add]; ring,
    abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (by positivity)

end EnergyKernel


/-- Every energy-program term selects one of nine first-stage vectors and one of eight angular
families, including the final-program fallback. -/
theorem energyTerms_lt (comp : ℕ) : ∀ x ∈ energyTerms comp, x.1 < 9 ∧ x.2 < 8 := by
  intro x hx
  rcases lt_or_ge comp 11 with h | h
  · interval_cases comp <;> simp only [energyTerms, List.mem_cons, List.not_mem_nil, or_false]
      at hx <;> rcases hx with rfl | rfl <;> simp
  · obtain ⟨n, rfl⟩ : ∃ n, comp = n + 11 := ⟨comp - 11, by omega⟩
    have ht : energyTerms (n + 11) = [(0, 0), (3, 4)] := rfl
    rw [ht] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp

/-- `|∑_x f x - ∑_x g x| ≤ ∑_x |f x - g x|` over a list. -/
theorem abs_list_sum_sub_le {ι : Type*} (l : List ι) (f g : ι → ℝ) :
    |(l.map f).sum - (l.map g).sum| ≤ (l.map fun x ↦ |f x - g x|).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    calc |f x + (l.map f).sum - (g x + (l.map g).sum)|
        = |(f x - g x) + ((l.map f).sum - (l.map g).sum)| := by ring_nf
      _ ≤ |f x - g x| + |(l.map f).sum - (l.map g).sum| := abs_add_le _ _
      _ ≤ _ := by gcongr

/-- The ℓ¹ norm of an angular row over `q` slots. -/
def famNorm (L q f : ℕ) (l : Fin L) : ℝ := ∑ t ∈ range q, |energyFamily L f l t|

/-- The β-independent ℓ¹ distance of a kernel row to `2^e` times the exact row. -/
def xiErr (B : OddCoefficients M L) (comp q qK : ℕ) : ℝ :=
  ((energyTerms comp).map fun x ↦ ∑ l : Fin L, stageBound B x.1 l *
    ((famNorm L q x.2 l + q / 2 ^ qK) / 2 ^ 62 + q / 2 ^ qK)).sum

namespace EnergyKernel

/-- The angular rows encode the families at the scale `2^{qK}`, with their zeros and their
symmetry. -/
structure RowsSpec (K : EnergyKernel) (qK : ℕ) : Prop where
  /-- The kernel angular-column count is the family parameter `L`. -/
  hL : K.L = L
  /-- For all eight families and each column, every signed row slot approximates `2^qK` times its
  angular coefficient with error at most one. -/
  rows : ∀ f < 8, ∀ l : Fin L, ∀ t < K.q,
    |(signedSlot K.W t (K.rows f l) : ℝ) - 2 ^ qK * energyFamily L f l t| ≤ 1

variable {K : EnergyKernel} {B : ℕ → OddCoefficients M L} {P qK : ℕ}

/-- The β-independent first-stage allowance is nonnegative because each source magnitude is weighted
by `2*m+2`. -/
theorem stageBound_nonneg (B : OddCoefficients M L) (v : ℕ) (l : Fin L) :
    0 ≤ stageBound B v l :=
  sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (by positivity)

/-- **The kernel rows.** At every node the kernel row of a field is within ℓ¹ distance `xiErr`
of `2^{62+P+qK}` times its exact row, after division by that power. -/
theorem sum_abs_xi_sub_le (hD : K.DataSpec B P) (hR : K.RowsSpec (L := L) qK) (hN : 0 < K.N)
    (hT : StoredTrig K.N K.lit) {a : ℕ} (ha : a < K.F) (comp j : ℕ) :
    ∑ t ∈ range K.q, |(K.xi a comp j t : ℝ) / 2 ^ (62 + P + qK) -
        energyCore (B a) comp (j * Real.pi / (2 * K.N)) t| ≤ xiErr (B a) comp K.q qK := by
  set β := j * Real.pi / (2 * K.N)
  have hL := hD.hL
  have hterm : ∀ x ∈ energyTerms comp, ∑ t ∈ range K.q,
      |(K.termValue x.1 x.2 a j t : ℝ) / 2 ^ (62 + P + qK) -
        ∑ l : Fin L, energyStageOne (B a) x.1 l β * energyFamily L x.2 l t| ≤
      ∑ l : Fin L, stageBound (B a) x.1 l *
        ((famNorm L K.q x.2 l + K.q / 2 ^ qK) / 2 ^ 62 + K.q / 2 ^ qK) := by
    intro x hx
    obtain ⟨hv, hf⟩ := energyTerms_lt comp x hx
    have hpt : ∀ l : Fin L, ∀ t < K.q,
        |(K.stageValue x.1 j (L * a + l) : ℝ) * (signedSlot K.W t (K.rows x.2 l) : ℝ) /
            2 ^ (62 + P + qK) - energyStageOne (B a) x.1 l β * energyFamily L x.2 l t| ≤
          stageBound (B a) x.1 l / 2 ^ 62 * (|energyFamily L x.2 l t| + 1 / 2 ^ qK) +
            stageBound (B a) x.1 l / 2 ^ qK := by
      intro l t ht
      set S' := (K.stageValue x.1 j (L * a + l) : ℝ)
      set R' := (signedSlot K.W t (K.rows x.2 l) : ℝ)
      set S := energyStageOne (B a) x.1 l β
      set R := energyFamily L x.2 l t
      have h1 : |S' - 2 ^ (62 + P) * S| ≤ 2 ^ P * stageBound (B a) x.1 l :=
        abs_stageValue_sub_le hD hN hT ha hv j l
      have h2 : |R' - 2 ^ qK * R| ≤ 1 := hR.rows x.2 hf l t ht
      have h3 : |S| ≤ stageBound (B a) x.1 l := abs_energyStageOne_le (B a) hv l β
      have hp : (0 : ℝ) < 2 ^ P := by positivity
      have hk : (0 : ℝ) < 2 ^ qK := by positivity
      have h62 : (0 : ℝ) < 2 ^ 62 := by positivity
      have e1 : |S' / 2 ^ (62 + P) - S| ≤ stageBound (B a) x.1 l / 2 ^ 62 := by
        have h62P : (0 : ℝ) < 2 ^ (62 + P) := by positivity
        rw [show S' / 2 ^ (62 + P) - S = (S' - 2 ^ (62 + P) * S) / 2 ^ (62 + P) by
          field_simp, abs_div, abs_of_pos h62P]
        calc |S' - 2 ^ (62 + P) * S| / 2 ^ (62 + P) ≤ 2 ^ P * stageBound (B a) x.1 l /
            2 ^ (62 + P) := div_le_div_of_nonneg_right h1 h62P.le
          _ = stageBound (B a) x.1 l / 2 ^ 62 := by rw [pow_add]; field_simp
      have e2 : |R' / 2 ^ qK - R| ≤ 1 / 2 ^ qK := by
        rw [show R' / 2 ^ qK - R = (R' - 2 ^ qK * R) / 2 ^ qK by field_simp, abs_div,
          abs_of_pos hk]
        exact div_le_div_of_nonneg_right h2 hk.le
      have e3 : |R' / 2 ^ qK| ≤ |R| + 1 / 2 ^ qK := by
        have := abs_add_le (R' / 2 ^ qK - R) R
        rw [sub_add_cancel] at this
        linarith
      rw [show S' * R' / 2 ^ (62 + P + qK) - S * R =
          (S' / 2 ^ (62 + P) - S) * (R' / 2 ^ qK) + S * (R' / 2 ^ qK - R) by
        rw [pow_add]; field_simp; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hb0 := stageBound_nonneg (B a) x.1 l
      calc |S' / 2 ^ (62 + P) - S| * |R' / 2 ^ qK| + |S| * |R' / 2 ^ qK - R|
          ≤ stageBound (B a) x.1 l / 2 ^ 62 * (|R| + 1 / 2 ^ qK) +
            stageBound (B a) x.1 l * (1 / 2 ^ qK) := by
            gcongr
        _ = _ := by ring
    have hsum : ∀ t, (K.termValue x.1 x.2 a j t : ℝ) =
        ∑ l : Fin L, (K.stageValue x.1 j (L * a + l) : ℝ) *
          (signedSlot K.W t (K.rows x.2 l) : ℝ) := by
      intro t
      rw [termValue, hL, ← Fin.sum_univ_eq_sum_range (fun l ↦ K.stageValue x.1 j (L * a + l) *
        signedSlot K.W t (K.rows x.2 l))]
      push_cast
      rfl
    calc _ ≤ ∑ t ∈ range K.q, ∑ l : Fin L,
          (stageBound (B a) x.1 l / 2 ^ 62 * (|energyFamily L x.2 l t| + 1 / 2 ^ qK) +
            stageBound (B a) x.1 l / 2 ^ qK) := sum_le_sum fun t ht ↦ by
          rw [hsum, sum_div, ← sum_sub_distrib]
          exact (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun l _ ↦ hpt l t (mem_range.mp ht))
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun l _ ↦ ?_
          simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, famNorm,
            mul_add]
          ring
  calc ∑ t ∈ range K.q, |(K.xi a comp j t : ℝ) / 2 ^ (62 + P + qK) - energyCore (B a) comp β t|
      ≤ ∑ t ∈ range K.q, ((energyTerms comp).map fun x ↦
          |(K.termValue x.1 x.2 a j t : ℝ) / 2 ^ (62 + P + qK) -
            ∑ l : Fin L, energyStageOne (B a) x.1 l β * energyFamily L x.2 l t|).sum :=
        sum_le_sum fun t _ ↦ by
          rw [xi_eq_termValue, energyCore]
          push_cast
          rw [List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
          exact abs_list_sum_sub_le _ _ _
    _ = ((energyTerms comp).map fun x ↦ ∑ t ∈ range K.q,
          |(K.termValue x.1 x.2 a j t : ℝ) / 2 ^ (62 + P + qK) -
            ∑ l : Fin L, energyStageOne (B a) x.1 l β * energyFamily L x.2 l t|).sum :=
        by simp only [← Multiset.sum_coe, ← Multiset.map_coe]; exact Multiset.sum_map_sum.symm
    _ ≤ xiErr (B a) comp K.q qK := List.sum_le_sum hterm

end EnergyKernel

end NavierStokes.Nonuniqueness.Determinant
