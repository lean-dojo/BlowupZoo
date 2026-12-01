/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstanceSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilyValues
public import CAS.Numerics.TrigTable

/-!
# The field series of the residual kernel against exact series

The kernel combines the first-stage values `stageVal` (at `2^99`) with integer coefficients built
from the node constants (at `2^48`), rounds the scalars back to `2^48` and combines them with the
stored family rows (at `2^52`): slot `u + 1` of the field series `p` is, exactly,
`∑_g ∑_l roundShift 99 (∑ c · stageVal) · resRowInt` (`signedSlot_fieldSeriesOf_eq`).

Given real data `H v l` with `|stageVal - 2^99 H| ≤ δ` and node constants `κ n` with
`|nodeConst j n - 2^48 κ n| ≤ ε n`, the series is `2^100` times the exact series `seriesEx`, the
same program on `H`, the exact coefficients (`fieldProgramEx`) and the exact rows `resFamExact`,
within `seriesErr` (`abs_fieldSeries_sub_le`), and in `ℓ¹` over the coefficients of the series
within `seriesErrL1`, built from the per-row numbers `famL1` and `famNnz`
(`sum_abs_fieldSeries_sub_le`). The coefficient errors of the program are `fieldProgramErr`
(`fieldProgram_approx`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset

/-! ### The stored rows -/

/-- The stored family of the kernel field family `f`: `f` for `f < 11`, the odd sines `15` for
`f = 11`. -/
def famIdx (f : ℕ) : ℕ := if f < 11 then f else 15

/-- The parity of the frequencies of the stored family `F`: `1` odd, `0` even. -/
def resPar (F : ℕ) : ℕ := cond (resFamOdd F) 1 0

/-- The field-family selector always chooses one of the eighteen residual families, using profile
swirl family 15 for its final fallback. -/
theorem famIdx_lt (f : ℕ) : famIdx f < 18 := by unfold famIdx; split_ifs <;> omega

/-- After the leading slot, compact family slot `u+1` is the rounded coefficient at Laurent index
`2*u+parity`, preserving the family frequency parity. -/
theorem resRowSlot_succ (F l u : ℕ) :
    resRowSlot F l (u + 1) = resRowInt F l (2 * u + resPar F) := by
  simp [resRowSlot, resPar]

/-- A stored row whose signed slots pass the guard holds its slots exactly. -/
theorem signedSlot_resFamRow {F l n : ℕ} (hn : n ≤ resFamLen F + 1)
    (hg : signedGuardCheck 160 71 n (resFamRow F l) = true) {t : ℕ} (ht : t < n) :
    signedSlot 160 t (resFamRow F l) = resRowSlot F l t := by
  have hb := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) hg ht
  rw [show slotBias 71 = 2 ^ 70 from slotBias_succ 70] at hb
  have hs : slot 160 t (resFamRow F l) = encodeSlot 160 (resRowSlot F l t) := by
    rw [resFamRow, biasedPack, slot_packed_eq (fun k _ ↦ encodeSlot_lt 160 _),
      ite_eq_left (by omega)]
  have hB : slotBias 160 = 2 ^ 159 := slotBias_succ 159
  have hfit : FitsSlot 160 (resRowSlot F l t) := by
    unfold signedSlot at hb
    rw [hs, hB] at hb
    unfold encodeSlot at hb
    rw [slotMask_eq, hB] at hb
    unfold FitsSlot
    rw [hB]
    generalize resRowSlot F l t = c at hb ⊢
    omega
  rw [signedSlot, hs, encodeSlot_of_fits hfit]
  ring

/-- A stored family row passing its guard has the rounded integers of the family in its slots
from `1`. -/
theorem signedSlot_succ_of_getD {xs : List ℕ} {F l n u : ℕ}
    (h : xs.getD l 0 = resFamRow F l ∧ signedGuardCheck 160 71 n (xs.getD l 0) = true)
    (hn : n = resFamLen F + 1) (hu : u < resFamLen F) :
    signedSlot 160 (u + 1) (xs.getD l 0) = resRowInt F l (2 * u + resPar F) := by
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2 ⊢
  rw [signedSlot_resFamRow hn.le h2 (by omega), resRowSlot_succ]

/-- For the twelve kernel field families, the compact length agrees with that of the selected
residual family, including the final profile-swirl family. -/
theorem famLen_eq {f : ℕ} (hf : f < 12) : residualKernel.famLen f = resFamLen (famIdx f) := by
  interval_cases f <;> rfl

/-- **The rows of the kernel field families.** Slot `u + 1` of row `l` of the kernel family `f`
is `resRowInt (famIdx f) l (2u + parity)`. -/
theorem residualKernel_famSlot {f l u : ℕ} (hf : f < 12) (hl : l < 150)
    (hu : u < residualKernel.famLen f) :
    signedSlot 160 (u + 1) ((residualKernel.fam f).getD l 0) =
      resRowInt (famIdx f) l (2 * u + resPar (famIdx f)) := by
  rw [famLen_eq hf] at hu
  interval_cases f
  · exact signedSlot_succ_of_getD (resFamList0_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList1_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList2_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList3_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList4_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList5_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList6_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList7_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList8_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList9_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList10_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList15_getD hl) rfl hu

/-- The seven kernel profile families have exactly the compact lengths of residual families 11
through 17. -/
theorem pfamLen_eq {f : ℕ} (hf : f < 7) : residualKernel.pfamLen f = resFamLen (11 + f) := by
  interval_cases f <;> rfl

/-- **The rows of the kernel profile families.** Slot `u + 1` of row `l` of the kernel profile
family `f` is `resRowInt (11 + f) l (2u + parity)`. -/
theorem residualKernel_pfamSlot {f l u : ℕ} (hf : f < 7) (hl : l < 150)
    (hu : u < residualKernel.pfamLen f) :
    signedSlot 160 (u + 1) ((residualKernel.pfam f).getD l 0) =
      resRowInt (11 + f) l (2 * u + resPar (11 + f)) := by
  rw [pfamLen_eq hf] at hu
  interval_cases f
  · exact signedSlot_succ_of_getD (resFamList11_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList12_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList13_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList14_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList15_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList16_getD hl) rfl hu
  · exact signedSlot_succ_of_getD (resFamList17_getD hl) rfl hu

/-! ### The rounded rows -/

/-- `1` where the numerator of the family `F` at `(l, t)` does not vanish, `0` where it does. -/
def nzInd (F l t : ℕ) : ℝ := if resNum F l t ≠ 0 then 1 else 0

/-- The `ℓ¹` norm of the exact row `l` of the stored family `F` over its coefficients. -/
def famL1 (F l : ℕ) : ℝ := ∑ u ∈ range (resFamLen F), |resFamExact F l (2 * u + resPar F)|

/-- The number of nonzero coefficients of the row `l` of the stored family `F`. -/
def famNnz (F l : ℕ) : ℕ :=
  ((range (resFamLen F)).filter fun u ↦ resNum F l (2 * u + resPar F) ≠ 0).card

/-- The rounded rows are exact where the numerator vanishes, within `1/2` elsewhere. -/
theorem abs_resRowInt_sub_le_nz {F l : ℕ} (hF : F < 18) (hl : l < 150) (t : ℕ) :
    |(resRowInt F l t : ℝ) - 2 ^ 52 * resFamExact F l t| ≤ nzInd F l t / 2 := by
  by_cases h : resNum F l t = 0
  · have h1 : resRowInt F l t = 0 := by
      rw [resRowInt, h, mul_zero, symRound_zero (resDen_pos F l)]
    have h2 : resFamExact F l t = 0 := by rw [resFamExact_eq hF hl, h]; simp
    simp [nzInd, h, h1, h2]
  · have h3 := abs_resRowInt_sub_le hF hl t
    have hn : nzInd F l t = 1 := by simp [nzInd, h]
    rw [hn]
    have e : (resRowInt F l t : ℝ) - 2 ^ 52 * resFamExact F l t =
        2 ^ 52 * ((resRowInt F l t : ℝ) / 2 ^ 52 - resFamExact F l t) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (2 : ℝ) ^ 52 * (1 / 2 ^ 53) := by gcongr
      _ = 1 / 2 := by norm_num

/-- Summing the coefficient nonzero indicators over the compact family window counts exactly
`famNnz`, so zero coefficients incur no rounding allowance. -/
theorem sum_nzInd (F l : ℕ) :
    ∑ u ∈ range (resFamLen F), nzInd F l (2 * u + resPar F) = famNnz F l := by
  simp only [nzInd, famNnz]
  rw [Finset.sum_boole]

/-- For a valid family row, the rounded coefficients have ℓ¹ size at most `2^52` times the exact row
size plus one half for each nonzero numerator. -/
theorem sum_abs_resRowInt_le {F l : ℕ} (hF : F < 18) (hl : l < 150) :
    ∑ u ∈ range (resFamLen F), |(resRowInt F l (2 * u + resPar F) : ℝ)| ≤
      2 ^ 52 * famL1 F l + famNnz F l / 2 := by
  rw [famL1, mul_sum, ← sum_nzInd, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun u _ ↦ ?_
  have h := abs_resRowInt_sub_le_nz hF hl (2 * u + resPar F)
  have h' := abs_sub_abs_le_abs_sub (resRowInt F l (2 * u + resPar F) : ℝ)
    (2 ^ 52 * resFamExact F l (2 * u + resPar F))
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52), sub_le_iff_le_add'] at h'
  exact h'.trans (by gcongr)

/-- The `ℓ¹` norm of an exact row from the stored integers. -/
theorem famL1_le {F l : ℕ} (hF : F < 18) (hl : l < 150) :
    famL1 F l ≤ (∑ u ∈ range (resFamLen F), |(resRowInt F l (2 * u + resPar F) : ℝ)|) / 2 ^ 52 +
      famNnz F l / 2 ^ 53 := by
  have hs : (famNnz F l : ℝ) / 2 ^ 53 =
      (∑ u ∈ range (resFamLen F), nzInd F l (2 * u + resPar F)) / 2 / 2 ^ 52 := by
    rw [sum_nzInd]; ring
  rw [hs, ← add_div, le_div_iff₀ (by positivity), famL1, sum_mul, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun u _ ↦ ?_
  have h := abs_resRowInt_sub_le_nz hF hl (2 * u + resPar F)
  have h' := abs_sub_abs_le_abs_sub (2 ^ 52 * resFamExact F l (2 * u + resPar F))
    (resRowInt F l (2 * u + resPar F) : ℝ)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52), abs_sub_comm,
    sub_le_iff_le_add'] at h'
  rw [mul_comm]
  exact h'.trans (by gcongr)

/-! ### Real pass groups -/

/-- A real pass group: the terms `((c', e), v)` of exact coefficient `c'` with error bound `e` on
the vector `v`, and the family. -/
abbrev RGroup := List ((ℝ × ℝ) × ℕ) × ℕ

/-- Integer terms approximating real ones at `2^48`: the same vectors, `|c - 2^48 c'| ≤ e`. -/
def TermsApprox (cs : List (ℤ × ℕ)) (rs : List ((ℝ × ℝ) × ℕ)) : Prop :=
  List.Forall₂ (fun c r ↦ c.2 = r.2 ∧ |(c.1 : ℝ) - 2 ^ 48 * r.1.1| ≤ r.1.2) cs rs

/-- An integer program approximating a real one group by group: the same families, the terms as
in `TermsApprox`. -/
def ProgApprox (prog : List ResidualKernel.PassGroup) (rprog : List RGroup) : Prop :=
  List.Forall₂ (fun g r ↦ g.2 = r.2 ∧ TermsApprox g.1 r.1) prog rprog

/-- The exact scalar `∑ c' H_v(l)` of real terms at the column `l`. -/
def scalEx (H : ℕ → ℕ → ℝ) (rs : List ((ℝ × ℝ) × ℕ)) (l : ℕ) : ℝ :=
  (rs.map fun r ↦ r.1.1 * H r.2 l).sum

/-- The error bound of a scalar rounded from `2^(s + 48)` to `2^48`, its vectors within `δ` of
`2^s H`: the rounding `1/2` and the propagated errors of the vectors and of the coefficients. -/
def scalErr (s : ℕ) (H δ : ℕ → ℕ → ℝ) (rs : List ((ℝ × ℝ) × ℕ)) (l : ℕ) : ℝ :=
  1 / 2 + (rs.map fun r ↦ (2 ^ 48 * |r.1.1| + r.1.2) * δ r.2 l + r.1.2 * 2 ^ s * |H r.2 l|).sum /
    2 ^ s

/-- Every real term in an approximated list has a matching integer term with the same vector index,
and its coefficient-error allowance is nonnegative. -/
theorem TermsApprox.mem {cs : List (ℤ × ℕ)} {rs : List ((ℝ × ℝ) × ℕ)} (h : TermsApprox cs rs)
    {r : (ℝ × ℝ) × ℕ} (hr : r ∈ rs) : (∃ c ∈ cs, c.2 = r.2) ∧ 0 ≤ r.1.2 := by
  induction h with
  | nil => simp at hr
  | @cons c r' cs rs hcr _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact ⟨⟨c, List.mem_cons_self, hcr.1⟩, (abs_nonneg _).trans hcr.2⟩
    · obtain ⟨⟨c', hc', he⟩, hn⟩ := ih hr'
      exact ⟨⟨c', List.mem_cons_of_mem _ hc', he⟩, hn⟩

/-- Every real group in an approximated program has a matching integer group with the same family
and termwise coefficient approximations. -/
theorem ProgApprox.mem {prog : List ResidualKernel.PassGroup} {rprog : List RGroup}
    (h : ProgApprox prog rprog) {rg : RGroup} (hrg : rg ∈ rprog) :
    ∃ g ∈ prog, g.2 = rg.2 ∧ TermsApprox g.1 rg.1 := by
  induction h with
  | nil => simp at hrg
  | @cons g rg' prog rprog hgr _ ih =>
    rcases List.mem_cons.mp hrg with rfl | hr'
    · exact ⟨g, List.mem_cons_self, hgr⟩
    · obtain ⟨g', hg', he⟩ := ih hr'
      exact ⟨g', List.mem_cons_of_mem _ hg', he⟩

/-- The scalar rounding-error budget is nonnegative whenever the referenced coefficient and stage
error allowances are nonnegative. -/
theorem scalErr_nonneg {s : ℕ} {H δ : ℕ → ℕ → ℝ} {rs : List ((ℝ × ℝ) × ℕ)} {l : ℕ}
    (he : ∀ r ∈ rs, 0 ≤ r.1.2) (hδ : ∀ r ∈ rs, 0 ≤ δ r.2 l) : 0 ≤ scalErr s H δ rs l := by
  unfold scalErr
  have : 0 ≤ (rs.map fun r ↦ (2 ^ 48 * |r.1.1| + r.1.2) * δ r.2 l +
      r.1.2 * 2 ^ s * |H r.2 l|).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have := he r hr
      have := hδ r hr
      positivity
  positivity

/-- The combination of integer terms with integer values `x` against the exact one. -/
theorem abs_termSum_sub_le {cs : List (ℤ × ℕ)} {rs : List ((ℝ × ℝ) × ℕ)} (h : TermsApprox cs rs)
    (s : ℕ) (x : ℕ → ℤ) (H δ : ℕ → ℝ) (hx : ∀ r ∈ rs, |(x r.2 : ℝ) - 2 ^ s * H r.2| ≤ δ r.2) :
    |(((cs.map fun c ↦ c.1 * x c.2).sum : ℤ) : ℝ) -
        2 ^ (s + 48) * (rs.map fun r ↦ r.1.1 * H r.2).sum| ≤
      (rs.map fun r ↦ (2 ^ 48 * |r.1.1| + r.1.2) * δ r.2 + r.1.2 * 2 ^ s * |H r.2|).sum := by
  induction h with
  | nil => simp
  | @cons c r cs rs hcr _ ih =>
    obtain ⟨hv, he⟩ := hcr
    have hx1 := hx r List.mem_cons_self
    have ih' := ih fun r' hr' ↦ hx r' (List.mem_cons_of_mem _ hr')
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]
    rw [hv]
    have hδ : 0 ≤ δ r.2 := (abs_nonneg _).trans hx1
    have hc : |(c.1 : ℝ)| ≤ 2 ^ 48 * |r.1.1| + r.1.2 := by
      have := abs_sub_abs_le_abs_sub (c.1 : ℝ) (2 ^ 48 * r.1.1)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)] at this
      linarith
    have h1 : |(c.1 : ℝ) * ((x r.2 : ℝ) - 2 ^ s * H r.2)| ≤ (2 ^ 48 * |r.1.1| + r.1.2) * δ r.2 := by
      rw [abs_mul]
      exact mul_le_mul hc hx1 (abs_nonneg _) ((abs_nonneg _).trans hc)
    have h2 : |2 ^ s * H r.2 * ((c.1 : ℝ) - 2 ^ 48 * r.1.1)| ≤ r.1.2 * 2 ^ s * |H r.2| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s)]
      have := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2 : ℝ) ^ s * |H r.2|)
      linarith
    set A : ℝ := (((cs.map fun c ↦ c.1 * x c.2).sum : ℤ) : ℝ)
    set B : ℝ := (rs.map fun r ↦ r.1.1 * H r.2).sum
    have e : (c.1 : ℝ) * x r.2 + A - 2 ^ (s + 48) * (r.1.1 * H r.2 + B) =
        ((c.1 : ℝ) * ((x r.2 : ℝ) - 2 ^ s * H r.2) + 2 ^ s * H r.2 * ((c.1 : ℝ) - 2 ^ 48 * r.1.1)) +
          (A - 2 ^ (s + 48) * B) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le ((c.1 : ℝ) * ((x r.2 : ℝ) - 2 ^ s * H r.2))
      (2 ^ s * H r.2 * ((c.1 : ℝ) - 2 ^ 48 * r.1.1))
    linarith

/-- **A rounded scalar.** The combination rounded from `2^(s + 48)` is within `scalErr` of `2^48`
times the exact scalar. -/
theorem abs_roundShift_termSum_sub_le {cs : List (ℤ × ℕ)} {rs : List ((ℝ × ℝ) × ℕ)}
    (h : TermsApprox cs rs) {s : ℕ} (hs : 1 ≤ s) (x : ℕ → ℤ) (H δ : ℕ → ℝ)
    (hx : ∀ r ∈ rs, |(x r.2 : ℝ) - 2 ^ s * H r.2| ≤ δ r.2) :
    |(roundShift s ((cs.map fun c ↦ c.1 * x c.2).sum) : ℝ) -
        2 ^ 48 * (rs.map fun r ↦ r.1.1 * H r.2).sum| ≤
      1 / 2 + (rs.map fun r ↦ (2 ^ 48 * |r.1.1| + r.1.2) * δ r.2 + r.1.2 * 2 ^ s * |H r.2|).sum /
        2 ^ s := by
  have h1 := abs_roundShift_sub_le s hs ((cs.map fun c ↦ c.1 * x c.2).sum)
  have h2 := abs_termSum_sub_le h s x H δ hx
  set S : ℤ := (cs.map fun c ↦ c.1 * x c.2).sum
  set σ : ℝ := (rs.map fun r ↦ r.1.1 * H r.2).sum
  set E : ℝ := (rs.map fun r ↦ (2 ^ 48 * |r.1.1| + r.1.2) * δ r.2 + r.1.2 * 2 ^ s * |H r.2|).sum
  have hpos : (0 : ℝ) < 2 ^ s := by positivity
  have e : (S : ℝ) / 2 ^ s - 2 ^ 48 * σ = ((S : ℝ) - 2 ^ (s + 48) * σ) / 2 ^ s := by
    rw [pow_add]; field_simp
  have h3 : |(S : ℝ) / 2 ^ s - 2 ^ 48 * σ| ≤ E / 2 ^ s := by
    rw [e, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right h2 hpos.le
  calc |(roundShift s S : ℝ) - 2 ^ 48 * σ|
      ≤ |(roundShift s S : ℝ) - S / 2 ^ s| + |(S : ℝ) / 2 ^ s - 2 ^ 48 * σ| := abs_sub_le _ _ _
    _ ≤ 1 / 2 + E / 2 ^ s := add_le_add h1 h3

/-- `abs_roundShift_termSum_sub_le` at the column `l`, in terms of `scalEx` and `scalErr`. -/
theorem abs_roundShift_scal_sub_le {cs : List (ℤ × ℕ)} {rs : List ((ℝ × ℝ) × ℕ)}
    (h : TermsApprox cs rs) {s : ℕ} (hs : 1 ≤ s) (x : ℕ → ℕ → ℤ) (H δ : ℕ → ℕ → ℝ) (l : ℕ)
    (hx : ∀ r ∈ rs, |(x r.2 l : ℝ) - 2 ^ s * H r.2 l| ≤ δ r.2 l) :
    |(roundShift s ((cs.map fun c ↦ c.1 * x c.2 l).sum) : ℝ) - 2 ^ 48 * scalEx H rs l| ≤
      scalErr s H δ rs l :=
  abs_roundShift_termSum_sub_le h hs (fun v ↦ x v l) (fun v ↦ H v l) (fun v ↦ δ v l) hx

/-- A rounded scalar times a rounded row entry against the exact product at `2^100`. -/
theorem abs_scalRow_mul_sub_le {G R : ℤ} {σ ρ A N : ℝ} (hG : |(G : ℝ) - 2 ^ 48 * σ| ≤ A)
    (hR : |(R : ℝ) - 2 ^ 52 * ρ| ≤ N / 2) :
    |((G * R : ℤ) : ℝ) - 2 ^ 100 * (σ * ρ)| ≤ A * |(R : ℝ)| + 2 ^ 47 * |σ| * N := by
  have e : ((G * R : ℤ) : ℝ) - 2 ^ 100 * (σ * ρ) =
      ((G : ℝ) - 2 ^ 48 * σ) * R + 2 ^ 48 * σ * ((R : ℝ) - 2 ^ 52 * ρ) := by push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hG (abs_nonneg _)
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    have := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ (2 : ℝ) ^ 48 * |σ|)
    calc _ ≤ 2 ^ 48 * |σ| * (N / 2) := this
      _ = 2 ^ 47 * |σ| * N := by ring

/-- **A program of rounded pass groups** against the exact program: the sum over the groups of the
combinations of their rounded scalars with the rows `R` is within the sum of `scalErr · |R|` and
`2^47 |σ| N` of `2^100` times the exact sum, the rows `R` within `N / 2` of `2^52 ρ`. -/
theorem abs_progSum_sub_le {prog : List ResidualKernel.PassGroup} {rprog : List RGroup}
    (hA : ProgApprox prog rprog) {s : ℕ} (hs : 1 ≤ s) (n : ℕ) (x : ℕ → ℕ → ℤ) (H δ : ℕ → ℕ → ℝ)
    (R : ℕ → ℕ → ℤ) (ρ N : ℕ → ℕ → ℝ)
    (hx : ∀ rg ∈ rprog, ∀ l < n, ∀ r ∈ rg.1, |(x r.2 l : ℝ) - 2 ^ s * H r.2 l| ≤ δ r.2 l)
    (hR : ∀ rg ∈ rprog, ∀ l < n, |(R rg.2 l : ℝ) - 2 ^ 52 * ρ rg.2 l| ≤ N rg.2 l / 2) :
    |(((prog.map fun g ↦ ∑ l ∈ range n,
          roundShift s ((g.1.map fun c ↦ c.1 * x c.2 l).sum) * R g.2 l).sum : ℤ) : ℝ) -
        2 ^ 100 * (rprog.map fun rg ↦ ∑ l ∈ range n, scalEx H rg.1 l * ρ rg.2 l).sum| ≤
      (rprog.map fun rg ↦ ∑ l ∈ range n, (scalErr s H δ rg.1 l * |(R rg.2 l : ℝ)| +
        2 ^ 47 * |scalEx H rg.1 l| * N rg.2 l)).sum := by
  induction hA with
  | nil => simp
  | @cons g rg prog rprog hgr _ ih =>
    obtain ⟨hf, ht⟩ := hgr
    have ih' := ih (fun rg' hrg' ↦ hx rg' (List.mem_cons_of_mem _ hrg'))
      (fun rg' hrg' ↦ hR rg' (List.mem_cons_of_mem _ hrg'))
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    rw [hf]
    have hgrp : |((∑ l ∈ range n, roundShift s ((g.1.map fun c ↦ c.1 * x c.2 l).sum) *
          R rg.2 l : ℤ) : ℝ) - 2 ^ 100 * ∑ l ∈ range n, scalEx H rg.1 l * ρ rg.2 l| ≤
        ∑ l ∈ range n, (scalErr s H δ rg.1 l * |(R rg.2 l : ℝ)| +
          2 ^ 47 * |scalEx H rg.1 l| * N rg.2 l) := by
      rw [Int.cast_sum, mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl ↦ ?_)
      have hl' := mem_range.mp hl
      have hG : |(roundShift s ((g.1.map fun c ↦ c.1 * x c.2 l).sum) : ℝ) -
          2 ^ 48 * scalEx H rg.1 l| ≤ scalErr s H δ rg.1 l :=
        abs_roundShift_scal_sub_le ht hs x H δ l (fun r hr ↦ hx rg List.mem_cons_self l hl' r hr)
      exact abs_scalRow_mul_sub_le hG (hR rg List.mem_cons_self l hl')
    set P : ℝ := (((prog.map fun g ↦ ∑ l ∈ range n,
      roundShift s ((g.1.map fun c ↦ c.1 * x c.2 l).sum) * R g.2 l).sum : ℤ) : ℝ)
    set Q : ℝ := (rprog.map fun rg ↦ ∑ l ∈ range n, scalEx H rg.1 l * ρ rg.2 l).sum
    set G0 : ℝ := ((∑ l ∈ range n, roundShift s ((g.1.map fun c ↦ c.1 * x c.2 l).sum) *
      R rg.2 l : ℤ) : ℝ)
    set Q0 : ℝ := ∑ l ∈ range n, scalEx H rg.1 l * ρ rg.2 l
    have e : G0 + P - 2 ^ 100 * (Q0 + Q) = (G0 - 2 ^ 100 * Q0) + (P - 2 ^ 100 * Q) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hgrp ih')

/-- A finite sum of list sums is the list sum of the finite sums, the list form of
`Multiset.sum_map_sum`. -/
theorem sum_list_map_comm {α : Type*} (L : List α) (s : Finset ℕ) (F : ℕ → α → ℝ) :
    ∑ u ∈ s, (L.map (F u)).sum = (L.map fun g ↦ ∑ u ∈ s, F u g).sum := by
  induction L with
  | nil => simp
  | cons g L ih => simp [sum_add_distrib, ih]

/-! ### The field program on exact coefficients -/

/-- The field program of `fieldProgram j p` on the exact node constants `κ`: the same groups,
vectors and families, every coefficient `c` replaced by its exact value `c'` with `c ≈ 2^48 c'`
(`one = 2^48 ↦ 1`, `nodeConst j n ↦ κ n`, `nodeConst j 6 · 2^12 ↦ 2^12 κ 6`, ...). -/
def fieldProgramEx (κ : ℕ → ℝ) (p : ℕ) : List (List (ℝ × ℕ) × ℕ) :=
  cond (Nat.beq p 0) ([([(κ 4 - 2 * κ 7, 0), (κ 5, 1), (2 ^ 12 * κ 6, 2), (κ 7, 3)], 0),
      ([(-κ 7, 0)], 9), ([(-1, 12)], 7)]) <|
  cond (Nat.beq p 1) ([([(1, 0)], 0)]) <|
  cond (Nat.beq p 2) ([([(κ 1, 1), (-κ 0, 0)], 0)]) <|
  cond (Nat.beq p 3) ([([(κ 4, 3), (κ 5, 4), (2 ^ 12 * κ 6, 5)], 1),
      ([(-κ 7, 3), (4 * κ 7, 0)], 10), ([(-1, 13)], 11)]) <|
  cond (Nat.beq p 4) ([([(1, 3)], 1)]) <|
  cond (Nat.beq p 5) ([([(κ 1, 4), (-κ 0, 3)], 1)]) <|
  cond (Nat.beq p 6) ([([(2, 0)], 10)]) <|
  cond (Nat.beq p 7) ([([(1, 3)], 2)]) <|
  cond (Nat.beq p 8) ([([(κ 4, 6), (κ 5, 7), (2 ^ 12 * κ 6, 8), (-1, 14)], 3)]) <|
  cond (Nat.beq p 9) ([([(κ 7, 6)], 4)]) <|
  cond (Nat.beq p 10) ([([(1, 6)], 3)]) <|
  cond (Nat.beq p 11) ([([(κ 1, 7), (-κ 0, 6)], 3)]) <|
  cond (Nat.beq p 12) ([([(1, 6)], 5)]) <|
  cond (Nat.beq p 13) ([([(1, 6)], 6)]) <|
  cond (Nat.beq p 14) ([([(κ 10, 10), (-κ 11, 11)], 7)]) <|
  [([(κ 12, 11)], 8)]

/-- The error bounds of the coefficients of `fieldProgram j p` against `2^48` times those of
`fieldProgramEx κ p`, from the errors `ε n` of the node constants, group by group. -/
def fieldProgramErr (ε : ℕ → ℝ) (p : ℕ) : List (List ℝ) :=
  cond (Nat.beq p 0) ([[ε 4 + 2 * ε 7, ε 5, 2 ^ 12 * ε 6, ε 7], [ε 7], [0]]) <|
  cond (Nat.beq p 1) ([[0]]) <|
  cond (Nat.beq p 2) ([[ε 1, ε 0]]) <|
  cond (Nat.beq p 3) ([[ε 4, ε 5, 2 ^ 12 * ε 6], [ε 7, 4 * ε 7], [0]]) <|
  cond (Nat.beq p 4) ([[0]]) <|
  cond (Nat.beq p 5) ([[ε 1, ε 0]]) <|
  cond (Nat.beq p 6) ([[0]]) <|
  cond (Nat.beq p 7) ([[0]]) <|
  cond (Nat.beq p 8) ([[ε 4, ε 5, 2 ^ 12 * ε 6, 0]]) <|
  cond (Nat.beq p 9) ([[ε 7]]) <|
  cond (Nat.beq p 10) ([[0]]) <|
  cond (Nat.beq p 11) ([[ε 1, ε 0]]) <|
  cond (Nat.beq p 12) ([[0]]) <|
  cond (Nat.beq p 13) ([[0]]) <|
  cond (Nat.beq p 14) ([[ε 10, ε 11]]) <|
  [[ε 12]]

/-- A real program with the error bounds of its coefficients. -/
def zipProg (X : List (List (ℝ × ℕ) × ℕ)) (E : List (List ℝ)) : List RGroup :=
  List.zipWith (fun g e ↦ (List.zipWith (fun t s ↦ ((t.1, s), t.2)) g.1 e, g.2)) X E

/-- The field program `p` on exact coefficients with their error bounds. -/
def fieldProgramR (κ ε : ℕ → ℝ) (p : ℕ) : List RGroup :=
  zipProg (fieldProgramEx κ p) (fieldProgramErr ε p)

/-- For the sixteen field series, removing the coefficient-error annotations from the real program
recovers the exact groups, vector indices and families without truncation. -/
theorem fieldProgramR_proj (κ ε : ℕ → ℝ) {p : ℕ} (hp : p < 16) :
    (fieldProgramR κ ε p).map (fun g ↦ (g.1.map fun t ↦ (t.1.1, t.2), g.2)) =
      fieldProgramEx κ p := by
  interval_cases p <;> rfl

/-- **The coefficients of the field program.** With the node constants within `ε` of `2^48 κ`,
every coefficient of `fieldProgram j p` is within its bound in `fieldProgramErr ε p` of `2^48`
times its value in `fieldProgramEx κ p`. -/
theorem fieldProgram_approx {j : ℕ} {κ ε : ℕ → ℝ}
    (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) {p : ℕ}
    (hp : p < 16) : ProgApprox (residualKernel.fieldProgram j p) (fieldProgramR κ ε p) := by
  have h : ∀ n < 13, (residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n ≤ ε n ∧
      -ε n ≤ (residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n := fun n hn ↦ by
    have := abs_le.mp (hκ n hn); exact ⟨this.2, this.1⟩
  obtain ⟨h0, h0'⟩ := h 0 (by norm_num)
  obtain ⟨h1, h1'⟩ := h 1 (by norm_num)
  obtain ⟨h4, h4'⟩ := h 4 (by norm_num)
  obtain ⟨h5, h5'⟩ := h 5 (by norm_num)
  obtain ⟨h6, h6'⟩ := h 6 (by norm_num)
  obtain ⟨h7, h7'⟩ := h 7 (by norm_num)
  obtain ⟨h10, h10'⟩ := h 10 (by norm_num)
  obtain ⟨h11, h11'⟩ := h 11 (by norm_num)
  obtain ⟨h12, h12'⟩ := h 12 (by norm_num)
  interval_cases p <;>
    simp only [ProgApprox, TermsApprox, ResidualKernel.fieldProgram, Nat.beq_refl, Nat.reducePow,
      Nat.cast_ofNat, Int.reduceNeg, Int.reduceMul, cond_eq_ite, Nat.beq_eq, OfNat.zero_ne_ofNat,
      ↓reduceIte, zero_ne_one, fieldProgramR, zipProg, fieldProgramEx, fieldProgramErr,
      List.zipWith_cons_cons, List.zipWith_nil_right, List.forall₂_cons, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, true_and, List.forall₂_nil_right_iff, and_true, Int.cast_neg, mul_neg,
      sub_neg_eq_add, mul_one, abs_nonpos_iff, OfNat.one_ne_ofNat, one_ne_zero,
      OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero,
      Nat.succ_ne_self, ge_iff_le] <;>
    (try and_intros) <;>
    first
    | (rw [abs_le]; constructor <;> linarith)
    | linarith

/-! ### The field series -/

/-- The family selected by each of the sixteen field-series programs has exactly the compact length
prescribed by the residual-row layout. -/
theorem seriesFam_famLen (j : ℕ) {p : ℕ} (hp : p < 16) :
    residualKernel.famLen (residualKernel.seriesFam j p) = ResidualRows.fLen p := by
  interval_cases p <;> rfl

/-- **The field series as integers.** Slot `u + 1` of the field series `p` is the sum over its
groups of the rounded scalars times the stored rows. -/
theorem signedSlot_fieldSeriesOf_eq {st : ℕ → ℕ} {a j p : ℕ}
    (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16) {u : ℕ}
    (hu : u < ResidualRows.fLen p) :
    signedSlot 160 (u + 1) (residualKernel.fieldSeriesOf st a j p) =
      ((residualKernel.fieldProgram j p).map fun g ↦ ∑ l ∈ range 150,
        roundShift 99 ((g.1.map fun c ↦ c.1 * residualKernel.stageVal st a c.2 l).sum) *
          resRowInt (famIdx g.2) l (2 * u + resPar (famIdx g.2))).sum := by
  have hfl := seriesFam_famLen j hp
  rw [show (160 : ℕ) = residualKernel.W from rfl,
    residualKernel.signedSlot_fieldSeriesOf residualKernel_paramSpec hS (by omega)]
  unfold ResidualKernel.groupSum
  refine congrArg List.sum (List.map_congr_left fun g hg ↦ ?_)
  obtain ⟨hg12, -, hgl⟩ := (fieldProgram_shape j hp).2 g hg
  refine sum_congr rfl fun l hl ↦ ?_
  rw [show residualKernel.W = 160 from rfl,
    residualKernel_famSlot hg12 (mem_range.mp hl) (by rw [hgl, hfl]; exact hu)]
  congr 1

/-- The exact field series `p` at the coefficient `u`: the program `fieldProgramEx κ p` on the
real first-stage data `H` and the exact family rows. -/
def seriesEx (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p u : ℕ) : ℝ :=
  ((fieldProgramEx κ p).map fun g ↦ ∑ l ∈ range 150,
    (g.1.map fun c ↦ c.1 * H c.2 l).sum *
      resFamExact (famIdx g.2) l (2 * u + resPar (famIdx g.2))).sum

/-- The error bound of the field series `p` at the coefficient `u` (scale `2^100`). -/
def seriesErr (H δ : ℕ → ℕ → ℝ) (κ ε : ℕ → ℝ) (p u : ℕ) : ℝ :=
  ((fieldProgramR κ ε p).map fun g ↦ ∑ l ∈ range 150,
    (scalErr 99 H δ g.1 l * |(resRowInt (famIdx g.2) l (2 * u + resPar (famIdx g.2)) : ℝ)| +
      2 ^ 47 * |scalEx H g.1 l| * nzInd (famIdx g.2) l (2 * u + resPar (famIdx g.2)))).sum

/-- The `ℓ¹` error bound of the field series `p` over its coefficients (scale `2^100`), from the
per-row numbers `famL1` and `famNnz`. -/
def seriesErrL1 (H δ : ℕ → ℕ → ℝ) (κ ε : ℕ → ℝ) (p : ℕ) : ℝ :=
  ((fieldProgramR κ ε p).map fun g ↦ ∑ l ∈ range 150,
    (scalErr 99 H δ g.1 l * (2 ^ 52 * famL1 (famIdx g.2) l + famNnz (famIdx g.2) l / 2) +
      2 ^ 47 * |scalEx H g.1 l| * famNnz (famIdx g.2) l)).sum

/-- For the sixteen field series, adding coefficient-error annotations leaves the exact series value
unchanged; only the exact coefficient projections enter its scalar combinations. -/
theorem seriesEx_eq (H : ℕ → ℕ → ℝ) (κ ε : ℕ → ℝ) {p : ℕ} (hp : p < 16) (u : ℕ) :
    seriesEx H κ p u = ((fieldProgramR κ ε p).map fun g ↦ ∑ l ∈ range 150,
      scalEx H g.1 l * resFamExact (famIdx g.2) l (2 * u + resPar (famIdx g.2))).sum := by
  rw [seriesEx, ← fieldProgramR_proj κ ε hp, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun g _ ↦ ?_)
  simp only [Function.comp_apply, scalEx, List.map_map]
  rfl

/-- The groups of the exact field program: vectors below `15`, families of the length of the
series. -/
theorem fieldProgramR_shape {j : ℕ} {κ ε : ℕ → ℝ}
    (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) {p : ℕ}
    (hp : p < 16) {rg : RGroup} (hrg : rg ∈ fieldProgramR κ ε p) :
    (∀ r ∈ rg.1, r.2 < 15 ∧ 0 ≤ r.1.2) ∧ resFamLen (famIdx rg.2) = ResidualRows.fLen p := by
  obtain ⟨g, hg, hf, ht⟩ := (fieldProgram_approx hκ hp).mem hrg
  obtain ⟨hg12, hgv, hgl⟩ := (fieldProgram_shape j hp).2 g hg
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · obtain ⟨⟨c, hc, hcr⟩, he⟩ := ht.mem hr
    exact ⟨hcr ▸ hgv c hc, he⟩
  · rw [← hf, ← famLen_eq hg12, hgl, seriesFam_famLen j hp]

/-- **The field series against the exact series.** Slot `u + 1` of the field series `p` is within
`seriesErr` of `2^100 · seriesEx`. -/
theorem abs_fieldSeries_sub_le {st : ℕ → ℕ} {a j p : ℕ}
    (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16) {H δ : ℕ → ℕ → ℝ}
    (hH : ∀ v < 15, ∀ l < 150,
      |(residualKernel.stageVal st a v l : ℝ) - 2 ^ 99 * H v l| ≤ δ v l)
    {κ ε : ℕ → ℝ} (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n)
    {u : ℕ} (hu : u < ResidualRows.fLen p) :
    |(signedSlot 160 (u + 1) (residualKernel.fieldSeriesOf st a j p) : ℝ) -
        2 ^ 100 * seriesEx H κ p u| ≤ seriesErr H δ κ ε p u := by
  rw [signedSlot_fieldSeriesOf_eq hS hp hu, seriesEx_eq H κ ε hp]
  exact abs_progSum_sub_le (fieldProgram_approx hκ hp) (by norm_num) 150
    (fun v l ↦ residualKernel.stageVal st a v l) H δ
    (fun f l ↦ resRowInt (famIdx f) l (2 * u + resPar (famIdx f)))
    (fun f l ↦ resFamExact (famIdx f) l (2 * u + resPar (famIdx f)))
    (fun f l ↦ nzInd (famIdx f) l (2 * u + resPar (famIdx f)))
    (fun rg hrg l hl r hr ↦ hH _ ((fieldProgramR_shape hκ hp hrg).1 r hr).1 l hl)
    (fun rg _ l hl ↦ abs_resRowInt_sub_le_nz (famIdx_lt _) hl _)

/-- The per-coefficient bounds of a field series add up to `seriesErrL1`. -/
theorem sum_seriesErr_le {j : ℕ} {H δ : ℕ → ℕ → ℝ} (hδ : ∀ v < 15, ∀ l < 150, 0 ≤ δ v l)
    {κ ε : ℕ → ℝ} (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n)
    {p : ℕ} (hp : p < 16) :
    ∑ u ∈ range (ResidualRows.fLen p), seriesErr H δ κ ε p u ≤ seriesErrL1 H δ κ ε p := by
  unfold seriesErr seriesErrL1
  have hc := sum_list_map_comm (fieldProgramR κ ε p) (range (ResidualRows.fLen p))
    (fun u g ↦ ∑ l ∈ range 150,
      (scalErr 99 H δ g.1 l * |(resRowInt (famIdx g.2) l (2 * u + resPar (famIdx g.2)) : ℝ)| +
        2 ^ 47 * |scalEx H g.1 l| * nzInd (famIdx g.2) l (2 * u + resPar (famIdx g.2))))
  beta_reduce at hc
  rw [hc]
  refine List.sum_le_sum fun rg hrg ↦ ?_
  obtain ⟨hr, hlen⟩ := fieldProgramR_shape hκ hp hrg
  rw [← hlen, sum_comm]
  refine sum_le_sum fun l hl ↦ ?_
  have hl' := mem_range.mp hl
  have hA : 0 ≤ scalErr 99 H δ rg.1 l :=
    scalErr_nonneg (fun r hr' ↦ (hr r hr').2) (fun r hr' ↦ hδ _ (hr r hr').1 l hl')
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_nzInd]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_abs_resRowInt_le (famIdx_lt _) hl') hA)
    le_rfl

/-- **The field series in `ℓ¹`.** -/
theorem sum_abs_fieldSeries_sub_le {st : ℕ → ℕ} {a j p : ℕ}
    (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16) {H δ : ℕ → ℕ → ℝ}
    (hH : ∀ v < 15, ∀ l < 150,
      |(residualKernel.stageVal st a v l : ℝ) - 2 ^ 99 * H v l| ≤ δ v l)
    {κ ε : ℕ → ℝ} (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) :
    ∑ u ∈ range (ResidualRows.fLen p),
        |(signedSlot 160 (u + 1) (residualKernel.fieldSeriesOf st a j p) : ℝ) -
          2 ^ 100 * seriesEx H κ p u| ≤ seriesErrL1 H δ κ ε p :=
  (sum_le_sum fun _ hu ↦ abs_fieldSeries_sub_le hS hp hH hκ (mem_range.mp hu)).trans
    (sum_seriesErr_le (fun v hv l hl ↦ (abs_nonneg _).trans (hH v hv l hl)) hκ hp)

end NavierStokes.Nonuniqueness.Determinant
