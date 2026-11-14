/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualStageMagnitudes
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeConstMax
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeRowErrors

/-!
# Node-independent bounds of the row error budget of the residual kernel

The `ℓ¹` error of a decoded residual row is `rowL1` of four families of numbers: the `ℓ¹` errors
`seriesErrL1` and sizes of the field series, and the `ℓ¹` errors `comboErrL1` and sizes of the
profile combinations. At the nodes `j ≤ 1806`, with the real first-stage values, the node constants
and their errors, each of them is at most a natural number over a power of two computed from checked
magnitudes and the dyadic bounds `resKN` of the node constants. The coefficients of the programs are
bounded term by term by the programs `fieldProgB` and `profProgB` (`fieldProgramR_dom`,
`profProgramR_dom`), and the sums over the angular index keep the pairing of every first-stage size
with its family row. For the profile this gives `resCL1Nat g / 2^260` (**`comboErrL1_le_nat`**) and
`resCANat g / 2^205` (**`sum_abs_comboEx_le_nat`**); the numerators of the field series of a family
of fields are `Shifted.resSL1Nat a p / 2^132` and `Shifted.resXANat a p / 2^122`
(`Shifted.seriesErrL1_le_nat`, `Shifted.sum_abs_seriesEx_le_nat`). `rowL1` is monotone
(`rowL1_mono`) and is a natural number over `2^552` on these dyadic inputs (`rowL1_nat`).
-/

@[expose] public section

set_option exponentiation.threshold 2000

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset ResidualRows ResidualKernel

/-! ### Dyadic bounds of the node constants -/

/-- Upper bounds at `2^20` of the bounds `resNodeConstMax` of the node constants. -/
def resKN (n : ℕ) : ℕ :=
  match n with
  | 0 => 1048576
  | 1 => 1048576
  | 2 => 23832
  | 3 => 47663
  | 4 => 262144
  | 5 => 528621
  | 6 => 1084
  | 7 => 3912662
  | 8 => 23832
  | 9 => 23832
  | _ => 47663

/-- The error bounds `ncErr` of the node constants at `2^20`. -/
def resEN (n : ℕ) : ℕ :=
  match n with
  | 0 => 524352
  | 1 => 524352
  | 2 => 524296
  | 3 => 524292
  | 4 => 524416
  | 5 => 524416
  | 6 => 524289
  | 7 => 1048576
  | 8 => 1081344
  | 9 => 1081344
  | 10 => 524292
  | 11 => 524296
  | _ => 524288

/-- The bounds `resNodeConstMax n` of the node constants are at most `resKN n / 2^20`. -/
theorem resNodeConstMax_le_resKN {n : ℕ} (hn : n < 13) :
    resNodeConstMax n ≤ (resKN n : ℝ) / 2 ^ 20 := by
  interval_cases n <;> norm_num [resNodeConstMax, resKN]

/-- The error bounds `ncErr n` of the node constants are `resEN n / 2^20`. -/
theorem ncErr_eq_resEN {n : ℕ} (hn : n < 13) : ncErr n = (resEN n : ℝ) / 2 ^ 20 := by
  interval_cases n <;> norm_num [ncErr, resEN]

/-! ### Dominating programs -/

/-- A group of bound terms `((C, E), v)`, the bounds `C / 2^20` of the absolute coefficient and
`E / 2^20` of its error on the vector `v`, with its family. -/
abbrev BGroup := List ((ℕ × ℕ) × ℕ) × ℕ

/-- The bound program of the field series `p`: the groups of `fieldProgramEx` with the absolute
coefficients bounded by `resKN` and the errors by `resEN`. -/
def fieldProgB (p : ℕ) : List BGroup :=
  cond (Nat.beq p 0) [([((resKN 4 + 2 * resKN 7, resEN 4 + 2 * resEN 7), 0),
      ((resKN 5, resEN 5), 1), ((2 ^ 12 * resKN 6, 2 ^ 12 * resEN 6), 2), ((resKN 7, resEN 7), 3)],
      0), ([((resKN 7, resEN 7), 0)], 9), ([((2 ^ 20, 0), 12)], 7)] <|
  cond (Nat.beq p 1) [([((2 ^ 20, 0), 0)], 0)] <|
  cond (Nat.beq p 2) [([((resKN 1, resEN 1), 1), ((resKN 0, resEN 0), 0)], 0)] <|
  cond (Nat.beq p 3) [([((resKN 4, resEN 4), 3), ((resKN 5, resEN 5), 4),
      ((2 ^ 12 * resKN 6, 2 ^ 12 * resEN 6), 5)], 1),
      ([((resKN 7, resEN 7), 3), ((4 * resKN 7, 4 * resEN 7), 0)], 10),
      ([((2 ^ 20, 0), 13)], 11)] <|
  cond (Nat.beq p 4) [([((2 ^ 20, 0), 3)], 1)] <|
  cond (Nat.beq p 5) [([((resKN 1, resEN 1), 4), ((resKN 0, resEN 0), 3)], 1)] <|
  cond (Nat.beq p 6) [([((2 ^ 21, 0), 0)], 10)] <|
  cond (Nat.beq p 7) [([((2 ^ 20, 0), 3)], 2)] <|
  cond (Nat.beq p 8) [([((resKN 4, resEN 4), 6), ((resKN 5, resEN 5), 7),
      ((2 ^ 12 * resKN 6, 2 ^ 12 * resEN 6), 8), ((2 ^ 20, 0), 14)], 3)] <|
  cond (Nat.beq p 9) [([((resKN 7, resEN 7), 6)], 4)] <|
  cond (Nat.beq p 10) [([((2 ^ 20, 0), 6)], 3)] <|
  cond (Nat.beq p 11) [([((resKN 1, resEN 1), 7), ((resKN 0, resEN 0), 6)], 3)] <|
  cond (Nat.beq p 12) [([((2 ^ 20, 0), 6)], 5)] <|
  cond (Nat.beq p 13) [([((2 ^ 20, 0), 6)], 6)] <|
  cond (Nat.beq p 14) [([((resKN 10, resEN 10), 10), ((resKN 11, resEN 11), 11)], 7)] <|
  [([((resKN 12, resEN 12), 11)], 8)]

/-- The bound program of the profile series `p`. -/
def profProgB (p : ℕ) : BGroup :=
  cond (Nat.beq p 0) ([((resKN 2, resEN 2), 0)], 0) <|
  cond (Nat.beq p 1) ([((resKN 3, resEN 3), 2)], 2) <|
  cond (Nat.beq p 2) ([((resKN 3, resEN 3), 0)], 1) <|
  cond (Nat.beq p 3) ([((resKN 3, resEN 3), 4)], 4) <|
  cond (Nat.beq p 4) ([((resKN 8, resEN 8), 1), ((resKN 9, resEN 9), 0)], 0) <|
  cond (Nat.beq p 5) ([((resKN 8, resEN 8), 3), ((resKN 9, resEN 9), 2)], 2) <|
  cond (Nat.beq p 6) ([((resKN 3, resEN 3), 2)], 3) <|
  cond (Nat.beq p 7) ([((resKN 3, resEN 3), 0)], 0) <|
  cond (Nat.beq p 8) ([((resKN 3, resEN 3), 4)], 6) <|
  cond (Nat.beq p 9) ([((resKN 8, resEN 8), 5), ((resKN 9, resEN 9), 4)], 4) <|
  ([((resKN 3, resEN 3), 4)], 5)

/-- The bound programs of the field series read the vectors `v < 15`. -/
theorem fieldProgB_vec {p : ℕ} (hp : p < 16) : ∀ g ∈ fieldProgB p, ∀ t ∈ g.1, t.2 < 15 := by
  interval_cases p <;> decide

/-- The bound programs of the profile series read the vectors `v < 6` and the families
`f < 7`. -/
theorem profProgB_vec {p : ℕ} (hp : p < 11) :
    (∀ t ∈ (profProgB p).1, t.2 < 6) ∧ (profProgB p).2 < 7 := by
  interval_cases p <;> decide

/-- Real terms dominated by bound terms. -/
def TermsDom (rs : List ((ℝ × ℝ) × ℕ)) (bs : List ((ℕ × ℕ) × ℕ)) : Prop :=
  List.Forall₂ (fun r b ↦ r.2 = b.2 ∧ |r.1.1| ≤ (b.1.1 : ℝ) / 2 ^ 20 ∧
    r.1.2 ≤ (b.1.2 : ℝ) / 2 ^ 20) rs bs

/-- Real groups dominated by bound groups, with the same families. -/
def ProgDom (rprog : List RGroup) (bprog : List BGroup) : Prop :=
  List.Forall₂ (fun g b ↦ g.2 = b.2 ∧ TermsDom g.1 b.1) rprog bprog

/-- The absolute bound of a node constant as two linear bounds. -/
private theorem kb {κ : ℕ → ℝ} (hK : ∀ n < 13, |κ n| ≤ (resKN n : ℝ) / 2 ^ 20) {n : ℕ}
    (hn : n < 13) : -((resKN n : ℝ) / 2 ^ 20) ≤ κ n ∧ κ n ≤ (resKN n : ℝ) / 2 ^ 20 :=
  abs_le.mp (hK n hn)

section Dom

variable {κ ε : ℕ → ℝ} (hK : ∀ n < 13, |κ n| ≤ (resKN n : ℝ) / 2 ^ 20)
  (hE : ∀ n < 13, ε n ≤ (resEN n : ℝ) / 2 ^ 20)
include hK hE

/-- **The field programs are dominated by their bound programs.** -/
theorem fieldProgramR_dom {p : ℕ} (hp : p < 16) :
    ProgDom (fieldProgramR κ ε p) (fieldProgB p) := by
  interval_cases p <;>
    simp only [ProgDom, TermsDom, fieldProgramR, zipProg, fieldProgramEx, fieldProgramErr,
      fieldProgB, Nat.beq_refl, cond_eq_ite, Nat.beq_eq, ↓reduceIte, OfNat.zero_ne_ofNat,
      zero_ne_one, Nat.reduceEqDiff, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.forall₂_cons, List.forall₂_nil_right_iff, and_true, true_and] <;>
    push_cast <;> (try and_intros) <;>
    first
    | exact hK _ (by norm_num)
    | exact hE _ (by norm_num)
    | (rw [abs_neg]; exact hK _ (by norm_num))
    | (norm_num; done)
    | linarith [hE 4 (by norm_num), hE 6 (by norm_num), hE 7 (by norm_num)]
    | (rw [abs_le]; constructor <;> linarith [kb hK (n := 4) (by norm_num),
        kb hK (n := 6) (by norm_num), kb hK (n := 7) (by norm_num)])

/-- **The profile programs are dominated by their bound programs.** -/
theorem profProgramR_dom {p : ℕ} (hp : p < 11) :
    (profProgramR κ ε p).2 = (profProgB p).2 ∧ TermsDom (profProgramR κ ε p).1 (profProgB p).1 := by
  interval_cases p <;>
    simp only [TermsDom, profProgramR, profProgramEx, profProgramErr, profProgB, Nat.beq_refl,
      cond_eq_ite, Nat.beq_eq, Bool.or_eq_true, ↓reduceIte, OfNat.zero_ne_ofNat, zero_ne_one,
      Nat.reduceEqDiff, or_self, or_false, or_true, List.zipWith_cons_cons,
      List.zipWith_nil_right, List.forall₂_cons, List.forall₂_nil_right_iff, and_true,
      true_and] <;>
    (try and_intros) <;>
    first
    | exact hK _ (by norm_num)
    | exact hE _ (by norm_num)
    | (rw [abs_neg]; exact hK _ (by norm_num))

end Dom

/-! ### Bounds of rounded scalars from dominating terms -/

/-- The bound of `scalErr` from bound terms and bounds `HB` of the data and `DB` of its errors. -/
noncomputable def scalErrB (s : ℕ) (HB DB : ℕ → ℕ → ℝ) (bs : List ((ℕ × ℕ) × ℕ)) (l : ℕ) : ℝ :=
  1 / 2 + (bs.map fun b ↦ (2 ^ 48 * ((b.1.1 : ℝ) / 2 ^ 20) + (b.1.2 : ℝ) / 2 ^ 20) * DB b.2 l +
    (b.1.2 : ℝ) / 2 ^ 20 * 2 ^ s * HB b.2 l).sum / 2 ^ s

/-- The bound of `|scalEx|` from bound terms. -/
noncomputable def scalExB (HB : ℕ → ℕ → ℝ) (bs : List ((ℕ × ℕ) × ℕ)) (l : ℕ) : ℝ :=
  (bs.map fun b ↦ (b.1.1 : ℝ) / 2 ^ 20 * HB b.2 l).sum

/-- Dominated terms give `scalErr ≤ scalErrB` for data bounded by `HB` with errors between
`0` and `DB`. -/
theorem scalErr_le_scalErrB {rs : List ((ℝ × ℝ) × ℕ)} {bs : List ((ℕ × ℕ) × ℕ)}
    (h : TermsDom rs bs) (s : ℕ) {H δ HB DB : ℕ → ℕ → ℝ} {l : ℕ}
    (hb : ∀ b ∈ bs, |H b.2 l| ≤ HB b.2 l ∧ 0 ≤ δ b.2 l ∧ δ b.2 l ≤ DB b.2 l) :
    scalErr s H δ rs l ≤ scalErrB s HB DB bs l := by
  unfold scalErr scalErrB
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  induction h with
  | nil => simp
  | @cons r b rs bs hrb _ ih =>
    obtain ⟨hv, hc, he⟩ := hrb
    obtain ⟨hH, hδ, hD⟩ := hb b List.mem_cons_self
    have ih' := ih fun b' hb' ↦ hb b' (List.mem_cons_of_mem _ hb')
    simp only [List.map_cons, List.sum_cons]
    rw [hv]
    refine add_le_add (add_le_add ?_ ?_) ih'
    · exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) he) hD hδ
        (by positivity)
    · calc r.1.2 * 2 ^ s * |H b.2 l| ≤ (b.1.2 : ℝ) / 2 ^ 20 * 2 ^ s * |H b.2 l| := by
            gcongr
        _ ≤ _ := by gcongr

/-- Dominated terms give `|scalEx| ≤ scalExB` for data bounded by `HB`. -/
theorem abs_scalEx_le_scalExB {rs : List ((ℝ × ℝ) × ℕ)} {bs : List ((ℕ × ℕ) × ℕ)}
    (h : TermsDom rs bs) {H HB : ℕ → ℕ → ℝ} {l : ℕ} (hb : ∀ b ∈ bs, |H b.2 l| ≤ HB b.2 l) :
    |scalEx H rs l| ≤ scalExB HB bs l := by
  unfold scalEx scalExB
  induction h with
  | nil => simp
  | @cons r b rs bs hrb _ ih =>
    obtain ⟨hv, hc, -⟩ := hrb
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans
      (add_le_add ?_ (ih fun b' hb' ↦ hb b' (List.mem_cons_of_mem _ hb')))
    rw [abs_mul, hv]
    exact mul_le_mul hc (hb b List.mem_cons_self) (abs_nonneg _) (by positivity)

/-- `scalErrB` is nonnegative for nonnegative bounds. -/
theorem scalErrB_nonneg {s : ℕ} {HB DB : ℕ → ℕ → ℝ} {bs : List ((ℕ × ℕ) × ℕ)} {l : ℕ}
    (hb : ∀ b ∈ bs, 0 ≤ HB b.2 l ∧ 0 ≤ DB b.2 l) : 0 ≤ scalErrB s HB DB bs l := by
  unfold scalErrB
  have : 0 ≤ (bs.map fun b ↦ (2 ^ 48 * ((b.1.1 : ℝ) / 2 ^ 20) + (b.1.2 : ℝ) / 2 ^ 20) *
      DB b.2 l + (b.1.2 : ℝ) / 2 ^ 20 * 2 ^ s * HB b.2 l).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hx
      have := hb b hb'
      have h1 := this.1
      have h2 := this.2
      positivity
  positivity

/-- `scalExB` is nonnegative for nonnegative bounds. -/
theorem scalExB_nonneg {HB : ℕ → ℕ → ℝ} {bs : List ((ℕ × ℕ) × ℕ)} {l : ℕ}
    (hb : ∀ b ∈ bs, 0 ≤ HB b.2 l) : 0 ≤ scalExB HB bs l :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hx
    have := hb b hb'
    positivity

/-! ### The `ℓ¹` bounds of a group -/

/-- The bound of the `ℓ¹` error of a group of a series on the family `fam g.2`. -/
noncomputable def groupL1B (s : ℕ) (fam : ℕ → ℕ) (HB DB : ℕ → ℕ → ℝ) (g : BGroup) : ℝ :=
  ∑ l ∈ range 150, (scalErrB s HB DB g.1 l *
      (((famL1Num (fam g.2) l + famNnzNum (fam g.2) l : ℕ) : ℝ) / 2) +
    2 ^ 47 * scalExB HB g.1 l * famNnzNum (fam g.2) l)

/-- The bound of the `ℓ¹` size of a group of a series on the family `fam g.2`. -/
noncomputable def groupXB (fam : ℕ → ℕ) (HB : ℕ → ℕ → ℝ) (g : BGroup) : ℝ :=
  ∑ l ∈ range 150, scalExB HB g.1 l * ((famL1Num (fam g.2) l : ℝ) / 2 ^ 53)

/-- The `ℓ¹` error of a group of a series on its family is at most `groupL1B` of a
dominating bound group. -/
theorem groupL1_le {s : ℕ} {fam : ℕ → ℕ} {H δ HB DB : ℕ → ℕ → ℝ} {rg : RGroup} {b : BGroup}
    (hfam : rg.2 = b.2) (hd : TermsDom rg.1 b.1) (hF : fam b.2 < 18)
    (hb : ∀ l < 150, ∀ t ∈ b.1, |H t.2 l| ≤ HB t.2 l ∧ 0 ≤ δ t.2 l ∧ δ t.2 l ≤ DB t.2 l) :
    ∑ l ∈ range 150, (scalErr s H δ rg.1 l *
        (2 ^ 52 * famL1 (fam rg.2) l + famNnz (fam rg.2) l / 2) +
      2 ^ 47 * |scalEx H rg.1 l| * famNnz (fam rg.2) l) ≤ groupL1B s fam HB DB b := by
  unfold groupL1B
  rw [hfam]
  refine sum_le_sum fun l hl ↦ ?_
  have hl' := mem_range.mp hl
  have h1 := scalErr_le_scalErrB hd s (hb l hl')
  have h2 := abs_scalEx_le_scalExB hd (fun t ht ↦ (hb l hl' t ht).1)
  have hf := famL1_le_num _ hF l hl'
  have hn := famNnz_eq _ hF l hl'
  have hL0 : 0 ≤ famL1 (fam b.2) l := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB0 : 0 ≤ scalErrB s HB DB b.1 l := scalErrB_nonneg fun t ht ↦
    ⟨(abs_nonneg _).trans (hb l hl' t ht).1, (hb l hl' t ht).2.1.trans (hb l hl' t ht).2.2⟩
  have hfac : 2 ^ 52 * famL1 (fam b.2) l + (famNnz (fam b.2) l : ℝ) / 2 ≤
      (((famL1Num (fam b.2) l + famNnzNum (fam b.2) l : ℕ) : ℝ) / 2) := by
    rw [hn]
    push_cast
    have : (2 : ℝ) ^ 52 * famL1 (fam b.2) l ≤ (famL1Num (fam b.2) l : ℝ) / 2 := by
      calc _ ≤ (2 : ℝ) ^ 52 * ((famL1Num (fam b.2) l : ℝ) / 2 ^ 53) := by gcongr
        _ = _ := by ring
    linarith
  refine add_le_add (mul_le_mul h1 hfac (by positivity) hB0) ?_
  rw [hn]
  gcongr

/-- The `ℓ¹` size of a group of a series on its family is at most `groupXB` of a
dominating bound group. -/
theorem groupX_le {fam : ℕ → ℕ} {H HB : ℕ → ℕ → ℝ} {rg : RGroup} {b : BGroup}
    (hfam : rg.2 = b.2) (hd : TermsDom rg.1 b.1) (hF : fam b.2 < 18)
    (hb : ∀ l < 150, ∀ t ∈ b.1, |H t.2 l| ≤ HB t.2 l) :
    ∑ l ∈ range 150, |scalEx H rg.1 l| * famL1 (fam rg.2) l ≤ groupXB fam HB b := by
  unfold groupXB
  rw [hfam]
  refine sum_le_sum fun l hl ↦ ?_
  have hl' := mem_range.mp hl
  have hL0 : 0 ≤ famL1 (fam b.2) l := sum_nonneg fun _ _ ↦ abs_nonneg _
  exact mul_le_mul (abs_scalEx_le_scalExB hd (hb l hl')) (famL1_le_num _ hF l hl') hL0
    (scalExB_nonneg fun t ht ↦ (abs_nonneg _).trans (hb l hl' t ht))

/-- Sums over two lists related by `List.Forall₂` compare term by term. -/
theorem forall₂_sum_le {α β : Type*} {R : α → β → Prop} {f : α → ℝ} {g : β → ℝ} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → (∀ x y, R x y → y ∈ ys → f x ≤ g y) →
      (xs.map f).sum ≤ (ys.map g).sum
  | _, _, .nil, _ => by simp
  | _, _, .cons hxy hrest, H => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (H _ _ hxy List.mem_cons_self)
      (forall₂_sum_le hrest fun x y hr hy ↦ H x y hr (List.mem_cons_of_mem _ hy))

/-! ### The four quantities from the bound programs -/

/-- The `ℓ¹` error of the field series `p` is at most the sum of `groupL1B` over its bound
program. -/
theorem seriesErrL1_le_B {H δ HB DB : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ} {p : ℕ}
    (hdom : ProgDom (fieldProgramR κ ε p) (fieldProgB p))
    (hb : ∀ g ∈ fieldProgB p, ∀ l < 150, ∀ t ∈ g.1,
      |H t.2 l| ≤ HB t.2 l ∧ 0 ≤ δ t.2 l ∧ δ t.2 l ≤ DB t.2 l) :
    seriesErrL1 H δ κ ε p ≤ ((fieldProgB p).map (groupL1B 99 famIdx HB DB)).sum := by
  unfold seriesErrL1
  exact forall₂_sum_le hdom fun rg b hr hmem ↦ groupL1_le hr.1 hr.2 (famIdx_lt _) (hb b hmem)

/-- The `ℓ¹` size of the field series `p` is at most the sum of `groupXB` over its bound
program. -/
theorem sum_abs_seriesEx_le_B {j : ℕ} {H HB : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ}
    (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) {p : ℕ}
    (hp : p < 16) (hdom : ProgDom (fieldProgramR κ ε p) (fieldProgB p))
    (hb : ∀ g ∈ fieldProgB p, ∀ l < 150, ∀ t ∈ g.1, |H t.2 l| ≤ HB t.2 l) :
    ∑ u ∈ range (fLen p), |seriesEx H κ p u| ≤ ((fieldProgB p).map (groupXB famIdx HB)).sum := by
  calc ∑ u ∈ range (fLen p), |seriesEx H κ p u|
      ≤ ∑ u ∈ range (fLen p), ((fieldProgramR κ ε p).map fun g ↦ ∑ l ∈ range 150,
          |scalEx H g.1 l| * |resFamExact (famIdx g.2) l (2 * u + resPar (famIdx g.2))|).sum := by
        refine sum_le_sum fun u _ ↦ ?_
        rw [seriesEx_eq H κ ε hp u]
        refine abs_list_sum_le _ _ _ fun g _ ↦ ?_
        exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ ↦ abs_mul _ _))
    _ = ((fieldProgramR κ ε p).map fun g ↦
          ∑ l ∈ range 150, |scalEx H g.1 l| * famL1 (famIdx g.2) l).sum := by
        rw [sum_list_map_comm (fieldProgramR κ ε p) (range (fLen p)) (fun u g ↦ ∑ l ∈ range 150,
          |scalEx H g.1 l| * |resFamExact (famIdx g.2) l (2 * u + resPar (famIdx g.2))|)]
        refine congrArg List.sum (List.map_congr_left fun g hg ↦ ?_)
        rw [sum_comm]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [← mul_sum, famL1, (fieldProgramR_shape hκ hp hg).2]
    _ ≤ _ := forall₂_sum_le hdom fun rg b hr hmem ↦ groupX_le hr.1 hr.2 (famIdx_lt _) (hb b hmem)

/-- The `ℓ¹` error of the profile series `p` is at most `groupL1B` of its bound program. -/
theorem profSeriesErrL1_le_B {HA δA HB DB : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ} {p : ℕ}
    (hdom : (profProgramR κ ε p).2 = (profProgB p).2 ∧
      TermsDom (profProgramR κ ε p).1 (profProgB p).1) (hF : 11 + (profProgB p).2 < 18)
    (hb : ∀ l < 150, ∀ t ∈ (profProgB p).1,
      |HA t.2 l| ≤ HB t.2 l ∧ 0 ≤ δA t.2 l ∧ δA t.2 l ≤ DB t.2 l) :
    profSeriesErrL1 HA δA κ ε p ≤ groupL1B 194 (fun f ↦ 11 + f) HB DB (profProgB p) := by
  unfold profSeriesErrL1
  exact groupL1_le (fam := fun f ↦ 11 + f) hdom.1 hdom.2 hF hb

/-- The `ℓ¹` size of the profile series `p` is at most `groupXB` of its bound program. -/
theorem sum_abs_profSeriesEx_le_B {HA HB : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ} {p : ℕ} (hp : p < 11)
    (hdom : (profProgramR κ ε p).2 = (profProgB p).2 ∧
      TermsDom (profProgramR κ ε p).1 (profProgB p).1) (hF : 11 + (profProgB p).2 < 18)
    (hb : ∀ l < 150, ∀ t ∈ (profProgB p).1, |HA t.2 l| ≤ HB t.2 l) :
    ∑ u ∈ range (pLen p), |profSeriesEx HA κ p u| ≤
      groupXB (fun f ↦ 11 + f) HB (profProgB p) := by
  set f := (profProgramR κ ε p).2
  have hlen : resFamLen (11 + f) = pLen p := (profProgramEx_fam κ hp).2
  calc ∑ u ∈ range (pLen p), |profSeriesEx HA κ p u|
      ≤ ∑ u ∈ range (pLen p), ∑ l ∈ range 150, |scalEx HA (profProgramR κ ε p).1 l| *
          |resFamExact (11 + f) l (2 * u + resPar (11 + f))| := by
        refine sum_le_sum fun u _ ↦ ?_
        rw [profSeriesEx_eq HA κ ε hp u]
        exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ ↦ abs_mul _ _))
    _ = ∑ l ∈ range 150, |scalEx HA (profProgramR κ ε p).1 l| * famL1 (11 + f) l := by
        rw [sum_comm]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [← mul_sum, famL1, hlen]
    _ ≤ _ := groupX_le (fam := fun f ↦ 11 + f) hdom.1 hdom.2 hF hb

/-- The `ℓ¹` error of the profile combination `g` from bounds `PB` of the `ℓ¹` errors of
the profile series. -/
theorem comboErrL1_le_B {HA δA : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ} {PB : ℕ → ℝ}
    (hP : ∀ p < 11, profSeriesErrL1 HA δA κ ε p ≤ PB p) {g : ℕ} (hg : g < 14) :
    comboErrL1 HA δA κ ε g ≤
      gLen g / 2 + ((comboTerms g).map fun x ↦ |(x.1 : ℝ)| * PB x.2.1).sum / 2 ^ 45 := by
  unfold comboErrL1
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (List.sum_le_sum fun x hx ↦ ?_)
    (by positivity))
  exact mul_le_mul_of_nonneg_left (hP _ (comboTerms_shape g hg x hx).1) (abs_nonneg _)

/-- The `ℓ¹` size of the profile combination `g` from bounds `PX` of the `ℓ¹` sizes of
the profile series. -/
theorem sum_abs_comboEx_le_B {HA : ℕ → ℕ → ℝ} {κ : ℕ → ℝ} {PX : ℕ → ℝ}
    (hP : ∀ p < 11, ∑ u ∈ range (pLen p), |profSeriesEx HA κ p u| ≤ PX p) {g : ℕ}
    (hg : g < 14) :
    ∑ t ∈ range (gLen g), |comboEx HA κ g t| ≤
      ((comboTerms g).map fun x ↦ |(x.1 : ℝ)| * PX x.2.1).sum := by
  calc ∑ t ∈ range (gLen g), |comboEx HA κ g t|
      ≤ ∑ t ∈ range (gLen g), ((comboTerms g).map fun x ↦
          |(x.1 : ℝ)| * |pShiftEx HA κ x.2.1 x.2.2 t|).sum := by
        refine sum_le_sum fun t _ ↦ ?_
        unfold comboEx
        exact abs_list_sum_le _ _ _ fun x _ ↦ (abs_mul _ _).le
    _ = ((comboTerms g).map fun x ↦
          |(x.1 : ℝ)| * ∑ t ∈ range (gLen g), |pShiftEx HA κ x.2.1 x.2.2 t|).sum := by
        rw [sum_list_map_comm (comboTerms g) (range (gLen g)) (fun t x ↦
          |(x.1 : ℝ)| * |pShiftEx HA κ x.2.1 x.2.2 t|)]
        exact congrArg List.sum (List.map_congr_left fun x _ ↦ (mul_sum _ _ _).symm)
    _ ≤ _ := by
        refine List.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hp := (comboTerms_shape g hg x hx).1
        refine le_trans (le_of_eq (sum_congr rfl fun t _ ↦ ?_))
          ((sum_range_shift_le (gLen g) x.2.2 (pLen x.2.1)
            (fun u ↦ |profSeriesEx HA κ x.2.1 u|) fun _ ↦ abs_nonneg _).trans (hP _ hp))
        unfold pShiftEx
        split_ifs <;> simp

/-! ### Natural numbers of the bounds -/

/-- `∑ (2^48 C + E) D_v + 2^62 E H_v` over bound terms. -/
def resScalErrNat (H D : ℕ → ℕ) (bs : List ((ℕ × ℕ) × ℕ)) : ℕ :=
  (bs.map fun b ↦ (2 ^ 48 * b.1.1 + b.1.2) * D b.2 + 2 ^ 62 * b.1.2 * H b.2).sum

/-- `∑ C H_v` over bound terms. -/
def resScalExNat (H : ℕ → ℕ) (bs : List ((ℕ × ℕ) × ℕ)) : ℕ := (bs.map fun b ↦ b.1.1 * H b.2).sum

/-- The terms of `scalErrB` at data numerators `H` and error numerators `D` sum to
`resScalErrNat H D` times the common scale `c`. -/
theorem scalErr_inner (s : ℕ) (H D : ℕ → ℕ) (HR DR : ℕ → ℝ) (c : ℝ)
    (hH : ∀ v, HR v = (H v : ℝ) * (2 ^ 82 * c / 2 ^ s)) (hD : ∀ v, DR v = (D v : ℝ) * (2 ^ 20 * c))
    (bs : List ((ℕ × ℕ) × ℕ)) :
    (bs.map fun b ↦ (2 ^ 48 * ((b.1.1 : ℝ) / 2 ^ 20) + (b.1.2 : ℝ) / 2 ^ 20) * DR b.2 +
      (b.1.2 : ℝ) / 2 ^ 20 * 2 ^ s * HR b.2).sum = (resScalErrNat H D bs : ℝ) * c := by
  induction bs with
  | nil => simp [resScalErrNat]
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, ih, show resScalErrNat H D (b :: bs) =
      ((2 ^ 48 * b.1.1 + b.1.2) * D b.2 + 2 ^ 62 * b.1.2 * H b.2) + resScalErrNat H D bs from rfl,
      hH, hD]
    push_cast
    field_simp
    ring

/-- The terms of `scalExB` at data numerators `H` sum to `resScalExNat H` times the common
scale `c`. -/
theorem scalEx_inner (H : ℕ → ℕ) (HR : ℕ → ℝ) (c : ℝ)
    (hH : ∀ v, HR v = (H v : ℝ) * (2 ^ 20 * c)) (bs : List ((ℕ × ℕ) × ℕ)) :
    (bs.map fun b ↦ (b.1.1 : ℝ) / 2 ^ 20 * HR b.2).sum = (resScalExNat H bs : ℝ) * c := by
  induction bs with
  | nil => simp [resScalExNat]
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, ih, show resScalExNat H (b :: bs) =
      b.1.1 * H b.2 + resScalExNat H bs from rfl, hH]
    push_cast
    ring

/-- `scalErrB` at field data over `2^49` and errors over `2^12` is a natural number over
`2^131`. -/
theorem scalErrB_field (HN DN : ℕ → ℕ → ℕ) (bs : List ((ℕ × ℕ) × ℕ)) (l : ℕ) :
    scalErrB 99 (fun v l ↦ (HN v l : ℝ) / 2 ^ 49) (fun v l ↦ (DN v l : ℝ) / 2 ^ 12) bs l =
      ((2 ^ 130 + resScalErrNat (fun v ↦ HN v l) (fun v ↦ DN v l) bs : ℕ) : ℝ) / 2 ^ 131 := by
  unfold scalErrB
  beta_reduce
  rw [scalErr_inner 99 (fun v ↦ HN v l) (fun v ↦ DN v l) (fun v ↦ (HN v l : ℝ) / 2 ^ 49)
    (fun v ↦ (DN v l : ℝ) / 2 ^ 12) (1 / 2 ^ 32)
    (fun v ↦ by ring) (fun v ↦ by ring)]
  push_cast
  ring

/-- `scalExB` at field data over `2^49` is a natural number over `2^69`. -/
theorem scalExB_field (HN : ℕ → ℕ → ℕ) (bs : List ((ℕ × ℕ) × ℕ)) (l : ℕ) :
    scalExB (fun v l ↦ (HN v l : ℝ) / 2 ^ 49) bs l =
      (resScalExNat (fun v ↦ HN v l) bs : ℝ) / 2 ^ 69 := by
  unfold scalExB
  beta_reduce
  rw [scalEx_inner (fun v ↦ HN v l) (fun v ↦ (HN v l : ℝ) / 2 ^ 49) (1 / 2 ^ 69) (fun v ↦ by ring)]
  ring

/-- `scalErrB` at profile data over `2^132` is a natural number over `2^214`. -/
theorem scalErrB_prof (PN : ℕ → ℕ → ℕ) (bs : List ((ℕ × ℕ) × ℕ)) (l : ℕ) :
    scalErrB 194 (fun v l ↦ (PN v l : ℝ) / 2 ^ 132) (fun v l ↦ (PN v l : ℝ)) bs l =
      ((2 ^ 213 + resScalErrNat (fun v ↦ PN v l) (fun v ↦ PN v l) bs : ℕ) : ℝ) / 2 ^ 214 := by
  unfold scalErrB
  beta_reduce
  rw [scalErr_inner 194 (fun v ↦ PN v l) (fun v ↦ PN v l) (fun v ↦ (PN v l : ℝ) / 2 ^ 132)
    (fun v ↦ (PN v l : ℝ)) (1 / 2 ^ 20)
    (fun v ↦ by ring) (fun v ↦ by ring)]
  push_cast
  ring

/-- `scalExB` at profile data over `2^132` is a natural number over `2^152`. -/
theorem scalExB_prof (PN : ℕ → ℕ → ℕ) (bs : List ((ℕ × ℕ) × ℕ)) (l : ℕ) :
    scalExB (fun v l ↦ (PN v l : ℝ) / 2 ^ 132) bs l =
      (resScalExNat (fun v ↦ PN v l) bs : ℝ) / 2 ^ 152 := by
  unfold scalExB
  beta_reduce
  rw [scalEx_inner (fun v ↦ PN v l) (fun v ↦ (PN v l : ℝ) / 2 ^ 132) (1 / 2 ^ 152)
    (fun v ↦ by ring)]
  ring

/-- A sum over a list of natural numbers over a common `c` is the cast of their sum over
`c`. -/
theorem list_sum_map_div_cast {α : Type*} (L : List α) (f : α → ℝ) (n : α → ℕ) (c : ℝ)
    (h : ∀ x, f x = (n x : ℝ) / c) : (L.map f).sum = ((L.map n).sum : ℝ) / c := by
  induction L with
  | nil => simp
  | cons x L ih => simp [h, ih, add_div]

/-- The numerator over `2^132` of the bound of a field group at the column `l`. -/
def fieldL1Term (HN DN : ℕ → ℕ → ℕ) (g : BGroup) (l : ℕ) : ℕ :=
  (2 ^ 130 + resScalErrNat (fun v ↦ HN v l) (fun v ↦ DN v l) g.1) *
      (famL1Num (famIdx g.2) l + famNnzNum (famIdx g.2) l) +
    2 ^ 110 * famNnzNum (famIdx g.2) l * resScalExNat (fun v ↦ HN v l) g.1

/-- The numerator over `2^122` of the size bound of a field group at the column `l`. -/
def fieldXTerm (HN : ℕ → ℕ → ℕ) (g : BGroup) (l : ℕ) : ℕ :=
  resScalExNat (fun v ↦ HN v l) g.1 * famL1Num (famIdx g.2) l

/-- The numerator over `2^215` of the bound of a profile group at the column `l`. -/
def profL1Term (PN : ℕ → ℕ → ℕ) (g : BGroup) (l : ℕ) : ℕ :=
  (2 ^ 213 + resScalErrNat (fun v ↦ PN v l) (fun v ↦ PN v l) g.1) *
      (famL1Num (11 + g.2) l + famNnzNum (11 + g.2) l) +
    2 ^ 110 * famNnzNum (11 + g.2) l * resScalExNat (fun v ↦ PN v l) g.1

/-- The numerator over `2^205` of the size bound of a profile group at the column `l`. -/
def profXTerm (PN : ℕ → ℕ → ℕ) (g : BGroup) (l : ℕ) : ℕ :=
  resScalExNat (fun v ↦ PN v l) g.1 * famL1Num (11 + g.2) l

/-- `groupL1B` of a field group is `natSum 150 (fieldL1Term HN DN g)` over `2^132`. -/
theorem groupL1B_field (HN DN : ℕ → ℕ → ℕ) (g : BGroup) :
    groupL1B 99 famIdx (fun v l ↦ (HN v l : ℝ) / 2 ^ 49) (fun v l ↦ (DN v l : ℝ) / 2 ^ 12) g =
      (natSum 150 (fieldL1Term HN DN g) : ℝ) / 2 ^ 132 := by
  unfold groupL1B
  rw [natSum_eq_sum, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [scalErrB_field, scalExB_field, fieldL1Term]
  push_cast
  ring

/-- `groupXB` of a field group is `natSum 150 (fieldXTerm HN g)` over `2^122`. -/
theorem groupXB_field (HN : ℕ → ℕ → ℕ) (g : BGroup) :
    groupXB famIdx (fun v l ↦ (HN v l : ℝ) / 2 ^ 49) g =
      (natSum 150 (fieldXTerm HN g) : ℝ) / 2 ^ 122 := by
  unfold groupXB
  rw [natSum_eq_sum, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [scalExB_field, fieldXTerm]
  push_cast
  ring

/-- `groupL1B` of a profile group is `natSum 150 (profL1Term PN g)` over `2^215`. -/
theorem groupL1B_prof (PN : ℕ → ℕ → ℕ) (g : BGroup) :
    groupL1B 194 (fun f ↦ 11 + f) (fun v l ↦ (PN v l : ℝ) / 2 ^ 132) (fun v l ↦ (PN v l : ℝ)) g =
      (natSum 150 (profL1Term PN g) : ℝ) / 2 ^ 215 := by
  unfold groupL1B
  rw [natSum_eq_sum, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [scalErrB_prof, scalExB_prof, profL1Term]
  push_cast
  ring

/-- `groupXB` of a profile group is `natSum 150 (profXTerm PN g)` over `2^205`. -/
theorem groupXB_prof (PN : ℕ → ℕ → ℕ) (g : BGroup) :
    groupXB (fun f ↦ 11 + f) (fun v l ↦ (PN v l : ℝ) / 2 ^ 132) g =
      (natSum 150 (profXTerm PN g) : ℝ) / 2 ^ 205 := by
  unfold groupXB
  rw [natSum_eq_sum, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [scalExB_prof, profXTerm]
  push_cast
  ring

/-- The numerator over `2^215` of the bound of `profSeriesErrL1` of the profile series `p`. -/
def resPSL1Nat (p : ℕ) : ℕ := natSum 150 (profL1Term profStageNum (profProgB p))

/-- The numerator over `2^205` of the bound of the `ℓ¹` size of the profile series `p`. -/
def resPXANat (p : ℕ) : ℕ := natSum 150 (profXTerm profStageNum (profProgB p))

/-- The numerator over `2^260` of the bound of `comboErrL1` of the combination `g`. -/
def resCL1Nat (g : ℕ) : ℕ :=
  2 ^ 259 * gLen g + ((comboTerms g).map fun x ↦ x.1.natAbs * resPSL1Nat x.2.1).sum

/-- The numerator over `2^205` of the bound of the `ℓ¹` size of the combination `g`. -/
def resCANat (g : ℕ) : ℕ := ((comboTerms g).map fun x ↦ x.1.natAbs * resPXANat x.2.1).sum

/-! ### The bounds at the nodes -/

/-- At the nodes `j ≤ 1806` the node constants are at most `resKN n / 2^20` in absolute
value. -/
theorem resNodeConst_le_resKN {j : ℕ} (hj : j ≤ 1806) :
    ∀ n < 13, |resNodeConst n (resBeta j)| ≤ (resKN n : ℝ) / 2 ^ 20 :=
  fun n hn ↦ (abs_resNodeConst_le n hn j hj).trans (resNodeConstMax_le_resKN hn)

/-- The error bounds of the node constants are at most `resEN n / 2^20`. -/
theorem ncErr_le_resEN : ∀ n, ncErr n ≤ (resEN n : ℝ) / 2 ^ 20 := by
  intro n
  rcases lt_or_ge n 13 with hn | hn
  · exact (ncErr_eq_resEN hn).le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show ncErr (m + 13) = 1 / 2 from rfl, show resEN (m + 13) = 524288 from rfl]
  norm_num

section Node

variable {j : ℕ} (hj : j ≤ 1806)
include hj

omit hj in
/-- The scaled profile first-stage values `2^4 resProfStage` at a node are at most
`profStageNum / 2^132` in absolute value. -/
theorem abs_profData_le {v l : ℕ} (hv : v < 6) (hl : l < 150) :
    |2 ^ 4 * resProfStage v l (resBeta j)| ≤ (profStageNum v l : ℝ) / 2 ^ 132 := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 4)]
  calc 2 ^ 4 * |resProfStage v l (resBeta j)| ≤ 2 ^ 4 * ((profStageNum v l : ℝ) / 2 ^ 136) := by
        gcongr; exact abs_resProfStage_le_num hv hl _
    _ = _ := by ring

/-- **The `ℓ¹` errors of the profile series.** -/
theorem profSeriesErrL1_le_nat {p : ℕ} (hp : p < 11) :
    profSeriesErrL1 (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (fun v l ↦ (profStageNum v l : ℝ)) (fun n ↦ resNodeConst n (resBeta j)) ncErr p ≤
      (resPSL1Nat p : ℝ) / 2 ^ 215 :=
  (profSeriesErrL1_le_B (HB := fun v l ↦ (profStageNum v l : ℝ) / 2 ^ 132)
    (DB := fun v l ↦ (profStageNum v l : ℝ))
    (profProgramR_dom (resNodeConst_le_resKN hj) (fun n _ ↦ ncErr_le_resEN n) hp)
    (by have := (profProgB_vec hp).2; omega)
    fun l hl t ht ↦ ⟨abs_profData_le ((profProgB_vec hp).1 t ht) hl, by positivity,
      le_rfl⟩).trans (le_of_eq (groupL1B_prof _ _))

/-- **The `ℓ¹` sizes of the profile series.** -/
theorem sum_abs_profSeriesEx_le_nat {p : ℕ} (hp : p < 11) :
    ∑ u ∈ range (pLen p), |profSeriesEx (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (fun n ↦ resNodeConst n (resBeta j)) p u| ≤ (resPXANat p : ℝ) / 2 ^ 205 :=
  (sum_abs_profSeriesEx_le_B (ε := ncErr) (HB := fun v l ↦ (profStageNum v l : ℝ) / 2 ^ 132) hp
    (profProgramR_dom (resNodeConst_le_resKN hj) (fun n _ ↦ ncErr_le_resEN n) hp)
    (by have := (profProgB_vec hp).2; omega)
    fun l hl t ht ↦ abs_profData_le ((profProgB_vec hp).1 t ht) hl).trans
    (le_of_eq (groupXB_prof _ _))

/-- **The `ℓ¹` errors of the profile combinations.** -/
theorem comboErrL1_le_nat {g : ℕ} (hg : g < 14) :
    comboErrL1 (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (fun v l ↦ (profStageNum v l : ℝ)) (fun n ↦ resNodeConst n (resBeta j)) ncErr g ≤
      (resCL1Nat g : ℝ) / 2 ^ 260 := by
  refine (comboErrL1_le_B (PB := fun p ↦ (resPSL1Nat p : ℝ) / 2 ^ 215)
    (fun p hp ↦ profSeriesErrL1_le_nat hj hp) hg).trans (le_of_eq ?_)
  rw [list_sum_map_div_cast (comboTerms g) _ (fun x ↦ x.1.natAbs * resPSL1Nat x.2.1) (2 ^ 215)
    fun x ↦ by rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]; ring, resCL1Nat]
  push_cast
  ring

/-- **The `ℓ¹` sizes of the profile combinations.** -/
theorem sum_abs_comboEx_le_nat {g : ℕ} (hg : g < 14) :
    ∑ t ∈ range (gLen g), |comboEx (fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j))
        (fun n ↦ resNodeConst n (resBeta j)) g t| ≤ (resCANat g : ℝ) / 2 ^ 205 := by
  refine (sum_abs_comboEx_le_B (PX := fun p ↦ (resPXANat p : ℝ) / 2 ^ 205)
    (fun p hp ↦ sum_abs_profSeriesEx_le_nat hj hp) hg).trans (le_of_eq ?_)
  rw [list_sum_map_div_cast (comboTerms g) _ (fun x ↦ x.1.natAbs * resPXANat x.2.1) (2 ^ 205)
    fun x ↦ by rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]; ring, resCANat]

end Node

/-! ### The row bound -/

/-- **`rowL1` is monotone** in its four arguments on the series and combinations it reads. -/
theorem rowL1_mono {k : ℕ} {s s' x x' c c' A A' : ℕ → ℝ}
    (hs : ∀ p < 16, s p ≤ s' p) (hx : ∀ p < 16, x p ≤ x' p) (hc : ∀ g < 14, c g ≤ c' g)
    (hA : ∀ g < 14, A g ≤ A' g) (hs' : ∀ p < 16, 0 ≤ s' p) (hx' : ∀ p < 16, 0 ≤ x' p)
    (hc0 : ∀ g < 14, 0 ≤ c g) (hA0 : ∀ g < 14, 0 ≤ A g) :
    rowL1 k s x c A ≤ rowL1 k s' x' c' A' := by
  unfold rowL1
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add (List.sum_le_sum fun t ht ↦ ?_)
    (mul_le_mul_of_nonneg_left (List.sum_le_sum fun p hp ↦ hs p (onlyTerms_lt k p hp))
      (by positivity))) (by positivity))
  obtain ⟨hp, hg⟩ := prodTerms_lt k t ht
  have h1 := hs' _ hp
  have h2 := hx' _ hp
  have h3 := hc0 _ hg
  have h4 := hA0 _ hg
  refine add_le_add (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    (mul_le_mul ?_ (hc _ hg) h3 (by positivity))
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right (hs _ hp) (by positivity))
  · exact add_le_add (mul_le_mul_of_nonneg_left (hA _ hg) (by positivity)) (hc _ hg)
  · exact mul_le_mul_of_nonneg_left (hx _ hp) (by positivity)

/-- The numerator over `2^552` of `rowL1` at numerators over `2^132`, `2^122`, `2^260` and
`2^205`. -/
def rowL1Nat (k : ℕ) (sN xN cN aN : ℕ → ℕ) : ℕ :=
  2 ^ 503 * rLen k + ((prodTerms k).map fun t ↦ (2 ^ 175 * fLen t.1 + sN t.1) *
      (2 ^ 110 * aN t.2 + cN t.2) + 2 ^ 110 * xN t.1 * cN t.2).sum +
    2 ^ 320 * ((onlyTerms k).map sN).sum

/-- `rowL1` at numerators over `2^132`, `2^122`, `2^260` and `2^205` is `rowL1Nat` over
`2^552`. -/
theorem rowL1_nat (k : ℕ) (sN xN cN aN : ℕ → ℕ) :
    rowL1 k (fun p ↦ (sN p : ℝ) / 2 ^ 132) (fun p ↦ (xN p : ℝ) / 2 ^ 122)
      (fun g ↦ (cN g : ℝ) / 2 ^ 260) (fun g ↦ (aN g : ℝ) / 2 ^ 205) =
      (rowL1Nat k sN xN cN aN : ℝ) / 2 ^ 552 := by
  unfold rowL1 rowL1Nat
  rw [list_sum_map_div_cast (prodTerms k) _ (fun t ↦ (2 ^ 175 * fLen t.1 + sN t.1) *
      (2 ^ 110 * aN t.2 + cN t.2) + 2 ^ 110 * xN t.1 * cN t.2) (2 ^ 436) ?_,
    list_sum_map_div_cast (onlyTerms k) _ sN (2 ^ 132) fun p ↦ rfl]
  · push_cast
    ring
  · intro t
    push_cast
    ring

end NavierStokes.Nonuniqueness.Determinant
