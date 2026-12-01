/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.EnergySpec
public import NavierStokes.Nonuniqueness.Determinant.NodeModes
public import CAS.Numerics.RowStages
import CAS.Numerics.FactorRowError

/-!
# The energy rows of many odd fields in natural-number arithmetic

`EnergyKernel` holds the packed inputs of the energy checks: the stored table of the `β` nodes,
the data of `F` fields side by side in the odd cosines (three sources: radial, doubled polar
stencil, swirl), the eight families of angular rows and the packed moment row, with the slot
widths and offsets. At the node `j` it evaluates the nine first-stage vectors (`stage1`), the
rows of the twelve programs of `NavierStokes.Nonuniqueness.Determinant.EnergySpec` for each field
with offset `c` (`row`), their images under the moment kernel (`applied`) and the Gram values of
pairs (`gram`), with integer signs and weights for the gradient and mass sums (`gradRow`,
`massRow`). The values are exact integer bilinear forms of integer rows (`gram_eq`, `selfGram_eq`)
once the slot bounds of `Valid` hold. The programs fall into four groups (`energyGroup`: the mass
programs and three groups of gradient programs, `nodeWeight_mul_massRow`, `nodeWeight_mul_gradRow`);
a group check at one node bounds the square sums of the rows of its programs
(`selfGram_le_of_groupCheck`) and compares the weighted Gram values of every pair with stored values
at the scale `2^k`, to within `2^k` (`groupRow_close_of_check`). One group per check keeps the
kernel's memory to the rows of three first-stage vectors.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset

/-- The packed inputs and sizes of the energy rows. -/
structure EnergyKernel where
  /-- The `β` mesh: nodes `jπ/(2N)`. -/
  N : ℕ
  /-- The literal of the stored `trigTable N 62`. -/
  lit : ℕ
  /-- The number of fields. -/
  F : ℕ
  /-- The number of radial modes. -/
  M : ℕ
  /-- The number of angular columns. -/
  L : ℕ
  /-- The slot width of the data and of the first stage. -/
  w₁ : ℕ
  /-- The slot width of the rows. -/
  W : ℕ
  /-- The bias of the mode values. -/
  α : ℕ
  /-- The offset of the rows. -/
  c : ℕ
  /-- The offset of the applied rows. -/
  d : ℕ
  /-- The central moment `ν̃ 0`. -/
  c0 : ℕ
  /-- The data rows `data src m`, `F L` signed slots of width `w₁`. -/
  data : ℕ → ℕ → ℕ
  /-- The angular rows `rows f l`, `4L + 1` signed slots of width `W`. -/
  rows : ℕ → ℕ → ℕ
  /-- The negated off-central moments in `8L + 1` slots of width `W`. -/
  moment : ℕ

namespace EnergyKernel

variable (K : EnergyKernel)

/-- The number of slots of a row. -/
def q : ℕ := 4 * K.L + 1

/-- The number of data rows of a source. -/
def nrows (src : ℕ) : ℕ := if src = 1 then K.M + 2 else K.M + 1

/-- The mode values of the three transforms at the node `j`. -/
def modeVal (tr j m : ℕ) : ℤ :=
  match tr with
  | 0 => modeValC K.N K.lit j m
  | 1 => modeValT K.N K.lit j m
  | _ => modeValW K.N K.lit j m

/-- The first-stage vector `v` at the node `j`. -/
def stage1 (v j : ℕ) : ℕ :=
  stageOne K.w₁ (K.F * K.L) (K.nrows (v / 3)) K.α (K.modeVal (v % 3) j) (K.data (v / 3))

/-- One term `∑_l H_{a,l} K_l` of the second stage for the field `a`, biased by `slotBias W`:
`S` is a first-stage vector, `Kf` a family of angular rows. -/
def term (a S : ℕ) (Kf : ℕ → ℕ) : ℕ :=
  packedRowCombination K.W K.q K.L (slotBias K.w₁) (fun l ↦ slot K.w₁ l (slot (K.w₁ * K.L) a S)) Kf

/-- The row of program `comp` for the field `a` at the node `j`, with offset `c`. The first-stage
vectors appear with literal indices, so that the kernel evaluates each once per node. -/
def row (a comp j : ℕ) : ℕ :=
  match comp with
  | 0 => K.term a (K.stage1 1 j) (K.rows 0) - constSlots K.W K.q (slotBias K.W - K.c)
  | 1 => K.term a (K.stage1 4 j) (K.rows 2) - constSlots K.W K.q (slotBias K.W - K.c)
  | 2 => K.term a (K.stage1 7 j) (K.rows 5) - constSlots K.W K.q (slotBias K.W - K.c)
  | 3 => K.term a (K.stage1 2 j) (K.rows 0) - constSlots K.W K.q (slotBias K.W - K.c)
  | 4 => K.term a (K.stage1 5 j) (K.rows 2) - constSlots K.W K.q (slotBias K.W - K.c)
  | 5 => K.term a (K.stage1 8 j) (K.rows 5) - constSlots K.W K.q (slotBias K.W - K.c)
  | 6 => K.term a (K.stage1 0 j) (K.rows 1) + K.term a (K.stage1 3 j) (K.rows 2) -
      constSlots K.W K.q (2 * slotBias K.W - K.c)
  | 7 => K.term a (K.stage1 6 j) (K.rows 5) - constSlots K.W K.q (slotBias K.W - K.c)
  | 8 => K.term a (K.stage1 3 j) (K.rows 3) + K.term a (K.stage1 0 j) (K.rows 0) -
      constSlots K.W K.q (2 * slotBias K.W - K.c)
  | 9 => K.term a (K.stage1 6 j) (K.rows 6) - constSlots K.W K.q (slotBias K.W - K.c)
  | 10 => K.term a (K.stage1 6 j) (K.rows 7) - constSlots K.W K.q (slotBias K.W - K.c)
  | _ => K.term a (K.stage1 0 j) (K.rows 0) + K.term a (K.stage1 3 j) (K.rows 4) -
      constSlots K.W K.q (2 * slotBias K.W - K.c)

/-- The row of ones. -/
def ones : ℕ := constSlots K.W K.q 1

/-- The constant row of the applied rows. -/
def cst : ℕ := constSlots K.W K.q (K.d - K.c0 * K.c) + K.c * laurentWindow K.W K.q K.moment K.ones

/-- The image of a row under the moment kernel, with offset `d`. -/
def applied (b comp j : ℕ) : ℕ := laurentApply K.W K.q K.c0 K.moment K.cst (K.row b comp j)

/-- The Gram value of the rows of two fields. -/
def gram (a b comp j : ℕ) : ℤ :=
  laurentGramValue K.W K.q K.c K.d (K.row a comp j) (K.applied b comp j)

/-- The square sum `∑_t ξ_t ξ_{q-1-t}` of a row. -/
def selfGram (a comp j : ℕ) : ℤ :=
  laurentGramValue K.W K.q K.c K.c (K.row a comp j) (K.row a comp j)

end EnergyKernel

/-- `1` for the cosine programs, `-1` for the sine programs. -/
def energySign (comp : ℕ) : ℤ :=
  match comp with
  | 0 => 1
  | 3 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | _ => -1

/-- The integer weight of a gradient program: its sign, times `4` for the programs of the odd
cosines (factor `1/s` against `1/(2s)`). -/
def gradientWeight (comp : ℕ) : ℤ := energySign comp * if 6 ≤ comp then 4 else 1

/-- The weight of a program in the energy sums: its sign for the mass programs `comp < 3`, its
gradient weight for the others. -/
def compWeight (comp : ℕ) : ℤ := if comp < 3 then energySign comp else gradientWeight comp

/-- The four program groups of the node checks: the mass programs and three groups of gradient
programs. -/
def energyGroup (g : ℕ) : List ℕ :=
  match g with
  | 0 => [0, 1, 2]
  | 1 => [3, 4, 5]
  | 2 => [6, 7, 8]
  | _ => [9, 10, 11]

namespace EnergyKernel

variable (K : EnergyKernel)

/-- The gradient part of the energy row of a pair at the node `j`. -/
def gradRow (a b j : ℕ) : ℤ :=
  ([3, 4, 5, 6, 7, 8, 9, 10, 11].map fun comp ↦ gradientWeight comp * K.gram a b comp j).sum

/-- The mass part of the energy row of a pair at the node `j`. -/
def massRow (a b j : ℕ) : ℤ :=
  ([0, 1, 2].map fun k ↦ energySign k * K.gram a b k j).sum

/-- Twice the trapezoid factor of the node `j`. -/
def nodeWeight (j : ℕ) : ℤ := if j = 0 ∨ j = K.N then 1 else 2

/-- The pairs `a ≤ b < F` in lexicographic order. -/
def pairs : List (ℕ × ℕ) :=
  (List.range K.F).flatMap fun a ↦ ((List.range K.F).filter fun b ↦ a ≤ b).map fun b ↦ (a, b)

/-- The weighted Gram values of the programs `comps` of a pair at the node `j`, with the trapezoid
factor. -/
def groupRow (comps : List ℕ) (a b j : ℕ) : ℤ :=
  K.nodeWeight j * (comps.map fun comp ↦ compWeight comp * K.gram a b comp j).sum

/-- The values of `groupRow` of every pair `a ≤ b` in the order of `pairs`, the field indices
bound directly to the values of the ranges (the kernel shares the rows of a field between its
pairs). -/
def groupSums (comps : List ℕ) (j : ℕ) : List ℤ :=
  (List.range K.F).flatMap fun a ↦ ((List.range K.F).filter fun b ↦ a ≤ b).map fun b ↦
    K.groupRow comps a b j

/-- `x` is within `2^k` of `2^k y`. -/
def closeAt (k : ℕ) (x y : ℤ) : Bool := Nat.ble (x - y * ((2 ^ k : ℕ) : ℤ)).natAbs (2 ^ k)

/-- The check of the programs `comps` at the node `j`: the square sums of their rows are at most
`R`, and the values of every pair are within `2^k` of `2^k` times the stored values, listed in
the order of `pairs`. -/
def groupCheck (comps : List ℕ) (j R k : ℕ) (stored : List ℤ) : Bool :=
  ((List.range K.F).all fun a ↦ comps.all fun comp ↦
      decide (energySign comp * K.selfGram a comp j ≤ R)) &&
    (K.groupSums comps j).length == stored.length &&
    ((K.groupSums comps j).zip stored).all fun x ↦ closeAt k x.1 x.2

end EnergyKernel


/-! ### Exact values of the rows -/

namespace EnergyKernel

variable (K : EnergyKernel)

/-- The integer value of the first-stage vector `v` at the slot `k`. -/
def stageValue (v j k : ℕ) : ℤ :=
  ∑ m ∈ range (K.nrows (v / 3)), K.modeVal (v % 3) j m * signedSlot K.w₁ k (K.data (v / 3) m)

/-- The integer row `ξ_t` of program `comp` for the field `a` at the node `j`. -/
def xi (a comp j t : ℕ) : ℤ :=
  ((energyTerms comp).map fun x ↦ ∑ l ∈ range K.L,
    K.stageValue x.1 j (K.L * a + l) * signedSlot K.W t (K.rows x.2 l)).sum

/-- The bounds under which every packed step is exact. -/
structure Valid (Dmax Kmax Nmax : ℕ) : Prop where
  /-- Data and first-stage slots have positive width. -/
  hw₁ : 0 < K.w₁
  /-- Angular, applied and Gram slots have positive width. -/
  hW : 0 < K.W
  /-- There is at least one angular column. -/
  hL : 0 < K.L
  /-- Every source row occupies at most `F * L` data slots, with no higher slots. -/
  data_lt : ∀ src m, K.data src m < 2 ^ (K.w₁ * (K.F * K.L))
  /-- Every signed coefficient in a data row has absolute value at most `Dmax`. -/
  data_bound : ∀ src m k, k < K.F * K.L → (signedSlot K.w₁ k (K.data src m)).natAbs ≤ Dmax
  /-- Every angular family row occupies at most `q` slots of width `W`. -/
  rows_lt : ∀ f l, K.rows f l < 2 ^ (K.W * K.q)
  /-- Every signed angular-row coefficient has absolute value at most `Kmax`. -/
  rows_bound : ∀ f l t, t < K.q → (signedSlot K.W t (K.rows f l)).natAbs ≤ Kmax
  /-- For all transforms and nodes, the first `M+2` signed mode values are bounded by `α`. -/
  mode_bound : ∀ tr j m, m < K.M + 2 → (K.modeVal tr j m).natAbs ≤ K.α
  /-- The uniform first-stage contraction bound fits strictly inside a signed `w₁` slot. -/
  stage_fit : 2 * ((K.M + 2) * K.α * Dmax) < 2 ^ K.w₁
  /-- Twice the bound for two angular contraction terms, plus `2*c`, is strictly below `2^W`. -/
  row_fit : 2 * (2 * (K.L * ((K.M + 2) * K.α * Dmax) * Kmax)) + 2 * K.c < 2 ^ K.W
  /-- The row offset dominates twice the uniform angular contraction bound. -/
  offset : 2 * (K.L * ((K.M + 2) * K.α * Dmax) * Kmax) ≤ K.c
  /-- The row offset does not exceed the signed-slot bias at width `W`. -/
  offset_le : K.c ≤ slotBias K.W
  /-- The packed off-central moments occupy at most `2*q-1` slots of width `W`. -/
  moment_lt : K.moment < 2 ^ (K.W * (2 * K.q - 1))
  /-- Each unsigned off-central-moment slot is at most `Nmax`. -/
  moment_bound : ∀ r < 2 * K.q - 1, slot K.W r K.moment ≤ Nmax
  /-- The full moment-window product bound fits in one `W` slot without a carry. -/
  window_fit : (2 * K.q - 1) * Nmax * (2 * K.c) < 2 ^ K.W
  /-- The applied-row offset dominates the central and `q` off-central contributions at row offset
  `c`. -/
  applied_offset : (K.c0 + K.q * Nmax) * K.c ≤ K.d
  /-- The `q` products of row slots bounded by `2*c` and applied slots bounded by `2*d` fit in one
  `W` slot. -/
  gram_fit : K.q * (2 * K.c) * (2 * K.d) < 2 ^ K.W
  /-- The row offset is strictly positive. -/
  hc : 0 < K.c
  /-- The applied-row offset is at least the row offset. -/
  hcd : K.c ≤ K.d

end EnergyKernel


namespace EnergyKernel

variable {K : EnergyKernel} {Dmax Kmax Nmax : ℕ}

/-- Each source uses at most `M+2` radial rows; the extra row belongs to the doubled polar stencil,
while the other sources use `M+1`. -/
theorem nrows_le (src : ℕ) : K.nrows src ≤ K.M + 2 := by
  unfold nrows; split_ifs <;> omega

/-- For a valid kernel and data position, the first-stage contraction is bounded by the number of
source rows times the mode bound and data bound. -/
theorem stageValue_natAbs_le (hK : K.Valid Dmax Kmax Nmax) (v j k : ℕ) (hk : k < K.F * K.L) :
    (K.stageValue v j k).natAbs ≤ (K.M + 2) * K.α * Dmax := by
  refine (natAbs_sum_mul_le (a := K.α) (b := Dmax)
    (fun m hm ↦ hK.mode_bound _ j m (lt_of_lt_of_le hm (nrows_le _)))
    (fun m _ ↦ hK.data_bound _ m k hk)).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nrows_le _))

/-- Under the kernel validity bounds, every first-stage signed digit is exactly its scalar mode/data
contraction. The stage-fit inequality prevents overflow between fields and angular columns. -/
theorem signedSlot_stage1 (hK : K.Valid Dmax Kmax Nmax) (v j : ℕ) {k : ℕ} (hk : k < K.F * K.L) :
    signedSlot K.w₁ k (K.stage1 v j) = K.stageValue v j k := by
  unfold stage1 stageValue
  refine signedSlot_stageOne (fun m _ ↦ hK.data_lt _ m) (fun m hm ↦ ?_) (fun k' hk' ↦ ?_) hk
  · have := hK.mode_bound (v % 3) j m (lt_of_lt_of_le hm (nrows_le _))
    omega
  · exact fitsSlot_of_natAbs_le ((natAbs_sum_mul_le (a := K.α) (b := Dmax)
      (fun m hm ↦ hK.mode_bound _ j m (lt_of_lt_of_le hm (nrows_le _)))
      (fun m _ ↦ hK.data_bound _ m k' hk')).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nrows_le _)))) hK.stage_fit

end EnergyKernel


namespace EnergyKernel

variable {K : EnergyKernel} {Dmax Kmax Nmax : ℕ}

/-- The value of one term of the second stage. -/
def termValue (K : EnergyKernel) (v f a j t : ℕ) : ℤ :=
  ∑ l ∈ range K.L, K.stageValue v j (K.L * a + l) * signedSlot K.W t (K.rows f l)

/-- A valid second-stage term is bounded by `L` times the common first-stage bound times the
angular-row bound, at every valid field and row position. -/
theorem termValue_natAbs_le (hK : K.Valid Dmax Kmax Nmax) (v f : ℕ) {a : ℕ} (ha : a < K.F)
    (j : ℕ) {t : ℕ} (ht : t < K.q) :
    (K.termValue v f a j t).natAbs ≤ K.L * ((K.M + 2) * K.α * Dmax) * Kmax :=
  natAbs_sum_mul_le (fun l hl ↦ stageValue_natAbs_le hK v j _ (by nlinarith))
    (fun l _ ↦ hK.rows_bound f l t ht)

/-- The validity margin makes each second-stage scalar term fit the signed output-slot format. -/
theorem termValue_fits (hK : K.Valid Dmax Kmax Nmax) (v f : ℕ) {a : ℕ} (ha : a < K.F)
    (j : ℕ) {t : ℕ} (ht : t < K.q) : FitsSlot K.W (K.termValue v f a j t) :=
  fitsSlot_of_natAbs_le (termValue_natAbs_le hK v f ha j ht) (by have := hK.row_fit; omega)

/-- For a valid field, the packed second-stage combination is exactly the biased packing of its
scalar term values over all `4*L+1` angular positions. -/
theorem term_eq (hK : K.Valid Dmax Kmax Nmax) {a : ℕ} (ha : a < K.F) (v f j : ℕ) :
    K.term a (K.stage1 v j) (K.rows f) = biasedPack K.W K.q (K.termValue v f a j) := by
  have hcoef : ∀ l < K.L, ((slot K.w₁ l (slot (K.w₁ * K.L) a (K.stage1 v j)) : ℕ) : ℤ) -
      slotBias K.w₁ = K.stageValue v j (K.L * a + l) := by
    intro l hl
    rw [← signedSlot_stage1 hK v j (show K.L * a + l < K.F * K.L by nlinarith), slot_slot_mul hl]
    rfl
  have hsum : ∀ t, (∑ l ∈ range K.L, ((slot K.w₁ l (slot (K.w₁ * K.L) a (K.stage1 v j)) : ℕ) -
      (slotBias K.w₁ : ℤ)) * signedSlot K.W t (K.rows f l)) = K.termValue v f a j t := fun t ↦
    sum_congr rfl fun l hl ↦ by rw [hcoef l (mem_range.mp hl)]
  unfold term
  rw [packedRowCombination_eq_biasedPack (fun l _ ↦ hK.rows_lt f l)
    (fun t ht ↦ by rw [hsum]; exact termValue_fits hK v f ha j ht)]
  simp only [hsum]

end EnergyKernel


namespace EnergyKernel

variable {K : EnergyKernel} {Dmax Kmax Nmax : ℕ}

private theorem one_term (hK : K.Valid Dmax Kmax Nmax) {a : ℕ} (ha : a < K.F) (v f j : ℕ) :
    K.term a (K.stage1 v j) (K.rows f) - constSlots K.W K.q (slotBias K.W - K.c) =
      packSlots K.W K.q (fun t ↦ (K.termValue v f a j t + K.c).toNat) := by
  rw [term_eq hK ha, biasedPack_sub_offset hK.hW hK.offset_le
    (fun t ht ↦ termValue_fits hK v f ha j ht)]
  intro t ht
  have h1 := termValue_natAbs_le hK v f ha j ht
  have h2 := hK.offset
  omega

private theorem two_terms (hK : K.Valid Dmax Kmax Nmax) {a : ℕ} (ha : a < K.F)
    (v f v' f' j : ℕ) :
    K.term a (K.stage1 v j) (K.rows f) + K.term a (K.stage1 v' j) (K.rows f') -
        constSlots K.W K.q (2 * slotBias K.W - K.c) =
      packSlots K.W K.q
        (fun t ↦ (K.termValue v f a j t + K.termValue v' f' a j t + K.c).toNat) := by
  rw [term_eq hK ha, term_eq hK ha, biasedPack_add_sub_offset hK.hW
    (by have := hK.offset_le; omega) (fun t ht ↦ termValue_fits hK v f ha j ht)
    (fun t ht ↦ termValue_fits hK v' f' ha j ht)]
  intro t ht
  have h1 := termValue_natAbs_le hK v f ha j ht
  have h2 := termValue_natAbs_le hK v' f' ha j ht
  have h3 := hK.offset
  omega

/-- **The rows.** Every row is the packing of `ξ + c`. -/
theorem row_eq (hK : K.Valid Dmax Kmax Nmax) {a : ℕ} (ha : a < K.F) (comp j : ℕ) :
    K.row a comp j = packSlots K.W K.q (fun t ↦ (K.xi a comp j t + K.c).toNat) := by
  rcases lt_or_ge comp 11 with h | h
  · interval_cases comp <;>
      simp only [row, xi, energyTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, one_term hK ha, two_terms hK ha, termValue, add_assoc]
  · obtain ⟨n, rfl⟩ : ∃ n, comp = n + 11 := ⟨comp - 11, by omega⟩
    have hr : K.row a (n + 11) j = K.term a (K.stage1 0 j) (K.rows 0) +
        K.term a (K.stage1 3 j) (K.rows 4) - constSlots K.W K.q (2 * slotBias K.W - K.c) := rfl
    have ht : energyTerms (n + 11) = [(0, 0), (3, 4)] := rfl
    rw [hr, two_terms hK ha]
    simp only [xi, ht, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      termValue, add_assoc]

end EnergyKernel


namespace EnergyKernel

variable {K : EnergyKernel} {Dmax Kmax Nmax : ℕ}

/-- The negated off-central moments read from the moment row. -/
abbrev momentValue (K : EnergyKernel) (r : ℕ) : ℕ := slot K.W r K.moment

/-- The validity bound on the moment container recovers it from its first `2*q-1` digits, with no
unrecorded higher digits. -/
theorem moment_eq (hK : K.Valid Dmax Kmax Nmax) :
    K.moment = packSlots K.W (2 * K.q - 1) K.momentValue :=
  (packSlots_slot hK.moment_lt).symm

/-- The applied-row correction packs the constant offset `d-c0*c` plus the moment-window response to
the original row bias. The validity bounds justify this digitwise interpretation. -/
theorem cst_eq (hK : K.Valid Dmax Kmax Nmax) :
    K.cst = packSlots K.W K.q (fun v ↦ (K.d - K.c0 * K.c) +
      K.c * ∑ u ∈ range K.q, K.momentValue (v + (K.q - 1) - u)) := by
  have hones : K.ones = packSlots K.W K.q (fun _ ↦ 1) := constSlots_eq hK.hW _ _
  have hwin := laurentWindow_eq (W := K.W) (q := K.q) (a := Nmax) (b := 1)
    (n := K.momentValue) (y := fun _ ↦ 1) (fun r hr ↦ hK.moment_bound r hr) (fun _ _ ↦ le_rfl)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by have := hK.hc; omega)) hK.window_fit)
  unfold cst
  rw [hones, ← moment_eq hK] at *
  rw [hwin, constSlots_eq hK.hW, mul_packSlots, packSlots_add]
  simp only [mul_one]

end EnergyKernel


namespace EnergyKernel

variable {K : EnergyKernel} {Dmax Kmax Nmax : ℕ}

/-- The bound `2 L (M+2) α D K` of every row entry. -/
def rowBound (K : EnergyKernel) (Dmax Kmax : ℕ) : ℕ := 2 * (K.L * ((K.M + 2) * K.α * Dmax) * Kmax)

/-- Each energy program coefficient is the sum of its selected second-stage scalar terms, using the
same program list as the packed row. -/
theorem xi_eq_termValue (a comp j t : ℕ) :
    K.xi a comp j t = ((energyTerms comp).map fun x ↦ K.termValue x.1 x.2 a j t).sum := rfl

/-- Every program coefficient of a valid field is bounded by twice the second-stage term bound,
since an energy program contains at most two terms. -/
theorem xi_natAbs_le (hK : K.Valid Dmax Kmax Nmax) {a : ℕ} (ha : a < K.F) (comp j : ℕ)
    {t : ℕ} (ht : t < K.q) : (K.xi a comp j t).natAbs ≤ K.rowBound Dmax Kmax := by
  have hb : ∀ v f, (K.termValue v f a j t).natAbs ≤ K.L * ((K.M + 2) * K.α * Dmax) * Kmax :=
    fun v f ↦ termValue_natAbs_le hK v f ha j ht
  have h1 : ∀ v f, (K.termValue v f a j t).natAbs ≤ K.rowBound Dmax Kmax := fun v f ↦ by
    have := hb v f; unfold rowBound; omega
  have h2 : ∀ v f v' f', (K.termValue v f a j t + K.termValue v' f' a j t).natAbs ≤
      K.rowBound Dmax Kmax := fun v f v' f' ↦ by
    have := hb v f; have := hb v' f'; unfold rowBound; omega
  rw [xi_eq_termValue]
  rcases lt_or_ge comp 11 with h | h
  · interval_cases comp <;>
      simp only [energyTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] <;>
      first | exact h1 _ _ | exact h2 _ _ _ _
  · obtain ⟨n, rfl⟩ : ∃ n, comp = n + 11 := ⟨comp - 11, by omega⟩
    have ht' : energyTerms (n + 11) = [(0, 0), (3, 4)] := rfl
    simp only [ht', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact h2 _ _ _ _

end EnergyKernel


namespace EnergyKernel

variable {K : EnergyKernel} {Dmax Kmax Nmax : ℕ}

/-- The applied row `u_v = ν̃_0 ξ_v - ∑_s n_{v+q-1-s} ξ_s` of the field `b`. -/
def uValue (K : EnergyKernel) (b comp j v : ℕ) : ℤ :=
  K.c0 * K.xi b comp j v -
    ∑ s ∈ range K.q, (K.momentValue (v + (K.q - 1) - s) : ℤ) * K.xi b comp j s

/-- Applying the integer moment kernel amplifies a program coefficient bound by at most `c0+q*Nmax`,
accounting for its central term and `q` off-center terms. -/
theorem uValue_natAbs_le (hK : K.Valid Dmax Kmax Nmax) {b : ℕ} (hb : b < K.F) (comp j : ℕ)
    {v : ℕ} (hv : v < K.q) :
    (K.uValue b comp j v).natAbs ≤ (K.c0 + K.q * Nmax) * K.rowBound Dmax Kmax := by
  have h1 := xi_natAbs_le hK hb comp j hv
  have h2 : (∑ s ∈ range K.q, (K.momentValue (v + (K.q - 1) - s) : ℤ) *
      K.xi b comp j s).natAbs ≤ K.q * Nmax * K.rowBound Dmax Kmax :=
    natAbs_sum_mul_le (fun s _ ↦ by
        rw [Int.natAbs_natCast]; exact hK.moment_bound _ (by omega))
      (fun s hs ↦ xi_natAbs_le hK hb comp j hs)
  unfold uValue
  have h3 : (↑K.c0 * K.xi b comp j v).natAbs ≤ K.c0 * K.rowBound Dmax Kmax := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ h1
  calc _ ≤ (↑K.c0 * K.xi b comp j v).natAbs + (∑ s ∈ range K.q,
          (K.momentValue (v + (K.q - 1) - s) : ℤ) * K.xi b comp j s).natAbs :=
        Int.natAbs_sub_le _ _
    _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add h3 h2

/-- The row-offset condition dominates the common scalar program bound, so adding offset `c` makes
every row coefficient nonnegative. -/
theorem rowBound_le_c (hK : K.Valid Dmax Kmax Nmax) : K.rowBound Dmax Kmax ≤ K.c := hK.offset

/-- **The applied rows.** -/
theorem applied_eq (hK : K.Valid Dmax Kmax Nmax) {b : ℕ} (hb : b < K.F) (comp j : ℕ) :
    K.applied b comp j = packSlots K.W K.q (fun v ↦ (K.d + K.uValue b comp j v).toNat) := by
  have hX := rowBound_le_c hK
  have hy : ∀ u < K.q, (K.xi b comp j u + K.c).toNat ≤ 2 * K.c := fun u hu ↦ by
    have := xi_natAbs_le hK hb comp j hu; omega
  have hcast : ∀ u < K.q, (((K.xi b comp j u + K.c).toNat : ℕ) : ℤ) = K.xi b comp j u + K.c :=
    fun u hu ↦ by have := xi_natAbs_le hK hb comp j hu; omega
  have hd := hK.applied_offset
  have hmain : ∀ v < K.q, ((K.c0 * (K.xi b comp j v + K.c).toNat + ((K.d - K.c0 * K.c) +
      K.c * ∑ u ∈ range K.q, K.momentValue (v + (K.q - 1) - u)) : ℕ) : ℤ) -
      ((∑ u ∈ range K.q, K.momentValue (v + (K.q - 1) - u) * (K.xi b comp j u + K.c).toNat : ℕ) :
        ℤ) = K.d + K.uValue b comp j v := by
    intro v hv
    have hc0 : K.c0 * K.c ≤ K.d := le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hd
    have hs : (∑ u ∈ range K.q, ((K.momentValue (v + (K.q - 1) - u) : ℕ) : ℤ) *
        (((K.xi b comp j u + K.c).toNat : ℕ) : ℤ)) = ∑ u ∈ range K.q,
          ((K.momentValue (v + (K.q - 1) - u) : ℕ) : ℤ) * (K.xi b comp j u + K.c) :=
      sum_congr rfl fun u hu ↦ by rw [hcast u (mem_range.mp hu)]
    push_cast [Nat.cast_sub hc0]
    rw [hcast v hv, hs]
    simp only [uValue, mul_add, sum_add_distrib, ← sum_mul]
    ring
  have hle : ∀ v < K.q, ∑ u ∈ range K.q, K.momentValue (v + (K.q - 1) - u) *
      (K.xi b comp j u + K.c).toNat ≤ K.c0 * (K.xi b comp j v + K.c).toNat +
        ((K.d - K.c0 * K.c) + K.c * ∑ u ∈ range K.q, K.momentValue (v + (K.q - 1) - u)) := by
    intro v hv
    have h1 := hmain v hv
    have h2 := uValue_natAbs_le hK hb comp j hv
    have h3 : (K.c0 + K.q * Nmax) * K.rowBound Dmax Kmax ≤ K.d :=
      le_trans (Nat.mul_le_mul_left _ hX) hd
    omega
  unfold applied
  rw [row_eq hK hb, cst_eq hK, moment_eq hK, laurentApply_eq (a := Nmax) (b := 2 * K.c)
    (fun r hr ↦ hK.moment_bound r hr) hy hK.window_fit hle]
  refine packSlots_congr fun v hv ↦ ?_
  have h1 := hmain v hv
  have h2 := hle v hv
  simp only [momentValue] at h1 h2 ⊢
  omega

end EnergyKernel


namespace EnergyKernel

variable {K : EnergyKernel} {Dmax Kmax Nmax : ℕ}

/-- **The Gram values.** -/
theorem gram_eq (hK : K.Valid Dmax Kmax Nmax) {a b : ℕ} (ha : a < K.F) (hb : b < K.F)
    (comp j : ℕ) :
    K.gram a b comp j = ∑ t ∈ range K.q, K.xi a comp j t * K.uValue b comp j (K.q - 1 - t) := by
  have hX := rowBound_le_c hK
  have hd := hK.applied_offset
  have hcd := hK.hcd
  have hc := hK.hc
  have hfit := hK.gram_fit
  have hud : ∀ v < K.q, (K.uValue b comp j v).natAbs ≤ K.d := fun v hv ↦
    (uValue_natAbs_le hK hb comp j hv).trans (le_trans (Nat.mul_le_mul_left _ hX) hd)
  unfold gram
  rw [row_eq hK ha, applied_eq hK hb]
  refine laurentGramValue_eq (A := 2 * K.c) (B := 2 * K.d) _ _
    (fun t ht ↦ by have := xi_natAbs_le hK ha comp j ht; omega)
    (fun v hv ↦ by have := hud v hv; omega) hfit
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hfit)
    (lt_of_le_of_lt (by
      have h1 := Nat.mul_le_mul_left (K.q * (2 * K.d)) (show 1 ≤ 2 * K.c by omega)
      have h2 : K.q * (2 * K.d) * (2 * K.c) = K.q * (2 * K.c) * (2 * K.d) := by ring
      omega) hfit)
    (fun t ht ↦ by have := xi_natAbs_le hK ha comp j ht; omega)
    (fun v hv ↦ by have := hud v hv; omega)

/-- **The square sums.** -/
theorem selfGram_eq (hK : K.Valid Dmax Kmax Nmax) {a : ℕ} (ha : a < K.F) (comp j : ℕ) :
    K.selfGram a comp j = ∑ t ∈ range K.q, K.xi a comp j t * K.xi a comp j (K.q - 1 - t) := by
  have hX := rowBound_le_c hK
  have hcd := hK.hcd
  have hc := hK.hc
  have hfit := hK.gram_fit
  unfold selfGram
  rw [row_eq hK ha]
  refine laurentGramValue_eq (A := 2 * K.c) (B := 2 * K.c) _ _
    (fun t ht ↦ by have := xi_natAbs_le hK ha comp j ht; omega)
    (fun t ht ↦ by have := xi_natAbs_le hK ha comp j ht; omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hfit)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hfit)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hfit)
    (fun t ht ↦ by have := xi_natAbs_le hK ha comp j ht; omega)
    (fun t ht ↦ by have := xi_natAbs_le hK ha comp j ht; omega)

end EnergyKernel


namespace EnergyKernel

variable (K : EnergyKernel)

/-- Every pair `a ≤ b < F` occurs in the kernel's upper-triangular pair list, including diagonal
pairs. -/
theorem mem_pairs {a b : ℕ} (hab : a ≤ b) (hb : b < K.F) : (a, b) ∈ K.pairs := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨a, by omega, b, ⟨⟨hb, hab⟩, rfl, rfl⟩⟩

variable {K} {R k : ℕ}

/-- The shared computation of group sums lists the same weighted values as mapping the scalar group
row over upper-triangular pairs in their fixed order. -/
theorem groupSums_eq (comps : List ℕ) (j : ℕ) :
    K.groupSums comps j = K.pairs.map fun x ↦ K.groupRow comps x.1 x.2 j := by
  simp only [groupSums, pairs, List.map_flatMap, List.map_map]
  rfl

private theorem abs_sub_le_of_closeAt {x y : ℤ} (h : closeAt k x y = true) :
    |(x : ℝ) - y * 2 ^ k| ≤ 2 ^ k := by
  have h1 := Nat.ble_eq.mp h
  have h2 : |x - y * ((2 ^ k : ℕ) : ℤ)| ≤ ((2 ^ k : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  have h3 : |((x - y * ((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ)| ≤ (((2 ^ k : ℕ) : ℤ) : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast h2
  push_cast at h3
  exact h3

/-- A passing group check gives the values of every pair within `2^k` of `2^k` times the stored
value. -/
theorem groupRow_close_of_check {comps : List ℕ} {j : ℕ} {stored : List ℤ}
    (h : K.groupCheck comps j R k stored = true) {a b : ℕ} (hab : a ≤ b) (hb : b < K.F) :
    |(K.groupRow comps a b j : ℝ) - (stored.getD (K.pairs.idxOf (a, b)) 0 : ℤ) * 2 ^ k| ≤
      2 ^ k := by
  simp only [groupCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨_, hlen⟩, hall⟩ := h
  have hmem := K.mem_pairs hab hb
  set i := K.pairs.idxOf (a, b)
  have hi : i < K.pairs.length := List.idxOf_lt_length_of_mem hmem
  have hpi : K.pairs[i] = (a, b) := List.getElem_idxOf hi
  have hlenA : (K.groupSums comps j).length = K.pairs.length := by
    rw [groupSums_eq, List.length_map]
  have hiA : i < (K.groupSums comps j).length := hlenA ▸ hi
  have hiS : i < stored.length := hlen ▸ hiA
  have hiZ : i < ((K.groupSums comps j).zip stored).length := by
    rw [List.length_zip]; omega
  have hx := hall _ (List.getElem_mem hiZ)
  rw [List.getElem_zip] at hx
  have hA : (K.groupSums comps j)[i] = K.groupRow comps a b j := by
    simp only [groupSums_eq, List.getElem_map, hpi]
  rw [hA] at hx
  rw [List.getD_eq_getElem _ _ hiS]
  exact abs_sub_le_of_closeAt hx

/-- A successful group check bounds the sign-corrected self-pairing of each listed program for every
valid field by the supplied integer cap `R`. -/
theorem selfGram_le_of_groupCheck {comps : List ℕ} {j : ℕ} {stored : List ℤ}
    (h : K.groupCheck comps j R k stored = true) {a : ℕ} (ha : a < K.F) {comp : ℕ}
    (hc : comp ∈ comps) : energySign comp * K.selfGram a comp j ≤ R := by
  simp only [groupCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact h.1.1 a ha comp hc

/-- The trapezoid-weighted mass row is exactly group zero, containing the three mass programs with
their cosine/sine signs. -/
theorem nodeWeight_mul_massRow (a b j : ℕ) :
    K.nodeWeight j * K.massRow a b j = K.groupRow (energyGroup 0) a b j := by
  simp only [massRow, groupRow, energyGroup, compWeight, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  norm_num

/-- The trapezoid-weighted gradient row splits into groups one through three, preserving the program
signs and the factor-four weights of the odd-cosine programs. -/
theorem nodeWeight_mul_gradRow (a b j : ℕ) :
    K.nodeWeight j * K.gradRow a b j = K.groupRow (energyGroup 1) a b j +
      K.groupRow (energyGroup 2) a b j + K.groupRow (energyGroup 3) a b j := by
  simp only [gradRow, groupRow, energyGroup, compWeight, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  norm_num
  ring

/-- Every program is in one of the four groups. -/
theorem exists_energyGroup {comp : ℕ} (hc : comp < 12) : ∃ g < 4, comp ∈ energyGroup g := by
  interval_cases comp
  · exact ⟨0, by norm_num, by simp [energyGroup]⟩
  · exact ⟨0, by norm_num, by simp [energyGroup]⟩
  · exact ⟨0, by norm_num, by simp [energyGroup]⟩
  · exact ⟨1, by norm_num, by simp [energyGroup]⟩
  · exact ⟨1, by norm_num, by simp [energyGroup]⟩
  · exact ⟨1, by norm_num, by simp [energyGroup]⟩
  · exact ⟨2, by norm_num, by simp [energyGroup]⟩
  · exact ⟨2, by norm_num, by simp [energyGroup]⟩
  · exact ⟨2, by norm_num, by simp [energyGroup]⟩
  · exact ⟨3, by norm_num, by simp [energyGroup]⟩
  · exact ⟨3, by norm_num, by simp [energyGroup]⟩
  · exact ⟨3, by norm_num, by simp [energyGroup]⟩

end EnergyKernel

end NavierStokes.Nonuniqueness.Determinant
