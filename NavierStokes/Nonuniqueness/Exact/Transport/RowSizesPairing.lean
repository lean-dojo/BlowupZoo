/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowSizes
public import NavierStokes.Nonuniqueness.Exact.Transport.RowPairing
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Assembly

/-!
# The sizes of the pairing rows of the forcing program

## Motivation

A passed check of a forcing row (`forcingRowCheck`, `Exact/Transport/RowPrograms.lean`) says
something about the entries of the rows only if every packed step is exact, and
`forcingRowCheck_spec` (`Exact/Transport/RowCheckSpec.lean`) takes this as hypotheses: the pairing
rows are packed rows (`hp`, `hp₀`) and the products of a forcing row with a moment-weighted row
fit their slots (`hfit`, `hfit₀`). Which bounds of the parts, of the words and of the moment row
give all of them?

## The idea

The parts are bounded by their guards, so the rounded products and the two transports are bounded
(`Exact/Transport/RowSizes.lean`) and the three rounded forcing rows are packed rows. The check
tests these rows against `gX` bits (`PairRows.ok`), so every entry of a forcing row is at most
`G = 2^(gX-1)`, whatever the parts are. A moment-weighted row is `u_v = c0 y_v - ∑ₛ n_{v+qp-1-s}
y_s`: the moments it reads are among the `2 qp - 1` stored ones, so `|u_v| ≤ Y (c0 + ∑ᵣ n_r)` for
`|y| ≤ Y`, and the sum of the stored moments is one kernel fact. With `Y = 4 G` this bounds the
convolution with the moment row and the product of a forcing row with a moment-weighted row, and
every size is a closed inequality of integers.

## Main results

All for all programs, layouts, parts and words (scope: all).

* `abs_sinW_le_pow`, `abs_cosW_le_pow`: a word without its offset is at most `2⁶³`.
* `LaurentKernel.abs_cosPartVal_le_of_partGuards`: the entries of every cosine part of a valid
  program from the guards of the nine parts (the part `2` and the parts from `9` on are the
  part `9`).
* `abs_forcingVal_le_of_ok`: a passed guard of the forcing rows bounds every entry of the three
  rounded forcing rows by `2^(gX-1)`.
* `LaurentKernel.abs_uVal_le`: the size of a moment-weighted row from the sum of the stored
  moments.
* `LaurentKernel.moment_conv_fits`, `LaurentKernel.pair_conv_fits`: the hypotheses `happly` of
  `forcingPair_spec` and `hfit` of `pairEntry_eq`.
* `forcingPair_spec_of_sizes`: the pairing rows of one field against one odd field are packed
  rows and their forcing rows are bounded, from the sizes of the parts and a passed guard.
* `forcingRowCheck_spec_of_sizes`: the two conclusions of `forcingRowCheck_spec` and the bound
  of the forcing rows, from a passed check and the sizes of the parts.

## Relations

`forcingPair_eq`, `forcingRowZ_eq`, `forcingPair_spec`, `forcingRowCheck_entries`,
`forcingRowCheck_spec` (`Exact/Transport/RowCheckSpec.lean`); `conv_fits_of_abs_le`,
`sum_fits_of_abs_le`, `abs_transportVal_le` (`Exact/Transport/RowSizes.lean`); `pairYVal_eq`,
`abs_pairYRow_le` (`Exact/Transport/RowPairing.lean`); `abs_le_of_zGuard`, `zFits_of_abs_le`,
`abs_zConv_le` (SymLean `CAS/Numerics/PackedSignedRows.lean`); `Ball.abs_zShift_le`,
`Ball.abs_zShift_le_pow` (`Ball/QGram/QRowsSound.lean`, `NodeSound.lean`);
`signedSlot_cosPart` (`Profile/FiniteRank/Laurent/ProgramSpec.lean`). The bound of the forcing
rows is the field `guard` of `ForcingRowParts` (`Exact/Transport/RowSound.lean`). The instance
for the November data is `ExactCert/ForcingGram/RowCheckInstance.lean`.

## What stays open

Nothing in this module. The validity of the two programs, the packed form and the size of the
parts `first`, and the closed inequalities are hypotheses here. The instance
(`ExactCert/ForcingGram/RowCheckInstance.lean`) supplies the validity of the program of the even
fields and the closed inequalities; the rest comes from `EigenBridge.lean`, `EigenSizes.lean`,
`EigenParts.lean` of that folder and from `FirstBridge.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball (shiftRow)

/-! ### The words and the parts -/

/-- The word of `sin β` without its offset is at most `2⁶³` in absolute value, for every mesh,
table and node: a word is one slot of 64 bits. -/
theorem abs_sinW_le_pow (N lit a : ℕ) : |sinW N lit a| ≤ 2 ^ 63 := by
  have h : sinWord N lit a < 2 ^ 64 := slot_lt 64 _ _
  have h' : ((sinWord N lit a : ℕ) : ℤ) < 2 ^ 64 := by exact_mod_cast h
  have h0 : (0 : ℤ) ≤ ((sinWord N lit a : ℕ) : ℤ) := Int.natCast_nonneg _
  have e64 : (2 : ℤ) ^ 64 = 2 * 2 ^ 63 := by norm_num
  unfold sinW
  rw [abs_le]
  constructor <;> linarith

/-- The word of `cos β` without its offset is at most `2⁶³` in absolute value, for every mesh,
table and node. -/
theorem abs_cosW_le_pow (N lit a : ℕ) : |cosW N lit a| ≤ 2 ^ 63 := by
  have h : cosWord N lit a < 2 ^ 64 := slot_lt 64 _ _
  have h' : ((cosWord N lit a : ℕ) : ℤ) < 2 ^ 64 := by exact_mod_cast h
  have h0 : (0 : ℤ) ≤ ((cosWord N lit a : ℕ) : ℤ) := Int.natCast_nonneg _
  have e64 : (2 : ℤ) ^ 64 = 2 * 2 ^ 63 := by norm_num
  unfold cosW
  rw [abs_le]
  constructor <;> linarith

/-- **The entries of every cosine part from the guards of the nine parts.** For a valid program
whose nine parts of the field `j` at the node `a` pass guards of at most `b + 1` bits, every
entry of every part `v` is at most `2^b` in absolute value. The statement is for every `v`: the
part `2` and the parts from `9` on are the part `9` of the program. -/
theorem LaurentKernel.abs_cosPartVal_le_of_partGuards {K : LaurentKernel} {Dmax Lmax : ℕ}
    (hK : K.Valid Dmax Lmax) {g : ℕ → ℕ} {b : ℕ} (hg : ∀ v < 10, g v ≤ b + 1)
    (hbW : b + 1 < K.W) {a j : ℕ} (hj : j < K.F) (h : K.partGuards g a j = true) (v : ℕ)
    {i : ℕ} (hi : i < K.q) : |K.cosPartVal a v j i| ≤ 2 ^ b := by
  simp only [LaurentKernel.partGuards, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have key : ∀ w < 10, signedGuardCheck K.W (g w) K.q (K.cosPart a w j) = true →
      |K.cosPartVal a w j i| ≤ 2 ^ b := fun w hw hc ↦ by
    have hn := natAbs_signedSlot_le_of_signedGuardCheck (lt_of_le_of_lt (hg w hw) hbW) hc hi
    have hn' : (signedSlot K.W i (K.cosPart a w j)).natAbs ≤ 2 ^ b :=
      hn.trans ((slotBias_le_slotBias (hg w hw)).trans (le_of_eq (slotBias_succ b)))
    rw [← LaurentKernel.signedSlot_cosPart hK a w hj hi, Int.abs_eq_natAbs]
    exact_mod_cast hn'
  rcases lt_or_ge v 9 with hv | hv
  · interval_cases v
    · exact key 0 (by norm_num) h0
    · exact key 1 (by norm_num) h1
    · exact key 9 (by norm_num) h9
    · exact key 3 (by norm_num) h3
    · exact key 4 (by norm_num) h4
    · exact key 5 (by norm_num) h5
    · exact key 6 (by norm_num) h6
    · exact key 7 (by norm_num) h7
    · exact key 8 (by norm_num) h8
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hv
    exact key 9 (by norm_num) h9

/-! ### The guard of the forcing rows -/

section Pair

variable {K : LaurentKernel} {T : ℕ} {Λ : ForcingLayout} {ρa ρb cb : ℤ} {φ e : Parts}
  {α ε : ℕ → ℕ → ℤ}

/-- **The guard of the forcing rows.** If the convolutions of the parts and the sums of the two
transports fit their slots (the hypotheses of `forcingRowZ_eq`) and the pairing rows pass their
guard (`PairRows.ok`), every entry of the three rounded forcing rows is at most `2^(gX-1)` in
absolute value. The statement is for every slot `q`: past the row the entries vanish. -/
theorem abs_forcingVal_le_of_ok {W : ℕ} {μ : ℤ} (hs₁W : Λ.s₁ + 1 ≤ W) (hs₁ : 1 ≤ Λ.s₁)
    (hs₂W : Λ.s₂ + 1 ≤ W) (hs₂ : 1 ≤ Λ.s₂) (hφ : φ.IsPack W (2 * T + 1) α)
    (he : e.IsPack W (2 * T + 1) ε)
    (hfit : ∀ v w, ∀ q < 2 * T + 1 + (2 * T + 1), -2 ^ (W - 1) ≤ zConv (2 * T + 1) (2 * T + 1)
      (α v) (ε w) q ∧ zConv (2 * T + 1) (2 * T + 1) (α v) (ε w) q + 2 ^ (Λ.s₁ - 1) < 2 ^ (W - 1))
    (hfit' : ∀ v w, ∀ q < 2 * T + 1 + (2 * T + 1), -2 ^ (W - 1) ≤ zConv (2 * T + 1) (2 * T + 1)
      (ε v) (α w) q ∧ zConv (2 * T + 1) (2 * T + 1) (ε v) (α w) q + 2 ^ (Λ.s₁ - 1) < 2 ^ (W - 1))
    (hsum : ∀ k < 3, ∀ q < 2 * T + 1 + (2 * T + 1) + 4,
      -2 ^ (W - 1) ≤ transportVal (2 * T + 1) Λ.s₁ ρa ρb cb α ε k q +
        transportVal (2 * T + 1) Λ.s₁ ρa ρb cb ε α k q ∧
      transportVal (2 * T + 1) Λ.s₁ ρa ρb cb α ε k q +
        transportVal (2 * T + 1) Λ.s₁ ρa ρb cb ε α k q + 2 ^ (Λ.s₂ - 1) < 2 ^ (W - 1))
    (hok : (forcingPair W T Λ ρa ρb cb μ φ e).ok = true) {k : ℕ} (hk : k < 3) (q : ℕ) :
    |forcingVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k q| ≤ 2 ^ (Λ.gX - 1) := by
  -- the guard of the row `k`
  have hall : (zGuard W (4 * T + 6) Λ.gX (forcingRowZ W T Λ ρa ρb cb φ e 0) &&
      zGuard W (4 * T + 6) Λ.gX (forcingRowZ W T Λ ρa ρb cb φ e 1) &&
      zGuard W (4 * T + 6) Λ.gX (forcingRowZ W T Λ ρa ρb cb φ e 2)) = true := by
    rw [forcingPair_eq] at hok
    exact hok
  simp only [Bool.and_eq_true] at hall
  obtain ⟨⟨h0, h1⟩, h2⟩ := hall
  have hg : zGuard W (4 * T + 6) Λ.gX (forcingRowZ W T Λ ρa ρb cb φ e k) = true := by
    interval_cases k
    · exact h0
    · exact h1
    · exact h2
  have hm : 4 * T + 6 = 2 * T + 1 + (2 * T + 1) + 4 := by omega
  rw [hm, forcingRowZ_eq hs₁W hs₁ hs₂W hφ he hfit hfit' hk (hsum k hk)] at hg
  rcases lt_or_ge q (2 * T + 1 + (2 * T + 1) + 4) with hq | hq
  · -- the rounded row fits its slots, so the guard reads its entries
    have hZ : ZFits W (2 * T + 1 + (2 * T + 1) + 4)
        (forcingVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k) := by
      have hexp : W - 1 - Λ.s₂ + Λ.s₂ = W - 1 := by omega
      refine zFits_of_abs_le (g := W - 1 - Λ.s₂) (by omega) fun i hi ↦ ?_
      obtain ⟨hl, hu⟩ := hsum k hk i hi
      have hh : (0 : ℤ) ≤ 2 ^ (Λ.s₂ - 1) := by positivity
      rw [forcingVal]
      refine Ball.abs_zShift_le_pow hs₂ ?_
      rw [hexp, abs_le]
      constructor <;> linarith
    exact abs_le_of_zGuard hZ hg hq
  · rw [forcingVal_eq_zero hs₁ hs₂ k (by omega), abs_zero]
    positivity

end Pair

/-! ### The moment-weighted rows -/

namespace LaurentKernel

variable (K : LaurentKernel) {Mmax : ℕ}

/-- **The size of a moment-weighted row.** For a row with `|y i| ≤ Y` and stored moments whose
sum over the `2 qp - 1` slots is at most `Mmax`, level 8's applied row satisfies
`|u_v| ≤ Y (c0 + Mmax)` for `v < qp`: the moments `n_{v+qp-1-s}`, `s < qp`, are `qp` consecutive
stored ones. -/
theorem abs_uVal_le {y : ℕ → ℤ} {Y : ℤ} (hY : ∀ i, |y i| ≤ Y)
    (hMsum : ∑ r ∈ range (2 * K.qp - 1), K.momentVal r ≤ Mmax) {v : ℕ} (hv : v < K.qp) :
    |K.uVal y v| ≤ Y * ((K.c0 : ℤ) + Mmax) := by
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY 0)
  -- the moments of the window of `v` are among the stored moments
  have hN : ∑ s ∈ range K.qp, K.momentVal (v + (K.qp - 1) - s) ≤ Mmax := by
    have h1 : ∑ s ∈ range K.qp, K.momentVal (v + (K.qp - 1) - s) =
        ∑ s ∈ range K.qp, K.momentVal (v + (K.qp - 1 - s)) :=
      sum_congr rfl fun s hs ↦ by
        rw [mem_range] at hs
        rw [(by omega : v + (K.qp - 1) - s = v + (K.qp - 1 - s))]
    have h2 : ∑ s ∈ range K.qp, K.momentVal (v + (K.qp - 1 - s)) =
        ∑ s ∈ range K.qp, K.momentVal (v + s) :=
      sum_range_reflect (fun s ↦ K.momentVal (v + s)) K.qp
    have h3 : ∑ r ∈ range (v + K.qp), K.momentVal r =
        ∑ r ∈ range v, K.momentVal r + ∑ s ∈ range K.qp, K.momentVal (v + s) :=
      sum_range_add K.momentVal v K.qp
    have h4 : ∑ r ∈ range (v + K.qp), K.momentVal r ≤
        ∑ r ∈ range (2 * K.qp - 1), K.momentVal r :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ ↦ Nat.zero_le _
    rw [h1, h2]
    omega
  have hZ : ∑ s ∈ range K.qp, (K.momentVal (v + (K.qp - 1) - s) : ℤ) ≤ (Mmax : ℤ) := by
    exact_mod_cast hN
  have hsum : |∑ s ∈ range K.qp, (K.momentVal (v + (K.qp - 1) - s) : ℤ) * y s| ≤ Mmax * Y := by
    calc |∑ s ∈ range K.qp, (K.momentVal (v + (K.qp - 1) - s) : ℤ) * y s|
        ≤ ∑ s ∈ range K.qp, |(K.momentVal (v + (K.qp - 1) - s) : ℤ) * y s| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ range K.qp, (K.momentVal (v + (K.qp - 1) - s) : ℤ) * Y :=
          sum_le_sum fun s _ ↦ by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hY s) (Int.natCast_nonneg _)
      _ = (∑ s ∈ range K.qp, (K.momentVal (v + (K.qp - 1) - s) : ℤ)) * Y := (sum_mul _ _ _).symm
      _ ≤ Mmax * Y := mul_le_mul_of_nonneg_right hZ hY0
  have hc : |(K.c0 : ℤ) * y v| ≤ K.c0 * Y := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hY v) (Int.natCast_nonneg _)
  obtain ⟨a1, a2⟩ := abs_le.mp hc
  obtain ⟨b1, b2⟩ := abs_le.mp hsum
  unfold uVal
  rw [abs_le]
  constructor <;> linarith

/-- **The convolution of a row with the moment row fits its slots**: the hypothesis `happly` of
`forcingPair_spec` and `hfit` of `zApply_zPack`, for a row with `|y i| ≤ Y`, stored moments whose
sum is at most `Mmax`, and `qp Y (c0 + Mmax) ≤ 2^b` with `b + 1` below the slot width. -/
theorem moment_conv_fits {y : ℕ → ℤ} {Y : ℤ} {b : ℕ} (hY : ∀ i, |y i| ≤ Y)
    (hMsum : ∑ r ∈ range (2 * K.qp - 1), K.momentVal r ≤ Mmax) (hb : b + 1 < K.Wp)
    (hsize : (K.qp : ℤ) * (Y * ((K.c0 : ℤ) + Mmax)) ≤ 2 ^ b) :
    ZFits K.Wp (K.qp + (2 * K.qp - 1)) (zConv K.qp (2 * K.qp - 1) y (momentRowVal K)) := by
  have hc0 : (0 : ℤ) ≤ (K.c0 : ℤ) := Int.natCast_nonneg _
  have hM0 : (0 : ℤ) ≤ (Mmax : ℤ) := Int.natCast_nonneg _
  have hmom : ∀ j < 2 * K.qp - 1, |momentRowVal K j| ≤ (K.c0 : ℤ) + Mmax := fun j hj ↦ by
    have h0 : (0 : ℤ) ≤ (K.momentVal j : ℤ) := Int.natCast_nonneg _
    have h1 : K.momentVal j ≤ Mmax :=
      (single_le_sum (f := K.momentVal) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hj)).trans hMsum
    have h1' : ((K.momentVal j : ℕ) : ℤ) ≤ (Mmax : ℤ) := by exact_mod_cast h1
    unfold momentRowVal
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  exact zFits_of_abs_le hb fun q _ ↦
    (abs_zConv_le (add_nonneg hc0 hM0) (fun i _ ↦ hY i) hmom q).trans hsize

/-- **The product of a forcing row and a moment-weighted row fits its slots**: the hypothesis
`hfit` of `pairEntry_eq`, for rows with `|x i| ≤ X`, `|y i| ≤ Y`, stored moments whose sum is at
most `Mmax`, and `qp X Y (c0 + Mmax) ≤ 2^b` with `b + 1` below the slot width. -/
theorem pair_conv_fits {x y : ℕ → ℤ} {X Y : ℤ} {b : ℕ} (hX : ∀ i, |x i| ≤ X)
    (hY : ∀ i, |y i| ≤ Y) (hMsum : ∑ r ∈ range (2 * K.qp - 1), K.momentVal r ≤ Mmax)
    (hb : b + 1 < K.Wp) (hsize : (K.qp : ℤ) * (X * (Y * ((K.c0 : ℤ) + Mmax))) ≤ 2 ^ b) :
    ZFits K.Wp (K.qp + K.qp) (zConv K.qp K.qp x (K.uVal y)) := by
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY 0)
  have hMsum0 : (0 : ℤ) ≤ (K.c0 : ℤ) + Mmax :=
    add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  exact zFits_of_abs_le hb fun q _ ↦
    (abs_zConv_le (mul_nonneg hY0 hMsum0) (fun i _ ↦ hX i)
      (fun j hj ↦ K.abs_uVal_le hY hMsum hj) q).trans hsize

end LaurentKernel

/-! ### The pairing rows of one field -/

section Pair

variable {K : LaurentKernel} {T : ℕ} {Λ : ForcingLayout} {ρa ρb cb : ℤ} {φ e : Parts}
  {α ε : ℕ → ℕ → ℤ}

/-- **The pairing rows of a field from the sizes of the parts.** For the program `K` of the
pairing (`qp = 4T + 9`, its stored moment row within its slots, the sum of the stored moments at
most `Mmax`), packed parts with entries at most `A` and `B`, words with `|ρa|, |ρb| ≤ R` and
`|cb| ≤ C`, and the closed inequalities

* `(2T+1) A B + 2^(s₁-1) < 2^(Wp-1)` (the convolutions of the parts),
* `(2T+1) A B ≤ P 2^s₁` (the rounded products are at most `P + 1`),
* `2 (8R + 12C)(P + 1) + 2^(s₂-1) < 2^(Wp-1)` (the sums of the two transports),
* `qp · 4 · 2^(gX-1) (c0 + Mmax) ≤ 2^b`, `b + 1 < Wp` (the convolutions with the moment row),

a passed guard `PairRows.ok` gives: the pairing rows are the packed rows of `pairXVal` and of
level 8's applied rows of `pairYVal`, and every entry of the three forcing rows is at most
`2^(gX-1)`. -/
theorem forcingPair_spec_of_sizes {A B R C P : ℤ} {Mmax b : ℕ} (hW : 0 < K.Wp)
    (hq : K.qp = 4 * T + 9) (hlt : K.moment < 2 ^ (K.Wp * (2 * K.qp - 1)))
    (hMsum : ∑ r ∈ range (2 * K.qp - 1), K.momentVal r ≤ Mmax) (hs₁W : Λ.s₁ + 1 ≤ K.Wp)
    (hs₁ : 1 ≤ Λ.s₁) (hs₂W : Λ.s₂ + 1 ≤ K.Wp) (hs₂ : 1 ≤ Λ.s₂)
    (hφ : φ.IsPack K.Wp (2 * T + 1) α) (he : e.IsPack K.Wp (2 * T + 1) ε)
    (hA : ∀ v, ∀ i < 2 * T + 1, |α v i| ≤ A) (hB : ∀ v, ∀ i < 2 * T + 1, |ε v i| ≤ B)
    (hρa : |ρa| ≤ R) (hρb : |ρb| ≤ R) (hcb : |cb| ≤ C)
    (hsize₁ : ((2 * T + 1 : ℕ) : ℤ) * (A * B) + 2 ^ (Λ.s₁ - 1) < 2 ^ (K.Wp - 1))
    (hP : ((2 * T + 1 : ℕ) : ℤ) * (A * B) ≤ P * 2 ^ Λ.s₁)
    (hsize₂ : 2 * ((8 * R + 12 * C) * (P + 1)) + 2 ^ (Λ.s₂ - 1) < 2 ^ (K.Wp - 1))
    (hb : b + 1 < K.Wp)
    (hsize₃ : (K.qp : ℤ) * (4 * 2 ^ (Λ.gX - 1) * ((K.c0 : ℤ) + Mmax)) ≤ 2 ^ b)
    (hok : (forcingPair K.Wp T Λ ρa ρb cb (zMoment K.Wp K.qp K.c0 K.moment) φ e).ok = true) :
    (forcingPair K.Wp T Λ ρa ρb cb (zMoment K.Wp K.qp K.c0 K.moment) φ e).IsPack K
        (pairXVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε)
        (pairYVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε) ∧
      ∀ k < 3, ∀ q, |forcingVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k q| ≤ 2 ^ (Λ.gX - 1) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 0 (by omega))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 (by omega))
  have hsize₁' : ((2 * T + 1 : ℕ) : ℤ) * (B * A) + 2 ^ (Λ.s₁ - 1) < 2 ^ (K.Wp - 1) := by
    rw [mul_comm B A]
    exact hsize₁
  have hP' : ((2 * T + 1 : ℕ) : ℤ) * (B * A) ≤ P * 2 ^ Λ.s₁ := by
    rw [mul_comm B A]
    exact hP
  have hfit := conv_fits_of_abs_le (W := K.Wp) (s := Λ.s₁) hB0 hA hB hsize₁
  have hfit' := conv_fits_of_abs_le (W := K.Wp) (s := Λ.s₁) hA0 hB hA hsize₁'
  -- the rounded products, in both orders, and the rows of the two transports
  have hprod : ∀ v w i, |prodVal (2 * T + 1) Λ.s₁ (α v) (ε w) i| ≤ P + 1 := fun v w i ↦ by
    rw [prodVal]
    exact Ball.abs_zShift_le hs₁ ((abs_zConv_le hB0 (hA v) (hB w) i).trans hP)
  have hprod' : ∀ v w i, |prodVal (2 * T + 1) Λ.s₁ (ε v) (α w) i| ≤ P + 1 := fun v w i ↦ by
    rw [prodVal]
    exact Ball.abs_zShift_le hs₁ ((abs_zConv_le hA0 (hB v) (hA w) i).trans hP')
  have hP0 : 0 ≤ P + 1 := (abs_nonneg _).trans (hprod 0 0 0)
  have hsum : ∀ k < 3, ∀ q < 2 * T + 1 + (2 * T + 1) + 4,
      -2 ^ (K.Wp - 1) ≤ transportVal (2 * T + 1) Λ.s₁ ρa ρb cb α ε k q +
        transportVal (2 * T + 1) Λ.s₁ ρa ρb cb ε α k q ∧
      transportVal (2 * T + 1) Λ.s₁ ρa ρb cb α ε k q +
        transportVal (2 * T + 1) Λ.s₁ ρa ρb cb ε α k q + 2 ^ (Λ.s₂ - 1) < 2 ^ (K.Wp - 1) :=
    fun k _ q _ ↦ sum_fits_of_abs_le (abs_transportVal_le hP0 hρa hρb hcb hprod k q)
      (abs_transportVal_le hP0 hρa hρb hcb hprod' k q) hsize₂
  -- the guard bounds the forcing rows, and with them the rows that meet the moment row
  have hG : ∀ k < 3, ∀ q, |forcingVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k q| ≤
      2 ^ (Λ.gX - 1) := fun k hk q ↦
    abs_forcingVal_le_of_ok hs₁W hs₁ hs₂W hs₂ hφ he hfit hfit' hsum hok hk q
  have hY : ∀ k < 3, ∀ i, |pairYVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k i| ≤
      4 * 2 ^ (Λ.gX - 1) := fun k hk i ↦ by
    rw [pairYVal_eq]
    exact abs_pairYRow_le (by positivity) hG hk i
  exact ⟨forcingPair_spec hW hq hlt hs₁W hs₁ hs₂W hs₂ hφ he hfit hfit' hsum
    (fun k hk ↦ K.moment_conv_fits (hY k hk) hMsum hb hsize₃), hG⟩

end Pair

/-! ### A passed check, from the sizes of the parts -/

/-- **A passed check of a forcing row, from the sizes of the parts.** For the program `KΦ` of the
fields and the program `Kv` of the pairing (same slot width, `qp = 4T + 9`, the stored moment row
within its slots, the sum of the stored moments at most `Mmax`), let the parts of the fields, of
the field `0` of `Kv` and of `first` be packed rows of the entries `α j`, `ε₁`, `ε₀`, with
`|α j| ≤ A`, `|ε₁ + ε₀| ≤ B`, `|ε₀| ≤ B`, the words bounded by `R` and `C`, and the closed
inequalities of `forcingPair_spec_of_sizes` together with
`qp · 2^(gX-1) · 4 · 2^(gX-1) (c0 + Mmax) ≤ 2^b` (the products of a forcing row and a
moment-weighted row). Then a passed check gives:

* the entries `forcingEntryVal` of the rows of the fields against `ε₁ + ε₀` are within `2^r` of
  `2^r` times the stored slots (the hypothesis `hent` of `rowForm_le_of_entries`);
* the trace against `ε₀` is at most `2^r` times its stored slot (`htr` of
  `rowTrace_le_of_entries`);
* every entry of the forcing rows against `ε₁ + ε₀` and against `ε₀` is at most `2^(gX-1)` (the
  field `guard` of `ForcingRowParts`). -/
theorem forcingRowCheck_spec_of_sizes {KΦ Kv : LaurentKernel} {Λ : ForcingLayout}
    {g gv : ℕ → ℕ} {gS gSv : ℕ} {first : Parts} {sb cb : ℤ} {a S : ℕ} {α : ℕ → ℕ → ℕ → ℤ}
    {ε₁ ε₀ : ℕ → ℕ → ℤ} {A B R C P : ℤ} {Mmax b : ℕ} (hWp : 0 < Kv.Wp) (hW : KΦ.W = Kv.Wp)
    (hqT : Kv.qp = 4 * KΦ.T + 9) (hlt : Kv.moment < 2 ^ (Kv.Wp * (2 * Kv.qp - 1)))
    (hMsum : ∑ r ∈ range (2 * Kv.qp - 1), Kv.momentVal r ≤ Mmax) (hs₁W : Λ.s₁ + 1 ≤ Kv.Wp)
    (hs₁ : 1 ≤ Λ.s₁) (hs₂W : Λ.s₂ + 1 ≤ Kv.Wp) (hs₂ : 1 ≤ Λ.s₂)
    (hα : ∀ j < KΦ.F, (KΦ.parts a j).IsPack Kv.Wp (2 * KΦ.T + 1) (α j))
    (hε₁ : (Kv.parts a 0).IsPack Kv.Wp (2 * KΦ.T + 1) ε₁)
    (hε₀ : first.IsPack Kv.Wp (2 * KΦ.T + 1) ε₀)
    (hA : ∀ j < KΦ.F, ∀ v, ∀ i < 2 * KΦ.T + 1, |α j v i| ≤ A)
    (hB : ∀ v, ∀ i < 2 * KΦ.T + 1, |ε₁ v i + ε₀ v i| ≤ B)
    (hB₀ : ∀ v, ∀ i < 2 * KΦ.T + 1, |ε₀ v i| ≤ B)
    (hρa : |zShift 124 (sb * (cb * cb))| ≤ R) (hρb : |zShift 124 (sb * sb * cb)| ≤ R)
    (hcb : |cb| ≤ C)
    (hsize₁ : ((2 * KΦ.T + 1 : ℕ) : ℤ) * (A * B) + 2 ^ (Λ.s₁ - 1) < 2 ^ (Kv.Wp - 1))
    (hP : ((2 * KΦ.T + 1 : ℕ) : ℤ) * (A * B) ≤ P * 2 ^ Λ.s₁)
    (hsize₂ : 2 * ((8 * R + 12 * C) * (P + 1)) + 2 ^ (Λ.s₂ - 1) < 2 ^ (Kv.Wp - 1))
    (hb : b + 1 < Kv.Wp)
    (hsize₃ : (Kv.qp : ℤ) * (4 * 2 ^ (Λ.gX - 1) * ((Kv.c0 : ℤ) + Mmax)) ≤ 2 ^ b)
    (hsize₄ : (Kv.qp : ℤ) *
      (2 ^ (Λ.gX - 1) * (4 * 2 ^ (Λ.gX - 1) * ((Kv.c0 : ℤ) + Mmax))) ≤ 2 ^ b)
    (h : forcingRowCheck KΦ Kv Λ g gv gS gSv first (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) sb cb
      a S = true) :
    (∀ i < KΦ.F, ∀ j < KΦ.F,
      |forcingEntryVal Kv
          (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α i) fun v q ↦ ε₁ v q + ε₀ v q)
          (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α j) fun v q ↦ ε₁ v q + ε₀ v q) -
        2 ^ Λ.r * signedSlot 128 (KΦ.F * i + j) S| ≤ 2 ^ Λ.r) ∧
      ∑ j ∈ range KΦ.F, forcingEntryVal Kv
          (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α j) ε₀)
          (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α j) ε₀) ≤
        2 ^ Λ.r * signedSlot 128 (KΦ.F * KΦ.F) S ∧
      (∀ j < KΦ.F, ∀ k < 3, ∀ q,
        |forcingVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
          (zShift 124 (sb * sb * cb)) cb (α j) (fun v q ↦ ε₁ v q + ε₀ v q) k q| ≤
          2 ^ (Λ.gX - 1)) ∧
      ∀ j < KΦ.F, ∀ k < 3, ∀ q,
        |forcingVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
          (zShift 124 (sb * sb * cb)) cb (α j) ε₀ k q| ≤ 2 ^ (Λ.gX - 1) := by
  obtain ⟨-, -, -, -, hok, -, -⟩ := forcingRowCheck_entries h
  -- the pairing rows of the program are `forcingPair` at the slot width of the pairing
  have hrows : ∀ (e : Parts) (j : ℕ),
      pairRowsOf KΦ Λ (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) sb cb e a j =
        forcingPair Kv.Wp KΦ.T Λ (zShift 124 (sb * (cb * cb))) (zShift 124 (sb * sb * cb)) cb
          (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) (KΦ.parts a j) e := fun e j ↦
    congrArg (fun w ↦ forcingPair w KΦ.T Λ (zShift 124 (sb * (cb * cb)))
      (zShift 124 (sb * sb * cb)) cb (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) (KΦ.parts a j) e) hW
  have hok₁ : ∀ j < KΦ.F, (forcingPair Kv.Wp KΦ.T Λ (zShift 124 (sb * (cb * cb)))
      (zShift 124 (sb * sb * cb)) cb (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) (KΦ.parts a j)
      (Parts.add (Kv.parts a 0) first)).ok = true := fun j hj ↦ by
    rw [← hrows]
    exact (hok j hj).1
  have hok₀ : ∀ j < KΦ.F, (forcingPair Kv.Wp KΦ.T Λ (zShift 124 (sb * (cb * cb)))
      (zShift 124 (sb * sb * cb)) cb (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) (KΦ.parts a j)
      first).ok = true := fun j hj ↦ by
    rw [← hrows]
    exact (hok j hj).2
  -- the pairing rows against the whole odd field and against `first`
  have hpair := fun (j : ℕ) (hj : j < KΦ.F) ↦
    forcingPair_spec_of_sizes hWp hqT hlt hMsum hs₁W hs₁ hs₂W hs₂ (hα j hj) (hε₁.add hε₀)
      (hA j hj) hB hρa hρb hcb hsize₁ hP hsize₂ hb hsize₃ (hok₁ j hj)
  have hpair₀ := fun (j : ℕ) (hj : j < KΦ.F) ↦
    forcingPair_spec_of_sizes hWp hqT hlt hMsum hs₁W hs₁ hs₂W hs₂ (hα j hj) hε₀
      (hA j hj) hB₀ hρa hρb hcb hsize₁ hP hsize₂ hb hsize₃ (hok₀ j hj)
  -- the products of a forcing row and a moment-weighted row
  have hfitE : ∀ ε : ℕ → ℕ → ℤ,
      (∀ j < KΦ.F, ∀ k < 3, ∀ q,
        |forcingVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
          (zShift 124 (sb * sb * cb)) cb (α j) ε k q| ≤ 2 ^ (Λ.gX - 1)) →
      ∀ i < KΦ.F, ∀ j < KΦ.F, ∀ k < 3, ZFits Kv.Wp (Kv.qp + Kv.qp)
        (zConv Kv.qp Kv.qp
          (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α i) ε k)
          (Kv.uVal (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α j) ε k))) := fun ε hGε i hi j hj k hk ↦
    Kv.pair_conv_fits (fun q ↦ abs_shiftRow_le (by positivity) (hGε i hi k hk) 2 q)
      (fun q ↦ by
        rw [pairYVal_eq]
        exact abs_pairYRow_le (by positivity) (hGε j hj) hk q) hMsum hb hsize₄
  have hG := fun (j : ℕ) (hj : j < KΦ.F) ↦ (hpair j hj).2
  have hG₀ := fun (j : ℕ) (hj : j < KΦ.F) ↦ (hpair₀ j hj).2
  obtain ⟨hent, htr⟩ := forcingRowCheck_spec hWp hW (by omega) h
    (fun j hj ↦ by
      rw [hrows]
      exact (hpair j hj).1)
    (fun j hj ↦ by
      rw [hrows]
      exact (hpair₀ j hj).1)
    (hfitE _ hG) (fun j hj k hk ↦ hfitE _ hG₀ j hj j hj k hk) hqT
  exact ⟨hent, htr, hG, hG₀⟩

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
