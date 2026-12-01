/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.NodeIntegral

/-!
# The rounding errors of a node of the Gram kernel

The kernel pairs the frame components `ψ^a_I` of one field with the rows `h_I` and `h^π_I` of
another (`pairOf`): the rational part is `∑_I ∑_q ψ^a_I(q) h_I(198 - q)`
(`pairRat_uCoeff_vCoeff`), with `h_I = ∑_J N_IJ ∗ ψ^b_J` rounded to `2 ^ (-48)` (`hModel_eq`),
`N_IJ` the product of the rounded part of `M_IJ` with the rounded moment row, rounded to
`2 ^ (-48)` (`nModel_eq`), and similarly for the part multiplying `π / 2` (`npModel_eq`). Each
rounding moves a slot by at most half a unit, and these errors propagate through the sums with
the weights `∑ |ψ^a|`, `∑ |ψ^b|` and `∑ |M|` (`abs_hRat_sub_le`, `abs_hPi_sub_le`). With the
identity of the pairing (`nodePairing_eq_forms`) this bounds the distance of the kernel value
`R / 2 ^ 104 + (π / 2) P / 2 ^ 104` to the pairing `nodePairing` by `gramNodeErr α β γ`
(`abs_pairOf_sub_le`, `abs_pairModel_sub_le`), where `α`, `β` bound the sums `∑_I ∑_q |ψ_I(q)|`
of the two field rows and `γ` the sums `∑_x |P_s(x)|` of the doubled entry rows. The parts of
the field rows that are not two-sided enter only through a product of two such parts, each at
most half a unit per slot. The largest term is `3 α β γ ^ 2 / 2 ^ 49`, the rounding of the
moments weighted by `∑ |M| ≤ 3 γ ^ 2`; `gramNodeErr_le` gives a simple upper bound.

The moment row of the kernel is within half a unit of the moments
(`abs_momentFixed48_sub_le`), and a row rounded half up from an exactly two-sided row is within
one unit of its reflection (`abs_zShift_reflect_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics

/-! ### The kernel rows as sums -/

/-- The rational part and the part multiplying `π / 2` of the pairing of the field rows `pa`,
`pb` computed by the kernel. -/
def pairOf (Qc : Fin 6 → ℕ → ℤ) (μc : ℕ → ℤ) (pa pb : Fin 3 → ℕ → ℤ) : ℤ × ℤ :=
  (pairRat (uCoeff pa) (vCoeff (hModel (nModel Qc μc) pb) (hModel (npModel Qc) pb)),
    pairPi (uCoeff pa) (vCoeff (hModel (nModel Qc μc) pb) (hModel (npModel Qc) pb)))

/-- The node model pairs its two synthesized field rows by the same rational and `π/2` coefficient
contractions as `pairOf`; no row bounds or guards are needed for this identification. -/
theorem pairModel_eq_pairOf (D : GramData) (row0 row1 : ℕ) (cwOf A0Of A1Of : ModeGroup → ℕ → ℤ)
    (Qc : Fin 6 → ℕ → ℤ) (μc : ℕ → ℤ) (a b : ℕ) :
    pairModel D row0 row1 cwOf A0Of A1Of Qc μc a b =
      pairOf Qc μc (psiModel D row0 row1 cwOf A0Of A1Of a)
        (psiModel D row0 row1 cwOf A0Of A1Of b) := rfl

/-- When every index of the second row can pair with a first-row index at output `q`, the
convolution is a single sum over that second row. The inequalities exclude both truncated ends. -/
theorem zConv_eq_sum_snd {n m q : ℕ} (c d : ℕ → ℤ) (hm : m ≤ q + 1) (hq : q < n) :
    zConv n m c d q = ∑ j ∈ range m, c (q - j) * d j := by
  unfold zConv
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  have hcond : ∀ i, (i + j = q) ↔ (q - j = i) := fun i ↦ by omega
  simp only [hcond]
  rw [sum_ite_eq (range n) (q - j) (fun i ↦ c i * d j), ite_eq_left (mem_range.mpr (by omega))]

section Blocks

variable (pa hc hpc : Fin 3 → ℕ → ℤ) {q : ℕ}

/-- Positions below 199 in the forward field packing hold component 0 without reversal. -/
theorem uCoeff_block0 (hq : q < 199) : uCoeff pa q = pa 0 q := by
  unfold uCoeff; rw [ite_eq_left hq]

/-- The second 199-slot block of the forward field packing holds component 1 without reversal. -/
theorem uCoeff_block1 (hq : q < 199) : uCoeff pa (199 + q) = pa 1 q := by
  unfold uCoeff; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The third 199-slot block of the forward field packing holds component 2 without reversal. -/
theorem uCoeff_block2 (hq : q < 199) : uCoeff pa (199 + 199 + q) = pa 2 q := by
  unfold uCoeff
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show 199 + 199 + q - 398 = q by omega]

/-- At the rational pairing target 596, the component-0 block pairs position `q < 199` with position
`198-q` of its contracted row. -/
theorem vCoeff_rat0 (hq : q < 199) : vCoeff hc hpc (596 - q) = hc 0 (198 - q) := by
  unfold vCoeff
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 596 - q - 398 = 198 - q by omega]

/-- At the rational pairing target 596, the component-1 block pairs position `q < 199` with position
`198-q` of its contracted row. -/
theorem vCoeff_rat1 (hq : q < 199) : vCoeff hc hpc (596 - (199 + q)) = hc 1 (198 - q) := by
  unfold vCoeff
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show 596 - (199 + q) - 199 = 198 - q by omega]

/-- At the rational pairing target 596, the component-2 block pairs position `q < 199` with position
`198-q` of its contracted row. -/
theorem vCoeff_rat2 (hq : q < 199) : vCoeff hc hpc (596 - (199 + 199 + q)) = hc 2 (198 - q) := by
  unfold vCoeff
  rw [ite_eq_left (by omega), show 596 - (199 + 199 + q) = 198 - q by omega]

/-- At the `π/2` pairing target 1790, component 0 selects its reversed contracted row above the
separating gap. -/
theorem vCoeff_pi0 (hq : q < 199) : vCoeff hc hpc (1790 - q) = hpc 0 (198 - q) := by
  unfold vCoeff
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show 1790 - q - 1592 = 198 - q by omega]

/-- At the `π/2` pairing target 1790, component 1 selects its reversed contracted row above the
separating gap. -/
theorem vCoeff_pi1 (hq : q < 199) : vCoeff hc hpc (1790 - (199 + q)) = hpc 1 (198 - q) := by
  unfold vCoeff
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 1790 - (199 + q) - 1393 = 198 - q by omega]

/-- At the `π/2` pairing target 1790, component 2 selects its reversed contracted row above the
separating gap. -/
theorem vCoeff_pi2 (hq : q < 199) :
    vCoeff hc hpc (1790 - (199 + 199 + q)) = hpc 2 (198 - q) := by
  unfold vCoeff
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega),
    show 1790 - (199 + 199 + q) - 1194 = 198 - q by omega]

end Blocks

/-- The rational part of the pairing is `∑_I ∑_q ψ_I(q) h_I(198 - q)`. -/
theorem pairRat_uCoeff_vCoeff (pa hc hpc : Fin 3 → ℕ → ℤ) :
    pairRat (uCoeff pa) (vCoeff hc hpc) =
      ∑ I : Fin 3, ∑ q ∈ range 199, pa I q * hc I (198 - q) := by
  rw [pairRat_def, zConv_eq_sum_fst _ _ (by norm_num) (by norm_num),
    show (597 : ℕ) = 199 + 199 + 199 from rfl, sum_range_add, sum_range_add, Fin.sum_univ_three]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine sum_congr rfl fun q hq ↦ ?_ <;>
    rw [mem_range] at hq
  · rw [uCoeff_block0 pa hq, vCoeff_rat0 hc hpc hq]
  · rw [uCoeff_block1 pa hq, vCoeff_rat1 hc hpc hq]
  · rw [uCoeff_block2 pa hq, vCoeff_rat2 hc hpc hq]

/-- The part of the pairing multiplying `π / 2` is `∑_I ∑_q ψ_I(q) h^π_I(198 - q)`. -/
theorem pairPi_uCoeff_vCoeff (pa hc hpc : Fin 3 → ℕ → ℤ) :
    pairPi (uCoeff pa) (vCoeff hc hpc) =
      ∑ I : Fin 3, ∑ q ∈ range 199, pa I q * hpc I (198 - q) := by
  rw [pairPi_def, zConv_eq_sum_fst _ _ (by norm_num) (by norm_num),
    show (597 : ℕ) = 199 + 199 + 199 from rfl, sum_range_add, sum_range_add, Fin.sum_univ_three]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine sum_congr rfl fun q hq ↦ ?_ <;>
    rw [mem_range] at hq
  · rw [uCoeff_block0 pa hq, vCoeff_pi0 hc hpc hq]
  · rw [uCoeff_block1 pa hq, vCoeff_pi1 hc hpc hq]
  · rw [uCoeff_block2 pa hq, vCoeff_pi2 hc hpc hq]

/-- A contracted field coefficient below slot 199 is the sum over three components and 199 field
positions, taken from matrix position `198+r-n` and rounded by 56 bits. -/
theorem hModel_eq (nc : Fin 3 → Fin 3 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (I : Fin 3) {r : ℕ}
    (hr : r < 199) :
    hModel nc pc I r = zShift 56 (∑ J : Fin 3, ∑ n ∈ range 199, nc I J (198 + r - n) * pc J n) := by
  unfold hModel hCoeff
  have h : ∀ J : Fin 3, zConv 397 199 (nc I J) (pc J) (198 + r) =
      ∑ n ∈ range 199, nc I J (198 + r - n) * pc J n := fun J ↦
    zConv_eq_sum_snd _ _ (by omega) (by omega)
  rw [ite_eq_left hr]
  simp only [h]

/-- A rational matrix coefficient below slot 397 contracts the 1,201 product coefficients with the
moment row at offset 1200, applies the triple-product sign and rounds by 56 bits. -/
theorem nModel_eq (Qc : Fin 6 → ℕ → ℤ) (μc : ℕ → ℤ) (I J : Fin 3) {y : ℕ} (hy : y < 397) :
    nModel Qc μc I J y = zShift 56 (tripleSign I J (ratType I J) *
      ∑ l ∈ range 1201, mModel Qc (ratType I J) I J l * μc (1200 + y - l)) := by
  unfold nModel nRatCoeff
  rw [ite_eq_left hy, zConv_eq_sum_fst _ _ (by omega) (by omega)]

/-- A `π/2` matrix coefficient below slot 397 is the signed difference of product coefficients two
positions apart, rounded from 56 to 48 fractional bits. -/
theorem npModel_eq (Qc : Fin 6 → ℕ → ℤ) (I J : Fin 3) {y : ℕ} (hy : y < 397) :
    npModel Qc I J y = zShift 8 (tripleSign I J (!ratType I J) *
      (mModel Qc (!ratType I J) I J (403 + y) - mModel Qc (!ratType I J) I J (401 + y))) := by
  unfold npModel nPiCoeff
  rw [ite_eq_left hy]

/-! ### Rounding and weighted sums -/

/-- Rounding from the grid `2 ^ (-G)` to `2 ^ (-k)`, `G = g + k`, moves by at most half a unit. -/
theorem abs_zShift_scaled_sub_le (g k G E : ℕ) (hg : 1 ≤ g) (hG : g + k = G) (hE : k + 1 = E)
    (c : ℤ) : |(zShift g c : ℝ) / 2 ^ k - (c : ℝ) / 2 ^ G| ≤ 1 / 2 ^ E := by
  have e : zShift g c = roundShift g c := by
    rw [zShift_eq, roundShift, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h := abs_roundShift_sub_le g hg c
  rw [← e] at h
  subst hG hE
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have heq : (zShift g c : ℝ) / 2 ^ k - (c : ℝ) / 2 ^ (g + k) =
      ((zShift g c : ℝ) - c / 2 ^ g) / 2 ^ k := by
    rw [pow_add]; field_simp
  rw [heq, abs_div, abs_of_pos hk]
  calc _ ≤ (1 / 2) / 2 ^ k := div_le_div_of_nonneg_right h hk.le
    _ = 1 / 2 ^ (k + 1) := by rw [pow_succ]; field_simp

/-- A weighted double sum moves by at most the weight times the bound on the moves. -/
theorem abs_sum_sum_mul_sub_le {ι : Type*} [Fintype ι] (L : ℕ) (w X Y : ι → ℕ → ℝ) {W e : ℝ}
    (hW : ∑ i, ∑ q ∈ range L, |w i q| ≤ W) (he : 0 ≤ e)
    (h : ∀ i, ∀ q < L, |X i q - Y i q| ≤ e) :
    |∑ i, ∑ q ∈ range L, w i q * X i q - ∑ i, ∑ q ∈ range L, w i q * Y i q| ≤ W * e := by
  have h1 : ∑ i, ∑ q ∈ range L, w i q * X i q - ∑ i, ∑ q ∈ range L, w i q * Y i q =
      ∑ i, ∑ q ∈ range L, w i q * (X i q - Y i q) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun q _ ↦ by ring
  rw [h1]
  calc _ ≤ ∑ i, |∑ q ∈ range L, w i q * (X i q - Y i q)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ q ∈ range L, |w i q| * e := sum_le_sum fun i _ ↦
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i q (mem_range.mp hq)) (abs_nonneg _))
    _ = (∑ i, ∑ q ∈ range L, |w i q|) * e := by rw [sum_mul]; simp_rw [sum_mul]
    _ ≤ W * e := mul_le_mul_of_nonneg_right hW he

/-! ### The moments and the rows of `M` -/

section Bounds

variable {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}

/-- A half-unit bound on 48-bit moment numerators becomes a `2^-49` error after normalization,
through all 1,597 positions of the moment window. -/
theorem abs_moment_sub_le
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    {k : ℕ} (hk : k < 1597) : |(μc k : ℝ) / 2 ^ 48 - nodeMoment k| ≤ 1 / 2 ^ 49 := by
  have h := hμ k hk
  have e : (μc k : ℝ) / 2 ^ 48 - nodeMoment k =
      ((μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)) / 2 ^ 48 := by
    unfold nodeMoment; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
  calc _ ≤ (1 / 2) / 2 ^ 48 := div_le_div_of_nonneg_right h (by positivity)
    _ = 1 / 2 ^ 49 := by norm_num

/-- Normalized rounded cosine moments have magnitude at most `2 + 2^-49`: the exact moments are
bounded by two and numerator rounding contributes half a unit. -/
theorem abs_moment_le
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    {k : ℕ} (hk : k < 1597) : |(μc k : ℝ) / 2 ^ 48| ≤ 2 + 1 / 2 ^ 49 := by
  have h1 := abs_moment_sub_le hμ hk
  have h2 : |nodeMoment k| ≤ 2 := abs_trigMoment_le _ _
  have := abs_sub_abs_le_abs_sub ((μc k : ℝ) / 2 ^ 48) (nodeMoment k)
  linarith

/-- The absolute sum of any initial part of a finite convolution is bounded by the product of the
absolute sums of its inputs. Dropping output positions only improves the bound. -/
theorem sum_abs_zConv_le (n m L : ℕ) (c d : ℕ → ℤ) :
    ∑ x ∈ range L, |zConv n m c d x| ≤ (∑ i ∈ range n, |c i|) * ∑ j ∈ range m, |d j| := by
  calc ∑ x ∈ range L, |zConv n m c d x| ≤ ∑ x ∈ range L, ∑ i ∈ range n, ∑ j ∈ range m,
        (if i + j = x then |c i| * |d j| else 0) := sum_le_sum fun x _ ↦ by
          unfold zConv
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_))
          split_ifs <;> simp [abs_mul]
    _ = ∑ i ∈ range n, ∑ j ∈ range m, ∑ x ∈ range L,
        (if i + j = x then |c i| * |d j| else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range m, |c i| * |d j| := sum_le_sum fun i _ ↦ sum_le_sum
        fun j _ ↦ by
          rw [sum_ite_eq]
          split_ifs
          · exact le_rfl
          · positivity
    _ = _ := by rw [sum_mul_sum]

/-- The absolute sum of a matrix-product coefficient row is bounded by the sum of the three products
of entry-row absolute sums. Selecting a trigonometric type and inserting signs cannot increase
this estimate. -/
theorem sum_abs_mCoeff_le (Qc : Fin 6 → ℕ → ℤ) (I J : Fin 3) (τ : Bool) (L : ℕ) :
    ∑ x ∈ range L, |mCoeff Qc I J τ x| ≤ ∑ i : Fin 3,
      (∑ y ∈ range 601, |Qc (compensationSlot i I) y|) *
        ∑ y ∈ range 601, |Qc (compensationSlot i J) y| := by
  calc _ ≤ ∑ x ∈ range L, ∑ i : Fin 3,
        |zConv 601 601 (Qc (compensationSlot i I)) (Qc (compensationSlot i J)) x| :=
        sum_le_sum fun x _ ↦ by
          unfold mCoeff
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
          split_ifs
          · rw [abs_mul, abs_zSign, one_mul]
          · simp
    _ = ∑ i : Fin 3, ∑ x ∈ range L,
        |zConv 601 601 (Qc (compensationSlot i I)) (Qc (compensationSlot i J)) x| := sum_comm
    _ ≤ _ := sum_le_sum fun i _ ↦ sum_abs_zConv_le _ _ _ _ _

/-- The parts of `M_IJ` have `∑_l |M_l| ≤ 3 γ ^ 2` when `∑_x |P_s(x)| ≤ γ` for every entry. -/
theorem sum_abs_mReal_le {γ : ℝ} (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52)
    (τ : Bool) (I J : Fin 3) : ∑ l ∈ range 1201, |mReal Qc τ I J l| ≤ 3 * γ ^ 2 := by
  have h1 := sum_abs_mCoeff_le Qc I J τ 1201
  have h2 : (∑ l ∈ range 1201, |(mCoeff Qc I J τ l : ℝ)|) ≤ ∑ i : Fin 3,
      (∑ y ∈ range 601, |(Qc (compensationSlot i I) y : ℝ)|) *
        ∑ y ∈ range 601, |(Qc (compensationSlot i J) y : ℝ)| := by
    exact_mod_cast h1
  have hγ0 : 0 ≤ γ * 2 ^ 52 := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hγ 0)
  have h3 : ∀ i : Fin 3, (∑ y ∈ range 601, |(Qc (compensationSlot i I) y : ℝ)|) *
      ∑ y ∈ range 601, |(Qc (compensationSlot i J) y : ℝ)| ≤ (γ * 2 ^ 52) * (γ * 2 ^ 52) :=
    fun i ↦ mul_le_mul (hγ _) (hγ _) (sum_nonneg fun _ _ ↦ abs_nonneg _) hγ0
  have h4 : ∑ l ∈ range 1201, |mReal Qc τ I J l| =
      (∑ l ∈ range 1201, |(mCoeff Qc I J τ l : ℝ)|) / 2 ^ 104 := by
    unfold mReal
    rw [sum_div]
    exact sum_congr rfl fun l _ ↦ by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 104)]
  rw [h4, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h2
    _ ≤ ∑ _i : Fin 3, (γ * 2 ^ 52) * (γ * 2 ^ 52) := sum_le_sum fun i _ ↦ h3 i
    _ = 3 * γ ^ 2 * 2 ^ 104 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Rounding exact entry products from 104 to 56 fractional bits contributes at most `2^-57` per
normalized matrix coefficient. -/
theorem abs_mModel_sub_mReal_le (Qc : Fin 6 → ℕ → ℤ) (τ : Bool) (I J : Fin 3) (l : ℕ) :
    |(mModel Qc τ I J l : ℝ) / 2 ^ 56 - mReal Qc τ I J l| ≤ 1 / 2 ^ 57 := by
  unfold mModel mReal
  exact abs_zShift_scaled_sub_le 48 56 104 57 (by norm_num) rfl rfl _

/-! ### The rows `h` -/

/-- Rounding the rows `h`. -/
theorem abs_hModel_sub_le (nc : Fin 3 → Fin 3 → ℕ → ℤ) (pb : Fin 3 → ℕ → ℤ) (I : Fin 3)
    {q : ℕ} (hq : q < 199) :
    |(hModel nc pb I (198 - q) : ℝ) / 2 ^ 48 -
      ∑ J : Fin 3, ∑ n ∈ range 199, fieldReal pb J n * ((nc I J (396 - q - n) : ℝ) / 2 ^ 48)| ≤
        1 / 2 ^ 49 := by
  rw [hModel_eq nc pb I (by omega : 198 - q < 199)]
  have h := abs_zShift_scaled_sub_le 56 48 104 49 (by norm_num) rfl rfl
    (∑ J : Fin 3, ∑ n ∈ range 199, nc I J (198 + (198 - q) - n) * pb J n)
  have e : ∑ J : Fin 3, ∑ n ∈ range 199, fieldReal pb J n * ((nc I J (396 - q - n) : ℝ) / 2 ^ 48) =
      ((∑ J : Fin 3, ∑ n ∈ range 199, nc I J (198 + (198 - q) - n) * pb J n : ℤ) : ℝ) /
        2 ^ 104 := by
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun J _ ↦ ?_
    rw [sum_div]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [mem_range] at hn
    rw [show 198 + (198 - q) - n = 396 - q - n by omega]
    unfold fieldReal
    ring
  rw [e]
  exact h

/-- Rounding the rational kernel rows `N`. -/
theorem abs_nModel_sub_le (Qc : Fin 6 → ℕ → ℤ) (μc : ℕ → ℤ) (I J : Fin 3) {q n : ℕ}
    (hq : q < 199) (hn : n < 199) :
    |(nModel Qc μc I J (396 - q - n) : ℝ) / 2 ^ 48 - (tripleSign I J (ratType I J) : ℝ) *
      ∑ l ∈ range 1201, (mModel Qc (ratType I J) I J l : ℝ) / 2 ^ 56 *
        ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48)| ≤ 1 / 2 ^ 49 := by
  rw [nModel_eq Qc μc I J (by omega : 396 - q - n < 397)]
  have h := abs_zShift_scaled_sub_le 56 48 104 49 (by norm_num) rfl rfl
    (tripleSign I J (ratType I J) *
      ∑ l ∈ range 1201, mModel Qc (ratType I J) I J l * μc (1200 + (396 - q - n) - l))
  have e : (tripleSign I J (ratType I J) : ℝ) * ∑ l ∈ range 1201,
      (mModel Qc (ratType I J) I J l : ℝ) / 2 ^ 56 * ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48) =
      ((tripleSign I J (ratType I J) * ∑ l ∈ range 1201,
        mModel Qc (ratType I J) I J l * μc (1200 + (396 - q - n) - l) : ℤ) : ℝ) / 2 ^ 104 := by
    push_cast
    rw [mul_div_assoc, sum_div]
    refine congrArg _ (sum_congr rfl fun l hl ↦ ?_)
    rw [mem_range] at hl
    rw [show 1200 + (396 - q - n) - l = 1596 - q - n - l by omega]
    ring
  rw [e]
  exact h

/-- Rounding the kernel rows `N^π`. -/
theorem abs_npModel_sub_le (Qc : Fin 6 → ℕ → ℤ) (I J : Fin 3) {q n : ℕ} (hq : q < 199)
    (hn : n < 199) :
    |(npModel Qc I J (396 - q - n) : ℝ) / 2 ^ 48 - (tripleSign I J (!ratType I J) : ℝ) *
      ((mModel Qc (!ratType I J) I J (799 - q - n) : ℝ) / 2 ^ 56 -
        (mModel Qc (!ratType I J) I J (797 - q - n) : ℝ) / 2 ^ 56)| ≤ 1 / 2 ^ 49 := by
  rw [npModel_eq Qc I J (by omega : 396 - q - n < 397)]
  have h := abs_zShift_scaled_sub_le 8 48 56 49 (by norm_num) rfl rfl
    (tripleSign I J (!ratType I J) * (mModel Qc (!ratType I J) I J (403 + (396 - q - n)) -
      mModel Qc (!ratType I J) I J (401 + (396 - q - n))))
  rw [show 403 + (396 - q - n) = 799 - q - n by omega,
    show 401 + (396 - q - n) = 797 - q - n by omega] at h ⊢
  have e : (tripleSign I J (!ratType I J) : ℝ) *
      ((mModel Qc (!ratType I J) I J (799 - q - n) : ℝ) / 2 ^ 56 -
        (mModel Qc (!ratType I J) I J (797 - q - n) : ℝ) / 2 ^ 56) =
      ((tripleSign I J (!ratType I J) * (mModel Qc (!ratType I J) I J (799 - q - n) -
        mModel Qc (!ratType I J) I J (797 - q - n)) : ℤ) : ℝ) / 2 ^ 56 := by
    push_cast
    ring
  rw [e]
  exact h

end Bounds

/-! ### The error chains of the rows `h` -/

section Chains

variable {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}

/-- Replacing all 1,201 rounded product coefficients in a moment contraction by their exact values
costs at most their count times the half-unit product error and the rounded-moment magnitude
bound. -/
theorem abs_mRound_sum_sub_le
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (I J : Fin 3) (τ : Bool) (q n : ℕ) :
    |(tripleSign I J τ : ℝ) * ∑ l ∈ range 1201,
        (mModel Qc τ I J l : ℝ) / 2 ^ 56 * ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48) -
      (tripleSign I J τ : ℝ) * ∑ l ∈ range 1201,
        mReal Qc τ I J l * ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48)| ≤
      1201 * (2 + 1 / 2 ^ 49) / 2 ^ 57 := by
  rw [← mul_sub, abs_mul, abs_tripleSign_real, one_mul, ← sum_sub_distrib]
  calc _ ≤ ∑ l ∈ range 1201, |(mModel Qc τ I J l : ℝ) / 2 ^ 56 *
        ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48) -
          mReal Qc τ I J l * ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ range 1201, 1 / 2 ^ 57 * (2 + 1 / 2 ^ 49) := sum_le_sum fun l _ ↦ by
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (abs_mModel_sub_mReal_le Qc τ I J l) (abs_moment_le hμ (by omega))
          (abs_nonneg _) (by positivity)
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

/-- Replacing rounded moments by exact moments in a matrix contraction costs at most `M * 2^-49`,
where `M` bounds the absolute sum of the exact matrix coefficients. -/
theorem abs_moment_sum_sub_le
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    {M : ℝ} (hM : ∀ τ I J, ∑ l ∈ range 1201, |mReal Qc τ I J l| ≤ M) (I J : Fin 3) (τ : Bool)
    (q n : ℕ) :
    |(tripleSign I J τ : ℝ) * ∑ l ∈ range 1201,
        mReal Qc τ I J l * ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48) -
      (tripleSign I J τ : ℝ) * ∑ l ∈ range 1201,
        mReal Qc τ I J l * nodeMoment (1596 - q - n - l)| ≤ M / 2 ^ 49 := by
  rw [← mul_sub, abs_mul, abs_tripleSign_real, one_mul, ← sum_sub_distrib]
  calc _ ≤ ∑ l ∈ range 1201, |mReal Qc τ I J l * ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48) -
        mReal Qc τ I J l * nodeMoment (1596 - q - n - l)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ range 1201, |mReal Qc τ I J l| * (1 / 2 ^ 49) := sum_le_sum fun l _ ↦ by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_moment_sub_le hμ (by omega)) (abs_nonneg _)
    _ = (∑ l ∈ range 1201, |mReal Qc τ I J l|) / 2 ^ 49 := by rw [← sum_mul]; ring
    _ ≤ M / 2 ^ 49 := div_le_div_of_nonneg_right (hM τ I J) (by positivity)

/-- The difference of two rounded matrix coefficients differs from the corresponding exact
difference by at most two half-units at 56-bit precision, uniformly in the two indices. -/
theorem abs_mRound_pi_sub_le (Qc : Fin 6 → ℕ → ℤ) (I J : Fin 3) (τ : Bool) (A B : ℕ) :
    |(tripleSign I J τ : ℝ) *
        ((mModel Qc τ I J A : ℝ) / 2 ^ 56 - (mModel Qc τ I J B : ℝ) / 2 ^ 56) -
      (tripleSign I J τ : ℝ) * (mReal Qc τ I J A - mReal Qc τ I J B)| ≤ 2 / 2 ^ 57 := by
  rw [← mul_sub, abs_mul, abs_tripleSign_real, one_mul]
  have h1 := abs_mModel_sub_mReal_le Qc τ I J A
  have h2 := abs_mModel_sub_mReal_le Qc τ I J B
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The rational rows `h`.** The kernel row `h_I` at slot `198 - q` is within
`2 ^ (-49) + β (2 ^ (-49) + 1201 (2 + 2 ^ (-49)) 2 ^ (-57) + M 2 ^ (-49))` of the exact
`∑_J ∑_n ψ^b_J(n) N_IJ`, `N_IJ` from the exact parts of `M` and the exact moments. -/
theorem abs_hRat_sub_le
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    {pb : Fin 3 → ℕ → ℤ} {β M : ℝ} (hβ : ∑ J : Fin 3, ∑ n ∈ range 199, |fieldReal pb J n| ≤ β)
    (hM : ∀ τ I J, ∑ l ∈ range 1201, |mReal Qc τ I J l| ≤ M) (I : Fin 3) {q : ℕ}
    (hq : q < 199) :
    |(hModel (nModel Qc μc) pb I (198 - q) : ℝ) / 2 ^ 48 -
      ∑ J : Fin 3, ∑ n ∈ range 199, fieldReal pb J n * ((tripleSign I J (ratType I J) : ℝ) *
        ∑ l ∈ range 1201, mReal Qc (ratType I J) I J l * nodeMoment (1596 - q - n - l))| ≤
      1 / 2 ^ 49 + β * (1 / 2 ^ 49 + 1201 * (2 + 1 / 2 ^ 49) / 2 ^ 57 + M / 2 ^ 49) := by
  have hM0 : 0 ≤ M := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hM true 0 0)
  have h1 := abs_hModel_sub_le (nModel Qc μc) pb I hq
  have h2 := abs_sum_sum_mul_sub_le 199 (fieldReal pb)
    (fun J n ↦ (nModel Qc μc I J (396 - q - n) : ℝ) / 2 ^ 48)
    (fun J n ↦ (tripleSign I J (ratType I J) : ℝ) * ∑ l ∈ range 1201,
      (mModel Qc (ratType I J) I J l : ℝ) / 2 ^ 56 * ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48))
    hβ (by positivity) fun J n hn ↦ abs_nModel_sub_le Qc μc I J hq hn
  have h3 := abs_sum_sum_mul_sub_le 199 (fieldReal pb)
    (fun J n ↦ (tripleSign I J (ratType I J) : ℝ) * ∑ l ∈ range 1201,
      (mModel Qc (ratType I J) I J l : ℝ) / 2 ^ 56 * ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48))
    (fun J n ↦ (tripleSign I J (ratType I J) : ℝ) * ∑ l ∈ range 1201,
      mReal Qc (ratType I J) I J l * ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48))
    hβ (by positivity) fun J n _ ↦ abs_mRound_sum_sub_le hμ I J (ratType I J) q n
  have h4 := abs_sum_sum_mul_sub_le 199 (fieldReal pb)
    (fun J n ↦ (tripleSign I J (ratType I J) : ℝ) * ∑ l ∈ range 1201,
      mReal Qc (ratType I J) I J l * ((μc (1596 - q - n - l) : ℝ) / 2 ^ 48))
    (fun J n ↦ (tripleSign I J (ratType I J) : ℝ) * ∑ l ∈ range 1201,
      mReal Qc (ratType I J) I J l * nodeMoment (1596 - q - n - l))
    hβ (div_nonneg hM0 (by positivity)) fun J n _ ↦ abs_moment_sum_sub_le hμ hM I J _ q n
  beta_reduce at h2 h3 h4
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- **The rows `h^π`.** -/
theorem abs_hPi_sub_le {pb : Fin 3 → ℕ → ℤ} {β : ℝ}
    (hβ : ∑ J : Fin 3, ∑ n ∈ range 199, |fieldReal pb J n| ≤ β) (I : Fin 3) {q : ℕ}
    (hq : q < 199) :
    |(hModel (npModel Qc) pb I (198 - q) : ℝ) / 2 ^ 48 -
      ∑ J : Fin 3, ∑ n ∈ range 199, fieldReal pb J n * ((tripleSign I J (!ratType I J) : ℝ) *
        (mReal Qc (!ratType I J) I J (799 - q - n) - mReal Qc (!ratType I J) I J (797 - q - n)))| ≤
      1 / 2 ^ 49 + β * (1 / 2 ^ 49 + 2 / 2 ^ 57) := by
  have h1 := abs_hModel_sub_le (npModel Qc) pb I hq
  have h2 := abs_sum_sum_mul_sub_le 199 (fieldReal pb)
    (fun J n ↦ (npModel Qc I J (396 - q - n) : ℝ) / 2 ^ 48)
    (fun J n ↦ (tripleSign I J (!ratType I J) : ℝ) *
      ((mModel Qc (!ratType I J) I J (799 - q - n) : ℝ) / 2 ^ 56 -
        (mModel Qc (!ratType I J) I J (797 - q - n) : ℝ) / 2 ^ 56))
    hβ (by positivity) fun J n hn ↦ abs_npModel_sub_le Qc I J hq hn
  have h3 := abs_sum_sum_mul_sub_le 199 (fieldReal pb)
    (fun J n ↦ (tripleSign I J (!ratType I J) : ℝ) *
      ((mModel Qc (!ratType I J) I J (799 - q - n) : ℝ) / 2 ^ 56 -
        (mModel Qc (!ratType I J) I J (797 - q - n) : ℝ) / 2 ^ 56))
    (fun J n ↦ (tripleSign I J (!ratType I J) : ℝ) *
      (mReal Qc (!ratType I J) I J (799 - q - n) - mReal Qc (!ratType I J) I J (797 - q - n)))
    hβ (by positivity) fun J n _ ↦ abs_mRound_pi_sub_le Qc I J _ _ _
  beta_reduce at h2 h3
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Chains

/-! ### The pairing -/

section Pairing

variable {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}

/-- The nine rational component pairings can be organized as a contraction against the first field
row. This exposes the absolute-sum weight used to propagate the contracted-row error. -/
theorem sum_rat_rearrange (a b : Fin 3 → ℕ → ℝ) (σ : Fin 3 → Fin 3 → ℝ)
    (m : Fin 3 → Fin 3 → ℕ → ℝ) :
    ∑ I : Fin 3, ∑ J : Fin 3, σ I J * ratForm (a I) (m I J) (b J) =
      ∑ I : Fin 3, ∑ q ∈ range 199, a I q * ∑ J : Fin 3, ∑ n ∈ range 199, b J n *
        (σ I J * ∑ l ∈ range 1201, m I J l * nodeMoment (1596 - q - n - l)) := by
  unfold ratForm
  refine sum_congr rfl fun I _ ↦ ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q _ ↦ sum_congr rfl fun J _ ↦ sum_congr rfl fun n _ ↦
    sum_congr rfl fun l _ ↦ by ring

/-- The nine `π/2` component pairings can be organized as a contraction against the first field row,
leaving a two-coefficient matrix difference inside the second-field contraction. -/
theorem sum_pi_rearrange (a b : Fin 3 → ℕ → ℝ) (σ : Fin 3 → Fin 3 → ℝ)
    (m : Fin 3 → Fin 3 → ℕ → ℝ) :
    ∑ I : Fin 3, ∑ J : Fin 3, σ I J * piForm (a I) (m I J) (b J) =
      ∑ I : Fin 3, ∑ q ∈ range 199, a I q * ∑ J : Fin 3, ∑ n ∈ range 199, b J n *
        (σ I J * (m I J (799 - q - n) - m I J (797 - q - n))) := by
  unfold piForm
  refine sum_congr rfl fun I _ ↦ ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q _ ↦ sum_congr rfl fun J _ ↦ sum_congr rfl fun n _ ↦ by ring

/-- An integer field/contracted-row pairing divided by `2^104` is the corresponding real pairing of
56-bit field values with 48-bit contracted values. -/
theorem pairSum_cast (pa hc : Fin 3 → ℕ → ℤ) :
    ((∑ I : Fin 3, ∑ q ∈ range 199, pa I q * hc I (198 - q) : ℤ) : ℝ) / 2 ^ 104 =
      ∑ I : Fin 3, ∑ q ∈ range 199, fieldReal pa I q * ((hc I (198 - q) : ℝ) / 2 ^ 48) := by
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [sum_div]
  refine sum_congr rfl fun q _ ↦ ?_
  unfold fieldReal
  ring

/-- **The rational part of the pairing.** -/
theorem abs_pairRat_sub_le
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    {pa pb : Fin 3 → ℕ → ℤ} {α β M : ℝ}
    (hα : ∑ I : Fin 3, ∑ q ∈ range 199, |fieldReal pa I q| ≤ α)
    (hβ : ∑ J : Fin 3, ∑ n ∈ range 199, |fieldReal pb J n| ≤ β)
    (hM : ∀ τ I J, ∑ l ∈ range 1201, |mReal Qc τ I J l| ≤ M) (hpc : Fin 3 → ℕ → ℤ) :
    |(pairRat (uCoeff pa) (vCoeff (hModel (nModel Qc μc) pb) hpc) : ℝ) / 2 ^ 104 -
      ∑ I : Fin 3, ∑ J : Fin 3, (tripleSign I J (ratType I J) : ℝ) *
        ratForm (fieldReal pa I) (mReal Qc (ratType I J) I J) (fieldReal pb J)| ≤
      α * (1 / 2 ^ 49 + β * (1 / 2 ^ 49 + 1201 * (2 + 1 / 2 ^ 49) / 2 ^ 57 + M / 2 ^ 49)) := by
  have hβ0 : 0 ≤ β := (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _).trans hβ
  have hM0 : 0 ≤ M := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hM true 0 0)
  rw [pairRat_uCoeff_vCoeff, pairSum_cast, sum_rat_rearrange (fieldReal pa) (fieldReal pb)
    (fun I J ↦ (tripleSign I J (ratType I J) : ℝ)) (fun I J ↦ mReal Qc (ratType I J) I J)]
  exact abs_sum_sum_mul_sub_le 199 _ _ _ hα (add_nonneg (by positivity) (mul_nonneg hβ0
    (add_nonneg (by positivity) (div_nonneg hM0 (by positivity)))))
    fun I q hq ↦ abs_hRat_sub_le hμ hβ hM I hq

/-- **The part of the pairing multiplying `π / 2`.** -/
theorem abs_pairPi_sub_le {pa pb : Fin 3 → ℕ → ℤ} {α β : ℝ}
    (hα : ∑ I : Fin 3, ∑ q ∈ range 199, |fieldReal pa I q| ≤ α)
    (hβ : ∑ J : Fin 3, ∑ n ∈ range 199, |fieldReal pb J n| ≤ β) (hc : Fin 3 → ℕ → ℤ) :
    |(pairPi (uCoeff pa) (vCoeff hc (hModel (npModel Qc) pb)) : ℝ) / 2 ^ 104 -
      ∑ I : Fin 3, ∑ J : Fin 3, (tripleSign I J (!ratType I J) : ℝ) *
        piForm (fieldReal pa I) (mReal Qc (!ratType I J) I J) (fieldReal pb J)| ≤
      α * (1 / 2 ^ 49 + β * (1 / 2 ^ 49 + 2 / 2 ^ 57)) := by
  have hβ0 : 0 ≤ β := (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _).trans hβ
  rw [pairPi_uCoeff_vCoeff, pairSum_cast, sum_pi_rearrange (fieldReal pa) (fieldReal pb)
    (fun I J ↦ (tripleSign I J (!ratType I J) : ℝ)) (fun I J ↦ mReal Qc (!ratType I J) I J)]
  exact abs_sum_sum_mul_sub_le 199 _ _ _ hα (add_nonneg (by positivity)
    (mul_nonneg hβ0 (by positivity))) fun I q hq ↦ abs_hPi_sub_le hβ I hq

end Pairing

/-! ### The parts of the field rows that are not two-sided -/

/-- The rational form is bounded by the absolute sums of its two field rows times twice the absolute
sum bound on its matrix row. The factor two bounds every cosine moment. -/
theorem abs_ratForm_le (u m v : ℕ → ℝ) {M : ℝ} (hM : ∑ l ∈ range 1201, |m l| ≤ M) :
    |ratForm u m v| ≤ (∑ q ∈ range 199, |u q|) * (∑ n ∈ range 199, |v n|) * (2 * M) := by
  calc |ratForm u m v| ≤ ∑ q ∈ range 199, ∑ n ∈ range 199, |u q| * |v n| * (2 * M) := by
        unfold ratForm
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ ↦
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ ↦ ?_))
        rw [abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ l ∈ range 1201, |m l * nodeMoment (1596 - q - n - l)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ l ∈ range 1201, |m l| * 2 := sum_le_sum fun l _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_trigMoment_le _ _) (abs_nonneg _)
          _ = 2 * ∑ l ∈ range 1201, |m l| := by rw [← sum_mul]; ring
          _ ≤ 2 * M := by linarith
    _ = _ := by
        rw [sum_mul_sum, sum_mul]
        exact sum_congr rfl fun q _ ↦ by rw [sum_mul]

/-- The `π/2` form is bounded by the absolute sums of its field rows times twice the matrix-row
bound. Both selected matrix positions lie in the 1,201-slot window. -/
theorem abs_piForm_le (u m v : ℕ → ℝ) {M : ℝ} (hM : ∑ l ∈ range 1201, |m l| ≤ M) :
    |piForm u m v| ≤ (∑ q ∈ range 199, |u q|) * (∑ n ∈ range 199, |v n|) * (2 * M) := by
  calc |piForm u m v| ≤ ∑ q ∈ range 199, ∑ n ∈ range 199, |u q| * |v n| * (2 * M) := by
        unfold piForm
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq ↦
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn ↦ ?_))
        rw [mem_range] at hq hn
        rw [abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : |m (799 - q - n)| ≤ M := (single_le_sum (f := fun l ↦ |m l|)
          (fun _ _ ↦ abs_nonneg _) (mem_range.mpr (by omega))).trans hM
        have h2 : |m (797 - q - n)| ≤ M := (single_le_sum (f := fun l ↦ |m l|)
          (fun _ _ ↦ abs_nonneg _) (mem_range.mpr (by omega))).trans hM
        have := abs_sub (m (799 - q - n)) (m (797 - q - n))
        linarith
    _ = _ := by
        rw [sum_mul_sum, sum_mul]
        exact sum_congr rfl fun q _ ↦ by rw [sum_mul]

/-- Unit-magnitude signs do not enlarge a nine-component pairing beyond the product of its two
component weight sums and the common bound factor. -/
theorem abs_sum_sum_sign_mul_le (σ F : Fin 3 → Fin 3 → ℝ) (hσ : ∀ I J, |σ I J| = 1)
    (A B : Fin 3 → ℝ) (c : ℝ) (hF : ∀ I J, |F I J| ≤ A I * B J * c) :
    |∑ I : Fin 3, ∑ J : Fin 3, σ I J * F I J| ≤ (∑ I : Fin 3, A I) * (∑ J : Fin 3, B J) * c := by
  calc _ ≤ ∑ I : Fin 3, ∑ J : Fin 3, |σ I J * F I J| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ ↦ abs_sum_le_sum_abs _ _)
    _ ≤ ∑ I : Fin 3, ∑ J : Fin 3, A I * B J * c := sum_le_sum fun I _ ↦ sum_le_sum fun J _ ↦ by
        rw [abs_mul, hσ, one_mul]
        exact hF I J
    _ = _ := by
        rw [sum_mul_sum, sum_mul]
        exact sum_congr rfl fun I _ ↦ by rw [sum_mul]

/-- A field numerator row within one unit of its signed reflection has reflection-opposite real
coefficients bounded by `2^-57`, after 56-bit normalization and division by two. -/
theorem abs_antiPart_fieldReal_le {p : Fin 3 → ℕ → ℤ}
    (hs : ∀ I, ∀ q < 199, |(p I q : ℝ) -
      (if compIsSin I then -(p I (198 - q) : ℝ) else (p I (198 - q) : ℝ))| ≤ 1)
    (I : Fin 3) {q : ℕ} (hq : q < 199) :
    |antiPart 99 (compIsSin I) (fieldReal p I) q| ≤ 1 / 2 ^ 57 := by
  have e : antiPart 99 (compIsSin I) (fieldReal p I) q = ((p I q : ℝ) -
      (if compIsSin I then -(p I (198 - q) : ℝ) else (p I (198 - q) : ℝ))) / 2 ^ 57 := by
    unfold antiPart trigReflect fieldReal
    rw [show 2 * 99 - q = 198 - q by omega]
    split_ifs <;> ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 57)]
  exact div_le_div_of_nonneg_right (hs I q hq) (by positivity)

/-- The total absolute mass of the reflection-opposite parts of three 199-slot field rows is at most
`597 * 2^-57` when each numerator reflection defect is at most one. -/
theorem sum_abs_antiPart_le {p : Fin 3 → ℕ → ℤ}
    (hs : ∀ I, ∀ q < 199, |(p I q : ℝ) -
      (if compIsSin I then -(p I (198 - q) : ℝ) else (p I (198 - q) : ℝ))| ≤ 1) :
    ∑ I : Fin 3, ∑ q ∈ range 199, |antiPart 99 (compIsSin I) (fieldReal p I) q| ≤ 597 / 2 ^ 57 := by
  calc _ ≤ ∑ _I : Fin 3, ∑ _q ∈ range 199, (1 / 2 ^ 57 : ℝ) := sum_le_sum fun I _ ↦
        sum_le_sum fun q hq ↦ abs_antiPart_fieldReal_le hs I (mem_range.mp hq)
    _ = 597 / 2 ^ 57 := by
        simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-- An absolute-sum bound on 56-bit field numerators descends to the same bound on their normalized
real coefficients. -/
theorem sum_abs_fieldReal_le {p : Fin 3 → ℕ → ℤ} {α : ℝ}
    (h : ∑ I : Fin 3, ∑ q ∈ range 199, |(p I q : ℝ)| ≤ α * 2 ^ 56) :
    ∑ I : Fin 3, ∑ q ∈ range 199, |fieldReal p I q| ≤ α := by
  have e : ∑ I : Fin 3, ∑ q ∈ range 199, |fieldReal p I q| =
      (∑ I : Fin 3, ∑ q ∈ range 199, |(p I q : ℝ)|) / 2 ^ 56 := by
    rw [sum_div]
    refine sum_congr rfl fun I _ ↦ ?_
    rw [sum_div]
    exact sum_congr rfl fun q _ ↦ by
      rw [fieldReal, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
  rw [e, div_le_iff₀ (by positivity)]
  exact h

/-! ### The node -/

/-- The error bound of a node: `α`, `β` bound `∑_I ∑_q |ψ_I(q)|` of the two field rows and `γ`
bounds `∑_x |P_s(x)|` of every doubled entry row, all on the line. -/
def gramNodeErr (α β γ : ℝ) : ℝ :=
  α * (1 / 2 ^ 49 + β * (1 / 2 ^ 49 + 1201 * (2 + 1 / 2 ^ 49) / 2 ^ 57 + 3 * γ ^ 2 / 2 ^ 49)) +
    π / 2 * (α * (1 / 2 ^ 49 + β * (1 / 2 ^ 49 + 2 / 2 ^ 57))) +
      (2 + π) * (3 * γ ^ 2) * (597 / 2 ^ 57) ^ 2

/-- **The rounding errors of a node.** The kernel value `R / 2 ^ 104 + (π / 2) P / 2 ^ 104` of
the pairing of two field rows is within `gramNodeErr α β γ` of the integral `nodePairing`, for
two-sided entry rows, moments within half a unit of `2 ^ 48 ∫₀^π cos ((k - 798) θ) sin θ dθ`,
field rows within one unit of their reflections, and the sums `∑ |ψ^a| ≤ α`, `∑ |ψ^b| ≤ β`,
`∑ |P_s| ≤ γ`. -/
theorem abs_pairOf_sub_le {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ} {pa pb : Fin 3 → ℕ → ℤ}
    {α β γ : ℝ} (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ))
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (hsa : ∀ I, ∀ q < 199, |(pa I q : ℝ) -
      (if compIsSin I then -(pa I (198 - q) : ℝ) else (pa I (198 - q) : ℝ))| ≤ 1)
    (hsb : ∀ J, ∀ n < 199, |(pb J n : ℝ) -
      (if compIsSin J then -(pb J (198 - n) : ℝ) else (pb J (198 - n) : ℝ))| ≤ 1)
    (hα : ∑ I : Fin 3, ∑ q ∈ range 199, |(pa I q : ℝ)| ≤ α * 2 ^ 56)
    (hβ : ∑ J : Fin 3, ∑ n ∈ range 199, |(pb J n : ℝ)| ≤ β * 2 ^ 56)
    (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52) :
    |((pairOf Qc μc pa pb).1 : ℝ) / 2 ^ 104 + π / 2 * ((pairOf Qc μc pa pb).2 : ℝ) / 2 ^ 104 -
      nodePairing Qc pa pb| ≤ gramNodeErr α β γ := by
  have hα' := sum_abs_fieldReal_le hα
  have hβ' := sum_abs_fieldReal_le hβ
  have hM := sum_abs_mReal_le hγ
  have hα0 : 0 ≤ α := (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _).trans hα'
  have hγ2 : 0 ≤ 3 * γ ^ 2 := by positivity
  have hR := abs_pairRat_sub_le hμ hα' hβ' hM (hModel (npModel Qc) pb)
  have hP := abs_pairPi_sub_le (Qc := Qc) hα' hβ' (hModel (nModel Qc μc) pb)
  have hAa := sum_abs_antiPart_le hsa
  have hAb := sum_abs_antiPart_le hsb
  have hAA : (∑ I : Fin 3, ∑ q ∈ range 199, |antiPart 99 (compIsSin I) (fieldReal pa I) q|) *
      (∑ J : Fin 3, ∑ n ∈ range 199, |antiPart 99 (compIsSin J) (fieldReal pb J) n|) *
        (2 * (3 * γ ^ 2)) ≤ 597 / 2 ^ 57 * (597 / 2 ^ 57) * (2 * (3 * γ ^ 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hAa hAb
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)) (by positivity)
  have hAR := abs_sum_sum_sign_mul_le (fun I J ↦ (tripleSign I J (ratType I J) : ℝ))
    (fun I J ↦ ratForm (antiPart 99 (compIsSin I) (fieldReal pa I)) (mReal Qc (ratType I J) I J)
      (antiPart 99 (compIsSin J) (fieldReal pb J)))
    (fun I J ↦ abs_tripleSign_real I J _)
    (fun I ↦ ∑ q ∈ range 199, |antiPart 99 (compIsSin I) (fieldReal pa I) q|)
    (fun J ↦ ∑ n ∈ range 199, |antiPart 99 (compIsSin J) (fieldReal pb J) n|) (2 * (3 * γ ^ 2))
    fun I J ↦ abs_ratForm_le _ _ _ (hM _ I J)
  have hAP := abs_sum_sum_sign_mul_le (fun I J ↦ (tripleSign I J (!ratType I J) : ℝ))
    (fun I J ↦ piForm (antiPart 99 (compIsSin I) (fieldReal pa I)) (mReal Qc (!ratType I J) I J)
      (antiPart 99 (compIsSin J) (fieldReal pb J)))
    (fun I J ↦ abs_tripleSign_real I J _)
    (fun I ↦ ∑ q ∈ range 199, |antiPart 99 (compIsSin I) (fieldReal pa I) q|)
    (fun J ↦ ∑ n ∈ range 199, |antiPart 99 (compIsSin J) (fieldReal pb J) n|) (2 * (3 * γ ^ 2))
    fun I J ↦ abs_piForm_le _ _ _ (hM _ I J)
  beta_reduce at hAR hAP
  rw [nodePairing_eq_forms hQ]
  have hsplit : ∀ (r₁ r₂ p₁ p₂ : Fin 3 → Fin 3 → ℝ) (σ σ' : Fin 3 → Fin 3 → ℝ),
      ∑ I : Fin 3, ∑ J : Fin 3, (σ I J * (r₁ I J - r₂ I J) + σ' I J * (π / 2) * (p₁ I J - p₂ I J)) =
        (∑ I : Fin 3, ∑ J : Fin 3, σ I J * r₁ I J) - (∑ I : Fin 3, ∑ J : Fin 3, σ I J * r₂ I J) +
          π / 2 * ((∑ I : Fin 3, ∑ J : Fin 3, σ' I J * p₁ I J) -
            (∑ I : Fin 3, ∑ J : Fin 3, σ' I J * p₂ I J)) := fun r₁ r₂ p₁ p₂ σ σ' ↦ by
    simp only [Fin.sum_univ_three]
    ring
  rw [hsplit (fun I J ↦ ratForm (fieldReal pa I) (mReal Qc (ratType I J) I J) (fieldReal pb J))
    (fun I J ↦ ratForm (antiPart 99 (compIsSin I) (fieldReal pa I)) (mReal Qc (ratType I J) I J)
      (antiPart 99 (compIsSin J) (fieldReal pb J)))
    (fun I J ↦ piForm (fieldReal pa I) (mReal Qc (!ratType I J) I J) (fieldReal pb J))
    (fun I J ↦ piForm (antiPart 99 (compIsSin I) (fieldReal pa I)) (mReal Qc (!ratType I J) I J)
      (antiPart 99 (compIsSin J) (fieldReal pb J)))
    (fun I J ↦ (tripleSign I J (ratType I J) : ℝ))
    (fun I J ↦ (tripleSign I J (!ratType I J) : ℝ))]
  simp only [pairOf]
  have hpi : 0 < π / 2 := by positivity
  have hP' := mul_le_mul_of_nonneg_left hP hpi.le
  rw [← abs_of_pos hpi, ← abs_mul, abs_of_pos hpi] at hP'
  have hAP' := mul_le_mul_of_nonneg_left hAP hpi.le
  rw [← abs_of_pos hpi, ← abs_mul, abs_of_pos hpi] at hAP'
  unfold gramNodeErr
  rw [abs_le] at hR hP' hAR hAP' ⊢
  constructor <;> linarith [hR.1, hR.2, hP'.1, hP'.2, hAR.1, hAR.2, hAP'.1, hAP'.2, hAA,
    mul_le_mul_of_nonneg_left hAA hpi.le]

/-- **The rounding errors of a node of the kernel**, for the pair `(a, b)` of fields of the node
model. -/
theorem abs_pairModel_sub_le {D : GramData} {row0 row1 : ℕ}
    {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ} {a b : ℕ}
    {α β γ : ℝ} (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ))
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (hsa : ∀ I, ∀ q < 199, |(psiModel D row0 row1 cwOf A0Of A1Of a I q : ℝ) -
      (if compIsSin I then -(psiModel D row0 row1 cwOf A0Of A1Of a I (198 - q) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of a I (198 - q) : ℝ))| ≤ 1)
    (hsb : ∀ J, ∀ n < 199, |(psiModel D row0 row1 cwOf A0Of A1Of b J n : ℝ) -
      (if compIsSin J then -(psiModel D row0 row1 cwOf A0Of A1Of b J (198 - n) : ℝ)
        else (psiModel D row0 row1 cwOf A0Of A1Of b J (198 - n) : ℝ))| ≤ 1)
    (hα : ∑ I : Fin 3, ∑ q ∈ range 199,
      |(psiModel D row0 row1 cwOf A0Of A1Of a I q : ℝ)| ≤ α * 2 ^ 56)
    (hβ : ∑ J : Fin 3, ∑ n ∈ range 199,
      |(psiModel D row0 row1 cwOf A0Of A1Of b J n : ℝ)| ≤ β * 2 ^ 56)
    (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52) :
    |((pairModel D row0 row1 cwOf A0Of A1Of Qc μc a b).1 : ℝ) / 2 ^ 104 +
        π / 2 * ((pairModel D row0 row1 cwOf A0Of A1Of Qc μc a b).2 : ℝ) / 2 ^ 104 -
      nodePairing Qc (psiModel D row0 row1 cwOf A0Of A1Of a)
        (psiModel D row0 row1 cwOf A0Of A1Of b)| ≤ gramNodeErr α β γ := by
  rw [pairModel_eq_pairOf]
  exact abs_pairOf_sub_le hQ hμ hsa hsb hα hβ hγ

/-! ### The hypotheses of the kernel data -/

/-- The integer formula for a nonnegative cosine frequency rounds its 48-bit moment within half a
unit: odd frequencies vanish, frequency zero is exact, and positive even frequencies use rounded
division. -/
theorem abs_momentNat_sub_le (k : ℕ) :
    |(((if k % 2 = 1 then 0 else if k = 0 then 2 ^ 49 else
        -(((2 ^ 49 + (k * k - 1) / 2) / (k * k - 1) : ℕ) : ℤ)) : ℤ) : ℝ) -
      2 ^ 48 * trigMoment false (k : ℤ)| ≤ 1 / 2 := by
  unfold trigMoment
  simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast, Int.cast_natCast]
  split_ifs with h1 h2
  · have : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow ⟨k / 2, by omega⟩
    simp [this]
  · subst h2
    norm_num
  · have hev : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow ⟨k / 2, by omega⟩
    have hk2 : 2 ≤ k := by omega
    have hkk : 4 ≤ k * k := by nlinarith
    have hdR : ((k * k - 1 : ℕ) : ℝ) = (k : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one]
      ring
    have hd3 : 3 ≤ k * k - 1 := by omega
    rw [hev, show (1 : ℝ) - (k : ℝ) ^ 2 = -((k * k - 1 : ℕ) : ℝ) by rw [hdR]; ring]
    generalize k * k - 1 = d at hd3 ⊢
    have hdiv := Nat.div_add_mod (2 ^ 49 + d / 2) d
    have hmod := Nat.mod_lt (2 ^ 49 + d / 2) (by omega : 0 < d)
    have hd2 := Nat.div_add_mod d 2
    have hd2' := Nat.mod_lt d (by norm_num : 0 < 2)
    generalize (2 ^ 49 + d / 2) % d = ρ at hdiv hmod
    generalize (2 ^ 49 + d / 2) / d = Q at hdiv ⊢
    generalize d / 2 = h at hdiv hd2
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h1R : (d : ℝ) * Q + ρ = 2 ^ 49 + h := by exact_mod_cast hdiv
    have h2R : (ρ : ℝ) + 1 ≤ d := by exact_mod_cast hmod
    have h3R : 2 * (h : ℝ) ≤ d := by exact_mod_cast (by omega : 2 * h ≤ d)
    have h4R : (d : ℝ) ≤ 2 * h + 1 := by exact_mod_cast (by omega : d ≤ 2 * h + 1)
    have e : -(Q : ℝ) - 2 ^ 48 * ((1 + 1) / -(d : ℝ)) = ((ρ : ℝ) - h) / d := by
      field_simp
      linarith
    rw [Int.cast_neg, Int.cast_natCast, e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0, abs_le]
    constructor <;> linarith

/-- The moment row `momentFixed48` of the kernel is within half a unit of `2 ^ 48` times the
moments `∫₀^π cos ((r - 798) θ) sin θ dθ`. -/
theorem abs_momentFixed48_sub_le (r : ℕ) :
    |(momentFixed48 r : ℝ) - 2 ^ 48 * trigMoment false ((r : ℤ) - 798)| ≤ 1 / 2 := by
  obtain ⟨k, hk, hm⟩ : ∃ k : ℕ, trigMoment false ((r : ℤ) - 798) = trigMoment false (k : ℤ) ∧
      momentFixed48 r = (if k % 2 = 1 then 0 else if k = 0 then 2 ^ 49 else
        -(((2 ^ 49 + (k * k - 1) / 2) / (k * k - 1) : ℕ) : ℤ)) := by
    refine ⟨if 798 ≤ r then r - 798 else 798 - r, ?_, rfl⟩
    split_ifs with h
    · rw [show ((r : ℤ) - 798) = ((r - 798 : ℕ) : ℤ) by omega]
    · rw [show ((r : ℤ) - 798) = -((798 - r : ℕ) : ℤ) by omega, trigMoment_false_neg]
  rw [hk, hm]
  exact abs_momentNat_sub_le k

/-- Rounding half up of `c` and `-c` gives values whose sum is `0` or `1`. -/
theorem abs_zShift_add_zShift_neg_le {g : ℕ} (hg : 1 ≤ g) (c : ℤ) :
    |(zShift g c : ℝ) + zShift g (-c)| ≤ 1 := by
  have h1 := abs_zShift_scaled_sub_le g 0 g 1 hg (by omega) rfl c
  have h2 := abs_zShift_scaled_sub_le g 0 g 1 hg (by omega) rfl (-c)
  simp only [pow_zero, div_one, pow_one, Int.cast_neg, neg_div] at h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A field row rounded from an exactly two-sided row is within one unit of its reflection. -/
theorem abs_zShift_reflect_le {g : ℕ} (hg : 1 ≤ g) {c : ℕ → ℤ} {s : Bool}
    (hc : ∀ q < 199, c (198 - q) = if s then -c q else c q) {q : ℕ} (hq : q < 199) :
    |(zShift g (c q) : ℝ) -
      (if s then -(zShift g (c (198 - q)) : ℝ) else (zShift g (c (198 - q)) : ℝ))| ≤ 1 := by
  rw [hc q hq]
  cases s
  · simp
  · simp only [↓reduceIte, sub_neg_eq_add]
    exact abs_zShift_add_zShift_neg_le hg (c q)

/-- A simple form of the error bound of a node. -/
theorem gramNodeErr_le {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    gramNodeErr α β γ ≤
      (3 * α * (1 + β) + α * β * (10 + 3 * γ ^ 2) + γ ^ 2 / 10 ^ 12) / 2 ^ 49 := by
  have hπ := pi_le_four
  have hπ0 := pi_pos
  have hab := mul_nonneg hα hβ
  have hg := sq_nonneg γ
  unfold gramNodeErr
  nlinarith [mul_nonneg (sub_nonneg.mpr hπ) hα, mul_nonneg (sub_nonneg.mpr hπ) hab,
    mul_nonneg (sub_nonneg.mpr hπ) hg, mul_nonneg hab hg]

end NavierStokes.Nonuniqueness.Ball
