/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddBallRows
public import NavierStokes.Nonuniqueness.Determinant.ResidualInstanceSpec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import NavierStokes.Nonuniqueness.Analysis.Arctan
import PDE.Analysis.Scalar.ElementaryBounds

/-!
# The odd P rows at the ball nodes are within a few units of the exact coefficients

At a node `r = 32 u / v` of the ball rule, the 3750 coefficients of each component of the odd table
`P` are trigonometric sums in the compactified radius `β`, and `oddBallPacked` computes them on the
grid `2^-47`. `abs_oddBallCoef_sub_le` bounds the error for `v ≤ 2^15 u`: `oddBallCoef` is within
`1/2 + 2^-12`, plus the rotation errors, of `2^47` times the exact coefficient `oddBallExact`. The
proof uses that `cos 2β` and `sin 2β` are rational there.
`NavierStokes.Nonuniqueness.Determinant.OddBallTablesSpec` uses the bound.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset
open PDE.Analysis (abs_natCast_div_sub_le)

/-- The compactified radius `arctan (16 u / (11 v))` of the node `r = 32 u / v`. -/
def ballBeta (u v : ℕ) : ℝ := Real.arctan (16 * u / (11 * v))

/-- The compactified radius of a ball node lies in `(0, π/2)`. -/
theorem ballBeta_mem {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ballBeta u v ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  exact ⟨Real.arctan_pos.mpr (by positivity), Real.arctan_lt_pi_div_two _⟩

/-- The ball node `r = 32 u / v` is `22 tan β` at its compactified radius `β`. -/
theorem tan_ballBeta {u v : ℕ} (hv : 0 < v) : 22 * Real.tan (ballBeta u v) = 32 * u / v := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [ballBeta, Real.tan_arctan]
  field_simp
  ring

/-- The rational ball-node denominator is `121*v²+256*u²`, coming from the compactification ratio
`16*u/(11*v)`. -/
theorem oddBallDen_eq (u v : ℕ) : oddBallDen u v = 121 * (v * v) + 256 * (u * u) := rfl

/-- Casting the ball-node denominator gives the same positive quadratic expression over the reals,
allowing exact rational trigonometric identities. -/
theorem cast_oddBallDen (u v : ℕ) :
    (oddBallDen u v : ℝ) = 121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2 := by
  rw [oddBallDen_eq]
  push_cast
  ring

section Trig

variable {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
include hu hv

/-- Positive ball-node numerator and denominator give a positive quadratic denominator, so all
rational node weights can be divided safely. -/
theorem oddBallDen_pos : 0 < oddBallDen u v := by
  rw [oddBallDen_eq]
  positivity

/-- At the compactified ball node, the squared cosine is the rational weight
`121*v²/(121*v²+256*u²)`. -/
theorem cos_sq_ballBeta : Real.cos (ballBeta u v) ^ 2 = 121 * (v : ℝ) ^ 2 / oddBallDen u v := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [ballBeta, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity),
    cast_oddBallDen]
  field_simp
  ring

/-- Positive ball-node parameters place the compactified angle in the positive-sine quadrant,
permitting cancellation of its radial sine factor. -/
theorem sin_ballBeta_pos : 0 < Real.sin (ballBeta u v) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  exact Real.sin_arctan_pos.mpr (by positivity)

/-- The cotangent factor at the ball node is exactly `11*v/(16*u)`, replacing a trigonometric
quotient by rational arithmetic. -/
theorem cot_ballBeta :
    Real.cos (ballBeta u v) / Real.sin (ballBeta u v) = 11 * v / (16 * u) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [ballBeta, Real.cos_arctan, Real.sin_arctan]
  have hs : 0 < √(1 + (16 * (u : ℝ) / (11 * v)) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- The doubled-angle cosine at the ball node is the rational difference-of-squares numerator over
the common quadratic denominator. -/
theorem cos_two_mul_ballBeta :
    Real.cos (2 * ballBeta u v) = (121 * (v : ℝ) ^ 2 - 256 * (u : ℝ) ^ 2) / oddBallDen u v := by
  have hD : (0 : ℝ) < oddBallDen u v := by exact_mod_cast oddBallDen_pos hu hv
  rw [Real.cos_two_mul, cos_sq_ballBeta hu hv, cast_oddBallDen] at *
  field_simp
  ring

/-- The doubled-angle sine at the ball node is the rational cross term `352*u*v` over the common
quadratic denominator. -/
theorem sin_two_mul_ballBeta :
    Real.sin (2 * ballBeta u v) = 352 * (u : ℝ) * v / oddBallDen u v := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [ballBeta, Real.sin_two_mul_arctan, cast_oddBallDen]
  field_simp
  ring

/-- `(cos² β / sin β) sin ((2m+1)β) = cos² β (cos 2mβ + cot β sin 2mβ)`. -/
theorem cos_sq_div_sin_mul_sin_odd (m : ℕ) :
    Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) *
        Real.sin ((2 * (m : ℝ) + 1) * ballBeta u v) =
      121 * (v : ℝ) ^ 2 / oddBallDen u v * (Real.cos (m * (2 * ballBeta u v)) +
        11 * v / (16 * u) * Real.sin (m * (2 * ballBeta u v))) := by
  have hs := (sin_ballBeta_pos hu hv).ne'
  rw [← cos_sq_ballBeta hu hv, ← cot_ballBeta hu hv,
    show (2 * (m : ℝ) + 1) * ballBeta u v = m * (2 * ballBeta u v) + ballBeta u v by ring,
    Real.sin_add]
  field_simp
  ring

end Trig

/-! ### The modes -/

section Modes

variable {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
include hu hv

/-- The biased doubled-angle cosine word differs from `2^70` times the exact cosine by at most one
after removing offset `2^72`. -/
theorem oddBallCos_approx :
    |(oddBallCos u v : ℝ) - 2 ^ 72 - 2 ^ 70 * Real.cos (2 * ballBeta u v)| ≤ 1 := by
  have hD := oddBallDen_pos hu hv
  have hD' : (0 : ℝ) < oddBallDen u v := by exact_mod_cast hD
  have hle : Nat.mul (2 ^ 70) (Nat.mul 256 (Nat.mul u u)) ≤
      Nat.add (Nat.mul (2 ^ 72) (oddBallDen u v))
        (Nat.mul (2 ^ 70) (Nat.mul 121 (Nat.mul v v))) := by
    rw [oddBallDen_eq]
    change 2 ^ 70 * (256 * (u * u)) ≤ 2 ^ 72 * (121 * (v * v) + 256 * (u * u)) +
      2 ^ 70 * (121 * (v * v))
    nlinarith [Nat.zero_le (v * v)]
  have h := abs_natCast_div_sub_le (Nat.sub (Nat.add (Nat.mul (2 ^ 72) (oddBallDen u v))
      (Nat.mul (2 ^ 70) (Nat.mul 121 (Nat.mul v v))))
    (Nat.mul (2 ^ 70) (Nat.mul 256 (Nat.mul u u)))) (oddBallDen u v) hD
  have hN : ((Nat.sub (Nat.add (Nat.mul (2 ^ 72) (oddBallDen u v))
      (Nat.mul (2 ^ 70) (Nat.mul 121 (Nat.mul v v))))
      (Nat.mul (2 ^ 70) (Nat.mul 256 (Nat.mul u u))) : ℕ) : ℝ) / oddBallDen u v =
      2 ^ 72 + 2 ^ 70 * Real.cos (2 * ballBeta u v) := by
    rw [cos_two_mul_ballBeta hu hv, Nat.sub_eq, Nat.cast_sub hle]
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    field_simp
    ring
  have e : oddBallCos u v = Nat.sub (Nat.add (Nat.mul (2 ^ 72) (oddBallDen u v))
      (Nat.mul (2 ^ 70) (Nat.mul 121 (Nat.mul v v))))
      (Nat.mul (2 ^ 70) (Nat.mul 256 (Nat.mul u u))) / oddBallDen u v := rfl
  rw [hN] at h
  rw [e]
  convert h using 2
  ring

/-- The biased doubled-angle sine word differs from `2^70` times the exact sine by at most one after
removing offset `2^72`. -/
theorem oddBallSin_approx :
    |(oddBallSin u v : ℝ) - 2 ^ 72 - 2 ^ 70 * Real.sin (2 * ballBeta u v)| ≤ 1 := by
  have hD := oddBallDen_pos hu hv
  have hD' : (0 : ℝ) < oddBallDen u v := by exact_mod_cast hD
  have h := abs_natCast_div_sub_le (Nat.add (Nat.mul (2 ^ 72) (oddBallDen u v))
    (Nat.mul (2 ^ 70) (Nat.mul 352 (Nat.mul u v)))) (oddBallDen u v) hD
  have hN : ((Nat.add (Nat.mul (2 ^ 72) (oddBallDen u v))
      (Nat.mul (2 ^ 70) (Nat.mul 352 (Nat.mul u v))) : ℕ) : ℝ) / oddBallDen u v =
      2 ^ 72 + 2 ^ 70 * Real.sin (2 * ballBeta u v) := by
    rw [sin_two_mul_ballBeta hu hv]
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    field_simp
    ring
  have e : oddBallSin u v = Nat.add (Nat.mul (2 ^ 72) (oddBallDen u v))
      (Nat.mul (2 ^ 70) (Nat.mul 352 (Nat.mul u v))) / oddBallDen u v := rfl
  rw [hN] at h
  rw [e]
  convert h using 2
  ring

/-- For mode indices below 301, the 74-bit rotation rows approximate both doubled-angle cosine and
sine multiples at scale `2^70` with error at most `4*m` and bias `2^72`. -/
theorem oddBallModes_approx {m : ℕ} (hm : m < 301) :
    |(slot 74 m (oddBallModes u v).1 : ℝ) - ((2 ^ 72 : ℕ) : ℝ) -
        2 ^ 70 * Real.cos (m * (2 * ballBeta u v))| ≤ (4 * m : ℝ) ∧
      |(slot 74 m (oddBallModes u v).2 : ℝ) - ((2 ^ 72 : ℕ) : ℝ) -
        2 ^ 70 * Real.sin (m * (2 * ballBeta u v))| ≤ (4 * m : ℝ) := by
  have h1 : |(oddBallCos u v : ℝ) - ((2 ^ 72 : ℕ) : ℝ) - 2 ^ 70 * Real.cos (2 * ballBeta u v)| ≤
      1 := by rw [show ((2 ^ 72 : ℕ) : ℝ) = 2 ^ 72 by norm_num]; exact oddBallCos_approx hu hv
  have h2 : |(oddBallSin u v : ℝ) - ((2 ^ 72 : ℕ) : ℝ) - 2 ^ 70 * Real.sin (2 * ballBeta u v)| ≤
      1 := by rw [show ((2 ^ 72 : ℕ) : ℝ) = 2 ^ 72 by norm_num]; exact oddBallSin_approx hu hv
  have happ := fun (k : ℕ) (hk : k ≤ 300) ↦
    rotationIterate_approx (p := 70) (b := 2 ^ 72) (by norm_num) h1 h2 (k := k) (by omega)
  have hfit : ∀ k < 301,
      (rotationIterate 70 (2 ^ 72) (oddBallCos u v) (oddBallSin u v) k).1 < 2 ^ 74 ∧
        (rotationIterate 70 (2 ^ 72) (oddBallCos u v) (oddBallSin u v) k).2 < 2 ^ 74 := by
    intro k hk
    obtain ⟨-, -, h1, h2⟩ := happ k (by omega)
    constructor <;> omega
  unfold oddBallModes
  rw [rotationRowsStrict_eq, slot_rotationRows_fst hfit hm, slot_rotationRows_snd hfit hm]
  obtain ⟨h1, h2, -, -⟩ := happ m (by omega)
  exact ⟨h1, h2⟩

end Modes

/-! ### The first stage -/

/-- Each of the three odd table sources and its stored sum are the corresponding residual-kernel
data source at index `4+k`. -/
theorem oddPData_eq {k : ℕ} (hk : k < 3) : oddPData k = residualKernel.data (4 + k) ∧
    oddPDataSum k = residualKernel.dataSum (4 + k) := by
  interval_cases k <;> exact ⟨rfl, rfl⟩

/-- For positive ball-node parameters and `m < 301`, either rotation mode has magnitude at most
`2^71` after bias removal, ensuring its first-stage products fit. -/
theorem abs_oddBallMode_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {m : ℕ} (hm : m < 301)
    (isCos : Bool) :
    |((slot 74 m (cond isCos (oddBallModes u v).1 (oddBallModes u v).2) : ℝ) - 2 ^ 72)| ≤
      2 ^ 71 := by
  obtain ⟨h1, h2⟩ := oddBallModes_approx hu hv hm
  have hm' : (m : ℝ) ≤ 300 := by exact_mod_cast Nat.lt_succ_iff.mp hm
  have key : ∀ (x c : ℝ), |x - ((2 ^ 72 : ℕ) : ℝ) - 2 ^ 70 * c| ≤ 4 * (m : ℝ) → |c| ≤ 1 →
      |x - 2 ^ 72| ≤ 2 ^ 71 := by
    intro x c hx hc
    rw [Nat.cast_pow, Nat.cast_ofNat] at hx
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    obtain ⟨hc1, hc2⟩ := abs_le.mp hc
    have hp : (0 : ℝ) ≤ 2 ^ 70 := by positivity
    have e1 := mul_le_mul_of_nonneg_left hc2 hp
    have e2 := mul_le_mul_of_nonneg_left hc1 hp
    have e3 : (2 : ℝ) ^ 70 + 1200 ≤ 2 ^ 71 := by norm_num
    rw [abs_le]
    constructor <;> linarith
  cases isCos
  · rw [Bool.cond_false]
    exact key _ _ h2 (Real.abs_sin_le_one _)
  · rw [Bool.cond_true]
    exact key _ _ h1 (Real.abs_cos_le_one _)

/-- The same mode magnitude bound holds as an integer natural absolute value, supplying the packed
signed-row fit estimate. -/
theorem natAbs_oddBallMode_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {m : ℕ} (hm : m < 301)
    (isCos : Bool) :
    ((slot 74 m (cond isCos (oddBallModes u v).1 (oddBallModes u v).2) : ℤ) - 2 ^ 72).natAbs ≤
      2 ^ 71 := by
  have hr := abs_oddBallMode_le hu hv hm isCos
  have h : ((((slot 74 m (cond isCos (oddBallModes u v).1 (oddBallModes u v).2) : ℤ) -
      2 ^ 72).natAbs : ℕ) : ℝ) ≤ ((2 ^ 71 : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    exact hr
  exact Nat.cast_le.mp h

/-- The slots of the first stage are the combinations of the stored rows of `P` with the
modes. -/
theorem signedSlot_oddBallStage {u v k : ℕ} (hu : 0 < u) (hv : 0 < v) (hk : k < 3)
    (isCos : Bool) {i : ℕ} (hi : i < 3750) :
    signedSlot 128 i (oddBallStage k u v isCos) = ∑ m ∈ range 301,
      ((slot 74 m (cond isCos (oddBallModes u v).1 (oddBallModes u v).2) : ℤ) -
        ((2 ^ 72 : ℕ) : ℤ)) * signedSlot 128 i (residualKernel.dataRow (4 + k) m) := by
  have hD := residualKernel_dataSpec_P hk
  obtain ⟨e1, e2⟩ := oddPData_eq hk
  have hn : residualKernel.nrows (4 + k) = 301 := by interval_cases k <;> rfl
  have hlen : (oddPData k).length = 301 := by rw [e1, hD.length, hn]
  unfold oddBallStage
  dsimp only
  rw [e2, hD.sum, ← e1, packedRevComb_eq _ _ _ _ hlen]
  have hrow : ∀ j, (oddPData k).getD (301 - 1 - j) 0 = residualKernel.dataRow (4 + k) j := by
    intro j
    rw [ResidualKernel.dataRow, hn, ← e1]
  simp only [hrow]
  refine signedSlot_packedRowCombination (fun j hj ↦ ?_) (fun q hq ↦ ?_) hi
  · have := hD.lt j (by rw [hn]; exact hj)
    have e : residualKernel.w₁ * (residualKernel.F * residualKernel.L) = 128 * 3750 := rfl
    rw [e] at this
    exact this
  · have hw : 2 * (301 * (2 ^ 71 * 2 ^ 44)) < 2 ^ 128 := by norm_num
    refine fitsSlot_of_natAbs_le (m := 301 * (2 ^ 71 * 2 ^ 44)) ?_ hw
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ m ∈ range 301, (((slot 74 m (cond isCos (oddBallModes u v).1
            (oddBallModes u v).2) : ℤ) - ((2 ^ 72 : ℕ) : ℤ)) *
          signedSlot 128 q (residualKernel.dataRow (4 + k) m)).natAbs
        ≤ ∑ _m ∈ range 301, 2 ^ 71 * 2 ^ 44 := by
          refine sum_le_sum fun m hm ↦ ?_
          rw [Int.natAbs_mul]
          refine Nat.mul_le_mul ?_ ?_
          · have := natAbs_oddBallMode_le hu hv (mem_range.mp hm) isCos
            rwa [show ((2 ^ 72 : ℕ) : ℤ) = 2 ^ 72 by rw [Nat.cast_pow, Nat.cast_ofNat]]
          have := hD.bound m (by rw [hn]; exact mem_range.mp hm) q (by
            rw [show residualKernel.F * residualKernel.L = 3750 from rfl]; exact hq)
          rwa [show residualKernel.w₁ = 128 from rfl] at this
      _ = 301 * (2 ^ 71 * 2 ^ 44) := by rw [sum_const, card_range, smul_eq_mul]

/-! ### The coefficients -/

/-- Integer rounding by a positive natural denominator differs from the exact real quotient by at
most one half, for either numerator sign. -/
theorem abs_roundDivInt_sub_le (N : ℤ) {d : ℕ} (hd : 0 < d) :
    |(roundDivInt N d : ℝ) - N / d| ≤ 1 / 2 := by
  unfold roundDivInt
  have hd' : (0 : ℤ) < 2 * d := by positivity
  have h1 := Int.ediv_mul_le (2 * N + d) hd'.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (2 * N + d) hd'
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set q := (2 * N + d) / (2 * (d : ℤ))
  have e1 : (q : ℝ) * (2 * d) ≤ 2 * N + d := by exact_mod_cast h1
  have e2 : (2 * N + d : ℝ) < (q + 1) * (2 * d) := by exact_mod_cast h2
  have e : (q : ℝ) - N / d = ((q : ℝ) * d - N) / d := by field_simp
  rw [e, abs_div, abs_of_pos hdr, div_le_iff₀ hdr, abs_le]
  constructor <;> nlinarith

/-- The stored coefficient `C_{akml} 2^37` of the kernel `K`: slot `i = 150 a + l` of the row `m`
of the component `k` of its subtracted table `P`. -/
def oddPSlot (K : ResidualKernel) (k m i : ℕ) : ℤ := signedSlot 128 i (K.dataRow (4 + k) m)

/-- The signed slot of residual source `4+k` is exactly the odd-table coefficient decoder, keeping
the source normalization explicit. -/
theorem signedSlot_dataRow_eq (k m i : ℕ) :
    signedSlot 128 i (residualKernel.dataRow (4 + k) m) = oddPSlot residualKernel k m i := rfl

/-- The exact coefficient `c_{akl} = (cos² β / sin β) ∑_m C_{akml} sin ((2m+1)β)` at the node
`r = 32 u / v`, entry `i = 150 a + l`. -/
def oddBallExact (k u v i : ℕ) : ℝ :=
  ∑ m ∈ range 301, (oddPSlot residualKernel k m i : ℝ) / 2 ^ 37 *
    (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) *
      Real.sin ((2 * (m : ℝ) + 1) * ballBeta u v))

/-- **The first stages against the exact sums**: the slots are within the rotation errors
`∑_m 4m |C_m|` of `2^70 ∑_m C_m cos 2mβ` (`isCos`) or `2^70 ∑_m C_m sin 2mβ`. -/
theorem abs_signedSlot_oddBallStage_sub_le {u v k : ℕ} (hu : 0 < u) (hv : 0 < v) (hk : k < 3)
    (isCos : Bool) {i : ℕ} (hi : i < 3750) :
    |(signedSlot 128 i (oddBallStage k u v isCos) : ℝ) - 2 ^ 70 * ∑ m ∈ range 301,
        (oddPSlot residualKernel k m i : ℝ) * cond isCos (Real.cos (m * (2 * ballBeta u v)))
          (Real.sin (m * (2 * ballBeta u v)))| ≤
      ∑ m ∈ range 301, 4 * (m : ℝ) * |(oddPSlot residualKernel k m i : ℝ)| := by
  rw [signedSlot_oddBallStage hu hv hk isCos hi]
  simp only [signedSlot_dataRow_eq, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
  obtain ⟨h1, h2⟩ := oddBallModes_approx hu hv (mem_range.mp hm)
  rw [show ((slot 74 m (cond isCos (oddBallModes u v).1 (oddBallModes u v).2) : ℝ) -
      ((2 ^ 72 : ℕ) : ℝ)) * (oddPSlot residualKernel k m i : ℝ) -
        2 ^ 70 * ((oddPSlot residualKernel k m i : ℝ) *
        cond isCos (Real.cos (m * (2 * ballBeta u v))) (Real.sin (m * (2 * ballBeta u v)))) =
      ((slot 74 m (cond isCos (oddBallModes u v).1 (oddBallModes u v).2) : ℝ) -
        ((2 ^ 72 : ℕ) : ℝ) -
        2 ^ 70 * cond isCos (Real.cos (m * (2 * ballBeta u v)))
          (Real.sin (m * (2 * ballBeta u v)))) * (oddPSlot residualKernel k m i : ℝ) by ring,
    abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  cases isCos
  · rw [Bool.cond_false, Bool.cond_false]
    exact h2
  · rw [Bool.cond_true, Bool.cond_true]
    exact h1

/-- The exact coefficient from the two sums: `cos² β (S_c + cot β S_s) / 2^37`. -/
theorem oddBallExact_eq {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (k i : ℕ) :
    oddBallExact k u v i = 121 * (v : ℝ) ^ 2 / oddBallDen u v *
      (∑ m ∈ range 301, (oddPSlot residualKernel k m i : ℝ) * Real.cos (m * (2 * ballBeta u v)) +
        11 * v / (16 * u) *
          ∑ m ∈ range 301,
            (oddPSlot residualKernel k m i : ℝ) * Real.sin (m * (2 * ballBeta u v))) / 2 ^ 37 := by
  unfold oddBallExact
  simp only [cos_sq_div_sin_mul_sin_odd hu hv]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-! ### The packed coefficients -/

/-- A window of `n` slots of width `w` is below `2 ^ (w n)`. -/
theorem slotWindow_lt_pow (w o n x : ℕ) : slotWindow w o n x < 2 ^ (w * n) :=
  window_lt w o n x

section Packed

variable {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
include hu hv

/-- The first rational ball weight is at most its scale `2^80`, since it approximates the squared
cosine of the compactified node. -/
theorem oddBallWA_le : oddBallWA u v ≤ 2 ^ 80 := by
  have hD := oddBallDen_pos hu hv
  change 2 ^ 80 * (121 * (v * v)) / oddBallDen u v ≤ 2 ^ 80
  rw [Nat.div_le_iff_le_mul_add_pred hD]
  rw [oddBallDen_eq]
  nlinarith [Nat.zero_le (u * u), Nat.zero_le (oddBallDen u v - 1)]

/-- Under `v ≤ 2^15*u`, the cotangent-weighted ball factor is below `2^95`, providing the packing
bound near the radial origin. -/
theorem oddBallWB_lt (hvu : v ≤ 2 ^ 15 * u) : oddBallWB u v < 2 ^ 95 := by
  have hD := oddBallDen_pos hu hv
  change 2 ^ 80 * (1331 * (v * (v * v))) / (16 * u * oddBallDen u v) < 2 ^ 95
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) hD), oddBallDen_eq]
  have h1 : 1331 * v < 2 ^ 15 * (1936 * u) := by omega
  have hvv : 0 < v * v := Nat.mul_pos hv hv
  calc 2 ^ 80 * (1331 * (v * (v * v))) = 2 ^ 80 * (v * v) * (1331 * v) := by ring
    _ < 2 ^ 80 * (v * v) * (2 ^ 15 * (1936 * u)) :=
        Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (by positivity) hvv)
    _ = 2 ^ 95 * (16 * u * (121 * (v * v))) := by ring
    _ ≤ 2 ^ 95 * (16 * u * (121 * (v * v) + 256 * (u * u))) := by
        gcongr
        omega

/-- Under the node-ratio guard, the chosen offset cancels both stage biases exactly to
`2^230+2^139`, separating the final coefficient bias from half-unit rounding. -/
theorem oddBallOffset_add (hvu : v ≤ 2 ^ 15 * u) :
    oddBallOffset u v + (oddBallWA u v + oddBallWB u v) * 2 ^ 127 = 2 ^ 230 + 2 ^ 139 := by
  have h1 := oddBallWA_le hu hv
  have h2 := oddBallWB_lt hu hv hvu
  have h3 : (oddBallWA u v + oddBallWB u v) * 2 ^ 127 ≤ 2 ^ 230 + 2 ^ 139 :=
    calc (oddBallWA u v + oddBallWB u v) * 2 ^ 127 ≤ (2 ^ 80 + 2 ^ 95) * 2 ^ 127 := by
          gcongr
      _ ≤ 2 ^ 230 + 2 ^ 139 := by norm_num
  change 2 ^ 230 + 2 ^ 139 - (oddBallWA u v + oddBallWB u v) * 2 ^ 127 +
    (oddBallWA u v + oddBallWB u v) * 2 ^ 127 = _
  omega

/-- Slot `i` of the packed coefficients is the rounded combination of the biased stage slots. -/
theorem slot_oddBallPacked (hvu : v ≤ 2 ^ 15 * u) (k : ℕ) {i : ℕ} (hi : i < 3750) :
    slot 256 i (oddBallPacked k u v) =
      (slot 128 i (oddBallStage k u v true) * oddBallWA u v +
        slot 128 i (oddBallStage k u v false) * oddBallWB u v + oddBallOffset u v) / 2 ^ 140 := by
  have hWA := oddBallWA_le hu hv
  have hWB := oddBallWB_lt hu hv hvu
  have hOff : oddBallOffset u v ≤ 2 ^ 230 + 2 ^ 139 := Nat.sub_le _ _
  have hwin : ∀ x, slotWindow 128 0 3750 x < 2 ^ (128 * 3750) := slotWindow_lt_pow 128 0 3750
  have hsp : ∀ x, spread 128 256 12 (slotWindow 128 0 3750 x) =
      packSlots 256 3750 fun q ↦ slot 128 q x := fun x ↦ by
    rw [ResidualKernel.spread_eq_packSlots (by norm_num) (by norm_num) (hwin x)]
    exact packSlots_congr fun q hq ↦ by rw [slot_slotWindow hq, Nat.add_zero]
  set f : ℕ → ℕ := fun q ↦ slot 128 q (oddBallStage k u v true) * oddBallWA u v +
    slot 128 q (oddBallStage k u v false) * oddBallWB u v + oddBallOffset u v
  have hf : ∀ q < 3750, f q < 2 ^ 256 := fun q _ ↦ by
    have h1 := slot_lt 128 q (oddBallStage k u v true)
    have h2 := slot_lt 128 q (oddBallStage k u v false)
    calc f q ≤ 2 ^ 128 * 2 ^ 80 + 2 ^ 128 * 2 ^ 95 + (2 ^ 230 + 2 ^ 139) :=
          add_le_add (add_le_add (Nat.mul_le_mul h1.le hWA) (Nat.mul_le_mul h2.le hWB.le)) hOff
      _ < 2 ^ 256 := by norm_num
  have hP : Nat.add (Nat.add
      (Nat.mul (spread 128 256 12 (slotWindow 128 0 3750 (oddBallStage k u v true)))
        (oddBallWA u v))
      (Nat.mul (spread 128 256 12 (slotWindow 128 0 3750 (oddBallStage k u v false)))
        (oddBallWB u v)))
      (constSlots 256 3750 (oddBallOffset u v)) = packSlots 256 3750 f := by
    simp only [Nat.add_eq, Nat.mul_eq]
    rw [hsp, hsp, constSlots_eq (by norm_num), mul_comm _ (oddBallWA u v),
      mul_comm _ (oddBallWB u v), mul_packSlots, mul_packSlots, packSlots_add,
      packSlots_add]
    exact packSlots_congr fun q _ ↦ by simp only [f]; ring
  unfold oddBallPacked
  rw [hP, show (Nat.sub (2 ^ 116) 1 : ℕ) = Nat.sub (2 ^ (256 - 140)) 1 from rfl,
    land_shiftRight_packSlots (by norm_num) (by norm_num) hf,
    slot_packed_eq (fun q hq ↦ lt_of_le_of_lt (Nat.div_le_self _ _) (hf q hq)), ite_eq_left hi]

end Packed

/-- The coefficient of the entry `i = 150 a + l` of the component `k` at `r = 32 u / v` on the
grid `2^-47`. -/
def oddBallCoef (k u v i : ℕ) : ℤ := (slot 256 i (oddBallPacked k u v) : ℤ) - 2 ^ 90

/-- The coefficient is the rounding `⌊(W_A A + W_B B + 2^139) / 2^140⌋` of the combination of the
signed stage slots. -/
theorem oddBallCoef_eq {u v : ℕ} (hv : 0 < v) (hvu : v ≤ 2 ^ 15 * u) (k : ℕ)
    {i : ℕ} (hi : i < 3750) :
    oddBallCoef k u v i = (signedSlot 128 i (oddBallStage k u v true) * oddBallWA u v +
      signedSlot 128 i (oddBallStage k u v false) * oddBallWB u v + 2 ^ 139) / 2 ^ 140 := by
  have hu : 0 < u := by omega
  have hO := oddBallOffset_add hu hv hvu
  unfold oddBallCoef
  rw [slot_oddBallPacked hu hv hvu k hi, Int.natCast_ediv]
  unfold signedSlot
  rw [show slotBias 128 = 2 ^ 127 from slotBias_succ 127]
  have hO' : (oddBallOffset u v : ℤ) = 2 ^ 230 + 2 ^ 139 -
      ((oddBallWA u v : ℤ) + oddBallWB u v) * 2 ^ 127 := by
    have := congrArg (fun n : ℕ ↦ (n : ℤ)) hO
    push_cast at this
    linarith
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hO', show ((slot 128 i (oddBallStage k u v true) : ℤ) * oddBallWA u v +
      (slot 128 i (oddBallStage k u v false) : ℤ) * oddBallWB u v +
      (2 ^ 230 + 2 ^ 139 - ((oddBallWA u v : ℤ) + oddBallWB u v) * 2 ^ 127)) =
      (((slot 128 i (oddBallStage k u v true) : ℤ) - 2 ^ 127) * oddBallWA u v +
        ((slot 128 i (oddBallStage k u v false) : ℤ) - 2 ^ 127) * oddBallWB u v + 2 ^ 139) +
        2 ^ 90 * 2 ^ 140 by ring, Int.add_mul_ediv_right _ _ (by norm_num)]
  ring

private theorem abs_round_sub_le (Y : ℤ) :
    |(((Y + 2 ^ 139) / 2 ^ 140 : ℤ) : ℝ) - Y / 2 ^ 140| ≤ 1 / 2 := by
  have hd : (0 : ℤ) < 2 ^ 140 := by positivity
  have h1 := Int.ediv_mul_le (Y + 2 ^ 139) hd.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (Y + 2 ^ 139) hd
  set q := (Y + 2 ^ 139) / 2 ^ 140
  have e1 : (q : ℝ) * 2 ^ 140 ≤ Y + 2 ^ 139 := by exact_mod_cast h1
  have e2 : (Y + 2 ^ 139 : ℝ) < (q + 1) * 2 ^ 140 := by exact_mod_cast h2
  have e : (q : ℝ) - Y / 2 ^ 140 = ((q : ℝ) * 2 ^ 140 - Y) / 2 ^ 140 := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 140), div_le_iff₀ (by positivity),
    abs_le]
  constructor <;> nlinarith

private theorem abs_signedSlot128_le (i x : ℕ) : |(signedSlot 128 i x : ℝ)| ≤ 2 ^ 127 := by
  have h := slot_lt 128 i x
  unfold signedSlot
  rw [show slotBias 128 = 2 ^ 127 from slotBias_succ 127]
  have h' : ((slot 128 i x : ℕ) : ℝ) < 2 ^ 128 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ((slot 128 i x : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- **The odd P coefficients at the ball nodes.** On the grid `2^-47`, within `1/2` (the final
rounding), `2^-12` (the weights) and `2^-60 (1 + 11v/(16u)) ∑_m 4m |C_m|` (the rotation errors)
of the exact coefficient. -/
theorem abs_oddBallCoef_sub_le {u v k i : ℕ} (hv : 0 < v) (hvu : v ≤ 2 ^ 15 * u)
    (hk : k < 3) (hi : i < 3750) :
    |(oddBallCoef k u v i : ℝ) - 2 ^ 47 * oddBallExact k u v i| ≤
      1 / 2 + 1 / 2 ^ 12 + (1 + 11 * v / (16 * u)) / 2 ^ 60 *
        ∑ m ∈ range 301, 4 * (m : ℝ) * |(oddPSlot residualKernel k m i : ℝ)| := by
  have hu : 0 < u := by omega
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hDr : (0 : ℝ) < oddBallDen u v := by exact_mod_cast oddBallDen_pos hu hv
  obtain ⟨A, hA⟩ : ∃ A : ℤ, signedSlot 128 i (oddBallStage k u v true) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, signedSlot 128 i (oddBallStage k u v false) = B := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      ∑ m ∈ range 301, 4 * (m : ℝ) * |(oddPSlot residualKernel k m i : ℝ)| = E := ⟨_, rfl⟩
  obtain ⟨Sc, hSc⟩ : ∃ x : ℝ,
      ∑ m ∈ range 301, (oddPSlot residualKernel k m i : ℝ) * Real.cos (m * (2 * ballBeta u v)) =
        x := ⟨_, rfl⟩
  obtain ⟨Ss, hSs⟩ : ∃ x : ℝ,
      ∑ m ∈ range 301, (oddPSlot residualKernel k m i : ℝ) * Real.sin (m * (2 * ballBeta u v)) =
        x := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 11 * (v : ℝ) / (16 * u) = c := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, 121 * (v : ℝ) ^ 2 / oddBallDen u v = w := ⟨_, rfl⟩
  rw [hE, hc]
  have hAc : |(A : ℝ) - 2 ^ 70 * Sc| ≤ E := by
    have := abs_signedSlot_oddBallStage_sub_le hu hv hk true hi
    rw [hA, hE] at this
    simpa only [Bool.cond_true, hSc] using this
  have hBs : |(B : ℝ) - 2 ^ 70 * Ss| ≤ E := by
    have := abs_signedSlot_oddBallStage_sub_le hu hv hk false hi
    rw [hB, hE] at this
    simpa only [Bool.cond_false, hSs] using this
  have hA1 : |(A : ℝ)| ≤ 2 ^ 127 := hA ▸ abs_signedSlot128_le i _
  have hB1 : |(B : ℝ)| ≤ 2 ^ 127 := hB ▸ abs_signedSlot128_le i _
  have hexact : oddBallExact k u v i = w * (Sc + c * Ss) / 2 ^ 37 := by
    rw [oddBallExact_eq hu hv, hSc, hSs, hc, hw]
  have hWA : |(oddBallWA u v : ℝ) - 2 ^ 80 * w| ≤ 1 := by
    have h := abs_natCast_div_sub_le (2 ^ 80 * (121 * (v * v))) (oddBallDen u v)
      (oddBallDen_pos hu hv)
    have e : ((2 ^ 80 * (121 * (v * v)) : ℕ) : ℝ) / oddBallDen u v = 2 ^ 80 * w := by
      rw [← hw]; push_cast; ring
    rw [e] at h
    exact h
  have hWB : |(oddBallWB u v : ℝ) - 2 ^ 80 * (w * c)| ≤ 1 := by
    have h := abs_natCast_div_sub_le (2 ^ 80 * (1331 * (v * (v * v)))) (16 * u * oddBallDen u v)
      (Nat.mul_pos (by omega) (oddBallDen_pos hu hv))
    have e : ((2 ^ 80 * (1331 * (v * (v * v))) : ℕ) : ℝ) / ((16 * u * oddBallDen u v : ℕ) : ℝ) =
        2 ^ 80 * (w * c) := by
      rw [← hw, ← hc]; push_cast; field_simp; ring
    rw [e] at h
    exact h
  have hw0 : 0 ≤ w := by rw [← hw]; positivity
  have hw1 : w ≤ 1 := by
    rw [← hw, div_le_one hDr, cast_oddBallDen]
    have : (0 : ℝ) ≤ 256 * (u : ℝ) ^ 2 := by positivity
    linarith
  have hc0 : 0 ≤ c := by rw [← hc]; positivity
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hAc
  have hq := abs_round_sub_le (A * oddBallWA u v + B * oddBallWB u v)
  rw [oddBallCoef_eq hv hvu k hi, hA, hB]
  set q : ℤ := (A * oddBallWA u v + B * oddBallWB u v + 2 ^ 139) / 2 ^ 140
  have key : (q : ℝ) - 2 ^ 47 * oddBallExact k u v i =
      ((q : ℝ) - ((A * oddBallWA u v + B * oddBallWB u v : ℤ) : ℝ) / 2 ^ 140) +
        ((oddBallWA u v : ℝ) - 2 ^ 80 * w) * A / 2 ^ 140 +
        ((oddBallWB u v : ℝ) - 2 ^ 80 * (w * c)) * B / 2 ^ 140 +
        w * ((A : ℝ) - 2 ^ 70 * Sc) / 2 ^ 60 + w * c * ((B : ℝ) - 2 ^ 70 * Ss) / 2 ^ 60 := by
    rw [hexact]
    push_cast
    ring
  have b2 : |((oddBallWA u v : ℝ) - 2 ^ 80 * w) * A / 2 ^ 140| ≤ 1 / 2 ^ 13 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 140), div_le_iff₀
      (by positivity)]
    calc _ ≤ 1 * 2 ^ 127 := mul_le_mul hWA hA1 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 13 * 2 ^ 140 := by norm_num
  have b3 : |((oddBallWB u v : ℝ) - 2 ^ 80 * (w * c)) * B / 2 ^ 140| ≤ 1 / 2 ^ 13 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 140), div_le_iff₀
      (by positivity)]
    calc _ ≤ 1 * 2 ^ 127 := mul_le_mul hWB hB1 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 13 * 2 ^ 140 := by norm_num
  have b4 : |w * ((A : ℝ) - 2 ^ 70 * Sc) / 2 ^ 60| ≤ E / 2 ^ 60 := by
    rw [abs_div, abs_mul, abs_of_nonneg hw0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc w * |(A : ℝ) - 2 ^ 70 * Sc| ≤ 1 * E := mul_le_mul hw1 hAc (abs_nonneg _) (by norm_num)
      _ = E := one_mul E
  have b5 : |w * c * ((B : ℝ) - 2 ^ 70 * Ss) / 2 ^ 60| ≤ c * E / 2 ^ 60 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hc0,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc w * c * |(B : ℝ) - 2 ^ 70 * Ss| ≤ 1 * c * E :=
          mul_le_mul (mul_le_mul_of_nonneg_right hw1 hc0) hBs (abs_nonneg _) (by positivity)
      _ = c * E := by ring
  rw [key]
  calc _ ≤ 1 / 2 + 1 / 2 ^ 13 + 1 / 2 ^ 13 + E / 2 ^ 60 + c * E / 2 ^ 60 := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ b2)) b3))
          b4)) b5)
        exact hq
    _ = 1 / 2 + 1 / 2 ^ 12 + (1 + c) / 2 ^ 60 * E := by ring

/-! ### The frequencies -/

/-- Every odd-table angular frequency is positive, including the even swirl branch, so elementary
rows have two distinct symmetric slots. -/
theorem oddBallFreq_pos (k l : ℕ) : 0 < oddBallFreq k l := by
  unfold oddBallFreq
  cases Nat.beq k 2 <;> simp

/-- For angular index below 150, every odd-table component frequency is at most 300, fitting the
centered 601-slot angular window. -/
theorem oddBallFreq_le {k l : ℕ} (hl : l < 150) : oddBallFreq k l ≤ 300 := by
  unfold oddBallFreq
  cases Nat.beq k 2 <;> simp <;> omega

end NavierStokes.Nonuniqueness.Determinant
