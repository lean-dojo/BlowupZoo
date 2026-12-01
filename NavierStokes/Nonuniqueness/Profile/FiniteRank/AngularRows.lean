/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ThetaModeForms
public import CAS.Numerics.PairPolynomial
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FactorNodes
public import CAS.Numerics.TwoStageRows
public import CAS.Numerics.MatrixPositivity

/-!
# Stored angular rows at the nodes in `θ`

The seven angular parts of the factor tables (`angularPart`: radial, its `θ`-derivative, polar,
its `θ`-derivative, swirl, its `θ`-derivative, swirl over `sin θ`) are combinations
`∑_k (c_{lk} / 2^{e}) Θ ι (f k)` of single modes (`angularPart_eq_modes`). A stored angular row
holds, in slots over the nodes `θ_b = b π / (2P)`, integers `Θ_{lb}` with
`λ_l Θ_{lb} / 2^q` close to the angular part, `λ_l = 4 (2l+2)(2l+3)` for the polar kinds and
`1` otherwise. The check of a row (`angularRowCheck`) evaluates the combination with the
coefficients truncated by `2^r` of node rows holding the stored words (`angularValueTrunc`, one
packed sum) and compares it slot by slot; a passing check bounds the error of the row against
the exact angular part by `T / 2^62 + 2 λ_l / 2^q + 2 (L + 1) (2^r - 1) / 2^e`, where `T`
bounds the absolute coefficient sum (`abs_angularPart_sub_angularRow_le`), and bounds the
angular part by `T` (`abs_angularPart_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.SpectralProfile (conversionNumerator conversionNumeratorFast
  centralBinomLiteral conversionNumeratorFast_eq)

/-! ### The angular parts and their modes -/

/-- The angular part of kind `0, …, 6`. -/
def angularPart (L kind : ℕ) (Θ : Fin 2 → ℕ → ℝ) (l : Fin L) : ℝ :=
  match kind with
  | 0 => radialPart L Θ l
  | 1 => radialDθPart L Θ l
  | 2 => polarPart L Θ l
  | 3 => polarDθPart L Θ l
  | 4 => swirlPart Θ l
  | 5 => swirlDθPart Θ l
  | _ => swirlDivSinPart Θ l

/-- The number of modes of an angular part. -/
def angularCount (L kind : ℕ) : ℕ := cond (Nat.blt kind 4) (L + 1) L

/-- The exponent of the common denominator of an angular part. -/
def angularDenExp (L kind : ℕ) : ℕ := cond (Nat.blt kind 4) (4 * L) 0

/-- `0` for the cosine modes, `1` for the sine modes. -/
def angularIota (kind : ℕ) : Fin 2 :=
  cond (Nat.beq kind 1 || Nat.beq kind 2 || Nat.beq kind 4) 1 0

/-- The frequency of mode `k`. -/
def angularFreq (kind k : ℕ) : ℕ := cond (Nat.beq kind 4 || Nat.beq kind 5) (2 * k + 1) (2 * k)

/-- The coefficients of the modes, as pairs of natural numbers, from the stored central
binomial coefficients. -/
def angularCoeffPair (L kind l k : ℕ) : ℕ × ℕ :=
  match kind with
  | 0 => (conversionNumeratorFast L l k, 0)
  | 1 => (0, Nat.mul (conversionNumeratorFast L l k) (2 * k))
  | 2 => (Nat.mul (conversionNumeratorFast L l k) (2 * k), 0)
  | 3 => (Nat.mul (conversionNumeratorFast L l k) (4 * (k * k)), 0)
  | 4 => (cond (Nat.beq k l) 1 0, 0)
  | 5 => (cond (Nat.beq k l) (2 * k + 1) 0, 0)
  | _ => (cond (Nat.ble k l) (cond (Nat.beq k 0) 1 2) 0, 0)

/-- The scale `λ_l` of the stored rows: `4 μ_l` for the polar kinds, `1` otherwise. -/
def angularScale (kind l : ℕ) : ℕ :=
  cond (Nat.beq kind 2 || Nat.beq kind 3) (4 * ((2 * l + 2) * (2 * l + 3))) 1

/-- Checked central binomial coefficients give the finite mode expansion of every angular kind, with
its signed coefficient pairs and prescribed denominator scale. -/
theorem angularPart_eq_modes {L : ℕ} (hcb : ∀ n < 303, slot 640 n centralBinomLiteral =
    centralBinomRec n) (hL : 2 * L + 1 < 303) (kind : ℕ) (Θ : Fin 2 → ℕ → ℝ) (l : Fin L) :
    angularPart L kind Θ l = ∑ k ∈ range (angularCount L kind),
      (pairValue (angularCoeffPair L kind l k) : ℝ) / 2 ^ angularDenExp L kind *
        Θ (angularIota kind) (angularFreq kind k) := by
  have hfast : ∀ k ∈ range (L + 1), conversionNumeratorFast L l k = conversionNumerator L l k :=
    fun k hk ↦ conversionNumeratorFast_eq hcb (by have := mem_range.mp hk; have := l.isLt; omega)
  match kind with
  | 0 =>
    rw [angularPart, radialPart_eq_modes, show angularCount L 0 = L + 1 from rfl,
      show angularDenExp L 0 = 4 * L from rfl, show angularIota 0 = 0 from rfl]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [show angularFreq 0 k = 2 * k from rfl, angularCoeffPair, pairValue, hfast k hk]
    push_cast
    ring
  | 1 =>
    rw [angularPart, radialDθPart_eq_modes, show angularCount L 1 = L + 1 from rfl,
      show angularDenExp L 1 = 4 * L from rfl, show angularIota 1 = 1 from rfl]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [show angularFreq 1 k = 2 * k from rfl, angularCoeffPair, pairValue, Nat.mul_eq,
      hfast k hk]
    push_cast
    ring
  | 2 =>
    rw [angularPart, polarPart_eq_modes, show angularCount L 2 = L + 1 from rfl,
      show angularDenExp L 2 = 4 * L from rfl, show angularIota 2 = 1 from rfl]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [show angularFreq 2 k = 2 * k from rfl, angularCoeffPair, pairValue, Nat.mul_eq,
      hfast k hk]
    push_cast
    ring
  | 3 =>
    rw [angularPart, polarDθPart_eq_modes, show angularCount L 3 = L + 1 from rfl,
      show angularDenExp L 3 = 4 * L from rfl, show angularIota 3 = 0 from rfl]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [show angularFreq 3 k = 2 * k from rfl, angularCoeffPair, pairValue, Nat.mul_eq,
      hfast k hk]
    push_cast
    ring
  | 4 =>
    rw [angularPart, swirlPart_eq_modes, show angularCount L 4 = L from rfl,
      show angularDenExp L 4 = 0 from rfl, show angularIota 4 = 1 from rfl]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show angularFreq 4 k = 2 * k + 1 from rfl, angularCoeffPair, pairValue]
    by_cases h : k = (l : ℕ)
    · simp [swirlIdentityCoeff, h]
    · have : Nat.beq k l = false := by
        rw [Bool.eq_false_iff]; exact fun h' ↦ h (Nat.eq_of_beq_eq_true h')
      simp [swirlIdentityCoeff, h, this]
  | 5 =>
    rw [angularPart, swirlDθPart_eq_modes, show angularCount L 5 = L from rfl,
      show angularDenExp L 5 = 0 from rfl, show angularIota 5 = 0 from rfl]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show angularFreq 5 k = 2 * k + 1 from rfl, angularCoeffPair, pairValue]
    by_cases h : k = (l : ℕ)
    · simp [swirlIdentityCoeff, h]
    · have : Nat.beq k l = false := by
        rw [Bool.eq_false_iff]; exact fun h' ↦ h (Nat.eq_of_beq_eq_true h')
      simp [swirlIdentityCoeff, h, this]
  | n + 6 =>
    rw [show angularPart L (n + 6) Θ l = swirlDivSinPart Θ l from rfl, swirlDivSinPart_eq_modes,
      show angularCount L (n + 6) = L from rfl,
      show angularDenExp L (n + 6) = 0 from rfl, show angularIota (n + 6) = 0 from rfl]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show angularFreq (n + 6) k = 2 * k from rfl,
      show angularCoeffPair L (n + 6) l k = (cond (Nat.ble k l) (cond (Nat.beq k 0) 1 2) 0, 0)
        from rfl, pairValue]
    by_cases h : k ≤ (l : ℕ) <;> by_cases h0 : k = 0
    · simp [swirlQuotientCoeff, h0]
    · have h0' : Nat.beq k 0 = false := by
        rw [Bool.eq_false_iff]; exact fun h' ↦ h0 (Nat.eq_of_beq_eq_true h')
      simp [swirlQuotientCoeff, h, h0, h0']
    · omega
    · simp [swirlQuotientCoeff, h, h0]

/-! ### The values from the stored words -/

/-- The truncation exponent of the coefficients: `R` for the kinds with the common denominator
`2^(4L)`, none for the swirl kinds. -/
def angularShift (R kind : ℕ) : ℕ := cond (Nat.blt kind 4) R 0

/-- The truncated coefficient `⌊c⁺ / 2^r⌋ - ⌊c⁻ / 2^r⌋` as a pair. -/
def angularTruncPair (L R kind l k : ℕ) : ℕ × ℕ :=
  (Nat.shiftRight (angularCoeffPair L kind l k).1 (angularShift R kind),
    Nat.shiftRight (angularCoeffPair L kind l k).2 (angularShift R kind))

/-- The packed values `∑_k c̃_{lk} G_k(b)` at the nodes `b ≤ P` of the truncated coefficients
with the node rows `G ι f` of width `w` and coefficient offset `α`. -/
def angularValueTrunc (L P w R α kind l : ℕ) (G : ℕ → ℕ → ℕ) : ℕ :=
  packedRowCombination w (P + 1) (angularCount L kind) α
    (fun k ↦ Nat.sub (Nat.add α (angularTruncPair L R kind l k).1)
      (angularTruncPair L R kind l k).2)
    (fun k ↦ G (angularIota kind) (angularFreq kind k))

/-- The comparisons of `angularRowCheck` for given packed values `V`. The values enter as an
argument, so that compiled code computes them once per row. -/
@[noinline] def angularRowCheckWith (V L P w R α T q w₂ t kind l Θrow : ℕ) : Bool :=
  Nat.blt Θrow (2 ^ (w₂ * (P + 1))) &&
    natAll (angularCount L kind) (fun k ↦ Nat.ble (angularTruncPair L R kind l k).2 α &&
      Nat.ble (pairAbs (angularTruncPair L R kind l k)) α) &&
    Nat.ble (natSum (angularCount L kind) fun k ↦ pairAbs (angularCoeffPair L kind l k))
      (Nat.mul T (2 ^ angularDenExp L kind)) &&
    natAll (P + 1) fun b ↦ Nat.ble (slotAbs w₂ b Θrow) t &&
      Nat.ble (pairAbs
        (Nat.add (Nat.mul (slot w b V) (2 ^ (angularShift R kind + q)))
          (Nat.mul (Nat.mul (angularScale kind l) (2 ^ (angularDenExp L kind + 62)))
            (slotBias w₂)),
        Nat.add (Nat.mul (slotBias w) (2 ^ (angularShift R kind + q)))
          (Nat.mul (Nat.mul (angularScale kind l) (2 ^ (angularDenExp L kind + 62)))
            (slot w₂ b Θrow))))
        (Nat.mul 2 (Nat.mul (angularScale kind l) (2 ^ (angularDenExp L kind + 62))))

/-- The check of the stored angular row `Θrow` of kind `kind` and index `l` with the node rows
`G`: the row fits `P + 1` slots of width `w₂` bounded by `t`; the truncated coefficients are
bounded by `α` and the absolute coefficient sum by `T 2^e`; every slot is within two units of
`2^q` times the truncated combination over `λ_l`. -/
def angularRowCheck (L P w R α T q w₂ t kind l Θrow : ℕ) (G : ℕ → ℕ → ℕ) : Bool :=
  angularRowCheckWith (angularValueTrunc L P w R α kind l G) L P w R α T q w₂ t kind l Θrow

/-- Node rows of width `w` holding the stored words of the rule in `θ` for the frequencies up
to `F`. -/
def NodeRowsSound (P lit w F : ℕ) (G : ℕ → ℕ → ℕ) : Prop :=
  (∀ ι f, ι < 2 → f ≤ F → G ι f < 2 ^ (w * (P + 1))) ∧
    ∀ ι f b, ι < 2 → f ≤ F → b ≤ P →
      signedSlot w b (G ι f) = signedSlot 64 (2 * (f * b % (4 * P)) + ι) lit

/-! ### What a passing check gives -/

private theorem abs_coeff_sum_le {L T kind l : ℕ}
    (h : natSum (angularCount L kind) (fun k ↦ pairAbs (angularCoeffPair L kind l k)) ≤
      T * 2 ^ angularDenExp L kind) :
    ∑ k ∈ range (angularCount L kind), |(pairValue (angularCoeffPair L kind l k) : ℝ)| /
      2 ^ angularDenExp L kind ≤ T := by
  rw [← sum_div, div_le_iff₀ (by positivity)]
  have h' : ((natSum (angularCount L kind) fun k ↦ pairAbs (angularCoeffPair L kind l k) : ℕ) :
      ℝ) ≤ (T * 2 ^ angularDenExp L kind : ℕ) := by exact_mod_cast h
  rw [natSum_eq_sum] at h'
  push_cast at h'
  refine le_trans (le_of_eq (sum_congr rfl fun k _ ↦ ?_)) h'
  have := cast_pairAbs (angularCoeffPair L kind l k)
  rw [← Int.cast_abs, ← this]
  rfl

/-- A passing check bounds the angular part at every angle by `T`. -/
theorem abs_angularPart_le {L P w R α T q w₂ t kind : ℕ} {l : Fin L} {Θrow : ℕ}
    {G : ℕ → ℕ → ℕ} (h : angularRowCheck L P w R α T q w₂ t kind l Θrow G = true)
    (hcb : ∀ n < 303, slot 640 n centralBinomLiteral = centralBinomRec n) (hL : 2 * L + 1 < 303)
    (θ : ℝ) : |angularPart L kind (trigModes θ) l| ≤ T := by
  simp only [angularRowCheck, angularRowCheckWith, Bool.and_eq_true, Nat.ble_eq] at h
  rw [angularPart_eq_modes hcb hL]
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum fun k _ ↦ ?_)
    (abs_coeff_sum_le h.1.2))
  rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ angularDenExp L kind)]
  exact mul_le_of_le_one_right (by positivity) (abs_trigMode_le_one _ _)

/-- A passing check makes the stored row fit its slots, with slots bounded by `t`. -/
theorem angularRow_bounds {L P w R α T q w₂ t kind : ℕ} {l : ℕ} {Θrow : ℕ}
    {G : ℕ → ℕ → ℕ} (h : angularRowCheck L P w R α T q w₂ t kind l Θrow G = true) :
    Θrow < 2 ^ (w₂ * (P + 1)) ∧ ∀ b < P + 1, (signedSlot w₂ b Θrow).natAbs ≤ t := by
  simp only [angularRowCheck, angularRowCheckWith, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq] at h
  refine ⟨h.1.1.1, fun b hb ↦ ?_⟩
  have hb' := natAll_spec h.2 hb
  simp only [Bool.and_eq_true, Nat.ble_eq] at hb'
  have := cast_slotAbs w₂ b Θrow
  rw [Int.abs_eq_natAbs] at this
  omega

private theorem sub_shift_mem (a r : ℕ) :
    0 ≤ ((a : ℤ) - 2 ^ r * ((a >>> r : ℕ) : ℤ)) ∧
      ((a : ℤ) - 2 ^ r * ((a >>> r : ℕ) : ℤ)) ≤ 2 ^ r - 1 := by
  have h := Nat.div_add_mod a (2 ^ r)
  have hm := Nat.mod_lt a (show 0 < 2 ^ r by positivity)
  rw [Nat.shiftRight_eq_div_pow]
  have : ((a : ℤ) - 2 ^ r * ((a / 2 ^ r : ℕ) : ℤ)) = ((a % 2 ^ r : ℕ) : ℤ) := by
    have h' : ((2 ^ r * (a / 2 ^ r) + a % 2 ^ r : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith
  rw [this]
  have : (a % 2 ^ r : ℕ) + 1 ≤ 2 ^ r := hm
  have : ((a % 2 ^ r : ℕ) : ℤ) + 1 ≤ 2 ^ r := by exact_mod_cast this
  exact ⟨by positivity, by linarith⟩

/-- A passing check bounds the error of the stored row at the node `θ_b = b π / (2P)`:
`|τ_l(θ_b) - λ_l Θ_{lb} / 2^q| ≤ T / 2^62 + 2 λ_l / 2^q + 2 (L + 1) (2^r - 1) / 2^e`. -/
theorem abs_angularPart_sub_angularRow_le {L P w R α T q w₂ t kind : ℕ} {l : Fin L}
    {Θrow : ℕ} {G : ℕ → ℕ → ℕ} (h : angularRowCheck L P w R α T q w₂ t kind l Θrow G = true)
    {lit : ℕ} (hG : NodeRowsSound P lit w (2 * L + 1) G)
    (hcb : ∀ n < 303, slot 640 n centralBinomLiteral = centralBinomRec n) (hL : 2 * L + 1 < 303)
    (hP : 0 < P) (hlit : WordsSound P lit) (hw : 2 * (L + 1) * α * 2 ^ 63 < 2 ^ w)
    {b : ℕ} (hb : b ≤ P) :
    |angularPart L kind (trigModes ((b : ℝ) * Real.pi / (2 * P))) l -
        (angularScale kind l : ℝ) * (signedSlot w₂ b Θrow : ℝ) / 2 ^ q| ≤
      (T : ℝ) / 2 ^ 62 + 2 * (angularScale kind l : ℝ) / 2 ^ q +
        2 * (L + 1) * (2 ^ angularShift R kind - 1) / 2 ^ angularDenExp L kind := by
  simp only [angularRowCheck, angularRowCheckWith, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq] at h
  obtain ⟨⟨⟨_, hcoef⟩, hsum⟩, hnodes⟩ := h
  set cnt := angularCount L kind
  set e := angularDenExp L kind
  set r := angularShift R kind
  set c : ℕ → ℤ := fun k ↦ pairValue (angularCoeffPair L kind l k)
  set ct : ℕ → ℤ := fun k ↦ pairValue (angularTruncPair L R kind l k)
  set lam : ℕ := angularScale kind l
  set V := angularValueTrunc L P w R α kind l G
  set sw : ℕ → ℤ := fun k ↦ signedSlot 64 (2 * (angularFreq kind k * b % (4 * P)) +
    (angularIota kind : ℕ)) lit
  have hcnt : cnt ≤ L + 1 := by
    simp only [cnt, angularCount]; cases Nat.blt kind 4 <;> simp
  have hι : (angularIota kind : ℕ) < 2 := (angularIota kind).isLt
  have hf : ∀ k < cnt, angularFreq kind k ≤ 2 * L + 1 := by
    intro k hk
    simp only [angularFreq]
    cases (Nat.beq kind 4 || Nat.beq kind 5) <;> simp <;> omega
  have hcoef' : ∀ k < cnt, (angularTruncPair L R kind l k).2 ≤ α ∧
      pairAbs (angularTruncPair L R kind l k) ≤ α := fun k hk ↦ by
    have := natAll_spec hcoef hk
    simpa only [Bool.and_eq_true, Nat.ble_eq] using this
  have hRk : ∀ k < cnt, ((Nat.sub (Nat.add α (angularTruncPair L R kind l k).1)
      (angularTruncPair L R kind l k).2 : ℕ) : ℤ) - α = ct k := fun k hk ↦ by
    have h2 := (hcoef' k hk).1
    simp only [Nat.add_eq, Nat.sub_eq, ct, pairValue]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hGb : ∀ k < cnt, ∀ j < P + 1,
      (signedSlot w j (G (angularIota kind) (angularFreq kind k))).natAbs ≤ 2 ^ 63 := by
    intro k hk j hj
    rw [hG.2 _ _ _ hι (hf k hk) (Nat.lt_succ_iff.mp hj)]
    have h1 := slot_lt 64 (2 * (angularFreq kind k * j % (4 * P)) + (angularIota kind : ℕ)) lit
    rw [signedSlot, slotBias_succ 63]
    omega
  have hE : signedSlot w b V = ∑ k ∈ range cnt, ct k * sw k := by
    rw [show V = packedRowCombination w (P + 1) cnt α
      (fun k ↦ Nat.sub (Nat.add α (angularTruncPair L R kind l k).1)
        (angularTruncPair L R kind l k).2)
      (fun k ↦ G (angularIota kind) (angularFreq kind k)) from rfl]
    rw [signedSlot_firstStage (fun k hk ↦ hG.1 _ _ hι (hf k hk)) (fun k hk ↦ by
      rw [hRk k hk]; have := cast_pairAbs (angularTruncPair L R kind l k)
      rw [Int.abs_eq_natAbs] at this
      have h3 : pairAbs (angularTruncPair L R kind l k) = (ct k).natAbs := by exact_mod_cast this
      have h2 := (hcoef' k hk).2; omega) hGb
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hcnt))) hw) (by omega)]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [hRk k (mem_range.mp hk), hG.2 _ _ _ hι (hf k (mem_range.mp hk)) hb]
  -- truncation
  have htr : ∀ k, |c k - 2 ^ r * ct k| ≤ 2 ^ r - 1 := by
    intro k
    have h1 := sub_shift_mem (angularCoeffPair L kind l k).1 r
    have h2 := sub_shift_mem (angularCoeffPair L kind l k).2 r
    have he : c k - 2 ^ r * ct k =
        (((angularCoeffPair L kind l k).1 : ℤ) -
          2 ^ r * (((angularCoeffPair L kind l k).1 >>> r : ℕ) : ℤ)) -
        (((angularCoeffPair L kind l k).2 : ℤ) -
          2 ^ r * (((angularCoeffPair L kind l k).2 >>> r : ℕ) : ℤ)) := by
      simp only [c, ct, pairValue, angularTruncPair]
      rw [show Nat.shiftRight (angularCoeffPair L kind l k).1 r =
        (angularCoeffPair L kind l k).1 >>> r from rfl,
        show Nat.shiftRight (angularCoeffPair L kind l k).2 r =
        (angularCoeffPair L kind l k).2 >>> r from rfl]
      ring
    rw [he, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the angular part at the word modes
  have hword : angularPart L kind (wordModes P lit b) l =
      (∑ k ∈ range cnt, (c k : ℝ) * sw k) / (2 ^ e * 2 ^ 62) := by
    rw [angularPart_eq_modes hcb hL, sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [wordModes, e, c, sw]
    field_simp
  have hsplit : (∑ k ∈ range cnt, (c k : ℝ) * sw k) = 2 ^ r * (signedSlot w b V : ℝ) +
      ∑ k ∈ range cnt, ((c k - 2 ^ r * ct k : ℤ) : ℝ) * sw k := by
    rw [hE]
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  have hrest : |∑ k ∈ range cnt, ((c k - 2 ^ r * ct k : ℤ) : ℝ) * sw k| ≤
      (L + 1) * (2 ^ r - 1) * 2 ^ 63 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k ∈ range cnt, ((2 : ℝ) ^ r - 1) * 2 ^ 63 := by
          refine sum_le_sum fun k hk ↦ ?_
          rw [abs_mul]
          have h1 : |((c k - 2 ^ r * ct k : ℤ) : ℝ)| ≤ (2 : ℝ) ^ r - 1 := by
            have := (Int.cast_le (R := ℝ)).mpr (htr k)
            push_cast at this ⊢
            exact this
          have h2 : |(sw k : ℝ)| ≤ 2 ^ 63 := by
            have h3 := slot_lt 64 (2 * (angularFreq kind k * b % (4 * P)) +
              (angularIota kind : ℕ)) lit
            have : (sw k).natAbs ≤ 2 ^ 63 := by
              simp only [sw, signedSlot, slotBias_succ 63]; omega
            rw [← Int.cast_abs, Int.abs_eq_natAbs]
            exact_mod_cast this
          exact mul_le_mul h1 h2 (abs_nonneg _) (by
            have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
            linarith)
      _ = (cnt : ℝ) * ((2 ^ r - 1) * 2 ^ 63) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (L + 1) * (2 ^ r - 1) * 2 ^ 63 := by
          have : (cnt : ℝ) ≤ L + 1 := by exact_mod_cast hcnt
          have : (0 : ℝ) ≤ (2 ^ r - 1) * 2 ^ 63 := by
            have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
            nlinarith
          nlinarith
  -- the comparison of the check
  have hcmp : |(signedSlot w b V : ℝ) * 2 ^ (r + q) - (lam : ℝ) * 2 ^ (e + 62) *
      (signedSlot w₂ b Θrow : ℝ)| ≤ 2 * ((lam : ℝ) * 2 ^ (e + 62)) := by
    have hb' := natAll_spec hnodes (Nat.lt_succ_of_le hb)
    simp only [Bool.and_eq_true, Nat.ble_eq] at hb'
    have hp := cast_pairAbs (Nat.add (Nat.mul (slot w b V) (2 ^ (r + q)))
          (Nat.mul (Nat.mul lam (2 ^ (e + 62))) (slotBias w₂)),
        Nat.add (Nat.mul (slotBias w) (2 ^ (r + q)))
          (Nat.mul (Nat.mul lam (2 ^ (e + 62))) (slot w₂ b Θrow)))
    have hval : pairValue (Nat.add (Nat.mul (slot w b V) (2 ^ (r + q)))
          (Nat.mul (Nat.mul lam (2 ^ (e + 62))) (slotBias w₂)),
        Nat.add (Nat.mul (slotBias w) (2 ^ (r + q)))
          (Nat.mul (Nat.mul lam (2 ^ (e + 62))) (slot w₂ b Θrow))) =
        signedSlot w b V * 2 ^ (r + q) - (lam : ℤ) * 2 ^ (e + 62) * signedSlot w₂ b Θrow := by
      simp only [pairValue, signedSlot, Nat.add_eq, Nat.mul_eq]
      push_cast
      ring
    rw [hval] at hp
    have hz : |signedSlot w b V * 2 ^ (r + q) - (lam : ℤ) * 2 ^ (e + 62) *
        signedSlot w₂ b Θrow| ≤ 2 * ((lam : ℤ) * 2 ^ (e + 62)) := by
      rw [← hp]; exact_mod_cast hb'.2
    have := (Int.cast_le (R := ℝ)).mpr hz
    push_cast at this
    exact this
  have hpe : (0 : ℝ) < 2 ^ e * 2 ^ 62 := by positivity
  have hstep1 : |angularPart L kind (wordModes P lit b) l -
      (lam : ℝ) * (signedSlot w₂ b Θrow : ℝ) / 2 ^ q| ≤
      2 * (lam : ℝ) / 2 ^ q + 2 * (L + 1) * (2 ^ r - 1) / 2 ^ e := by
    rw [hword, hsplit]
    set X := ∑ k ∈ range cnt, ((c k - 2 ^ r * ct k : ℤ) : ℝ) * sw k
    have he62 : (2 : ℝ) ^ (e + 62) = 2 ^ e * 2 ^ 62 := pow_add _ _ _
    have hrq : (2 : ℝ) ^ (r + q) = 2 ^ r * 2 ^ q := pow_add _ _ _
    rw [he62, hrq] at hcmp
    have key : (2 ^ r * (signedSlot w b V : ℝ) + X) / (2 ^ e * 2 ^ 62) -
        (lam : ℝ) * (signedSlot w₂ b Θrow : ℝ) / 2 ^ q =
        ((signedSlot w b V : ℝ) * (2 ^ r * 2 ^ q) - (lam : ℝ) * (2 ^ e * 2 ^ 62) *
          (signedSlot w₂ b Θrow : ℝ)) / ((2 ^ e * 2 ^ 62) * 2 ^ q) +
        X / (2 ^ e * 2 ^ 62) := by
      field_simp
      ring
    rw [key]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e * 2 ^ 62 * 2 ^ q),
        div_le_iff₀ (by positivity)]
      calc _ ≤ 2 * ((lam : ℝ) * (2 ^ e * 2 ^ 62)) := hcmp
        _ = 2 * (lam : ℝ) / 2 ^ q * (2 ^ e * 2 ^ 62 * 2 ^ q) := by field_simp
    · rw [abs_div, abs_of_pos hpe, div_le_iff₀ hpe]
      calc |X| ≤ (L + 1) * (2 ^ r - 1) * 2 ^ 63 := hrest
        _ = 2 * (L + 1) * (2 ^ r - 1) / 2 ^ e * (2 ^ e * 2 ^ 62) := by
          field_simp
  -- the words against the exact modes
  have hstep2 : |angularPart L kind (trigModes ((b : ℝ) * Real.pi / (2 * P))) l -
      angularPart L kind (wordModes P lit b) l| ≤ (T : ℝ) / 2 ^ 62 := by
    rw [angularPart_eq_modes hcb hL, angularPart_eq_modes hcb hL, ← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have hT := abs_coeff_sum_le (L := L) (T := T) (kind := kind) (l := l) hsum
    calc _ ≤ ∑ k ∈ range cnt, |(c k : ℝ)| / 2 ^ e * (1 / 2 ^ 62) := by
          refine sum_le_sum fun k _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := abs_wordModes_sub_le hP hlit b (angularIota kind) (angularFreq kind k)
          simpa only [trigModes, mul_div_assoc] using this
      _ = (∑ k ∈ range cnt, |(c k : ℝ)| / 2 ^ e) * (1 / 2 ^ 62) := by rw [sum_mul]
      _ ≤ (T : ℝ) * (1 / 2 ^ 62) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = (T : ℝ) / 2 ^ 62 := by ring
  calc _ ≤ |angularPart L kind (trigModes ((b : ℝ) * Real.pi / (2 * P))) l -
        angularPart L kind (wordModes P lit b) l| +
        |angularPart L kind (wordModes P lit b) l -
          (lam : ℝ) * (signedSlot w₂ b Θrow : ℝ) / 2 ^ q| := abs_sub_le _ _ _
    _ ≤ _ := by
      have := add_le_add hstep2 hstep1
      linarith

end NavierStokes.Nonuniqueness.FiniteRank
