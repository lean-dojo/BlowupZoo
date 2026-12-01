/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.PanelArithmetic
public import DeGregorio.Certificates.SlopeResidual.Pairs
public import CAS.Numerics.GridBallLog
public import CAS.Numerics.PairForms

/-!
# Grid balls for the candidate log-panel blocks

`candidateLogBlock bits terms k odd x b` is an exact rational interval: one hundred panels
`candidatePanelInterval`, each the outward rounding to `2 ^ (-bits)` of an interval sum of four
Hermite coefficients times differences of the primitives `logMonomialPrimitiveInterval` at the
two panel endpoints, plus or minus the same panel at `-x`. Its endpoints are enclosed by grid
balls (`logBlockState_encloses`), computed with natural numbers only.

The Hermite coefficients at `x = ξ / 1600` are rationals with natural pair numerators
(`hermiteFracs`, `CubicFracs.Represents`), formed from the stored value and slope numerators.
The four primitives at an endpoint share one logarithm (`endpointBalls`), and each endpoint is
evaluated once: the loop over the panels of a block (`logBlockStep`) carries the primitives and
the stored numerators of its current endpoint to the next panel. A coefficient with zero
numerator contributes the exact zero ball (`coefMul`), so the kernel never evaluates the
primitives that only zero coefficients use. When the balls decide the rounding of every panel,
the rounded panels have radius zero and the block sum is exact.

`logBlockCheck` compares the block sum with proposed endpoints (`checkBoundsCertain`), and
`checkBounds_candidateLogBlock` turns a successful check into the exact `checkBounds`.
-/

@[expose] public section

open CAS.Splines CAS.Continuum CAS.Numerics
open DeGregorio.Profiles GlobalReplay

namespace DeGregorio.Certificates.Residual

/-! ### Signed pairs -/

/-- The pair `a`, negated when `neg`. -/
def pairSign (neg : Bool) (a : ℕ × ℕ) : ℕ × ℕ := Bool.rec a (a.2, a.1) neg

/-- The value of `pairSign neg a` is `±pairValue a`. -/
private theorem pairValue_pairSign (neg : Bool) (a : ℕ × ℕ) :
    pairValue (pairSign neg a) = cond neg (-pairValue a) (pairValue a) := by
  cases neg <;> simp [pairSign, pairValue]

/-! ### Coefficient fractions -/

/-- Four rationals `pairValue nᵢ / dᵢ` with numerators as pairs of natural numbers. -/
structure CubicFracs where
  /-- Numerator of the constant coefficient. -/
  n0 : ℕ × ℕ
  /-- Numerator of the linear coefficient. -/
  n1 : ℕ × ℕ
  /-- Numerator of the quadratic coefficient. -/
  n2 : ℕ × ℕ
  /-- Numerator of the cubic coefficient. -/
  n3 : ℕ × ℕ
  /-- Denominator of the constant coefficient. -/
  d0 : ℕ
  /-- Denominator of the linear coefficient. -/
  d1 : ℕ
  /-- Denominator of the quadratic coefficient. -/
  d2 : ℕ
  /-- Denominator of the cubic coefficient. -/
  d3 : ℕ

namespace CubicFracs

/-- Coefficient `m` of `c` is `pairValue nₘ / dₘ` for every `m < 4`. -/
def Represents (F : CubicFracs) (c : Fin 4 → ℚ) : Prop :=
  c 0 = (pairValue F.n0 : ℚ) / F.d0 ∧ c 1 = (pairValue F.n1 : ℚ) / F.d1 ∧
    c 2 = (pairValue F.n2 : ℚ) / F.d2 ∧ c 3 = (pairValue F.n3 : ℚ) / F.d3

/-- The fractions of the derivative, as `differentiateCubicCoefficients`. -/
def diff (F : CubicFracs) : CubicFracs :=
  ⟨F.n1, pairSmul 2 F.n2, pairSmul 3 F.n3, (0, 0), F.d1, F.d2, F.d3, 1⟩

/-- `diff` represents the derivative coefficients. -/
private theorem represents_diff {F : CubicFracs} {c : Fin 4 → ℚ} (h : F.Represents c) :
    F.diff.Represents (differentiateCubicCoefficients c) := by
  refine ⟨h.2.1, ?_, ?_, ?_⟩
  · change 2 * c 2 = (pairValue (pairSmul 2 F.n2) : ℚ) / F.d2
    rw [h.2.2.1, pairValue_pairSmul]
    push_cast
    ring
  · change 3 * c 3 = (pairValue (pairSmul 3 F.n3) : ℚ) / F.d3
    rw [h.2.2.2, pairValue_pairSmul]
    push_cast
    ring
  · change (0 : ℚ) = (pairValue ((0, 0) : ℕ × ℕ) : ℚ) / ((1 : ℕ) : ℚ)
    simp [pairValue]

/-- `diff^[k]` represents the coefficients of the `k`-th derivative. -/
private theorem represents_iterate_diff {F : CubicFracs} {c : Fin 4 → ℚ} (h : F.Represents c)
    (k : ℕ) :
    (diff^[k] F).Represents (differentiateCubicCoefficients^[k] c) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact represents_diff ih

end CubicFracs

/-- Numerators `800 D c` and `800 D d` of the cubic `a + h a' z + c z ^ 2 + d z ^ 3` on a panel
of width `h = 1 / 800` with end values `V₀ / D`, `V₁ / D` and end slopes `S₀ / D`, `S₁ / D`. -/
structure HermiteNumerators where
  /-- Numerator of the quadratic coefficient `c`. -/
  c : ℕ × ℕ
  /-- Numerator of the cubic coefficient `d`. -/
  d : ℕ × ℕ

/-- The numerators `2400 (V₁ - V₀) - (2 S₀ + S₁)` and `1600 (V₀ - V₁) + S₀ + S₁`. -/
def hermiteNumerators (V0 V1 S0 S1 : ℕ × ℕ) : HermiteNumerators :=
  ⟨pairSub (pairSmul 2400 (pairSub V1 V0)) (pairAdd (pairAdd S0 S0) S1),
    pairAdd (pairSmul 1600 (pairSub V0 V1)) (pairAdd S0 S1)⟩

/-- The coefficients in powers of `y - x` of the Hermite cubic of `hermiteNumerators`, when
`1600 (x - left) = ±t` with the sign `neg`, over the denominators `6400 D`, `4 D`, `D`, `D`. -/
def hermiteFracs (D : ℕ) (V0 S0 : ℕ × ℕ) (H : HermiteNumerators) (neg : Bool) (t : ℕ) :
    CubicFracs :=
  ⟨pairAdd (pairAdd (pairSmul 6400 V0) (pairSmul (Nat.mul 2 (Nat.mul t t)) H.c))
      (pairSign neg (pairAdd (pairSmul (Nat.mul 4 t) S0)
        (pairSmul (Nat.mul (Nat.mul t t) t) H.d))),
    pairAdd (pairAdd (pairSmul 4 S0) (pairSmul (Nat.mul 3 (Nat.mul t t)) H.d))
      (pairSign neg (pairSmul (Nat.mul 4 t) H.c)),
    pairAdd (pairSmul 800 H.c) (pairSign neg (pairSmul (Nat.mul 1200 t) H.d)),
    pairSmul 640000 H.d,
    Nat.mul 6400 D, Nat.mul 4 D, D, D⟩

private theorem translatedHermiteCoefficients_zero (left h a b da db x : ℚ) :
    translatedHermiteCoefficients left h a b da db x 0 =
      a + h * da * ((x - left) / h) + (-3 * a + 3 * b - h * (2 * da + db)) * ((x - left) / h) ^ 2 +
        (2 * a - 2 * b + h * (da + db)) * ((x - left) / h) ^ 3 := rfl

private theorem translatedHermiteCoefficients_one (left h a b da db x : ℚ) :
    translatedHermiteCoefficients left h a b da db x 1 =
      da + 2 * (-3 * a + 3 * b - h * (2 * da + db)) * ((x - left) / h) / h +
        3 * (2 * a - 2 * b + h * (da + db)) * ((x - left) / h) ^ 2 / h := rfl

private theorem translatedHermiteCoefficients_two (left h a b da db x : ℚ) :
    translatedHermiteCoefficients left h a b da db x 2 =
      (-3 * a + 3 * b - h * (2 * da + db)) / h ^ 2 +
        3 * (2 * a - 2 * b + h * (da + db)) * ((x - left) / h) / h ^ 2 := rfl

private theorem translatedHermiteCoefficients_three (left h a b da db x : ℚ) :
    translatedHermiteCoefficients left h a b da db x 3 =
      (2 * a - 2 * b + h * (da + db)) / h ^ 3 := rfl

/-- `hermiteFracs` represents the translated Hermite coefficients when `1600 (x - left)` is
`±t`. -/
private theorem hermiteFracs_represents {V0 V1 S0 S1 : ℕ × ℕ} {D : ℕ} (hD : 0 < D) {left x : ℚ}
    {neg : Bool} {t : ℕ} (hz : 1600 * (x - left) = signedFrac neg t 1) :
    (hermiteFracs D V0 S0 (hermiteNumerators V0 V1 S0 S1) neg t).Represents
      (translatedHermiteCoefficients left (1 / 800) (pairValue V0 / D) (pairValue V1 / D)
        (pairValue S0 / D) (pairValue S1 / D) x) := by
  have hx : x = left + signedFrac neg t 1 / 1600 := by linarith
  subst hx
  have hD' : (D : ℚ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [translatedHermiteCoefficients_zero]
    cases neg <;>
    · simp only [hermiteFracs, hermiteNumerators, pairValue_pairAdd, pairValue_pairSmul,
        pairValue_pairSub, pairValue_pairSign, signedFrac_false, signedFrac_true, Nat.mul_eq,
        Bool.cond_false, Bool.cond_true]
      push_cast
      field_simp
      ring
  · rw [translatedHermiteCoefficients_one]
    cases neg <;>
    · simp only [hermiteFracs, hermiteNumerators, pairValue_pairAdd, pairValue_pairSmul,
        pairValue_pairSub, pairValue_pairSign, signedFrac_false, signedFrac_true, Nat.mul_eq,
        Bool.cond_false, Bool.cond_true]
      push_cast
      field_simp
      ring
  · rw [translatedHermiteCoefficients_two]
    cases neg <;>
    · simp only [hermiteFracs, hermiteNumerators, pairValue_pairAdd, pairValue_pairSmul,
        pairValue_pairSub, pairValue_pairSign, signedFrac_false, signedFrac_true, Nat.mul_eq,
        Bool.cond_false, Bool.cond_true]
      push_cast
      field_simp
      ring
  · rw [translatedHermiteCoefficients_three]
    simp only [hermiteFracs, hermiteNumerators, pairValue_pairAdd, pairValue_pairSmul,
      pairValue_pairSub, Nat.mul_eq]
    push_cast
    field_simp
    ring

/-! ### Primitives at an endpoint -/

/-- The ball version of `RationalInterval.logMonomialPrimitiveInterval`, with the balls `L` of the
logarithm given. -/
def primitiveOfLog (P m : ℕ) (neg : Bool) (u v : ℕ) (L : IntervalBalls) : IntervalBalls :=
  IntervalBalls.sub
    (IntervalBalls.constMulFrac (neg && Nat.beq (Nat.mod m 2) 0) (Nat.pow u (Nat.add m 1))
      (Nat.mul (Nat.pow v (Nat.add m 1)) (Nat.add m 1)) L)
    ⟨GridBall.ofFrac P (neg && Nat.beq (Nat.mod m 2) 0) (Nat.pow u (Nat.add m 1))
        (Nat.mul (Nat.pow v (Nat.add m 1)) (Nat.mul (Nat.add m 1) (Nat.add m 1))),
      GridBall.ofFrac P (neg && Nat.beq (Nat.mod m 2) 0) (Nat.pow u (Nat.add m 1))
        (Nat.mul (Nat.pow v (Nat.add m 1)) (Nat.mul (Nat.add m 1) (Nat.add m 1)))⟩

/-- `primitiveOfLog` encloses the primitive when `L` encloses the logarithm. -/
private theorem primitiveOfLog_encloses {P terms : ℕ} (m : ℕ) {neg : Bool} {u v : ℕ}
    {L : IntervalBalls} (hL : L.Encloses P
      (RationalInterval.logAbsPointIntervalWith terms (signedFrac neg u v))) :
    (primitiveOfLog P m neg u v L).Encloses P
      (RationalInterval.logMonomialPrimitiveInterval terms m (signedFrac neg u v)) := by
  have h1 : (signedFrac neg u v) ^ (m + 1) / ((m : ℚ) + 1) =
      signedFrac (neg && Nat.beq (Nat.mod m 2) 0) (Nat.pow u (Nat.add m 1))
        (Nat.mul (Nat.pow v (Nat.add m 1)) (Nat.add m 1)) := by
    have := IntervalBalls.signedFrac_pow_div neg u v m (m + 1)
    push_cast at this
    simpa only [Nat.pow_eq, Nat.add_eq, Nat.mul_eq] using this
  have h2 : (signedFrac neg u v) ^ (m + 1) / ((m : ℚ) + 1) ^ 2 =
      signedFrac (neg && Nat.beq (Nat.mod m 2) 0) (Nat.pow u (Nat.add m 1))
        (Nat.mul (Nat.pow v (Nat.add m 1)) (Nat.mul (Nat.add m 1) (Nat.add m 1))) := by
    have := IntervalBalls.signedFrac_pow_div neg u v m ((m + 1) * (m + 1))
    push_cast at this
    rw [sq]
    simpa only [Nat.pow_eq, Nat.add_eq, Nat.mul_eq] using this
  unfold primitiveOfLog RationalInterval.logMonomialPrimitiveInterval
  refine IntervalBalls.sub_encloses (IntervalBalls.constMulFrac_encloses hL h1) ?_
  rw [h2]
  exact ⟨GridBall.ofFrac_encloses_signedFrac P _ _ _, GridBall.ofFrac_encloses_signedFrac P _ _ _⟩

/-- Balls of the four primitives `logMonomialPrimitiveInterval terms m q`, `m < 4`, at one
point `q`. -/
structure EndpointBalls where
  /-- Primitive of `log |t|`. -/
  l0 : IntervalBalls
  /-- Primitive of `t log |t|`. -/
  l1 : IntervalBalls
  /-- Primitive of `t ^ 2 log |t|`. -/
  l2 : IntervalBalls
  /-- Primitive of `t ^ 3 log |t|`. -/
  l3 : IntervalBalls

/-- `E` encloses the four primitives at `q`. -/
def EndpointBalls.Encloses (P terms : ℕ) (E : EndpointBalls) (q : ℚ) : Prop :=
  E.l0.Encloses P (RationalInterval.logMonomialPrimitiveInterval terms 0 q) ∧
    E.l1.Encloses P (RationalInterval.logMonomialPrimitiveInterval terms 1 q) ∧
    E.l2.Encloses P (RationalInterval.logMonomialPrimitiveInterval terms 2 q) ∧
    E.l3.Encloses P (RationalInterval.logMonomialPrimitiveInterval terms 3 q)

/-- The rational `(2 e - ξ) / 1600`, the endpoint `e / 800` of a panel minus `ξ / 1600`. -/
def endpointArg (e : ℕ) (ξ : ℕ × ℕ) : ℚ := (pairValue (pairSub (e + e, 0) ξ) : ℚ) / 1600

/-- `endpointArg e ξ` is `e / 800 - ξ / 1600`. -/
private theorem endpointArg_eq (e : ℕ) (ξ : ℕ × ℕ) :
    endpointArg e ξ = (e : ℚ) / 800 - pairValue ξ / 1600 := by
  simp only [endpointArg, pairValue_pairSub]
  simp only [pairValue]
  push_cast
  ring

/-- The four primitives at `(2 e - ξ) / 1600`, from one logarithm. -/
def endpointBalls (P terms e : ℕ) (ξ : ℕ × ℕ) : EndpointBalls :=
  let w := pairSub (e + e, 0) ξ
  let neg := Nat.blt w.1 w.2
  let u := pairAbs w
  let L := IntervalBalls.logAbsPointFrac P terms u 1600
  ⟨primitiveOfLog P 0 neg u 1600 L, primitiveOfLog P 1 neg u 1600 L,
    primitiveOfLog P 2 neg u 1600 L, primitiveOfLog P 3 neg u 1600 L⟩

/-- `endpointBalls` encloses the four primitives at `(2 e - ξ) / 1600`. -/
private theorem endpointBalls_encloses (P terms e : ℕ) (ξ : ℕ × ℕ) :
    (endpointBalls P terms e ξ).Encloses P terms (endpointArg e ξ) := by
  unfold endpointArg
  have h := pairValue_div_eq_signedFrac (pairSub (e + e, 0) ξ) 1600
  push_cast at h
  rw [h]
  have hL := IntervalBalls.logAbsPointFrac_encloses P terms
    (Nat.blt (pairSub (e + e, 0) ξ).1 (pairSub (e + e, 0) ξ).2) (pairAbs (pairSub (e + e, 0) ξ))
    1600
  exact ⟨primitiveOfLog_encloses 0 hL, primitiveOfLog_encloses 1 hL,
    primitiveOfLog_encloses 2 hL, primitiveOfLog_encloses 3 hL⟩

/-! ### Panels -/

/-- The exact ball of zero. -/
def zeroBalls (P : ℕ) : IntervalBalls := ⟨GridBall.ofNat P 0, GridBall.ofNat P 0⟩

/-- `zeroBalls` encloses the singleton zero. -/
private theorem zeroBalls_encloses (P : ℕ) :
    (zeroBalls P).Encloses P (RationalInterval.const 0) := by
  have h := GridBall.ofNat_encloses P 0
  push_cast at h
  exact ⟨h, h⟩

/-- The product `(const (pairValue n / d)).mul I` from balls of `I`: the exact zero ball when
`pairValue n = 0`, two scalings otherwise. -/
def coefMul (P : ℕ) (n : ℕ × ℕ) (d : ℕ) (S : IntervalBalls) : IntervalBalls :=
  Bool.rec (IntervalBalls.constMulFrac (Nat.blt n.1 n.2) (pairAbs n) d S) (zeroBalls P)
    (Nat.beq n.1 n.2)

/-- `coefMul` encloses the product by the coefficient `pairValue n / d`. -/
private theorem coefMul_encloses {P : ℕ} {n : ℕ × ℕ} {d : ℕ} {S : IntervalBalls}
    {I : RationalInterval} (hS : S.Encloses P I) {q : ℚ} (hq : q = pairValue n / d) :
    (coefMul P n d S).Encloses P ((RationalInterval.const q).mul I) := by
  unfold coefMul
  cases h : Nat.beq n.1 n.2
  · exact IntervalBalls.constMulFrac_encloses hS (hq.trans (pairValue_div_eq_signedFrac n d))
  · have h0 : pairValue n = 0 := by
      have := Nat.eq_of_beq_eq_true h
      simp [pairValue, this]
    have hq0 : q = 0 := by rw [hq, h0]; simp
    subst hq0
    obtain ⟨hlo, hhi⟩ := IntervalBalls.const_mul_endpoints 0 I
    simp only [zero_mul, min_self, max_self] at hlo hhi
    have hz := zeroBalls_encloses P
    refine ⟨?_, ?_⟩
    · rw [hlo]; exact hz.1
    · rw [hhi]; exact hz.2

/-- Balls of the rounded panel with coefficient fractions `F` between the endpoints with
primitives `A` and `B`. -/
def panelBalls (P bits : ℕ) (F : CubicFracs) (A B : EndpointBalls) : IntervalBalls :=
  IntervalBalls.dyadicHull P bits
    (((coefMul P F.n0 F.d0 (B.l0.sub A.l0)).add (coefMul P F.n1 F.d1 (B.l1.sub A.l1))).add
      ((coefMul P F.n2 F.d2 (B.l2.sub A.l2)).add (coefMul P F.n3 F.d3 (B.l3.sub A.l3))))

/-- A sum of four intervals, grouped in pairs. -/
private theorem sum_fin_four (f : Fin 4 → RationalInterval) :
    RationalInterval.sum Finset.univ f = ((f 0).add (f 1)).add ((f 2).add (f 3)) := by
  apply RationalInterval.ext
  · change ∑ m, (f m).lo = _
    rw [Fin.sum_univ_four, RationalInterval.add_lo, RationalInterval.add_lo,
      RationalInterval.add_lo]
    ring
  · change ∑ m, (f m).hi = _
    rw [Fin.sum_univ_four, RationalInterval.add_hi, RationalInterval.add_hi,
      RationalInterval.add_hi]
    ring

/-- `panelBalls` encloses the rounded panel integral from enclosures of the coefficients and
of the primitives at the two endpoints. -/
private theorem panelBalls_encloses {P bits terms : ℕ} {F : CubicFracs} {c : Fin 4 → ℚ}
    (hF : F.Represents c) {A B : EndpointBalls} {a b y : ℚ} (hA : A.Encloses P terms (a - y))
    (hB : B.Encloses P terms (b - y)) :
    (panelBalls P bits F A B).Encloses P (RationalInterval.dyadicHull bits
      (RationalInterval.translatedLogPanelInterval terms
        (fun j ↦ RationalInterval.const (c j)) a b y)) := by
  unfold panelBalls RationalInterval.translatedLogPanelInterval
  apply IntervalBalls.dyadicHull_encloses
  rw [sum_fin_four]
  exact IntervalBalls.add_encloses
    (IntervalBalls.add_encloses
      (coefMul_encloses (IntervalBalls.sub_encloses hB.1 hA.1) hF.1)
      (coefMul_encloses (IntervalBalls.sub_encloses hB.2.1 hA.2.1) hF.2.1))
    (IntervalBalls.add_encloses
      (coefMul_encloses (IntervalBalls.sub_encloses hB.2.2.1 hA.2.2.1) hF.2.2.1)
      (coefMul_encloses (IntervalBalls.sub_encloses hB.2.2.2 hA.2.2.2) hF.2.2.2))

/-- The coefficient fractions of panel `e` at `ξ / 1600` from the stored numerators `V₀`, `V₁`,
`S₀`, `S₁` at its endpoints. -/
def panelFracs (V0 V1 S0 S1 : ℕ × ℕ) (e : ℕ) (ξ : ℕ × ℕ) : CubicFracs :=
  let ζ := pairSub ξ (e + e, 0)
  hermiteFracs denominator V0 S0 (hermiteNumerators V0 V1 S0 S1) (Nat.blt ζ.1 ζ.2) (pairAbs ζ)

private theorem replayDenominator_pos : 0 < denominator := by decide

/-- `panelFracs` represents the Hermite coefficients of candidate panel `i` at `ξ / 1600`. -/
private theorem panelFracs_represents (i : Fin 8000) {ξ : ℕ × ℕ} {y : ℚ}
    (hy : y = pairValue ξ / 1600) :
    (panelFracs (valuePair i) (valuePair (i + 1)) (slopePair i) (slopePair (i + 1)) i
      ξ).Represents (candidatePanelCoefficients i y) := by
  have hi := i.isLt
  have e0 : candidateValueQ i.castSucc = pairValue (valuePair i) / denominator := by
    simp [candidateValueQ, pairValue_valuePair (by omega : i.val < 8001)]
  have e1 : candidateValueQ i.succ = pairValue (valuePair (i + 1)) / denominator := by
    simp [candidateValueQ, pairValue_valuePair (by omega : i.val + 1 < 8001)]
  have e2 : candidateSlopeQ i.castSucc = pairValue (slopePair i) / denominator := by
    simp [candidateSlopeQ, pairValue_slopePair (by omega : i.val < 8001)]
  have e3 : candidateSlopeQ i.succ = pairValue (slopePair (i + 1)) / denominator := by
    simp [candidateSlopeQ, pairValue_slopePair (by omega : i.val + 1 < 8001)]
  rw [candidatePanelCoefficients, e0, e1, e2, e3]
  apply hermiteFracs_represents replayDenominator_pos
  rw [← pairValue_div_eq_signedFrac, hy]
  simp only [panelLeftQ, pairValue_pairSub]
  simp only [pairValue]
  push_cast
  ring

/-- The panel balls of the loop enclose `candidatePanelInterval bits terms k i y`. -/
private theorem candidatePanelBalls_encloses {P bits terms : ℕ} (k : ℕ) (i : Fin 8000) {ξ : ℕ × ℕ}
    {y : ℚ} (hy : y = pairValue ξ / 1600) {A B : EndpointBalls}
    (hA : A.Encloses P terms (endpointArg i ξ))
    (hB : B.Encloses P terms (endpointArg (i + 1) ξ)) :
    (panelBalls P bits (CubicFracs.diff^[k] (panelFracs (valuePair i) (valuePair (i + 1))
      (slopePair i) (slopePair (i + 1)) i ξ)) A B).Encloses P
      (candidatePanelInterval bits terms k i y) := by
  have hl : panelLeftQ i - y = endpointArg i ξ := by
    rw [endpointArg_eq, hy, panelLeftQ]
  have hr : panelRightQ i - y = endpointArg (i + 1) ξ := by
    rw [endpointArg_eq, hy, panelRightQ]; push_cast; ring
  unfold candidatePanelInterval
  exact panelBalls_encloses
    (CubicFracs.represents_iterate_diff (panelFracs_represents i hy) k) (hl ▸ hA) (hr ▸ hB)

/-! ### Blocks -/

/-- The state of the loop over the panels of a block at its current endpoint `e`: the stored
value and slope numerators at `e`, the primitives at `e` for `x` and for `-x`, and the balls of
the sum of the panels before `e`. -/
structure LogBlockState where
  /-- Stored value numerator at the endpoint. -/
  val : ℕ × ℕ
  /-- Stored slope numerator at the endpoint. -/
  slope : ℕ × ℕ
  /-- Primitives at the endpoint for `x`. -/
  plus : EndpointBalls
  /-- Primitives at the endpoint for `-x`. -/
  minus : EndpointBalls
  /-- Balls of the sum of the panels before the endpoint. -/
  sum : IntervalBalls

/-- Sum or difference of two balls. -/
def combine (odd : Bool) (S T : IntervalBalls) : IntervalBalls := Bool.rec (S.add T) (S.sub T) odd

/-- One panel `e` of the loop, for `x = ξp / 1600` and `-x = ξm / 1600`. -/
def logBlockStep (P bits terms k : ℕ) (odd : Bool) (ξp ξm : ℕ × ℕ) (e : ℕ) (s : LogBlockState) :
    LogBlockState :=
  let v₁ := valuePair (e + 1)
  let s₁ := slopePair (e + 1)
  let plus := endpointBalls P terms (e + 1) ξp
  let minus := endpointBalls P terms (e + 1) ξm
  ⟨v₁, s₁, plus, minus, s.sum.add (combine odd
    (panelBalls P bits (CubicFracs.diff^[k] (panelFracs s.val v₁ s.slope s₁ e ξp)) s.plus plus)
    (panelBalls P bits (CubicFracs.diff^[k] (panelFracs s.val v₁ s.slope s₁ e ξm)) s.minus
      minus))⟩

/-- The loop state after the first `n` panels of block `b`. -/
def logBlockStateUpTo (P bits terms k : ℕ) (odd : Bool) (ξp ξm : ℕ × ℕ) (b n : ℕ) :
    LogBlockState :=
  Nat.rec (motive := fun _ ↦ LogBlockState)
    ⟨valuePair (100 * b), slopePair (100 * b), endpointBalls P terms (100 * b) ξp,
      endpointBalls P terms (100 * b) ξm, zeroBalls P⟩
    (fun j s ↦ logBlockStep P bits terms k odd ξp ξm (100 * b + j) s) n

/-- The loop state after the hundred panels of block `b`. -/
def logBlockState (P bits terms k : ℕ) (odd : Bool) (ξp ξm : ℕ × ℕ) (b : ℕ) : LogBlockState :=
  logBlockStateUpTo P bits terms k odd ξp ξm b 100

/-- Both endpoint bounds of `checkBounds ends (candidateLogBlock bits terms k odd x b)` hold
certainly, for `x = ξp / 1600` and `-x = ξm / 1600`. -/
def logBlockCheck (P bits terms k : ℕ) (odd : Bool) (ξp ξm : ℕ × ℕ) (ends : ℚ × ℚ) (b : ℕ) :
    Bool :=
  IntervalBalls.checkBoundsCertain P ends (logBlockState P bits terms k odd ξp ξm b).sum

/-- Proposed endpoints of block `b`, and zero past the last block. -/
def blockEnds (ends : Fin 80 → ℚ × ℚ) (b : ℕ) : ℚ × ℚ :=
  if h : b < 80 then ends ⟨b, h⟩ else (0, 0)

/-- `blockEnds` reads the proposed endpoints of a block. -/
private theorem blockEnds_val (ends : Fin 80 → ℚ × ℚ) (b : Fin 80) : blockEnds ends b = ends b := by
  simp [blockEnds, b.isLt]

/-- Panel `i` at `x` and its reflection at `-x`, added or subtracted, and zero past the last
panel. -/
def candidatePairPanel (bits terms k : ℕ) (odd : Bool) (x : ℚ) (i : ℕ) : RationalInterval :=
  if h : i < 8000 then
    if odd then
      (candidatePanelInterval bits terms k ⟨i, h⟩ x).sub
        (candidatePanelInterval bits terms k ⟨i, h⟩ (-x))
    else
      (candidatePanelInterval bits terms k ⟨i, h⟩ x).add
        (candidatePanelInterval bits terms k ⟨i, h⟩ (-x))
  else RationalInterval.const 0

/-- A sum over `Fin n` of a function of the index is the sum over `range n`. -/
private theorem sum_univ_fin_eq_sum_range (n : ℕ) (g : ℕ → RationalInterval) :
    RationalInterval.sum Finset.univ (fun j : Fin n ↦ g j) =
      RationalInterval.sum (Finset.range n) g := by
  apply RationalInterval.ext
  · exact Fin.sum_univ_eq_sum_range (fun j ↦ (g j).lo) n
  · exact Fin.sum_univ_eq_sum_range (fun j ↦ (g j).hi) n

/-- A block is the sum of its hundred paired panels. -/
private theorem candidateLogBlock_eq_range (bits terms k : ℕ) (odd : Bool) (x : ℚ) (b : Fin 80) :
    candidateLogBlock bits terms k odd x b = RationalInterval.sum (Finset.range 100)
      (fun j ↦ candidatePairPanel bits terms k odd x (100 * b + j)) := by
  rw [← sum_univ_fin_eq_sum_range]
  unfold candidateLogBlock
  congr 1
  funext j
  have hlt : 100 * b.val + j.val < 8000 := by omega
  have hi : (finProdFinEquiv (b, j) : Fin 8000) = ⟨100 * b + j, hlt⟩ := by
    apply Fin.ext
    have h := finProdFinEquiv_apply_val (m := 80) (n := 100) (b, j)
    change (finProdFinEquiv (b, j)).val = 100 * (b : ℕ) + j
    rw [h]
    dsimp only
    omega
  simp only [candidatePairPanel, hlt, ↓reduceDIte, hi]

/-- The invariant of the loop after the first `n` panels of the block starting at panel `e₀`. -/
structure LogBlockState.Valid (P bits terms k : ℕ) (odd : Bool) (ξp ξm : ℕ × ℕ) (x : ℚ)
    (e₀ n : ℕ) (s : LogBlockState) : Prop where
  /-- The stored endpoint value numerator is exactly valuePair at grid index e₀+n. -/
  val : s.val = valuePair (e₀ + n)
  /-- The stored endpoint slope numerator is exactly slopePair at grid index e₀+n. -/
  slope : s.slope = slopePair (e₀ + n)
  /-- The four positive-side primitive balls enclose the endpoint argument (e₀+n)/800 -
  pairValue(ξp)/1600 at precision P and truncation terms. -/
  plus : s.plus.Encloses P terms (endpointArg (e₀ + n) ξp)
  /-- The four reflected-side primitive balls enclose the endpoint argument (e₀+n)/800 -
  pairValue(ξm)/1600 at precision P and truncation terms. -/
  minus : s.minus.Encloses P terms (endpointArg (e₀ + n) ξm)
  /-- The accumulated ball encloses exactly the rational-interval sum of candidate pair panels
  with indices e₀ through e₀+n-1. -/
  sum : s.sum.Encloses P (RationalInterval.sum (Finset.range n)
    fun j ↦ candidatePairPanel bits terms k odd x (e₀ + j))

/-- `combine` encloses the sum or the difference of the enclosed intervals. -/
private theorem combine_encloses {P : ℕ} (odd : Bool) {S T : IntervalBalls} {I J : RationalInterval}
    (hS : S.Encloses P I) (hT : T.Encloses P J) :
    (combine odd S T).Encloses P (if odd then I.sub J else I.add J) := by
  cases odd
  · exact IntervalBalls.add_encloses hS hT
  · exact IntervalBalls.sub_encloses hS hT

/-- One step of the loop keeps its invariant. -/
private theorem logBlockStep_valid {P bits terms k : ℕ} {odd : Bool} {ξp ξm : ℕ × ℕ} {x : ℚ}
    (hp : x = pairValue ξp / 1600) (hm : -x = pairValue ξm / 1600) {e₀ n : ℕ}
    (hn : e₀ + n < 8000) {s : LogBlockState} (h : s.Valid P bits terms k odd ξp ξm x e₀ n) :
    (logBlockStep P bits terms k odd ξp ξm (e₀ + n) s).Valid P bits terms k odd ξp ξm x e₀
      (n + 1) := by
  refine ⟨rfl, rfl, endpointBalls_encloses P terms _ ξp, endpointBalls_encloses P terms _ ξm, ?_⟩
  have hsum : RationalInterval.sum (Finset.range (n + 1))
      (fun j ↦ candidatePairPanel bits terms k odd x (e₀ + j)) =
      (RationalInterval.sum (Finset.range n)
        (fun j ↦ candidatePairPanel bits terms k odd x (e₀ + j))).add
        (candidatePairPanel bits terms k odd x (e₀ + n)) := by
    apply RationalInterval.ext
    · simp [RationalInterval.sum, Finset.sum_range_succ, RationalInterval.add_lo]
    · simp [RationalInterval.sum, Finset.sum_range_succ, RationalInterval.add_hi]
  rw [hsum]
  refine IntervalBalls.add_encloses h.sum ?_
  have hpair : candidatePairPanel bits terms k odd x (e₀ + n) =
      if odd then (candidatePanelInterval bits terms k ⟨e₀ + n, hn⟩ x).sub
        (candidatePanelInterval bits terms k ⟨e₀ + n, hn⟩ (-x))
      else (candidatePanelInterval bits terms k ⟨e₀ + n, hn⟩ x).add
        (candidatePanelInterval bits terms k ⟨e₀ + n, hn⟩ (-x)) := by
    simp only [candidatePairPanel, hn, ↓reduceDIte]
  rw [hpair]
  change (combine odd
    (panelBalls P bits (CubicFracs.diff^[k] (panelFracs s.val (valuePair (e₀ + n + 1)) s.slope
      (slopePair (e₀ + n + 1)) (e₀ + n) ξp)) s.plus (endpointBalls P terms (e₀ + n + 1) ξp))
    (panelBalls P bits (CubicFracs.diff^[k] (panelFracs s.val (valuePair (e₀ + n + 1)) s.slope
      (slopePair (e₀ + n + 1)) (e₀ + n) ξm)) s.minus
      (endpointBalls P terms (e₀ + n + 1) ξm))).Encloses P _
  rw [h.val, h.slope]
  exact combine_encloses odd
    (candidatePanelBalls_encloses (i := ⟨e₀ + n, hn⟩) k hp h.plus
      (endpointBalls_encloses P terms _ ξp))
    (candidatePanelBalls_encloses (i := ⟨e₀ + n, hn⟩) k hm h.minus
      (endpointBalls_encloses P terms _ ξm))

/-- The loop state after `n ≤ 100` panels satisfies the invariant. -/
private theorem logBlockStateUpTo_valid {P bits terms k : ℕ} {odd : Bool} {ξp ξm : ℕ × ℕ} {x : ℚ}
    (hp : x = pairValue ξp / 1600) (hm : -x = pairValue ξm / 1600) {b : ℕ} (hb : b < 80)
    {n : ℕ} (hn : n ≤ 100) :
    (logBlockStateUpTo P bits terms k odd ξp ξm b n).Valid P bits terms k odd ξp ξm x (100 * b)
      n := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, endpointBalls_encloses P terms _ ξp, endpointBalls_encloses P terms _ ξm,
      ?_⟩
    have h0 : RationalInterval.sum (Finset.range 0)
        (fun j ↦ candidatePairPanel bits terms k odd x (100 * b + j)) =
        RationalInterval.const 0 := by
      apply RationalInterval.ext <;> simp [RationalInterval.sum]
    rw [h0]
    exact zeroBalls_encloses P
  | succ n ih =>
    exact logBlockStep_valid hp hm (by omega) (ih (by omega))

/-- The block balls enclose the exact block `candidateLogBlock bits terms k odd x b`. -/
private theorem logBlockState_encloses {P bits terms k : ℕ} {odd : Bool} {ξp ξm : ℕ × ℕ} {x : ℚ}
    (hp : x = pairValue ξp / 1600) (hm : -x = pairValue ξm / 1600) (b : Fin 80) :
    (logBlockState P bits terms k odd ξp ξm b).sum.Encloses P
      (candidateLogBlock bits terms k odd x b) := by
  rw [candidateLogBlock_eq_range]
  exact (logBlockStateUpTo_valid hp hm b.isLt le_rfl).sum

/-- A successful `logBlockCheck` gives the exact endpoint check of the block. -/
theorem checkBounds_candidateLogBlock {P bits terms k : ℕ} {odd : Bool} {ξp ξm : ℕ × ℕ} {x : ℚ}
    (hp : x = pairValue ξp / 1600) (hm : -x = pairValue ξm / 1600) {ends : Fin 80 → ℚ × ℚ}
    (b : Fin 80) (h : logBlockCheck P bits terms k odd ξp ξm (blockEnds ends b) b = true) :
    RationalInterval.checkBounds (ends b) (candidateLogBlock bits terms k odd x b) = true := by
  rw [blockEnds_val] at h
  exact IntervalBalls.checkBounds_of_certain (logBlockState_encloses hp hm b) h

end DeGregorio.Certificates.Residual
