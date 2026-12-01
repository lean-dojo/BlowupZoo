/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Data
public import CAS.Numerics.PairChecks
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Data
public meta import CAS.Numerics.PairChecks

/-!
# Certified integer sums for the midpoint bounds

A common denominator reduces the midpoint and curvature budgets to exact
integer sums. Each checked prefix difference contains 128 panels, except
the final difference with 63. The telescoping proof includes every panel once.
The sums are evaluated on pairs of natural numbers read from the slot tables
(`pairValue_momentPair`), so one CEGA check covers all differences.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

/-- Cumulative integer origin numerators at batch boundaries. -/
def originNumeratorPrefixes : Array ℤ := #[
  0, 1344123842232144000000,
  10720677186420320000000, 36077312669975136000000,
  85192817385312592000000, 165594153475418480000000,
  284475334559435552000000, 448618628485302320000000,
  664318779607842336000000, 937310844169194192000000,
  1272702158236987392000000, 1674909066748182752000000,
  2147599397029648048000000, 2693641221163703808000000,
  3315056880734937568000000, 4012986962491129056000000,
  4787658616547970944000000, 5638366387926129744000000,
  6563460165807773232000000, 7560341507674292496000000,
  8625473416982642480000000, 9754398803388069520000000,
  10941767630906732688000000, 12181384781961538848000000,
  13466256065153539424000000, 14788659057760017104000000,
  16140332665050827572783456, 17518517386266402589540608,
  18920292749284041587002800, 20323214997636924334822512,
  21702122366912678577336176, 23036329523420971772815056,
  24308656014154290079234464, 25503738316899918663354656,
  26606720526714427570074912, 27602896307340258642734816,
  28481868163648526805547040, 29251877350490823359618832,
  29930445146020970757455392, 30522243037379793205455392,
  31030989454554701733455392, 31461249760802711061455392,
  31818353016180869077455392, 32108294258184809525455392,
  32337623507852437877455392, 32513321979368466421455392,
  32642666852397132725455392, 32733084559055087189455392,
  32791993793926681877455392, 32826640332614790805455392,
  32843923950992064117455392, 32850222853140553029455392,
  32851215546266212933455392, 32851705387263389445455392,
  32855452258966379413455392, 32865018142422460869455392,
  32881637092515669685455392, 32905120785719337461455392,
  32933821482812077685455392, 32964685355257337269455392,
  32993462434820428005455392, 33015226718265211797455392,
  33025697404486166757455392, 33026551107792697957455392
]

/-- Cumulative integer endpoint numerators at batch boundaries. -/
def endpointNumeratorPrefixes : Array ℤ := #[
  0, 2584635161040000000,
  5227512586976000000, 8202825094368000000,
  13049135688016000000, 25101948486128000000,
  58299012264224000000, 143011723124912000000,
  337650115453344000000, 744781242836688000000,
  1532491065990528000000, 2961705631141472000000,
  5420173801702960000000, 9463794625916544000000,
  15865932089062624000000, 25675371756591456000000,
  40283441804182400000000, 61500938724694608000000,
  91645267126703280000000, 133638193511882640000000,
  191114714719111088000000, 268543161946896016000000,
  371356422300498576000000, 506095600784980128000000,
  680563932045771488000000, 903993114766490960000000,
  1187245890677887507044064, 1544621844857725476706944,
  1993509430463033442968112, 2547618904027660844166000,
  3219103386858776466263792, 4020405078567389698127952,
  4963747316338527803206176, 6059469108564370957614752,
  7313083652270226875024928, 8721231128515373475452768,
  10273272490676630655353504, 11981751835608746117990928,
  13885761981202032956952352, 16002285897935226732952352,
  18344045285233836380952352, 20923187275344792908952352,
  23751077856218919564952352, 26838075442413843052952352,
  30193281515211282220952352, 33824268781093977516952352,
  37736793065435274988952352, 41934484211387371660952352,
  46418501562739976908952352, 51187186926820211148952352,
  56235664624882323116952352, 61555419988292065532952352,
  67133879564649861756952352, 72953868499417225532952352,
  78993105395102537292952352, 85223537036954480636952352,
  91610610685544746476952352, 98112299842387877932952352,
  104677843350014179756952352, 111245799908272449132952352,
  117740763778039382300952352, 124066574943613999052952352,
  130086923826182889612952352, 132863926243692664460952352
]

/-- The stored cumulative numerator at one batch boundary. -/
def numeratorPrefix (endpoint : Bool) (b : ℕ) : ℤ :=
  (if endpoint then endpointNumeratorPrefixes else originNumeratorPrefixes).getD b 0

/-- The final batch has 63 panels; all preceding batches have 128. -/
def numeratorBlockCount (b : ℕ) : ℕ := if b < 62 then 128 else 63

/-- Exact changes in both cumulative integer sums across one batch. -/
def NumeratorBlockCheck (b : ℕ) : Prop :=
  ∀ endpoint : Bool,
    (∑ k : Fin (numeratorBlockCount b), momentNumerator endpoint (b * 128 + k.val)) =
      numeratorPrefix endpoint (b + 1) - numeratorPrefix endpoint b

instance (b : ℕ) : Decidable (NumeratorBlockCheck b) := by
  unfold NumeratorBlockCheck
  infer_instance

open CAS.Numerics

/-- The upper denominator bound of transition row `j` as a pair, from its slot tables. -/
def transitionDenominatorPair (j : ℕ) : ℕ × ℕ :=
  let oU := pairOfNat (blockSlot 32 128 transitionOriginUpperBlocks j)
  let eU := pairOfNat (blockSlot 32 128 transitionEndpointUpperBlocks j)
  let cL := pairOfNat (blockSlot 32 128 transitionCutoffLowerBlocks j)
  let cU := pairOfNat (blockSlot 32 128 transitionCutoffUpperBlocks j)
  let lo := pairAdd (pairMul cL oU) (pairMul (pairSub (pairOfNat 1000000) cL) eU)
  let hi := pairAdd (pairMul cU oU) (pairMul (pairSub (pairOfNat 1000000) cU) eU)
  cond (pairLe lo hi) hi lo

private theorem pairValue_cond_pairLe (a b : ℕ × ℕ) :
    pairValue (cond (pairLe a b) b a) = max (pairValue a) (pairValue b) := by
  cases h : pairLe a b
  · have h' : ¬pairValue a ≤ pairValue b := fun h'' ↦ by simp [(pairLe_iff a b).mpr h''] at h
    rw [Bool.cond_false, max_eq_left (le_of_lt (not_le.mp h'))]
  · rw [Bool.cond_true, max_eq_right ((pairLe_iff a b).mp h)]

private theorem pairValue_transitionDenominatorPair {j : ℕ} (hj : j < 1600) :
    pairValue (transitionDenominatorPair j) = (transitionRow j).denominatorUpper := by
  simp only [transitionDenominatorPair, pairValue_cond_pairLe, pairValue_pairAdd,
    pairValue_pairMul, pairValue_pairSub, pairValue_pairOfNat]
  rw [transitionRow, ite_eq_left hj]
  push_cast
  rfl

/-- The numerator of the panelwise denominator bound as a pair, from the slot tables. -/
def denominatorPair (i : ℕ) : ℕ × ℕ :=
  cond (Nat.ble 3200 i && Nat.blt i 4800) (transitionDenominatorPair (i - 3200))
    (pairOfNat (blockSlot 32 128 Majorant.denominatorUpperBlocks i * 1000000))

private theorem pairValue_denominatorPair {i : ℕ} (hi : i < 8000) :
    pairValue (denominatorPair i) = denominatorNumerator i := by
  rw [denominatorPair, denominatorNumerator]
  by_cases h : 3200 ≤ i ∧ i < 4800
  · have hb : (Nat.ble 3200 i && Nat.blt i 4800) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
      exact h
    rw [ite_eq_left h, hb, Bool.cond_true,
      pairValue_transitionDenominatorPair (by omega : i - 3200 < 1600)]
  · have hb : (Nat.ble 3200 i && Nat.blt i 4800) = false := Bool.eq_false_iff.mpr fun h' ↦
      h (by simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] using h')
    rw [ite_eq_right h, hb, Bool.cond_false, pairValue_pairOfNat, Majorant.row, ite_eq_left hi]
    push_cast
    rfl

/-- The kernel bound and the curvature constant of midpoint `i` as one natural factor. -/
def momentFactor (endpoint : Bool) (i : ℕ) : ℕ :=
  384 * cond endpoint (blockSlot 32 128 kernelEndpointUpperBlocks i)
      (blockSlot 32 128 kernelOriginUpperBlocks i) +
    25 * cond (endpoint && Nat.ble 7920 i) 500000 10000

private theorem cast_momentFactor (endpoint : Bool) {i : ℕ} (hi : i < 7999) :
    (momentFactor endpoint i : ℤ) =
      384 * (if endpoint then (kernelRow i).endpointUpper else (kernelRow i).originUpper) +
        25 * (if endpoint ∧ 7920 ≤ i then 500000 else 10000) := by
  rw [kernelRow, ite_eq_left hi]
  cases endpoint
  · simp [momentFactor]
  · by_cases h : 7920 ≤ i
    · have hb : Nat.ble 7920 i = true := Nat.ble_eq.mpr h
      simp [momentFactor, hb, h]
    · have hb : Nat.ble 7920 i = false := Bool.eq_false_iff.mpr fun h' ↦ h (Nat.ble_eq.mp h')
      simp [momentFactor, hb, h]

/-- The moment numerator of midpoint `i` as a pair. -/
def momentPair (endpoint : Bool) (i : ℕ) : ℕ × ℕ :=
  pairSmul (momentFactor endpoint i) (denominatorPair i)

private theorem pairValue_momentPair (endpoint : Bool) {i : ℕ} (hi : i < 7999) :
    pairValue (momentPair endpoint i) = momentNumerator endpoint i := by
  simp only [momentPair, pairValue_pairSmul, pairValue_denominatorPair (by omega : i < 8000),
    cast_momentFactor endpoint hi, momentNumerator]
  ring

/-- The sum of the moment numerators of batch `b`, as a pair of natural sums. -/
def blockSumPair (endpoint : Bool) (b : ℕ) : ℕ × ℕ :=
  (natSum (numeratorBlockCount b) fun k ↦ (momentPair endpoint (b * 128 + k)).1,
    natSum (numeratorBlockCount b) fun k ↦ (momentPair endpoint (b * 128 + k)).2)

/-- Both checked prefix differences of batch `b`. -/
def numeratorBlockPairCheck (b : ℕ) : Bool :=
  decide (pairValue (blockSumPair false b) =
      numeratorPrefix false (b + 1) - numeratorPrefix false b) &&
    decide (pairValue (blockSumPair true b) =
      numeratorPrefix true (b + 1) - numeratorPrefix true b)

private theorem numeratorBlockCheck_of_pair {b : ℕ} (hb : b < 63)
    (h : numeratorBlockPairCheck b = true) : NumeratorBlockCheck b := by
  simp only [numeratorBlockPairCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  intro endpoint
  have hsum : (∑ k : Fin (numeratorBlockCount b), momentNumerator endpoint (b * 128 + k.val)) =
      pairValue (blockSumPair endpoint b) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ momentNumerator endpoint (b * 128 + k))]
    simp only [blockSumPair, pairValue, natSum_eq_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : b * 128 + k < 7999 := by
      simp only [Finset.mem_range, numeratorBlockCount] at hk
      split_ifs at hk <;> omega
    rw [← pairValue_momentPair endpoint hk']
    rfl
  rw [hsum]
  cases endpoint
  · exact h.1
  · exact h.2

private theorem numerator_blocks_checked : natAll 63 numeratorBlockPairCheck = true := by
  cega [fast]

/-- Every prefix difference equals its complete integer sum. -/
private theorem all_numerator_blocks (b : Fin 63) : NumeratorBlockCheck b.val :=
  numeratorBlockCheck_of_pair b.isLt (natAll_spec numerator_blocks_checked b.isLt)

/-- The complete batches sum to their recorded cumulative numerator. -/
private theorem sum_numerator_prefix (endpoint : Bool) (b : ℕ) (hb : b ≤ 62) :
    (∑ i ∈ Finset.range (b * 128), momentNumerator endpoint i) =
      numeratorPrefix endpoint b := by
  induction b with
  | zero => cases endpoint <;> cega [fast]
  | succ b ih =>
    have hb' : b < 62 := by omega
    have h := all_numerator_blocks ⟨b, by omega⟩ endpoint
    change (∑ k : Fin (numeratorBlockCount b),
      momentNumerator endpoint (b * 128 + k.val)) = _ at h
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ momentNumerator endpoint (b * 128 + k))] at h
    rw [show numeratorBlockCount b = 128 by simp [numeratorBlockCount, hb']] at h
    rw [Nat.succ_mul, Finset.sum_range_add, ih (by omega), h]
    ring

/-- The integer numerator includes every regular panel exactly once. -/
theorem sum_momentNumerator (endpoint : Bool) :
    (∑ i ∈ Finset.range 7999, momentNumerator endpoint i) = numeratorPrefix endpoint 63 := by
  have h := all_numerator_blocks ⟨62, by decide⟩ endpoint
  change (∑ k : Fin 63, momentNumerator endpoint (62 * 128 + k.val)) = _ at h
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ momentNumerator endpoint (62 * 128 + k))] at h
  rw [show (7999 : ℕ) = 62 * 128 + 63 by norm_num, Finset.sum_range_add,
    sum_numerator_prefix endpoint 62 (by omega)]
  rw [h]
  ring

/-- Rational comparisons needed for the supplied moment bounds.
The integer sums and analytic tail estimates can be reused when these bounds change. -/
def MomentBudgetCheck (parameters : MomentParameters) : Prop :=
  ((numeratorPrefix false 63 : ℚ) / (307200000000 * 3141592 ^ 2) + 1 / 20000000 ≤
    parameters.M0 ^ 2) ∧
  ((numeratorPrefix true 63 : ℚ) / (307200000000 * 3141592 ^ 2) + 3 / 200 ≤
    parameters.ML ^ 2)

instance (parameters : MomentParameters) : Decidable (MomentBudgetCheck parameters) := by
  unfold MomentBudgetCheck
  infer_instance

/-- Both rational totals, including explicit tail budgets, fit the requested moment bounds. -/
theorem rational_moment_budgets : MomentBudgetCheck canonicalMomentParameters := by
  cega [fast]

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
