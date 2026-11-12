/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Budgets.BoundTransfer
import Euler.Packets.Cylinder.High.PartBounds

public import Euler.Packets.Known.Piece.Bounds
public import Euler.Packets.Cylinder.Budgets.LinearTerm
public import Euler.Packets.Known.Term.Fields

/-!
# Bounds on the known forcing terms

The forcing of grade `p` in the coefficient induction of §3.5 is a sum of products of
lower-order known pieces, listed in the table after (3.39). Each such term gets a word bound with
an explicit shift and profile. Every nonzero term fits strictly below its target force shift,
`b_p - 10` for the mean force and `a_p - 10` for the oscillatory one, and its time profile fits
under the mean or high profile of grade `p`. The slow and fast masked products are bounded with
zero terms charged no shift, and the fifteen forcing families receive same-radius estimates
before and after angular projection.

## Main definitions

* `KnownTerm.budgetShift`: the shift charged to a known term.
* `KnownTerm.ProfileFits`: the time profile of a known term lies under a weight.
* `KnownTerm.amplitude`: the coefficient cost of a known term.
* `KnownTerm.meanBudgetShift`: the shift charged to the angle mean of a known term.

## Main results

* `KnownTerm.budgetShift_lt_mean`, `KnownTerm.budgetShift_lt_high`: the shifts fit below the
  force shifts.
* `KnownTerm.mean_profile_fits`, `KnownTerm.high_profile_fits`: the profiles fit under the mean
  and high profiles.
* `PrefixBound.maskedSlow_bound`, `PrefixBound.maskedFast_bound`: bounds on masked products.
* `PrefixBound.raw_term_bound`, `PrefixBound.mean_term_bound`, `PrefixBound.high_term_bound`:
  word bounds for one known term, its angle mean and its oscillatory part.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

section

/-! Every nonzero known summand fits strictly below its target forcing shift. -/

namespace Euler.PacketCylinderField.KnownTerm

open Euler.PacketShiftArithmetic

/-- The shift charged to a known term at grade `p` with piece grades `i`, `j`: the previous
corrector shift `a_{p-1}` for the two linear terms at `i = j = 0`, the sum of the piece shifts
plus one for an active product, and zero otherwise. -/
def budgetShift (k : KnownTerm) (p i j : ℕ) : ℕ :=
  match k with
  | .previousLinear | .previousPressure => if i=0 ∧ j=0 then highShift (p-1) else 0
  | .slow l r => if i+j=p ∧ l.Active p i ∧ r.Active p j then l.shift i+r.shift j+1 else 0
  | .fastMeanHigh =>
      if i+j=p+1 ∧ KnownPiece.mean.Active p i ∧ KnownPiece.high.Active p j then
        KnownPiece.mean.shift i+KnownPiece.high.shift j+1 else 0
  | .fastMeanCorrector =>
      if i+j=p+1 ∧ KnownPiece.mean.Active p i ∧ KnownPiece.corrector.Active p j then
        KnownPiece.mean.shift i+KnownPiece.corrector.shift j+1 else 0
  | .fastCorrectorHigh =>
      if i+j=p+1 ∧ KnownPiece.corrector.Active p i ∧ KnownPiece.high.Active p j then
        KnownPiece.corrector.shift i+KnownPiece.high.shift j+1 else 0
  | .fastCorrectorCorrector =>
      if i+j=p+1 ∧ KnownPiece.corrector.Active p i ∧ KnownPiece.corrector.Active p j then
        KnownPiece.corrector.shift i+KnownPiece.corrector.shift j+1 else 0

/-- The previous corrector shift `a_{p-1}` lies below the mean force shift. -/
private theorem previous_shift_lt (p : ℕ) (hp : 2 ≤ p) : highShift (p-1) < meanForceShift p := by
  have h := previous_linear_room p hp
  omega

/-- Every term with a nonzero mean fits strictly below the mean force shift. -/
private theorem budgetShift_lt_mean (k : KnownTerm) (p i j : ℕ) (hp : 2 ≤ p)
    (hk : k.zeroMean = false) : k.budgetShift p i j < meanForceShift p := by
  have hpos : 0 < meanForceShift p := by have h := force_shift_dominates_grade p hp; omega
  cases k with
  | previousLinear =>
      simp only [budgetShift]
      split_ifs <;> first | exact previous_shift_lt p hp | exact hpos
  | previousPressure =>
      simp only [budgetShift]
      split_ifs <;> first | exact previous_shift_lt p hp | exact hpos
  | slow l r =>
      simp only [budgetShift]
      split_ifs with h
      · exact KnownPiece.slow_shift_room l r i j p (l.active_one_le p i h.2.1)
          (r.active_one_le p j h.2.2) h.1
      · exact hpos
  | fastMeanHigh => simp [zeroMean] at hk
  | fastMeanCorrector => simp [zeroMean] at hk
  | fastCorrectorHigh =>
      simp only [budgetShift]
      split_ifs with h
      · exact KnownPiece.fast_corrector_shift_room .high i j p h.2.1.1 h.2.2.1 h.1
      · exact hpos
  | fastCorrectorCorrector =>
      simp only [budgetShift]
      split_ifs with h
      · exact KnownPiece.fast_corrector_shift_room .corrector i j p h.2.1.1
          (KnownPiece.active_one_le .corrector p j h.2.2) h.1
      · exact hpos

/-- Every term fits strictly below the high force shift. -/
theorem budgetShift_lt_high (k : KnownTerm) (p i j : ℕ) (hp : 2 ≤ p) :
    k.budgetShift p i j < highForceShift p := by
  by_cases hk : k.zeroMean = false
  · exact lt_of_lt_of_le (k.budgetShift_lt_mean p i j hp hk) (mean_force_le_high_force p)
  have hpos : 0 < highForceShift p := by have h := force_shift_dominates_grade p hp; omega
  cases k <;> simp only [zeroMean, not_true_eq_false] at hk
  all_goals simp only [budgetShift]
  all_goals split_ifs with h
  · exact KnownPiece.fast_mean_shift_room .high i j p h.2.1.1 h.2.2.1 h.1
  · exact hpos
  · exact KnownPiece.fast_mean_shift_room .corrector i j p h.2.1.1
      (KnownPiece.active_one_le .corrector p j h.2.2) h.1
  · exact hpos

end Euler.PacketCylinderField.KnownTerm


end

section

/-! The time-profile inequalities for every surviving term of the mean and high forces. -/

namespace Euler.PacketCylinderField.KnownTerm

open Euler.PacketTimeProfile

variable {K : Type*} [TopologicalSpace K]

/-- The time profile of an active known term is bounded by the weight `b`: the high profile of
grade `p - 1` for the two linear terms, the product of the piece profiles for the products. -/
def ProfileFits (k : KnownTerm) (S : Scales K) (p i j : ℕ) (b : C(K, ℝ)) : Prop :=
  match k with
  | .previousLinear | .previousPressure => ∀ t, S.high (p-1) t ≤ b t
  | .slow l r => i+j=p → l.Active p i → r.Active p j →
      ∀ t, l.profile S i t*r.profile S j t ≤ b t
  | .fastMeanHigh => i+j=p+1 → KnownPiece.mean.Active p i → KnownPiece.high.Active p j →
      ∀ t, KnownPiece.mean.profile S i t*KnownPiece.high.profile S j t ≤ b t
  | .fastMeanCorrector => i+j=p+1 → KnownPiece.mean.Active p i → KnownPiece.corrector.Active p j →
      ∀ t, KnownPiece.mean.profile S i t*KnownPiece.corrector.profile S j t ≤ b t
  | .fastCorrectorHigh => i+j=p+1 → KnownPiece.corrector.Active p i → KnownPiece.high.Active p j →
      ∀ t, KnownPiece.corrector.profile S i t*KnownPiece.high.profile S j t ≤ b t
  | .fastCorrectorCorrector => i+j=p+1 → KnownPiece.corrector.Active p i →
      KnownPiece.corrector.Active p j →
      ∀ t, KnownPiece.corrector.profile S i t*KnownPiece.corrector.profile S j t ≤ b t

/-- Every term with a nonzero mean has profile below the mean profile of
grade `p`. -/
private theorem mean_profile_fits (k : KnownTerm) (S : Scales K) (p i j : ℕ)
    (hp : 2 ≤ p) (hk : k.zeroMean = false) : k.ProfileFits S p i j (S.mean p) := by
  cases k with
  | previousLinear | previousPressure =>
      intro t
      simpa only [Scales.high_apply, Scales.mean_apply, highScale, meanScale,
        show 2*1-2=0 by omega, pow_one, pow_zero, one_mul, mul_one] using
        weighted_mean_mul_le (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t)
          S.H0_one_le 1 0 0 (p-1) 1 p (by omega) (by omega)
  | slow l r =>
      intro hn hl hr
      exact KnownPiece.slow_profile_mean l r S i j p
        (l.active_one_le p i hl) (r.active_one_le p j hr) hn
  | fastMeanHigh => simp [zeroMean] at hk
  | fastMeanCorrector => simp [zeroMean] at hk
  | fastCorrectorHigh =>
      intro hn hl hr
      exact KnownPiece.fast_corrector_profile_mean .high S i j p (by decide) hl.1 hr.1 hn
  | fastCorrectorCorrector =>
      intro hn hl hr
      exact KnownPiece.fast_corrector_profile_mean .corrector S i j p (by decide) hl.1
        (KnownPiece.active_one_le .corrector p j hr) hn

/-- Every term that is not purely mean has profile below the high profile of
grade `p`. -/
private theorem high_profile_fits (k : KnownTerm) (S : Scales K) (p i j : ℕ)
    (hk : k.meanOnly = false) : k.ProfileFits S p i j (S.high p) := by
  cases k with
  | previousLinear => exact S.high_mono (Nat.sub_le p 1)
  | previousPressure => exact S.high_mono (Nat.sub_le p 1)
  | slow l r =>
      have hnot : ¬ (l = .mean ∧ r = .mean) := by
        rintro ⟨rfl, rfl⟩
        simp [meanOnly] at hk
      intro hn hl hr
      exact KnownPiece.slow_profile_high l r S i j p
        (l.active_one_le p i hl) (r.active_one_le p j hr) hn hnot
  | fastMeanHigh =>
      intro hn hl hr
      exact KnownPiece.fast_mean_profile_high .high S i j p (by decide)
        (KnownPiece.active_one_le .mean p i hl) hr.1 hn
  | fastMeanCorrector =>
      intro hn hl hr
      exact KnownPiece.fast_mean_profile_high .corrector S i j p (by decide)
        (KnownPiece.active_one_le .mean p i hl) (KnownPiece.active_one_le .corrector p j hr) hn
  | fastCorrectorHigh =>
      intro hn hl hr
      exact KnownPiece.fast_corrector_profile_high .high S i j p (by decide) hl.1 hr.1 hn
  | fastCorrectorCorrector =>
      intro hn hl hr
      exact KnownPiece.fast_corrector_profile_high .corrector S i j p (by decide) hl.1
        (KnownPiece.active_one_le .corrector p j hr) hn

end Euler.PacketCylinderField.KnownTerm


end

section

/-! Bounds on the masked slow and fast products, with zero terms charged no shifts. -/

noncomputable section

namespace Euler.PacketCylinderField.PrefixBound

open Set Euler.PacketPointJets Euler.PacketProfileRecursion Euler.PacketTimeProfile
  Euler.ParameterWordGevrey

variable {P T : ℝ} [Fact (0 < P)] {p : ℕ} {a : ℕ → Profile}
  {F : PrefixFields P T p a} {hT : 0 ≤ T} {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (BF : PrefixBound F hT S R) {O : Operators} {C : CoefficientData P T O} (BC : CoefficientBudget C)

/-- The masked product `B (l.jet i) (r.jet j)`, set to zero unless `i + j = n`, vanishes when
`i + j ≠ n` or one of the two pieces is inactive at its grade. -/
private theorem masked_eq_zero (l r : KnownPiece) {i j n : ℕ}
    (hactive : ¬ (i + j = n ∧ l.Active p i ∧ r.Active p j))
    (B : VectorJet →ₗ[ℝ] VectorJet →ₗ[ℝ] ℝ^3) (z : Domain) :
    (if i + j = n then B (l.jet O p a z i) (r.jet O p a z j) else 0) = 0 := by
  by_cases hn : i + j = n
  · rw [ite_eq_left hn]
    by_cases hl : l.Active p i
    · have hr : ¬ r.Active p j := fun hr ↦ hactive ⟨hn, hl, hr⟩
      rw [r.jet_zero_of_inactive O p a z j hr, map_zero]
    · rw [l.jet_zero_of_inactive O p a z i hl, map_zero, LinearMap.zero_apply]
  · rw [ite_eq_right hn]

include BF

/-- A word bound for the masked slow product of two known pieces, charged no
shift when the product vanishes. -/
private theorem maskedSlow_bound (l r : KnownPiece) (i j n : ℕ) {raw : VectorField}
    (W : Field P T raw) (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (x, θ)) = if i + j = n then
      slowAdvection (O.inverseFrame (t, (x, θ))) (l.jet O p a (t, (x, θ)) i)
          (r.jet O p a (t, (x, θ)) j) else 0)
    (b : C(Icc (0 : ℝ) T, ℝ)) (hb : ∀ t, 0 < b t)
    (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (hprofile : i + j = n → l.Active p i → r.Active p j →
      ∀ t, l.profile S i t * r.profile S j t ≤ b t) :
    (W.normalized hT b hb).WordBound 6 R BC.slowCost
      (if i+j=n ∧ l.Active p i ∧ r.Active p j then l.shift i+r.shift j+1 else 0) := by
  by_cases hactive : i+j=n ∧ l.Active p i ∧ r.Active p j
  · have hbound := BC.slow_bound (F.pieceJet O l i) (F.pieceJet O r j) hT
      (l.profile S i) (r.profile S j) b (l.profile_pos S i) (r.profile_pos S j) hb
      (BF.pieceJet hR O l i) (BF.pieceJet hR O r j) hR hRc
      (hprofile hactive.1 hactive.2.1 hactive.2.2)
    have ht := hbound.normalized_of_raw_eq W hT b hb (fun t x θ ↦ by
      rw [he t x θ, ite_eq_left hactive.1])
    simpa only [ite_eq_left hactive] using ht
  · have hz : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (x, θ)) = 0 := fun t x θ ↦ by
      rw [he t x θ]
      exact masked_eq_zero l r hactive _ _
    have ht :=
        (Field.wordBound_normalized_of_zero W hz hT b hb 6 R 0).mono_amplitude hR BC.slowCost_nonneg
    simpa only [ite_eq_right hactive] using ht

/-- A word bound for the masked fast product of two known pieces, charged no
shift when the product vanishes. -/
private theorem maskedFast_bound (l r : KnownPiece) (i j n : ℕ) {raw : VectorField}
    (W : Field P T raw) (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (x, θ)) = if i + j = n then
      fastAdvection (O.normal (t, (x, θ))) (l.jet O p a (t, (x, θ)) i)
          (r.jet O p a (t, (x, θ)) j) else 0)
    (b : C(Icc (0 : ℝ) T, ℝ)) (hb : ∀ t, 0 < b t)
    (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (hprofile : i + j = n → l.Active p i → r.Active p j →
      ∀ t, l.profile S i t * r.profile S j t ≤ b t) :
    (W.normalized hT b hb).WordBound 6 R BC.fastCost
      (if i+j=n ∧ l.Active p i ∧ r.Active p j then l.shift i+r.shift j+1 else 0) := by
  by_cases hactive : i+j=n ∧ l.Active p i ∧ r.Active p j
  · have hbound := BC.fast_bound (F.pieceJet O l i) (F.pieceJet O r j) hT
      (l.profile S i) (r.profile S j) b (l.profile_pos S i) (r.profile_pos S j) hb
      (BF.pieceJet hR O l i) (BF.pieceJet hR O r j) hR hRc
      (hprofile hactive.1 hactive.2.1 hactive.2.2)
    have ht := hbound.normalized_of_raw_eq W hT b hb (fun t x θ ↦ by cas)
    simpa only [ite_eq_left hactive] using ht
  · have hz : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (x, θ)) = 0 := fun t x θ ↦ by
      rw [he t x θ]
      exact masked_eq_zero l r hactive _ _
    have ht :=
        (Field.wordBound_normalized_of_zero W hz hT b hb 6 R 0).mono_amplitude hR BC.fastCost_nonneg
    simpa only [ite_eq_right hactive] using ht

end Euler.PacketCylinderField.PrefixBound

end

end

section

/-! Same-radius estimates for the fifteen forcing families, before and after angular projection. -/

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion Euler.PacketTimeProfile
  Euler.PacketShiftArithmetic Euler.ParameterWordGevrey

namespace KnownTerm

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P T O}

/-- The coefficient amplitude of a known term: the linear, multiplier, slow
or fast cost of its family. -/
def amplitude (k : KnownTerm) (B : CoefficientBudget C) : ℝ :=
  match k with
  | .previousLinear => B.linearCost
  | .previousPressure => B.multiplierCost
  | .slow _ _ => B.slowCost
  | _ => B.fastCost

/-- The amplitude of a known term is nonnegative. -/
private theorem amplitude_nonneg (k : KnownTerm) (B : CoefficientBudget C) : 0 ≤ k.amplitude B := by
  cases k <;> first
    | exact B.linearCost_nonneg
    | exact B.multiplierCost_nonneg
    | exact B.slowCost_nonneg
    | exact B.fastCost_nonneg

/-- Twice the amplitude of a known term is at most the common term cost. -/
private theorem twice_amplitude_le (k : KnownTerm) (B : CoefficientBudget C) :
    2*k.amplitude B ≤ B.termCost := by
  cases k <;> first
    | exact B.twice_linearCost_le
    | exact B.twice_multiplierCost_le
    | exact B.twice_slowCost_le
    | exact B.twice_fastCost_le

/-- The amplitude of a known term is at most the common term cost. -/
private theorem amplitude_le (k : KnownTerm) (B : CoefficientBudget C) :
    k.amplitude B ≤ B.termCost := by
  have h := k.twice_amplitude_le B
  have h0 := k.amplitude_nonneg B
  linarith

/-- The shift charged to the angle mean of a known term; zero-mean terms are
charged nothing. -/
def meanBudgetShift (k : KnownTerm) (p i j : ℕ) : ℕ := if k.zeroMean then 0 else k.budgetShift p i j

/-- Every mean shift lies strictly below the mean force shift. -/
theorem meanBudgetShift_lt (k : KnownTerm) (p i j : ℕ) (hp : 2 ≤ p) :
    k.meanBudgetShift p i j < meanForceShift p := by
  by_cases hz : k.zeroMean = true
  · simp only [meanBudgetShift, ite_eq_left hz]
    have h := force_shift_dominates_grade p hp
    omega
  · simp only [meanBudgetShift, ite_eq_right hz]
    exact k.budgetShift_lt_mean p i j hp (Bool.eq_false_of_not_eq_true hz)

end KnownTerm

namespace PrefixBound

variable {P T : ℝ} [Fact (0 < P)] {p : ℕ} {a : ℕ → Profile}
  {F : PrefixFields P T p a} {O : Operators} {C : CoefficientData P T O}
  (hp : 2 ≤ p) (hT : 0 < T) {corrector_t : VectorField} (Ct : Field P T corrector_t)
  (hCt : TimeDerivative hT.le
    (F.corrector (p - 1)
      (Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hp) (Nat.zero_lt_succ 0))) Ct)
  (pressure : Field P T (pressureGradient (a (p - 1)).highPressure))
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (BF : PrefixBound F hT.le S R) (BC : CoefficientBudget C)
  (hCtBound : (Ct.normalized hT.le (S.high (p - 1)) (S.high_pos (p - 1))).WordBound 6 R 1
    (highShift (p - 1)))
  (hPressureBound : (pressure.normalized hT.le (S.high (p - 1)) (S.high_pos (p - 1))).WordBound 6 R
    1
    (highShift (p - 1)))
  (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)

include BF hCtBound hPressureBound hR hRc

/-- A word bound for one known term with the shift `budgetShift` and any
weight the profile fits under. -/
theorem raw_term_bound (k : KnownTerm) (i j : ℕ)
    (b : C(Icc (0 : ℝ) T, ℝ)) (hb : ∀ t, 0 < b t) (hprofile : k.ProfileFits S p i j b) :
    ((F.termField C (by omega) hT Ct hCt pressure k i j).normalized hT.le b hb).WordBound
      6 R (k.amplitude BC) (k.budgetShift p i j) := by
  cases k with
  | previousLinear =>
      by_cases hij : i=0 ∧ j=0
      · have hbound := BC.previousLinear_bound hT S p b hb (F.corrector (p-1) (by omega)) Ct hCt
          (BF.corrector (p-1) (by omega) (by omega)) hCtBound hRc hprofile
        have ht :=
            hbound.normalized_of_raw_eq
                (F.termField C (by omega) hT Ct hCt pressure .previousLinear i j)
          hT.le b hb (fun t x θ ↦ by simp only [KnownTerm.raw, ite_eq_left hij])
        simpa only [KnownTerm.amplitude, KnownTerm.budgetShift, ite_eq_left hij] using ht
      · have hz : ∀ (t : Icc (0 : ℝ) T) x θ, KnownTerm.previousLinear.raw O p a i j (t, (x, θ)) =
          0 := by
          intro t x θ
          simp only [KnownTerm.raw, ite_eq_right hij]
        have ht := (Field.wordBound_normalized_of_zero
          (F.termField C (by omega) hT Ct hCt pressure .previousLinear i j) hz hT.le b hb 6 R
              0).mono_amplitude
            hR BC.linearCost_nonneg
        simpa only [KnownTerm.amplitude, KnownTerm.budgetShift, ite_eq_right hij] using ht
  | previousPressure =>
      by_cases hij : i=0 ∧ j=0
      · have hbound := BC.previousPressure_bound hT S p b hb (a (p-1)).highPressure pressure
          hPressureBound hRc hprofile
        have ht :=
            hbound.normalized_of_raw_eq
                (F.termField C (by omega) hT Ct hCt pressure .previousPressure i j)
          hT.le b hb (fun t x θ ↦ by simp only [KnownTerm.raw, ite_eq_left hij])
        simpa only [KnownTerm.amplitude, KnownTerm.budgetShift, ite_eq_left hij] using ht
      · have hz : ∀ (t : Icc (0 : ℝ) T) x θ, KnownTerm.previousPressure.raw O p a i j (t, (x, θ)) =
          0 := by
          intro t x θ
          simp only [KnownTerm.raw, ite_eq_right hij]
        have ht := (Field.wordBound_normalized_of_zero
          (F.termField C (by omega) hT Ct hCt pressure .previousPressure i j) hz hT.le b hb 6 R
              0).mono_amplitude
            hR BC.multiplierCost_nonneg
        simpa only [KnownTerm.amplitude, KnownTerm.budgetShift, ite_eq_right hij] using ht
  | slow l r =>
      exact BF.maskedSlow_bound BC l r i j p
          (F.termField C (by omega) hT Ct hCt pressure (.slow l r) i j)
        (fun _ _ _ ↦ rfl) b hb hR hRc hprofile
  | fastMeanHigh =>
      exact BF.maskedFast_bound BC .mean .high i j (p+1)
        (F.termField C (by omega) hT Ct hCt pressure .fastMeanHigh i j)
        (fun _ _ _ ↦ rfl) b hb hR hRc hprofile
  | fastMeanCorrector =>
      exact BF.maskedFast_bound BC .mean .corrector i j (p+1)
        (F.termField C (by omega) hT Ct hCt pressure .fastMeanCorrector i j)
        (fun _ _ _ ↦ rfl) b hb hR hRc hprofile
  | fastCorrectorHigh =>
      exact BF.maskedFast_bound BC .corrector .high i j (p+1)
        (F.termField C (by omega) hT Ct hCt pressure .fastCorrectorHigh i j)
        (fun _ _ _ ↦ rfl) b hb hR hRc hprofile
  | fastCorrectorCorrector =>
      exact BF.maskedFast_bound BC .corrector .corrector i j (p+1)
        (F.termField C (by omega) hT Ct hCt pressure .fastCorrectorCorrector i j)
        (fun _ _ _ ↦ rfl) b hb hR hRc hprofile

/-- A word bound for the angle mean of one known term, weighted by the mean
profile of grade `p`. -/
theorem mean_term_bound (k : KnownTerm) (i j : ℕ) :
    ((F.meanTermField C (by omega) hT Ct hCt pressure k i j).normalized hT.le (S.mean p)
      (S.mean_pos p)).WordBound
      6 R BC.termCost (k.meanBudgetShift p i j) := by
  by_cases hz : k.zeroMean = true
  · have hzraw : ∀ (t : Icc (0 : ℝ) T) x θ, k.meanRaw O p a i j (t, (x, θ)) = 0 := by
      intro t x θ
      simp only [KnownTerm.meanRaw, ite_eq_left hz, Pi.zero_apply]
    have ht := (Field.wordBound_normalized_of_zero
      (F.meanTermField C (by omega) hT Ct hCt pressure k i j) hzraw hT.le
      (S.mean p) (S.mean_pos p) 6 R 0).mono_amplitude hR BC.termCost_nonneg
    simpa only [KnownTerm.meanBudgetShift, ite_eq_left hz] using ht
  · have hbound := raw_term_bound hp hT Ct hCt pressure BF BC hCtBound hPressureBound hR hRc
      k i j (S.mean p) (S.mean_pos p)
          (k.mean_profile_fits S p i j hp (Bool.eq_false_of_not_eq_true hz))
    have ht := (hbound.normalized_angleMean hT.le).normalized_of_raw_eq
      (F.meanTermField C (by omega) hT Ct hCt pressure k i j) hT.le (S.mean p) (S.mean_pos p)
      (fun t x θ ↦ by simp only [KnownTerm.meanRaw, ite_eq_right hz, C.period_eq])
    have hh := ht.mono_amplitude hR (k.amplitude_le BC)
    simpa only [KnownTerm.meanBudgetShift, ite_eq_right hz] using hh

/-- A word bound for the oscillatory part of one known term, weighted by the high profile of
grade `p`. -/
theorem high_term_bound (k : KnownTerm) (i j : ℕ) :
    ((F.highTermField C (by omega) hT Ct hCt pressure k i j).normalized hT.le (S.high p)
      (S.high_pos p)).WordBound
      6 R BC.termCost (k.budgetShift p i j) := by
  by_cases hm : k.meanOnly = true
  · have hzraw : ∀ (t : Icc (0 : ℝ) T) x θ, k.highRaw O p a i j (t, (x, θ)) = 0 := by
      intro t x θ
      simp only [KnownTerm.highRaw, ite_eq_left hm, Pi.zero_apply]
    exact (Field.wordBound_normalized_of_zero
      (F.highTermField C (by omega) hT Ct hCt pressure k i j) hzraw hT.le
      (S.high p) (S.high_pos p) 6 R (k.budgetShift p i j)).mono_amplitude hR BC.termCost_nonneg
  · have hbound := raw_term_bound hp hT Ct hCt pressure BF BC hCtBound hPressureBound hR hRc
      k i j (S.high p) (S.high_pos p)
          (k.high_profile_fits S p i j (Bool.eq_false_of_not_eq_true hm))
    by_cases hz : k.zeroMean = true
    · have ht := hbound.normalized_of_raw_eq (F.highTermField C (by omega) hT Ct hCt pressure k i j)
        hT.le (S.high p) (S.high_pos p)
        (fun t x θ ↦ by simp only [KnownTerm.highRaw, ite_eq_right hm, ite_eq_left hz])
      exact ht.mono_amplitude hR (k.amplitude_le BC)
    · have ht := (hbound.normalized_highPart hT.le (S.high p) (S.high_pos p)).normalized_of_raw_eq
        (F.highTermField C (by omega) hT Ct hCt pressure k i j) hT.le (S.high p) (S.high_pos p)
        (fun t x θ ↦ by simp only
          [KnownTerm.highRaw, ite_eq_right hm, ite_eq_right hz, C.period_eq])
      exact ht.mono_amplitude hR (k.twice_amplitude_le BC)

end PrefixBound
end Euler.PacketCylinderField

end

end
