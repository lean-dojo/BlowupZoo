/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.ScheduleFacts
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Named facts of the schedule

`ScheduleFacts W P εs N1 k sig` (in `AffineCore.Design.Statement.ScheduleFacts`) says that, for
every `m` up to which the gradient scales `sig` obey the clock law `c_Σ N_j^β ≤ sig_j² ≤ C_Σ N_j^β`,
fifteen families of inequalities `SchedS1` to `sched_S15` hold between the scales, the tilts `s_j`,
the rates `Γ_j`, `Λ_j`, the log gains `L_j` and the frequencies `N_j`. They express that each stage
is much larger than all earlier ones put together. The clauses of each family have names (namespaces
`SchedS1` to `sched_S15`), and so do the projections of `ScheduleFacts`.

We also derive the sums that Lemma S needs: `sum_sigma_s2_le_eps` bounds the stirring the steers
have accumulated, `tail_sum_le_four_eps` the tilt carried to later stages,
`oldAmp_tail_le_two_eps_sq` the gradient of all older layers against the unit of stage `q`, and
`steer_leg_small` the three small quantities of a single steer.
-/

public section

noncomputable section
open scoped BigOperators

namespace AffineCore

open TheoremA

namespace SchedClockLaw

/-- The clock law starts from the base scale: `sig 0 = σ_0`. -/
theorem sigma_zero {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {sig : ℕ → ℝ} {n : ℕ}
    (h : SchedClockLaw W P N1 sig n) : sig 0 = P.sigma0 := h.1
/-- Under the clock law up to `n`, every scale `sig j` with `1 ≤ j ≤ n` is positive. -/
theorem pos {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {sig : ℕ → ℝ} {n : ℕ}
    (h : SchedClockLaw W P N1 sig n) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) : 0 < sig j :=
  (h.2 j hj hjn).1
/-- Under the clock law up to `n`, `c_Σ N_j^β ≤ sig_j²` for `1 ≤ j ≤ n`. -/
theorem lo {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {sig : ℕ → ℝ} {n : ℕ}
    (h : SchedClockLaw W P N1 sig n) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    W.cSig * N P N1 j ^ beta ≤ sig j ^ 2 := (h.2 j hj hjn).2.1

end SchedClockLaw

namespace SchedS1

/-- Scale separation: `sig_{j-1}³ ≤ sig_j` and `sig_{j-1} ≤ εs sig_j`. -/
theorem sep {εs : ℝ} {sig : ℕ → ℝ} {m : ℕ} (h : SchedS1 εs sig m) {j : ℕ} (hj : 1 ≤ j)
    (hjm : j + 1 ≤ m) : sig (j - 1) ^ 3 ≤ sig j ∧ sig (j - 1) ≤ εs * sig j := h.1 j hj hjm
/-- Ratio of consecutive scales: `sig_{j-1} ≤ εs sig_j`. -/
theorem ratio {εs : ℝ} {sig : ℕ → ℝ} {m : ℕ} (h : SchedS1 εs sig m) {j : ℕ} (hj : 1 ≤ j)
    (hjm : j + 1 ≤ m) : sig (j - 1) ≤ εs * sig j := (h.1 j hj hjm).2
/-- Every scale before stage `m` is at least one. -/
theorem one_le {εs : ℝ} {sig : ℕ → ℝ} {m : ℕ} (h : SchedS1 εs sig m) {q : ℕ} (hq : q + 1 ≤ m) :
    1 ≤ sig q := h.2.1 q hq
/-- The clock quotient `sig_p / sig_{j-1}` is at most `εs ^ (j - 1 - p)`. -/
private theorem clockQuot_le {εs : ℝ} {sig : ℕ → ℝ} {m : ℕ} (h : SchedS1 εs sig m) {p j : ℕ}
    (hpj : p + 1 ≤ j) (hjm : j ≤ m) : clockQuot sig p j ≤ εs ^ (j - 1 - p) := h.2.2.1 p j hpj hjm
/-- Clock quotients sum to at most one: `(1 - εs) Σ_{p < j ≤ n} sig_p / sig_{j-1} ≤ 1`. -/
theorem sum_clockQuot {εs : ℝ} {sig : ℕ → ℝ} {m : ℕ} (h : SchedS1 εs sig m) (p : ℕ) {n : ℕ}
    (hn : n ≤ m) : (1 - εs) * (∑ j ∈ Finset.Ioc p n, clockQuot sig p j) ≤ 1 := h.2.2.2.1 p n hn
/-- The scales are dominated by the last one: `(1 - εs) Σ_{p ≤ q} sig_p ≤ sig_q`. -/
theorem sum_sigma {εs : ℝ} {sig : ℕ → ℝ} {m : ℕ} (h : SchedS1 εs sig m) {q : ℕ} (hq : q + 1 ≤ m) :
    (1 - εs) * (∑ p ∈ Finset.range (q + 1), sig p) ≤ sig q := (h.2.2.2.2.1 q hq).1
/-- The squares of the scales are dominated by the last one:
`(1 - εs²) Σ_{p ≤ q} sig_p² ≤ sig_q²`. -/
theorem sum_sigma_sq {εs : ℝ} {sig : ℕ → ℝ} {m : ℕ} (h : SchedS1 εs sig m) {q : ℕ}
    (hq : q + 1 ≤ m) : (1 - εs ^ 2) * (∑ p ∈ Finset.range (q + 1), sig p ^ 2) ≤ sig q ^ 2 :=
  (h.2.2.2.2.1 q hq).2

end SchedS1

namespace SchedS3

/-- The planting tilt `s_j` of every stage `j ≥ 2` is positive. -/
theorem s_pos {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {s varpi : ℕ → ℝ}
    {m : ℕ}
    (h : SchedS3 W P εs N1 k s varpi m) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) : 0 < s j :=
    (h.1 j hj hjm).1
/-- The planting tilt of every stage `j ≥ 2` is at most `εs`. -/
theorem s_le {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {s varpi : ℕ → ℝ}
    {m : ℕ}
    (h : SchedS3 W P εs N1 k s varpi m) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) : s j ≤ εs :=
    (h.1 j hj hjm).2.1
/-- The tilt amplitude is the log gain times the tilt: `ϖ_j = L_j s_j`. -/
theorem varpi_eq {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {s varpi : ℕ → ℝ}
    {m : ℕ}
    (h : SchedS3 W P εs N1 k s varpi m) {j : ℕ} (hj : 2 ≤ j)
    (hjm : j ≤ m) : varpi j = logGain P N1 k j * s j := (h.1 j hj hjm).2.2.1
/-- `C_S s_j ≤ εs` for every stage `j ≥ 2`. -/
theorem CS_s_le {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {s varpi : ℕ → ℝ}
    {m : ℕ}
    (h : SchedS3 W P εs N1 k s varpi m) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) : W.CS * s j ≤ εs :=
    (h.1 j hj hjm).2.2.2.2.1
/-- The tilts stay inside a small cone around the first one: `2 C_ϑ s_j ≤ εs s_*`. -/
theorem cone_s {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {s varpi : ℕ → ℝ}
    {m : ℕ}
    (h : SchedS3 W P εs N1 k s varpi m) {j : ℕ} (hj : 2 ≤ j)
    (hjm : j ≤ m) : 2 * W.Cvth * s j ≤ εs * P.sStar := (h.1 j hj hjm).2.2.2.2.2.1
/-- The tilt amplitudes stay inside the cone as well: `(C_φ + 2 C_ϑ) ϖ_j ≤ εs s_*`. -/
theorem cone_varpi {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {s varpi : ℕ → ℝ} {m : ℕ}
    (h : SchedS3 W P εs N1 k s varpi m) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) :
    (W.Cphi + 2 * W.Cvth) * varpi j ≤ εs * P.sStar :=
  (h.1 j hj hjm).2.2.2.2.2.2
/-- For `j ≥ 3`, `ϖ_j ≤ εs s_{j-1}`: each tilt amplitude is small against the previous tilt. -/
theorem varpi_le_s_prev {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {s varpi : ℕ → ℝ} {m : ℕ}
    (h : SchedS3 W P εs N1 k s varpi m) {j : ℕ} (hj : 3 ≤ j) (hjm : j ≤ m) : varpi j ≤ εs * s
    (j - 1) :=
  h.2.1 j hj hjm

end SchedS3

namespace SchedS4

/-- Tails of the tilts are small: `Σ_{j < l ≤ n} s_l ≤ εs s_j`. -/
theorem tail {εs : ℝ} {s : ℕ → ℝ} {m : ℕ} (h : SchedS4 εs s m) {j n : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n) (hnm : n ≤ m) : (∑ l ∈ Finset.Ioc j n, s l) ≤ εs * s j := h j n hj hjn hnm

end SchedS4

namespace SchedS5

/-- The log gain `L_l` of every stage is positive. -/
theorem L_pos {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : SchedS5 W P εs N1 k m) {l : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) : 0 < logGain P N1 k l :=
    (h.1 l hl hlm).1
/-- `εs L_l ≥ 1`: the log gain is large against `1 / εs`. -/
theorem one_le_eps_L {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : SchedS5 W P εs N1 k m) {l : ℕ} (hl : 1 ≤ l)
    (hlm : l ≤ m) : 1 ≤ εs * logGain P N1 k l := (h.1 l hl hlm).2.1
/-- The log gain is at least `5 log N_l`. -/
theorem five_log_le_L {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : SchedS5 W P εs N1 k m) {l : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) : 5 * Real.log
    (N P N1 l) ≤ logGain P N1 k l :=
  (h.1 l hl hlm).2.2.1

end SchedS5

namespace SchedS6

/-- `L_j⁴ sig_{j-2}² ≤ εs sig_{j-1}` for `j ≥ 2`. -/
private theorem L4_sigma_sq_le {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ} {m : ℕ}
    (h : SchedS6 P εs N1 k sig m) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) :
    logGain P N1 k j ^ 4 * sig (j - 2) ^ 2 ≤ εs * sig (j - 1) := h j hj hjm

end SchedS6

namespace SchedS7

/-- The amplitude of the datum is small against the first clock: `A_0 ≤ εs² c_Σ N_1^β`. -/
theorem A0_le_clock1 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {sig Gam : ℕ → ℝ} {m : ℕ}
    (h : SchedS7 W P εs N1 sig Gam m) (hm : 1 ≤ m) : P.A0 ≤ εs ^ 2 * (W.cSig * N P N1 1 ^ beta) :=
  (h.2.2.2 hm).1
/-- `A_0³ ≤ c_Σ N_1^β`. -/
theorem A0_cube_le_clock1 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {sig Gam : ℕ → ℝ}
    {m : ℕ}
    (h : SchedS7 W P εs N1 sig Gam m) (hm : 1 ≤ m) : P.A0 ^ 3 ≤ W.cSig * N P N1 1 ^ beta :=
  (h.2.2.2 hm).2

end SchedS7

namespace SchedS8

/-- The scale below stage `j` is at most the gauge: `sig_{j-1} ≤ Π_j`. -/
theorem sigma_le_gauge {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {sig s Gam Lam : ℕ → ℝ}
    {m : ℕ}
    (h : SchedS8 W P εs N1 sig s Gam Lam m) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) : sig
    (j - 1) ≤ gaugePi P N1 j := (h.1 j hj hjm).2.1
/-- `sig_{j-1} ℓ_j ≤ 1/4`, with `ℓ_j` the core radius of stage `j`. -/
theorem sigma_ell_le_quarter {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ}
    {sig s Gam Lam : ℕ → ℝ} {m : ℕ}
    (h : SchedS8 W P εs N1 sig s Gam Lam m) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) : sig
    (j - 1) * ell P N1 j ≤ 1 / 4 :=
  (h.1 j hj hjm).2.2.2.2.2.1
/-- `C_K ≤ s_j sig_{j-1}`. -/
theorem CK_le_s_sigma {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {sig s Gam Lam : ℕ → ℝ}
    {m : ℕ}
    (h : SchedS8 W P εs N1 sig s Gam Lam m) {j : ℕ} (hj : 2 ≤ j)
    (hjm : j ≤ m) : W.CK ≤ s j * sig (j - 1) := (h.1 j hj hjm).2.2.2.2.2.2.2.2.1
/-- `C_K² ≤ s_j² Π_j`. -/
theorem CK_sq_le {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {sig s Gam Lam : ℕ → ℝ} {m : ℕ}
    (h : SchedS8 W P εs N1 sig s Gam Lam m) {j : ℕ} (hj : 2 ≤ j)
    (hjm : j ≤ m) : W.CK ^ 2 ≤ s j ^ 2 * gaugePi P N1 j := (h.1 j hj hjm).2.2.2.2.2.2.2.2.2.1
/-- The steer rate `Λ_i Γ_i` of stage `i ≤ j + 1` is at most `εs ^ (j + 1 - i) Π_j`. -/
theorem rateX_le_pow_gauge {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ}
    {sig s Gam Lam : ℕ → ℝ} {m : ℕ}
    (h : SchedS8 W P εs N1 sig s Gam Lam m) {j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ m) {i : ℕ}
    (hi : 1 ≤ i)
    (hij : i ≤ j + 1) : rateX Gam Lam i ≤ εs ^ (j + 1 - i) * gaugePi P N1 j :=
  (h.2.2.2.2.2.2.1 j hj hjm).2.2.1 i hi hij
/-- Every frequency `N_j` with `j ≤ m` is positive. -/
theorem N_pos {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {sig s Gam Lam : ℕ → ℝ} {m : ℕ}
    (h : SchedS8 W P εs N1 sig s Gam Lam m) {j : ℕ}
    (hjm : j ≤ m) : 0 < N P N1 j := h.2.2.2.2.2.2.2.2.1 j hjm

end SchedS8

namespace SchedS9

/-- Tilt and scales: `s_j sig_{j-1} = L_j sig_{j-2}` for `j ≥ 2`. -/
private theorem s_sigma_eq {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig s Gam Lam varpi : ℕ → ℝ}
    {m : ℕ}
    (h : SchedS9 P εs N1 k sig s Gam Lam varpi m) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) : s j * sig
    (j - 1) = logGain P N1 k j * sig (j - 2) := (h.1 j hj hjm).1
/-- `Γ_j ≤ L_j sig_{j-2}` for `j ≥ 2`. -/
private theorem Gam_le_L_sigma {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig s Gam Lam varpi : ℕ → ℝ} {m : ℕ}
    (h : SchedS9 P εs N1 k sig s Gam Lam varpi m) {j : ℕ} (hj : 2 ≤ j)
    (hjm : j ≤ m) : Gam j ≤ logGain P N1 k j * sig (j - 2) := (h.1 j hj hjm).2.1
/-- `(1 - εs) L_j sig_{j-2} ≤ Γ_j` for `j ≥ 2`, so the rate is the log gain times the scale two
stages down. -/
theorem Gam_ge {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig s Gam Lam varpi : ℕ → ℝ} {m : ℕ}
    (h : SchedS9 P εs N1 k sig s Gam Lam varpi m) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) :
    (1 - εs) * (logGain P N1 k j * sig (j - 2)) ≤ Gam j :=
  (h.1 j hj hjm).2.2.1
/-- `ϖ_j sig_{j-1} ≤ (1 + εs) Λ_j Γ_j` for `j ≥ 2`. -/
theorem steerWeight_sigma_le {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig s Gam Lam varpi : ℕ → ℝ} {m : ℕ}
    (h : SchedS9 P εs N1 k sig s Gam Lam varpi m) {j : ℕ} (hj : 2 ≤ j)
    (hjm : j ≤ m) : steerWeight P.cLam P.sStar varpi j * sig (j - 1) ≤ (1 + εs) * rateX Gam Lam j :=
  (h.1 j hj hjm).2.2.2.2.2.2.2.2.2.2.2.1
/-- The first rate is at least `(s_* - s_*³ / 6) σ_0`, the lower bound on `sin s_* · σ_0`. -/
theorem Gam_one_ge {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig s Gam Lam varpi : ℕ → ℝ} {m : ℕ}
    (h : SchedS9 P εs N1 k sig s Gam Lam varpi m) (hm : 1 ≤ m) :
    (P.sStar - P.sStar ^ 3 / 6) * P.sigma0 ≤ Gam 1 := (h.2 hm).2.1
/-- The first steer rate is `Λ_1 Γ_1`. -/
theorem rateX_one_eq {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig s Gam Lam varpi : ℕ → ℝ}
    {m : ℕ}
    (h : SchedS9 P εs N1 k sig s Gam Lam varpi m)
    (hm : 1 ≤ m) : rateX Gam Lam 1 = P.Lambda1 * Gam 1 := (h.2 hm).2.2.2.1

end SchedS9

namespace sched_S10

/-- Every rate `Γ_j` with `1 ≤ j ≤ m` is positive. -/
theorem Gam_pos {εs : ℝ} {sig s Gam Lam : ℕ → ℝ} {m : ℕ} (h : sched_S10 εs sig s Gam Lam m)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) : 0 < Gam j := (h.2 j hj hjm).1
/-- Every steer rate `Λ_j Γ_j` with `1 ≤ j ≤ m` is positive. -/
theorem rateX_pos {εs : ℝ} {sig s Gam Lam : ℕ → ℝ} {m : ℕ} (h : sched_S10 εs sig s Gam Lam m)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) : 0 < rateX Gam Lam j :=
  (h.2 j hj hjm).2.1

end sched_S10

namespace sched_S11

/-- The steer weight `ϖ_j` of every stage `j ≥ 2` is positive. -/
theorem steerWeight_pos {P : DesignParams} {εs : ℝ} {Gam Lam varpi : ℕ → ℝ} {m : ℕ}
    (h : sched_S11 P εs Gam Lam varpi m) {j : ℕ} (hj : 2 ≤ j)
    (hjm : j ≤ m) : 0 < steerWeight P.cLam P.sStar varpi j := (h.2.1 j hj hjm).1

end sched_S11

namespace sched_S13

/-- Clock quotients two stages down are small against the steer weight: `sig_p / sig_{j-1} ≤ εs ϖ_j`
for `p + 2 ≤ j`. -/
theorem clockQuot_le_steerWeight {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig varpi : ℕ → ℝ}
    {m : ℕ}
    (h : sched_S13 P εs N1 k sig varpi m) {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) {p : ℕ}
    (hp : p + 2 ≤ j) :
    clockQuot sig p j ≤ εs * steerWeight P.cLam P.sStar varpi j := (h j hj hjm).2 p hp

end sched_S13

namespace sched_S14

/-- `(1 - εs) Σ_{1 ≤ i ≤ l - 2} sig_i s_{i+1} ≤ s_{l-1} sig_{l-2}`. -/
theorem sum_sigma_s {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig s Gam Lam : ℕ → ℝ} {m : ℕ}
    (h : sched_S14 P εs N1 k sig s Gam Lam m) {l : ℕ} (hl : 3 ≤ l) (hlm : l ≤ m) :
    (1 - εs) * (∑ i ∈ Finset.Icc 1 (l - 2), sig i * s (i + 1)) ≤ s (l - 1) * sig (l - 2) :=
  (h.1 l hl hlm).2.2.2.2.1
/-- `sig_{i-1} s_i ≤ εs sig_i s_{i+1}`. -/
theorem sigma_s_step {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig s Gam Lam : ℕ → ℝ} {m : ℕ}
    (h : sched_S14 P εs N1 k sig s Gam Lam m) {i : ℕ} (hi : 2 ≤ i) (him : i + 1 ≤ m) :
    sig (i - 1) * s i ≤ εs * (sig i * s (i + 1)) := h.2.1 i hi him
/-- `(1 - εs) Σ_{1 ≤ i ≤ j} s_{i+1} sig_i² ≤ s_{j+1} sig_j²`. -/
theorem sum_s_sigma_sq {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig s Gam Lam : ℕ → ℝ} {m : ℕ}
    (h : sched_S14 P εs N1 k sig s Gam Lam m) {j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ m) :
    (1 - εs) * (∑ i ∈ Finset.Icc 1 j, s (i + 1) * sig i ^ 2) ≤ s
    (j + 1) * sig j ^ 2 := h.2.2.1 j hj hjm
/-- `A_0 ≤ εs sig_{l-1}² s_l`. -/
theorem A0_le_sigma_sq_s {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig s Gam Lam : ℕ → ℝ} {m : ℕ}
    (h : sched_S14 P εs N1 k sig s Gam Lam m) {l : ℕ} (hl : 2 ≤ l) (hlm : l ≤ m) :
    P.A0 ≤ εs * (sig (l - 1) ^ 2 * s l) := h.2.2.2.1 l hl hlm
/-- `sig_{i+1} s_{i+2}² ≤ εs sig_i s_{i+1}²`. -/
private theorem SigmaK_tail_step {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig s Gam Lam : ℕ → ℝ}
    {m : ℕ} (h : sched_S14 P εs N1 k sig s Gam Lam m) {i : ℕ} (hi : 1 ≤ i) (him : i + 2 ≤ m) :
    sig (i + 1) * s (i + 2) ^ 2 ≤ εs * (sig i * s (i + 1) ^ 2) := h.2.2.2.2.1 i hi him

end sched_S14

namespace sched_S15

/-- Every frequency `N_j` with `1 ≤ j ≤ m` exceeds one. -/
theorem one_lt_N {P : DesignParams} {εs N1 : ℝ} {m : ℕ} (h : sched_S15 P εs N1 m) {j : ℕ}
    (hj : 1 ≤ j) (hjm : j ≤ m) : 1 < N P N1 j := (h j hj hjm).1
/-- `εs log N_j ≥ 1`. -/
theorem one_le_eps_log {P : DesignParams} {εs N1 : ℝ} {m : ℕ} (h : sched_S15 P εs N1 m) {j : ℕ}
    (hj : 1 ≤ j) (hjm : j ≤ m) : 1 ≤ εs * Real.log (N P N1 j) := (h j hj hjm).2.1

end sched_S15

namespace ScheduleFacts

/-- The first family of schedule facts at stage `m`, from `ScheduleFacts` and the clock law up to
`m - 1`. -/
theorem S1 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    (h : ScheduleFacts W P εs N1 k sig) {m : ℕ} (hc : SchedClockLaw W P N1 sig (m - 1)) :
    SchedS1 εs sig m :=
  (h m hc).1

/-- The tilt family `SchedS3` at stage `m`, for the tilts `tiltAlong` and amplitudes `tiltAmpAlong`
of the schedule. -/
theorem S3 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    (h : ScheduleFacts W P εs N1 k sig) {m : ℕ} (hc : SchedClockLaw W P N1 sig (m - 1)) :
    SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m :=
  (h m hc).2.2.1

/-- The tilt tail family `SchedS4` at stage `m`. -/
theorem S4 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    (h : ScheduleFacts W P εs N1 k sig) {m : ℕ} (hc : SchedClockLaw W P N1 sig (m - 1)) :
    SchedS4 εs (tiltAlong P N1 k sig) m :=
  (h m hc).2.2.2.1

/-- The log gain family `SchedS5` at stage `m`. -/
theorem S5 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    (h : ScheduleFacts W P εs N1 k sig) {m : ℕ} (hc : SchedClockLaw W P N1 sig (m - 1)) :
    SchedS5 W P εs N1 k m :=
  (h m hc).2.2.2.2.1

/-- The family `SchedS6` at stage `m`. -/
private theorem S6 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    (h : ScheduleFacts W P εs N1 k sig) {m : ℕ} (hc : SchedClockLaw W P N1 sig (m - 1)) :
    SchedS6 P εs N1 k sig m :=
  (h m hc).2.2.2.2.2.1

/-- The datum family `SchedS7` at stage `m`. -/
theorem S7 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    (h : ScheduleFacts W P εs N1 k sig) {m : ℕ} (hc : SchedClockLaw W P N1 sig (m - 1)) :
    SchedS7 W P εs N1 sig (rateAlong P N1 k sig) m :=
  (h m hc).2.2.2.2.2.2.1

/-- The gauge family `SchedS8` at stage `m`, for the tilts, rates and steer rates of the
schedule. -/
theorem S8 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    (h : ScheduleFacts W P εs N1 k sig) {m : ℕ} (hc : SchedClockLaw W P N1 sig (m - 1)) :
    SchedS8 W P εs N1 sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig)
    (steerRateAlong P N1 k) m :=
  (h m hc).2.2.2.2.2.2.2.1

/-- The rate family `SchedS9` at stage `m`. -/
theorem S9 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    (h : ScheduleFacts W P εs N1 k sig) {m : ℕ} (hc : SchedClockLaw W P N1 sig (m - 1)) :
    SchedS9 P εs N1 k sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig) (steerRateAlong P N1 k)
      (tiltAmpAlong P N1 k sig) m :=
  (h m hc).2.2.2.2.2.2.2.2.1

/-- The positivity family `sched_S10` at stage `m`. -/
theorem S10 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    (h : ScheduleFacts W P εs N1 k sig) {m : ℕ} (hc : SchedClockLaw W P N1 sig (m - 1)) :
    sched_S10 εs sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig) (steerRateAlong P N1 k) m :=
  (h m hc).2.2.2.2.2.2.2.2.2.1

/-- The family `sched_S14` of tilt-weighted sums at stage `m`. -/
theorem S14 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    (h : ScheduleFacts W P εs N1 k sig) {m : ℕ} (hc : SchedClockLaw W P N1 sig (m - 1)) :
    sched_S14 P εs N1 k sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig)
    (steerRateAlong P N1 k) m :=
  (h m hc).2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The frequency family `sched_S15` at stage `m`. -/
theorem S15 {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {sig : ℕ → ℝ}
    (h : ScheduleFacts W P εs N1 k sig) {m : ℕ} (hc : SchedClockLaw W P N1 sig (m - 1)) :
    sched_S15 P εs N1 m :=
  (h m hc).2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- A sequence that at least halves at each step from index one has
`Σ_{1 ≤ i < j} a_i + a_{j-1} ≤ 2 a_1`. -/
private theorem sum_Ico_add_last_le_two_mul (a : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ i : ℕ, 1 ≤ i → i + 2 ≤ n → a (i + 1) ≤ (1 / 2) * a i) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → (∑ i ∈ Finset.Ico 1 j, a i) + a (j - 1) ≤ 2 * a 1 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    have : (∑ i ∈ Finset.Ico 1 2, a i) = a 1 := by norm_num
    rw [this]
    norm_num
    linarith
  | succ j hj ih =>
    intro hjn
    have ih' := ih (by omega)
    have hs := hstep (j - 1) (by omega) (by omega)
    have e1 : j - 1 + 1 = j := by omega
    rw [e1] at hs
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j)]
    have e2 : j + 1 - 1 = j := by omega
    rw [e2]
    linarith

/-- Accumulated stirring of the steers: `Σ_{1 ≤ i < j} sig_i s_{i+1}² ≤ εs` for every `j ≤ m`. It
feeds the ceiling on the stirring rate. -/
theorem sum_sigma_s2_le_eps {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} (h : ScheduleFacts W P εs N1 k sig) {m : ℕ}
    (hc : SchedClockLaw W P N1 sig (m - 1)) (hεs : 0 < εs) (hεs' : εs ≤ 1 / 2) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m →
      (∑ i ∈ Finset.Ico 1 j, sig i * tiltAlong P N1 k sig (i + 1) ^ 2) ≤ εs := by
  intro j hj hjm
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have : j = 1 := by omega
    subst this
    simp [hεs.le]
  set s : ℕ → ℝ := tiltAlong P N1 k sig with hs
  set a : ℕ → ℝ := fun i ↦ sig i * s (i + 1) ^ 2 with ha
  have hS1 := h.S1 hc
  have hS14 := h.S14 hc
  have hpos : ∀ i : ℕ, i + 1 ≤ m → 0 ≤ a i := by
    intro i him
    have h1 : 1 ≤ sig i := hS1.one_le him
    have : 0 ≤ s (i + 1) ^ 2 := sq_nonneg _
    change 0 ≤ sig i * s (i + 1) ^ 2
    positivity
  have hstep : ∀ i : ℕ, 1 ≤ i → i + 2 ≤ m → a (i + 1) ≤ (1 / 2) * a i := by
    intro i hi him
    have ht : sig (i + 1) * s (i + 2) ^ 2 ≤ εs * (sig i * s (i + 1) ^ 2) :=
      hS14.SigmaK_tail_step hi him
    have h0 : 0 ≤ sig i * s (i + 1) ^ 2 := hpos i (by omega)
    change sig (i + 1) * s (i + 1 + 1) ^ 2 ≤ (1 / 2) * (sig i * s (i + 1) ^ 2)
    have e : i + 1 + 1 = i + 2 := by omega
    rw [e]
    calc sig (i + 1) * s (i + 2) ^ 2 ≤ εs * (sig i * s (i + 1) ^ 2) := ht
      _ ≤ (1 / 2) * (sig i * s (i + 1) ^ 2) := mul_le_mul_of_nonneg_right hεs' h0
  have hsum : (∑ i ∈ Finset.Ico 1 j, a i) ≤ 2 * a 1 := by
    have h2 := sum_Ico_add_last_le_two_mul a m hstep j hj2 hjm
    have h3 : 0 ≤ a (j - 1) := hpos (j - 1) (by omega)
    linarith
  have hσ1 : 0 < sig 1 := hc.pos le_rfl (by omega)
  have hid : s 2 * sig 1 = logGain P N1 k 2 * sig 0 := (h.S9 hc).s_sigma_eq le_rfl (by omega)
  have hL4 : logGain P N1 k 2 ^ 4 * sig (2 - 2) ^ 2 ≤ εs * sig (2 - 1) :=
    (h.S6 hc).L4_sigma_sq_le le_rfl (by omega)
  have hL : 1 ≤ εs * logGain P N1 k 2 := (h.S5 hc).one_le_eps_L (by omega) (by omega)
  have hLpos : 0 < logGain P N1 k 2 := (h.S5 hc).L_pos (by omega) (by omega)
  simp only [show (2 : ℕ) - 2 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl] at hL4
  have hL2 : 2 ≤ logGain P N1 k 2 := by nlinarith
  have hLsq : 4 ≤ logGain P N1 k 2 ^ 2 := by nlinarith
  have hfirst : 4 * (a 1 * sig 1) ≤ εs * sig 1 := by
    have e : a 1 * sig 1 = (s 2 * sig 1) ^ 2 := by linarith
    rw [e, hid]
    have hσ0 : 0 ≤ sig 0 ^ 2 := sq_nonneg _
    calc 4 * (logGain P N1 k 2 * sig 0) ^ 2 = 4 * logGain P N1 k 2 ^ 2 * sig 0 ^ 2 := by ring
      _ ≤ logGain P N1 k 2 ^ 2 * logGain P N1 k 2 ^ 2 * sig 0 ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ hσ0
          exact mul_le_mul_of_nonneg_right hLsq (sq_nonneg _)
      _ = logGain P N1 k 2 ^ 4 * sig 0 ^ 2 := by ring
      _ ≤ εs * sig 1 := hL4
  have ha1 : 4 * a 1 ≤ εs := by nlinarith
  have hfin : (∑ i ∈ Finset.Ico 1 j, a i) ≤ εs := by linarith [hsum, ha1, hpos 1 (by omega)]
  simpa [ha, hs] using hfin

/-- Step of `tail_sum_le_four_eps`: the weighted tail of inverse scales
`sig_{i-1} Σ_{i+2 ≤ n ≤ m'} 1 / sig_{n-2}` is at most `(εs - εs ^ (m' - i)) / (1 - εs)`, proved by
induction on `m'`. -/
private theorem clockQuot_tail_aux {εs : ℝ} {sig : ℕ → ℝ} {m : ℕ} (h1 : SchedS1 εs sig m)
    (hε1 : εs ≤ 1) {i : ℕ} (hi : 1 ≤ i) :
    ∀ m' : ℕ, i + 1 ≤ m' → m' ≤ m →
      (1 - εs) * (sig (i - 1) * ∑ n ∈ Finset.Icc (i + 2) m', (sig (n - 2))⁻¹) ≤
        εs - εs ^ (m' - i) := by
  intro m' hm'
  induction m', hm' using Nat.le_induction with
  | base =>
    intro _
    have e : Finset.Icc (i + 2) (i + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [e, Finset.sum_empty, mul_zero, mul_zero]
    have : i + 1 - i = 1 := by omega
    simp [this]
  | succ m' hm' ih =>
    intro hm
    have ih' := ih (by omega)
    rw [Finset.sum_Icc_succ_top (by omega : i + 2 ≤ m' + 1), mul_add, mul_add]
    have hq : clockQuot sig (i - 1) m' ≤ εs ^ (m' - 1 - (i - 1)) :=
      h1.clockQuot_le (by omega) (by omega)
    have e1 : m' - 1 - (i - 1) = m' - i := by omega
    rw [e1] at hq
    have e2 : m' + 1 - 2 = m' - 1 := by omega
    rw [e2]
    have hq' : sig (i - 1) * (sig (m' - 1))⁻¹ ≤ εs ^ (m' - i) := by
      have : clockQuot sig (i - 1) m' = sig (i - 1) * (sig (m' - 1))⁻¹ := by rfl
      rw [← this]; exact hq
    have e3 : m' + 1 - i = (m' - i) + 1 := by omega
    rw [e3, pow_succ]
    have h1ε : 0 ≤ 1 - εs := by linarith
    have hstep : (1 - εs) * (sig (i - 1) * (sig (m' - 1))⁻¹) ≤ (1 - εs) * εs ^ (m' - i) :=
      mul_le_mul_of_nonneg_left hq' h1ε
    nlinarith [hstep, ih']

/-- Tilt carried past stage `i`:
`s_i / L_{i+1} + s_{i+1} + (s_i + s_{i+1}) sig_{i-1} Σ_{i+2 ≤ n ≤ m} 1 / sig_{n-2}` is at most
`4 εs`. -/
theorem tail_sum_le_four_eps {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} (h : ScheduleFacts W P εs N1 k sig) {m : ℕ}
    (hc : SchedClockLaw W P N1 sig (m - 1)) (hP : P.Admissible) (hεs : 0 < εs)
    (hεs4 : εs ≤ 1 / 4) {i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) :
    tiltAlong P N1 k sig i / logGain P N1 k (i + 1) + tiltAlong P N1 k sig (i + 1) +
        (tiltAlong P N1 k sig i + tiltAlong P N1 k sig (i + 1)) * sig (i - 1) *
          ∑ n ∈ Finset.Icc (i + 2) m, (sig (n - 2))⁻¹ ≤ 4 * εs := by
  set s : ℕ → ℝ := tiltAlong P N1 k sig
  have hS1 := h.S1 hc
  have hS3 := h.S3 hc
  have hS5 := h.S5 hc
  have hL : 1 ≤ εs * logGain P N1 k (i + 1) := hS5.one_le_eps_L (by omega) him
  have hLpos : 0 < logGain P N1 k (i + 1) := hS5.L_pos (by omega) him
  have hs1 : s (i + 1) ≤ εs := hS3.s_le (by omega) him
  have hs1pos : 0 < s (i + 1) := hS3.s_pos (by omega) him
  have hsi : 0 ≤ s i ∧ s i ≤ 1 := by
    rcases Nat.lt_or_ge i 2 with h1 | h2
    · have ei : i = 1 := by omega
      subst ei
      have e : s 1 = P.sStar := by rfl
      rw [e]
      exact ⟨hP.sStar_pos.le, hP.sStar_lt_one.le⟩
    · have hle : s i ≤ εs := hS3.s_le h2 (by omega)
      have hp : 0 < s i := hS3.s_pos h2 (by omega)
      exact ⟨hp.le, by linarith⟩
  obtain ⟨_, hsi1⟩ := hsi
  have hT1 : s i / logGain P N1 k (i + 1) ≤ εs := by
    rw [div_le_iff₀ hLpos]
    nlinarith
  have hF := clockQuot_tail_aux hS1 (by linarith) hi m him le_rfl
  have hF0 : 0 ≤ sig (i - 1) * ∑ n ∈ Finset.Icc (i + 2) m, (sig (n - 2))⁻¹ := by
    apply mul_nonneg
    · exact (lt_of_lt_of_le zero_lt_one (hS1.one_le (by omega))).le
    · apply Finset.sum_nonneg
      intro n hn
      rw [Finset.mem_Icc] at hn
      exact (inv_pos.mpr (hc.pos (by omega) (by omega))).le
  have hpow : 0 ≤ εs ^ (m - i) := pow_nonneg hεs.le _
  have hF1 : sig (i - 1) * ∑ n ∈ Finset.Icc (i + 2) m, (sig (n - 2))⁻¹ ≤ 4 / 3 * εs := by nlinarith
  have hT3 : (s i + s (i + 1)) * sig (i - 1) * ∑ n ∈ Finset.Icc (i + 2) m, (sig (n - 2))⁻¹ ≤
      5 / 3 * εs := by nlinarith
  linarith

/-- The older gradient against the unit of stage `q`:
`(1 - εs) (1 - εs²) L_q c_Σ Σ_{1 ≤ i < q - 1} C_Σ N_i^β ≤ εs C_Σ sig_{q-1} Γ_q`. -/
private theorem oldAmp_tail_le {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} (h : ScheduleFacts W P εs N1 k sig) {m : ℕ}
    (hc : SchedClockLaw W P N1 sig (m - 1)) (hCSig : 0 ≤ W.CSig) (hεs : 0 < εs) (hε1 : εs ≤ 1)
    {q : ℕ} (hq : 2 ≤ q) (hqm : q ≤ m) :
    (1 - εs) * (1 - εs ^ 2) * logGain P N1 k q *
        (W.cSig * ∑ i ∈ Finset.Ico 1 (q - 1), W.CSig * N P N1 i ^ beta) ≤
      εs * (W.CSig * unitU sig (rateAlong P N1 k sig) q) := by
  have hS1 := h.S1 hc
  have hS9 := h.S9 hc
  have hS10 := h.S10 hc
  have h1ε : 0 ≤ 1 - εs := by linarith
  have h1ε2 : 0 ≤ 1 - εs ^ 2 := by nlinarith
  have hLpos : 0 < logGain P N1 k q := (h.S5 hc).L_pos (by omega) hqm
  have hstep1 : W.cSig * (∑ i ∈ Finset.Ico 1 (q - 1), W.CSig * N P N1 i ^ beta) ≤
      W.CSig * ∑ p ∈ Finset.range (q - 2 + 1), sig p ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have e : q - 2 + 1 = q - 1 := by omega
    rw [e, Finset.range_eq_Ico]
    have hsub : Finset.Ico 1 (q - 1) ⊆ Finset.Ico 0 (q - 1) :=
      Finset.Ico_subset_Ico_left (Nat.zero_le 1)
    calc ∑ i ∈ Finset.Ico 1 (q - 1), W.cSig * (W.CSig * N P N1 i ^ beta)
        ≤ ∑ i ∈ Finset.Ico 1 (q - 1), W.CSig * sig i ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_Ico] at hi
          have hlo : W.cSig * N P N1 i ^ beta ≤ sig i ^ 2 := hc.lo hi.1 (by omega)
          calc W.cSig * (W.CSig * N P N1 i ^ beta) = W.CSig * (W.cSig * N P N1 i ^ beta) := by ring
            _ ≤ W.CSig * sig i ^ 2 := mul_le_mul_of_nonneg_left hlo hCSig
      _ ≤ ∑ i ∈ Finset.Ico 0 (q - 1), W.CSig * sig i ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i _ _
          exact mul_nonneg hCSig (sq_nonneg _)
  have hstep2 : (1 - εs ^ 2) * (∑ p ∈ Finset.range (q - 2 + 1), sig p ^ 2) ≤ sig (q - 2) ^ 2 :=
    hS1.sum_sigma_sq (by omega)
  have hstep3 : sig (q - 1 - 1) ≤ εs * sig (q - 1) := hS1.ratio (by omega) (by omega)
  have e31 : q - 1 - 1 = q - 2 := by omega
  rw [e31] at hstep3
  have hstep4 : (1 - εs) * (logGain P N1 k q * sig (q - 2)) ≤ rateAlong P N1 k sig q :=
    hS9.Gam_ge hq hqm
  have hGpos : 0 < rateAlong P N1 k sig q := hS10.Gam_pos (by omega) hqm
  have hσq2 : 0 ≤ sig (q - 2) := (lt_of_lt_of_le zero_lt_one (hS1.one_le (by omega))).le
  change (1 - εs) * (1 - εs ^ 2) * logGain P N1 k q *
        (W.cSig * ∑ i ∈ Finset.Ico 1 (q - 1), W.CSig * N P N1 i ^ beta) ≤
      εs * (W.CSig * (sig (q - 1) * rateAlong P N1 k sig q))
  calc (1 - εs) * (1 - εs ^ 2) * logGain P N1 k q *
        (W.cSig * ∑ i ∈ Finset.Ico 1 (q - 1), W.CSig * N P N1 i ^ beta)
      ≤ (1 - εs) * (1 - εs ^ 2) * logGain P N1 k q *
          (W.CSig * ∑ p ∈ Finset.range (q - 2 + 1), sig p ^ 2) := by
        apply mul_le_mul_of_nonneg_left hstep1
        exact mul_nonneg (mul_nonneg h1ε h1ε2) hLpos.le
    _ = W.CSig * ((1 - εs) * logGain P N1 k q *
          ((1 - εs ^ 2) * ∑ p ∈ Finset.range (q - 2 + 1), sig p ^ 2)) := by ring
    _ ≤ W.CSig * ((1 - εs) * logGain P N1 k q * sig (q - 2) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hCSig
        exact mul_le_mul_of_nonneg_left hstep2 (mul_nonneg h1ε hLpos.le)
    _ = W.CSig * (sig (q - 2) * ((1 - εs) * (logGain P N1 k q * sig (q - 2)))) := by ring
    _ ≤ W.CSig * (sig (q - 2) * rateAlong P N1 k sig q) := by
        apply mul_le_mul_of_nonneg_left _ hCSig
        exact mul_le_mul_of_nonneg_left hstep4 hσq2
    _ ≤ W.CSig * (εs * sig (q - 1) * rateAlong P N1 k sig q) := by
        apply mul_le_mul_of_nonneg_left _ hCSig
        exact mul_le_mul_of_nonneg_right hstep3 hGpos.le
    _ = εs * (W.CSig * (sig (q - 1) * rateAlong P N1 k sig q)) := by ring

/-- The gradient of all layers older than `q - 1` is at most `2 εs²` times the unit
`C_Σ sig_{q-1} Γ_q` of stage `q`. -/
theorem oldAmp_tail_le_two_eps_sq {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} (h : ScheduleFacts W P εs N1 k sig) {m : ℕ}
    (hc : SchedClockLaw W P N1 sig (m - 1)) (hεs4 : εs ≤ 1 / 4)
    {q : ℕ} (hq : 2 ≤ q) (hqm : q ≤ m) :
    W.cSig * (∑ i ∈ Finset.Ico 1 (q - 1), W.CSig * N P N1 i ^ beta) ≤
      2 * εs ^ 2 * (W.CSig * unitU sig (rateAlong P N1 k sig) q) := by
  have hL : 1 ≤ εs * logGain P N1 k q := (h.S5 hc).one_le_eps_L (by omega) hqm
  -- `εs > 0`, since `εs L_q ≥ 1` and `L_q > 0`.
  have hεs : 0 < εs :=
    pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hL) ((h.S5 hc).L_pos (by omega) hqm).le
  -- `C_Σ ≥ 0`, since the clock law at stage 1 gives `0 ≤ sig_1² ≤ C_Σ N_1^β` with `N_1 > 0`.
  have hCSig : 0 ≤ W.CSig :=
    nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (hc.2 1 le_rfl (by omega)).2.2)
      (Real.rpow_pos_of_pos ((h.S8 hc).N_pos (by omega)) _)
  have hmain := oldAmp_tail_le h hc hCSig hεs (by linarith) hq hqm
  have hU : 0 ≤ W.CSig * unitU sig (rateAlong P N1 k sig) q := by
    apply mul_nonneg hCSig
    change 0 ≤ sig (q - 1) * rateAlong P N1 k sig q
    have hσ : 0 ≤ sig (q - 1) := (lt_of_lt_of_le zero_lt_one ((h.S1 hc).one_le (by omega))).le
    exact mul_nonneg hσ ((h.S10 hc).Gam_pos (by omega) hqm).le
  have hA : 0 ≤ W.cSig * (∑ i ∈ Finset.Ico 1 (q - 1), W.CSig * N P N1 i ^ beta) := by
    apply mul_nonneg (Real.exp_pos _).le
    apply Finset.sum_nonneg
    intro i hi
    rw [Finset.mem_Ico] at hi
    apply mul_nonneg hCSig
    exact Real.rpow_nonneg ((h.S8 hc).N_pos (by omega)).le _
  set A := W.cSig * (∑ i ∈ Finset.Ico 1 (q - 1), W.CSig * N P N1 i ^ beta)
  set U := W.CSig * unitU sig (rateAlong P N1 k sig) q
  have hcoef : (45 / 64 : ℝ) ≤ (1 - εs) * (1 - εs ^ 2) := by
    have h1 : (3 / 4 : ℝ) ≤ 1 - εs := by linarith
    have hsq : εs ^ 2 ≤ 1 / 16 := by nlinarith
    have h2 : (15 / 16 : ℝ) ≤ 1 - εs ^ 2 := by linarith
    calc (45 / 64 : ℝ) = (3 / 4) * (15 / 16) := by norm_num
      _ ≤ (1 - εs) * (1 - εs ^ 2) := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have h2 : (1 - εs) * (1 - εs ^ 2) * A ≤ εs ^ 2 * U := by
    have h3 : (1 - εs) * (1 - εs ^ 2) * A * 1 ≤
        (1 - εs) * (1 - εs ^ 2) * A * (εs * logGain P N1 k q) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    nlinarith [hmain, h3]
  nlinarith [h2, hcoef, hA, hU]

/-- The three small quantities of the steer of stage `j ≥ 2`: `sig_{j-1} s_j² ≤ εs`,
`L_j² Γ_j s_j ≤ εs` and `ϖ_j sig_{j-1} s_j ≤ εs`. -/
theorem steer_leg_small {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} (h : ScheduleFacts W P εs N1 k sig) {m : ℕ}
    (hc : SchedClockLaw W P N1 sig (m - 1)) (hεs : 0 < εs) (hε : εs ≤ 1 / 2)
    {j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m) :
    sig (j - 1) * tiltAlong P N1 k sig j ^ 2 ≤ εs ∧
    logGain P N1 k j ^ 2 * rateAlong P N1 k sig j * tiltAlong P N1 k sig j ≤ εs ∧
    tiltAmpAlong P N1 k sig j * sig (j - 1) * tiltAlong P N1 k sig j ≤ εs := by
  set s : ℕ → ℝ := tiltAlong P N1 k sig
  set G : ℕ → ℝ := rateAlong P N1 k sig
  set L : ℝ := logGain P N1 k j
  have hS9 := h.S9 hc
  have hid : s j * sig (j - 1) = L * sig (j - 2) := hS9.s_sigma_eq hj hjm
  have hGle : G j ≤ L * sig (j - 2) := hS9.Gam_le_L_sigma hj hjm
  have hL4 : L ^ 4 * sig (j - 2) ^ 2 ≤ εs * sig (j - 1) := (h.S6 hc).L4_sigma_sq_le hj hjm
  have hL1 : 1 ≤ εs * L := (h.S5 hc).one_le_eps_L (by omega) hjm
  have hLpos : 0 < L := (h.S5 hc).L_pos (by omega) hjm
  have hσ1 : 0 < sig (j - 1) := hc.pos (by omega) (by omega)
  have hσ2 : 1 ≤ sig (j - 2) := (h.S1 hc).one_le (by omega)
  have hvarpi : tiltAmpAlong P N1 k sig j = L * s j := (h.S3 hc).varpi_eq hj hjm
  have hL2 : 2 ≤ L := by nlinarith
  have ha : sig (j - 1) * s j ^ 2 ≤ εs := by
    have e : sig (j - 1) * s j ^ 2 * sig (j - 1) = (L * sig (j - 2)) ^ 2 := by grind
    have h1 : (L * sig (j - 2)) ^ 2 ≤ L ^ 4 * sig (j - 2) ^ 2 := by
      have : (L * sig (j - 2)) ^ 2 = L ^ 2 * sig (j - 2) ^ 2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : sig (j - 1) * s j ^ 2 * sig (j - 1) ≤ εs * sig (j - 1) := by linarith
    exact le_of_mul_le_mul_right h2 hσ1
  have hb : L ^ 2 * G j * s j ≤ εs := by
    have h1 : L ^ 2 * G j * s j * sig (j - 1) = L ^ 3 * sig (j - 2) * G j := by grind
    have h2 : L ^ 3 * sig (j - 2) * G j ≤ L ^ 3 * sig (j - 2) * (L * sig (j - 2)) := by
      apply mul_le_mul_of_nonneg_left hGle
      have : 0 ≤ L ^ 3 := by positivity
      exact mul_nonneg this (by linarith)
    have h3 : L ^ 3 * sig (j - 2) * (L * sig (j - 2)) = L ^ 4 * sig (j - 2) ^ 2 := by ring
    have h4 : L ^ 2 * G j * s j * sig (j - 1) ≤ εs * sig (j - 1) := by linarith
    exact le_of_mul_le_mul_right h4 hσ1
  have hc' : tiltAmpAlong P N1 k sig j * sig (j - 1) * s j ≤ εs := by
    rw [hvarpi]
    have h1 : L * s j * sig (j - 1) * s j * sig (j - 1) = L ^ 3 * sig (j - 2) ^ 2 := by grind
    have h2 : L ^ 3 * sig (j - 2) ^ 2 ≤ L ^ 4 * sig (j - 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : L * s j * sig (j - 1) * s j * sig (j - 1) ≤ εs * sig (j - 1) := by linarith
    exact le_of_mul_le_mul_right h4 hσ1
  exact ⟨ha, hb, hc'⟩

end ScheduleFacts

end AffineCore
