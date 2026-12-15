module

public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Grid
public import FloatLib.Floats.Formats.Flocq.Theory.Analysis.Neighbors
import Mathlib.Tactic.Linarith

/-!
# Relative separation in a binary format

## Motivation

How much relative perturbation can a strict comparison of two finite endpoints absorb?

## The idea

In the bin below `2^k`, the successor step is at least `2^(k − precision)`, even when the
subnormal grid is coarser. This is strictly larger than the lower endpoint times `2^(-precision)`.

## Main results

* `mul_one_add_roundoff_lt_of_lt`: strict separation for nonnegative lower endpoints (all).
* `add_bin_step_le_of_lt`: a bin-specific absolute separation (all).
* `mul_le_round_of_slack`: a relative margin between two rounded prices (all).

## Relations

Uses `succ_le_of_lt` on the grid of `Model.fexpOf`; used in the two rounded strain divisors.

## What stays open

The enclosing endpoints must come from the same comparison; a real-valued strict inequality
at a rounded parameter does not supply them.
-/

public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

/-- A nonnegative finite endpoint increased by one unit roundoff relative to itself is still
strictly below any larger finite endpoint. The gap is taken above the smaller endpoint. -/
theorem mul_one_add_roundoff_lt_of_lt {fmt : FloatFormat} {lo hi : Model fmt}
    (hlo : isFinite lo = true) (hhi : isFinite hi = true) (hn : 0 ≤ toReal lo)
    (hlt : toReal lo < toReal hi) :
    toReal lo * (1 + Flocq.bpow binaryRadix (-(fmt.fracWidth + 1 : ℤ))) < toReal hi := by
  rcases hn.eq_or_lt with hzero | hpos
  · simpa [← hzero] using hlt
  have hsucc := succ_le_of_lt (toReal_genericFormat_of_isFinite lo hlo)
    (toReal_genericFormat_of_isFinite hi hhi) hlt
  rw [succ_eq_of_nonneg hn, ulp.of_ne_zero _ _ _ hpos.ne'] at hsucc
  have hmag := abs_lt_bpow_magnitude binaryRadix (toReal lo)
  rw [abs_of_nonneg hn] at hmag
  rw [mul_add, mul_one]
  refine lt_of_lt_of_le ?_ hsucc
  apply (add_lt_add_iff_left _).2
  refine (mul_lt_mul_of_pos_right hmag (Flocq.bpow.pos _ _)).trans_le ?_
  rw [← Flocq.bpow.add_exp, bpow_le_bpow_iff]
  exact le_max_left _ _

/-- An explicit power-of-two floor on the smaller endpoint gives an absolute spacing bound. -/
theorem add_bin_step_le_of_lt {fmt : FloatFormat} {lo hi : Model fmt} (bin : ℤ)
    (hlo : Model.isFinite lo = true) (hhi : Model.isFinite hi = true)
    (hbin : bpow binaryRadix bin ≤ Model.toReal lo) (hlt : Model.toReal lo < Model.toReal hi) :
    Model.toReal lo + bpow binaryRadix (bin + 1 - (fmt.fracWidth + 1 : ℤ)) ≤ Model.toReal hi := by
  have hp := (bpow.pos binaryRadix bin).trans_le hbin
  have hsucc := succ_le_of_lt (Model.toReal_genericFormat_of_isFinite lo hlo)
    (Model.toReal_genericFormat_of_isFinite hi hhi) hlt
  rw [succ_eq_of_nonneg hp.le, ulp.of_ne_zero _ _ _ hp.ne'] at hsucc
  have hmag := abs_lt_bpow_magnitude binaryRadix (Model.toReal lo)
  rw [abs_of_pos hp] at hmag
  have hexp := (bpow_lt_bpow_iff _ _ _).mp (hbin.trans_lt hmag)
  refine le_trans ?_ hsucc
  apply add_le_add_right
  rw [bpow_le_bpow_iff]
  exact le_trans (by omega) (le_max_left (magnitude binaryRadix (Model.toReal lo) - _) _)

/-- If the test price is rounded below a second, sufficiently inflated price, the latter
absorbs the specified relative slack even for subnormal inputs. -/
theorem mul_le_round_of_slack {fmt : FloatFormat} {v : Model fmt} {small large delta : ℝ}
    (hv : isFinite v = true) (hn : 0 ≤ toReal v) (hd : 0 ≤ delta) (hunit : delta ≤ 1)
    (hcmp : toReal v < roundAt fmt small) (hlarge : (1 + 3 * delta) * small ≤ large) :
    (1 + delta) * toReal v ≤ roundAt fmt large := by
  let : MonotoneExp (fexpOf fmt) := monotoneExp_flt _ _
  have hx : toReal v < small := by
    by_contra! h
    exact hcmp.not_ge ((roundAt_mono fmt h).trans_eq (roundAt_toReal_eq v hv))
  have hsmall := hn.trans_lt hx
  have hle : small ≤ large := by nlinarith only [hlarge, mul_nonneg hd hsmall.le]
  let final := roundAt fmt large
  have hgt : toReal v < final := hcmp.trans_le (roundAt_mono fmt hle)
  rcases hn.eq_or_lt with he | hp
  · simpa [← he] using hgt.le
  have hf := hp.trans hgt
  have hfmt : GenericRepresentable binaryRadix (fexpOf fmt) final :=
    genericRepresentable_round nearestEven large
  have hgap := succ_le_of_lt (toReal_genericFormat_of_isFinite v hv) hfmt hgt
  have hnext : large < succ (β := binaryRadix) (fexp := fexpOf fmt) final := by
    by_contra! h
    have hfix : roundAt fmt (succ (β := binaryRadix) (fexp := fexpOf fmt) final) = _ :=
      round_preserves_generic nearestEven _ (genericRepresentable_succ hfmt)
    exact (lt_succ (β := binaryRadix) (fexp := fexpOf fmt) hf.ne').not_ge
      (hfix.symm.trans_le (roundAt_mono fmt h))
  by_contra! hfail
  have hbin : magnitude binaryRadix final ≤ magnitude binaryRadix (toReal v) + 1 := by
    apply magnitude_le_of_abs_lt_bpow _ _ _ hf.ne'
    rw [abs_of_pos hf, bpow.add_exp, bpow_binaryRadix (1 : ℤ)]
    have hvbin := abs_lt_bpow_magnitude binaryRadix (toReal v)
    rw [abs_of_pos hp] at hvbin
    norm_num only [zpow_one]
    nlinarith only [hfail, hvbin, mul_nonneg (sub_nonneg.mpr hunit) hp.le]
  have hstep : ulp binaryRadix (fexpOf fmt) final ≤
      ulp binaryRadix (fexpOf fmt) (toReal v) * 2 := by
    rw [ulp.of_ne_zero _ _ _ hf.ne', ulp.of_ne_zero _ _ _ hp.ne']
    have htwo : (2 : ℝ) = bpow binaryRadix 1 := by norm_num [bpow_binaryRadix]
    rw [htwo, ← bpow.add_exp, bpow_le_bpow_iff]
    unfold cexp fexpOf fltExp
    omega
  rw [succ_eq_of_nonneg hp.le] at hgap
  rw [succ_eq_of_nonneg hf.le] at hnext
  nlinarith only [hfail, hgap, hnext, hstep, hlarge, hx, mul_nonneg hd (sub_nonneg.mpr hx.le)]

end FloatLib.Floats.Formats.BinaryInterchange.Model
