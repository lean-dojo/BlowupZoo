/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Blocks
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center
public import NavierStokes.Nonuniqueness.Ball.CaptureCenter
public import NavierStokes.Nonuniqueness.Ball.CaptureTableBounds

/-!
# The scaled even pairing matrix within a bilinear bound of its centre

## Motivation

The certificate of (4.74) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is computed on a
rational centre. How far, as a bilinear form, is the pairing matrix of the November `Q` from that
centre?

## The idea

Every pairing is `ρ_a ρ_b E_ab / 2³⁵` up to an error that is a sum of four products of numbers of
the two modes. The centre rounds the scaled entry to `2⁻⁴¹` (the block checks). Level 8's
`bilinearBound_shifted_sub_center` adds the four envelopes, with its three weighted norms of the
modes, and the uniform rounding term. There is no mass shift: `δ = 0`.

## Main results

All for one example, the even sector and the November `Q`.

* `evenPairing`, `abs_evenPairing_sub_le`: the pairing and its certified entry as products of
  frame scales.
* `evenCenter`, `evenCenter_entry`, `evenCenter_gamma`: the centre and its entries.
* `evenCenter_bound`: the bilinear bound `12796951/500000000000`.

## Relations

`even_mem` and its twin through `Sector.Certificate.mem` (`ExactCert/Ball/EvenTiles.lean`),
`Sector.value_eq_rho`, `Sector.Valid.error_eq_rho` (`Exact/Ball/Pairing/Sector.lean`),
`evenCenterBlock_all` (`Blocks.lean`), and from level 8, which proves them for the modes alone:
`evenCapRho_rel`, `evenCapMTab_slot`, `evenCapModeOk_spec`, `evenCapX0`, `evenCapX1`, `evenCapX2`,
`bilinearBound_shifted_sub_center`, `abs_center_entry_le'`. Level 8's twin for its March matrix is
`evenCapCenter_bound`. `K6.lean` uses `evenCenter_bound`.

## What stays open

Nothing here. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics PDE.Analysis.Matrix PDE.Fluid.Stokes.Ball Finset Real
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing MeasureTheory
open scoped RealInnerProductSpace

/-- The pairing `∫_{B(0,32)} ⟪ψ_a, Q ψ_b⟫` of two even modes for the November `Q`: the entry of
the matrix `A` of (6.6) without the signs of the raw modes. -/
def evenPairing (a b : Fin 1257) : ℝ :=
  ∫ z in Metric.ball (0 : ℝ^3) 32, ⟪evenModes.basis a z, Q z (evenModes.basis b z)⟫

/-- The largest stored weight sum of the even sector is at most `2 ^ 65`. -/
theorem evenWeight_le : evenWeight ≤ 2 ^ 65 := by decide

/-- **The certified pairings as products of frame scales**, with the weight bound `2 ^ 65`:
the hypothesis of `bilinearBound_shifted_sub_center` for the November `Q`. -/
theorem abs_evenPairing_sub_le (a b : Fin 1257) :
    |evenPairing a b - evenRho a * evenRho b * ((evenModes.entry evenTileLit a b : ℝ) / 2 ^ 35)| ≤
      evenRho a * evenRho b * (3072 * 900 / 2 ^ 48 * (evenQMag a : ℝ) * (evenQMag b : ℝ) +
        1 / 2 ^ 43 * (evenQAmp a : ℝ) * (evenQAmp b : ℝ) +
        ((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48 *
          ((evenQMag a : ℝ) + (evenQMag b : ℝ)) +
        (((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36)) := by
  have cert : evenModes.Certificate compensation.angular gNode evenTileLit (2 ^ 65) :=
    Sector.Certificate.of_tiles (𝒮 := evenModes) evenTile_cert
      fun n hn ↦ (evenTileWeight_le ⟨n, hn⟩).trans evenWeight_le
  have h := cert.mem evenModes_valid budgets_compensation a b
  rw [evenModes.value_eq_rho, evenModes_valid.error_eq_rho] at h
  have e : ∀ c : Fin 1257, evenModes.mag c = ((evenQMag c : ℚ) : ℝ) := fun c ↦ by
    rw [evenQMag, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    rfl
  rw [e a, e b] at h
  have hw : (((2 ^ 65 : ℕ) : ℝ)) = 2 ^ 65 := by norm_num
  rw [hw] at h
  exact h

/-- The stored integer of an entry is the tile read of the block checks. -/
theorem evenEntry_eq_tileEntry (a b : Fin 1257) :
    ((tileEntryBiased evenLocTile evenLocPos evenLocSwap evenTileW evenTileS evenTileLit
      (evenGroupOf a) (evenGroupOf b) (evenMode a).column (evenMode b).column : ℕ) : ℤ) - 2 ^ 63 =
        evenModes.entry evenTileLit a b :=
  rfl

/-- The centre `c_kl` of the scaled pairing matrix. -/
def evenCenter (k l : Fin 1257) : ℝ :=
  (signedSlot 104 k.val (evenCenterRows.getNat l.val) : ℝ) / 2 ^ 40

/-- **The centre entries.** The centre rounds `σ_a σ_b ρ̂_a ρ̂_b E_ab / 2 ^ 35` to `2 ^ (-41)`. -/
theorem evenCenter_entry (a b : Fin 1257) :
    |evenCapSigma a * evenCapSigma b * ((evenCapR a : ℝ) / 2 ^ 62 * ((evenCapR b : ℝ) / 2 ^ 62) *
        ((evenModes.entry evenTileLit a b : ℝ) / 2 ^ 35)) + (if a = b then (0 : ℝ) else 0) -
        evenCenter a b| ≤ 1 / 2 ^ 41 := by
  obtain ⟨hgA, -, -, haA, hiA⟩ := evenGroupOf_spec a
  obtain ⟨hgB, -, -, haB, hiB⟩ := evenGroupOf_spec b
  have hent := centerEntryOk_of_blockCheck (evenCenterBlock_all _ hgA ⟨_, hgB⟩) haA hiA haB hiB
  have hint := centerEntryOk_spec hent
  rw [evenCapMTab_slot a, evenCapMTab_slot b] at hint
  have hd : (if (a : ℕ) = b then slotBias 104 * 2 ^ 147 + slot 1 b 0 * 2 ^ 147
      else slotBias 104 * 2 ^ 147) = (slotBias 104 + 0) * 2 ^ 147 := by
    have h0 : slot 1 (b : ℕ) 0 = 0 := by rw [slot_eq, Nat.zero_div, Nat.zero_mod]
    rw [h0, zero_mul, add_zero, add_zero, ite_self]
  rw [hd] at hint
  have hc : ((slot 104 a (evenCenterRows.getNat b) : ℕ) : ℤ) =
      signedSlot 104 a (evenCenterRows.getNat b) + (slotBias 104 : ℕ) := by
    simp only [signedSlot]; ring
  have h := abs_center_entry_le' (q := 3) (P := 17) (K := 147) (by norm_num)
    ((evenCapModeOk_spec a).2.1) ((evenCapModeOk_spec b).2.1) rfl
    (evenEntry_eq_tileEntry a b) hc hint
  rw [Nat.cast_zero, zero_div, add_zero] at h
  rw [ite_self, add_zero]
  exact h

/-- The products of the scaled frame approximations and the certified entries are bounded. -/
theorem evenCenter_gamma (a b : Fin 1257) :
    |evenCapSigma a * evenCapSigma b * ((evenCapR a : ℝ) / 2 ^ 62 * ((evenCapR b : ℝ) / 2 ^ 62) *
      ((evenModes.entry evenTileLit a b : ℝ) / 2 ^ 35))| ≤
      1 / 2 ^ 41 + (slotBias 43 : ℝ) / 2 ^ 40 := by
  have h := evenCenter_entry a b
  rw [ite_self, add_zero] at h
  have hc : |evenCenter a b| ≤ (slotBias 43 : ℝ) / 2 ^ 40 := by
    have hg := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) (evenCenterRows_guard b)
      a.isLt
    have hg' : |(signedSlot 104 a (evenCenterRows.getNat b) : ℝ)| ≤ (slotBias 43 : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hg
    unfold evenCenter
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    gcongr
  rw [abs_le] at h hc ⊢
  constructor <;> linarith [h.1, h.2, hc.1, hc.2]

/-- **The bound of the centre.** The scaled pairing matrix `σ P σ` of the even modes and the
November `Q` is within the bilinear bound `12796951/500000000000` of the stored centre. -/
theorem evenCenter_bound :
    BilinearBound (fun k l ↦ evenCapSigma k * evenPairing k l * evenCapSigma l - evenCenter k l)
      (12796951 / 500000000000 : ℝ) := by
  have hσ : ∀ a, 0 ≤ evenCapSigma a := fun a ↦ by unfold evenCapSigma; positivity
  have key := bilinearBound_shifted_sub_center (N := 1257)
    (A := evenPairing) (M := fun _ _ ↦ 0)
    (Q := fun a b ↦ (evenModes.entry evenTileLit a b : ℝ) / 2 ^ 35) (c := evenCenter)
    (σ := evenCapSigma) (ρ := evenRho)
    (ρh := fun a ↦ (evenCapR a : ℝ) / 2 ^ 62) (μ := fun a ↦ (evenQMag a : ℝ))
    (ν := fun a ↦ (evenQAmp a : ℝ)) (dg := fun _ ↦ 0)
    (δ := 0) (εA := 3072 * 900 / 2 ^ 48) (εR := 1 / 2 ^ 43)
    (εN := ((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48)
    (εB := ((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36)
    (η := 1 / 2 ^ 50) (τ := 1 / 2 ^ 41) (τd := 0)
    (Γ := 1 / 2 ^ 41 + (slotBias 43 : ℝ) / 2 ^ 40)
    (X₀ := 4071441723911 / 250000000000) (X₁ := 2033340469561 / 1000000000000)
    (X₂ := 1051232449412817 / 200000000000) (s := 36) hσ evenRho_nonneg
    (fun a ↦ by simp only [evenQMag]; positivity) (fun a ↦ by simp only [evenQAmp]; positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    abs_evenPairing_sub_le (fun _ _ _ ↦ rfl) (by positivity)
    (fun a ↦ by positivity) evenCapRho_rel evenCenter_entry evenCenter_gamma
    (fun a ↦ by simp)
    evenCapX0 evenCapX1 evenCapX2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) le_rfl
  have hfun : (fun k l ↦ evenCapSigma k * evenPairing k l * evenCapSigma l - evenCenter k l) =
      fun a b ↦ evenCapSigma a * (evenPairing a b + 0 * (fun _ _ ↦ (0 : ℝ)) a b) * evenCapSigma b -
        evenCenter a b := by
    funext a b
    rw [zero_mul, add_zero]
  rw [hfun]
  refine key.mono ?_
  norm_num [slotBias_eq]

end NavierStokes.Nonuniqueness.Exact.November
