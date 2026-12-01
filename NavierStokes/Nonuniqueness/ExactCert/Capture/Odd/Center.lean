/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Blocks
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center
public import NavierStokes.Nonuniqueness.Ball.CaptureCenter
public import NavierStokes.Nonuniqueness.Ball.CaptureTableBounds

/-!
# The scaled odd pairing matrix within a bilinear bound of its centre

## Motivation

The certificate of (4.75) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is computed on a
rational centre. How far, as a bilinear form, is the pairing matrix of the November `Q` from that
centre?

## The idea

Every pairing is `ρ_a ρ_b E_ab / 2³⁵` up to an error that is a sum of four products of numbers of
the two modes. The centre rounds the scaled entry to `2⁻⁴¹` (the block checks). Level 8's
`bilinearBound_shifted_sub_center` adds the four envelopes, with its three weighted norms of the
modes, and the uniform rounding term. There is no mass shift: `δ = 0`.

## Main results

All for one example, the odd sector and the November `Q`.

* `oddPairing`, `abs_oddPairing_sub_le`: the pairing and its certified entry as products of frame
  scales.
* `oddCenter`, `oddCenter_entry`, `oddCenter_gamma`: the centre and its entries.
* `oddCenter_bound`: the bilinear bound `24380397/1000000000000`.

## Relations

`even_mem` and its twin through `Sector.Certificate.mem` (`ExactCert/Ball/OddTiles.lean`),
`Sector.value_eq_rho`, `Sector.Valid.error_eq_rho` (`Exact/Ball/Pairing/Sector.lean`),
`oddCenterBlock_all` (`Blocks.lean`), and from level 8, which proves them for the modes alone:
`oddCapRho_rel`, `oddCapMTab_slot`, `oddCapModeOk_spec`, `oddCapX0`, `oddCapX1`, `oddCapX2`,
`bilinearBound_shifted_sub_center`, `abs_center_entry_le'`. Level 8's twin for its March matrix is
`oddCapCenter_bound`. `K6.lean` uses `oddCenter_bound`.

## What stays open

Nothing here. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics PDE.Analysis.Matrix PDE.Fluid.Stokes.Ball Finset Real
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing MeasureTheory
open scoped RealInnerProductSpace

/-- The pairing `∫_{B(0,32)} ⟪ψ_a, Q ψ_b⟫` of two odd modes for the November `Q`: the entry of
the matrix `A` of (6.6) without the signs of the raw modes. -/
def oddPairing (a b : Fin 1260) : ℝ :=
  ∫ z in Metric.ball (0 : ℝ^3) 32, ⟪oddModes.basis a z, Q z (oddModes.basis b z)⟫

/-- The largest stored weight sum of the odd sector is at most `2 ^ 65`. -/
theorem oddWeight_le : oddWeight ≤ 2 ^ 65 := by decide

/-- **The certified pairings as products of frame scales**, with the weight bound `2 ^ 65`:
the hypothesis of `bilinearBound_shifted_sub_center` for the November `Q`. -/
theorem abs_oddPairing_sub_le (a b : Fin 1260) :
    |oddPairing a b - oddRho a * oddRho b * ((oddModes.entry oddTileLit a b : ℝ) / 2 ^ 35)| ≤
      oddRho a * oddRho b * (3072 * 900 / 2 ^ 48 * (oddQMag a : ℝ) * (oddQMag b : ℝ) +
        1 / 2 ^ 43 * (oddQAmp a : ℝ) * (oddQAmp b : ℝ) +
        ((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48 *
          ((oddQMag a : ℝ) + (oddQMag b : ℝ)) +
        (((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36)) := by
  have cert : oddModes.Certificate compensation.angular gNode oddTileLit (2 ^ 65) :=
    Sector.Certificate.of_tiles (𝒮 := oddModes) oddTile_cert
      fun n hn ↦ (oddTileWeight_le ⟨n, hn⟩).trans oddWeight_le
  have h := cert.mem oddModes_valid budgets_compensation a b
  rw [oddModes.value_eq_rho, oddModes_valid.error_eq_rho] at h
  have e : ∀ c : Fin 1260, oddModes.mag c = ((oddQMag c : ℚ) : ℝ) := fun c ↦ by
    rw [oddQMag, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    rfl
  rw [e a, e b] at h
  have hw : (((2 ^ 65 : ℕ) : ℝ)) = 2 ^ 65 := by norm_num
  rw [hw] at h
  exact h

/-- The stored integer of an entry is the tile read of the block checks. -/
theorem oddEntry_eq_tileEntry (a b : Fin 1260) :
    ((tileEntryBiased oddLocTile oddLocPos oddLocSwap oddTileW oddTileS oddTileLit
      (oddGroupOf a) (oddGroupOf b) (oddMode a).column (oddMode b).column : ℕ) : ℤ) - 2 ^ 63 =
        oddModes.entry oddTileLit a b :=
  rfl

/-- The centre `c_kl` of the scaled pairing matrix. -/
def oddCenter (k l : Fin 1260) : ℝ :=
  (signedSlot 107 k.val (oddCenterRows.getNat l.val) : ℝ) / 2 ^ 40

/-- **The centre entries.** The centre rounds `σ_a σ_b ρ̂_a ρ̂_b E_ab / 2 ^ 35` to `2 ^ (-41)`. -/
theorem oddCenter_entry (a b : Fin 1260) :
    |oddCapSigma a * oddCapSigma b * ((oddCapR a : ℝ) / 2 ^ 62 * ((oddCapR b : ℝ) / 2 ^ 62) *
        ((oddModes.entry oddTileLit a b : ℝ) / 2 ^ 35)) + (if a = b then (0 : ℝ) else 0) -
        oddCenter a b| ≤ 1 / 2 ^ 41 := by
  obtain ⟨hgA, -, -, haA, hiA⟩ := oddGroupOf_spec a
  obtain ⟨hgB, -, -, haB, hiB⟩ := oddGroupOf_spec b
  have hent := centerEntryOk_of_blockCheck (oddCenterBlock_all _ hgA ⟨_, hgB⟩) haA hiA haB hiB
  have hint := centerEntryOk_spec hent
  rw [oddCapMTab_slot a, oddCapMTab_slot b] at hint
  have hd : (if (a : ℕ) = b then slotBias 107 * 2 ^ 149 + slot 1 b 0 * 2 ^ 149
      else slotBias 107 * 2 ^ 149) = (slotBias 107 + 0) * 2 ^ 149 := by
    have h0 : slot 1 (b : ℕ) 0 = 0 := by rw [slot_eq, Nat.zero_div, Nat.zero_mod]
    rw [h0, zero_mul, add_zero, add_zero, ite_self]
  rw [hd] at hint
  have hc : ((slot 107 a (oddCenterRows.getNat b) : ℕ) : ℤ) =
      signedSlot 107 a (oddCenterRows.getNat b) + (slotBias 107 : ℕ) := by
    simp only [signedSlot]; ring
  have h := abs_center_entry_le' (q := 0) (P := 15) (K := 149) (by norm_num)
    ((oddCapModeOk_spec a).2.1) ((oddCapModeOk_spec b).2.1) rfl
    (oddEntry_eq_tileEntry a b) hc hint
  rw [Nat.cast_zero, zero_div, add_zero] at h
  rw [ite_self, add_zero]
  exact h

/-- The products of the scaled frame approximations and the certified entries are bounded. -/
theorem oddCenter_gamma (a b : Fin 1260) :
    |oddCapSigma a * oddCapSigma b * ((oddCapR a : ℝ) / 2 ^ 62 * ((oddCapR b : ℝ) / 2 ^ 62) *
      ((oddModes.entry oddTileLit a b : ℝ) / 2 ^ 35))| ≤
      1 / 2 ^ 41 + (slotBias 46 : ℝ) / 2 ^ 40 := by
  have h := oddCenter_entry a b
  rw [ite_self, add_zero] at h
  have hc : |oddCenter a b| ≤ (slotBias 46 : ℝ) / 2 ^ 40 := by
    have hg := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) (oddCenterRows_guard b)
      a.isLt
    have hg' : |(signedSlot 107 a (oddCenterRows.getNat b) : ℝ)| ≤ (slotBias 46 : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hg
    unfold oddCenter
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    gcongr
  rw [abs_le] at h hc ⊢
  constructor <;> linarith [h.1, h.2, hc.1, hc.2]

/-- **The bound of the centre.** The scaled pairing matrix `σ P σ` of the odd modes and the
November `Q` is within the bilinear bound `24380397/1000000000000` of the stored centre. -/
theorem oddCenter_bound :
    BilinearBound (fun k l ↦ oddCapSigma k * oddPairing k l * oddCapSigma l - oddCenter k l)
      (24380397 / 1000000000000 : ℝ) := by
  have hσ : ∀ a, 0 ≤ oddCapSigma a := fun a ↦ by unfold oddCapSigma; positivity
  have key := bilinearBound_shifted_sub_center (N := 1260)
    (A := oddPairing) (M := fun _ _ ↦ 0)
    (Q := fun a b ↦ (oddModes.entry oddTileLit a b : ℝ) / 2 ^ 35) (c := oddCenter)
    (σ := oddCapSigma) (ρ := oddRho)
    (ρh := fun a ↦ (oddCapR a : ℝ) / 2 ^ 62) (μ := fun a ↦ (oddQMag a : ℝ))
    (ν := fun a ↦ (oddQAmp a : ℝ)) (dg := fun _ ↦ 0)
    (δ := 0) (εA := 3072 * 900 / 2 ^ 48) (εR := 1 / 2 ^ 43)
    (εN := ((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48)
    (εB := ((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36)
    (η := 1 / 2 ^ 50) (τ := 1 / 2 ^ 41) (τd := 0)
    (Γ := 1 / 2 ^ 41 + (slotBias 46 : ℝ) / 2 ^ 40)
    (X₀ := 574090354641 / 250000000000) (X₁ := 2123272629401 / 1000000000000)
    (X₂ := 219418869864871 / 250000000000) (s := 36) hσ oddRho_nonneg
    (fun a ↦ by simp only [oddQMag]; positivity) (fun a ↦ by simp only [oddQAmp]; positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    abs_oddPairing_sub_le (fun _ _ _ ↦ rfl) (by positivity)
    (fun a ↦ by positivity) oddCapRho_rel oddCenter_entry oddCenter_gamma
    (fun a ↦ by simp)
    oddCapX0 oddCapX1 oddCapX2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) le_rfl
  have hfun : (fun k l ↦ oddCapSigma k * oddPairing k l * oddCapSigma l - oddCenter k l) =
      fun a b ↦ oddCapSigma a * (oddPairing a b + 0 * (fun _ _ ↦ (0 : ℝ)) a b) * oddCapSigma b -
        oddCenter a b := by
    funext a b
    rw [zero_mul, add_zero]
  rw [hfun]
  refine key.mono ?_
  norm_num [slotBias_eq]

end NavierStokes.Nonuniqueness.Exact.November
