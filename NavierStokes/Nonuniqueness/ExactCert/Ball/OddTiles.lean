/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddLits
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Sectors
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.OddLits

/-!
# The matrix (6.6) of the odd sector for the November compensation matrix

## Motivation

What is every entry `∫_{B(0,32)} ⟪ψ_a, Q ψ_b⟫` of the matrix `A` of (6.6) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 63) for the `1260` odd modes and the November `Q`, and with what
error?

## The idea

The `319` tiles hold the blocks of all pairs of groups of modes. Each has passed its checks
in its own module. The largest stored weight sum of a block is read from the tiles during
elaboration, and the kernel checks that no tile has a larger one.
`Sector.Certificate.of_tiles` collects the tiles into a certificate of the sector, and
`Sector.Certificate.mem` gives every entry with its error.

## Main results

All for one example, the odd sector and the November `Q`.

* `oddTile_cert`, `oddWeight`, `oddTileWeight_le`, `odd_certificate`: the tile literals
  `oddTileLit` are a certificate with the weight bound `oddWeight`.
* `odd_mem`: every entry lies within `oddModes.error oddWeight (1 / 2 ^ 43) a b` of
  `oddModes.value oddTileLit a b`.

## Relations

`oddTileLit` (`OddLits.lean`), `Sector.Certificate.of_tiles`, `Sector.Certificate.mem`
(`Exact/Ball/Pairing/Sector.lean`),
`oddModes_valid` (`Exact/Ball/Pairing/Sectors.lean`), `budgets_compensation`
(`Radial.lean`). Level 8's statement for its March matrix is `oddQ_mem`. The quadrature is not
the paper's: see `Exact/Ball/Pairing/Entry.lean`.

## What stays open

Nothing here. The matrix tests (4.74) to (4.76) on these entries are in `ExactCert/Capture/`.
Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing
open scoped RealInnerProductSpace

/-- Every tile is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile_cert : ∀ n < 319, oddTileLit n =
    tileCert gNode (oddTileS n) (oddTileD n) (oddTileW n) oddNodeRowE
      (oddGroup (oddTileRow n))
      (tileInput angular oddGroup (oddTileRow n) (oddTileL n) (oddTileIdx n)) ∧
    tileCheck angular (oddTileL n) (oddTileW n)
      (oddGroup (oddTileRow n)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx n)))
      (oddTileLit n) = true := fun n hn ↦
  match n, hn with
  | 0, _ => oddTile0_cert
  | 1, _ => oddTile1_cert
  | 2, _ => oddTile2_cert
  | 3, _ => oddTile3_cert
  | 4, _ => oddTile4_cert
  | 5, _ => oddTile5_cert
  | 6, _ => oddTile6_cert
  | 7, _ => oddTile7_cert
  | 8, _ => oddTile8_cert
  | 9, _ => oddTile9_cert
  | 10, _ => oddTile10_cert
  | 11, _ => oddTile11_cert
  | 12, _ => oddTile12_cert
  | 13, _ => oddTile13_cert
  | 14, _ => oddTile14_cert
  | 15, _ => oddTile15_cert
  | 16, _ => oddTile16_cert
  | 17, _ => oddTile17_cert
  | 18, _ => oddTile18_cert
  | 19, _ => oddTile19_cert
  | 20, _ => oddTile20_cert
  | 21, _ => oddTile21_cert
  | 22, _ => oddTile22_cert
  | 23, _ => oddTile23_cert
  | 24, _ => oddTile24_cert
  | 25, _ => oddTile25_cert
  | 26, _ => oddTile26_cert
  | 27, _ => oddTile27_cert
  | 28, _ => oddTile28_cert
  | 29, _ => oddTile29_cert
  | 30, _ => oddTile30_cert
  | 31, _ => oddTile31_cert
  | 32, _ => oddTile32_cert
  | 33, _ => oddTile33_cert
  | 34, _ => oddTile34_cert
  | 35, _ => oddTile35_cert
  | 36, _ => oddTile36_cert
  | 37, _ => oddTile37_cert
  | 38, _ => oddTile38_cert
  | 39, _ => oddTile39_cert
  | 40, _ => oddTile40_cert
  | 41, _ => oddTile41_cert
  | 42, _ => oddTile42_cert
  | 43, _ => oddTile43_cert
  | 44, _ => oddTile44_cert
  | 45, _ => oddTile45_cert
  | 46, _ => oddTile46_cert
  | 47, _ => oddTile47_cert
  | 48, _ => oddTile48_cert
  | 49, _ => oddTile49_cert
  | 50, _ => oddTile50_cert
  | 51, _ => oddTile51_cert
  | 52, _ => oddTile52_cert
  | 53, _ => oddTile53_cert
  | 54, _ => oddTile54_cert
  | 55, _ => oddTile55_cert
  | 56, _ => oddTile56_cert
  | 57, _ => oddTile57_cert
  | 58, _ => oddTile58_cert
  | 59, _ => oddTile59_cert
  | 60, _ => oddTile60_cert
  | 61, _ => oddTile61_cert
  | 62, _ => oddTile62_cert
  | 63, _ => oddTile63_cert
  | 64, _ => oddTile64_cert
  | 65, _ => oddTile65_cert
  | 66, _ => oddTile66_cert
  | 67, _ => oddTile67_cert
  | 68, _ => oddTile68_cert
  | 69, _ => oddTile69_cert
  | 70, _ => oddTile70_cert
  | 71, _ => oddTile71_cert
  | 72, _ => oddTile72_cert
  | 73, _ => oddTile73_cert
  | 74, _ => oddTile74_cert
  | 75, _ => oddTile75_cert
  | 76, _ => oddTile76_cert
  | 77, _ => oddTile77_cert
  | 78, _ => oddTile78_cert
  | 79, _ => oddTile79_cert
  | 80, _ => oddTile80_cert
  | 81, _ => oddTile81_cert
  | 82, _ => oddTile82_cert
  | 83, _ => oddTile83_cert
  | 84, _ => oddTile84_cert
  | 85, _ => oddTile85_cert
  | 86, _ => oddTile86_cert
  | 87, _ => oddTile87_cert
  | 88, _ => oddTile88_cert
  | 89, _ => oddTile89_cert
  | 90, _ => oddTile90_cert
  | 91, _ => oddTile91_cert
  | 92, _ => oddTile92_cert
  | 93, _ => oddTile93_cert
  | 94, _ => oddTile94_cert
  | 95, _ => oddTile95_cert
  | 96, _ => oddTile96_cert
  | 97, _ => oddTile97_cert
  | 98, _ => oddTile98_cert
  | 99, _ => oddTile99_cert
  | 100, _ => oddTile100_cert
  | 101, _ => oddTile101_cert
  | 102, _ => oddTile102_cert
  | 103, _ => oddTile103_cert
  | 104, _ => oddTile104_cert
  | 105, _ => oddTile105_cert
  | 106, _ => oddTile106_cert
  | 107, _ => oddTile107_cert
  | 108, _ => oddTile108_cert
  | 109, _ => oddTile109_cert
  | 110, _ => oddTile110_cert
  | 111, _ => oddTile111_cert
  | 112, _ => oddTile112_cert
  | 113, _ => oddTile113_cert
  | 114, _ => oddTile114_cert
  | 115, _ => oddTile115_cert
  | 116, _ => oddTile116_cert
  | 117, _ => oddTile117_cert
  | 118, _ => oddTile118_cert
  | 119, _ => oddTile119_cert
  | 120, _ => oddTile120_cert
  | 121, _ => oddTile121_cert
  | 122, _ => oddTile122_cert
  | 123, _ => oddTile123_cert
  | 124, _ => oddTile124_cert
  | 125, _ => oddTile125_cert
  | 126, _ => oddTile126_cert
  | 127, _ => oddTile127_cert
  | 128, _ => oddTile128_cert
  | 129, _ => oddTile129_cert
  | 130, _ => oddTile130_cert
  | 131, _ => oddTile131_cert
  | 132, _ => oddTile132_cert
  | 133, _ => oddTile133_cert
  | 134, _ => oddTile134_cert
  | 135, _ => oddTile135_cert
  | 136, _ => oddTile136_cert
  | 137, _ => oddTile137_cert
  | 138, _ => oddTile138_cert
  | 139, _ => oddTile139_cert
  | 140, _ => oddTile140_cert
  | 141, _ => oddTile141_cert
  | 142, _ => oddTile142_cert
  | 143, _ => oddTile143_cert
  | 144, _ => oddTile144_cert
  | 145, _ => oddTile145_cert
  | 146, _ => oddTile146_cert
  | 147, _ => oddTile147_cert
  | 148, _ => oddTile148_cert
  | 149, _ => oddTile149_cert
  | 150, _ => oddTile150_cert
  | 151, _ => oddTile151_cert
  | 152, _ => oddTile152_cert
  | 153, _ => oddTile153_cert
  | 154, _ => oddTile154_cert
  | 155, _ => oddTile155_cert
  | 156, _ => oddTile156_cert
  | 157, _ => oddTile157_cert
  | 158, _ => oddTile158_cert
  | 159, _ => oddTile159_cert
  | 160, _ => oddTile160_cert
  | 161, _ => oddTile161_cert
  | 162, _ => oddTile162_cert
  | 163, _ => oddTile163_cert
  | 164, _ => oddTile164_cert
  | 165, _ => oddTile165_cert
  | 166, _ => oddTile166_cert
  | 167, _ => oddTile167_cert
  | 168, _ => oddTile168_cert
  | 169, _ => oddTile169_cert
  | 170, _ => oddTile170_cert
  | 171, _ => oddTile171_cert
  | 172, _ => oddTile172_cert
  | 173, _ => oddTile173_cert
  | 174, _ => oddTile174_cert
  | 175, _ => oddTile175_cert
  | 176, _ => oddTile176_cert
  | 177, _ => oddTile177_cert
  | 178, _ => oddTile178_cert
  | 179, _ => oddTile179_cert
  | 180, _ => oddTile180_cert
  | 181, _ => oddTile181_cert
  | 182, _ => oddTile182_cert
  | 183, _ => oddTile183_cert
  | 184, _ => oddTile184_cert
  | 185, _ => oddTile185_cert
  | 186, _ => oddTile186_cert
  | 187, _ => oddTile187_cert
  | 188, _ => oddTile188_cert
  | 189, _ => oddTile189_cert
  | 190, _ => oddTile190_cert
  | 191, _ => oddTile191_cert
  | 192, _ => oddTile192_cert
  | 193, _ => oddTile193_cert
  | 194, _ => oddTile194_cert
  | 195, _ => oddTile195_cert
  | 196, _ => oddTile196_cert
  | 197, _ => oddTile197_cert
  | 198, _ => oddTile198_cert
  | 199, _ => oddTile199_cert
  | 200, _ => oddTile200_cert
  | 201, _ => oddTile201_cert
  | 202, _ => oddTile202_cert
  | 203, _ => oddTile203_cert
  | 204, _ => oddTile204_cert
  | 205, _ => oddTile205_cert
  | 206, _ => oddTile206_cert
  | 207, _ => oddTile207_cert
  | 208, _ => oddTile208_cert
  | 209, _ => oddTile209_cert
  | 210, _ => oddTile210_cert
  | 211, _ => oddTile211_cert
  | 212, _ => oddTile212_cert
  | 213, _ => oddTile213_cert
  | 214, _ => oddTile214_cert
  | 215, _ => oddTile215_cert
  | 216, _ => oddTile216_cert
  | 217, _ => oddTile217_cert
  | 218, _ => oddTile218_cert
  | 219, _ => oddTile219_cert
  | 220, _ => oddTile220_cert
  | 221, _ => oddTile221_cert
  | 222, _ => oddTile222_cert
  | 223, _ => oddTile223_cert
  | 224, _ => oddTile224_cert
  | 225, _ => oddTile225_cert
  | 226, _ => oddTile226_cert
  | 227, _ => oddTile227_cert
  | 228, _ => oddTile228_cert
  | 229, _ => oddTile229_cert
  | 230, _ => oddTile230_cert
  | 231, _ => oddTile231_cert
  | 232, _ => oddTile232_cert
  | 233, _ => oddTile233_cert
  | 234, _ => oddTile234_cert
  | 235, _ => oddTile235_cert
  | 236, _ => oddTile236_cert
  | 237, _ => oddTile237_cert
  | 238, _ => oddTile238_cert
  | 239, _ => oddTile239_cert
  | 240, _ => oddTile240_cert
  | 241, _ => oddTile241_cert
  | 242, _ => oddTile242_cert
  | 243, _ => oddTile243_cert
  | 244, _ => oddTile244_cert
  | 245, _ => oddTile245_cert
  | 246, _ => oddTile246_cert
  | 247, _ => oddTile247_cert
  | 248, _ => oddTile248_cert
  | 249, _ => oddTile249_cert
  | 250, _ => oddTile250_cert
  | 251, _ => oddTile251_cert
  | 252, _ => oddTile252_cert
  | 253, _ => oddTile253_cert
  | 254, _ => oddTile254_cert
  | 255, _ => oddTile255_cert
  | 256, _ => oddTile256_cert
  | 257, _ => oddTile257_cert
  | 258, _ => oddTile258_cert
  | 259, _ => oddTile259_cert
  | 260, _ => oddTile260_cert
  | 261, _ => oddTile261_cert
  | 262, _ => oddTile262_cert
  | 263, _ => oddTile263_cert
  | 264, _ => oddTile264_cert
  | 265, _ => oddTile265_cert
  | 266, _ => oddTile266_cert
  | 267, _ => oddTile267_cert
  | 268, _ => oddTile268_cert
  | 269, _ => oddTile269_cert
  | 270, _ => oddTile270_cert
  | 271, _ => oddTile271_cert
  | 272, _ => oddTile272_cert
  | 273, _ => oddTile273_cert
  | 274, _ => oddTile274_cert
  | 275, _ => oddTile275_cert
  | 276, _ => oddTile276_cert
  | 277, _ => oddTile277_cert
  | 278, _ => oddTile278_cert
  | 279, _ => oddTile279_cert
  | 280, _ => oddTile280_cert
  | 281, _ => oddTile281_cert
  | 282, _ => oddTile282_cert
  | 283, _ => oddTile283_cert
  | 284, _ => oddTile284_cert
  | 285, _ => oddTile285_cert
  | 286, _ => oddTile286_cert
  | 287, _ => oddTile287_cert
  | 288, _ => oddTile288_cert
  | 289, _ => oddTile289_cert
  | 290, _ => oddTile290_cert
  | 291, _ => oddTile291_cert
  | 292, _ => oddTile292_cert
  | 293, _ => oddTile293_cert
  | 294, _ => oddTile294_cert
  | 295, _ => oddTile295_cert
  | 296, _ => oddTile296_cert
  | 297, _ => oddTile297_cert
  | 298, _ => oddTile298_cert
  | 299, _ => oddTile299_cert
  | 300, _ => oddTile300_cert
  | 301, _ => oddTile301_cert
  | 302, _ => oddTile302_cert
  | 303, _ => oddTile303_cert
  | 304, _ => oddTile304_cert
  | 305, _ => oddTile305_cert
  | 306, _ => oddTile306_cert
  | 307, _ => oddTile307_cert
  | 308, _ => oddTile308_cert
  | 309, _ => oddTile309_cert
  | 310, _ => oddTile310_cert
  | 311, _ => oddTile311_cert
  | 312, _ => oddTile312_cert
  | 313, _ => oddTile313_cert
  | 314, _ => oddTile314_cert
  | 315, _ => oddTile315_cert
  | 316, _ => oddTile316_cert
  | 317, _ => oddTile317_cert
  | 318, _ => oddTile318_cert
  | _ + 319, h => absurd h (by omega)

/-- The largest stored weight sum of a block of the odd sector for the November `Q`, in units
of `2 ^ (-48)`, read from the tiles during elaboration. -/
def oddWeight : ℕ :=
  computed_nat% ((List.range 319).foldl
    (fun a n ↦ Nat.max a (tileWeight (oddTileL n) (oddTileW n) (oddTileLit n))) 0)

/-- No tile of the odd sector has a block with a stored weight sum above `oddWeight`. -/
theorem oddTileWeight_le : ∀ n : Fin 319,
    tileWeight (oddTileL n) (oddTileW n) (oddTileLit n) ≤ oddWeight := by
  cega [fast, batch := 32]

/-- **The tiles of the odd sector are a certificate** for the November `Q`. -/
theorem odd_certificate :
    oddModes.Certificate compensation.angular gNode oddTileLit oddWeight :=
  Sector.Certificate.of_tiles (𝒮 := oddModes) oddTile_cert
    fun n hn ↦ oddTileWeight_le ⟨n, hn⟩

/-- **Every entry of the matrix `A` of (6.6) of the odd sector** for the November `Q`: the
pairing of the modes `a`, `b` lies within `oddModes.error oddWeight (1 / 2 ^ 43) a b` of
`oddModes.value oddTileLit a b`. -/
theorem odd_mem (a b : Fin 1260) :
    |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪oddModes.basis a z, Q z (oddModes.basis b z)⟫) -
      oddModes.value oddTileLit a b| ≤ oddModes.error oddWeight (1 / 2 ^ 43) a b :=
  odd_certificate.mem oddModes_valid budgets_compensation a b

end NavierStokes.Nonuniqueness.Exact.November
