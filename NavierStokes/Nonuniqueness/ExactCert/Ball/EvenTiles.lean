/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenLits
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Sectors
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenLits

/-!
# The matrix (6.6) of the even sector for the November compensation matrix

## Motivation

What is every entry `∫_{B(0,32)} ⟪ψ_a, Q ψ_b⟫` of the matrix `A` of (6.6) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 63) for the `1257` even modes and the November `Q`, and with what
error?

## The idea

The `319` tiles hold the blocks of all pairs of groups of modes. Each has passed its checks
in its own module. The largest stored weight sum of a block is read from the tiles during
elaboration, and the kernel checks that no tile has a larger one.
`Sector.Certificate.of_tiles` collects the tiles into a certificate of the sector, and
`Sector.Certificate.mem` gives every entry with its error.

## Main results

All for one example, the even sector and the November `Q`.

* `evenTile_cert`, `evenWeight`, `evenTileWeight_le`, `even_certificate`: the tile literals
  `evenTileLit` are a certificate with the weight bound `evenWeight`.
* `even_mem`: every entry lies within `evenModes.error evenWeight (1 / 2 ^ 43) a b` of
  `evenModes.value evenTileLit a b`.

## Relations

`evenTileLit` (`EvenLits.lean`), `Sector.Certificate.of_tiles`, `Sector.Certificate.mem`
(`Exact/Ball/Pairing/Sector.lean`),
`evenModes_valid` (`Exact/Ball/Pairing/Sectors.lean`), `budgets_compensation`
(`Radial.lean`). Level 8's statement for its March matrix is `evenQ_mem`. The quadrature is not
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
theorem evenTile_cert : ∀ n < 319, evenTileLit n =
    tileCert gNode (evenTileS n) (evenTileD n) (evenTileW n) evenNodeRowE
      (evenGroup (evenTileRow n))
      (tileInput angular evenGroup (evenTileRow n) (evenTileL n) (evenTileIdx n)) ∧
    tileCheck angular (evenTileL n) (evenTileW n)
      (evenGroup (evenTileRow n)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx n)))
      (evenTileLit n) = true := fun n hn ↦
  match n, hn with
  | 0, _ => evenTile0_cert
  | 1, _ => evenTile1_cert
  | 2, _ => evenTile2_cert
  | 3, _ => evenTile3_cert
  | 4, _ => evenTile4_cert
  | 5, _ => evenTile5_cert
  | 6, _ => evenTile6_cert
  | 7, _ => evenTile7_cert
  | 8, _ => evenTile8_cert
  | 9, _ => evenTile9_cert
  | 10, _ => evenTile10_cert
  | 11, _ => evenTile11_cert
  | 12, _ => evenTile12_cert
  | 13, _ => evenTile13_cert
  | 14, _ => evenTile14_cert
  | 15, _ => evenTile15_cert
  | 16, _ => evenTile16_cert
  | 17, _ => evenTile17_cert
  | 18, _ => evenTile18_cert
  | 19, _ => evenTile19_cert
  | 20, _ => evenTile20_cert
  | 21, _ => evenTile21_cert
  | 22, _ => evenTile22_cert
  | 23, _ => evenTile23_cert
  | 24, _ => evenTile24_cert
  | 25, _ => evenTile25_cert
  | 26, _ => evenTile26_cert
  | 27, _ => evenTile27_cert
  | 28, _ => evenTile28_cert
  | 29, _ => evenTile29_cert
  | 30, _ => evenTile30_cert
  | 31, _ => evenTile31_cert
  | 32, _ => evenTile32_cert
  | 33, _ => evenTile33_cert
  | 34, _ => evenTile34_cert
  | 35, _ => evenTile35_cert
  | 36, _ => evenTile36_cert
  | 37, _ => evenTile37_cert
  | 38, _ => evenTile38_cert
  | 39, _ => evenTile39_cert
  | 40, _ => evenTile40_cert
  | 41, _ => evenTile41_cert
  | 42, _ => evenTile42_cert
  | 43, _ => evenTile43_cert
  | 44, _ => evenTile44_cert
  | 45, _ => evenTile45_cert
  | 46, _ => evenTile46_cert
  | 47, _ => evenTile47_cert
  | 48, _ => evenTile48_cert
  | 49, _ => evenTile49_cert
  | 50, _ => evenTile50_cert
  | 51, _ => evenTile51_cert
  | 52, _ => evenTile52_cert
  | 53, _ => evenTile53_cert
  | 54, _ => evenTile54_cert
  | 55, _ => evenTile55_cert
  | 56, _ => evenTile56_cert
  | 57, _ => evenTile57_cert
  | 58, _ => evenTile58_cert
  | 59, _ => evenTile59_cert
  | 60, _ => evenTile60_cert
  | 61, _ => evenTile61_cert
  | 62, _ => evenTile62_cert
  | 63, _ => evenTile63_cert
  | 64, _ => evenTile64_cert
  | 65, _ => evenTile65_cert
  | 66, _ => evenTile66_cert
  | 67, _ => evenTile67_cert
  | 68, _ => evenTile68_cert
  | 69, _ => evenTile69_cert
  | 70, _ => evenTile70_cert
  | 71, _ => evenTile71_cert
  | 72, _ => evenTile72_cert
  | 73, _ => evenTile73_cert
  | 74, _ => evenTile74_cert
  | 75, _ => evenTile75_cert
  | 76, _ => evenTile76_cert
  | 77, _ => evenTile77_cert
  | 78, _ => evenTile78_cert
  | 79, _ => evenTile79_cert
  | 80, _ => evenTile80_cert
  | 81, _ => evenTile81_cert
  | 82, _ => evenTile82_cert
  | 83, _ => evenTile83_cert
  | 84, _ => evenTile84_cert
  | 85, _ => evenTile85_cert
  | 86, _ => evenTile86_cert
  | 87, _ => evenTile87_cert
  | 88, _ => evenTile88_cert
  | 89, _ => evenTile89_cert
  | 90, _ => evenTile90_cert
  | 91, _ => evenTile91_cert
  | 92, _ => evenTile92_cert
  | 93, _ => evenTile93_cert
  | 94, _ => evenTile94_cert
  | 95, _ => evenTile95_cert
  | 96, _ => evenTile96_cert
  | 97, _ => evenTile97_cert
  | 98, _ => evenTile98_cert
  | 99, _ => evenTile99_cert
  | 100, _ => evenTile100_cert
  | 101, _ => evenTile101_cert
  | 102, _ => evenTile102_cert
  | 103, _ => evenTile103_cert
  | 104, _ => evenTile104_cert
  | 105, _ => evenTile105_cert
  | 106, _ => evenTile106_cert
  | 107, _ => evenTile107_cert
  | 108, _ => evenTile108_cert
  | 109, _ => evenTile109_cert
  | 110, _ => evenTile110_cert
  | 111, _ => evenTile111_cert
  | 112, _ => evenTile112_cert
  | 113, _ => evenTile113_cert
  | 114, _ => evenTile114_cert
  | 115, _ => evenTile115_cert
  | 116, _ => evenTile116_cert
  | 117, _ => evenTile117_cert
  | 118, _ => evenTile118_cert
  | 119, _ => evenTile119_cert
  | 120, _ => evenTile120_cert
  | 121, _ => evenTile121_cert
  | 122, _ => evenTile122_cert
  | 123, _ => evenTile123_cert
  | 124, _ => evenTile124_cert
  | 125, _ => evenTile125_cert
  | 126, _ => evenTile126_cert
  | 127, _ => evenTile127_cert
  | 128, _ => evenTile128_cert
  | 129, _ => evenTile129_cert
  | 130, _ => evenTile130_cert
  | 131, _ => evenTile131_cert
  | 132, _ => evenTile132_cert
  | 133, _ => evenTile133_cert
  | 134, _ => evenTile134_cert
  | 135, _ => evenTile135_cert
  | 136, _ => evenTile136_cert
  | 137, _ => evenTile137_cert
  | 138, _ => evenTile138_cert
  | 139, _ => evenTile139_cert
  | 140, _ => evenTile140_cert
  | 141, _ => evenTile141_cert
  | 142, _ => evenTile142_cert
  | 143, _ => evenTile143_cert
  | 144, _ => evenTile144_cert
  | 145, _ => evenTile145_cert
  | 146, _ => evenTile146_cert
  | 147, _ => evenTile147_cert
  | 148, _ => evenTile148_cert
  | 149, _ => evenTile149_cert
  | 150, _ => evenTile150_cert
  | 151, _ => evenTile151_cert
  | 152, _ => evenTile152_cert
  | 153, _ => evenTile153_cert
  | 154, _ => evenTile154_cert
  | 155, _ => evenTile155_cert
  | 156, _ => evenTile156_cert
  | 157, _ => evenTile157_cert
  | 158, _ => evenTile158_cert
  | 159, _ => evenTile159_cert
  | 160, _ => evenTile160_cert
  | 161, _ => evenTile161_cert
  | 162, _ => evenTile162_cert
  | 163, _ => evenTile163_cert
  | 164, _ => evenTile164_cert
  | 165, _ => evenTile165_cert
  | 166, _ => evenTile166_cert
  | 167, _ => evenTile167_cert
  | 168, _ => evenTile168_cert
  | 169, _ => evenTile169_cert
  | 170, _ => evenTile170_cert
  | 171, _ => evenTile171_cert
  | 172, _ => evenTile172_cert
  | 173, _ => evenTile173_cert
  | 174, _ => evenTile174_cert
  | 175, _ => evenTile175_cert
  | 176, _ => evenTile176_cert
  | 177, _ => evenTile177_cert
  | 178, _ => evenTile178_cert
  | 179, _ => evenTile179_cert
  | 180, _ => evenTile180_cert
  | 181, _ => evenTile181_cert
  | 182, _ => evenTile182_cert
  | 183, _ => evenTile183_cert
  | 184, _ => evenTile184_cert
  | 185, _ => evenTile185_cert
  | 186, _ => evenTile186_cert
  | 187, _ => evenTile187_cert
  | 188, _ => evenTile188_cert
  | 189, _ => evenTile189_cert
  | 190, _ => evenTile190_cert
  | 191, _ => evenTile191_cert
  | 192, _ => evenTile192_cert
  | 193, _ => evenTile193_cert
  | 194, _ => evenTile194_cert
  | 195, _ => evenTile195_cert
  | 196, _ => evenTile196_cert
  | 197, _ => evenTile197_cert
  | 198, _ => evenTile198_cert
  | 199, _ => evenTile199_cert
  | 200, _ => evenTile200_cert
  | 201, _ => evenTile201_cert
  | 202, _ => evenTile202_cert
  | 203, _ => evenTile203_cert
  | 204, _ => evenTile204_cert
  | 205, _ => evenTile205_cert
  | 206, _ => evenTile206_cert
  | 207, _ => evenTile207_cert
  | 208, _ => evenTile208_cert
  | 209, _ => evenTile209_cert
  | 210, _ => evenTile210_cert
  | 211, _ => evenTile211_cert
  | 212, _ => evenTile212_cert
  | 213, _ => evenTile213_cert
  | 214, _ => evenTile214_cert
  | 215, _ => evenTile215_cert
  | 216, _ => evenTile216_cert
  | 217, _ => evenTile217_cert
  | 218, _ => evenTile218_cert
  | 219, _ => evenTile219_cert
  | 220, _ => evenTile220_cert
  | 221, _ => evenTile221_cert
  | 222, _ => evenTile222_cert
  | 223, _ => evenTile223_cert
  | 224, _ => evenTile224_cert
  | 225, _ => evenTile225_cert
  | 226, _ => evenTile226_cert
  | 227, _ => evenTile227_cert
  | 228, _ => evenTile228_cert
  | 229, _ => evenTile229_cert
  | 230, _ => evenTile230_cert
  | 231, _ => evenTile231_cert
  | 232, _ => evenTile232_cert
  | 233, _ => evenTile233_cert
  | 234, _ => evenTile234_cert
  | 235, _ => evenTile235_cert
  | 236, _ => evenTile236_cert
  | 237, _ => evenTile237_cert
  | 238, _ => evenTile238_cert
  | 239, _ => evenTile239_cert
  | 240, _ => evenTile240_cert
  | 241, _ => evenTile241_cert
  | 242, _ => evenTile242_cert
  | 243, _ => evenTile243_cert
  | 244, _ => evenTile244_cert
  | 245, _ => evenTile245_cert
  | 246, _ => evenTile246_cert
  | 247, _ => evenTile247_cert
  | 248, _ => evenTile248_cert
  | 249, _ => evenTile249_cert
  | 250, _ => evenTile250_cert
  | 251, _ => evenTile251_cert
  | 252, _ => evenTile252_cert
  | 253, _ => evenTile253_cert
  | 254, _ => evenTile254_cert
  | 255, _ => evenTile255_cert
  | 256, _ => evenTile256_cert
  | 257, _ => evenTile257_cert
  | 258, _ => evenTile258_cert
  | 259, _ => evenTile259_cert
  | 260, _ => evenTile260_cert
  | 261, _ => evenTile261_cert
  | 262, _ => evenTile262_cert
  | 263, _ => evenTile263_cert
  | 264, _ => evenTile264_cert
  | 265, _ => evenTile265_cert
  | 266, _ => evenTile266_cert
  | 267, _ => evenTile267_cert
  | 268, _ => evenTile268_cert
  | 269, _ => evenTile269_cert
  | 270, _ => evenTile270_cert
  | 271, _ => evenTile271_cert
  | 272, _ => evenTile272_cert
  | 273, _ => evenTile273_cert
  | 274, _ => evenTile274_cert
  | 275, _ => evenTile275_cert
  | 276, _ => evenTile276_cert
  | 277, _ => evenTile277_cert
  | 278, _ => evenTile278_cert
  | 279, _ => evenTile279_cert
  | 280, _ => evenTile280_cert
  | 281, _ => evenTile281_cert
  | 282, _ => evenTile282_cert
  | 283, _ => evenTile283_cert
  | 284, _ => evenTile284_cert
  | 285, _ => evenTile285_cert
  | 286, _ => evenTile286_cert
  | 287, _ => evenTile287_cert
  | 288, _ => evenTile288_cert
  | 289, _ => evenTile289_cert
  | 290, _ => evenTile290_cert
  | 291, _ => evenTile291_cert
  | 292, _ => evenTile292_cert
  | 293, _ => evenTile293_cert
  | 294, _ => evenTile294_cert
  | 295, _ => evenTile295_cert
  | 296, _ => evenTile296_cert
  | 297, _ => evenTile297_cert
  | 298, _ => evenTile298_cert
  | 299, _ => evenTile299_cert
  | 300, _ => evenTile300_cert
  | 301, _ => evenTile301_cert
  | 302, _ => evenTile302_cert
  | 303, _ => evenTile303_cert
  | 304, _ => evenTile304_cert
  | 305, _ => evenTile305_cert
  | 306, _ => evenTile306_cert
  | 307, _ => evenTile307_cert
  | 308, _ => evenTile308_cert
  | 309, _ => evenTile309_cert
  | 310, _ => evenTile310_cert
  | 311, _ => evenTile311_cert
  | 312, _ => evenTile312_cert
  | 313, _ => evenTile313_cert
  | 314, _ => evenTile314_cert
  | 315, _ => evenTile315_cert
  | 316, _ => evenTile316_cert
  | 317, _ => evenTile317_cert
  | 318, _ => evenTile318_cert
  | _ + 319, h => absurd h (by omega)

/-- The largest stored weight sum of a block of the even sector for the November `Q`, in units
of `2 ^ (-48)`, read from the tiles during elaboration. -/
def evenWeight : ℕ :=
  computed_nat% ((List.range 319).foldl
    (fun a n ↦ Nat.max a (tileWeight (evenTileL n) (evenTileW n) (evenTileLit n))) 0)

/-- No tile of the even sector has a block with a stored weight sum above `evenWeight`. -/
theorem evenTileWeight_le : ∀ n : Fin 319,
    tileWeight (evenTileL n) (evenTileW n) (evenTileLit n) ≤ evenWeight := by
  cega [fast, batch := 32]

/-- **The tiles of the even sector are a certificate** for the November `Q`. -/
theorem even_certificate :
    evenModes.Certificate compensation.angular gNode evenTileLit evenWeight :=
  Sector.Certificate.of_tiles (𝒮 := evenModes) evenTile_cert
    fun n hn ↦ evenTileWeight_le ⟨n, hn⟩

/-- **Every entry of the matrix `A` of (6.6) of the even sector** for the November `Q`: the
pairing of the modes `a`, `b` lies within `evenModes.error evenWeight (1 / 2 ^ 43) a b` of
`evenModes.value evenTileLit a b`. -/
theorem even_mem (a b : Fin 1257) :
    |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪evenModes.basis a z, Q z (evenModes.basis b z)⟫) -
      evenModes.value evenTileLit a b| ≤ evenModes.error evenWeight (1 / 2 ^ 43) a b :=
  even_certificate.mem evenModes_valid budgets_compensation a b

end NavierStokes.Nonuniqueness.Exact.November
