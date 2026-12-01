/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `56` to `63` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `56` to `63`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node0056` to `node0063`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0056_first`, `_second` to `node0063_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `56`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0056 : ℕ :=
  consChunk 288 0x800000000000000b0ee29d19800000000000000b91f81b047ffffffffffffff55646980f <|
  consChunk 288 0x8000000000000008aff5d6657ffffffffffffff6c59adc857ffffffffffffff600359ffb <|
  consChunk 288 0x7ffffffffffffff8ad0bdf698000000000000002960230257ffffffffffffff8302a02a5 <|
  consChunk 288 0x8000000000000003fd9ed2087ffffffffffffffad779fb4580000000000000069c517660 <|
  consChunk 288 0x7ffffffffffffffc8be1bb408000000000000005bad31445800000000000000443685f23 <|
  consChunk 288 0x7ffffffffffffffb67180b467fffffffffffffff9f87b9e77ffffffffffffffbf23fd6ad <|
  consChunk 288 0x8000000000000003f894cc15800000000000000242a0d89680000000000000025c745c20 <|
  consChunk 288 0x7ffffffffffffffff29e2c9580000000000000030071af6c7fffffffffffffffccaf04c4 <|
  consChunk 288 0x800000000083c985c404261180000000007007bd9e9919be7ffffffffffffffda7e05b60 <|
  consChunk 288 0x800000000055726b41ab286c800000000064269a4474f7f880000000007aeefe3dbd367b <|
  consChunk 288 0x800000000006b6621005245580000000003d7286a21b801780000000004bdc6c50c1a58a <|
  consChunk 288 0x80000000001b649f46a115d180000000002c6944456c03ea8000000000363a0bd62593e2 <|
  consChunk 288 0x80000000002184b09e475f958000000000135257a57e99ad8000000000104eeaded550ac <|
  consChunk 288 0x80000000000167fcbab8d871800000000010b463322b690f80000000000d530292f46f93 <|
  consChunk 288 0x800000000007b7af7a0834a3800000000005be5320b10ae5800000000016611b6f1c995b <|
  consChunk 288 0x80000000000a27cad86ef7918000000000029226d1021e2f80000000001046d0509e92e1 <|
  consChunk 288 0x800000000000000003f903d2800000000006c1b616f989a78000000000027f8a31a742c8 <|
  0x800000000000182ab36bb8e1800000000000187975e5912680000000000000000084cc9d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `56` pass. -/
theorem node0056_first : firstCheck 56 node0056 = true := by
  cega

/-- The fields `13` to `24` of the node `56` pass. -/
theorem node0056_second : fieldsCheck 13 12 56 node0056 = true := by
  cega

/-- The stored value of the node `57`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0057 : ℕ :=
  consChunk 288 0x800000000000000b67207be6800000000000000bf1164f2b7ffffffffffffff4fd4ff7b4 <|
  consChunk 288 0x8000000000000008eac9d66d7ffffffffffffff6829511097ffffffffffffff5b39c14b0 <|
  consChunk 288 0x7ffffffffffffff88591139a8000000000000002a500a5b67ffffffffffffff7ffde9963 <|
  consChunk 288 0x80000000000000040b897c9a7ffffffffffffffac60bfc538000000000000006ba1b816b <|
  consChunk 288 0x7ffffffffffffffc8bf773578000000000000005dd682dff8000000000000004499cfedc <|
  consChunk 288 0x7ffffffffffffffb6552accb7fffffffffffffff90018e5a7ffffffffffffffbe8e7df59 <|
  consChunk 288 0x8000000000000003f790e3ca800000000000000232c06d9880000000000000026266ac45 <|
  consChunk 288 0x800000000000000003b501328000000000000002f232f9627fffffffffffffffdf27b3c9 <|
  consChunk 288 0x800000000087ef64ce0012d0800000000073aa34cb8f1c867ffffffffffffffdba88ea8f <|
  consChunk 288 0x8000000000577edda707d2a6800000000066dcd052efb08580000000007e925a56387d57 <|
  consChunk 288 0x800000000006cc7d72124e3e80000000003e69cd3f70c22d80000000004d648b26878d23 <|
  consChunk 288 0x80000000001b4a55982e1b4b80000000002c926ebb4a39e7800000000036c35a845b1515 <|
  consChunk 288 0x8000000000220748c96e8f2a8000000000130a09b59222008000000000104054f323be60 <|
  consChunk 288 0x8000000000019054cea065aa8000000000107a67157ebf4b80000000000d0fa7c6adcfba <|
  consChunk 288 0x8000000000077fa119c15a4e800000000005ae5813025a89800000000015daa72e4b6b55 <|
  consChunk 288 0x8000000000099f5899df06f7800000000002bf35ef8f6a1f80000000000fc44ba5dc84ef <|
  consChunk 288 0x8000000000000000041a8b62800000000006567273512311800000000002ad73e99654d6 <|
  0x8000000000001890a211087880000000000018e0b850bd97800000000000000000872413

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `57` pass. -/
theorem node0057_first : firstCheck 57 node0057 = true := by
  cega

/-- The fields `13` to `24` of the node `57` pass. -/
theorem node0057_second : fieldsCheck 13 12 57 node0057 = true := by
  cega

/-- The stored value of the node `58`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0058 : ℕ :=
  consChunk 288 0x800000000000000bbfd52134800000000000000c50ea4a0d7ffffffffffffff4a399ec82 <|
  consChunk 288 0x8000000000000009253046367ffffffffffffff63facee527ffffffffffffff566d51803 <|
  consChunk 288 0x7ffffffffffffff85f2b952a8000000000000002b3ae96fa7ffffffffffffff7d04ac642 <|
  consChunk 288 0x80000000000000041863abf17ffffffffffffffab61315c78000000000000006d686957c <|
  consChunk 288 0x7ffffffffffffffc8dbdfd8e8000000000000005ff92c91180000000000000044e18c11c <|
  consChunk 288 0x7ffffffffffffffb658e3c2b7fffffffffffffff7fa5c1987ffffffffffffffbe0e17cf1 <|
  consChunk 288 0x8000000000000003f4c1cc1c800000000000000220eb70948000000000000002679e914b <|
  consChunk 288 0x8000000000000000159f22688000000000000002e1e176cf7ffffffffffffffff2b654ad <|
  consChunk 288 0x80000000008c1bddd5006575800000000077545b191287887ffffffffffffffdcf24c630 <|
  consChunk 288 0x80000000005984141cf64d688000000000698fcedb0abe9e800000000082375abc51ab2f <|
  consChunk 288 0x800000000006e10375bf914880000000003f549ef5d6a2c680000000004ee1d73c345887 <|
  consChunk 288 0x80000000001b268f2d3ce7bb80000000002cad8638db0c5f8000000000373e30c5b29b3c <|
  consChunk 288 0x80000000002283b97a37b72d800000000012bb9eb4b693e48000000000102bfc35585e66 <|
  consChunk 288 0x800000000001bcdf7f614e5b800000000010395a432ecec480000000000cc9a9cef623fe <|
  consChunk 288 0x8000000000074bef6aa3d0408000000000059bf734763be18000000000154cc9b3227b54 <|
  consChunk 288 0x800000000009172e44f38ed5800000000002f1d67dba00eb80000000000f3bf0612fed89 <|
  consChunk 288 0x8000000000000000043c7ba1800000000005ee335e3b3f18800000000002df73b9db4017 <|
  0x80000000000018f151c8a1928000000000001942bab90cc4800000000000000000897b42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `58` pass. -/
theorem node0058_first : firstCheck 58 node0058 = true := by
  cega

/-- The fields `13` to `24` of the node `58` pass. -/
theorem node0058_second : fieldsCheck 13 12 58 node0058 = true := by
  cega

/-- The stored value of the node `59`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0059 : ℕ :=
  consChunk 288 0x800000000000000c190d96fc800000000000000cb183369b7ffffffffffffff44914da80 <|
  consChunk 288 0x80000000000000095f2c8bec7ffffffffffffff5fcdc47567ffffffffffffff519d76be5 <|
  consChunk 288 0x7ffffffffffffff839dcfbbb8000000000000002c20c149f7ffffffffffffff7a16de71c <|
  consChunk 288 0x8000000000000004242a61967ffffffffffffffaa79276868000000000000006f18f8e6f <|
  consChunk 288 0x7ffffffffffffffc913644498000000000000006214a50c8800000000000000450d8f03f <|
  consChunk 288 0x7ffffffffffffffb67cd3b977fffffffffffffff6e78e9b07ffffffffffffffbda322f9d <|
  consChunk 288 0x8000000000000003f025aa1f80000000000000020d25c60b80000000000000026c16604c <|
  consChunk 288 0x8000000000000000285236ed8000000000000002cf800d45800000000000000007528820 <|
  consChunk 288 0x8000000000905089633cfdfc80000000007b07af7488affc7ffffffffffffffde5ad8a2d <|
  consChunk 288 0x80000000005b82b253bde17480000000006c407f04597d4d800000000085df58bc87d39c <|
  consChunk 288 0x800000000006f3fee991f209800000000040335140733bd080000000005054c8ca52371e <|
  consChunk 288 0x80000000001af9b1fc10332a80000000002cbaee2aab6bf8800000000037aae4d8af0c93 <|
  consChunk 288 0x800000000022f9e7bfe709d580000000001267a1b5d3ea6080000000001012175e52cb03 <|
  consChunk 288 0x800000000001eda24aadd14180000000000ff19420620ba880000000000c818e36dcb907 <|
  consChunk 288 0x8000000000071d40961cc85f80000000000587468559f158800000000014b85745f480c2 <|
  consChunk 288 0x80000000000890363a7baa0d8000000000032a113ac42d4780000000000eae7bb1dc0db3 <|
  consChunk 288 0x8000000000000000045ed2cb80000000000589c0370746e68000000000031577e45b8ee8 <|
  0x800000000000194ebc0edca380000000000019a17696808a8000000000000000008bd22a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `59` pass. -/
theorem node0059_first : firstCheck 59 node0059 = true := by
  cega

/-- The fields `13` to `24` of the node `59` pass. -/
theorem node0059_second : fieldsCheck 13 12 59 node0059 = true := by
  cega

/-- The stored value of the node `60`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0060 : ℕ :=
  consChunk 288 0x800000000000000c72e2b668800000000000000d12fcc3097ffffffffffffff3eda4ffd2 <|
  consChunk 288 0x800000000000000998c9e33d7ffffffffffffff5ba142aa27ffffffffffffff4cc8fd280 <|
  consChunk 288 0x7ffffffffffffff815a0f1868000000000000002d01b7b207ffffffffffffff77340c26d <|
  consChunk 288 0x80000000000000042edd372b7ffffffffffffffa9a89308680000000000000070b3863ea <|
  consChunk 288 0x7ffffffffffffffc965dc78f80000000000000064285aeaf800000000000000451de807a <|
  consChunk 288 0x7ffffffffffffffb6c0f96157fffffffffffffff5c820d657ffffffffffffffbd4de61a2 <|
  consChunk 288 0x8000000000000003e9bbfd0b8000000000000001f77660c180000000000000026fc7e020 <|
  consChunk 288 0x80000000000000003bc1cb208000000000000002bb1369ad80000000000000001cf16caf <|
  consChunk 288 0x8000000000948f5e14ff576d80000000007ec6081f6337bb7ffffffffffffffdfe1b0d67 <|
  consChunk 288 0x80000000005d7b703f247bf880000000006eeff6d65066bd8000000000898bfa00b3bd49 <|
  consChunk 288 0x80000000000705764249d0f78000000000410625db5ac266800000000051bdd5dab67260 <|
  consChunk 288 0x80000000001ac3f2b0670ab280000000002cbad7584435d080000000003809a55dbc162d <|
  consChunk 288 0x80000000002369bb64426f758000000000120e63e7e7327180000000000ff2c954ce152f <|
  consChunk 288 0x800000000002227ed36e53c780000000000fa3687d8e222580000000000c37a0c4f314ff <|
  consChunk 288 0x800000000006f3fc2c7b7ec9800000000005705d9a9d374a8000000000141e004feef04b <|
  consChunk 288 0x8000000000080b3fd2f7351580000000000367c9267300f080000000000e1ca045dfff36 <|
  consChunk 288 0x800000000000000004818f1d80000000000529c40b3113c08000000000034f588d9d15fb <|
  0x80000000000019ab7056ae6580000000000019ff7b57ec368000000000000000008e28cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `60` pass. -/
theorem node0060_first : firstCheck 60 node0060 = true := by
  cega

/-- The fields `13` to `24` of the node `60` pass. -/
theorem node0060_second : fieldsCheck 13 12 60 node0060 = true := by
  cega

/-- The stored value of the node `61`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0061 : ℕ :=
  consChunk 288 0x800000000000000ccd7240d6800000000000000d7577f4a87ffffffffffffff391295838 <|
  consChunk 288 0x8000000000000009d2166e647ffffffffffffff5774246897ffffffffffffff47ee70cf9 <|
  consChunk 288 0x7ffffffffffffff7f2710b6f8000000000000002dddff6de7ffffffffffffff745b9c296 <|
  consChunk 288 0x8000000000000004387cc2277ffffffffffffffa8ef4d17080000000000000072384dca9 <|
  consChunk 288 0x7ffffffffffffffc9d30805e8000000000000006633b7b1c8000000000000004512be135 <|
  consChunk 288 0x7ffffffffffffffb7253e67d7fffffffffffffff49c96ed67ffffffffffffffbd0ea09a9 <|
  consChunk 288 0x8000000000000003e1851ac88000000000000001dfe5f2c6800000000000000272ac8711 <|
  consChunk 288 0x80000000000000004fdfeae98000000000000002a4a1711a800000000000000033868842 <|
  consChunk 288 0x800000000098d9fd2686c53980000000008290f1a76bd3b07ffffffffffffffe1863d8eb <|
  consChunk 288 0x80000000005f6eb8715adf068000000000719efd1f5b32c080000000008d3e8bef360376 <|
  consChunk 288 0x8000000000071566040c43e4800000000041cd1607457d958000000000531d24c28be961 <|
  consChunk 288 0x80000000001a854f9a59016980000000002cad2c56cf7aec8000000000385a552fcda9cf <|
  consChunk 288 0x800000000023d31ec6f76dae800000000011b00202a3127780000000000fce1e861c2b61 <|
  consChunk 288 0x8000000000025b3dbb1b38b580000000000f4f2611289ec480000000000bebfd56f5af31 <|
  consChunk 288 0x800000000006d05ae71d20538000000000055755757de3238000000000137e56a05cb4fc <|
  consChunk 288 0x80000000000789044b66aadd800000000003aac5d291e2a080000000000d87071b496d74 <|
  consChunk 288 0x800000000000000004a4aed4800000000004ced2847d6d178000000000038cdccb05aae8 <|
  0x8000000000001a0a11fc16e88000000000001a5f6c553ac9800000000000000000907f28

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `61` pass. -/
theorem node0061_first : firstCheck 61 node0061 = true := by
  cega

/-- The fields `13` to `24` of the node `61` pass. -/
theorem node0061_second : fieldsCheck 13 12 61 node0061 = true := by
  cega

/-- The stored value of the node `62`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0062 : ℕ :=
  consChunk 288 0x800000000000000d28d68bf6800000000000000dd91272137ffffffffffffff333840234 <|
  consChunk 288 0x800000000000000a0b1d6b7f7ffffffffffffff534574ceb7ffffffffffffff430c90712 <|
  consChunk 288 0x7ffffffffffffff7d04935ea8000000000000002eb5bcc227ffffffffffffff718d1e13e <|
  consChunk 288 0x80000000000000044108c3a87ffffffffffffffa84d4540480000000000000073a76caf0 <|
  consChunk 288 0x7ffffffffffffffca5ab044b800000000000000683624ea680000000000000044ec28809 <|
  consChunk 288 0x7ffffffffffffffb7a98daed7fffffffffffffff36571c577ffffffffffffffbce594b82 <|
  consChunk 288 0x8000000000000003d781b3f88000000000000001c67d70d1800000000000000274bddeb2 <|
  consChunk 288 0x8000000000000000649de83380000000000000028c30b42d80000000000000004b04e500 <|
  consChunk 288 0x80000000009d313e864e55258000000000866946c52477297ffffffffffffffe347d9d82 <|
  consChunk 288 0x8000000000615c730b4b6e2f8000000000744dbf67e5e0b5800000000090f79c66690030 <|
  consChunk 288 0x80000000000723bfe848014780000000004287c18c3fc9458000000000547268cf3f611a <|
  consChunk 288 0x80000000001a3da26442234c80000000002c919ce72cc7748000000000389c8a50a73f65 <|
  consChunk 288 0x80000000002435ff13bc69a28000000000114c7dfc1bb97680000000000fa413c32553af <|
  consChunk 288 0x80000000000297a0bcfadf9980000000000ef5183523ea5c80000000000b9eaacbec2593 <|
  consChunk 288 0x800000000006b282c4c4e4918000000000053c489a485a77800000000012d9ddc02f9f66 <|
  consChunk 288 0x8000000000070a308703d0ae800000000003f2c359caf0ec80000000000cee53ec83f48e <|
  consChunk 288 0x800000000000000004c830328000000000047970a35b5594800000000003cdc2356319b2 <|
  0x8000000000001a6ca25daadd8000000000001ac34ae8cdbe80000000000000000092d53d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `62` pass. -/
theorem node0062_first : firstCheck 62 node0062 = true := by
  cega

/-- The fields `13` to `24` of the node `62` pass. -/
theorem node0062_second : fieldsCheck 13 12 62 node0062 = true := by
  cega

/-- The stored value of the node `63`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0063 : ℕ :=
  consChunk 288 0x800000000000000d851e93f6800000000000000e3dde2b837ffffffffffffff2d4a24fd8 <|
  consChunk 288 0x800000000000000a43e1d4597ffffffffffffff4f14cef587ffffffffffffff3e22b9d1a <|
  consChunk 288 0x7ffffffffffffff7af2bbc5c8000000000000002f88ec4127ffffffffffffff6ec892d36 <|
  consChunk 288 0x8000000000000004487e8b827ffffffffffffffa7c2ac3228000000000000007500aa779 <|
  consChunk 288 0x7ffffffffffffffcafcc6fc78000000000000006a2f1239f80000000000000044aa0c136 <|
  consChunk 288 0x7ffffffffffffffb84de654b7fffffffffffffff223198457ffffffffffffffbcd30f2bb <|
  consChunk 288 0x8000000000000003cbb27bb48000000000000001ab44bbea800000000000000275f5f8f4 <|
  consChunk 288 0x800000000000000079ed23e8800000000000000271c804608000000000000000636023c2 <|
  consChunk 288 0x8000000000a1951614760bf480000000008a4f184f033dfb7ffffffffffffffe525d8e05 <|
  consChunk 288 0x800000000063440858737e00800000000076fbc9ce035b68800000000094b6e65d5cad3d <|
  consChunk 288 0x800000000007306ed94c50bb80000000004335848e07229b800000000055bcf03a919682 <|
  consChunk 288 0x800000000019ecc424fa334780000000002c67c515b72ce5800000000038cfaf729f8b9d <|
  consChunk 288 0x800000000024924cc8523abd800000000010e3e6d42f201980000000000f74a4e02fc1a8 <|
  consChunk 288 0x800000000002d777eef5dc4c80000000000e958b510f1b4780000000000b4fc09346bd03 <|
  consChunk 288 0x8000000000069aa8be548ed38000000000051f535ebf8d7b800000000012312229d4ac01 <|
  consChunk 288 0x8000000000068f70f9c10f938000000000043f844a82ff7a80000000000c532bdbc0f46c <|
  consChunk 288 0x800000000000000004ec11758000000000042a1ee2c2530a80000000000411c5480cae44 <|
  0x8000000000001ad4251ac83c8000000000001b2c1aad8f10800000000000000000952b0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `63` pass. -/
theorem node0063_first : firstCheck 63 node0063 = true := by
  cega

/-- The fields `13` to `24` of the node `63` pass. -/
theorem node0063_second : fieldsCheck 13 12 63 node0063 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
