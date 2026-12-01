/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0158
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1360` to `1367` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1360` to `1367`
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

* `node1360` to `node1367`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1360_first`, `_second` to `node1367_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1360`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1360 : ℕ :=
  consChunk 288 0x80000000000000022b153beb800000000000000bf2f094e67ffffffffffffff55b91be82 <|
  consChunk 288 0x8000000000000001c3fd7fdc7ffffffffffffffd967603d87ffffffffffffffcac37b0ff <|
  consChunk 288 0x7ffffffffffffffefb0b3d728000000000000000f480f9637ffffffffffffffe9d5ff951 <|
  consChunk 288 0x80000000000000007c61718d7fffffffffffffff7bca5c7a8000000000000000f9af0c41 <|
  consChunk 288 0x7fffffffffffffff9ab644d77fffffffffffffff9f102ff280000000000000007af4f316 <|
  consChunk 288 0x7fffffffffffffffe21fae13800000000000000071e8d8bf7ffffffffffffffffff4449a <|
  consChunk 288 0x7ffffffffffffffff149e27480000000000000004408fded7fffffffffffffffc4e67ae9 <|
  consChunk 288 0x7fffffffffffffffcd55b93d7ffffffffffffffff07067597fffffffffffffffb7bf2e65 <|
  consChunk 288 0x800000000000000094c0d6268000000000000000886fd34c7ffffffffffffffffe3a1aed <|
  consChunk 288 0x80000000000000004fe78a5c8000000000000000642c21ea800000000000000086c21c33 <|
  consChunk 288 0x800000000000000005cb759d800000000000000030aba69780000000000000004206426c <|
  consChunk 288 0x800000000000000011e203df80000000000000001c601db68000000000000000269969f0 <|
  consChunk 288 0x80000000000000000062e74e80000000000000000c8682d6800000000000000006a7c237 <|
  consChunk 288 0x800000000000000004086a75800000000000000001235dba8000000000000000097126b4 <|
  consChunk 288 0x80000000000000000493fb9780000000000000000087323c80000000000000000436ff54 <|
  consChunk 288 0x800000000000000000ec0568800000000000000002662de6800000000000000000d19531 <|
  consChunk 288 0x80000000000000013cab065380000000000000000095fb0580000000000000000131b76e <|
  0x800000000000000241ebaefb80000000000005639212fb5a800000000000000008ea9734

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1360` pass. -/
theorem node1360_first : firstCheck 1360 node1360 = true := by
  cega

/-- The fields `13` to `24` of the node `1360` pass. -/
theorem node1360_second : fieldsCheck 13 12 1360 node1360 = true := by
  cega

/-- The stored value of the node `1361`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1361 : ℕ :=
  consChunk 288 0x800000000000000221e7d5df800000000000000bc3c1cfe37ffffffffffffff5859d0622 <|
  consChunk 288 0x8000000000000001bc88e4007ffffffffffffffda0766bb37ffffffffffffffcb9d3309c <|
  consChunk 288 0x7ffffffffffffffeff800b5e8000000000000000f09ac8b17ffffffffffffffea3494e8d <|
  consChunk 288 0x80000000000000007a4634bb7fffffffffffffff7e26a1648000000000000000f57477da <|
  consChunk 288 0x7fffffffffffffff9c81f39d7fffffffffffffffa085a04e800000000000000078c96e73 <|
  consChunk 288 0x7fffffffffffffffe2c5b0d98000000000000000700a01a8800000000000000000124ae9 <|
  consChunk 288 0x7ffffffffffffffff16898d0800000000000000042d340e97fffffffffffffffc5c97194 <|
  consChunk 288 0x7fffffffffffffffce263db37ffffffffffffffff09215fe7fffffffffffffffb8f098b4 <|
  consChunk 288 0x800000000000000098251eba8000000000000000892590d87ffffffffffffffffe571e78 <|
  consChunk 288 0x80000000000000005909b04d80000000000000006c2746a880000000000000008ca86445 <|
  consChunk 288 0x800000000000000007000b5d800000000000000039fe551880000000000000004c2ca708 <|
  consChunk 288 0x8000000000000000174b3e2080000000000000002433575680000000000000002fd289c7 <|
  consChunk 288 0x80000000000000000044e68e800000000000000010a8a594800000000000000008db550c <|
  consChunk 288 0x8000000000000000047d761980000000000000000204590280000000000000000c577656 <|
  consChunk 288 0x800000000000000005ea92608000000000000000005be0538000000000000000063db4cf <|
  consChunk 288 0x8000000000000000019ff41b8000000000000000026b2c86800000000000000001863101 <|
  consChunk 288 0x800000000000000137dd65a38000000000000000010f644a800000000000000000fcc03b <|
  0x80000000000000029729c6798000000000000558ceda8120800000000000000008d8de78

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1361` pass. -/
theorem node1361_first : firstCheck 1361 node1361 = true := by
  cega

/-- The fields `13` to `24` of the node `1361` pass. -/
theorem node1361_second : fieldsCheck 13 12 1361 node1361 = true := by
  cega

/-- The stored value of the node `1362`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1362 : ℕ :=
  consChunk 288 0x80000000000000021968baa4800000000000000b95dd7d357ffffffffffffff5ae7b2c24 <|
  consChunk 288 0x8000000000000001b59f1a067ffffffffffffffda9db7e157ffffffffffffffcc6bc484e <|
  consChunk 288 0x7fffffffffffffff0387ff0f8000000000000000ece668c87ffffffffffffffea8ba448d <|
  consChunk 288 0x8000000000000000785bf5537fffffffffffffff80386fa08000000000000000f19acf52 <|
  consChunk 288 0x7fffffffffffffff9e17178c7fffffffffffffffa1f77df1800000000000000076ddd74b <|
  consChunk 288 0x7fffffffffffffffe345672780000000000000006e4c974d8000000000000000001a0eaf <|
  consChunk 288 0x7ffffffffffffffff19a1447800000000000000041c2a56a7fffffffffffffffc6aad649 <|
  consChunk 288 0x7fffffffffffffffceeb6c4b7ffffffffffffffff0c68d9d7fffffffffffffffba0baeba <|
  consChunk 288 0x800000000000000072e5bd9880000000000000006597de977ffffffffffffffffe63c8f5 <|
  consChunk 288 0x8000000000000000497a7bd48000000000000000566dd6f480000000000000006c85fecd <|
  consChunk 288 0x80000000000000000628cceb800000000000000032fe7775800000000000000040e4ef9a <|
  consChunk 288 0x800000000000000015d50fa18000000000000000214fa57480000000000000002aeea6a4 <|
  consChunk 288 0x80000000000000000019a9e180000000000000000fd5ab6380000000000000000862ace1 <|
  consChunk 288 0x800000000000000003b23b5f80000000000000000239eda680000000000000000b972438 <|
  consChunk 288 0x80000000000000000589c5928000000000000000001f577f80000000000000000650beef <|
  consChunk 288 0x800000000000000001ce1992800000000000000001cbef3d800000000000000001b76750 <|
  consChunk 288 0x800000000000000133233c698000000000000000012d605f8000000000000000008e7f88 <|
  0x8000000000000002a5135793800000000000054e24bd99f5800000000000000008c74d08

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1362` pass. -/
theorem node1362_first : firstCheck 1362 node1362 = true := by
  cega

/-- The fields `13` to `24` of the node `1362` pass. -/
theorem node1362_second : fieldsCheck 13 12 1362 node1362 = true := by
  cega

/-- The stored value of the node `1363`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1363 : ℕ :=
  consChunk 288 0x8000000000000002119faac6800000000000000b6949b1677ffffffffffffff5d6274426 <|
  consChunk 288 0x8000000000000001af4645ea7ffffffffffffffdb29ed9b57ffffffffffffffcd2ec029b <|
  consChunk 288 0x7fffffffffffffff071e0f1c8000000000000000e965ca707ffffffffffffffeadad5247 <|
  consChunk 288 0x800000000000000076a4d4e17fffffffffffffff81fc237a8000000000000000ee26b923 <|
  consChunk 288 0x7fffffffffffffff9f7301cb7fffffffffffffffa365f588800000000000000075357288 <|
  consChunk 288 0x7fffffffffffffffe39cc41380000000000000006cb20c288000000000000000000a70ca <|
  consChunk 288 0x7ffffffffffffffff1df5842800000000000000040d912a77fffffffffffffffc78ac5ec <|
  consChunk 288 0x7fffffffffffffffcfa4bdae7ffffffffffffffff10ee2857fffffffffffffffbb0f6ea6 <|
  consChunk 288 0x800000000000000043a41c4b80000000000000003b0042677ffffffffffffffffe5f36ce <|
  consChunk 288 0x80000000000000002e209a8e800000000000000034ea9ebc800000000000000040cdea09 <|
  consChunk 288 0x800000000000000003f64e728000000000000000218e2b3a800000000000000029914361 <|
  consChunk 288 0x80000000000000000ebf594380000000000000001622032e80000000000000001bfa2886 <|
  consChunk 288 0x80000000000000000004667880000000000000000ac3bb2a800000000000000005a4089e <|
  consChunk 288 0x8000000000000000024ed6cb80000000000000000198e222800000000000000007d47b9c <|
  consChunk 288 0x800000000000000003c4f32180000000000000000002ffbe80000000000000000463361d <|
  consChunk 288 0x8000000000000000015187298000000000000000010b69b78000000000000000013d4eda <|
  consChunk 288 0x80000000000000012e7c359d800000000000000000d790bc8000000000000000004187d1 <|
  0x80000000000000024ac1f7308000000000000543ad24aca8800000000000000008b5e277

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1363` pass. -/
theorem node1363_first : firstCheck 1363 node1363 = true := by
  cega

/-- The fields `13` to `24` of the node `1363` pass. -/
theorem node1363_second : fieldsCheck 13 12 1363 node1363 = true := by
  cega

/-- The stored value of the node `1364`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1364 : ℕ :=
  consChunk 288 0x80000000000000020a744a49800000000000000b3debbbef7ffffffffffffff5fcbaeac7 <|
  consChunk 288 0x8000000000000001a96b1ab57ffffffffffffffdbad503727ffffffffffffffcde785e55 <|
  consChunk 288 0x7fffffffffffffff0a5269308000000000000000e612df087ffffffffffffffeb2338760 <|
  consChunk 288 0x8000000000000000751987c87fffffffffffffff837d42788000000000000000eb0a2713 <|
  consChunk 288 0x7fffffffffffffffa09e10a57fffffffffffffffa4d0ab63800000000000000073c69755 <|
  consChunk 288 0x7fffffffffffffffe3d210ba80000000000000006b35c5537fffffffffffffffffe75fcc <|
  consChunk 288 0x7ffffffffffffffff234f01980000000000000004010e2097fffffffffffffffc868e851 <|
  consChunk 288 0x7fffffffffffffffd05392317ffffffffffffffff167a9457fffffffffffffffbbfef0df <|
  consChunk 288 0x800000000000000031674b5e80000000000000002c89edc97ffffffffffffffffe4c38a5 <|
  consChunk 288 0x80000000000000001db0a8f380000000000000002357d9c780000000000000002da0b486 <|
  consChunk 288 0x800000000000000002375ffc80000000000000001439b7f0800000000000000019930b3b <|
  consChunk 288 0x800000000000000007f02ed480000000000000000bf0869180000000000000000f505bbd <|
  consChunk 288 0x800000000000000000165df8800000000000000005ab3a95800000000000000002e5fd6f <|
  consChunk 288 0x80000000000000000179c60d800000000000000000a69e81800000000000000004308a46 <|
  consChunk 288 0x800000000000000002162c688000000000000000001df3fa8000000000000000020ebe50 <|
  consChunk 288 0x80000000000000000092022a800000000000000000c89f3e8000000000000000007ce926 <|
  consChunk 288 0x800000000000000129e7fdcd80000000000000000054c4ad8000000000000000005583c4 <|
  0x800000000000000251f7ec2f800000000000053956517194800000000000000008a49e5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1364` pass. -/
theorem node1364_first : firstCheck 1364 node1364 = true := by
  cega

/-- The fields `13` to `24` of the node `1364` pass. -/
theorem node1364_second : fieldsCheck 13 12 1364 node1364 = true := by
  cega

/-- The stored value of the node `1365`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1365 : ℕ :=
  consChunk 288 0x800000000000000203b3acd1800000000000000b138da80b7ffffffffffffff62268f4bf <|
  consChunk 288 0x8000000000000001a3e53ef87ffffffffffffffdc2a8c2f17ffffffffffffffce98f6058 <|
  consChunk 288 0x7fffffffffffffff0d46bd1b8000000000000000e2e0f3bc7ffffffffffffffeb670a72f <|
  consChunk 288 0x800000000000000073ab002e7fffffffffffffff84d3d4368000000000000000e8278e2e <|
  consChunk 288 0x7fffffffffffffffa1a9c27d7fffffffffffffffa636d68d8000000000000000727ce864 <|
  consChunk 288 0x7fffffffffffffffe3f27743800000000000000069ce267e7fffffffffffffffffb8ee1d <|
  consChunk 288 0x7ffffffffffffffff293bd8980000000000000003f5e2c637fffffffffffffffc944883a <|
  consChunk 288 0x7fffffffffffffffd0fae27c7ffffffffffffffff1c9c3527fffffffffffffffbce0b37a <|
  consChunk 288 0x80000000000000004b8fd3f180000000000000004672521b7ffffffffffffffffe30abb3 <|
  consChunk 288 0x800000000000000025fe7f418000000000000000307519728000000000000000431fd72b <|
  consChunk 288 0x8000000000000000025ce69e80000000000000001639987d80000000000000001e568a87 <|
  consChunk 288 0x80000000000000000716e53580000000000000000b3755b980000000000000000f71c4bc <|
  consChunk 288 0x80000000000000000040d274800000000000000004cc0f5b8000000000000000026fa8ca <|
  consChunk 288 0x800000000000000001e5b73a8000000000000000002b26c1800000000000000003b4cb42 <|
  consChunk 288 0x800000000000000001e64c248000000000000000005a2efa80000000000000000141d518 <|
  consChunk 288 0x8000000000000000002e4bfa8000000000000000013c14ee80000000000000000014d81b <|
  consChunk 288 0x80000000000000012566431480000000000000000010a08a800000000000000000bb03d5 <|
  0x800000000000000254706c81800000000000052f0ce304c080000000000000000893804a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1365` pass. -/
theorem node1365_first : firstCheck 1365 node1365 = true := by
  cega

/-- The fields `13` to `24` of the node `1365` pass. -/
theorem node1365_second : fieldsCheck 13 12 1365 node1365 = true := by
  cega

/-- The stored value of the node `1366`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1366 : ℕ :=
  consChunk 288 0x8000000000000001fd1b8b51800000000000000ae9e991147ffffffffffffff64772bbdf <|
  consChunk 288 0x80000000000000019e802dd57ffffffffffffffdca51c05e7ffffffffffffffcf46d0596 <|
  consChunk 288 0x7fffffffffffffff1026ccea8000000000000000dfbf77637ffffffffffffffeba93472f <|
  consChunk 288 0x80000000000000007245c00f7fffffffffffffff861f11268000000000000000e5586bf7 <|
  consChunk 288 0x7fffffffffffffffa2acd6fd7fffffffffffffffa79773018000000000000000713dd565 <|
  consChunk 288 0x7fffffffffffffffe40f16ad8000000000000000686eaf057fffffffffffffffff89868e <|
  consChunk 288 0x7ffffffffffffffff2f28ebd80000000000000003eb16c537fffffffffffffffca1cbefc <|
  consChunk 288 0x7fffffffffffffffd19e99047ffffffffffffffff22bf54b7fffffffffffffffbdbd2c58 <|
  consChunk 288 0x80000000000000007d137241800000000000000073dbbf977ffffffffffffffffe142be3 <|
  consChunk 288 0x80000000000000004088de25800000000000000051d01ce08000000000000000700d4c66 <|
  consChunk 288 0x80000000000000000449fef4800000000000000026280fba80000000000000003436fb3f <|
  consChunk 288 0x80000000000000000cfa32a5800000000000000014a7f95c80000000000000001c5b1db9 <|
  consChunk 288 0x80000000000000000061182e800000000000000008eb8147800000000000000004a7cd14 <|
  consChunk 288 0x8000000000000000033da3ab8000000000000000008c84f1800000000000000006d131f9 <|
  consChunk 288 0x80000000000000000362ac31800000000000000000868e73800000000000000002a859c1 <|
  consChunk 288 0x800000000000000000795c2380000000000000000208d54d8000000000000000005ae37a <|
  consChunk 288 0x800000000000000120f6b51b800000000000000000431f3a8000000000000000011fd8ef <|
  0x8000000000000002519aabf48000000000000524cb7149758000000000000000088287de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1366` pass. -/
theorem node1366_first : firstCheck 1366 node1366 = true := by
  cega

/-- The fields `13` to `24` of the node `1366` pass. -/
theorem node1366_second : fieldsCheck 13 12 1366 node1366 = true := by
  cega

/-- The stored value of the node `1367`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1367 : ℕ :=
  consChunk 288 0x8000000000000001f668a53c800000000000000ac0b8450b7ffffffffffffff66c1a6ab8 <|
  consChunk 288 0x800000000000000199069b6e7ffffffffffffffdd208794d7ffffffffffffffcff4e51c0 <|
  consChunk 288 0x7fffffffffffffff131ee90e8000000000000000dc9d8d2a7ffffffffffffffebecab162 <|
  consChunk 288 0x800000000000000070d615987fffffffffffffff877e95a28000000000000000e275a5a7 <|
  consChunk 288 0x7fffffffffffffffa3be5acc7fffffffffffffffa8f17fcc80000000000000006fee6431 <|
  consChunk 288 0x7fffffffffffffffe43945b28000000000000000670aafde7fffffffffffffffff63a551 <|
  consChunk 288 0x7ffffffffffffffff34821bf80000000000000003dfadfd47fffffffffffffffcaf0aa22 <|
  consChunk 288 0x7fffffffffffffffd242b95e7ffffffffffffffff284ecb27fffffffffffffffbe9cf33b <|
  consChunk 288 0x80000000000000009d8c1a6480000000000000008fbb9a0e7ffffffffffffffffdfe69e4 <|
  consChunk 288 0x800000000000000057b1099680000000000000006c33984a80000000000000008fc1ba2e <|
  consChunk 288 0x8000000000000000066a6dea80000000000000003712051e80000000000000004962abef <|
  consChunk 288 0x800000000000000014cea2b68000000000000000208e816b80000000000000002b7d7b41 <|
  consChunk 288 0x8000000000000000005ce38b80000000000000000eade243800000000000000007be832f <|
  consChunk 288 0x800000000000000004691e588000000000000000017ae8f680000000000000000afcf42d <|
  consChunk 288 0x8000000000000000055613658000000000000000007eed2b8000000000000000051d6971 <|
  consChunk 288 0x800000000000000001360f9e80000000000000000287d9b780000000000000000115876b <|
  consChunk 288 0x80000000000000011c990514800000000000000000c2a3c380000000000000000131fa42 <|
  0x80000000000000024a622099800000000000051a909d3d5e80000000000000000871b4b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1367` pass. -/
theorem node1367_first : firstCheck 1367 node1367 = true := by
  cega

/-- The fields `13` to `24` of the node `1367` pass. -/
theorem node1367_second : fieldsCheck 13 12 1367 node1367 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
