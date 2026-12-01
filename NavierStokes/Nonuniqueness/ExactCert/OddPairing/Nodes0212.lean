/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0200
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1696` to `1703` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1696` to `1703`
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

* `node1696` to `node1703`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1696_first`, `_second` to `node1703_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1696`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1696 : ℕ :=
  consChunk 288 0x80000000000000000220275580000000000000000c7e51497ffffffffffffffff4e131e9 <|
  consChunk 288 0x800000000000000001bdc8f47ffffffffffffffffd94c6977ffffffffffffffffca06997 <|
  consChunk 288 0x7fffffffffffffffff08a6dd800000000000000000f7c9107ffffffffffffffffea48488 <|
  consChunk 288 0x800000000000000000773bb07fffffffffffffffff8741e9800000000000000000efc723 <|
  consChunk 288 0x7fffffffffffffffffa2dfc47fffffffffffffffff98af1e80000000000000000071aaa8 <|
  consChunk 288 0x7fffffffffffffffffeb578480000000000000000070a4a380000000000000000006a0cc <|
  consChunk 288 0x7fffffffffffffffffea7ef58000000000000000003ea7837fffffffffffffffffc0d89b <|
  consChunk 288 0x7fffffffffffffffffcce5de7fffffffffffffffffe9ea0c7fffffffffffffffffb90dcc <|
  consChunk 288 0x80000000000000006a49f70080000000000000005ef71ee6800000000000000000032cdd <|
  consChunk 288 0x8000000000000000404a0a1180000000000000004d2f756b80000000000000006327fb72 <|
  consChunk 288 0x8000000000000000052fef1580000000000000002ad196d6800000000000000037a54d27 <|
  consChunk 288 0x800000000000000011a1b7d580000000000000001b52d97c800000000000000023bd5d07 <|
  consChunk 288 0x80000000000000000027177980000000000000000cb7c1bc800000000000000006c568d2 <|
  consChunk 288 0x8000000000000000033d6c0a800000000000000001a5b8dc8000000000000000095aecce <|
  consChunk 288 0x80000000000000000478a962800000000000000000333bb4800000000000000004e693c8 <|
  consChunk 288 0x800000000000000001532109800000000000000001ad7d01800000000000000001415c1a <|
  consChunk 288 0x8000000000000000014fd850800000000000000000dcd0f88000000000000000009fcb5a <|
  0x8000000000000212ef2c611d8000000000000059113342558000000000000001a3e9dbbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1696` pass. -/
theorem node1696_first : firstCheck 1696 node1696 = true := by
  cega

/-- The fields `13` to `24` of the node `1696` pass. -/
theorem node1696_second : fieldsCheck 13 12 1696 node1696 = true := by
  cega

/-- The stored value of the node `1697`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1697 : ℕ :=
  consChunk 288 0x80000000000000000221a31580000000000000000c4978617ffffffffffffffff50f965e <|
  consChunk 288 0x800000000000000001beaa4e7ffffffffffffffffd96e60b7ffffffffffffffffca6c4d4 <|
  consChunk 288 0x7fffffffffffffffff056015800000000000000000f5d3647ffffffffffffffffea2be31 <|
  consChunk 288 0x8000000000000000007888127fffffffffffffffff83c5c6800000000000000000f2394a <|
  consChunk 288 0x7fffffffffffffffffa06fc37fffffffffffffffff9b01b6800000000000000000746d87 <|
  consChunk 288 0x7fffffffffffffffffe879b180000000000000000070b62f800000000000000000047c3b <|
  consChunk 288 0x7fffffffffffffffffecb5008000000000000000004058787fffffffffffffffffc24f7e <|
  consChunk 288 0x7fffffffffffffffffcd2f377fffffffffffffffffec260b7fffffffffffffffffb8e846 <|
  consChunk 288 0x800000000000000029c33a62800000000000000024e8c7f580000000000000000001a8c8 <|
  consChunk 288 0x80000000000000001b8dfe5180000000000000001fe4a0c3800000000000000027bb72c0 <|
  consChunk 288 0x8000000000000000024b6fbe800000000000000013ada07080000000000000001881dc16 <|
  consChunk 288 0x8000000000000000086c2f6180000000000000000cb0bc748000000000000000101d05b4 <|
  consChunk 288 0x800000000000000000075d3d8000000000000000062107a3800000000000000003352e78 <|
  consChunk 288 0x80000000000000000160be38800000000000000000dee0b680000000000000000476a487 <|
  consChunk 288 0x80000000000000000228f2e180000000000000000008720980000000000000000271eeaa <|
  consChunk 288 0x800000000000000000b92721800000000000000000a6bc12800000000000000000abe9a5 <|
  consChunk 288 0x80000000000000000148f2a9800000000000000000743dbc80000000000000000030b20b <|
  0x80000000000001eebaf84ed5800000000000005835703fde8000000000000001a3a20cf4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1697` pass. -/
theorem node1697_first : firstCheck 1697 node1697 = true := by
  cega

/-- The fields `13` to `24` of the node `1697` pass. -/
theorem node1697_second : fieldsCheck 13 12 1697 node1697 = true := by
  cega

/-- The stored value of the node `1698`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1698 : ℕ :=
  consChunk 288 0x8000000000000000022a416780000000000000000c1ce75a7ffffffffffffffff536552e <|
  consChunk 288 0x800000000000000001c5341d7ffffffffffffffffd92fdad7ffffffffffffffffca68b3f <|
  consChunk 288 0x7ffffffffffffffffefd7015800000000000000000f5af627ffffffffffffffffe9bf73e <|
  consChunk 288 0x8000000000000000007be8db7fffffffffffffffff7cfcda800000000000000000f8cc58 <|
  consChunk 288 0x7fffffffffffffffff9b967d7fffffffffffffffff9d66178000000000000000007a0598 <|
  consChunk 288 0x7fffffffffffffffffe3cdee8000000000000000007220118000000000000000000142b3 <|
  consChunk 288 0x7fffffffffffffffffefde3e80000000000000000043b06a7fffffffffffffffffc3d710 <|
  consChunk 288 0x7fffffffffffffffffcd07b27fffffffffffffffffef57407fffffffffffffffffb7da71 <|
  consChunk 288 0x80000000000000000bbdb97b80000000000000000b06050d7fffffffffffffffffff59f7 <|
  consChunk 288 0x800000000000000007ced440800000000000000008b7b2e580000000000000000b09f620 <|
  consChunk 288 0x8000000000000000008860be800000000000000005f0c9bc800000000000000006dc7d83 <|
  consChunk 288 0x8000000000000000024a837a80000000000000000331b835800000000000000003d1617b <|
  consChunk 288 0x8000000000000000000497c1800000000000000001a25b99800000000000000000c74053 <|
  consChunk 288 0x800000000000000000605caf8000000000000000002fb49a80000000000000000131a3c9 <|
  consChunk 288 0x800000000000000000a212f980000000000000000005e3d98000000000000000009383a7 <|
  consChunk 288 0x80000000000000000030132d8000000000000000002fe88880000000000000000023a3ee <|
  consChunk 288 0x800000000000000001422cb080000000000000000016d06d80000000000000000013fdf0 <|
  0x80000000000001f2ce6e9b32800000000000005769dae4ef8000000000000001a313e124

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1698` pass. -/
theorem node1698_first : firstCheck 1698 node1698 = true := by
  cega

/-- The fields `13` to `24` of the node `1698` pass. -/
theorem node1698_second : fieldsCheck 13 12 1698 node1698 = true := by
  cega

/-- The stored value of the node `1699`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1699 : ℕ :=
  consChunk 288 0x800000000000000002356b3080000000000000000bf3edd37ffffffffffffffff559d18e <|
  consChunk 288 0x800000000000000001cdc4017ffffffffffffffffd8ce4347ffffffffffffffffca3df72 <|
  consChunk 288 0x7ffffffffffffffffef3ddee800000000000000000f6393c7ffffffffffffffffe9368cd <|
  consChunk 288 0x8000000000000000008003a37fffffffffffffffff750f0180000000000000000100d496 <|
  consChunk 288 0x7fffffffffffffffff95e6a87fffffffffffffffff9fca09800000000000000000809ab6 <|
  consChunk 288 0x7fffffffffffffffffde84d680000000000000000074055c7ffffffffffffffffffdad2c <|
  consChunk 288 0x7ffffffffffffffffff3577a800000000000000000479bb27fffffffffffffffffc56026 <|
  consChunk 288 0x7fffffffffffffffffccb6647ffffffffffffffffff2d97f7fffffffffffffffffb6795d <|
  consChunk 288 0x80000000000000002957f960800000000000000026fdfcae7ffffffffffffffffffcc6dc <|
  consChunk 288 0x800000000000000015a5decb80000000000000001b1125678000000000000000251802c3 <|
  consChunk 288 0x8000000000000000015c9c9c80000000000000000d343f158000000000000000118a2cc3 <|
  consChunk 288 0x800000000000000004636f47800000000000000006c7efea800000000000000009184616 <|
  consChunk 288 0x8000000000000000002116c180000000000000000301a9c18000000000000000018346b4 <|
  consChunk 288 0x800000000000000001133f2380000000000000000029f9048000000000000000024a8fc5 <|
  consChunk 288 0x8000000000000000012d8dc28000000000000000002dc404800000000000000000dae10e <|
  consChunk 288 0x8000000000000000002aacfe800000000000000000ac86ad80000000000000000019c7c6 <|
  consChunk 288 0x8000000000000000013b85e480000000000000000011ecf380000000000000000062313f <|
  0x80000000000001f41e7a004e800000000000005693dc6c5c8000000000000001a2be15bc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1699` pass. -/
theorem node1699_first : firstCheck 1699 node1699 = true := by
  cega

/-- The fields `13` to `24` of the node `1699` pass. -/
theorem node1699_second : fieldsCheck 13 12 1699 node1699 = true := by
  cega

/-- The stored value of the node `1700`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1700 : ℕ :=
  consChunk 288 0x8000000000000000023e206a80000000000000000bc96e5a7ffffffffffffffff57ed20f <|
  consChunk 288 0x800000000000000001d464537ffffffffffffffffd88c8567ffffffffffffffffca34391 <|
  consChunk 288 0x7ffffffffffffffffeebf59f800000000000000000f632bf7ffffffffffffffffe8c95f8 <|
  consChunk 288 0x800000000000000000835f8f7fffffffffffffffff6e55468000000000000000010768fa <|
  consChunk 288 0x7fffffffffffffffff9116f07fffffffffffffffffa219c0800000000000000000862a55 <|
  consChunk 288 0x7fffffffffffffffffd9ea2680000000000000000075756c7ffffffffffffffffffa84b7 <|
  consChunk 288 0x7ffffffffffffffffff66f408000000000000000004aedec7fffffffffffffffffc6da50 <|
  consChunk 288 0x7fffffffffffffffffcc88e27ffffffffffffffffff5fa257fffffffffffffffffb56783 <|
  consChunk 288 0x80000000000000006a9051b980000000000000006221793d7ffffffffffffffffffa81e1 <|
  consChunk 288 0x800000000000000039f800208000000000000000481e1a20800000000000000060cc1e81 <|
  consChunk 288 0x8000000000000000041b343f800000000000000023b9ca3880000000000000003000de66 <|
  consChunk 288 0x80000000000000000d11b0a180000000000000001498db6680000000000000001bb0d0ec <|
  consChunk 288 0x8000000000000000004582538000000000000000092c2a1f800000000000000004d43974 <|
  consChunk 288 0x800000000000000002e9688e800000000000000000d359ca800000000000000006e4bb8b <|
  consChunk 288 0x8000000000000000035eb1d98000000000000000005f7062800000000000000003115588 <|
  consChunk 288 0x800000000000000000aec3e0800000000000000001b788bf800000000000000000970a66 <|
  consChunk 288 0x80000000000000000134fdc880000000000000000069c993800000000000000000dbd103 <|
  0x80000000000001f723f17ec08000000000000055aed1e7088000000000000001a2b8d000

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1700` pass. -/
theorem node1700_first : firstCheck 1700 node1700 = true := by
  cega

/-- The fields `13` to `24` of the node `1700` pass. -/
theorem node1700_second : fieldsCheck 13 12 1700 node1700 = true := by
  cega

/-- The stored value of the node `1701`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1701 : ℕ :=
  consChunk 288 0x800000000000000002400f4c80000000000000000b98fb427ffffffffffffffff5a976bd <|
  consChunk 288 0x800000000000000001d5a9337ffffffffffffffffd8a474c7ffffffffffffffffca89da8 <|
  consChunk 288 0x7ffffffffffffffffee89000800000000000000000f488b37ffffffffffffffffe8a87ba <|
  consChunk 288 0x80000000000000000084b77f7fffffffffffffffff6ad6c08000000000000000010a05a9 <|
  consChunk 288 0x7fffffffffffffffff8ea2407fffffffffffffffffa4443380000000000000000088f7c6 <|
  consChunk 288 0x7fffffffffffffffffd71c5680000000000000000075a05f7ffffffffffffffffff87699 <|
  consChunk 288 0x7ffffffffffffffffff88c948000000000000000004ca37d7fffffffffffffffffc83775 <|
  consChunk 288 0x7fffffffffffffffffccc2557ffffffffffffffffff81f107fffffffffffffffffb53153 <|
  consChunk 288 0x800000000000000099ebc0c680000000000000008bf53ec67ffffffffffffffffff90971 <|
  consChunk 288 0x800000000000000057065cc480000000000000006aef9ca580000000000000008d32d6a7 <|
  consChunk 288 0x800000000000000006822ed280000000000000003716ef7f8000000000000000494e258f <|
  consChunk 288 0x80000000000000001539ba71800000000000000021502a9780000000000000002c555039 <|
  consChunk 288 0x8000000000000000005403e580000000000000000f151073800000000000000008019c3c <|
  consChunk 288 0x8000000000000000046188b0800000000000000001a08bd180000000000000000b3b36fc <|
  consChunk 288 0x8000000000000000056a95f8800000000000000000723919800000000000000005660104 <|
  consChunk 288 0x800000000000000001501b378000000000000000027607e180000000000000000134504c <|
  consChunk 288 0x8000000000000000012e93e0800000000000000000d5ee828000000000000000011d5f9f <|
  0x80000000000002090a9793db8000000000000054bb2b51b68000000000000001a304643b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1701` pass. -/
theorem node1701_first : firstCheck 1701 node1701 = true := by
  cega

/-- The fields `13` to `24` of the node `1701` pass. -/
theorem node1701_second : fieldsCheck 13 12 1701 node1701 = true := by
  cega

/-- The stored value of the node `1702`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1702 : ℕ :=
  consChunk 288 0x800000000000000002387ffc80000000000000000b5fc77a7ffffffffffffffff5dc58c4 <|
  consChunk 288 0x800000000000000001cf6b397ffffffffffffffffd93a7b07ffffffffffffffffcb6630e <|
  consChunk 288 0x7ffffffffffffffffeeb7760800000000000000000f08d777ffffffffffffffffe8f274e <|
  consChunk 288 0x800000000000000000833f5d7fffffffffffffffff6bd9e9800000000000000001071539 <|
  consChunk 288 0x7fffffffffffffffff8f76fe7fffffffffffffffffa63ec480000000000000000087eb0a <|
  consChunk 288 0x7fffffffffffffffffd6cf838000000000000000007403617ffffffffffffffffff7ef60 <|
  consChunk 288 0x7ffffffffffffffffff94f938000000000000000004c18f37fffffffffffffffffc96ed8 <|
  consChunk 288 0x7fffffffffffffffffcd8d2d7ffffffffffffffffff8e7807fffffffffffffffffb62f44 <|
  consChunk 288 0x8000000000000000906e1d378000000000000000820ceed87ffffffffffffffffff8ad03 <|
  consChunk 288 0x800000000000000054e341bc800000000000000066d9880c800000000000000085be3f7e <|
  consChunk 288 0x800000000000000006967c7680000000000000003758b4468000000000000000489acb5c <|
  consChunk 288 0x80000000000000001622b0ed80000000000000002272a55180000000000000002d4db963 <|
  consChunk 288 0x80000000000000000040c25a80000000000000000fdd561a8000000000000000086cdd48 <|
  consChunk 288 0x80000000000000000445d883800000000000000001e8308a80000000000000000bbac0f8 <|
  consChunk 288 0x800000000000000005a185a180000000000000000056c26d800000000000000005ecbf0b <|
  consChunk 288 0x800000000000000001899b818000000000000000024b37d58000000000000000016fc227 <|
  consChunk 288 0x8000000000000000012847b6800000000000000000fd08be800000000000000000f107c3 <|
  0x8000000000000220e0be24678000000000000053bdbc811e8000000000000001a38b7ba9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1702` pass. -/
theorem node1702_first : firstCheck 1702 node1702 = true := by
  cega

/-- The fields `13` to `24` of the node `1702` pass. -/
theorem node1702_second : fieldsCheck 13 12 1702 node1702 = true := by
  cega

/-- The stored value of the node `1703`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1703 : ℕ :=
  consChunk 288 0x80000000000000000226e28880000000000000000b1d38347ffffffffffffffff6180365 <|
  consChunk 288 0x800000000000000001c137f57ffffffffffffffffda562a37ffffffffffffffffccd180c <|
  consChunk 288 0x7ffffffffffffffffef50a00800000000000000000ea1c717ffffffffffffffffe9ada5b <|
  consChunk 288 0x8000000000000000007ecdbd7fffffffffffffffff71a1f6800000000000000000fe4373 <|
  consChunk 288 0x7fffffffffffffffff93c65d7fffffffffffffffffa8077380000000000000000082c9f4 <|
  consChunk 288 0x7fffffffffffffffffd928aa8000000000000000007083617ffffffffffffffffff904b4 <|
  consChunk 288 0x7ffffffffffffffffff8a507800000000000000000492c5d7fffffffffffffffffca7ee2 <|
  consChunk 288 0x7fffffffffffffffffcef2767ffffffffffffffffff83fdb7fffffffffffffffffb873c8 <|
  consChunk 288 0x800000000000000055b593c080000000000000004c63bcdf7ffffffffffffffffff97ce2 <|
  consChunk 288 0x80000000000000003529733e80000000000000003f11afed80000000000000005061d983 <|
  consChunk 288 0x8000000000000000044603fb80000000000000002428bb0b80000000000000002e578fa8 <|
  consChunk 288 0x80000000000000000f0152268000000000000000170289c980000000000000001dbf39ac <|
  consChunk 288 0x8000000000000000001b96dd80000000000000000ad80ae5800000000000000005ba52a4 <|
  consChunk 288 0x800000000000000002ab59f28000000000000000016ea240800000000000000007f47522 <|
  consChunk 288 0x800000000000000003d2f0988000000000000000002399968000000000000000043427e2 <|
  consChunk 288 0x8000000000000000012b28d780000000000000000159866480000000000000000117fc50 <|
  consChunk 288 0x8000000000000000012218d5800000000000000000bea8af8000000000000000007adc23 <|
  0x80000000000002018565ded18000000000000052c5731c2c8000000000000001a4048e77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1703` pass. -/
theorem node1703_first : firstCheck 1703 node1703 = true := by
  cega

/-- The fields `13` to `24` of the node `1703` pass. -/
theorem node1703_second : fieldsCheck 13 12 1703 node1703 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
