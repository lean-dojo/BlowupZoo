/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0650
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5296` to `5303` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5296` to `5303`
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

* `node5296` to `node5303`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5296_first`, `_second` to `node5303_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5296`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5296 : ℕ :=
  consChunk 288 0x800000000000000887d40af68000000000000025036548467fffffffffffffb7f5327f51 <|
  consChunk 288 0x8000000000000005da59491d7ffffffffffffff72e23014d7ffffffffffffff51fae0711 <|
  consChunk 288 0x7ffffffffffffffcadcc9e9a8000000000000003fb5a2a8d7ffffffffffffffb373391d4 <|
  consChunk 288 0x8000000000000001bc3e297d7ffffffffffffffe5187726d800000000000000382cb6658 <|
  consChunk 288 0x7ffffffffffffffea92483627ffffffffffffffeb0a66cc78000000000000001b3574e5d <|
  consChunk 288 0x7fffffffffffffff9702359d8000000000000001914960e8800000000000000001e9b991 <|
  consChunk 288 0x7fffffffffffffffc4e8bc658000000000000000ec3fab417fffffffffffffff3c4ea95e <|
  consChunk 288 0x7fffffffffffffff5581fb217fffffffffffffffcdf840907fffffffffffffff021aa0e8 <|
  consChunk 288 0x800000000009992a3fe85f94800000000155e936852152927ffffffffffffffff5a70a20 <|
  consChunk 288 0x800000000000061acab8182f800000000000551228891c2a800000000000376a72f9e35d <|
  consChunk 288 0x80000000000018a54d5655f280000000000003549d46f30d8000000000001306aee5f688 <|
  consChunk 288 0x8000000000000288316cef73800000000000007a98a9ee56800000000000092e15816e2b <|
  consChunk 288 0x800000000000003811c488a0800000000000002b7c18ca9c800000000000000edb922c1d <|
  consChunk 288 0x8000000000000021898f0bd080000000000000029db4d7ef80000000000000a0b87ad5b7 <|
  consChunk 288 0x800000000000001ea3b6f33b8000000000000051c5a58dd18000000000000005ab9b48c6 <|
  consChunk 288 0x80000000000000081d76edcc8000000000000011f0d31cb1800000000000000f2415ece5 <|
  consChunk 288 0x8000000000000004687b27b98000000000000003fd6b995e800000000000002992a86a0e <|
  0x800000000000b8b597f096d98000000000004bd9b35a6d2480000000000000003a54566b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5296` pass. -/
theorem node5296_first : firstCheck 5296 node5296 = true := by
  cega

/-- The fields `13` to `24` of the node `5296` pass. -/
theorem node5296_second : fieldsCheck 13 12 5296 node5296 = true := by
  cega

/-- The stored value of the node `5297`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5297 : ℕ :=
  consChunk 288 0x80000000000000086485c2e080000000000000246002c4937fffffffffffffb8fbbf805c <|
  consChunk 288 0x8000000000000005c098a0a77ffffffffffffff753a315ba7ffffffffffffff54f433efb <|
  consChunk 288 0x7ffffffffffffffcbcb630468000000000000003eb16c38e7ffffffffffffffb4c27089b <|
  consChunk 288 0x8000000000000001b4a42b157ffffffffffffffe5934f3868000000000000003737f00f6 <|
  consChunk 288 0x7ffffffffffffffeaf2cacc37ffffffffffffffeb624f80f8000000000000001abc56a65 <|
  consChunk 288 0x7fffffffffffffff9903579980000000000000018a7ef9ff80000000000000000214fdb8 <|
  consChunk 288 0x7fffffffffffffffc5ae48578000000000000000e81c521f7fffffffffffffff3f8a1839 <|
  consChunk 288 0x7fffffffffffffff5865118c7fffffffffffffffcea8a7337fffffffffffffff06683f15 <|
  consChunk 288 0x800000000009845ba7585dca800000000153ac218630617e7ffffffffffffffff5efced7 <|
  consChunk 288 0x8000000000000612c3ba33ce8000000000005411c8a57ea78000000000003743b7b5f487 <|
  consChunk 288 0x8000000000001884dc9908ae80000000000003464d8ec2bf80000000000012c3a4f4b1db <|
  consChunk 288 0x800000000000027fb24e30a880000000000000793a1ff1428000000000000911022d8f8a <|
  consChunk 288 0x8000000000000036e98e922c800000000000002abd459846800000000000000ea4c85bd1 <|
  consChunk 288 0x8000000000000020da91a13a80000000000000029c084de8800000000000009e46761b46 <|
  consChunk 288 0x800000000000001e1e8a4a6380000000000000508e39ce8880000000000000059db95911 <|
  consChunk 288 0x8000000000000008027962a6800000000000001192366d61800000000000000f1c153f39 <|
  consChunk 288 0x800000000000000455d760908000000000000003f223b6dd8000000000000028f00be235 <|
  0x800000000000b85e594aaa428000000000004b864b23a8ae80000000000000003a129d42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5297` pass. -/
theorem node5297_first : firstCheck 5297 node5297 = true := by
  cega

/-- The fields `13` to `24` of the node `5297` pass. -/
theorem node5297_second : fieldsCheck 13 12 5297 node5297 = true := by
  cega

/-- The stored value of the node `5298`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5298 : ℕ :=
  consChunk 288 0x800000000000000842bfec488000000000000023c098ca567fffffffffffffb9fd681ceb <|
  consChunk 288 0x8000000000000005a80b175c7ffffffffffffff777b2b3e07ffffffffffffff57d25bf9e <|
  consChunk 288 0x7ffffffffffffffccabd00798000000000000003db55454f7ffffffffffffffb60137e81 <|
  consChunk 288 0x8000000000000001ad72c3987ffffffffffffffe604dffcc80000000000000036501d741 <|
  consChunk 288 0x7ffffffffffffffeb4c705397ffffffffffffffebb8e71688000000000000001a4b523ab <|
  consChunk 288 0x7fffffffffffffff9abdcc2c8000000000000001840074f9800000000000000002199eca <|
  consChunk 288 0x7fffffffffffffffc691d3c88000000000000000e443b2e47fffffffffffffff42ba3883 <|
  consChunk 288 0x7fffffffffffffff5b2d26a57fffffffffffffffcf772d377fffffffffffffff0a83bfc2 <|
  consChunk 288 0x8000000000096fa3e305918180000000015173d15e5008787ffffffffffffffff61bbc0a <|
  consChunk 288 0x800000000000060abe3f195b800000000000530f07a6c955800000000000371ebffb2ea7 <|
  consChunk 288 0x800000000000186517c212eb80000000000003372fb0c1ef800000000000127f03de7eab <|
  consChunk 288 0x8000000000000276ba6b523d8000000000000077afa63d4580000000000008f2d970acc1 <|
  consChunk 288 0x8000000000000035c8e4182f8000000000000029ddbe631f800000000000000e6242d1dc <|
  consChunk 288 0x800000000000002020b0106a800000000000000299762727800000000000009ba3c4921f <|
  consChunk 288 0x800000000000001d8945a4e6800000000000004f5cfe79fa800000000000000586350099 <|
  consChunk 288 0x8000000000000007eaffc57180000000000000112e381f13800000000000000f107d4259 <|
  consChunk 288 0x8000000000000004438942898000000000000003e8bd4cf080000000000000284b4badae <|
  0x800000000000b80758e17aff8000000000004b33644c6244800000000000000039d14dbe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5298` pass. -/
theorem node5298_first : firstCheck 5298 node5298 = true := by
  cega

/-- The fields `13` to `24` of the node `5298` pass. -/
theorem node5298_second : fieldsCheck 13 12 5298 node5298 = true := by
  cega

/-- The stored value of the node `5299`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5299 : ℕ :=
  consChunk 288 0x80000000000000082283dd078000000000000023251e03547fffffffffffffbafa39d61d <|
  consChunk 288 0x800000000000000590b1d2bd7ffffffffffffff79a51573e7ffffffffffffff5a9552194 <|
  consChunk 288 0x7ffffffffffffffcd7e007338000000000000003cc15c1247ffffffffffffffb72f7830d <|
  consChunk 288 0x8000000000000001a6aa181a7ffffffffffffffe66d19bb3800000000000000357556f84 <|
  consChunk 288 0x7ffffffffffffffeb9f2c8a37ffffffffffffffec0e34dc580000000000000019e27da98 <|
  consChunk 288 0x7fffffffffffffff9c30b72c80000000000000017dce0bd9800000000000000001f760af <|
  consChunk 288 0x7fffffffffffffffc793b6a38000000000000000e0b685237fffffffffffffff45df4871 <|
  consChunk 288 0x7fffffffffffffff5dda0d267fffffffffffffffd064496d7fffffffffffffff0e6ce9d4 <|
  consChunk 288 0x8000000000095afea4ed38b880000000014f4052021841677ffffffffffffffff62a7ad3 <|
  consChunk 288 0x800000000000060293ff7d358000000000005208faec2e8880000000000036fb694be6b4 <|
  consChunk 288 0x800000000000184610c1ca1b800000000000032713e0f83e80000000000012385af45eb9 <|
  consChunk 288 0x800000000000026d30f5f05b8000000000000075eb37442e80000000000008d35d8947bc <|
  consChunk 288 0x8000000000000034b04634128000000000000028d5ed6f26800000000000000e11062a07 <|
  consChunk 288 0x800000000000001f5944131e800000000000000295fd46778000000000000098c61dd78f <|
  consChunk 288 0x800000000000001ce06dcb5b800000000000004e32aaaaa08000000000000005633c5f99 <|
  consChunk 288 0x8000000000000007d7b212b18000000000000010c3c91b06800000000000000f00df9352 <|
  consChunk 288 0x8000000000000004318f1ada8000000000000003e17e2e4e8000000000000027a3d5e029 <|
  0x800000000000b7b0b5a2d7b58000000000004ae11469083180000000000000003990555e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5299` pass. -/
theorem node5299_first : firstCheck 5299 node5299 = true := by
  cega

/-- The fields `13` to `24` of the node `5299` pass. -/
theorem node5299_second : fieldsCheck 13 12 5299 node5299 = true := by
  cega

/-- The stored value of the node `5300`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5300 : ℕ :=
  consChunk 288 0x8000000000000008039dce0a80000000000000228d52faca7fffffffffffffbbf27484c0 <|
  consChunk 288 0x80000000000000057a63e7407ffffffffffffff7bbaaffa87ffffffffffffff5d400e143 <|
  consChunk 288 0x7ffffffffffffffce441599c8000000000000003bd4b14f07ffffffffffffffb84f70a73 <|
  consChunk 288 0x8000000000000001a03aca907ffffffffffffffe6cd7f61980000000000000034a5c6ab7 <|
  consChunk 288 0x7ffffffffffffffebec184bf7ffffffffffffffec6231b25800000000000000198099388 <|
  consChunk 288 0x7fffffffffffffff9d68fd0a800000000000000177ddf0b1800000000000000001b65e19 <|
  consChunk 288 0x7fffffffffffffffc8ace6f88000000000000000dd69004b7fffffffffffffff48f8bb7f <|
  consChunk 288 0x7fffffffffffffff606eb3777fffffffffffffffd16907bc7fffffffffffffff122a5734 <|
  consChunk 288 0x800000000009466fc8dc71ad80000000014d1188c1921ada7ffffffffffffffff621d8b8 <|
  consChunk 288 0x80000000000005fa3931e8ba80000000000051004b08a05480000000000036d946e139f9 <|
  consChunk 288 0x8000000000001827b7bb1d4880000000000003161829317580000000000011eff26e5af5 <|
  consChunk 288 0x800000000000026328c252648000000000000073f2c6697380000000000008b2bb45fc5e <|
  consChunk 288 0x80000000000000339fa809ae8000000000000027aabdfb0c800000000000000db3022e43 <|
  consChunk 288 0x800000000000001e85d16b2c8000000000000002925418488000000000000095b4bd6ad5 <|
  consChunk 288 0x800000000000001c26566d31800000000000004d0f6ec7c5800000000000000536cffb48 <|
  consChunk 288 0x8000000000000007c8c7815d800000000000001053bf0450800000000000000eee173f14 <|
  consChunk 288 0x80000000000000041fe7403d8000000000000003dc81f51d8000000000000026fa2f5f7b <|
  0x800000000000b75a456213288000000000004a8f3b6647988000000000000000394fcae3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5300` pass. -/
theorem node5300_first : firstCheck 5300 node5300 = true := by
  cega

/-- The fields `13` to `24` of the node `5300` pass. -/
theorem node5300_second : fieldsCheck 13 12 5300 node5300 = true := by
  cega

/-- The stored value of the node `5301`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5301 : ℕ :=
  consChunk 288 0x8000000000000007e5b013878000000000000021f8cd2a737fffffffffffffbce67fa848 <|
  consChunk 288 0x800000000000000564d7349b7ffffffffffffff7dc0ed5877ffffffffffffff5fd7e7442 <|
  consChunk 288 0x7ffffffffffffffcf01ea8458000000000000003aedda1c17ffffffffffffffb965398d9 <|
  consChunk 288 0x80000000000000019a0957957ffffffffffffffe728d04cc80000000000000033de0f539 <|
  consChunk 288 0x7ffffffffffffffec35331af7ffffffffffffffecb4cb738800000000000000192356729 <|
  consChunk 288 0x7fffffffffffffff9e7e58078000000000000001721e6ae7800000000000000001652eda <|
  consChunk 288 0x7fffffffffffffffc9d0993c8000000000000000da457aec7fffffffffffffff4c056bac <|
  consChunk 288 0x7fffffffffffffff62f0863a7fffffffffffffffd278a49d7fffffffffffffff15c806b9 <|
  consChunk 288 0x800000000009320221b1429180000000014ae738848d35e47ffffffffffffffff60c746f <|
  consChunk 288 0x80000000000005f1b1837c958000000000004ff6f644e59c80000000000036b7a53721b1 <|
  consChunk 288 0x8000000000001809ddc39d108000000000000304980fea5180000000000011a6ac960132 <|
  consChunk 288 0x8000000000000258d7ad40578000000000000071d90dc1a6800000000000089176d83dcc <|
  consChunk 288 0x8000000000000032966c80b2800000000000002669c07701800000000000000d4d33bc5b <|
  consChunk 288 0x800000000000001dab0067fd80000000000000028f65ccd88000000000000092848b709e <|
  consChunk 288 0x800000000000001b61a078b5800000000000004bf2e56fea8000000000000005053ef333 <|
  consChunk 288 0x8000000000000007bdb554f5800000000000000fe051c263800000000000000ed9d04198 <|
  consChunk 288 0x80000000000000040e9012bb8000000000000003d982d98880000000000000264fba8cad <|
  0x800000000000b703f32d77e08000000000004a3dc6f8bbac8000000000000000390fba80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5301` pass. -/
theorem node5301_first : firstCheck 5301 node5301 = true := by
  cega

/-- The fields `13` to `24` of the node `5301` pass. -/
theorem node5301_second : fieldsCheck 13 12 5301 node5301 = true := by
  cega

/-- The stored value of the node `5302`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5302 : ℕ :=
  consChunk 288 0x8000000000000007c847384d8000000000000021670b3cfe7fffffffffffffbdd6d73dd3 <|
  consChunk 288 0x80000000000000054fb04dd77ffffffffffffff7fbde57497ffffffffffffff626374cbc <|
  consChunk 288 0x7ffffffffffffffcfbc3e3458000000000000003a0b03d437ffffffffffffffba75e277d <|
  consChunk 288 0x800000000000000193f407237ffffffffffffffe7826f055800000000000000331a0684c <|
  consChunk 288 0x7ffffffffffffffec7cf3c737ffffffffffffffed05eaa9880000000000000018c7d8a1a <|
  consChunk 288 0x7fffffffffffffff9f8e215d80000000000000016c79a28180000000000000000115aedf <|
  consChunk 288 0x7fffffffffffffffcaef18498000000000000000d73122337fffffffffffffff4f03eabc <|
  consChunk 288 0x7fffffffffffffff65664b167fffffffffffffffd38363877fffffffffffffff1954c907 <|
  consChunk 288 0x8000000000091dc4dd1649a2800000000148c10d70ea019c7ffffffffffffffff5f76591 <|
  consChunk 288 0x80000000000005e9080deaab8000000000004eefd38741f38000000000003695aa2c2063 <|
  consChunk 288 0x80000000000017ec3e94b1c380000000000002f311cc3767800000000000115dcaa08caf <|
  consChunk 288 0x800000000000024e86fa4259800000000000006fb48a36c7800000000000087047c3abc5 <|
  consChunk 288 0x80000000000000319395a922800000000000002523a6707e800000000000000ce53ca466 <|
  consChunk 288 0x800000000000001ccf3e620180000000000000028da4087d800000000000008f5190f1c4 <|
  consChunk 288 0x800000000000001a9ae8dc3d800000000000004adc3f6b038000000000000004d307f65f <|
  consChunk 288 0x8000000000000007b4ebfe6e800000000000000f6c9076f6800000000000000ec5c5dabe <|
  consChunk 288 0x8000000000000003fd87fb808000000000000003d7a5312b8000000000000025a67f1ba2 <|
  0x800000000000b6adb714eaeb80000000000049ecb1cd897e800000000000000038d0266a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5302` pass. -/
theorem node5302_first : firstCheck 5302 node5302 = true := by
  cega

/-- The fields `13` to `24` of the node `5302` pass. -/
theorem node5302_second : fieldsCheck 13 12 5302 node5302 = true := by
  cega

/-- The stored value of the node `5303`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5303 : ℕ :=
  consChunk 288 0x8000000000000007aaf28b158000000000000020d78e0a837fffffffffffffbec3f45b04 <|
  consChunk 288 0x80000000000000053a95e9a27ffffffffffffff81b78c77f7ffffffffffffff64e92c48a <|
  consChunk 288 0x7ffffffffffffffd077af76b800000000000000392a646597ffffffffffffffbb865e1b6 <|
  consChunk 288 0x80000000000000018dda20957ffffffffffffffe7dda6c8c800000000000000325598a62 <|
  consChunk 288 0x7ffffffffffffffecc5c0cb77ffffffffffffffed557949b800000000000000186b52587 <|
  consChunk 288 0x7fffffffffffffffa0b4f53e800000000000000166da42de800000000000000000d91bce <|
  consChunk 288 0x7fffffffffffffffcbf9347f8000000000000000d411bee07fffffffffffffff51f2e180 <|
  consChunk 288 0x7fffffffffffffff67d6b4927fffffffffffffffd479ffcb7fffffffffffffff1cdf1a11 <|
  consChunk 288 0x80000000000909c8156bbeb88000000001469ead6330a63b7ffffffffffffffff5ef63ba <|
  consChunk 288 0x80000000000005e05078941e8000000000004dedf5b17b8680000000000036728dce1c24 <|
  consChunk 288 0x80000000000017ce8f93abb980000000000002e20b598b228000000000001116a755f2d9 <|
  consChunk 288 0x800000000000024482b7f191800000000000006d9a43a339800000000000084ff058c25b <|
  consChunk 288 0x8000000000000030960cfe9e8000000000000023e837162d800000000000000c7ffa905f <|
  consChunk 288 0x800000000000001bf989323680000000000000028cb97cd8800000000000008c388b927f <|
  consChunk 288 0x8000000000000019dacbfeb28000000000000049ca8c700d8000000000000004a384be02 <|
  consChunk 288 0x8000000000000007ac02c3cf800000000000000efbef944c800000000000000eb334ce2c <|
  consChunk 288 0x8000000000000003eccd6ca18000000000000003d5897a66800000000000002500e7a213 <|
  0x800000000000b6578e9c65c9800000000000499bfa9db63f800000000000000038910dcc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5303` pass. -/
theorem node5303_first : firstCheck 5303 node5303 = true := by
  cega

/-- The fields `13` to `24` of the node `5303` pass. -/
theorem node5303_second : fieldsCheck 13 12 5303 node5303 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
