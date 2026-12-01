/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0920
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7456` to `7463` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7456` to `7463`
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

* `node7456` to `node7463`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7456_first`, `_second` to `node7463_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7456`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7456 : ℕ :=
  consChunk 288 0x7ffffffffffff6532b3687c67ffffffffffff35b575cb9548000000000000cd93e56c44a <|
  consChunk 288 0x7ffffffffffffbf847493e2f800000000000042f84ef534880000000000005f19690ff86 <|
  consChunk 288 0x80000000000002475db282727ffffffffffffed8c7c09003800000000000036798da4b2b <|
  consChunk 288 0x7fffffffffffff290d0b7fc68000000000000171b12ee55e7ffffffffffffe824c2ed6e3 <|
  consChunk 288 0x80000000000000d981f9803a80000000000000d419d707487ffffffffffffebba5dfca89 <|
  consChunk 288 0x800000000000003b32c610147fffffffffffff7895b077387fffffffffffffe229ffb869 <|
  consChunk 288 0x80000000000000186d1dee887fffffffffffff613f1d94fe80000000000000a2a792610b <|
  consChunk 288 0x8000000000000036a30a7d068000000000000004433bc87280000000000000c6c800351f <|
  consChunk 288 0x80000003ba3e31bcce067db18000000463499be87009578d7ffffffffffffff9f7e5523c <|
  consChunk 288 0x800000007cbce7a126143dd180000000e5d6ff1d10a7448b800000022cfe10a488e6b265 <|
  consChunk 288 0x8000000006975a7056f3aabe800000004047826473919d4e8000000065269d44c314727e <|
  consChunk 288 0x800000000c660d8a86665d9480000000127cf9af7e7b0a408000000021fa1e056843879b <|
  consChunk 288 0x8000000003fc1db43d7c07758000000007a98296311530cf8000000003fbda0f994cef5d <|
  consChunk 288 0x80000000032a84afbfa0281c80000000001cdb9b16f4457e8000000004c132e3d184dc37 <|
  consChunk 288 0x8000000002544175fa5a17e38000000001ea2128e7e7ba0580000000009e3c29cd6a15ff <|
  consChunk 288 0x800000000012e9207391ebcb8000000002c532d6ec1778dc80000000002d58d4a1b48ac9 <|
  consChunk 288 0x80000000000000065d8a5db580000000000b884f17e05f7f8000000000d006ffa436531c <|
  0x800000000009d448e11c2961800000000009d1a0225db7c08000000000000000137c0b96

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7456` pass. -/
theorem node7456_first : firstCheck 7456 node7456 = true := by
  cega

/-- The fields `13` to `24` of the node `7456` pass. -/
theorem node7456_second : fieldsCheck 13 12 7456 node7456 = true := by
  cega

/-- The stored value of the node `7457`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7457 : ℕ :=
  consChunk 288 0x7ffffffffffff663ac5dec617ffffffffffff3786dc577cd8000000000000cb4d3a40364 <|
  consChunk 288 0x7ffffffffffffc01482b33038000000000000428bc89e12a80000000000005ea38de36a9 <|
  consChunk 288 0x8000000000000245a8174ab87ffffffffffffeda56fea2148000000000000361d185830c <|
  consChunk 288 0x7fffffffffffff2b001050b0800000000000016d3e8568b37ffffffffffffe85163e7d5c <|
  consChunk 288 0x80000000000000da16f0270b80000000000000d27a23aae77ffffffffffffebd42c06faa <|
  consChunk 288 0x800000000000003a234ab0f37fffffffffffff792a4d08c17fffffffffffffe29a42613b <|
  consChunk 288 0x80000000000000189af36dd47fffffffffffff6453999d0180000000000000a0dc4ae6df <|
  consChunk 288 0x8000000000000038039096838000000000000003b2d04c9a80000000000000c66c3549bb <|
  consChunk 288 0x80000003bdb796d8857c3f6c800000046845bda165d3f1b37ffffffffffffffaae6c9442 <|
  consChunk 288 0x800000007d4fd220cd94b49780000000e74698edaaa704d8800000022fbdb9aca5ded511 <|
  consChunk 288 0x8000000006a25ca3f648579180000000409f33725c742c00800000006566f19aeebea8ea <|
  consChunk 288 0x800000000c667b3e59359c3880000000128a51026b1b24d780000000224104768d396d39 <|
  consChunk 288 0x80000000040128d9cb197f088000000007b9bc9a81d62e4f8000000003feef57302babaf <|
  consChunk 288 0x80000000032c22d04ed92b9d80000000001cb15bcbdaa3628000000004cf7a0212c3af03 <|
  consChunk 288 0x800000000250eefb7ec5e5918000000001ea8b0ab826f7f480000000009df7a4d92529d4 <|
  consChunk 288 0x8000000000130344ff8825878000000002ce25a0ecfbd6ea80000000002d8d6d785aa480 <|
  consChunk 288 0x80000000000000063f41911c80000000000b566a0a6cde0d8000000000d28885c97f68b4 <|
  0x800000000009d160cf01e8cf800000000009cec0d10364aa80000000000000001347a1e6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7457` pass. -/
theorem node7457_first : firstCheck 7457 node7457 = true := by
  cega

/-- The fields `13` to `24` of the node `7457` pass. -/
theorem node7457_second : fieldsCheck 13 12 7457 node7457 = true := by
  cega

/-- The stored value of the node `7458`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7458 : ℕ :=
  consChunk 288 0x7ffffffffffff67456dbde917ffffffffffff3958d5fa7168000000000000c908b20ffc7 <|
  consChunk 288 0x7ffffffffffffc0a4efc8a738000000000000421e3f08e4080000000000005e2b568c13d <|
  consChunk 288 0x8000000000000243df62cb4e7ffffffffffffedbef0146af800000000000035bf64fb381 <|
  consChunk 288 0x7fffffffffffff2cfaab2a058000000000000168ceafce147ffffffffffffe87dc23cc41 <|
  consChunk 288 0x80000000000000da9fa78f9d80000000000000d0d8ba82407ffffffffffffebef20062bf <|
  consChunk 288 0x8000000000000039217e61f57fffffffffffff79b93dfbb47fffffffffffffe30f03aa1e <|
  consChunk 288 0x8000000000000018ce0b73867fffffffffffff676546f457800000000000009f12a0ba92 <|
  consChunk 288 0x8000000000000039653c788f80000000000000032a9f76d980000000000000c5f891a1fc <|
  consChunk 288 0x80000003c13c990171115b84800000046d449a89fb80e9b37ffffffffffffffb685edd84 <|
  consChunk 288 0x800000007de5a25f761129f580000000e8baab88a1e0b2a2800000023284de2b851f8cba <|
  consChunk 288 0x8000000006ad7145206bea808000000040f7001f3c66e7f78000000065a8563e262cdb82 <|
  consChunk 288 0x800000000c66e12d35aed5f680000000129879ad527d2caa800000002288e41eaa49c445 <|
  consChunk 288 0x80000000040643f2cb1a262c8000000007c9d276cd20322d800000000401e222664da7a9 <|
  consChunk 288 0x80000000032dfed6f74dea4180000000001c8392be48f34c8000000004de06a3ca88b763 <|
  consChunk 288 0x80000000024d7bcacb7599b48000000001eaf281e00767ff80000000009dcd3187a49257 <|
  consChunk 288 0x80000000001323b7b69699778000000002d6fad64fa78d6380000000002dc70f48de5600 <|
  consChunk 288 0x8000000000000006218e8f9580000000000b2281707ae9c68000000000d53132c58ef0f1 <|
  0x800000000009ce6db91516f7800000000009cbd655fe5d1d80000000000000001313add0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7458` pass. -/
theorem node7458_first : firstCheck 7458 node7458 = true := by
  cega

/-- The fields `13` to `24` of the node `7458` pass. -/
theorem node7458_second : fieldsCheck 13 12 7458 node7458 = true := by
  cega

/-- The stored value of the node `7459`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7459 : ℕ :=
  consChunk 288 0x7ffffffffffff685297be8147ffffffffffff3b2b54783568000000000000c6c651f3fff <|
  consChunk 288 0x7ffffffffffffc135b319539800000000000041afbb2f77780000000000005db0d1078db <|
  consChunk 288 0x800000000000024203f3912d7ffffffffffffedd8f896f92800000000000035607ec208a <|
  consChunk 288 0x7fffffffffffff2efc6579808000000000000164622166907ffffffffffffe8a9dcaee9a <|
  consChunk 288 0x80000000000000db1c08578780000000000000cf35ab60a57ffffffffffffec0b3215f2f <|
  consChunk 288 0x80000000000000382d523b7e7fffffffffffff7a42bd6a557fffffffffffffe3880a26fa <|
  consChunk 288 0x8000000000000019060b691f7fffffffffffff6a73676405800000000000009d4a93a236 <|
  consChunk 288 0x800000000000003ac74615858000000000000002aacb303180000000000000c56d7ed862 <|
  consChunk 288 0x80000003c4cd28e57c47266a8000000472462887916fef237ffffffffffffffc254dfd13 <|
  consChunk 288 0x800000007e7e63b99c1cf1e380000000ea3347e7ba275a29800000023553904155ef1a07 <|
  consChunk 288 0x8000000006b8988369c3866880000000414eeca80af5408c8000000065ead70a2bddfdd7 <|
  consChunk 288 0x800000000c6744dc0a6042df8000000012a777aae9e8f7998000000022d1bedda24f92c6 <|
  consChunk 288 0x80000000040b6f275839831f8000000007d9c2996816d561800000000404b38485093ca6 <|
  consChunk 288 0x8000000003301967f2bf974a80000000001c5266b5e148068000000004ecd833fdfdefaa <|
  consChunk 288 0x800000000249eb9d8bf8a89e8000000001eb579bc02e35a280000000009dbcf0c5cdd933 <|
  consChunk 288 0x8000000000134a6d6fd74c788000000002dfaf884687b95b80000000002e05bc6c70ccc7 <|
  consChunk 288 0x8000000000000006046e33a180000000000aecf00b6098a18000000000d80163b91d3dd8 <|
  0x800000000009cb6fda06dfe4800000000009c8e0ecf33654800000000000000012e02e80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7459` pass. -/
theorem node7459_first : firstCheck 7459 node7459 = true := by
  cega

/-- The fields `13` to `24` of the node `7459` pass. -/
theorem node7459_second : fieldsCheck 13 12 7459 node7459 = true := by
  cega

/-- The stored value of the node `7460`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7460 : ℕ :=
  consChunk 288 0x7ffffffffffff696230b6baa7ffffffffffff3cfe498809a8000000000000c4861f34b59 <|
  consChunk 288 0x7ffffffffffffc1c6c3dc37380000000000004140460e06280000000000005d340b44738 <|
  consChunk 288 0x8000000000000240162a03ec7ffffffffffffedf385734e78000000000000350070e5719 <|
  consChunk 288 0x7fffffffffffff3104c8dea8800000000000015ff94cf68a7ffffffffffffe8d5b1e2151 <|
  consChunk 288 0x80000000000000db8bff0b8d80000000000000cd9104a22b7ffffffffffffec285a25aa3 <|
  consChunk 288 0x800000000000003746b586a47fffffffffffff7ac705d08e7fffffffffffffe4051ea9c2 <|
  consChunk 288 0x80000000000000194295e16b7fffffffffffff6d7d41237e800000000000009b8422ab4d <|
  consChunk 288 0x800000000000003c28e84fdf8000000000000002336ee65880000000000000c4cb6afe62 <|
  consChunk 288 0x80000003c8693b91f59f846180000004774a635969f4e90f7ffffffffffffffce4cd0e83 <|
  consChunk 288 0x800000007f1a21bd811f69bd80000000ebb07f5760c74dbf800000023829e482d984d01e <|
  consChunk 288 0x8000000006c3d29a329888c68000000041a6fe2004c6f9bf80000000662e80bcede6fe26 <|
  consChunk 288 0x800000000c67abf8184d2df88000000012b74ecb895790c780000000231b968d66eebc54 <|
  consChunk 288 0x800000000410aaa129dc86468000000007e98bad5d9cf2cb80000000040764bcf85f591f <|
  consChunk 288 0x800000000332731af2cc54ec80000000001c1e003f8c1e818000000004fbee0ff495ca36 <|
  consChunk 288 0x80000000024642416f790aae8000000001ebba6938c395c580000000009dc6eacb05e87f <|
  consChunk 288 0x8000000000137758a88509118000000002e840e2e1b5b52680000000002e497ad8485af8 <|
  consChunk 288 0x8000000000000005e7dd6ad480000000000ab61a3c7cf0c68000000000daf96c66612f50 <|
  0x800000000009c86796458931800000000009c5e0fb3cfbde800000000000000012ad2325

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7460` pass. -/
theorem node7460_first : firstCheck 7460 node7460 = true := by
  cega

/-- The fields `13` to `24` of the node `7460` pass. -/
theorem node7460_second : fieldsCheck 13 12 7460 node7460 = true := by
  cega

/-- The stored value of the node `7461`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7461 : ℕ :=
  consChunk 288 0x7ffffffffffff6a7426930167ffffffffffff3ed1a7bcabf8000000000000c2481e6990a <|
  consChunk 288 0x7ffffffffffffc2581a234c3800000000000040cfe7bae2e80000000000005cb5123837a <|
  consChunk 288 0x800000000000023e165aff0e7ffffffffffffee0e92e7ce18000000000000349f45caa9a <|
  consChunk 288 0x7fffffffffffff331365e4cb800000000000015b949ab75d7ffffffffffffe901411dfa9 <|
  consChunk 288 0x80000000000000dbef74c0f680000000000000cbead4c0bd7ffffffffffffec469085194 <|
  consChunk 288 0x80000000000000366d8f72a67fffffffffffff7b46553bbd7fffffffffffffe48607c5c4 <|
  consChunk 288 0x8000000000000019834ef43e7fffffffffffff708223e2ce8000000000000099bf4df0f2 <|
  consChunk 288 0x800000000000003d8960fe428000000000000001c4a3b78c80000000000000c412c6a7fd <|
  consChunk 288 0x80000003cc10bdbd9a575dba800000047c5140d8904db3bb7ffffffffffffffda66d7266 <|
  consChunk 288 0x800000007fb8e4a52342ffaa80000000ed325e284c508ddb800000023b07e85e809a91aa <|
  consChunk 288 0x8000000006cf1f98561cef308000000041ff3859be8f01fe8000000066735ded80c66354 <|
  consChunk 288 0x800000000c681bc30d5f85ec8000000012c801e65d3251d98000000023666bc1060a501c <|
  consChunk 288 0x800000000415f685f763c4ab8000000007f92c39f6cc1ba5800000000409f70163aff9be <|
  consChunk 288 0x8000000003350c5c8d10120d80000000001be68c892bc59780000000050b474e51014371 <|
  consChunk 288 0x8000000002428373477eed918000000001ec1afa5d09b67180000000009deb04a9e59bd7 <|
  consChunk 288 0x800000000013aa694074dd868000000002f0ac19cc637df480000000002e92550646b418 <|
  consChunk 288 0x8000000000000005cbd9355080000000000a7e6ead028c098000000000de198e566e96a2 <|
  0x800000000009c555658affe7800000000009c2d6f97be6c68000000000000000127a8aed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7461` pass. -/
theorem node7461_first : firstCheck 7461 node7461 = true := by
  cega

/-- The fields `13` to `24` of the node `7461` pass. -/
theorem node7461_second : fieldsCheck 13 12 7461 node7461 = true := by
  cega

/-- The stored value of the node `7462`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7462 : ℕ :=
  consChunk 288 0x7ffffffffffff6b8868fd5db7ffffffffffff40a5631c61d8000000000000c00c52e03dd <|
  consChunk 288 0x7ffffffffffffc2e9af84fc88000000000000405ea6c150e80000000000005c33f13c5fb <|
  consChunk 288 0x800000000000023c04c5d2f67ffffffffffffee2a1da86d98000000000000343d0663fd7 <|
  consChunk 288 0x7fffffffffffff3527d9277c80000000000001573460c3e47ffffffffffffe92c8ae28d1 <|
  consChunk 288 0x80000000000000dc4649797480000000000000ca432bd1bf7ffffffffffffec65ce51a8f <|
  consChunk 288 0x8000000000000035a1ba1e017fffffffffffff7bc0ef84a87fffffffffffffe50a8626ae <|
  consChunk 288 0x8000000000000019c7dfe4b67fffffffffffff73816ca1c18000000000000097fc183467 <|
  consChunk 288 0x800000000000003ee7f130f380000000000000015e83d86380000000000000c34403a048 <|
  consChunk 288 0x80000003cfc388cf5a6e63ed80000004815aa6741aaeeba07ffffffffffffffe69bc5719 <|
  consChunk 288 0x80000000805aae80d70ef42980000000eeb8e75dcc256277800000023ded99e3b2f26f94 <|
  consChunk 288 0x8000000006da7f30dea8acdf8000000042579c12141525e98000000066b97474f2d122df <|
  consChunk 288 0x800000000c689896d67fd3388000000012d9923bf714ed3c8000000023b23cc1b157d568 <|
  consChunk 288 0x80000000041b52f2662e3902800000000808a24c007d75f080000000040c6b4ca19e7d6b <|
  consChunk 288 0x800000000337e556c9ca7c9580000000001bac402c7fb3f480000000051ae290141f737f <|
  consChunk 288 0x80000000023eb2bf794057f88000000001ec795a8e1a718580000000009e28fbb288ae65 <|
  consChunk 288 0x800000000013e38a4ba61b768000000002f8ee57565b091c80000000002ee05a7076c971 <|
  consChunk 288 0x8000000000000005b05ea54780000000000a4665e4d62e9e8000000000e161f1cf07e6b1 <|
  0x800000000009c239b85c6817800000000009bfc3591513ac800000000000000012486503

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7462` pass. -/
theorem node7462_first : firstCheck 7462 node7462 = true := by
  cega

/-- The fields `13` to `24` of the node `7462` pass. -/
theorem node7462_second : fieldsCheck 13 12 7462 node7462 = true := by
  cega

/-- The stored value of the node `7463`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7463 : ℕ :=
  consChunk 288 0x7ffffffffffff6c9ee990a817ffffffffffff42797149f518000000000000bdd2be6c033 <|
  consChunk 288 0x7ffffffffffffc37b7f6233980000000000003fec87e24fd80000000000005bb0b1d5679 <|
  consChunk 288 0x8000000000000239e18fce1d7ffffffffffffee4622f9647800000000000033d9b9ec3b7 <|
  consChunk 288 0x7fffffffffffff3741cdca178000000000000152d8df8f5f7ffffffffffffe957912e474 <|
  consChunk 288 0x80000000000000dc9051827880000000000000c89a1c98787ffffffffffffec860dacb2b <|
  consChunk 288 0x8000000000000034e30009197fffffffffffff7c371f16d97fffffffffffffe5925288b2 <|
  consChunk 288 0x800000000000001a0ff94f937fffffffffffff767a87858980000000000000963a87efa7 <|
  consChunk 288 0x800000000000004043ddb2aa8000000000000001012c796780000000000000c25f948253 <|
  consChunk 288 0x80000003d3815c08b3115c9180000004866662390504222f7fffffffffffffff2e4166cd <|
  consChunk 288 0x8000000080ff79b1d00a06bb80000000f044124b7b619acd8000000240dae2b988b03437 <|
  consChunk 288 0x8000000006e5f09f1c32974e8000000042b025c3d61aeee5800000006700c3da8404fbed <|
  consChunk 288 0x800000000c69259c58e7493a8000000012ebff2cd389be4b8000000023ff050252861c3d <|
  consChunk 288 0x800000000420bff69c0bdb08800000000817eb3c2f4af7a780000000040ec23d7973419b <|
  consChunk 288 0x80000000033afde6011c59a780000000001b6f5930fdfc0f80000000052abde5a6d2ee80 <|
  consChunk 288 0x80000000023ad36e29f206428000000001ecd58dd740906580000000009e8067d46b14ec <|
  consChunk 288 0x800000000014229e8f5471bd80000000030104b21b3ace9080000000002f339f9455e633 <|
  consChunk 288 0x8000000000000005956ade8180000000000a0e80a713daab8000000000e4d2a1ce003b78 <|
  0x800000000009bf14d8015452800000000009bca66429dbbd80000000000000001216b094

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7463` pass. -/
theorem node7463_first : firstCheck 7463 node7463 = true := by
  cega

/-- The fields `13` to `24` of the node `7463` pass. -/
theorem node7463_second : fieldsCheck 13 12 7463 node7463 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
