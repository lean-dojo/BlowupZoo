/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0112
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `992` to `999` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `992` to `999`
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

* `node0992` to `node0999`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0992_first`, `_second` to `node0999_first`, `_second`: the two tests of a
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

/-- The stored value of the node `992`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0992 : ℕ :=
  consChunk 288 0x80000000000048643605ac1d8000000000010ae2d52331da7ffffffffffedab60cd90cd9 <|
  consChunk 288 0x800000000000206ced6b92ef7fffffffffffb6eaa3d8ec9f7fffffffffffbe42032a1977 <|
  consChunk 288 0x7fffffffffffeb480c5c47668000000000000f9f766b07667fffffffffffd35134b0a94c <|
  consChunk 288 0x800000000000036b874bca6d7ffffffffffff1b531f8aad78000000000001b12c08b7c60 <|
  consChunk 288 0x7ffffffffffff4c0c2ce87287ffffffffffff8348121015c8000000000000fb0b61491c9 <|
  consChunk 288 0x7ffffffffffffc78afb86a7c800000000000082feadcf51680000000000003d111b9c805 <|
  consChunk 288 0x7ffffffffffffb993dafce4b80000000000009cf6eaf3cd87ffffffffffffb0691430ef3 <|
  consChunk 288 0x7ffffffffffff7cdfbe794917fffffffffffffcae4d803a67ffffffffffffc3724ce1b60 <|
  consChunk 288 0x8000000000da5046998868a2800000000132b1e1619e3c767ffffffffffffea33e51fdd0 <|
  consChunk 288 0x80000000003a3fd5b513c3d880000000004ffb49fb0ed9ef80000000006cabaeeda75750 <|
  consChunk 288 0x80000000001eefb6c2c3ff5c800000000024dfe0b028e966800000000026e2e7f7825a25 <|
  consChunk 288 0x800000000005fbb51adad64b8000000000033285fce4fa9d8000000000069b0b580dfe2d <|
  consChunk 288 0x800000000002b087680175df80000000000b98ba6ecdb08780000000003885074a9e50d7 <|
  consChunk 288 0x800000000003f8d9e7d9cb40800000000012628b96bf7c5f800000000000de0a3f51a809 <|
  consChunk 288 0x8000000000040e7707e538ab8000000000022a57fa9c74b180000000000429dbe7fbfd56 <|
  consChunk 288 0x8000000000136cdbd6b4fc58800000000003a5c1f8943b0f80000000001443b9cafad85c <|
  consChunk 288 0x8000000000001e63f95f548b80000000000c64639bd2f279800000000003c0bb8e33b8db <|
  0x8000000000007bb84e108a4580000000000322da6887a20c8000000000000004f711a699

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `992` pass. -/
theorem node0992_first : firstCheck 992 node0992 = true := by
  cega

/-- The fields `13` to `24` of the node `992` pass. -/
theorem node0992_second : fieldsCheck 13 12 992 node0992 = true := by
  cega

/-- The stored value of the node `993`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0993 : ℕ :=
  consChunk 288 0x80000000000045b086a3dbac8000000000010203276b0a5f7ffffffffffee5131908ba6e <|
  consChunk 288 0x8000000000001f633d72005e7fffffffffffb98f010ec1c47fffffffffffc05491ee32fe <|
  consChunk 288 0x7fffffffffffec0c28488c828000000000000f259f8bf2db7fffffffffffd4e1d334a897 <|
  consChunk 288 0x800000000000037a2076d4de7ffffffffffff26ecdba79b48000000000001a4432bc5ac2 <|
  consChunk 288 0x7ffffffffffff55e0021f2537ffffffffffff86eb5d6d4bb8000000000000f49925a7ce2 <|
  consChunk 288 0x7ffffffffffffc6e130712c78000000000000802d9fc40fb80000000000003a982e225b3 <|
  consChunk 288 0x7ffffffffffffbcae90210c4800000000000094547c6d5b67ffffffffffffb27fcfc3e2f <|
  consChunk 288 0x7ffffffffffff8327a4f4d427fffffffffffffda94d554367ffffffffffffc373b676d34 <|
  consChunk 288 0x8000000000d1e5e6f7f14dd88000000001278121e12c5cde7ffffffffffffec328613349 <|
  consChunk 288 0x8000000000382a9a1a6765d380000000004cd8a7f7be3c2980000000006851ac6ec1c00e <|
  consChunk 288 0x80000000001dc114365533ba8000000000240ca2fa40bd33800000000025beeb21eec14b <|
  consChunk 288 0x80000000000569c91737da828000000000035ef073ee46d1800000000006a5ae0944ac33 <|
  consChunk 288 0x8000000000028bab8ebd1cb280000000000bcb401e0eeba6800000000035d1a69056b3b0 <|
  consChunk 288 0x800000000003a6a85ee41049800000000011b883640c7fd5800000000000a3e228adef20 <|
  consChunk 288 0x8000000000037f88bfcf11bd800000000002064c2435c2a1800000000004424a0d3a343a <|
  consChunk 288 0x800000000012ec774c723e1080000000000347529546e6de800000000013573b0ccdcac7 <|
  consChunk 288 0x8000000000001d5903d8d49480000000000c3d6daa706a598000000000036c064a669209 <|
  0x8000000000007958c76d09188000000000030f3999033fd38000000000000004d6f70bcf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `993` pass. -/
theorem node0993_first : firstCheck 993 node0993 = true := by
  cega

/-- The fields `13` to `24` of the node `993` pass. -/
theorem node0993_second : fieldsCheck 13 12 993 node0993 = true := by
  cega

/-- The stored value of the node `994`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0994 : ℕ :=
  consChunk 288 0x800000000000430db09b7fbb800000000000f94086625b857ffffffffffeef3ca3c82791 <|
  consChunk 288 0x8000000000001e5c077803877fffffffffffbc25249adbdd7fffffffffffc26322773500 <|
  consChunk 288 0x7fffffffffffeccb9f63e43c8000000000000eab77e847af7fffffffffffd66b01758b3d <|
  consChunk 288 0x8000000000000384fe80dfe47ffffffffffff32034cafaa0800000000000197614c92a33 <|
  consChunk 288 0x7ffffffffffff5f3fc785d7c7ffffffffffff8a8bb30b1fb8000000000000ee0f20c0631 <|
  consChunk 288 0x7ffffffffffffc6731bfc20580000000000007d4b108db678000000000000382a8960fc3 <|
  consChunk 288 0x7ffffffffffffbfb9e4778a380000000000008c10aac8bdc7ffffffffffffb4995de6db5 <|
  consChunk 288 0x7ffffffffffff893dbe806997fffffffffffffe8603eafc67ffffffffffffc395749510d <|
  consChunk 288 0x8000000000c9aaaac66d696a80000000011c8c179085d8bf7ffffffffffffee111dd497d <|
  consChunk 288 0x8000000000361a87cce5753e800000000049c42e1063426980000000006411b8485f8a1d <|
  consChunk 288 0x80000000001c9e075194d6b0800000000023326a0caa5305800000000024976c1a0955fd <|
  consChunk 288 0x800000000004e8d5329e2a1d800000000003888ea9d95d6d800000000006ab187e945ba9 <|
  consChunk 288 0x80000000000268135df65b1d80000000000bf63cfb174ec9800000000033320853c2561d <|
  consChunk 288 0x80000000000358d3a9ae26bf8000000000110eb66d3f8e34800000000000764d1ff009da <|
  consChunk 288 0x800000000002fe82a15e7eab800000000001e3e4c7675b498000000000045b96f4f1986a <|
  consChunk 288 0x80000000001267d20c80ab0b800000000002ee9b814d142f8000000000126d22e21ea8d7 <|
  consChunk 288 0x8000000000001c5261b5298580000000000c1210d5d6a1898000000000031af6f524099b <|
  0x80000000000076f7f37d946b800000000002fbe6191c876b8000000000000004b76d40bc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `994` pass. -/
theorem node0994_first : firstCheck 994 node0994 = true := by
  cega

/-- The fields `13` to `24` of the node `994` pass. -/
theorem node0994_second : fieldsCheck 13 12 994 node0994 = true := by
  cega

/-- The stored value of the node `995`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0995 : ℕ :=
  consChunk 288 0x800000000000407c33ebfdab800000000000f09e8451bcdc7ffffffffffef92fd27f11ce <|
  consChunk 288 0x8000000000001d57b66cd5cc7fffffffffffbeac5a8df4b87fffffffffffc46caff41076 <|
  consChunk 288 0x7fffffffffffed8666987dd48000000000000e315e2038c57fffffffffffd7ec34b1309c <|
  consChunk 288 0x800000000000038c54e762757ffffffffffff3c9a701931480000000000018a903ef8682 <|
  consChunk 288 0x7ffffffffffff682ecd68c017ffffffffffff8e271b197f68000000000000e775550a9d8 <|
  consChunk 288 0x7ffffffffffffc63b8c22c4c80000000000007a59cefff7e800000000000035ca0b67633 <|
  consChunk 288 0x7ffffffffffffc2b3acc6a298000000000000842a56902197ffffffffffffb6b45713f1b <|
  consChunk 288 0x7ffffffffffff8f2072c44d37ffffffffffffff4734a7d617ffffffffffffc3d5f6a3263 <|
  consChunk 288 0x8000000000c1a26b94a5ec84800000000111d807d1c91e307ffffffffffffefd0c49082f <|
  consChunk 288 0x80000000003411720b415868800000000046bfde1238e29f80000000005fedd77dad900e <|
  consChunk 288 0x80000000001b8655da0adb1180000000002252a953acfb1b8000000000236e006aba5691 <|
  consChunk 288 0x800000000004776ac30ceec6800000000003af1f3b8c60a7800000000006ab91a0cfb807 <|
  consChunk 288 0x80000000000245cc00ae5d5480000000000c19994a57cf87800000000030a7659bdd6b21 <|
  consChunk 288 0x8000000000030f6928387bc880000000001065d52c7fc167800000000000541279e6b69a <|
  consChunk 288 0x8000000000028ae9c599368f800000000001c3289f093d058000000000047527a2658903 <|
  consChunk 288 0x800000000011dfae3f711ef98000000000029bc05c1e2c19800000000011866a3fdb26ab <|
  consChunk 288 0x8000000000001b506c9e34fb80000000000be2ae86bd644e800000000002cde56eb395ac <|
  0x800000000000749737a45b53800000000002e8e4563e4cb48000000000000004987b4ccf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `995` pass. -/
theorem node0995_first : firstCheck 995 node0995 = true := by
  cega

/-- The fields `13` to `24` of the node `995` pass. -/
theorem node0995_second : fieldsCheck 13 12 995 node0995 = true := by
  cega

/-- The stored value of the node `996`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0996 : ℕ :=
  consChunk 288 0x8000000000003dfc80c6d485800000000000e8209953a9747fffffffffff02e9faaca786 <|
  consChunk 288 0x8000000000001c56b87a16967fffffffffffc123ff84812c7fffffffffffc67037002c39 <|
  consChunk 288 0x7fffffffffffee3c6f53388c8000000000000db7b02bfbb67fffffffffffd964ef0a92f6 <|
  consChunk 288 0x80000000000003905d51c9927ffffffffffff46b63ad3c8f80000000000017dd949a7034 <|
  consChunk 288 0x7ffffffffffff70b0799cebd7ffffffffffff91bb98133408000000000000e0d34b910a8 <|
  consChunk 288 0x7ffffffffffffc6356d6eae08000000000000775cc9fdb1d800000000000033783d23117 <|
  consChunk 288 0x7ffffffffffffc59a1c0a95a80000000000007ca00631fba7ffffffffffffb8cf4b262dd <|
  consChunk 288 0x7ffffffffffff94ce992ba1c7ffffffffffffffef77ae0d77ffffffffffffc43362cbc7f <|
  consChunk 288 0x8000000000b9d0b7d35a535e800000000107693408710e277fffffffffffff172acb1608 <|
  consChunk 288 0x80000000003210e02b36a65f800000000043cd9a684cc8d080000000005be791926d4312 <|
  consChunk 288 0x80000000001a79c09db8ce6b8000000000216eb10ad7fb478000000000224433fb6a3c3f <|
  consChunk 288 0x8000000000041428f87f4b5c800000000003d26dbe392e8a800000000006a7705f55bdbe <|
  consChunk 288 0x80000000000224df1381777280000000000c3555febb8f6980000000002e32b956b23608 <|
  consChunk 288 0x800000000002ca6b94d76cd380000000000fbe82461010938000000000003c005d7a21e8 <|
  consChunk 288 0x800000000002242a9c4da74e800000000001a41a8181c10a8000000000048e7144017c2d <|
  consChunk 288 0x80000000001154c904343dd08000000000024ed192dd78b7800000000010a3f08fd3756f <|
  consChunk 288 0x8000000000001a537a410de980000000000bafa6c072d83c8000000000028514638f3f43 <|
  0x8000000000007237e38527b5800000000002d6389342adee80000000000000047a260ec8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `996` pass. -/
theorem node0996_first : firstCheck 996 node0996 = true := by
  cega

/-- The fields `13` to `24` of the node `996` pass. -/
theorem node0996_second : fieldsCheck 13 12 996 node0996 = true := by
  cega

/-- The stored value of the node `997`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0997 : ℕ :=
  consChunk 288 0x8000000000003b8ef592e9cf800000000000dfca144febf97fffffffffff0c68ad27e64d <|
  consChunk 288 0x8000000000001b597bc9c0e27fffffffffffc38b82ccddb17fffffffffffc86cbabe98c7 <|
  consChunk 288 0x7fffffffffffeeeda958218b8000000000000d3ec9a56f8c7fffffffffffdad4c08fc9e3 <|
  consChunk 288 0x800000000000039155a930ae7ffffffffffff505a9c24bd1800000000000171451214136 <|
  consChunk 288 0x7ffffffffffff78c8432961a7ffffffffffff954731b48be8000000000000da30084c464 <|
  consChunk 288 0x7ffffffffffffc65bd83225b80000000000007456fcec575800000000000031365aaef46 <|
  consChunk 288 0x7ffffffffffffc86bbc079ff8000000000000756ff2241887ffffffffffffbae8c96940d <|
  consChunk 288 0x7ffffffffffff9a476f932a98000000000000008136cdc177ffffffffffffc4abaa0c2bc <|
  consChunk 288 0x8000000000b238bb4cfcac9f8000000000fd42edcebb535f7fffffffffffff2f81a882c3 <|
  consChunk 288 0x8000000000301a161aa982ca800000000040ef1a9391cdc980000000005800004bf52ebe <|
  consChunk 288 0x8000000000197803e1d4921380000000002087b0d5d719338000000000211b81171c94aa <|
  consChunk 288 0x800000000003bdbfdbf44350800000000003f252204138a78000000000069f1773601699 <|
  consChunk 288 0x8000000000020552e1315db380000000000c4989f65d46c380000000002bd4c2ab64cc83 <|
  consChunk 288 0x80000000000289d3d5cd352e80000000000f1951ca2152a18000000000002cefd483399e <|
  consChunk 288 0x800000000001c99e5ea5b37d80000000000186b9b69c6ce3800000000004a6f96f6749a4 <|
  consChunk 288 0x800000000010c7d9042a920280000000000207cdefd2270380000000000fc67b46dc6008 <|
  consChunk 288 0x800000000000195bdae9945580000000000b7957f5f85f1180000000000240b2aaa46b1c <|
  0x8000000000006fdb329e6f77800000000002c3e69838cf7480000000000000045c72ac73

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `997` pass. -/
theorem node0997_first : firstCheck 997 node0997 = true := by
  cega

/-- The fields `13` to `24` of the node `997` pass. -/
theorem node0997_second : fieldsCheck 13 12 997 node0997 = true := by
  cega

/-- The stored value of the node `998`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0998 : ℕ :=
  consChunk 288 0x8000000000003933dd3eaa83800000000000d79e0e2b371d7fffffffffff15a9bf8ca6ba <|
  consChunk 288 0x8000000000001a606ba0d1307fffffffffffc5e2682f07237fffffffffffca614951c479 <|
  consChunk 288 0x7fffffffffffef9a04743da18000000000000cc70245cd957fffffffffffdc3b4807cf40 <|
  consChunk 288 0x800000000000038f7e5274a47ffffffffffff598b813c32e800000000000164db8c2e451 <|
  consChunk 288 0x7ffffffffffff8079af334ff7ffffffffffff98c7feac53b8000000000000d392019ce3e <|
  consChunk 288 0x7ffffffffffffc6aa1b568168000000000000714b5e0bc2b80000000000002f055c459a1 <|
  consChunk 288 0x7ffffffffffffcb2764efede80000000000006e9810033ac7ffffffffffffbcff67d0a3d <|
  consChunk 288 0x7ffffffffffff9f8a90d6eb6800000000000000feabd5f5b7ffffffffffffc53c9ab7a73 <|
  consChunk 288 0x8000000000aadd1f80c2c2568000000000f367b5cffd07967fffffffffffff4625d0a1bf <|
  consChunk 288 0x80000000002e2e20b73dd1e480000000003e25dbcd90222780000000005437e571c89958 <|
  consChunk 288 0x80000000001880d7472db2ca80000000001f9ebd473a142680000000001ff54643d0873e <|
  consChunk 288 0x80000000000372f1ed1a74108000000000040eb12e583d6a80000000000692eff400cff5 <|
  consChunk 288 0x800000000001e72aa52016a380000000000c565fad39e09f8000000000298e07ccab3ff1 <|
  consChunk 288 0x8000000000024d91d7bb606980000000000e76c8b4b643a780000000000025c7e6a8e586 <|
  consChunk 288 0x8000000000017a904ab3ab318000000000016b0250c5f3c2800000000004be56056a3a89 <|
  consChunk 288 0x800000000010398d213bb1f5800000000001c6a43e54e73180000000000eeeb5dfdbcb2a <|
  consChunk 288 0x8000000000001869d856fbf580000000000b401f104e755680000000000200dcef1615c2 <|
  0x8000000000006d824de3bf96800000000002b1f178b5fa2d80000000000000043f64899d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `998` pass. -/
theorem node0998_first : firstCheck 998 node0998 = true := by
  cega

/-- The fields `13` to `24` of the node `998` pass. -/
theorem node0998_second : fieldsCheck 13 12 998 node0998 = true := by
  cega

/-- The stored value of the node `999`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0999 : ℕ :=
  consChunk 288 0x80000000000036eb6e17986a800000000000cf9f5f30b9a57fffffffffff1eab537b4519 <|
  consChunk 288 0x800000000000196bede7c6b17fffffffffffc8284935a20b7fffffffffffcc4cffa324b9 <|
  consChunk 288 0x7ffffffffffff04171ef95028000000000000c50aca27b997fffffffffffdd98337c1f26 <|
  consChunk 288 0x800000000000038b189d20497ffffffffffff624cd831239800000000000158a3ee1bac5 <|
  consChunk 288 0x7ffffffffffff87c84e6dd0d7ffffffffffff9c3c2ce04a38000000000000ccff1ac9a55 <|
  consChunk 288 0x7ffffffffffffc71bc490dee80000000000006e3ccf53f7080000000000002ce5ff07dc6 <|
  consChunk 288 0x7ffffffffffffcdcc34cd6db800000000000068161cb73187ffffffffffffbf11c9353c6 <|
  consChunk 288 0x7ffffffffffffa497eb864aa80000000000000169e062a6e7ffffffffffffc5e3f0cf05d <|
  consChunk 288 0x8000000000a3bfec7a7c02798000000000e9d95fd19c162b7fffffffffffff5b2c7d8bb8 <|
  consChunk 288 0x80000000002c4de347d5754480000000003b7311cd1c59068000000000508fc25be7de4f <|
  consChunk 288 0x80000000001793ed6dbd177e80000000001eb4d69fd7624380000000001ed2bc04590afa <|
  consChunk 288 0x80000000000332948fd1fab6800000000004277db9567a3f80000000000683639197c659 <|
  consChunk 288 0x800000000001ca66d2432cae80000000000c5c1355e5bd3a8000000000275ed96990f06a <|
  consChunk 288 0x800000000002158d7d976e6d80000000000dd75cb32e058a800000000000257fb0db121d <|
  consChunk 288 0x8000000000013642641d726b80000000000150ed88ce2ca3800000000004d42ce3483837 <|
  consChunk 288 0x80000000000faa8b49744e358000000000018b350a927f4080000000000e1d323bdbd475 <|
  consChunk 288 0x800000000000177db4cb4ce080000000000b045778f79e87800000000001c59f8646f05d <|
  0x8000000000006b2e430ce08a800000000002a05bff2b623c800000000000000422ff1a3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `999` pass. -/
theorem node0999_first : firstCheck 999 node0999 = true := by
  cega

/-- The fields `13` to `24` of the node `999` pass. -/
theorem node0999_second : fieldsCheck 13 12 999 node0999 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
