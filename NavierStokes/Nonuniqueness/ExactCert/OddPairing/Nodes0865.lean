/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0853
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6920` to `6927` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6920` to `6927`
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

* `node6920` to `node6927`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6920_first`, `_second` to `node6927_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6920`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6920 : ℕ :=
  consChunk 288 0x7ffffffffffffdb01e32c0377ffffffffffff8c81c0c6cd880000000000000999e72b9c8 <|
  consChunk 288 0x7ffffffffffffdd2456e1d96800000000000014343f6f9a8800000000000036fedd1ce43 <|
  consChunk 288 0x8000000000000118b9cd5f377ffffffffffffec4e790a889800000000000009dbf08462f <|
  consChunk 288 0x7fffffffffffff17749f82ac8000000000000061f74349817fffffffffffff5187b2417b <|
  consChunk 288 0x8000000000000068215adb79800000000000006bb80436757fffffffffffffe75326e9dd <|
  consChunk 288 0x7fffffffffffffed8e2325277fffffffffffff9326d507468000000000000042a19018a6 <|
  consChunk 288 0x7fffffffffffffe0ee40dca07fffffffffffffc3176ecb418000000000000044494848be <|
  consChunk 288 0x80000000000000283149246d8000000000000036a251de35800000000000003f43070d8e <|
  consChunk 288 0x800000001097b49e03107fcd800000000311469471589bf4800000000000001e1e880a5d <|
  consChunk 288 0x8000000001d42cf1b1b3bb8f8000000002e9143fdb70723c8000000005017cba034adc36 <|
  consChunk 288 0x8000000000226258e43526228000000000ad9c99e714e292800000000127569efe632a16 <|
  consChunk 288 0x800000000024acbc76155aff8000000000444183ed289d6580000000006b15d79e0d5042 <|
  consChunk 288 0x80000000000a1091b2e8711d80000000001c9dc05be9a4b280000000000c14d7a4a94137 <|
  consChunk 288 0x80000000000dc4e10ce0ef2080000000000289af5745fbe180000000000d5f531f0c2a22 <|
  consChunk 288 0x800000000004285e7556bd66800000000005388e19c5045a800000000004e72768deb726 <|
  consChunk 288 0x8000000000014b2e8e6e24128000000000081162a7d34a5080000000000193d4f7cae676 <|
  consChunk 288 0x8000000000000081678a1268800000000001858a2a4932c08000000000025b40b5994152 <|
  0x800000000001aa2a6eb6d7768000000000015a26e186522680000000000000006d11b45f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6920` pass. -/
theorem node6920_first : firstCheck 6920 node6920 = true := by
  cega

/-- The fields `13` to `24` of the node `6920` pass. -/
theorem node6920_second : fieldsCheck 13 12 6920 node6920 = true := by
  cega

/-- The stored value of the node `6921`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6921 : ℕ :=
  consChunk 288 0x7ffffffffffffdb71200cd247ffffffffffff8c31a398692800000000000009007ca267d <|
  consChunk 288 0x7ffffffffffffdd0174bdc7c800000000000013eb640ede680000000000003742ee6e392 <|
  consChunk 288 0x80000000000001186449ee4c7ffffffffffffec16e5d21e0800000000000009adc7730e8 <|
  consChunk 288 0x7fffffffffffff12fb16c012800000000000005f4f7aa1447fffffffffffff513418df28 <|
  consChunk 288 0x8000000000000066e4f911de800000000000006c9e5204d47fffffffffffffe895283d0a <|
  consChunk 288 0x7fffffffffffffece9b90d737fffffffffffff92141fe4e78000000000000044ea44cd8f <|
  consChunk 288 0x7fffffffffffffdef055999e7fffffffffffffc43bfe3c058000000000000044f7dd72f9 <|
  consChunk 288 0x800000000000002771ef39a18000000000000038254446a3800000000000003ffbbc157e <|
  consChunk 288 0x8000000010dd5a08c5521a4f8000000003250df0612e0072800000000000001edf0f156f <|
  consChunk 288 0x8000000001ddc4d5632c570b8000000002f47270ff24e36380000000051b5cd9537dbd5c <|
  consChunk 288 0x800000000022c74396d8fe8b8000000000b144c74e80eabb80000000012bd05b2bd72e84 <|
  consChunk 288 0x8000000000254fee633c484a800000000045a0f65496067580000000006cca0b1899491a <|
  consChunk 288 0x80000000000a3a636497027080000000001d435288341e9e80000000000c488714c6cdda <|
  consChunk 288 0x80000000000e07a986fc75d68000000000029dd5096305ad80000000000d8ccf885111e3 <|
  consChunk 288 0x80000000000435bb585205598000000000054d77104c53af80000000000503c48fb42c3f <|
  consChunk 288 0x8000000000015621caaf100e8000000000083a4fca5badb9800000000001a48ee779de96 <|
  consChunk 288 0x8000000000000084c356baaf80000000000190d6161ecb6380000000000263253023ee57 <|
  0x800000000001ac90d7e44e548000000000015e46c0bba95880000000000000006ea9fce6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6921` pass. -/
theorem node6921_first : firstCheck 6921 node6921 = true := by
  cega

/-- The fields `13` to `24` of the node `6921` pass. -/
theorem node6921_second : fieldsCheck 13 12 6921 node6921 = true := by
  cega

/-- The stored value of the node `6922`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6922 : ℕ :=
  consChunk 288 0x7ffffffffffffdbeb77e3a647ffffffffffff8bee6ce2cb18000000000000085cb938db9 <|
  consChunk 288 0x7ffffffffffffdce1dd1dad38000000000000139bd19ca2b800000000000037828656b40 <|
  consChunk 288 0x8000000000000117e181fb5b7ffffffffffffebdf738aab38000000000000097bdb3116e <|
  consChunk 288 0x7fffffffffffff0e6c142c3a800000000000005c77c625ef7fffffffffffff50f5ba18de <|
  consChunk 288 0x800000000000006589272a88800000000000006d803862a07fffffffffffffe9e998ac6b <|
  consChunk 288 0x7fffffffffffffec417fe3007fffffffffffff910457f90b8000000000000047455fe736 <|
  consChunk 288 0x7fffffffffffffdcdd32d8857fffffffffffffc5791e33888000000000000045a60e788c <|
  consChunk 288 0x8000000000000026a2e906ee8000000000000039b30f38e28000000000000040b4ba2353 <|
  consChunk 288 0x800000001124a00350ff61a48000000003397276218060f4800000000000001fa45548c3 <|
  consChunk 288 0x8000000001e7a100ff2434d08000000003000f54d6aeb5dd800000000535f4d052872786 <|
  consChunk 288 0x8000000000232d6740ccb8b28000000000b506afe4e1a4d7800000000130635976e0d366 <|
  consChunk 288 0x800000000025f822fd837b6780000000004709551c4aafa780000000006e88d80ed1dd33 <|
  consChunk 288 0x80000000000a651725f07a1380000000001ded54056a845d80000000000c7cf234518704 <|
  consChunk 288 0x80000000000e4bec34427b81800000000002b2a19ac010cc80000000000dbbc557aa998a <|
  consChunk 288 0x80000000000443b2ccb33cd380000000000562cb1a5b709b8000000000052113fd39429b <|
  consChunk 288 0x800000000001616fbb52178680000000000864235f7d6b12800000000001b6084107036b <|
  consChunk 288 0x80000000000000883905ea248000000000019c70fe35aa0b8000000000026b588cbefa1c <|
  0x800000000001aeff1ff55d06800000000001627a92d8b8018000000000000000704a1e7e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6922` pass. -/
theorem node6922_first : firstCheck 6922 node6922 = true := by
  cega

/-- The fields `13` to `24` of the node `6922` pass. -/
theorem node6922_second : fieldsCheck 13 12 6922 node6922 = true := by
  cega

/-- The stored value of the node `6923`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6923 : ℕ :=
  consChunk 288 0x7ffffffffffffdc718fbefb57ffffffffffff8bb90404ab4800000000000007ae07447ba <|
  consChunk 288 0x7ffffffffffffdcc5d99235a800000000000013451feace4800000000000037bd413dafa <|
  consChunk 288 0x80000000000001172df1157c7ffffffffffffeba8345fb8680000000000000945ed806ef <|
  consChunk 288 0x7fffffffffffff09c7ad2b5380000000000000596d33f95a7fffffffffffff50ceaa1e46 <|
  consChunk 288 0x80000000000000640bd08f0a800000000000006e5d4e1b267fffffffffffffeb51cef112 <|
  consChunk 288 0x7fffffffffffffeb950f1de27fffffffffffff8ff82844038000000000000049b33c031d <|
  consChunk 288 0x7fffffffffffffdab43f83e37fffffffffffffc6d057db16800000000000004653bae7c7 <|
  consChunk 288 0x8000000000000025c364a961800000000000003b4c2bddf080000000000000416dade10f <|
  consChunk 288 0x80000000116d902cea89f9b980000000034e78ec055ef11880000000000000206e4352a0 <|
  consChunk 288 0x8000000001f1c2a8dfd165bf80000000030beb373436560180000000055148c8023400a4 <|
  consChunk 288 0x80000000002394b63fd6c6eb8000000000b8e28f711c6e8c8000000001350f828c67ffe6 <|
  consChunk 288 0x800000000026a563587616ad8000000000487a8fe46e6b6c80000000007052298444a464 <|
  consChunk 288 0x80000000000a90b4c3f7fc8280000000001e9bc2e4c64a5180000000000cb209b4d6e88e <|
  consChunk 288 0x80000000000e91a630ffa8de800000000002c81ba59c193a80000000000dec3407a69240 <|
  consChunk 288 0x800000000004524743b88ed8800000000005788dbd4b12b48000000000053f1185a8e57c <|
  consChunk 288 0x8000000000016d1c2499d83f8000000000088edc57e2b05b800000000001c84a1fd66c0b <|
  consChunk 288 0x800000000000008bc97cdd26800000000001a85d7b4224f180000000000273ddebaa14ca <|
  0x800000000001b1758fc20c9480000000000166c30df36096800000000000000071f2497d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6923` pass. -/
theorem node6923_first : firstCheck 6923 node6923 = true := by
  cega

/-- The fields `13` to `24` of the node `6923` pass. -/
theorem node6923_second : fieldsCheck 13 12 6923 node6923 = true := by
  cega

/-- The stored value of the node `6924`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6924 : ℕ :=
  consChunk 288 0x7ffffffffffffdd040fba76e7ffffffffffff8b925721e7a800000000000006f3cea6503 <|
  consChunk 288 0x7ffffffffffffdcadb3ad232800000000000012e6e5c907b800000000000037f2bac6355 <|
  consChunk 288 0x800000000000011646175a3c7ffffffffffffeb713aa5cb78000000000000090bc0a0f82 <|
  consChunk 288 0x7fffffffffffff050de6fcbf80000000000000562cd09bf17fffffffffffff50c0ea74ae <|
  consChunk 288 0x80000000000000626adfd660800000000000006f352312ff7fffffffffffffeccf113ba2 <|
  consChunk 288 0x7fffffffffffffeae40ee9c57fffffffffffff8ef037f570800000000000004c344044e4 <|
  consChunk 288 0x7fffffffffffffd874d40b857fffffffffffffc843354807800000000000004700c00668 <|
  consChunk 288 0x8000000000000024d28c8109800000000000003cf10bf6d480000000000000422647bc28 <|
  consChunk 288 0x8000000011b835b96d3606c780000000036426b3e252fdf280000000000000213cc76122 <|
  consChunk 288 0x8000000001fc2b63ccfc19fb80000000031806dd84fe8aa580000000056d5dc3fb7013a1 <|
  consChunk 288 0x800000000023fd2818a4f8028000000000bcd8cfebe37edc800000000139d4ffe828bbb8 <|
  consChunk 288 0x80000000002757c5da593a6b800000000049f4acda9e8c35800000000072260a706898dd <|
  consChunk 288 0x80000000000abd441bd2282980000000001f4ea6ccb4845c80000000000ce7c18f21ffb6 <|
  consChunk 288 0x80000000000ed8d7d9b073cc800000000002de499cea367680000000000e1e20e1d89071 <|
  consChunk 288 0x800000000004617d8131323c8000000000058ec274e735708000000000055dbb1eb7d71d <|
  consChunk 288 0x800000000001792aaaaf9cf1800000000008ba7b497aa0ac800000000001db5dcc9e1190 <|
  consChunk 288 0x800000000000008f75a9d2cb800000000001b49e15e006568000000000027cb90ec638a1 <|
  0x800000000001b3f42be6d2b98000000000016b207bf7a115800000000000000073a2afa3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6924` pass. -/
theorem node6924_first : firstCheck 6924 node6924 = true := by
  cega

/-- The fields `13` to `24` of the node `6924` pass. -/
theorem node6924_second : fieldsCheck 13 12 6924 node6924 = true := by
  cega

/-- The stored value of the node `6925`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6925 : ℕ :=
  consChunk 288 0x7ffffffffffffdda39f350737ffffffffffff8b7b575c47a8000000000000062d78583b0 <|
  consChunk 288 0x7ffffffffffffdc99b1e167180000000000001280bc502738000000000000382291550a5 <|
  consChunk 288 0x800000000000011526a3e2027ffffffffffffeb3a97d6477800000000000008cd1a1f0b5 <|
  consChunk 288 0x7fffffffffffff003ea486238000000000000052b3c633117fffffffffffff50ce44ba53 <|
  consChunk 288 0x8000000000000060a45528b08000000000000070073e67ac7fffffffffffffee627b09b5 <|
  consChunk 288 0x7fffffffffffffea2e4970a77fffffffffffff8ded1e31b2800000000000004ec8ea731e <|
  consChunk 288 0x7fffffffffffffd61e31572a7fffffffffffffc9d3329deb8000000000000047acf70ec0 <|
  consChunk 288 0x8000000000000023cf89e6b0800000000000003ea21021138000000000000042de44bbb0 <|
  consChunk 288 0x8000000012049e49e93592ad80000000037a8201e4e5e1da80000000000000220fdcbf61 <|
  consChunk 288 0x800000000206dd64891f279680000000032463d6700124fe80000000058a3a1457919414 <|
  consChunk 288 0x80000000002466bd4ba416908000000000c0ea27b2c7e84780000000013eb466d5f59f4d <|
  consChunk 288 0x8000000000280f7637e4f5e880000000004b77d8cccbab1e80000000007404baf35116a7 <|
  consChunk 288 0x80000000000aeaccf14d01f48000000000200617ba43af1680000000000d1e13dfd14a29 <|
  consChunk 288 0x80000000000f218728e4c0c8800000000002f5319d5c681280000000000e519a8ef11a37 <|
  consChunk 288 0x800000000004715deeb2d318800000000005a56c9923b2308000000000057d1276ec0db4 <|
  consChunk 288 0x800000000001859ea10ca932800000000008e703a5f95625800000000001ef4c9f4858de <|
  consChunk 288 0x80000000000000933e8472bf800000000001c1351f077b9280000000000285ee9ef34c2e <|
  0x800000000001b67b2239be8e8000000000016f936d56bae88000000000000000755b841f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6925` pass. -/
theorem node6925_first : firstCheck 6925 node6925 = true := by
  cega

/-- The fields `13` to `24` of the node `6925` pass. -/
theorem node6925_second : fieldsCheck 13 12 6925 node6925 = true := by
  cega

/-- The stored value of the node `6926`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6926 : ℕ :=
  consChunk 288 0x7ffffffffffffde50e2a00a67ffffffffffff8b74f6bea0e8000000000000055a7072a25 <|
  consChunk 288 0x7ffffffffffffdc8a15ac5fd8000000000000121240d84ff8000000000000384c681a811 <|
  consChunk 288 0x8000000000000113cc8e34a17ffffffffffffeb045be647980000000000000889c47cab2 <|
  consChunk 288 0x7ffffffffffffefb599b9b77800000000000004eff6fec8f7fffffffffffff50f834905a <|
  consChunk 288 0x800000000000005eb653e3508000000000000070d31cecfa7ffffffffffffff00ced8770 <|
  consChunk 288 0x7fffffffffffffe973b55e477fffffffffffff8cef5a8ed9800000000000005171d52f60 <|
  consChunk 288 0x7fffffffffffffd3af7b372e7fffffffffffffcb81b5464880000000000000485833a1ec <|
  consChunk 288 0x8000000000000022b98639e080000000000000405f81b3ad800000000000004395742a13 <|
  consChunk 288 0x800000001252da65a067657380000000039191f641f7a7b48000000000000022e7907270 <|
  consChunk 288 0x800000000211db986f87782180000000033104a3e1eb53d28000000005a7e5917aeace29 <|
  consChunk 288 0x800000000024d1815bffa2a68000000000c517a9bac11ee2800000000143aecec27deec7 <|
  consChunk 288 0x800000000028ccb975d6b43480000000004d046fc0d4c0de800000000075eebb4090b956 <|
  consChunk 288 0x80000000000b1956daa25de9800000000020c2419dd9970b80000000000d55027109cb60 <|
  consChunk 288 0x80000000000f6bc0fba1ca618000000000030cd959ef128180000000000e86bae30c15c3 <|
  consChunk 288 0x80000000000481f547eb0f62800000000005bc8f51282f718000000000059d1dccea2056 <|
  consChunk 288 0x800000000001927aed24439d800000000009147c61c8e05b800000000002041ff0590899 <|
  consChunk 288 0x8000000000000097250e381a800000000001ce24941cbc538000000000028f844f0f6bd5 <|
  0x800000000001b90a99572ceb800000000001741c6977864a8000000000000000771cfba4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6926` pass. -/
theorem node6926_first : firstCheck 6926 node6926 = true := by
  cega

/-- The fields `13` to `24` of the node `6926` pass. -/
theorem node6926_second : fieldsCheck 13 12 6926 node6926 = true := by
  cega

/-- The stored value of the node `6927`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6927 : ℕ :=
  consChunk 288 0x7ffffffffffffdf0c7b7771f7ffffffffffff8b8028723498000000000000047a262636d <|
  consChunk 288 0x7ffffffffffffdc7f1b7b18e8000000000000119b151e63b8000000000000386fe71db13 <|
  consChunk 288 0x80000000000001123518ab117ffffffffffffeace9521038800000000000008418f50327 <|
  consChunk 288 0x7ffffffffffffef65e543e3c800000000000004b0d5cdcbd7fffffffffffff513fe5cfce <|
  consChunk 288 0x800000000000005c9f2431538000000000000071983048ce7ffffffffffffff1cf0e0e65 <|
  consChunk 288 0x7fffffffffffffe8b47748c17fffffffffffff8bf7540bb580000000000000542fb8e68d <|
  consChunk 288 0x7fffffffffffffd127b787087fffffffffffffcd500b634680000000000000490242bd23 <|
  consChunk 288 0x80000000000000218fa9f11a800000000000004229918db080000000000000444bb8c779 <|
  consChunk 288 0x8000000012a2fd79bc885d458000000003a95e94759d89938000000000000023c401c46e <|
  consChunk 288 0x80000000021d29a4524ef04d80000000033decb62e9641628000000005c66994aa19a1dc <|
  consChunk 288 0x8000000000253d8a95e9cc1d8000000000c962c4129a188d800000000148c5cddfd38792 <|
  consChunk 288 0x8000000000298fed10ed372380000000004e9afc1458949c800000000077e4c9cef38573 <|
  consChunk 288 0x80000000000b48e9470a9c338000000000218363fb199e1280000000000d8c96947cd9a8 <|
  consChunk 288 0x80000000000fb798f16ec99c80000000000325462856085b80000000000ebda6836dfc14 <|
  consChunk 288 0x80000000000493547bf4a47e800000000005d42d970ac119800000000005bde7d2bce1c2 <|
  consChunk 288 0x8000000000019fc2027f2a2b80000000000942efe4b0692f80000000000219e11d3de3c7 <|
  consChunk 288 0x800000000000009b2a52e193800000000001db6e14d184718000000000029980d5a60796 <|
  0x800000000001bba2d86952b780000000000178bc33d4f7d1800000000000000078e74c6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6927` pass. -/
theorem node6927_first : firstCheck 6927 node6927 = true := by
  cega

/-- The fields `13` to `24` of the node `6927` pass. -/
theorem node6927_second : fieldsCheck 13 12 6927 node6927 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
