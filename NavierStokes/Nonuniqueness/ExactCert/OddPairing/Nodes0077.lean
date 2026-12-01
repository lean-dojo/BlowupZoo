/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0065
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `616` to `623` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `616` to `623`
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

* `node0616` to `node0623`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0616_first`, `_second` to `node0623_first`, `_second`: the two tests of a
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

/-- The stored value of the node `616`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0616 : ℕ :=
  consChunk 288 0x800000000000017f44b907038000000000000107454675e5800000000000023f77508a6a <|
  consChunk 288 0x80000000000000d1b1ec520f8000000000000089f0e5874f80000000000000c150ba6f66 <|
  consChunk 288 0x80000000000000a8cbaf52297ffffffffffffffaf21203d67fffffffffffff937b44781c <|
  consChunk 288 0x80000000000000607c52279c7fffffffffffff84bf617e138000000000000003b389c326 <|
  consChunk 288 0x8000000000000052716614087ffffffffffffff4dfebf1c17fffffffffffffd3f358fe46 <|
  consChunk 288 0x7fffffffffffffbc66abcf687fffffffffffffedc41706ab80000000000000446360385e <|
  consChunk 288 0x7ffffffffffffff701fd50b78000000000000059769bcdca8000000000000011fcfaa017 <|
  consChunk 288 0x8000000000000039a0ae84af7fffffffffffffb77489b61e800000000000000e5bf8a4f2 <|
  consChunk 288 0x8000000000285d1b941bac3c8000000003db9e42868436ee8000000000000009fb767ba5 <|
  consChunk 288 0x80000000003d32b4bf013d0c800000000075a746ea2a6a5480000000011260734973aa89 <|
  consChunk 288 0x80000000000381b6385e7986800000000014c7092b5ac16c800000000051d1bd3111188f <|
  consChunk 288 0x80000000001eab2dc2b8edb4800000000004b5c6a17dbf41800000000048fbd2746a2f29 <|
  consChunk 288 0x800000000001e328788fcd5d80000000000df18fb2ce38358000000000146dbee1841a1e <|
  consChunk 288 0x800000000003b6d61a099cf08000000000139c697ab62a438000000000129b7564a14ab9 <|
  consChunk 288 0x800000000011db83d489ccbf800000000005e58787cf8c1d8000000000140cf7b43937b0 <|
  consChunk 288 0x800000000013ff5f7ea39de280000000000142985f108323800000000001e390a0b7064a <|
  consChunk 288 0x800000000000000db42326928000000000028c659d0faaf380000000000847aa4b082078 <|
  0x8000000000011a5a2b4692f38000000000008fc39c2f2c768000000000000000335c5e05

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `616` pass. -/
theorem node0616_first : firstCheck 616 node0616 = true := by
  cega

/-- The fields `13` to `24` of the node `616` pass. -/
theorem node0616_second : fieldsCheck 13 12 616 node0616 = true := by
  cega

/-- The stored value of the node `617`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0617 : ℕ :=
  consChunk 288 0x8000000000000181bcf922df800000000000010d3e305ca2800000000000024360162f3f <|
  consChunk 288 0x80000000000000d5f1d97e1e80000000000000884015d0dd80000000000000c535449949 <|
  consChunk 288 0x80000000000000ab1e2dd3ef7ffffffffffffff981ea5aca7fffffffffffff95a2a86c32 <|
  consChunk 288 0x800000000000005fbbfce4987fffffffffffff83471443ad8000000000000007fa299fbc <|
  consChunk 288 0x8000000000000052b18565937ffffffffffffff46eaa856b7fffffffffffffcfd778d6af <|
  consChunk 288 0x7fffffffffffffb89a0b48427fffffffffffffefbfc7d8538000000000000043635c8bb4 <|
  consChunk 288 0x7ffffffffffffff46ebcbfe98000000000000058cee761b18000000000000011d6f5c77d <|
  consChunk 288 0x80000000000000383263aea37fffffffffffffb64f7f5fee80000000000000113fd5f206 <|
  consChunk 288 0x8000000000297a21a5ca5b3e8000000003da84ea0aed8e41800000000000000780962b38 <|
  consChunk 288 0x80000000003b5cfcc5acd2f2800000000077f3eb3db490f58000000001104438f12c0221 <|
  consChunk 288 0x800000000003a4f20ace635a8000000000138751ceb947d88000000000536812ff712a44 <|
  consChunk 288 0x80000000001ec37536507e90800000000004b597457efe8380000000004988cd47456a63 <|
  consChunk 288 0x800000000001df43e7efc96180000000000edd482715e5bb800000000013b07a41bd172c <|
  consChunk 288 0x800000000003a052edd37f5e800000000012f0f6f2c2ce8380000000001288b506d7ea5b <|
  consChunk 288 0x8000000000115e285a13a91d800000000005e6e5cb25a65d800000000014ed8c422012dc <|
  consChunk 288 0x800000000013f6e6db4638fe8000000000018505ab773acd800000000001fa081e09c1fd <|
  consChunk 288 0x800000000000000df9f4337e80000000000275da58683d70800000000007d2b9d2e7c138 <|
  0x8000000000011a6b51e66b558000000000008fbfbc6f13d7800000000000000034020168

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `617` pass. -/
theorem node0617_first : firstCheck 617 node0617 = true := by
  cega

/-- The fields `13` to `24` of the node `617` pass. -/
theorem node0617_second : fieldsCheck 13 12 617 node0617 = true := by
  cega

/-- The stored value of the node `618`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0618 : ℕ :=
  consChunk 288 0x8000000000000184334836ba8000000000000113502464e780000000000002474c9b8d91 <|
  consChunk 288 0x80000000000000da33c72ea280000000000000867c959c8c80000000000000c9230a40f1 <|
  consChunk 288 0x80000000000000ad61f060677ffffffffffffff80bae2ce07fffffffffffff97dff45bfa <|
  consChunk 288 0x800000000000005ee79616087fffffffffffff81e5fa51ca800000000000000c56c60fc5 <|
  consChunk 288 0x8000000000000052d12a82f17ffffffffffffff3fe6bd9c77fffffffffffffcbb0e16630 <|
  consChunk 288 0x7fffffffffffffb4cfad277f7ffffffffffffff1c72dd54880000000000000425063f338 <|
  consChunk 288 0x7ffffffffffffff1cd75a9a28000000000000057fc2e689d8000000000000011ae265d4a <|
  consChunk 288 0x8000000000000036a386eb217fffffffffffffb5466a098f80000000000000141e6df212 <|
  consChunk 288 0x80000000002a9ac8a8f3456a8000000003d96ec6c21930698000000000000004ee6c5b9c <|
  consChunk 288 0x8000000000398abbb1ddc1f080000000007a41d5cbded73080000000010e238d933cb23e <|
  consChunk 288 0x800000000003ca5b31724c5580000000001250bc618be783800000000054f7bdc1639746 <|
  consChunk 288 0x80000000001ecf45341442c0800000000004c7322f3c890580000000004a05cfa431be88 <|
  consChunk 288 0x800000000001db828e99457280000000000fd400edf47553800000000012f1a8b09aae9e <|
  consChunk 288 0x8000000000038f14e1a91d4c8000000000124568741160018000000000126c562ce44a44 <|
  consChunk 288 0x800000000010d7dd63ca5a3d800000000005e81776f69d8d800000000015d0105f396e8c <|
  consChunk 288 0x800000000013e32851419bcf800000000001cdea8363716d8000000000021836b1510b9b <|
  consChunk 288 0x800000000000000e414760fd80000000000267bf634e81968000000000075cc8629e3519 <|
  0x8000000000011a7ca58b59b38000000000008fbbfd65c6fe800000000000000034a93be9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `618` pass. -/
theorem node0618_first : firstCheck 618 node0618 = true := by
  cega

/-- The fields `13` to `24` of the node `618` pass. -/
theorem node0618_second : fieldsCheck 13 12 618 node0618 = true := by
  cega

/-- The stored value of the node `619`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0619 : ℕ :=
  consChunk 288 0x8000000000000186a764c4c280000000000001197b716b22800000000000024b3cfaefa9 <|
  consChunk 288 0x80000000000000de7740d5248000000000000084a642f4db80000000000000cd1a279b81 <|
  consChunk 288 0x80000000000000af967027467ffffffffffffff68f66e16e7fffffffffffff9a33673fee <|
  consChunk 288 0x800000000000005dfef804b87fffffffffffff809cf589428000000000000010c8ead667 <|
  consChunk 288 0x8000000000000052cf9f19327ffffffffffffff38f47bddf7fffffffffffffc7806d195c <|
  consChunk 288 0x7fffffffffffffb1090d8bbf7ffffffffffffff3d99f1b7f80000000000000412a88524e <|
  consChunk 288 0x7fffffffffffffef1ef15edc8000000000000056fdf6b3e580000000000000118278481f <|
  consChunk 288 0x8000000000000034f48b4fad7fffffffffffffb45a6c7b358000000000000016f62912ac <|
  consChunk 288 0x80000000002bbe8a47dfff118000000003d85e2e576344da800000000000000245e35e46 <|
  consChunk 288 0x800000000037bcb93229269f80000000007c91984254d10180000000010bfd4c9f052cb9 <|
  consChunk 288 0x800000000003f1ea118674798000000000112383749e971f8000000000567fc92d8825e9 <|
  consChunk 288 0x80000000001ece6a0b2409ae800000000004ea976f75401680000000004a7309248e3610 <|
  consChunk 288 0x800000000001d7e17d53fe39800000000010d51421a0258c80000000001231aeb67aec92 <|
  consChunk 288 0x800000000003832e323128328000000000119a3390e0392880000000001246cc452e253b <|
  consChunk 288 0x800000000010499dacc22193800000000005e91f8991ef4f800000000016b35f73a07562 <|
  consChunk 288 0x800000000013c41ff318b6c58000000000021c87999860288000000000023e005c58360f <|
  consChunk 288 0x800000000000000e8a2608ad80000000000262579cab2aa8800000000006e6b481971aaf <|
  0x8000000000011a8e504d38c08000000000008fb88e0985ce80000000000000003551fdcf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `619` pass. -/
theorem node0619_first : firstCheck 619 node0619 = true := by
  cega

/-- The fields `13` to `24` of the node `619` pass. -/
theorem node0619_second : fieldsCheck 13 12 619 node0619 = true := by
  cega

/-- The stored value of the node `620`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0620 : ℕ :=
  consChunk 288 0x8000000000000189197c5059800000000000011fc0dbf340800000000000024f30e21434 <|
  consChunk 288 0x80000000000000e2bc25d83e8000000000000082bca0971b80000000000000d11a5445cd <|
  consChunk 288 0x80000000000000b1bae001357ffffffffffffff50d392d587fffffffffffff9c9cf2e759 <|
  consChunk 288 0x800000000000005d0220a96e7fffffffffffff7f6cb6856b8000000000000015505b8b0b <|
  consChunk 288 0x8000000000000052ac103daa7ffffffffffffff32155b9f77fffffffffffffc34727cade <|
  consChunk 288 0x7fffffffffffffad479438af7ffffffffffffff5f67e5b4b800000000000003ff1d35448 <|
  consChunk 288 0x7fffffffffffffec641004238000000000000055d3efe3aa800000000000001153d6d092 <|
  consChunk 288 0x800000000000003325f017767fffffffffffffb38cae070e8000000000000019c55e0a47 <|
  consChunk 288 0x80000000002ce509ddd477888000000003d7547f1210d75a7fffffffffffffff87ec4015 <|
  consChunk 288 0x800000000035f38650de3fee80000000007ee37e8989e1c4800000000109d0d6f050e07c <|
  consChunk 288 0x8000000000041b95dbaccf6f80000000000ffff9c1a098d1800000000057ff754099e310 <|
  consChunk 288 0x80000000001ec0ce5007a0f18000000000051fb5ebc4fcaa80000000004ad08811a4254b <|
  consChunk 288 0x800000000001d45e19eb3cf8800000000011dfcbe7c8983080000000001170fb2e408455 <|
  consChunk 288 0x8000000000037ca739501a5d800000000010efc7fb09f9ee800000000012188dc8308c31 <|
  consChunk 288 0x80000000000fb478ed31841c800000000005ea018d97bed28000000000179655e5afed37 <|
  consChunk 288 0x80000000001399d8e0c220d28000000000027017a26ec62c8000000000026b3df0c510e2 <|
  consChunk 288 0x800000000000000ed499c52c80000000000265d4bbf8dd5f8000000000067157ad1138c5 <|
  0x8000000000011aa0672eb8df8000000000008fb58618ca71800000000000000035fc3f2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `620` pass. -/
theorem node0620_first : firstCheck 620 node0620 = true := by
  cega

/-- The fields `13` to `24` of the node `620` pass. -/
theorem node0620_second : fieldsCheck 13 12 620 node0620 = true := by
  cega

/-- The stored value of the node `621`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0621 : ℕ :=
  consChunk 288 0x800000000000018b8a20d7ba8000000000000126219188f08000000000000253279b8199 <|
  consChunk 288 0x80000000000000e702a2265c8000000000000080beddfae680000000000000d522ed143d <|
  consChunk 288 0x80000000000000b3ce31ccc97ffffffffffffff3856316cb7fffffffffffff9f1c422b12 <|
  consChunk 288 0x800000000000005bf12fe1897fffffffffffff7e55bfd29a8000000000000019ed0ed67a <|
  consChunk 288 0x8000000000000052659162287ffffffffffffff2b4ad9c347fffffffffffffbf064b94f0 <|
  consChunk 288 0x7fffffffffffffa98c95a6557ffffffffffffff81d392f68800000000000003ea646eca0 <|
  consChunk 288 0x7fffffffffffffe99dc81b6e80000000000000547df1fb4b8000000000000011222d6150 <|
  consChunk 288 0x80000000000000313841ecbb7fffffffffffffb2de59629c800000000000001c8a53f5f1 <|
  consChunk 288 0x80000000002e0e28febf68618000000003d651d6219f3c537ffffffffffffffcb57f0925 <|
  consChunk 288 0x8000000000342f7170ce5db88000000000813771580c5a448000000001079e3954be4b56 <|
  consChunk 288 0x8000000000044753df6b292780000000000ee68ca5199621800000000059764b3ce1365b <|
  consChunk 288 0x80000000001ea6819b132d9a800000000005666f445577e280000000004b1e2aa2c38ca1 <|
  consChunk 288 0x800000000001d0f5fab57801800000000012f35eb6fee538800000000010b00855f8d7f4 <|
  consChunk 288 0x8000000000037b7f759ca71b800000000010468edce3334e800000000011e210008abcf1 <|
  consChunk 288 0x80000000000f1993aa4894e6800000000005eac16b6c6d5c80000000001877d55eca2852 <|
  consChunk 288 0x800000000013646c8e02313b800000000002c7cfaf95d6458000000000029fbc6d7d8c6e <|
  consChunk 288 0x800000000000000f20ac740a8000000000027257500bdf3f800000000005fd8478a844e9 <|
  0x8000000000011ab2dfc28b0d8000000000008fb2daa3edbd800000000000000036a804b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `621` pass. -/
theorem node0621_first : firstCheck 621 node0621 = true := by
  cega

/-- The fields `13` to `24` of the node `621` pass. -/
theorem node0621_second : fieldsCheck 13 12 621 node0621 = true := by
  cega

/-- The stored value of the node `622`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0622 : ℕ :=
  consChunk 288 0x800000000000018dfa28f96b800000000000012c9f0674a18000000000000257202c81f6 <|
  consChunk 288 0x80000000000000eb4b163626800000000000007eabf0e3ad80000000000000d93310f6c3 <|
  consChunk 288 0x80000000000000b5cf2965977ffffffffffffff1f834deb27fffffffffffffa1b0cdbecc <|
  consChunk 288 0x800000000000005acc5f78f77fffffffffffff7d58729eb5800000000000001e9f1da0a5 <|
  consChunk 288 0x8000000000000051fb2643187ffffffffffffff24967ea707fffffffffffffbabf3560d5 <|
  consChunk 288 0x7fffffffffffffa5d95949ed7ffffffffffffffa4d428a4e800000000000003d47e0eff3 <|
  consChunk 288 0x7fffffffffffffe6cd23574d8000000000000052fbf71c3d8000000000000010ed683d4b <|
  consChunk 288 0x800000000000002f2c1d9ff77fffffffffffffb25098c56b800000000000001f434720e8 <|
  consChunk 288 0x80000000002f3a0eab7958dd8000000003d5550d4949ad1d7ffffffffffffff9cf9d2790 <|
  consChunk 288 0x80000000003270897115c5608000000000838ceec3a9c76f800000000105662cfcf47b43 <|
  consChunk 288 0x8000000000047517165510b180000000000dd7bf9fcaceb280000000005ae4230569a42c <|
  consChunk 288 0x80000000001e7fb958ceaa32800000000005be9c8aab076780000000004b5b9cdeab0296 <|
  consChunk 288 0x800000000001cda6bd96b93a8000000000140eed93d5b21980000000000fef5a1b96dfe6 <|
  consChunk 288 0x8000000000037faf1541feff80000000000f9eeb4963920e800000000011a3c62ea93a8a <|
  consChunk 288 0x80000000000e7a24ab81bd12800000000005eb63281520cc80000000001956c766257866 <|
  consChunk 288 0x8000000000132402e8e5aae280000000000322dfd9633bc5800000000002db3c90c52f9c <|
  consChunk 288 0x800000000000000f6e6837d280000000000287eef5ca66258000000000058c0537d55939 <|
  0x8000000000011ac59586864d8000000000008fb063ec6055800000000000000037555e58

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `622` pass. -/
theorem node0622_first : firstCheck 622 node0622 = true := by
  cega

/-- The fields `13` to `24` of the node `622` pass. -/
theorem node0622_second : fieldsCheck 13 12 622 node0622 = true := by
  cega

/-- The stored value of the node `623`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0623 : ℕ :=
  consChunk 288 0x80000000000001906a815b0c80000000000001333ac4e7b5800000000000025b19819579 <|
  consChunk 288 0x80000000000000ef95f36693800000000000007c82bb363080000000000000dd49caf571 <|
  consChunk 288 0x80000000000000b7bc7953d17ffffffffffffff0660645537fffffffffffffa459fb54cb <|
  consChunk 288 0x800000000000005993f6b0067fffffffffffff7c75223f16800000000000002366a9a11d <|
  consChunk 288 0x80000000000000516bd1da377ffffffffffffff1df9e1ccd7fffffffffffffb6735386aa <|
  consChunk 288 0x7fffffffffffffa22f23b7d37ffffffffffffffc860a646b800000000000003bd6a111e2 <|
  consChunk 288 0x7fffffffffffffe3f3394ea780000000000000514e11c9998000000000000010b5750404 <|
  consChunk 288 0x800000000000002d0233bd5a7fffffffffffffb1e48fef878000000000000021ee6fa0c8 <|
  consChunk 288 0x800000000030691f48a4103c8000000003d45bffe82854967ffffffffffffff6d7557ce1 <|
  consChunk 288 0x800000000030b6aea3a1c8c4800000000085e31ab7a56a2e80000000010329f24851e091 <|
  consChunk 288 0x800000000004a4d01194488680000000000cd42258c123b780000000005c4917693aa3ee <|
  consChunk 288 0x80000000001e4ccb7cdea39b800000000006281237cbe7c080000000004b8863957c8607 <|
  consChunk 288 0x800000000001ca6de44ecd6480000000001531851795804080000000000f2f7a12f80fe8 <|
  consChunk 288 0x80000000000389289909999e80000000000ef93b833bc34f8000000000115e24033ef4c2 <|
  consChunk 288 0x80000000000dd77053fff1da800000000005ebea9fb0cb6780000000001a321de7038c66 <|
  consChunk 288 0x800000000012d8d35636fda680000000000380747cf292de8000000000031d72d584b2eb <|
  consChunk 288 0x800000000000000fbdd77a16800000000002a69a92aecbe18000000000051d9b18731dae <|
  0x8000000000011ad854a6c1718000000000008fade93ed46f800000000000000038046341

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `623` pass. -/
theorem node0623_first : firstCheck 623 node0623 = true := by
  cega

/-- The fields `13` to `24` of the node `623` pass. -/
theorem node0623_second : fieldsCheck 13 12 623 node0623 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
