/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0593
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4840` to `4847` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4840` to `4847`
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

* `node4840` to `node4847`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4840_first`, `_second` to `node4847_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4840`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4840 : ℕ :=
  consChunk 288 0x7ffffffffffea5f1dec651fe7ffffffffffd165a9d4a733680000000000236395b90431c <|
  consChunk 288 0x7fffffffffff74bebf16a350800000000001029342f10fab800000000000ed9a6dfa7ee3 <|
  consChunk 288 0x8000000000006aeebef5de7e7fffffffffffcabef2e53325800000000000906fbde9cf85 <|
  consChunk 288 0x7fffffffffffe5c7d976f49680000000000050a523164ea17fffffffffffbde400556314 <|
  consChunk 288 0x800000000000293a860f56b78000000000001f6cbe4297397fffffffffffdd91d211046c <|
  consChunk 288 0x800000000000102b94426c977fffffffffffd3c8f6364e697ffffffffffffdb0760dc24e <|
  consChunk 288 0x80000000000008da194d56c17ffffffffffff0c0f8512f6480000000000012d1a43404e4 <|
  consChunk 288 0x8000000000000dc88bfb17c07ffffffffffffdb0a5b2e0fb800000000000212813f68968 <|
  consChunk 288 0x8000000ebeaa9df70bc80da080000007ee62bc01fafb29fa7ffffffffffffbc2da8b7e7b <|
  consChunk 288 0x80000001e6edc033fd4370e6800000021f6dffad1ae47688800000050685aa1c09c2d870 <|
  consChunk 288 0x8000000018788eb01d9dccf88000000096646829d458c0b080000000f7142a835c499378 <|
  consChunk 288 0x8000000024fe8ffc539b378d80000000350dc8749148197e8000000069582d92746ae46f <|
  consChunk 288 0x8000000009ddbb9885a34cea8000000012c2bc94f59f940080000000095980f3f5e24f38 <|
  consChunk 288 0x800000000e4e0c0ebcc11b918000000000209afeb76ca4fc800000000c05144ca6612c5d <|
  consChunk 288 0x80000000045c18e86b02880480000000052c9d8d479a355b800000000225ca72054400fc <|
  consChunk 288 0x8000000000311b84a355f49880000000064caff8a7b1f34780000000006c53c4b58c1f51 <|
  consChunk 288 0x80000000000008a30e24397f80000000002918566b6b9dd98000000003c860287b2fc85c <|
  0x80000000002487a882c34251800000000023e44c9af380a080000000000000028ab4d489

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4840` pass. -/
theorem node4840_first : firstCheck 4840 node4840 = true := by
  cega

/-- The fields `13` to `24` of the node `4840` pass. -/
theorem node4840_second : fieldsCheck 13 12 4840 node4840 = true := by
  cega

/-- The stored value of the node `4841`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4841 : ℕ :=
  consChunk 288 0x7ffffffffffea298ad99f4d37ffffffffffd10afce0408468000000000023b738e246d2d <|
  consChunk 288 0x7fffffffffff7389da974d1280000000000104b2a6e072a1800000000000efff431b82cf <|
  consChunk 288 0x8000000000006b7192fe457b7fffffffffffcaab04e642cd800000000000923e245cb76c <|
  consChunk 288 0x7fffffffffffe6019be2d1f0800000000000516cedc2ae057fffffffffffbcdec247a5a7 <|
  consChunk 288 0x8000000000002a173af885dd8000000000001faa4fd6230f7fffffffffffdd60dd420470 <|
  consChunk 288 0x8000000000000fef86e9ab507fffffffffffd39318cdd9857ffffffffffffdc1e4bd7ec4 <|
  consChunk 288 0x80000000000008b051a873787ffffffffffff082bbd54ccb800000000000130e581f5849 <|
  consChunk 288 0x8000000000000da2f564ea3a7ffffffffffffdbb8af3a3288000000000002197ce49fb80 <|
  consChunk 288 0x8000000ec405b404f04216dc80000007ee083d6a74cb84167ffffffffffffb7a627893f6 <|
  consChunk 288 0x80000001e89aae9901f48909800000022378680c1dbbeffe800000051186cb6574c1b0aa <|
  consChunk 288 0x800000001890878da8e7450880000000974e0d280ce0964480000000f959bb0e1bd9857f <|
  consChunk 288 0x80000000251124d6d7fa8c5280000000359e483e7b8e5d8c8000000069cbd43c98b57632 <|
  consChunk 288 0x8000000009f0aaf410a1df348000000012e9b9f0003c60f280000000097246a427fb83d4 <|
  consChunk 288 0x800000000e57e9db6c8edccb8000000000200c7944fbb2b1800000000c254f07764e4d7b <|
  consChunk 288 0x800000000465237ba8f2f78c80000000053a6351365ab020800000000222e7bbaf030440 <|
  consChunk 288 0x800000000031797ca6daeae98000000006583c971a0c299380000000006933b2750db2da <|
  consChunk 288 0x80000000000008d8ebf0903580000000002992565f5521918000000003d1af08de5dae07 <|
  0x800000000024b189b5f9ad588000000000240792c9ca97d6800000000000000291782abf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4841` pass. -/
theorem node4841_first : firstCheck 4841 node4841 = true := by
  cega

/-- The fields `13` to `24` of the node `4841` pass. -/
theorem node4841_second : fieldsCheck 13 12 4841 node4841 = true := by
  cega

/-- The stored value of the node `4842`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4842 : ℕ :=
  consChunk 288 0x7ffffffffffe9f375806886f7ffffffffffd0b186c6e52c68000000000024095b023e6ca <|
  consChunk 288 0x7fffffffffff724f7a8714d980000000000106ce50b70b22800000000000f26649c053d4 <|
  consChunk 288 0x8000000000006bf426d5adc37fffffffffffca99464d8b8c800000000000940b08b7022d <|
  consChunk 288 0x7fffffffffffe63d55184776800000000000522f080a1c727fffffffffffbbd480f74a98 <|
  consChunk 288 0x8000000000002af4622736d68000000000001fe7aaa239917fffffffffffdd2a10ea45a1 <|
  consChunk 288 0x8000000000000fb0db1b6cc27fffffffffffd360c57a51177ffffffffffffdd14790a904 <|
  consChunk 288 0x8000000000000884f345058b7ffffffffffff03df33286ee800000000000134bccf05b95 <|
  consChunk 288 0x8000000000000d7fd3331e777ffffffffffffdcb7037a92c80000000000022031ab9efac <|
  consChunk 288 0x8000000ecac496e2d11af9fc80000007ed8bdb9eba97b7ac7ffffffffffffb33c8a046d8 <|
  consChunk 288 0x80000001ea8d9bd429bb1c608000000227f009ecdcfae646800000051dc0c288c87ce4d1 <|
  consChunk 288 0x8000000018aec87a33a1cc908000000098485536cbced9c680000000fbe177bada8a2d09 <|
  consChunk 288 0x80000000252406073002766f80000000363ab9e300f9a360800000006a582c85f6df6921 <|
  consChunk 288 0x800000000a05f296410a21b3800000001316455becc3eaa680000000098fb1133796d215 <|
  consChunk 288 0x800000000e63cf149a795be480000000001f878899b4df65800000000c4691003f800eeb <|
  consChunk 288 0x80000000046f635e1362e12c8000000005496e5fd1b8609c800000000220dfd48b7aab89 <|
  consChunk 288 0x800000000031d717dab9104b800000000663856fa865a0c48000000000661c40bef4bb8a <|
  consChunk 288 0x8000000000000910026ea42480000000002a078d2eebbf728000000003dc7fd2ae6666ab <|
  0x800000000024d9c80455b692800000000024290d8faf8b648000000000000002981fab70

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4842` pass. -/
theorem node4842_first : firstCheck 4842 node4842 = true := by
  cega

/-- The fields `13` to `24` of the node `4842` pass. -/
theorem node4842_second : fieldsCheck 13 12 4842 node4842 = true := by
  cega

/-- The stored value of the node `4843`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4843 : ℕ :=
  consChunk 288 0x7ffffffffffe9bc8a029a9fc7ffffffffffd058cc92b74a680000000000245a3834226a2 <|
  consChunk 288 0x7fffffffffff710d42f3741780000000000108e93250327d800000000000f4d2b439392e <|
  consChunk 288 0x8000000000006c781b93eec67fffffffffffca88d2c2ec5b80000000000095d7c574c6ac <|
  consChunk 288 0x7fffffffffffe67a51978c6480000000000052ec11e615717fffffffffffbac45f94af0b <|
  consChunk 288 0x8000000000002bd2149686018000000000002025482b9e0a7fffffffffffdceca44285b4 <|
  consChunk 288 0x8000000000000f700afd10b57fffffffffffd331660f2c287ffffffffffffdde76d7a976 <|
  consChunk 288 0x800000000000085847efff297fffffffffffeff25022c294800000000000138a4ae8f200 <|
  consChunk 288 0x8000000000000d5fbc2d02537ffffffffffffde0634bfaa0800000000000226a144fa110 <|
  consChunk 288 0x8000000ed341e4b0a98bf07480000007ed0b05aecb21d7a87ffffffffffffaef50d15ec2 <|
  consChunk 288 0x80000001ecd2fc6e47910403800000022ce2a5e89af5b27a800000052b5548c85b564078 <|
  consChunk 288 0x8000000018d43ffd8d2ee43b80000000995688333900988980000000feb1d178fda9075c <|
  consChunk 288 0x800000002538103a3285ddd08000000036e4400a17556098800000006b00381a75c227be <|
  consChunk 288 0x800000000a1dd9eecc08a829800000001348be3e4034d1aa8000000009b22c3b2691c1a6 <|
  consChunk 288 0x800000000e72378a040ddbbf80000000001f0b883264b7c4800000000c69036039c0b75c <|
  consChunk 288 0x80000000047ae58332e8c2b8800000000559dbb46d51c40280000000021fcf76301cac5b <|
  consChunk 288 0x80000000003234e6db89f29080000000066eaffb7d710d4e800000000063130303ebad75 <|
  consChunk 288 0x80000000000009485bdddeb480000000002a7532190f5f5a8000000003e8e3186578fd99 <|
  0x800000000025004b1b7fa74680000000002448a44e8fde0480000000000000029ebbf2ee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4843` pass. -/
theorem node4843_first : firstCheck 4843 node4843 = true := by
  cega

/-- The fields `13` to `24` of the node `4843` pass. -/
theorem node4843_second : fieldsCheck 13 12 4843 node4843 = true := by
  cega

/-- The stored value of the node `4844`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4844 : ℕ :=
  consChunk 288 0x7ffffffffffe9846bc9e27c67ffffffffffd000442aca1488000000000024aa167e36ec3 <|
  consChunk 288 0x7fffffffffff6fc09b7891c18000000000010b0697657cb3800000000000f74810809040 <|
  consChunk 288 0x8000000000006cff3c831fc67fffffffffffca78ada7686280000000000097a5e6cca131 <|
  consChunk 288 0x7fffffffffffe6b7ce01ac1180000000000053a4c81f5f4d7fffffffffffb9ad66e46bb4 <|
  consChunk 288 0x8000000000002cb07921011f8000000000002063ae6e1d047fffffffffffdca7c21e808c <|
  consChunk 288 0x8000000000000f2d9a25f63f7fffffffffffd30450ed5ac27ffffffffffffde94ce8bf12 <|
  consChunk 288 0x800000000000082a9c742ffd7fffffffffffef9f83503b4e80000000000013ca21d3254b <|
  consChunk 288 0x8000000000000d434b76c0a27ffffffffffffdfa6cc2ae9b80000000000022cce59afe26 <|
  consChunk 288 0x8000000edddee5b2821f3a9480000007eca64171ed8f89727ffffffffffffaad3c5cfc1b <|
  consChunk 288 0x80000001ef781808ac182e1f80000002325ecfd36ce8a278800000053a67e564b3810631 <|
  consChunk 288 0x800000001901e90816b70cc4800000009a7c31ae27bfde5a8000000101d189620e8d35bb <|
  consChunk 288 0x80000000254e354ec15a75ee80000000379c0fa2245155ea800000006bc71d4ac067febf <|
  consChunk 288 0x800000000a38ac26db49634d800000001381868184b47add8000000009da2610475785f3 <|
  consChunk 288 0x800000000e83a6a9282f266680000000001e97d1d408443d800000000c8cd5a36ef6613d <|
  consChunk 288 0x800000000487b78d0ff964d680000000056bc9b7a5bed6b680000000021fd2f23c3ca6b5 <|
  consChunk 288 0x80000000003293c6335b1120800000000679e7d4b4d0942e8000000000601d4b0f69c4cb <|
  consChunk 288 0x8000000000000982032e33e380000000002ad88ced1e6b318000000003f6e8272802cf02 <|
  0x80000000002524fafc63bd77800000000024663e5af93c988000000000000002a547853c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4844` pass. -/
theorem node4844_first : firstCheck 4844 node4844 = true := by
  cega

/-- The fields `13` to `24` of the node `4844` pass. -/
theorem node4844_second : fieldsCheck 13 12 4844 node4844 = true := by
  cega

/-- The stored value of the node `4845`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4845 : ℕ :=
  consChunk 288 0x7ffffffffffe94ab523a48877ffffffffffcfa7539adae8b8000000000024f946658d9af <|
  consChunk 288 0x7fffffffffff6e66abe112a08000000000010d2a2a623490800000000000f9ca4d3b764d <|
  consChunk 288 0x8000000000006d8b81865ec87fffffffffffca67c10ed04680000000000099772e3a84c8 <|
  consChunk 288 0x7fffffffffffe6f4f66fba09800000000000545a06575b977fffffffffffb88e82e3f625 <|
  consChunk 288 0x8000000000002d8fc641e5e680000000000020a3702de20d7fffffffffffdc5a87deb2db <|
  consChunk 288 0x8000000000000eea15e88aa17fffffffffffd2d8c83027ee7ffffffffffffdf1a69a85be <|
  consChunk 288 0x80000000000007fc40091c377fffffffffffef453ba5ef25800000000000140ba93efcd4 <|
  consChunk 288 0x8000000000000d2b204a48797ffffffffffffe198fb796ff800000000000232bc9bf0812 <|
  consChunk 288 0x8000000eeb03a4e13811675c80000007ec814794a3b147587ffffffffffffa6dc9e70d0f <|
  consChunk 288 0x80000001f28b0ab0970b5e68800000023873ee9de50d7d2b800000054b1de925443e9ae9 <|
  consChunk 288 0x800000001938caa4f885a07c800000009bbd223cb69a353d800000010547af2a9e4bce64 <|
  consChunk 288 0x8000000025677cb42bfb29c6800000003863700b44b5d9d5800000006cb0262a71e74393 <|
  consChunk 288 0x800000000a56b8144b91c0a88000000013c10271d195ae98800000000a080e05c1b0ec1b <|
  consChunk 288 0x800000000e98a749211e303480000000001e2bc20a131afb800000000cb23e0da8b33707 <|
  consChunk 288 0x800000000495e7d765d3f6b280000000057f583d19c9403e80000000022105fcc03f98d5 <|
  consChunk 288 0x800000000032f4dccd4b07c38000000006855ee783c016b880000000005d402018a33096 <|
  consChunk 288 0x80000000000009bd040b185f80000000002b2f02254a8e3b8000000004069cfe305b836f <|
  0x80000000002547bddf32f52480000000002481c1d40a1a1e8000000000000002abb2893e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4845` pass. -/
theorem node4845_first : firstCheck 4845 node4845 = true := by
  cega

/-- The fields `13` to `24` of the node `4845` pass. -/
theorem node4845_second : fieldsCheck 13 12 4845 node4845 = true := by
  cega

/-- The stored value of the node `4846`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4846 : ℕ :=
  consChunk 288 0x7ffffffffffe90ef6f98ecdf7ffffffffffcf4d50783809e80000000000254823670f569 <|
  consChunk 288 0x7fffffffffff6cfc59fedc9c8000000000010f57f7db1af9800000000000fc5dbd521afc <|
  consChunk 288 0x8000000000006e1f10818a9d7fffffffffffca54dd2aa2218000000000009b4d9501e866 <|
  consChunk 288 0x7fffffffffffe730e6470aef800000000000550cc86200147fffffffffffb76681423b6f <|
  consChunk 288 0x8000000000002e70435f602580000000000020e52d416fb77fffffffffffdc0404ed9e75 <|
  consChunk 288 0x8000000000000ea6153864e87fffffffffffd2adf92cce5b7ffffffffffffdf763823e15 <|
  consChunk 288 0x80000000000007cd83ed7dfa7fffffffffffeee325e6f11d800000000000144f40bc77b9 <|
  consChunk 288 0x8000000000000d17dd9571dd7ffffffffffffe3dc9cf66f580000000000023870d45ea8a <|
  consChunk 288 0x8000000efb1eff2ada47de4c80000007ecc31b1e6400aa727ffffffffffffa3135198a7f <|
  consChunk 288 0x80000001f61ac4cc879a303f800000023f323b1505b910c0800000055d9e677324963039 <|
  consChunk 288 0x800000001979f78f197ef933800000009d1d705d78ef475780000001091b9f3d43dc66b7 <|
  consChunk 288 0x800000002585038f21115bbe80000000393bbb3fbc50946f800000006dbebf67b4308848 <|
  consChunk 288 0x800000000a785026dd54a69e800000001407989f5398aa91800000000a3c548ec05cfe2b <|
  consChunk 288 0x800000000eb1cb638321e7e780000000001dc6bd16e9d980800000000cd97a184d7ccaa4 <|
  consChunk 288 0x8000000004a585872f407260800000000594a87e9171602880000000022383750f4d5255 <|
  consChunk 288 0x80000000003359977efdff9f8000000006914d9498ff142580000000005a803958d58cb5 <|
  consChunk 288 0x80000000000009f96ae6b13880000000002b761e8c7738558000000004180e4b3b430d97 <|
  0x80000000002568799ce1ecd88000000000249b143b6b3c958000000000000002b1fb203b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4846` pass. -/
theorem node4846_first : firstCheck 4846 node4846 = true := by
  cega

/-- The fields `13` to `24` of the node `4846` pass. -/
theorem node4846_second : fieldsCheck 13 12 4846 node4846 = true := by
  cega

/-- The stored value of the node `4847`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4847 : ℕ :=
  consChunk 288 0x7ffffffffffe8d0b8a9f5c937ffffffffffcef17f697d140800000000002597145349134 <|
  consChunk 288 0x7fffffffffff6b7e48e75d288000000000011194707e7de3800000000000ff0719e4c4ac <|
  consChunk 288 0x8000000000006ebc3da210be7fffffffffffca3eb82c8f268000000000009d2b4d7d7428 <|
  consChunk 288 0x7fffffffffffe76aa896dc1580000000000055be2ada4c417fffffffffffb63410cd4124 <|
  consChunk 288 0x8000000000002f52498baee7800000000000212992d3db1e7fffffffffffdba33ade6fd4 <|
  consChunk 288 0x8000000000000e6238218c357fffffffffffd282fc4d3c297ffffffffffffdfa65ef5fd0 <|
  consChunk 288 0x800000000000079ebb34a7a97fffffffffffee78ec998ab0800000000000149550108818 <|
  consChunk 288 0x8000000000000d0a29797dc07ffffffffffffe671375a92c80000000000023df0eb6bf85 <|
  consChunk 288 0x8000000f0ea6a9004d863e7480000007ed961c36372eaf3c7ffffffffffff9f7b6322450 <|
  consChunk 288 0x80000001fa3709c0266f48448000000246aabd954ccdbf138000000572122d47007fdcd9 <|
  consChunk 288 0x8000000019c68daf1a1e07fd800000009ea178f96547ef4a800000010d5500a23e5d7087 <|
  consChunk 288 0x8000000025a7fca9445fde2d800000003a265e018f98d686800000006ef676f51f6f9e12 <|
  consChunk 288 0x800000000a9dca4e41465a53800000001455b1ce0bba4b72800000000a776aa31b5697fd <|
  consChunk 288 0x800000000ecfabbc9d54440980000000001d6833ce5bee67800000000d02ced89075a27a <|
  consChunk 288 0x8000000004b6a09feead21b38000000005abdd13bdde7168800000000227653050e1f69e <|
  consChunk 288 0x800000000033c3a164838fae80000000069df2c3efc418af800000000057e1fb77b904eb <|
  consChunk 288 0x8000000000000a374505329780000000002baba2d4728faa80000000042b476c0730d4d5 <|
  0x8000000000258713e2b2c911800000000024b21adf8e23038000000000000002b81f64e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4847` pass. -/
theorem node4847_first : firstCheck 4847 node4847 = true := by
  cega

/-- The fields `13` to `24` of the node `4847` pass. -/
theorem node4847_second : fieldsCheck 13 12 4847 node4847 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
