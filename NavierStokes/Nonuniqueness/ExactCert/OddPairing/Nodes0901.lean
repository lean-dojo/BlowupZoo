/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0889
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7208` to `7215` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7208` to `7215`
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

* `node7208` to `node7215`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7208_first`, `_second` to `node7215_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7208`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7208 : ℕ :=
  consChunk 288 0x8000000000015f06ab5cbe59800000000000b7e8055f7ece80000000000059e9bcb83609 <|
  consChunk 288 0x800000000000a87f6c7bbdd57fffffffffff8fe9af59cc487fffffffffff4ee45f27287e <|
  consChunk 288 0x7fffffffffffa9ce33b3b9a480000000000026bd6302afbb7fffffffffffcc74de312462 <|
  consChunk 288 0x8000000000002b7412f9b41a7ffffffffffff6d349760863800000000000420c0060ad95 <|
  consChunk 288 0x7ffffffffffff204119de8397fffffffffffe3e3692bf3358000000000002f5da96fbd67 <|
  consChunk 288 0x7ffffffffffff3571a7c63f280000000000013e657d1bbe980000000000000f806936c3d <|
  consChunk 288 0x8000000000000229a40e65bc800000000000181180f51b2d7fffffffffffe659528ec7fe <|
  consChunk 288 0x7fffffffffffe4d0d74835497ffffffffffff67864edf32b7ffffffffffffc502c2f1e7d <|
  consChunk 288 0x8000000abeae64dfb6b07e6680000004a9fd416e01feebd87fffffffffffff3608130655 <|
  consChunk 288 0x800000017c059088e2561c3180000001b9c82dcef75c8a5880000004ec05126aa6d9f140 <|
  consChunk 288 0x800000001b6716b85172d87b80000000649351c6f6bc0b2880000000f99e53cb46d02fc6 <|
  consChunk 288 0x8000000018968f09aa213f09800000002da95dec51eeaea5800000006303042b9283ea4c <|
  consChunk 288 0x8000000008e749dd85e1a2c78000000012bd94ac4f4258de800000000c1d0d2e24e3e3c2 <|
  consChunk 288 0x800000000bbe502a6e52d48a80000000001f355f6fb80930800000000847a29419c69a27 <|
  consChunk 288 0x80000000046a825c828eab058000000004c72702e5e9021e8000000002369ba9aea15a35 <|
  consChunk 288 0x8000000000559e541252198380000000045af18b9b577dbc800000000053277a05a16882 <|
  consChunk 288 0x80000000000008a30e24397f800000000010f54b3ebdb42e800000000440c349687849f3 <|
  0x8000000000182ecf577b96a88000000000186cb719e543bf80000000000000028ab4d489

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7208` pass. -/
theorem node7208_first : firstCheck 7208 node7208 = true := by
  cega

/-- The fields `13` to `24` of the node `7208` pass. -/
theorem node7208_second : fieldsCheck 13 12 7208 node7208 = true := by
  cega

/-- The stored value of the node `7209`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7209 : ℕ :=
  consChunk 288 0x8000000000013b3b8f4bcc0d800000000000810e252fed3c80000000000077e7ac9fd745 <|
  consChunk 288 0x80000000000098c2fc2a426d7fffffffffffa4cf3678dc917fffffffffff64dcd69fb61b <|
  consChunk 288 0x7fffffffffffb477ede815da80000000000021027e9c9b9f7fffffffffffd6efe5a73aa0 <|
  consChunk 288 0x8000000000002778f224fc267ffffffffffffc344563c2ee8000000000003ba9e1a797a0 <|
  consChunk 288 0x7ffffffffffff49d673933d47fffffffffffe709bb787b338000000000002b35d5aeb423 <|
  consChunk 288 0x7ffffffffffff53c822dd4f08000000000000ff4b672008e80000000000000bd68255c81 <|
  consChunk 288 0x80000000000002deefbbd4b1800000000000165b786cedd27fffffffffffe864efc1e75c <|
  consChunk 288 0x7fffffffffffe6eb0d26e2ef7ffffffffffff6b219464bfb7ffffffffffffe93844984a5 <|
  consChunk 288 0x8000000a43114501dddbd1b8800000048bb03d79702b6ff87fffffffffffff5478745500 <|
  consChunk 288 0x80000001680c675aa85b3aa780000001a1f91e01cbce71f780000004a614ebce7376ff7c <|
  consChunk 288 0x8000000019fba91b1fe5b07e800000005f5ff40f63db6ace80000000ec2da32c14e724e9 <|
  consChunk 288 0x80000000175dc2203998bd73800000002b569feaf1343801800000005d8bc5b6795f1fae <|
  consChunk 288 0x8000000008698fa9b5eb6da68000000011cf756cb4d57e92800000000b66cbab91a72364 <|
  consChunk 288 0x800000000b1777814b9dba5d80000000001eb87cd8c6cc868000000007de1084db72a21e <|
  consChunk 288 0x80000000043a31fb3b3e16b6800000000489da8124dd0cdc80000000021658848260ee0f <|
  consChunk 288 0x8000000000553466fe9e521180000000041dfca428025edc800000000051cf5fc22182fb <|
  consChunk 288 0x800000000000086e5f700dd98000000000116acbdef672c080000000040acb11a2539839 <|
  0x8000000000179ef70be26a25800000000017d82fba631f9e800000000000000283d71801

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7209` pass. -/
theorem node7209_first : firstCheck 7209 node7209 = true := by
  cega

/-- The fields `13` to `24` of the node `7209` pass. -/
theorem node7209_second : fieldsCheck 13 12 7209 node7209 = true := by
  cega

/-- The stored value of the node `7210`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7210 : ℕ :=
  consChunk 288 0x800000000001192a231262818000000000004d4379c2338180000000000093f1c65a6165 <|
  consChunk 288 0x80000000000089bffac65d627fffffffffffb897bcb181767fffffffffff79b55b796279 <|
  consChunk 288 0x7fffffffffffbea2591fc5bc8000000000001b8f82bde14d7fffffffffffe0cdd0cf44df <|
  consChunk 288 0x80000000000023a5ce090d7b800000000000013ea71f82dc800000000000359acd21ee62 <|
  consChunk 288 0x7ffffffffffff707609c85ba7fffffffffffea0903144d718000000000002735fef4fd36 <|
  consChunk 288 0x7ffffffffffff70f838b71bf8000000000000c3924ba3b708000000000000081c1485329 <|
  consChunk 288 0x800000000000038cbf573ce280000000000014b40c0cc45f7fffffffffffea58c6f0ddb5 <|
  consChunk 288 0x7fffffffffffe8f80f47063b7ffffffffffff6ee831612eb80000000000000ac25344ad3 <|
  consChunk 288 0x80000009d20525e97813db828000000470c2aa30f495924e7fffffffffffff7897f9244e <|
  consChunk 288 0x8000000155a887882c2c82fa800000018beaa2f3b917fe738000000464ce819f6182df67 <|
  consChunk 288 0x8000000018a9e4fa151a4a35800000005a9d31ba67216a5380000000df9904dcf36f5198 <|
  consChunk 288 0x800000001642261cc1b0865f80000000292c064035d1108e80000000587673301fc49a57 <|
  consChunk 288 0x8000000007f49cd7a6d576b48000000010eefcec69de13cc800000000abbd05aa3f83b6d <|
  consChunk 288 0x800000000a7df907cbf9da6e80000000001e4506a06bbf4a80000000077d7c6a94b90541 <|
  consChunk 288 0x80000000040c4eeceb1421fe8000000004505c0e5555e60e8000000001f88f6c4849092a <|
  consChunk 288 0x800000000054baee732046008000000003e6a98b3a8b1ec6800000000050d8fa3955df10 <|
  consChunk 288 0x800000000000083ad6d5e9ac800000000011e6978a2ce0da8000000003d7687b09f74d31 <|
  0x80000000001710c2881c6eea800000000017456f3e1fcac580000000000000027ce0af30

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7210` pass. -/
theorem node7210_first : firstCheck 7210 node7210 = true := by
  cega

/-- The fields `13` to `24` of the node `7210` pass. -/
theorem node7210_second : fieldsCheck 13 12 7210 node7210 = true := by
  cega

/-- The stored value of the node `7211`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7211 : ℕ :=
  consChunk 288 0x800000000000f8c9718694c28000000000001c750176b057800000000000ae16d23c623f <|
  consChunk 288 0x8000000000007b72e35325cc7fffffffffffcb49c2212e0b7fffffffffff8d743d3fb9c9 <|
  consChunk 288 0x7fffffffffffc84fa505177780000000000016633194fa6e7fffffffffffea12d00cd69d <|
  consChunk 288 0x8000000000001ffa9877297680000000000005f4a9840dc28000000000002fdc8d0e44c5 <|
  consChunk 288 0x7ffffffffffff943ecff16a67fffffffffffece1f3f3cc36800000000000235d922d4094 <|
  consChunk 288 0x7ffffffffffff8cfc9ae542480000000000008b2b9cbf7098000000000000045297ab8ff <|
  consChunk 288 0x8000000000000432deffaec1800000000000131aaab07cd47fffffffffffec35486d844f <|
  consChunk 288 0x7fffffffffffeaf76eaecce77ffffffffffff72dc70edf51800000000000029b59fae125 <|
  consChunk 288 0x800000096ae454a0ef4ebd188000000458f3815241678d017fffffffffffffa1ea011a03 <|
  consChunk 288 0x8000000144c30b832f8bf08d800000017784a561e14a7c098000000427f740c3a8dff1d8 <|
  consChunk 288 0x8000000017707f01decd5fd6800000005644010ebf480d1580000000d3d623300f489aa8 <|
  consChunk 288 0x800000001541c37c0e925d4b8000000027276262aba69b678000000053be68391840a1df <|
  consChunk 288 0x80000000078801883b4d611580000000101ba8f7cad48af5800000000a1bb755495156b9 <|
  consChunk 288 0x8000000009f116c1b2724c0e80000000001ddbc42a846c538000000007253c7b7938fa76 <|
  consChunk 288 0x8000000003e0bdb66f17289080000000041a7d6bb1e0174c8000000001dd2dfa1e71945a <|
  consChunk 288 0x800000000054311aa9f91fc68000000003b48bf7628a559a800000000050406e296222c5 <|
  consChunk 288 0x80000000000008086be9009580000000001268b49fd017308000000003a69639b165da81 <|
  0x80000000001684314be7b669800000000016b474c592ec12800000000000000275d34cf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7211` pass. -/
theorem node7211_first : firstCheck 7211 node7211 = true := by
  cega

/-- The fields `13` to `24` of the node `7211` pass. -/
theorem node7211_second : fieldsCheck 13 12 7211 node7211 = true := by
  cega

/-- The stored value of the node `7212`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7212 : ℕ :=
  consChunk 288 0x800000000000da0fff7ea5997fffffffffffee8ef9bca2f0800000000000c665e6ba9dfb <|
  consChunk 288 0x8000000000006dd7f7c3407e7fffffffffffdcec105b3d417fffffffffffa0201c857f83 <|
  consChunk 288 0x7fffffffffffd18229321de2800000000000117c33b9e5987ffffffffffff2c3349f5b38 <|
  consChunk 288 0x8000000000001c772c30e5908000000000000a589c6f81d98000000000002a6cdcac73a9 <|
  consChunk 288 0x7ffffffffffffb54fcf4a5e77fffffffffffef95507f8a278000000000001fabf52da58c <|
  consChunk 288 0x7ffffffffffffa7d0d9328488000000000000560765d03fa8000000000000007bb411f28 <|
  consChunk 288 0x80000000000004d12086aedc800000000000118ecce544957fffffffffffedfaed6b262a <|
  consChunk 288 0x7fffffffffffece8c336f8067ffffffffffff7700168eb8b80000000000004627d42e97c <|
  consChunk 288 0x800000090d0eb95379208a12800000044404b0187ac88d4f7fffffffffffffcfedc20921 <|
  consChunk 288 0x800000013545bbe0328a6dcf8000000164afbb2772e7a22a80000003ef55febf3c5f8d99 <|
  consChunk 288 0x80000000164e31eadcc8db7080000000524d9a3050162d2180000000c8dae3664a8ec480 <|
  consChunk 288 0x80000000145ab44088edf53280000000254699cf351426be800000004f5f16e1ae181149 <|
  consChunk 288 0x8000000007235036d243f1bc800000000f54fa21aba705b08000000009861b0076024a3c <|
  consChunk 288 0x80000000097016329464a77a80000000001d7d8a23c4a9d18000000006d4b028d57ea299 <|
  consChunk 288 0x8000000003b765166e99555e8000000003e8116523e57a7d8000000001c42031c63f388c <|
  consChunk 288 0x800000000053965b08c8f8688000000003873c497e1a6839800000000050018f307826c3 <|
  consChunk 288 0x80000000000007d716c41ce6800000000012f14ad79f2fee8000000003784dae194a452e <|
  0x800000000015f93f8abfc291800000000016253bd234604780000000000000026eb09d0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7212` pass. -/
theorem node7212_first : firstCheck 7212 node7212 = true := by
  cega

/-- The fields `13` to `24` of the node `7212` pass. -/
theorem node7212_second : fieldsCheck 13 12 7212 node7212 = true := by
  cega

/-- The stored value of the node `7213`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7213 : ℕ :=
  consChunk 288 0x800000000000bcf3dd6aee427fffffffffffc37cfc257a6c800000000000dcee5626a2dc <|
  consChunk 288 0x80000000000060eb4875c2a87fffffffffffed85af8cefd27fffffffffffb1bfdf8b5e66 <|
  consChunk 288 0x7fffffffffffda3c6058b1708000000000000cd91b2066867ffffffffffffae36a82b5cf <|
  consChunk 288 0x800000000000191b4e93f5908000000000000e6ce15cba0a80000000000025496bb76ff1 <|
  consChunk 288 0x7ffffffffffffd3c802275107ffffffffffff223e804b5ba8000000000001c2087e7f263 <|
  consChunk 288 0x7ffffffffffffc1715ccf921800000000000024146ead4657fffffffffffffc993aca388 <|
  consChunk 288 0x80000000000005675bbcaa26800000000000100ff522b3557fffffffffffefaa36f85f62 <|
  consChunk 288 0x7fffffffffffeecbabe241097ffffffffffff7b5460f39978000000000000602f6eb5340 <|
  consChunk 288 0x80000008b7e9fa7ddaa2aa4c8000000431bb1711a92c25d080000000000000021f3cf8bc <|
  consChunk 288 0x80000001271b1540f0fcf4c18000000153552deb920a867480000003bab31044e78de6d5 <|
  consChunk 288 0x800000001541bf217b400972800000004eb377c67ab3a71e80000000be9d69447629fdb9 <|
  consChunk 288 0x80000000138b24619861824b800000002387a5fa8dd02598800000004b54096d8709f8e2 <|
  consChunk 288 0x8000000006c61df6ccae6968800000000e9a73a46c52c4658000000008fa946c538b7cd1 <|
  consChunk 288 0x8000000008fa40d84c0a418d80000000001d2b38f804b41380000000068b3fe86893a148 <|
  consChunk 288 0x8000000003902dd696a777028000000003b8ebe8fb4a45888000000001ad509b55d19c75 <|
  consChunk 288 0x800000000052ea60e8edd1d780000000035e57b5370cb92b80000000005017e95f736060 <|
  consChunk 288 0x80000000000007a6d0003a838000000000138099ba6faecb80000000034c86dd86e416cb <|
  0x8000000000156fefa35cd5c880000000001597c60cccd0968000000000000002677a430c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7213` pass. -/
theorem node7213_first : firstCheck 7213 node7213 = true := by
  cega

/-- The fields `13` to `24` of the node `7213` pass. -/
theorem node7213_second : fieldsCheck 13 12 7213 node7213 = true := by
  cega

/-- The stored value of the node `7214`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7214 : ℕ :=
  consChunk 288 0x800000000000a16ab684120b7fffffffffff9b2a1878c90a800000000000f1bf9f134d21 <|
  consChunk 288 0x80000000000054a8ba27c2a37ffffffffffffd1ddd75232c7fffffffffffc25aa8c9cfd9 <|
  consChunk 288 0x7fffffffffffe280e49ebf1e80000000000008786587c8808000000000000277f3b0ff01 <|
  consChunk 288 0x80000000000015e6b0c5f65a8000000000001233e8d49804800000000000206fe0ca6fe3 <|
  consChunk 288 0x7ffffffffffffefc639f72267ffffffffffff48e953368cd80000000000018baa4ecaa44 <|
  consChunk 288 0x7ffffffffffffd9db68e5bac7fffffffffffff540595debd7fffffffffffff8ad2219b4c <|
  consChunk 288 0x80000000000005f56e7c7de08000000000000e9daf90922b7ffffffffffff143ad035f8e <|
  consChunk 288 0x7ffffffffffff09fcf48f8897ffffffffffff7fda0a813f5800000000000077e39ee9d8a <|
  consChunk 288 0x800000086ae19a353bdb09328000000421de89255359d8928000000000000037f85617b2 <|
  consChunk 288 0x800000011a2e4db3724fe89180000001435f00f19b38a6368000000389d85c719ef7ebd9 <|
  consChunk 288 0x800000001449ef66e1ab6f58800000004b6f5795ba4110be80000000b5141a21b70f8b2c <|
  consChunk 288 0x8000000012d1524972e2a5568000000021e8942ae4d7fb2b800000004798e4064f1a54a1 <|
  consChunk 288 0x80000000067002a944c9f004800000000deb9b41f4ca386f800000000878bbaf98d9dcc4 <|
  consChunk 288 0x80000000088ee4a0bef2f70f80000000001ce5ba33ef63c48000000006485cfdb91d607c <|
  consChunk 288 0x80000000036b029a14bd345580000000038ce21c95fe786f800000000198a86452c4d334 <|
  consChunk 288 0x8000000000522d233b1ee3c9800000000339806292aafb808000000000507ec86074d65c <|
  consChunk 288 0x800000000000077790ab80a680000000001416ef8b8f60aa800000000323386d61cb551c <|
  0x800000000014e83dcde2eece8000000000150c0f5192035780000000000000026031db32

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7214` pass. -/
theorem node7214_first : firstCheck 7214 node7214 = true := by
  cega

/-- The fields `13` to `24` of the node `7214` pass. -/
theorem node7214_second : fieldsCheck 13 12 7214 node7214 = true := by
  cega

/-- The stored value of the node `7215`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7215 : ℕ :=
  consChunk 288 0x8000000000008769ddd673457fffffffffff7580ec25fd1980000000000104e95f1c3a37 <|
  consChunk 288 0x800000000000490c0a9748288000000000000bbc05ee80977fffffffffffd1f7cf13e529 <|
  consChunk 288 0x7fffffffffffea526cfda63d80000000000004587e7813288000000000000985648ac6a2 <|
  consChunk 288 0x80000000000012d8f075237680000000000015b0309420358000000000001bdddae1a63e <|
  consChunk 288 0x800000000000009690e403067ffffffffffff6d63cac3d8b8000000000001579a16279e1 <|
  consChunk 288 0x7fffffffffffff10d1f5feea7ffffffffffffc977bb1e7077fffffffffffff4b98534512 <|
  consChunk 288 0x800000000000067b3c816dc08000000000000d37916ee8ed7ffffffffffff2c7dd692682 <|
  consChunk 288 0x7ffffffffffff264dc1219d87ffffffffffff84914815a9180000000000008d5c280eb5e <|
  consChunk 288 0x8000000825670e93fd166d5e800000041439c98df676a4f98000000000000070f20282ca <|
  consChunk 288 0x800000010e6b59cb6af743d18000000134b7f68121edc2dc800000035c916d7d3ef43ab9 <|
  consChunk 288 0x800000001365937083e3e83d80000000487b3b2e20fa83ea80000000ac359fbfd69d2caa <|
  consChunk 288 0x80000000122b8f63cac202fd800000002067855754348563800000004429667e1aaf5f34 <|
  consChunk 288 0x800000000620992a77738ad8800000000d47f9313ae46c6780000000080028462ecc1cf3 <|
  consChunk 288 0x80000000082d545c9fe98ec980000000001cadfc7b02422b80000000060b8146e273d4c8 <|
  consChunk 288 0x800000000347cfae12ef9661800000000363ca6d95c8b4988000000001860f8a85715779 <|
  consChunk 288 0x8000000000515ee224c1882b8000000003185d88962fd3f9800000000051313be0a5da57 <|
  consChunk 288 0x800000000000074952409d56800000000014b4a134fb22808000000002fc57a305f8cb91 <|
  0x80000000001462276b73982b8000000000148214224acd2b800000000000000258d8fa61

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7215` pass. -/
theorem node7215_first : firstCheck 7215 node7215 = true := by
  cega

/-- The fields `13` to `24` of the node `7215` pass. -/
theorem node7215_second : fieldsCheck 13 12 7215 node7215 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
