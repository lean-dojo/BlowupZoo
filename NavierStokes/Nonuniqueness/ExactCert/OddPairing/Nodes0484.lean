/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0472
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3872` to `3879` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3872` to `3879`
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

* `node3872` to `node3879`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3872_first`, `_second` to `node3879_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3872`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3872 : ℕ :=
  consChunk 288 0x7ffffffffffffceff7c59ebd7ffffffffffffc9141a889308000000000000366405d214f <|
  consChunk 288 0x7ffffffffffffe6377b0895180000000000001f6571d9461800000000000026bf2043963 <|
  consChunk 288 0x80000000000000fba3658cb27fffffffffffff972793b352800000000000013a2179bd6d <|
  consChunk 288 0x7fffffffffffffb4d79c115580000000000000882f0d9aa07fffffffffffff41db7f8585 <|
  consChunk 288 0x800000000000005ced2aeb158000000000000047292cd05c7fffffffffffff9ad49fc573 <|
  consChunk 288 0x800000000000001c58b185887fffffffffffffa6b20ad7a87fffffffffffffebb850a176 <|
  consChunk 288 0x80000000000000141b335e457fffffffffffffc9f462aa0480000000000000413c42ce97 <|
  consChunk 288 0x800000000000002b65338dec800000000000000d84fa44fd800000000000003c75aaf8c2 <|
  consChunk 288 0x800000037875ab3cd629f015800000035a31adbda9ec2fa57ffffffffffffff62ef1d822 <|
  consChunk 288 0x800000014947f3d985a2ee3a80000001dcee7d28ebe0de4380000002d9d0dfb01946fe0d <|
  consChunk 288 0x80000000108924a41f5137468000000090d2e837fd7f601480000000ea8c010f555e2284 <|
  consChunk 288 0x80000000202f0c43c1cb5174800000003c9395cca2b924e28000000063386bc68edd49e3 <|
  consChunk 288 0x8000000004e953db953cb69f800000001268a52a34ad9b71800000000aac3d5876dc9919 <|
  consChunk 288 0x800000000a345494cba8fbe98000000000db818109bc5079800000000e1bb43cf836c1f1 <|
  consChunk 288 0x8000000004b4e8aff122a8258000000004d6d5389073008c800000000295f48045b72de1 <|
  consChunk 288 0x80000000005da1b2baffef698000000004f0a5593cb8c677800000000094c329be670445 <|
  consChunk 288 0x800000000000000012c45da880000000003edad1f34df4c68000000002a18a9f1d57c4d3 <|
  0x800000000005db0c26352974800000000005da60e38cee9e8000000000000000014c1f8b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3872` pass. -/
theorem node3872_first : firstCheck 3872 node3872 = true := by
  cega

/-- The fields `13` to `24` of the node `3872` pass. -/
theorem node3872_second : fieldsCheck 13 12 3872 node3872 = true := by
  cega

/-- The stored value of the node `3873`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3873 : ℕ :=
  consChunk 288 0x7ffffffffffffcf2dd53b2007ffffffffffffc94f762e40c800000000000036258cc939d <|
  consChunk 288 0x7ffffffffffffe6430dfb87e80000000000001f525357b1e800000000000026a0f2fdabe <|
  consChunk 288 0x80000000000000fb7c76e7717fffffffffffff97405bc4048000000000000139c67c7f7d <|
  consChunk 288 0x7fffffffffffffb4c82f4de180000000000000882fd2a31f7fffffffffffff41e1c03e63 <|
  consChunk 288 0x800000000000005ce5ecb23b8000000000000046b105ffc67fffffffffffff9ace4a338c <|
  consChunk 288 0x800000000000001c7c444c817fffffffffffffa6d860eab87fffffffffffffebfb6e106a <|
  consChunk 288 0x8000000000000014089e48b97fffffffffffffc9e244b4bb80000000000000411b5993f6 <|
  consChunk 288 0x800000000000002b8fa4170c800000000000000d7c90b187800000000000003c8fa34d92 <|
  consChunk 288 0x8000000373515c261ffc975180000003550fd318f0442a267ffffffffffffff62c19b737 <|
  consChunk 288 0x8000000147bf336c20bb813180000001da86c99e7825c51a80000002d5d867fd97bf6404 <|
  consChunk 288 0x800000001079cf51ffc1dbd1800000009044e74882a6aa1580000000e98b2e736f8979e1 <|
  consChunk 288 0x8000000020251918672c5e8b800000003c6fa8b9cd9d829d8000000062e6e5102c15502e <|
  consChunk 288 0x8000000004df50517eb4b65780000000126cb127e8e31b30800000000aac0d27212eba1f <|
  consChunk 288 0x800000000a331f632903ac278000000000dba7a99bcb939a800000000e21b95fa643ce18 <|
  consChunk 288 0x8000000004be17b72a970cb08000000004d241a73ee36bbb80000000029e6140459397c6 <|
  consChunk 288 0x80000000005d6fefee9ee8de8000000004f64cea0787d0a0800000000094d20e4f6658fe <|
  consChunk 288 0x800000000000000012979a1a80000000003e3859e1c213ea8000000002a5716109413bab <|
  0x800000000005d19813e1fdd6800000000005d0ed7f5e470580000000000000000149fe76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3873` pass. -/
theorem node3873_first : firstCheck 3873 node3873 = true := by
  cega

/-- The fields `13` to `24` of the node `3873` pass. -/
theorem node3873_second : fieldsCheck 13 12 3873 node3873 = true := by
  cega

/-- The stored value of the node `3874`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3874 : ℕ :=
  consChunk 288 0x7ffffffffffffcf5de2af8607ffffffffffffc98c9ea1ea8800000000000035e55a96491 <|
  consChunk 288 0x7ffffffffffffe64fa6ae6f980000000000001f3dfe065158000000000000268157178a7 <|
  consChunk 288 0x80000000000000fb4b95b1727fffffffffffff975d52674080000000000001395ee9f703 <|
  consChunk 288 0x7fffffffffffffb4bba7fd2f80000000000000882b7e94447fffffffffffff41ef5d600f <|
  consChunk 288 0x800000000000005cdb30351b80000000000000463691b8a57fffffffffffff9acba5cc35 <|
  consChunk 288 0x800000000000001c9f0195507fffffffffffffa702812ee67fffffffffffffec3f969a61 <|
  consChunk 288 0x8000000000000013f45084c47fffffffffffffc9d26237858000000000000040f6e72e81 <|
  consChunk 288 0x800000000000002bb8218e64800000000000000d72990be2800000000000003ca695ec2e <|
  consChunk 288 0x800000036e228b28c16754e5800000034fe40813fb4521ac7ffffffffffffff62abc3cb2 <|
  consChunk 288 0x80000001463242357cb2db0480000001d819346ffc2c1b2180000002d1d71d0bbb897966 <|
  consChunk 288 0x80000000106a2f766d60425f800000008fb4901f804216c780000000e887206e999ff314 <|
  consChunk 288 0x80000000201a00428b20bdf1800000003c4a09a12c0fd7ac8000000062934aee619463ab <|
  consChunk 288 0x8000000004d538158ceae11880000000126fe9e923121f52800000000aab69fe68faa82b <|
  consChunk 288 0x800000000a3193f6eacd61398000000000dbc2f2901a4fbe800000000e2721a30cd19fe4 <|
  consChunk 288 0x8000000004c7295e4105bfeb8000000004cd959b28935d638000000002a6af0e3e3e71a0 <|
  consChunk 288 0x80000000005d537c510912258000000004fbe643f8d4d345800000000094efd700eb2b55 <|
  consChunk 288 0x8000000000000000126ab71f80000000003da319ed91b7848000000002a96dca9f584715 <|
  0x800000000005c81ce1b08e62800000000005c772fe11f8b780000000000000000147dc11

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3874` pass. -/
theorem node3874_first : firstCheck 3874 node3874 = true := by
  cega

/-- The fields `13` to `24` of the node `3874` pass. -/
theorem node3874_second : fieldsCheck 13 12 3874 node3874 = true := by
  cega

/-- The stored value of the node `3875`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3875 : ℕ :=
  consChunk 288 0x7ffffffffffffcf8fa1ec0247ffffffffffffc9cb90524b0800000000000035a372f1802 <|
  consChunk 288 0x7ffffffffffffe65d44d7cd180000000000001f2872cf5bf800000000000026604e4cdd0 <|
  consChunk 288 0x80000000000000fb10baff237fffffffffffff977e7964f78000000000000138eabf6a1d <|
  consChunk 288 0x7fffffffffffffb4b20b06cc8000000000000088220ad8947fffffffffffff42045f1230 <|
  consChunk 288 0x800000000000005cccf206a68000000000000045b9dad26d7fffffffffffff9accb82a00 <|
  consChunk 288 0x800000000000001cc0e051de7fffffffffffffa73069ca497fffffffffffffec84c09c88 <|
  consChunk 288 0x8000000000000013de51bd8c7fffffffffffffc9c4c45f2a8000000000000040cef09b5d <|
  consChunk 288 0x800000000000002bde996f9d800000000000000d671bf50c800000000000003cba769036 <|
  consChunk 288 0x8000000368e9027c8a8813ab800000034aae1d3443530e6d7ffffffffffffff62ad21529 <|
  consChunk 288 0x8000000144a10575fc221fe980000001d5a5985eb65c5eb280000002cdcccbf0315c44c5 <|
  consChunk 288 0x80000000105a4410b0056470800000008f21d93f7a9fc4fc80000000e77fc4f9918b132e <|
  consChunk 288 0x80000000200dbe772e888c52800000003c22b4fc6a8de2cf80000000623d9820aa79f2ee <|
  consChunk 288 0x8000000004cb0b294ab9f6af8000000012724ace87216567800000000aaa522585abc16b <|
  consChunk 288 0x800000000a2faf69fbbc9ea68000000000dbd23778c101e7800000000e2be7db9f29a83f <|
  consChunk 288 0x8000000004d018db0caeb86d8000000004c8d0208c23c9b68000000002aeda020fcd1844 <|
  consChunk 288 0x80000000005d4cb2392f182d8000000005016d0ca0f0c9c88000000000951bf7a76f204c <|
  consChunk 288 0x8000000000000000123db5f980000000003d1c1e929db1838000000002ad7c901f20a13e <|
  0x800000000005be9a71253392800000000005bdf14127146f80000000000000000145b862

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3875` pass. -/
theorem node3875_first : firstCheck 3875 node3875 = true := by
  cega

/-- The fields `13` to `24` of the node `3875` pass. -/
theorem node3875_second : fieldsCheck 13 12 3875 node3875 = true := by
  cega

/-- The stored value of the node `3876`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3876 : ℕ :=
  consChunk 288 0x7ffffffffffffcfc30d8e6807ffffffffffffca0c44f7e7f8000000000000355fdc2ef0c <|
  consChunk 288 0x7ffffffffffffe66be66499180000000000001f11b497c568000000000000263ddc93beb <|
  consChunk 288 0x80000000000000facbf5789c7fffffffffffff97a3ca1bdc80000000000001386a124469 <|
  consChunk 288 0x7fffffffffffffb4ab5492a48000000000000088137f13a27fffffffffffff4220bb3f8a <|
  consChunk 288 0x800000000000005cbb39313580000000000000453aedeacb7fffffffffffff9ad17b042b <|
  consChunk 288 0x800000000000001ce1de2e497fffffffffffffa762119e5c7fffffffffffffeccae550de <|
  consChunk 288 0x8000000000000013c6a78b767fffffffffffffc9b96ce44e8000000000000040a37d26c5 <|
  consChunk 288 0x800000000000002c02fd2331800000000000000d5a1fb7da800000000000003ccb3ec6d6 <|
  consChunk 288 0x8000000363a4c7e0cb59bfd980000003456e19f8828ec2ed7ffffffffffffff62c55aa40 <|
  consChunk 288 0x80000001430b81e70f17409680000001d32bf88e66b18bc080000002c9b97867424c8b76 <|
  consChunk 288 0x80000000104a0e2885d39640800000008e8cca4d4d87e22080000000e675231024cdafa9 <|
  consChunk 288 0x80000000200055179203ffab800000003bf9afbfeb45f6bb8000000061e5d445d7e6f892 <|
  consChunk 288 0x8000000004c0c9863d8656a4800000001273d1eb16748c49800000000aa8c585348aaa0a <|
  consChunk 288 0x800000000a2d6fe39426d6248000000000dbd40501d68e5d800000000e3008c8f0399193 <|
  consChunk 288 0x8000000004d8e1cac38807958000000004c3f036c16207648000000002b6de49faf99af1 <|
  consChunk 288 0x80000000005d5b5db11aa9d4800000000506dd501cb78c59800000000095555def881cdc <|
  consChunk 288 0x8000000000000000121097e580000000003ca4112f696bf28000000002b19a7e184a9444 <|
  0x800000000005b5112ba1f95e800000000005b468b1fa87cf80000000000000000143936f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3876` pass. -/
theorem node3876_first : firstCheck 3876 node3876 = true := by
  cega

/-- The fields `13` to `24` of the node `3876` pass. -/
theorem node3876_second : fieldsCheck 13 12 3876 node3876 = true := by
  cega

/-- The stored value of the node `3877`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3877 : ℕ :=
  consChunk 288 0x7ffffffffffffcff81e5a2587ffffffffffffca4eb45e08d8000000000000351a9e7bb00 <|
  consChunk 288 0x7ffffffffffffe67b87f21e480000000000001ef9c7b53f98000000000000261a077dd89 <|
  consChunk 288 0x80000000000000fa7d63d9f47fffffffffffff97cd37ac008000000000000137dd09cd0f <|
  consChunk 288 0x7fffffffffffffb4a77a24b48000000000000087ffeda3957fffffffffffff42445a2296 <|
  consChunk 288 0x800000000000005ca614ab708000000000000044b9d8a4757fffffffffffff9ad9df0a72 <|
  consChunk 288 0x800000000000001d01fe229f7fffffffffffffa7976a3a2f7fffffffffffffed1200659c <|
  consChunk 288 0x8000000000000013ad55a71a7fffffffffffffc9b057d1918000000000000040749584b7 <|
  consChunk 288 0x800000000000002c2540c2b1800000000000000d4ba89827800000000000003cd8ec55f4 <|
  consChunk 288 0x800000035e5614804fe105178000000340243554768847777ffffffffffffff62f42e29e <|
  consChunk 288 0x800000014171d785932508c280000001d0ac7afda0feacc580000002c59d5549d1f38b3e <|
  consChunk 288 0x800000001039909489507856800000008df57a0f9e4e5ad680000000e567578374393591 <|
  consChunk 288 0x800000001ff1c9f09edc8b73800000003bcf06af359a6fa580000000618c128f975a6781 <|
  consChunk 288 0x8000000004b67321337849ba8000000012747ffe930fe5bc800000000aa6c59a1f4bf9ca <|
  consChunk 288 0x800000000a2ad485d8e7c1a58000000000dbc6b92490bb70800000000e3383152342946f <|
  consChunk 288 0x8000000004e180461860eb608000000004bef4d41597c45f8000000002beb854a575777a <|
  consChunk 288 0x80000000005d7ed6bfa61dac80000000050c337ed80875538000000000959a8e873c3a13 <|
  consChunk 288 0x800000000000000011e35e2580000000003c3b46e32de88e8000000002b5c479ba77441f <|
  0x800000000005ab81e46edfd7800000000005aada23cf557c800000000000000001416d3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3877` pass. -/
theorem node3877_first : firstCheck 3877 node3877 = true := by
  cega

/-- The fields `13` to `24` of the node `3877` pass. -/
theorem node3877_second : fieldsCheck 13 12 3877 node3877 = true := by
  cega

/-- The stored value of the node `3878`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3878 : ℕ :=
  consChunk 288 0x7ffffffffffffd02ecc552607ffffffffffffca92d58fade800000000000034d3c2bb0fd <|
  consChunk 288 0x7ffffffffffffe68c258cafa80000000000001ee0b1190cb800000000000025f4d545e43 <|
  consChunk 288 0x80000000000000fa252c18057fffffffffffff97fab26d2e800000000000013743d52b6b <|
  consChunk 288 0x7fffffffffffffb4a66e214c8000000000000087e76ddd0f7fffffffffffff426f1db4aa <|
  consChunk 288 0x800000000000005c8d9725b0800000000000004436a8b8977fffffffffffff9ae5d0aa70 <|
  consChunk 288 0x800000000000001d2145e7887fffffffffffffa7d062dc7c7fffffffffffffed5a0f0770 <|
  consChunk 288 0x8000000000000013925e8c887fffffffffffffc9a97e6da980000000000000404242b2e3 <|
  consChunk 288 0x800000000000002c45595b2b800000000000000d3bb99b20800000000000003ce37ed956 <|
  consChunk 288 0x8000000358fd41bfd32d7365800000033ad0c3f84c1da5a87ffffffffffffff633967fe1 <|
  consChunk 288 0x800000013fd4375aa0c0214180000001ce275b6080f188f580000002c178b2ccc44e104b <|
  consChunk 288 0x800000001028cf5991eea04d800000008d5c090fee622db680000000e4568cf45134813d <|
  consChunk 288 0x800000001fe226084d66913f800000003ba2cbfc4a3281be8000000061306de5303d17e1 <|
  consChunk 288 0x8000000004ac07ef7709ce5480000000127457e230f72566800000000aa455124f457e6d <|
  consChunk 288 0x800000000a27dd28ef1cde248000000000dba8adda6d75a1800000000e3656f05bd20556 <|
  consChunk 288 0x8000000004e9f0d9bf3414a78000000004b9dcec61a6e8a38000000002c664ed333cfd7f <|
  consChunk 288 0x80000000005db62f268943c18000000005116c55fea3ee43800000000095e9d4fd2ad6d1 <|
  consChunk 288 0x800000000000000011b609fb80000000003be1de0722cb868000000002b9f779b2e1e4d5 <|
  0x800000000005a1edaf5457e3800000000005a146aa6902c58000000000000000013f45d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3878` pass. -/
theorem node3878_first : firstCheck 3878 node3878 = true := by
  cega

/-- The fields `13` to `24` of the node `3878` pass. -/
theorem node3878_second : fieldsCheck 13 12 3878 node3878 = true := by
  cega

/-- The stored value of the node `3879`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3879 : ℕ :=
  consChunk 288 0x7ffffffffffffd0671005f1a7ffffffffffffcad8a02606a8000000000000348b5144223 <|
  consChunk 288 0x7ffffffffffffe69dbb8904a80000000000001ec6755ec80800000000000025ce4bbf314 <|
  consChunk 288 0x80000000000000f9c3711f9d7fffffffffffff982c2becdd80000000000001369e9ff00e <|
  consChunk 288 0x7fffffffffffffb4a823f2a28000000000000087ca1548247fffffffffffff42a0ea5a56 <|
  consChunk 288 0x800000000000005c71d21d848000000000000043b16b0f5d7fffffffffffff9af53db064 <|
  consChunk 288 0x800000000000001d3fbade4c7fffffffffffffa80cebdb747fffffffffffffeda30e951f <|
  consChunk 288 0x800000000000001375c46a067fffffffffffffc9a4daa3b080000000000000400c8ce2e4 <|
  consChunk 288 0x800000000000002c633b1260800000000000000d2a559b3c800000000000003ceaf51e07 <|
  consChunk 288 0x80000003539aaf4d56c7260680000003357420654f100e137ffffffffffffff6394d3fea <|
  consChunk 288 0x800000013e32d58eff8f1ad680000001cb9cd9542fae0b6880000002bd4be68b9467dbf0 <|
  consChunk 288 0x800000001017cec6ebab5058800000008cc09a10c282848080000000e342f0c27a505784 <|
  consChunk 288 0x800000001fd173bc9184542e800000003b7513b897e3800e8000000060d30351aaa859d0 <|
  consChunk 288 0x8000000004a187ecc11c853f8000000012735d87db976a51800000000aa1772b47838959 <|
  consChunk 288 0x800000000a2489f2fd468b7c8000000000db7864afdb338f800000000e38855e6471c2f1 <|
  consChunk 288 0x8000000004f230651ac62cac8000000004b4a778fa0ff5ad8000000002cde14325b36bda <|
  consChunk 288 0x80000000005e00692c4bfce680000000051684b814606586800000000096417ba1677590 <|
  consChunk 288 0x800000000000000011889cb080000000003b97e35b2b56b48000000002be307967bb96ed <|
  0x8000000000059855b196f17e80000000000597af6b07334b8000000000000000013d1d37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3879` pass. -/
theorem node3879_first : firstCheck 3879 node3879 = true := by
  cega

/-- The fields `13` to `24` of the node `3879` pass. -/
theorem node3879_second : fieldsCheck 13 12 3879 node3879 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
