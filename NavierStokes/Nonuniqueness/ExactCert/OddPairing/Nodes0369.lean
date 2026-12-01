/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0357
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2952` to `2959` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2952` to `2959`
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

* `node2952` to `node2959`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2952_first`, `_second` to `node2959_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2952`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2952 : ℕ :=
  consChunk 288 0x80000000000006a85287557f80000000000001ff42d0fb667ffffffffffff755921894fb <|
  consChunk 288 0x80000000000000214ddc63a57ffffffffffffbd1ebf28ba48000000000000069880cd379 <|
  consChunk 288 0x7ffffffffffffef4eaca52d17ffffffffffffea2387eaadd7ffffffffffffd8a6df5b5e1 <|
  consChunk 288 0x7ffffffffffffde3ca174a2a7ffffffffffffe03c25ee10d800000000000005839bbc476 <|
  consChunk 288 0x7ffffffffffffee2513d6728800000000000003f5fc186d480000000000000da828b2186 <|
  consChunk 288 0x7fffffffffffffb954fe851e7fffffffffffffb1ff3ab1888000000000000135cd7e9f72 <|
  consChunk 288 0x7ffffffffffffed3a786b38880000000000000f5322f6d48800000000000004739b14202 <|
  consChunk 288 0x7fffffffffffff697b244cf680000000000000c0477923458000000000000043320daf3f <|
  consChunk 288 0x800000002ac9a5229b8fdde880000000134295dcabd299148000000000000056994282b6 <|
  consChunk 288 0x8000000005c0f3cf5cbe2f1980000000070a2da82b80f6b4800000000fa18299d35803b5 <|
  consChunk 288 0x800000000044c3bb7c65eaa58000000002199e2ad66e98168000000002d9bfc12fe9df1d <|
  consChunk 288 0x800000000078a05d504171f38000000000c1766bb192846080000000011e45ca9566cb4a <|
  consChunk 288 0x800000000017f766ed27781d800000000057fa883da853e9800000000017386fb73d7b62 <|
  consChunk 288 0x800000000022e64b4322af9180000000000b35a7045e88498000000000297d90f7557531 <|
  consChunk 288 0x80000000000fbeee72180bb280000000000bac20beb2a44b80000000000db18764761925 <|
  consChunk 288 0x800000000005bedb0d0dda9d800000000014447260b035c380000000000b9ac879a9da3c <|
  consChunk 288 0x80000000000001fbb406f6f38000000000056dde73e95359800000000008051334663044 <|
  0x8000000000028b66d63e382280000000000294f2950325688000000000000000edc06adb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2952` pass. -/
theorem node2952_first : firstCheck 2952 node2952 = true := by
  cega

/-- The fields `13` to `24` of the node `2952` pass. -/
theorem node2952_second : fieldsCheck 13 12 2952 node2952 = true := by
  cega

/-- The stored value of the node `2953`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2953 : ℕ :=
  consChunk 288 0x800000000000072c805170f780000000000002ab33235f047ffffffffffff6cc53df56ee <|
  consChunk 288 0x800000000000004f46e433967ffffffffffffb82ca34c7d98000000000000029fbac0169 <|
  consChunk 288 0x7ffffffffffffed0b3b8f4cc7ffffffffffffeaa012807ce7ffffffffffffd5f46e31ab2 <|
  consChunk 288 0x7ffffffffffffddbe39961c17ffffffffffffde1f496fe18800000000000006987417fd3 <|
  consChunk 288 0x7ffffffffffffecb066371728000000000000039f361046a80000000000000e613d97bf7 <|
  consChunk 288 0x7fffffffffffffb8703be6f97fffffffffffffb6cf849c00800000000000013f474d2493 <|
  consChunk 288 0x7ffffffffffffec786f6a4f18000000000000106de4306eb800000000000004596b98f33 <|
  consChunk 288 0x7fffffffffffff5eb81b4ecc80000000000000c4ac01f6418000000000000041bc591f29 <|
  consChunk 288 0x800000002bf15e99d6b3389c8000000013bab773cb249f058000000000000057bbf2588f <|
  consChunk 288 0x8000000005ee05e2c3460f24800000000736e94f083385a280000000101affbbae09f220 <|
  consChunk 288 0x800000000045f31b7fc86044800000000229b7fff4f611a28000000002ec70bd8961a206 <|
  consChunk 288 0x80000000007c9f4efceab1268000000000c6ceba8133bfa88000000001264bc908e46f02 <|
  consChunk 288 0x8000000000188ac162e185f980000000005a71f083aa4cef8000000000177e1da7744713 <|
  consChunk 288 0x800000000023c1d90c41ca5080000000000b8e847a1adf3680000000002af33bb9b24af9 <|
  consChunk 288 0x8000000000106ba0a6263ebd80000000000bebc533e6f89f80000000000e04838ec6d98b <|
  consChunk 288 0x800000000005e8a15be87d4a800000000014bc4556a46f6c80000000000c15d4a2343fcb <|
  consChunk 288 0x800000000000020c3ceed1d58000000000058f048357a77580000000000853fdb4236806 <|
  0x8000000000029652ea060d63800000000002a132926ccad68000000000000000f237e1a7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2953` pass. -/
theorem node2953_first : firstCheck 2953 node2953 = true := by
  cega

/-- The fields `13` to `24` of the node `2953` pass. -/
theorem node2953_second : fieldsCheck 13 12 2953 node2953 = true := by
  cega

/-- The stored value of the node `2954`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2954 : ℕ :=
  consChunk 288 0x80000000000007b733da8b78800000000000036127be6e4a7ffffffffffff63c7f04c155 <|
  consChunk 288 0x80000000000000800708b2d57ffffffffffffb2fcf5815817fffffffffffffe682710d9b <|
  consChunk 288 0x7ffffffffffffeaa7e1c7f957ffffffffffffeb2949ca6ce7ffffffffffffd321b15a0ef <|
  consChunk 288 0x7ffffffffffffdd40bfb64957ffffffffffffdbe8942d572800000000000007bc2a21db3 <|
  consChunk 288 0x7ffffffffffffeb28d5df25e8000000000000034213d7b9a80000000000000f2167a3b8f <|
  consChunk 288 0x7fffffffffffffb79ba04e477fffffffffffffbc00b51aac80000000000001490130606e <|
  consChunk 288 0x7ffffffffffffebaf96b8d258000000000000119673ee91e8000000000000043c9f2f799 <|
  consChunk 288 0x7fffffffffffff5372cbe66d80000000000000c9189084ee80000000000000401f3dbd22 <|
  consChunk 288 0x800000002d24d1e82354537a80000000143790ecf81cf3968000000000000058cf4e5647 <|
  consChunk 288 0x80000000061ce90dbee376b38000000007655b9f262bbf0a8000000010995c5b9d28e723 <|
  consChunk 288 0x8000000000472e1823372c9480000000023a718be140fc348000000002ffe035dbadb9b8 <|
  consChunk 288 0x800000000080cbdc7d637b288000000000cc59d5f6092cfe80000000012ea79e6f21fca3 <|
  consChunk 288 0x80000000001923837a0e3fb180000000005cfeed80efc1b3800000000017c3855f3ec626 <|
  consChunk 288 0x800000000024a4eced453b6b80000000000be9fc0a9eabff80000000002c7c06934f6602 <|
  consChunk 288 0x80000000001122023f16915380000000000c2d6652ada48c80000000000e59b1492887be <|
  consChunk 288 0x8000000000061340109234eb800000000015379e96ebd6cd80000000000c95b78550d0ad <|
  consChunk 288 0x800000000000021d683026c9800000000005b0a8c225863d800000000008a70065ee0444 <|
  0x800000000002a181e643b8a7800000000002adc2a1b19abf8000000000000000f6cbdcc7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2954` pass. -/
theorem node2954_first : firstCheck 2954 node2954 = true := by
  cega

/-- The fields `13` to `24` of the node `2954` pass. -/
theorem node2954_second : fieldsCheck 13 12 2954 node2954 = true := by
  cega

/-- The stored value of the node `2955`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2955 : ℕ :=
  consChunk 288 0x8000000000000848b7941ed380000000000004219ead25bf7ffffffffffff5a5c8dc8fc2 <|
  consChunk 288 0x80000000000000b3b18237247ffffffffffffad8d0a2983c7fffffffffffff9eea58ac4c <|
  consChunk 288 0x7ffffffffffffe8231ca61397ffffffffffffebbfebb26267ffffffffffffd02d597fac8 <|
  consChunk 288 0x7ffffffffffffdcc475e72977ffffffffffffd996e7e1469800000000000008ef5c385df <|
  consChunk 288 0x7ffffffffffffe98d881ea54800000000000002de395b62b80000000000000fe8d4243d4 <|
  consChunk 288 0x7fffffffffffffb6d9aa3ffc7fffffffffffffc1980b26628000000000000152fc2eaf8c <|
  consChunk 288 0x7ffffffffffffeadfba4f0f7800000000000012cd6cb20f78000000000000041d0b27d48 <|
  consChunk 288 0x7fffffffffffff47a5a4d9b280000000000000cd8b067102800000000000003e587b42fc <|
  consChunk 288 0x800000002e6496e26c1c3f968000000014b95f7c16620ecb8000000000000059d120f6ad <|
  consChunk 288 0x80000000064db43ec8469ea38000000007959b727d82c41380000000111cd49db58c980b <|
  consChunk 288 0x800000000048757985fb730a80000000024bd2a09961d6a6800000000314186bb06f33c6 <|
  consChunk 288 0x8000000000852865f091390d8000000000d21a59b904eb9e8000000001375df6e75bbd55 <|
  consChunk 288 0x800000000019c1f0582ff16a80000000005fa27d904aad2f80000000001808a37f603fe8 <|
  consChunk 288 0x8000000000258fe9cdea698180000000000c481cf27efb1580000000002e190c16de5087 <|
  consChunk 288 0x800000000011e2a30d8091fd80000000000c7119cf99c54880000000000eb129c3465bbc <|
  consChunk 288 0x8000000000063eb38ee0d043800000000015b6a695ebe4e980000000000d1a9b554d5d7f <|
  consChunk 288 0x800000000000022f3d048cca800000000005d2c6561c49b0800000000008fe5401b9e607 <|
  0x800000000002acf5b0f08def800000000002baa52591ff258000000000000000fb7d410b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2955` pass. -/
theorem node2955_first : firstCheck 2955 node2955 = true := by
  cega

/-- The fields `13` to `24` of the node `2955` pass. -/
theorem node2955_second : fieldsCheck 13 12 2955 node2955 = true := by
  cega

/-- The stored value of the node `2956`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2956 : ℕ :=
  consChunk 288 0x80000000000008e159c3fa0880000000000004ed1c9d170f7ffffffffffff507e303ceee <|
  consChunk 288 0x80000000000000ea6bce82367ffffffffffffa7da10dcaef7fffffffffffff52fe518bd7 <|
  consChunk 288 0x7ffffffffffffe57b4ff97467ffffffffffffec64c3346d47ffffffffffffcd16034bfd7 <|
  consChunk 288 0x7ffffffffffffdc49a7a26bc7ffffffffffffd72914e796380000000000000a32b5192bc <|
  consChunk 288 0x7ffffffffffffe7dd9476ed28000000000000027345c8a3c800000000000010b7b4788e2 <|
  consChunk 288 0x7fffffffffffffb62ce3c31b7fffffffffffffc79b2bf56c800000000000015d391d7ccf <|
  consChunk 288 0x7ffffffffffffea08a78b07b800000000000014137241030800000000000003fa82624e5 <|
  consChunk 288 0x7fffffffffffff3b4ad3499180000000000000d2011a106e800000000000003c659ac964 <|
  consChunk 288 0x800000002fb14b311304197d800000001540629609692f1d800000000000005abee5d8e4 <|
  consChunk 288 0x8000000006807edb7fa3b78c8000000007c7bfe42deaf5fc8000000011a5a642c594994e <|
  consChunk 288 0x800000000049ca08e0f5b85780000000025de3152e6050f980000000032923a54b4755c0 <|
  consChunk 288 0x800000000089b74f46cec0f18000000000d812d124e7d478800000000140737a06303ab2 <|
  consChunk 288 0x80000000001a664f90497a118000000000625d950ec9fd778000000000184d6c76752c63 <|
  consChunk 288 0x8000000000268330de08def080000000000ca8f739f7487e80000000002fcb6a2b7e89cb <|
  consChunk 288 0x800000000012ae15ecca2ab880000000000cb6f6ebc1032480000000000f0b021be989ed <|
  consChunk 288 0x8000000000066af7db1bbaaf80000000001639843b328d9c80000000000da4ab94386e51 <|
  consChunk 288 0x8000000000000241c303916f800000000005f55814c4f71d8000000000095a332210400e <|
  0x800000000002b8afd790fe9e800000000002c7dc2bb9fe468000000000000001004cfbee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2956` pass. -/
theorem node2956_first : firstCheck 2956 node2956 = true := by
  cega

/-- The fields `13` to `24` of the node `2956` pass. -/
theorem node2956_second : fieldsCheck 13 12 2956 node2956 = true := by
  cega

/-- The stored value of the node `2957`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2957 : ℕ :=
  consChunk 288 0x80000000000009816ce7318980000000000005c42d5df8617ffffffffffff4627b042a0f <|
  consChunk 288 0x80000000000001245dfa3fd87ffffffffffffa1e10fdcd6c7fffffffffffff0285e71d82 <|
  consChunk 288 0x7ffffffffffffe2aec2557247ffffffffffffed18aa63bd17ffffffffffffc9da34598e2 <|
  consChunk 288 0x7ffffffffffffdbd0ab7cec27ffffffffffffd49dd7850cc80000000000000b86ee4457c <|
  consChunk 288 0x7ffffffffffffe618029ff5f80000000000000200d36ab048000000000000118e3f62315 <|
  consChunk 288 0x7fffffffffffffb597d65a527fffffffffffffce1034f1ea8000000000000167b8926bad <|
  consChunk 288 0x7ffffffffffffe92a2df371c8000000000000156932d0ac7800000000000003d4d557ef3 <|
  consChunk 288 0x7fffffffffffff2e5c40a2bf80000000000000d6785a7b27800000000000003a43e17e88 <|
  consChunk 288 0x80000000310b9236a674ecc58000000015ccdc00dbd08acc800000000000005b95be6198 <|
  consChunk 288 0x8000000006b560ae86e1dbeb8000000007fbe0308af348d48000000012341095176822f6 <|
  consChunk 288 0x80000000004b2c8f40436a3d800000000270aab6cf88f7ee80000000033f0c1cd4b9dd3b <|
  consChunk 288 0x80000000008e7afded85af988000000000de45ae3274fa8c800000000149ecc2b8cab6c0 <|
  consChunk 288 0x80000000001b10ed86622dfa800000000065311a2358ae0080000000001891cab077a272 <|
  consChunk 288 0x8000000000277f2079393dde80000000000d0c9badc6941480000000003194410cf12e98 <|
  consChunk 288 0x80000000001384f05657e89880000000000cff169d7345c780000000000f674a5a12d9c1 <|
  consChunk 288 0x8000000000069808b6e2ca65800000000016c05c45e3f2b980000000000e341510333d2b <|
  consChunk 288 0x800000000000025502280c238000000000061858b1e5bcbd800000000009bada2eaf4231 <|
  0x800000000002c4b233052f92800000000002d56a1633253a8000000000000001053c03f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2957` pass. -/
theorem node2957_first : firstCheck 2957 node2957 = true := by
  cega

/-- The fields `13` to `24` of the node `2957` pass. -/
theorem node2957_second : fieldsCheck 13 12 2957 node2957 = true := by
  cega

/-- The stored value of the node `2958`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2958 : ℕ :=
  consChunk 288 0x8000000000000a2947ea56dd80000000000006a7643305557ffffffffffff3b53a1fb7a5 <|
  consChunk 288 0x8000000000000161b2c7ff727ffffffffffff9b9ee1d4d367ffffffffffffead45147bf4 <|
  consChunk 288 0x7ffffffffffffdfbb9b2793a7ffffffffffffeddc8bd4d267ffffffffffffc6785a223a7 <|
  consChunk 288 0x7ffffffffffffdb59e421e9e7ffffffffffffd1f3d68047380000000000000cecd0c0c70 <|
  consChunk 288 0x7ffffffffffffe43bc9855898000000000000018677757528000000000000126cb130598 <|
  consChunk 288 0x7fffffffffffffb51d0ac6347fffffffffffffd4fdc6019a80000000000001727ada8ac3 <|
  consChunk 288 0x7ffffffffffffe8441fa5fc1800000000000016cf678192c800000000000003abd214a85 <|
  consChunk 288 0x7fffffffffffff20d393490c80000000000000daee2caede8000000000000037f048a3a8 <|
  consChunk 288 0x8000000032741598fbdc108a80000000165f102b34019117800000000000005c526b423d <|
  consChunk 288 0x8000000006ec720182847bcf80000000083213d1d82fcd1b8000000012c854ad5fb762d1 <|
  consChunk 288 0x80000000004c9dd7234bd60f8000000002843150d75814f9800000000355dc107a3fcb8e <|
  consChunk 288 0x80000000009375dcca5cf5698000000000e4b54c8d8ae091800000000153ce6778e0ea9d <|
  consChunk 288 0x80000000001bc21bb500aff88000000000681de5b99f2ccb800000000018d59ec0686b67 <|
  consChunk 288 0x8000000000288414c68f1f6c80000000000d731ba8500d8980000000003374b51bcced44 <|
  consChunk 288 0x80000000001467cb063e2c7a80000000000d4993a58d232380000000000fc60da091cc02 <|
  consChunk 288 0x800000000006c5e19e31c1978000000000174b51912e899f80000000000ec905c0282c42 <|
  consChunk 288 0x800000000000026902d5c3448000000000063bc2d678f9b180000000000a208783807cc1 <|
  0x800000000002d0feb3fa296d800000000002e3516117957480000000000000010a4b5915

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2958` pass. -/
theorem node2958_first : firstCheck 2958 node2958 = true := by
  cega

/-- The fields `13` to `24` of the node `2958` pass. -/
theorem node2958_second : fieldsCheck 13 12 2958 node2958 = true := by
  cega

/-- The stored value of the node `2959`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2959 : ℕ :=
  consChunk 288 0x8000000000000ad946306f1180000000000007975bf1a76d7ffffffffffff2ffc54c1ac5 <|
  consChunk 288 0x80000000000001a297b09f417ffffffffffff951036366fd7ffffffffffffe52fc43570f <|
  consChunk 288 0x7ffffffffffffdc9fe2d81c47ffffffffffffeeb163419987ffffffffffffc2eecb1ea35 <|
  consChunk 288 0x7ffffffffffffdae5c0811237ffffffffffffcf29a34341e80000000000000e65341994a <|
  consChunk 288 0x7ffffffffffffe247cf5d5bd80000000000000103c1ba69c800000000000013534aaa2bb <|
  consChunk 288 0x7fffffffffffffb4bf15ce717fffffffffffffdc6b02c1b1800000000000017d7ff8671c <|
  consChunk 288 0x7ffffffffffffe7565167a1780000000000001846d41d0928000000000000037f441ad28 <|
  consChunk 288 0x7fffffffffffff12aa31b6fe80000000000000df5fc0c46e8000000000000035677c0a01 <|
  consChunk 288 0x8000000033eb866de216e51a8000000016f746c51efc3513800000000000005cf14b27f1 <|
  consChunk 288 0x800000000725cbe1ddad01e380000000086a72d8311eaa2b800000001362b60b3e94e322 <|
  consChunk 288 0x80000000004e1eb0e05f5c9e8000000002987ecb9e83ab7b80000000036d9df225e6eddb <|
  consChunk 288 0x800000000098aa660dcd70d88000000000eb6400bdcc99ae80000000015e1d11fcfacd89 <|
  consChunk 288 0x80000000001c7a30d3efa55180000000006b24c9aeff15c780000000001918c181f23f17 <|
  consChunk 288 0x800000000029926a0a32ce6380000000000ddc88b3f8f7f98000000000356df34cac1bb6 <|
  consChunk 288 0x8000000000155743a4df688880000000000d968a9152215d800000000010275399a89add <|
  consChunk 288 0x800000000006f47da147475f800000000017da8633bed1e580000000000f63ac843e2f46 <|
  consChunk 288 0x800000000000027dcddf678c8000000000065f911900715380000000000a8b7bd345ef10 <|
  0x800000000002dd9761ac5ee0800000000002f194a6d8739180000000000000010f7c0521

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2959` pass. -/
theorem node2959_first : firstCheck 2959 node2959 = true := by
  cega

/-- The fields `13` to `24` of the node `2959` pass. -/
theorem node2959_second : fieldsCheck 13 12 2959 node2959 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
