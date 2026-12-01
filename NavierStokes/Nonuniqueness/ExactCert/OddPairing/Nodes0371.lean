/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0359
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2968` to `2975` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2968` to `2975`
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

* `node2968` to `node2975`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2968_first`, `_second` to `node2975_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2968`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2968 : ℕ :=
  consChunk 288 0x80000000000012b9dc1f1f6e80000000000012b6f6b0fe897fffffffffffeaebb3be8798 <|
  consChunk 288 0x80000000000004acb3c9ec817ffffffffffff4a35e387df17ffffffffffffa15033a5077 <|
  consChunk 288 0x7ffffffffffffb810d31207d7fffffffffffff9e9156315c7ffffffffffff9af14e590ec <|
  consChunk 288 0x7ffffffffffffd7a35ff18fe7ffffffffffffaf59d17470880000000000001f799a1c91b <|
  consChunk 288 0x7ffffffffffffcbb81f7d3757fffffffffffffa9eb50d0b680000000000001d03a5e2e24 <|
  consChunk 288 0x7fffffffffffffb8cf25c933800000000000003b18c1127480000000000001ebf9adfea4 <|
  consChunk 288 0x7ffffffffffffdd8536ac5438000000000000290dee34b66800000000000001269889f6a <|
  consChunk 288 0x7ffffffffffffe724f1ee0bd8000000000000103fd2b112e8000000000000012a8fb8933 <|
  consChunk 288 0x8000000044476041f9c24b53800000001d97c2166ebe3050800000000000005a430d3ad1 <|
  consChunk 288 0x8000000009a43ab331f3cfb2800000000ada90e13c6ff91b800000001a175cca3ee4a12c <|
  consChunk 288 0x80000000005f12f83104e2748000000003786aeb025013f980000000047664a66b2ad372 <|
  consChunk 288 0x8000000000d39b8922cf69298000000001348994c08b895b8000000001d1d44df214e0c8 <|
  consChunk 288 0x8000000000246bfc56b810df80000000008ba4d309b9aafc80000000001b3f86fb286ec5 <|
  consChunk 288 0x8000000000350676d509afac8000000000121eec066b6e4780000000004c7c236818e1ab <|
  consChunk 288 0x80000000002074c8fd2b21b2800000000010d057ee557c328000000000140d65462014b8 <|
  consChunk 288 0x800000000008b4c56f6a297c80000000001dbf7e2da8695f800000000015f2fec45e1923 <|
  consChunk 288 0x80000000000003632c19fa82800000000007aeb8abf105d980000000000f6c9006c63715 <|
  0x8000000000036034b0f8afc480000000000383cd6899bbbc800000000000000144cf124d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2968` pass. -/
theorem node2968_first : firstCheck 2968 node2968 = true := by
  cega

/-- The fields `13` to `24` of the node `2968` pass. -/
theorem node2968_second : fieldsCheck 13 12 2968 node2968 = true := by
  cega

/-- The stored value of the node `2969`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2969 : ℕ :=
  consChunk 288 0x80000000000013d225449cfe800000000000144e0ff49e797fffffffffffe9cd938e8453 <|
  consChunk 288 0x800000000000051ced8526267ffffffffffff3fd85a20ba17ffffffffffff9781a84ca76 <|
  consChunk 288 0x7ffffffffffffb2ded0aeee47fffffffffffffbab1e62dd37ffffffffffff9574d46c5e0 <|
  consChunk 288 0x7ffffffffffffd76aae637137ffffffffffffaaf1e4dc7b0800000000000021de4309bcd <|
  consChunk 288 0x7ffffffffffffc88f37555607fffffffffffff9aa8f0d01180000000000001e4712d4f19 <|
  consChunk 288 0x7fffffffffffffba72e0c364800000000000004962d55c9c80000000000001f966db1783 <|
  consChunk 288 0x7ffffffffffffdc425b7b93a80000000000002b620f924b3800000000000000c8448d91a <|
  consChunk 288 0x7ffffffffffffe5c475e7b558000000000000107419d50f2800000000000000d25ed5928 <|
  consChunk 288 0x80000000468507e8f5525613800000001e801f587e243adb8000000000000058a029372c <|
  consChunk 288 0x8000000009fb67de5c993ab8800000000b2f8fd45a52512d800000001b016dfb783a2339 <|
  consChunk 288 0x800000000061707ff881c03c800000000396bf286460966e80000000049aab2f72fd92e0 <|
  consChunk 288 0x8000000000dbc4fe7b599f9680000000013e64a0f28754428000000001e1c65bdb40967e <|
  consChunk 288 0x80000000002580921101c86480000000008ff080466df3f480000000001b757b4c13095d <|
  consChunk 288 0x8000000000368f1c4b5deeb6800000000012a8b142feaeae80000000004fc3921842cb7d <|
  consChunk 288 0x8000000000220e3110a09f618000000000113db4ff0731a28000000000148c083ea71635 <|
  consChunk 288 0x800000000008e8ca82f6801180000000001e840adc82d19a800000000016d0d3e251780e <|
  consChunk 288 0x800000000000038236ff517e800000000007d4a3f4d7af408000000000101d9d5ebc6170 <|
  0x80000000000371c9b47ae647800000000003963b8263d5d080000000000000014b900b33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2969` pass. -/
theorem node2969_first : firstCheck 2969 node2969 = true := by
  cega

/-- The fields `13` to `24` of the node `2969` pass. -/
theorem node2969_second : fieldsCheck 13 12 2969 node2969 = true := by
  cega

/-- The stored value of the node `2970`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2970 : ℕ :=
  consChunk 288 0x80000000000014f7794fec0680000000000015fa829f0c4e7fffffffffffe8a26f59054d <|
  consChunk 288 0x800000000000059342c562877ffffffffffff3501d6fc2777ffffffffffff8d29e45d0e0 <|
  consChunk 288 0x7ffffffffffffad6872a6c7c7fffffffffffffd8d13c298a7ffffffffffff8fbb89fbb5c <|
  consChunk 288 0x7ffffffffffffd73c5dd430c7ffffffffffffa6563a73c9f8000000000000245ff711368 <|
  consChunk 288 0x7ffffffffffffc53f34fab7b7fffffffffffff8a761743ef80000000000001f945b7ffc5 <|
  consChunk 288 0x7fffffffffffffbc6c66b0f78000000000000058958fdaed8000000000000207053acb4a <|
  consChunk 288 0x7ffffffffffffdaf689d1a2680000000000002dd1b81e4c580000000000000063209c913 <|
  consChunk 288 0x7ffffffffffffe45493da8b2800000000000010a3f5ab54a80000000000000073af9ebaa <|
  consChunk 288 0x8000000048dcb9a2675da3ff800000001f730e13afe307f980000000000000569d73df1d <|
  consChunk 288 0x800000000a56737053c147e4800000000b8851fb47dbca6d800000001bf5c87f788198ee <|
  consChunk 288 0x800000000063ed004e4ae1198000000003b65ea58fb52e848000000004c098ee9e0ebb0d <|
  consChunk 288 0x8000000000e450f5f8bdb0c0800000000148a95858be2f0c8000000001f276f145207cf1 <|
  consChunk 288 0x800000000026a15976308887800000000094653bd210494880000000001ba9c74c0b4d9a <|
  consChunk 288 0x80000000003827de2f7947f580000000001335f008416e2d80000000005337759a8d296c <|
  consChunk 288 0x800000000023be130c8a49a0800000000011af434ce115948000000000150e545b1e02bc <|
  consChunk 288 0x8000000000091cfad449af8c80000000001f4f6e92aec862800000000017b657f159625f <|
  consChunk 288 0x80000000000003a2921a4b63800000000007fa805c4e96db800000000010d7cbbc4d86b8 <|
  0x80000000000383d923c38d5e800000000003a9241360f15e80000000000000015280dd64

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2970` pass. -/
theorem node2970_first : firstCheck 2970 node2970 = true := by
  cega

/-- The fields `13` to `24` of the node `2970` pass. -/
theorem node2970_second : fieldsCheck 13 12 2970 node2970 = true := by
  cega

/-- The stored value of the node `2971`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2971 : ℕ :=
  consChunk 288 0x800000000000162a63f14a7080000000000017bd4b1abb617fffffffffffe769c18172cf <|
  consChunk 288 0x8000000000000610009a18d27ffffffffffff29ad7f9deff7ffffffffffff824241fd53b <|
  consChunk 288 0x7ffffffffffffa7aa76c4c897ffffffffffffff90cf435597ffffffffffff89c3397b42b <|
  consChunk 288 0x7ffffffffffffd719900b3757ffffffffffffa1849e7fa2d800000000000026ffd6b6d96 <|
  consChunk 288 0x7ffffffffffffc1c6533f3a27fffffffffffff7945cd43d2800000000000020eb8865dd4 <|
  consChunk 288 0x7fffffffffffffbec3e08b8d8000000000000068bdc35ec28000000000000214d01d4613 <|
  consChunk 288 0x7ffffffffffffd9a1cb0f6548000000000000305e0d1c2907fffffffffffffff6c2456e9 <|
  consChunk 288 0x7ffffffffffffe2d4bd03045800000000000010cec02c5868000000000000000e1a49eaa <|
  consChunk 288 0x800000004b4fd62fa4483e138000000020711fa52c83b0e8800000000000005431501f18 <|
  consChunk 288 0x800000000ab58dfd437d5746800000000be5089b048a6fda800000001cf4ebc5a97914f4 <|
  consChunk 288 0x8000000000668a7119f6eef28000000003d758efffa4c13b8000000004e843975cbf38eb <|
  consChunk 288 0x8000000000ed442d9b807d058000000001535cac9c9a428a800000000203efb38e82283e <|
  consChunk 288 0x800000000027cf002e7f944480000000009904ae05749b7a80000000001bdc4a0d3fdb0a <|
  consChunk 288 0x800000000039d18cd62c55c7800000000013c6b205440f23800000000056da22d6c3ca6d <|
  consChunk 288 0x8000000000258595cc216504800000000012253bb698acf7800000000015946584bb2e0f <|
  consChunk 288 0x800000000009513f34e475c580000000002021f7e8157964800000000018a3b4ba953059 <|
  consChunk 288 0x80000000000003c44dd48267800000000008203f0c2bd1b38000000000119b8d75ec5a11 <|
  0x800000000003966651c73463800000000003bc8a240cbc06800000000000000159a33103

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2971` pass. -/
theorem node2971_first : firstCheck 2971 node2971 = true := by
  cega

/-- The fields `13` to `24` of the node `2971` pass. -/
theorem node2971_second : fieldsCheck 13 12 2971 node2971 = true := by
  cega

/-- The stored value of the node `2972`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2972 : ℕ :=
  consChunk 288 0x800000000000176b75e15b1880000000000019976fb631047fffffffffffe62300969c57 <|
  consChunk 288 0x80000000000006937825d3187ffffffffffff1dd64f21e937ffffffffffff76c3c909da2 <|
  consChunk 288 0x7ffffffffffffa1a16e05bdf800000000000001b8493397a7ffffffffffff83899cb8e6c <|
  consChunk 288 0x7ffffffffffffd70384428f17ffffffffffff9c7ac32b3c7800000000000029bf0f2c769 <|
  consChunk 288 0x7ffffffffffffbe22b68fb177fffffffffffff670a7f44268000000000000224c9d6d45f <|
  consChunk 288 0x7fffffffffffffc181ec257d8000000000000079e91af18b8000000000000222c1e09037 <|
  consChunk 288 0x7ffffffffffffd8443548f80800000000000033083f39c3b7ffffffffffffff82b978a4e <|
  consChunk 288 0x7ffffffffffffe14460ca6c8800000000000010f3c56e8827ffffffffffffffa12e38677 <|
  consChunk 288 0x800000004ddfd03ff120838e80000000217aed6c321321078000000000000051513cf8f5 <|
  consChunk 288 0x800000000b18ea0e3f0c3687800000000c45e6d7b61dcd5d800000001dff5caad43694d8 <|
  consChunk 288 0x8000000000694ae343f5e3b48000000003f9be07136db5c7800000000511c19d9f028287 <|
  consChunk 288 0x8000000000f6a38a2e719a5780000000015e83a1e0bc70e18000000002163a963af3870b <|
  consChunk 288 0x8000000000290a3f637653dc80000000009dd07daf51086280000000001c0cdb17482c92 <|
  consChunk 288 0x80000000003b8cfeec658d7c8000000000145b00281bf31180000000005aae042176aebb <|
  consChunk 288 0x80000000002765e9998835098000000000129fdb288b64b08000000000161e541f391301 <|
  consChunk 288 0x800000000009857f5a1bda85800000000020fbf707a6fbf2800000000019991262271672 <|
  consChunk 288 0x80000000000003e77b79edb180000000000845d15a15a2548000000000126958a226e39e <|
  0x800000000003a97496a86b58800000000003d070c0c9d60a800000000000000160f8bf5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2972` pass. -/
theorem node2972_first : firstCheck 2972 node2972 = true := by
  cega

/-- The fields `13` to `24` of the node `2972` pass. -/
theorem node2972_second : fieldsCheck 13 12 2972 node2972 = true := by
  cega

/-- The stored value of the node `2973`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2973 : ℕ :=
  consChunk 288 0x80000000000018bb447d89d68000000000001b8a0035dbc97fffffffffffe4cd9fe1f6ba <|
  consChunk 288 0x800000000000071dfe7f064b7ffffffffffff11771bda1d67ffffffffffff6aa7323214b <|
  consChunk 288 0x7ffffffffffff9b49be69e5b8000000000000040599225d67ffffffffffff7d0c61f18fa <|
  consChunk 288 0x7ffffffffffffd6fb9855aa37ffffffffffff9736428563280000000000002c9ed702ab4 <|
  consChunk 288 0x7ffffffffffffba526e43dbc7fffffffffffff53b5f7325c800000000000023b796b4071 <|
  consChunk 288 0x7fffffffffffffc4afb9157a800000000000008c2617acc38000000000000230d3e07258 <|
  consChunk 288 0x7ffffffffffffd6ddec52f5c800000000000035d189160b97ffffffffffffff0690447f1 <|
  consChunk 288 0x7ffffffffffffdfa2edbc0ab8000000000000111241cdf377ffffffffffffff2c71e1ed6 <|
  consChunk 288 0x80000000508e2ebddd5e9add80000000229119eb316b84ac800000000000004df1ce53a2 <|
  consChunk 288 0x800000000b80bc9740985363800000000cab2249c30dc396800000001f15a6780874bc99 <|
  consChunk 288 0x80000000006c30884a2fdb9580000000041d9e90f57fb51380000000053d2a83c5485e19 <|
  consChunk 288 0x8000000001007425d65b77f980000000016a2368ad8ee40f8000000002296200b146972a <|
  consChunk 288 0x80000000002a53dc40ff40eb8000000000a2ca5abaa626e180000000001c3b4e310eac65 <|
  consChunk 288 0x80000000003d5b157ef89b02800000000014f2e21ebccaa780000000005eb59fca9992c4 <|
  consChunk 288 0x800000000029604a7a57a8fc8000000000131f62be879d83800000000016ac37786a9cb3 <|
  consChunk 288 0x800000000009b9a1be706768800000000021ddbfa081f10580000000001a9696d79bbc6f <|
  consChunk 288 0x800000000000040c2d44e25e8000000000086b28cefe57e180000000001341a7998170da <|
  0x800000000003bd0744f6aeb2800000000003e4dae6e532b6800000000000000168835397

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2973` pass. -/
theorem node2973_first : firstCheck 2973 node2973 = true := by
  cega

/-- The fields `13` to `24` of the node `2973` pass. -/
theorem node2973_second : fieldsCheck 13 12 2973 node2973 = true := by
  cega

/-- The stored value of the node `2974`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2974 : ℕ :=
  consChunk 288 0x8000000000001a1a692357ff8000000000001d96152003ad7fffffffffffe369104005b9 <|
  consChunk 288 0x80000000000007afec6a4fe87ffffffffffff048aa0256f37ffffffffffff5de4ece3158 <|
  consChunk 288 0x7ffffffffffff949fa6dbcb68000000000000067af5a17cf7ffffffffffff7649333930a <|
  consChunk 288 0x7ffffffffffffd703495cec67ffffffffffff91b4a23400180000000000002fa06929d42 <|
  consChunk 288 0x7ffffffffffffb6537716f8c7fffffffffffff3f3955e81f8000000000000252c642e392 <|
  consChunk 288 0x7fffffffffffffc857316747800000000000009f8404f9e7800000000000023efe6aa4c8 <|
  consChunk 288 0x7ffffffffffffd56f22a5eb8800000000000038bb2d06c967fffffffffffffe81ca72fa6 <|
  consChunk 288 0x7ffffffffffffddefd2a1a24800000000000011295f87ee77fffffffffffffeaf6332c9f <|
  consChunk 288 0x80000000535c8f9849b596138000000023b4520b54c60a07800000000000004a06a856ef <|
  consChunk 288 0x800000000bed3d866486fde5800000000d14f3b6cf4456a18000000020385c0d2d2bfbc1 <|
  consChunk 288 0x80000000006f3dbb4b0e350b8000000004430c1e36450c3d80000000056a9739dd95e90d <|
  consChunk 288 0x80000000010abb613332a221800000000176417fafd4b9e080000000023d70fbe7e3560b <|
  consChunk 288 0x80000000002baca868d57cc38000000000a7f40c4aa787c080000000001c6778677ae52d <|
  consChunk 288 0x80000000003f3cc1010c51948000000000158e5dd7a2ca31800000000062f39fe63cc69f <|
  consChunk 288 0x80000000002b76030c6121b7800000000013a417dce60f6b8000000000173e28fde5e8d3 <|
  consChunk 288 0x800000000009ed8b6f588637800000000022c7ab56c15fe080000000001b9c653b735d21 <|
  consChunk 288 0x8000000000000432766a74da800000000008903714672f0e80000000001424f9a08c16d4 <|
  0x800000000003d121a12dd968800000000003f9cb7f4e778780000000000000017044cb68

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2974` pass. -/
theorem node2974_first : firstCheck 2974 node2974 = true := by
  cega

/-- The fields `13` to `24` of the node `2974` pass. -/
theorem node2974_second : fieldsCheck 13 12 2974 node2974 = true := by
  cega

/-- The stored value of the node `2975`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2975 : ℕ :=
  consChunk 288 0x8000000000001b8980592f0a8000000000001fbcced2fabe7fffffffffffe1f4c1369d94 <|
  consChunk 288 0x80000000000008499dfcbece7fffffffffffef70b85a87147ffffffffffff507526ef509 <|
  consChunk 288 0x7ffffffffffff8d9f446b7608000000000000091ab353abf7ffffffffffff6f3dbf68a45 <|
  consChunk 288 0x7ffffffffffffd71c340ea467ffffffffffff8bf35855688800000000000032c4fef4424 <|
  consChunk 288 0x7ffffffffffffb223be5ff827fffffffffffff29850c99c5800000000000026aae48d3b8 <|
  consChunk 288 0x7fffffffffffffcc83290c4a80000000000000b412e651cc800000000000024d38b431dc <|
  consChunk 288 0x7ffffffffffffd3f81a464e980000000000003bc672682147fffffffffffffdf3e50f56a <|
  consChunk 288 0x7ffffffffffffdc2a7fb64ec8000000000000113833f54cd7fffffffffffffe29783b685 <|
  consChunk 288 0x80000000564caabbc50e6c3a8000000024e54e603162c6b28000000000000045827ab1b5 <|
  consChunk 288 0x800000000c5ea856673beabd800000000d8397d0ef188072800000002168190b00028b52 <|
  consChunk 288 0x800000000072750a299378a980000000046a1970887ebec980000000059a227de652f922 <|
  consChunk 288 0x8000000001157ef3ef01d1a2800000000182e3d727604879800000000252735fde8a0c33 <|
  consChunk 288 0x80000000002d15826a397ae98000000000ad4f7fa254101180000000001c91355926b1c4 <|
  consChunk 288 0x8000000000413306743d66248000000000162d771b7d6f2c8000000000676ad9ef7bf0ea <|
  consChunk 288 0x80000000002da86f6ca0760a8000000000142e444c04694d800000000017d4479512daf6 <|
  consChunk 288 0x80000000000a211fd623d700800000000023ba1c450a525380000000001caa9d48d31fb2 <|
  consChunk 288 0x800000000000045a6b272d08800000000008b4edd380ca8f80000000001513d39c5e0686 <|
  0x800000000003e5c6fb93d2218000000000040f4576c3ab1e8000000000000001783f17ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2975` pass. -/
theorem node2975_first : firstCheck 2975 node2975 = true := by
  cega

/-- The fields `13` to `24` of the node `2975` pass. -/
theorem node2975_second : fieldsCheck 13 12 2975 node2975 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
