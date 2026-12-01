/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0465
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3816` to `3823` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3816` to `3823`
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

* `node3816` to `node3823`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3816_first`, `_second` to `node3823_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3816`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3816 : ℕ :=
  consChunk 288 0x7ffffffffffffcf978293edd7ffffffffffffc7b1446c598800000000000038d22ab7f31 <|
  consChunk 288 0x7ffffffffffffe985f40cb6c80000000000001c6735dc30780000000000002499f7da932 <|
  consChunk 288 0x80000000000000cf4943e4637fffffffffffffa8688cbeef8000000000000108bfd97b37 <|
  consChunk 288 0x7fffffffffffffc6369b769b800000000000006e51799f747fffffffffffff665f760043 <|
  consChunk 288 0x800000000000004d41a35b4e800000000000005036165bb17fffffffffffffae15c27359 <|
  consChunk 288 0x800000000000001468a65cd17fffffffffffffb32811e4c37fffffffffffffe70ee4af9d <|
  consChunk 288 0x800000000000000c12e68bdd7fffffffffffffd56995c76f80000000000000339c12b2ce <|
  consChunk 288 0x800000000000001e9971eb1e800000000000000480d4925e800000000000002c298870af <|
  consChunk 288 0x800000046b44e42a2c456191800000044e11f04726c99d067fffffffffffffffaffc162c <|
  consChunk 288 0x800000018ca26b63e198ac0e800000024b2a026854f9c0ab800000039387e7bf310ce9b5 <|
  consChunk 288 0x8000000012358f186eb130b680000000a2cbf14c4449161680000001129a52a825ff6cc7 <|
  consChunk 288 0x800000001cd45b7f5a60dd13800000003b0a269f2af7bee18000000068e637406c4c511c <|
  consChunk 288 0x8000000006a5ec70a3e4b7d1800000000e9adee460f87dd78000000008cce2e29da82948 <|
  consChunk 288 0x8000000009d0fa5bfb7cb0d38000000000d4189df771334b800000000b4b5640ed8a847d <|
  consChunk 288 0x800000000385b57f29b5b36a8000000005a33e3f339ac07b800000000118abb1615b3c2e <|
  consChunk 288 0x800000000061d00b14254d968000000004f36e79aa57a42d8000000000aa926c97396eb4 <|
  consChunk 288 0x80000000000000001b4c0a3c80000000003803acd5d42bc680000000032e7c6e551c43f8 <|
  0x800000000007cad667eec3c6800000000007ca18cf81fdc2800000000000000001b7d47e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3816` pass. -/
theorem node3816_first : firstCheck 3816 node3816 = true := by
  cega

/-- The fields `13` to `24` of the node `3816` pass. -/
theorem node3816_second : fieldsCheck 13 12 3816 node3816 = true := by
  cega

/-- The stored value of the node `3817`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3817 : ℕ :=
  consChunk 288 0x7ffffffffffffcf657d8b6be7ffffffffffffc7835baa28a800000000000038fa3a8151b <|
  consChunk 288 0x7ffffffffffffe95f452aca880000000000001c92c149609800000000000024c946fc98b <|
  consChunk 288 0x80000000000000d0dd1107217fffffffffffffa7c21933b5800000000000010ab0a5e1d9 <|
  consChunk 288 0x7fffffffffffffc5b7267b06800000000000006f2504f5247fffffffffffff652c41fcbb <|
  consChunk 288 0x800000000000004dc4d0ea0e80000000000000506134a0fb7fffffffffffffad8056fbaf <|
  consChunk 288 0x80000000000000147f0164337fffffffffffffb2a067d1cb7fffffffffffffe6eee1907f <|
  consChunk 288 0x800000000000000c670f53c47fffffffffffffd527e8b56680000000000000342a4a25c7 <|
  consChunk 288 0x800000000000001ed0935dde8000000000000004ce5f1589800000000000002c88f7c267 <|
  consChunk 288 0x800000046781dcb7b8115df5800000044a466371c00930fa7fffffffffffffff713bad33 <|
  consChunk 288 0x800000018bb8c38453583e69800000024987efb898783c0e8000000390ae6c3027c8ee1f <|
  consChunk 288 0x800000001235abea9517fb9e80000000a2b6cb9a51f933c880000001122b87728aa37acc <|
  consChunk 288 0x800000001cf346e7dab176de800000003b3426b47e52be1880000000690155fe5e41eaae <|
  consChunk 288 0x80000000069fab3f13da0245800000000eaf134737a5931c8000000008d9676ce3d00d30 <|
  consChunk 288 0x8000000009cfc45f49d561d18000000000d3e598e693ab14800000000b558ca49ed267eb <|
  consChunk 288 0x80000000038308947e9f6a4c80000000059f5e93d62c9e2580000000011b453709241c94 <|
  consChunk 288 0x8000000000633690a8fd61ad8000000004ea1a3cc14308928000000000ab3a57cbd84034 <|
  consChunk 288 0x80000000000000001b2c402e800000000039426663f994fc800000000325f3527588f902 <|
  0x800000000007c2a369d844b2800000000007c1e5c2a204ee800000000000000001b62b77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3817` pass. -/
theorem node3817_first : firstCheck 3817 node3817 = true := by
  cega

/-- The fields `13` to `24` of the node `3817` pass. -/
theorem node3817_second : fieldsCheck 13 12 3817 node3817 = true := by
  cega

/-- The stored value of the node `3818`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3818 : ℕ :=
  consChunk 288 0x7ffffffffffffcf3522f7f3a7ffffffffffffc7575455376800000000000039206d8c93f <|
  consChunk 288 0x7ffffffffffffe93958325d280000000000001cbd4f019a9800000000000024f74d703dc <|
  consChunk 288 0x80000000000000d26ad043587fffffffffffffa71e54c70f800000000000010c9906325c <|
  consChunk 288 0x7fffffffffffffc538ee81ad800000000000006ff5edf4ba7fffffffffffff63fd22a37c <|
  consChunk 288 0x800000000000004e466d4a708000000000000050891a89a77fffffffffffffacec82114e <|
  consChunk 288 0x80000000000000149624b8f17fffffffffffffb21b1272a07fffffffffffffe6d0f34062 <|
  consChunk 288 0x800000000000000cba1c84647fffffffffffffd4e65ced118000000000000034b6383b63 <|
  consChunk 288 0x800000000000001f07ccc6e680000000000000051b8bb2ea800000000000002ce817a9fb <|
  consChunk 288 0x8000000463bb800366deda5880000004467791a135ede26f7fffffffffffffff31f90c45 <|
  consChunk 288 0x800000018acca6a403cf97b18000000247e379e653580331800000038dd21dd34f0699b1 <|
  consChunk 288 0x800000001235843dcb9de06a80000000a29f7b5c81515cfe8000000111ba209556935f74 <|
  consChunk 288 0x800000001d121046bbe6a79f800000003b5d58897526f78f80000000691acdf5b6beafbb <|
  consChunk 288 0x8000000006995cc36334e7e7800000000ec38bec284149988000000008e5f78a128a9c33 <|
  consChunk 288 0x8000000009ceda715386f9748000000000d3af69e0a0b98f800000000b6027beee2b409a <|
  consChunk 288 0x800000000380c05128d6d99880000000059b83c415afc75680000000011e0fd45a9ca8eb <|
  consChunk 288 0x80000000006492b55cf44df98000000004e11b0bbe56cace8000000000abd0aa8287f3e0 <|
  consChunk 288 0x80000000000000001b0c291780000000003a807a24a88bdf80000000031d78c7237bea7e <|
  0x800000000007ba6a4e9aa00b800000000007b9ac9c9c55c2800000000000000001b47f53

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3818` pass. -/
theorem node3818_first : firstCheck 3818 node3818 = true := by
  cega

/-- The fields `13` to `24` of the node `3818` pass. -/
theorem node3818_second : fieldsCheck 13 12 3818 node3818 = true := by
  cega

/-- The stored value of the node `3819`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3819 : ℕ :=
  consChunk 288 0x7ffffffffffffcf067ac2f9f7ffffffffffffc72d363d21180000000000003944bc9bbf8 <|
  consChunk 288 0x7ffffffffffffe91433401ba80000000000001ce6d85fc80800000000000025240402cd9 <|
  consChunk 288 0x80000000000000d3f238a9747fffffffffffffa67d5c295e800000000000010e78a79cf1 <|
  consChunk 288 0x7fffffffffffffc4bc1075818000000000000070c4060ef17fffffffffffff62d254b57a <|
  consChunk 288 0x800000000000004ec6577a418000000000000050adc362957fffffffffffffac5a69e4e4 <|
  consChunk 288 0x8000000000000014ae013ed27fffffffffffffb1982a86fa7fffffffffffffe6b5141352 <|
  consChunk 288 0x800000000000000d0c0479d97fffffffffffffd4a502712080000000000000353fcc65c1 <|
  consChunk 288 0x800000000000001f3f1d84af8000000000000005684bf41f800000000000002d46dbc328 <|
  consChunk 288 0x800000045ff1299aee1434a88000000442a4dfbe9ee7fdf57ffffffffffffffef244fe71 <|
  consChunk 288 0x8000000189ddd0423c83ae8b80000002463c4059414a789f800000038af26e017ab5308c <|
  consChunk 288 0x80000000123513cd6e88238180000000a285dd5306d271e8800000011145eb05e1f83bb4 <|
  consChunk 288 0x800000001d30a9eb8431eb19800000003b85a5b978f7fe5b80000000693281a639457ae7 <|
  consChunk 288 0x800000000693010e90074381800000000ed84097f0aa1a758000000008f28e60dbcdb890 <|
  consChunk 288 0x8000000009ce38960740afed8000000000d377ad2106fea8800000000b6b214f92c04fac <|
  consChunk 288 0x80000000037edb21420bdd30800000000597ae358e7d65f98000000001210b552469b20a <|
  consChunk 288 0x800000000065e3d54a8407878000000004d8728b5b3cbfd18000000000ac55b7809998e1 <|
  consChunk 288 0x80000000000000001aebc54580000000003bbd386e18867b80000000031510e4a46ec1b5 <|
  0x800000000007b22a51f38d59800000000007b16c992828da800000000000000001b2d01f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3819` pass. -/
theorem node3819_first : firstCheck 3819 node3819 = true := by
  cega

/-- The fields `13` to `24` of the node `3819` pass. -/
theorem node3819_second : fieldsCheck 13 12 3819 node3819 = true := by
  cega

/-- The stored value of the node `3820`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3820 : ℕ :=
  consChunk 288 0x7ffffffffffffced98aae0fb7ffffffffffffc70506e55348000000000000396722aa1ed <|
  consChunk 288 0x7ffffffffffffe8efdb0df0c80000000000001d0f58515c88000000000000254f6552033 <|
  consChunk 288 0x80000000000000d573113c397fffffffffffffa5df45c2fa80000000000001104f4996e2 <|
  consChunk 288 0x7fffffffffffffc440a337c080000000000000718f28c6f97fffffffffffff61ac07c8af <|
  consChunk 288 0x800000000000004f447594878000000000000050cf2cc8d67fffffffffffffabca2c85d2 <|
  consChunk 288 0x8000000000000014c68b82d77fffffffffffffb117c35d8b7fffffffffffffe69b3f4775 <|
  consChunk 288 0x800000000000000d5cbd54757fffffffffffffd463e4bd5a8000000000000035c6f8c3da <|
  consChunk 288 0x800000000000001f768820398000000000000005b490bef9800000000000002da53bb3ed <|
  consChunk 288 0x800000045c2245862db81d60800000043ecdc253601ddcd57ffffffffffffffeb2311c86 <|
  consChunk 288 0x8000000188ec02f22d73c38c800000024491ec816a030a0d80000003880edcb8414df46f <|
  consChunk 288 0x80000000123456a1114369f980000000a269d1131438609f8000000110ceb8a5aeebf344 <|
  consChunk 288 0x800000001d4f0640c3e5a93c800000003bacf8806fda128c800000006948552c95aa0e98 <|
  consChunk 288 0x80000000068c9829a09ccc8a800000000eed28ed1b77be688000000008ff270eb031e1ee <|
  consChunk 288 0x8000000009cddae83258f1bd8000000000d33fcd073b0a7b800000000b767312a56dfe9d <|
  consChunk 288 0x80000000037d5766ea7600e2800000000593de4204cf53ae800000000124376902034195 <|
  consChunk 288 0x8000000000672954133f42e88000000004d0223b224ff7278000000000acc9d6212cf07a <|
  consChunk 288 0x80000000000000001acb150680000000003cf7f2a782fa6d80000000030cbfab190d8ae9 <|
  0x800000000007a9e2c970a198800000000007a9250dcca781800000000000000001b11de4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3820` pass. -/
theorem node3820_first : firstCheck 3820 node3820 = true := by
  cega

/-- The fields `13` to `24` of the node `3820` pass. -/
theorem node3820_second : fieldsCheck 13 12 3820 node3820 = true := by
  cega

/-- The stored value of the node `3821`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3821 : ℕ :=
  consChunk 288 0x7ffffffffffffceae55688e57ffffffffffffc6dec89118f800000000000039879dd673b <|
  consChunk 288 0x7ffffffffffffe8cc524c58780000000000001d36cc0cbe1800000000000025796e974ab <|
  consChunk 288 0x80000000000000d6ed3908447fffffffffffffa5441e934a80000000000001121cc6c5dd <|
  consChunk 288 0x7fffffffffffffc3c6b43e0d80000000000000725741287d7fffffffffffff608a575714 <|
  consChunk 288 0x800000000000004fc0b8cce38000000000000050ed571f6f7fffffffffffffab3bdb49ed <|
  consChunk 288 0x8000000000000014dfbe63107fffffffffffffb099e83f467fffffffffffffe683725016 <|
  consChunk 288 0x800000000000000dac3bf8847fffffffffffffd4230809d780000000000000364bb2b230 <|
  consChunk 288 0x800000000000001fae1386e78000000000000006004942dd800000000000002e03351646 <|
  consChunk 288 0x80000004584e6ca7a2f2c54d800000043af1d7eda89d11827ffffffffffffffe71d0a712 <|
  consChunk 288 0x8000000187f7165ec701309f8000000242e444536833f53480000003852712327780cdcd <|
  consChunk 288 0x80000000123349e00bc2772e80000000a24b402018df162e8000000110546b0bfa021115 <|
  consChunk 288 0x800000001d6d196e692eabba800000003bd33edd5262f97d80000000695c335288cef444 <|
  consChunk 288 0x800000000686220e7e7ef29c800000000f023d4f0dfcb26180000000090bbd310b3ff801 <|
  consChunk 288 0x8000000009cdbe0775b37dd68000000000d308d3454515ea800000000b82176f37477ffd <|
  consChunk 288 0x80000000037c33b77780ea2480000000059014308a396c7080000000012793aac00a29c2 <|
  consChunk 288 0x8000000000686286ebc3aa798000000004c82ba77d031d208000000000ad2d40ed0a18c6 <|
  consChunk 288 0x80000000000000001aaa18ad80000000003e2ff27b60f03e80000000030489135d3c45c5 <|
  0x800000000007a19349473f33800000000007a0d58eb8e67b800000000000000001af68ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3821` pass. -/
theorem node3821_first : firstCheck 3821 node3821 = true := by
  cega

/-- The fields `13` to `24` of the node `3821` pass. -/
theorem node3821_second : fieldsCheck 13 12 3821 node3821 = true := by
  cega

/-- The stored value of the node `3822`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3822 : ℕ :=
  consChunk 288 0x7ffffffffffffce84da4ef327ffffffffffffc6ba7a0313b800000000000039a62f9ff2c <|
  consChunk 288 0x7ffffffffffffe8a9996d03980000000000001d5d3348e7d800000000000025a21fe2a7e <|
  consChunk 288 0x80000000000000d860a9fc147fffffffffffffa4abe91d548000000000000113e117fedc <|
  consChunk 288 0x7fffffffffffffc34e46430380000000000000731c4bd5e07fffffffffffff5f6d483335 <|
  consChunk 288 0x80000000000000503b1ef1808000000000000051084572ee7fffffffffffffaaaf7904eb <|
  consChunk 288 0x8000000000000014f99c39c37fffffffffffffb01e9ba4027fffffffffffffe66dad94bd <|
  consChunk 288 0x800000000000000dfa7369307fffffffffffffd3e26847118000000000000036cdf2ac52 <|
  consChunk 288 0x800000000000001fe5cb338880000000000000064b625935800000000000002e60cbf2e6 <|
  consChunk 288 0x8000000454757714540c1ce5800000043710fa1fc93b8de47ffffffffffffffe313901ee <|
  consChunk 288 0x8000000186ff00a0f9443fa280000002413336673e4aa51080000003823aef80876086df <|
  consChunk 288 0x800000001231ec67aca018fa80000000a22a22e289c60a09800000010fd6fade483ab715 <|
  consChunk 288 0x800000001d8ada9c198a2555800000003bf86ceb2db8546b80000000696e113703517993 <|
  consChunk 288 0x80000000067f9ea3f66a3c3e800000000f177797357d22078000000009184d5206beb26b <|
  consChunk 288 0x8000000009cddf6465c9632a8000000000d2d34f62c7ece7800000000b8e09fba466d585 <|
  consChunk 288 0x80000000037b6f07336d59cb80000000058c5031011d974780000000012b1fab99e2e072 <|
  consChunk 288 0x8000000000698ea23f024dd38000000004c0908c884add008000000000ad7ffd0c885fa4 <|
  consChunk 288 0x80000000000000001a88d08a80000000003f64704bf4e96f8000000002fc711a4a5b5d7a <|
  0x800000000007993bbe66e5f0800000000007987e08d63afe800000000000000001adb084

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3822` pass. -/
theorem node3822_first : firstCheck 3822 node3822 = true := by
  cega

/-- The fields `13` to `24` of the node `3822` pass. -/
theorem node3822_second : fieldsCheck 13 12 3822 node3822 = true := by
  cega

/-- The stored value of the node `3823`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3823 : ℕ :=
  consChunk 288 0x7ffffffffffffce5d15e104d7ffffffffffffc69816fd26c800000000000039c2dc69bd7 <|
  consChunk 288 0x7ffffffffffffe887aee9cbe80000000000001d828feade4800000000000025c97bb93f4 <|
  consChunk 288 0x80000000000000d9cd75e9237fffffffffffffa4169e9afc80000000000001159c50b9d1 <|
  consChunk 288 0x7fffffffffffffc2d7524f838000000000000073de5540de7fffffffffffff5e54caea59 <|
  consChunk 288 0x8000000000000050b3b1235880000000000000511ffcd2017fffffffffffffaa24fb6ef5 <|
  consChunk 288 0x8000000000000015142e4cb87fffffffffffffafa5d859d17fffffffffffffe659f47b5b <|
  consChunk 288 0x800000000000000e4754a3137fffffffffffffd3a1fa094080000000000000374db3875d <|
  consChunk 288 0x80000000000000201dbe3d51800000000000000695c67ce3800000000000002ebe09b3a7 <|
  consChunk 288 0x800000045097806055856c0180000004332b41647335b9bf7ffffffffffffffdf081b47c <|
  consChunk 288 0x800000018603d8d677c64fa5800000023f7edd0d8a809490800000037f4a927c72c79d92 <|
  consChunk 288 0x8000000012303f02636ad36580000000a206825fc3a8e5df800000010f567a14e4ba2d0c <|
  consChunk 288 0x800000001da8448ba3ecfa57800000003c1c7de9d3a9834680000000697defbc51e6ba23 <|
  consChunk 288 0x8000000006790dbdb96a62f9800000000f2cd3745d3d06a4800000000924d5200a4baefd <|
  consChunk 288 0x8000000009ce3d5a66b812548000000000d29f58400381cd800000000b9a47baef544015 <|
  consChunk 288 0x80000000037b08bb2a7efd44800000000588925afc77838a80000000012edb0099d9df47 <|
  consChunk 288 0x80000000006aacafff5ada608000000004b952e246d360ad8000000000adc1d0b7c72cd0 <|
  consChunk 288 0x80000000000000001a673cf4800000000040948bbf24581d8000000002f47bc37dbb7198 <|
  0x80000000000790dc7d1907f4800000000007901ed0680eb9800000000000000001abf574

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3823` pass. -/
theorem node3823_first : firstCheck 3823 node3823 = true := by
  cega

/-- The fields `13` to `24` of the node `3823` pass. -/
theorem node3823_second : fieldsCheck 13 12 3823 node3823 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
