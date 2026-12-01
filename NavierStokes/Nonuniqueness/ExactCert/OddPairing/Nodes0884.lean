/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0872
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7072` to `7079` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7072` to `7079`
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

* `node7072` to `node7079`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7072_first`, `_second` to `node7079_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7072`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7072 : ℕ :=
  consChunk 288 0x7ffffffffff6f9bc013f50b07fffffffffefe3861ed1c36e80000000000c5cb826c553d2 <|
  consChunk 288 0x7ffffffffffc896a91978e008000000000060b7644a1f39d80000000000588bb5c8816ab <|
  consChunk 288 0x8000000000025c433ece3faa7fffffffffff136b4f3d2a6780000000000396704589affe <|
  consChunk 288 0x80000000000002406c9229a4800000000001c76adb30d3287ffffffffffe0e02cad663fb <|
  consChunk 288 0x8000000000012158cff944e08000000000009c3efcda91af7ffffffffffeb78cf47882c1 <|
  consChunk 288 0x80000000000059690a660f9b7fffffffffff41d25097f2fe7fffffffffff8defaa347828 <|
  consChunk 288 0x80000000000078b539ec57677fffffffffff359cc34816a78000000000005a8d18a9408f <|
  consChunk 288 0x8000000000007f488bd9d5867fffffffffffe0c444170812800000000000811ebf5867ec <|
  consChunk 288 0x8000006558c6346b6e848ba08000002cc3167b47b80825c87fffffffffffdde7852d8f8a <|
  consChunk 288 0x8000000dba73a065dae9e3c28000000eac5014c9aa5966d480000023cb2ab0afb0818ab8 <|
  consChunk 288 0x80000000b945bb8d31c7f34b8000000461baa47f9c60f0f3800000067305246ceee85585 <|
  consChunk 288 0x8000000114c3a0efd392cb698000000184b0b308ae62314d80000002b73f7db5cdbca629 <|
  consChunk 288 0x800000003da998f5c877662f800000007924bf68a62a4971800000002d6a7e31b4d75131 <|
  consChunk 288 0x80000000525b65d93a092dfd8000000003f0cfd0fac5bd83800000007a7dd69e95751f00 <|
  consChunk 288 0x800000002f6848d6163aa560800000001a8c1fee6addc91b8000000007da1f8a0653dac9 <|
  consChunk 288 0x8000000001e6d5e27212705d8000000026b5304f7940d496800000000579e2449d656661 <|
  consChunk 288 0x80000000000045704e223b868000000000807dcfe1393c2a800000001557a85afa68ab1a <|
  0x800000000045626f4c5d0a1f80000000003ffd01583cf50c8000000000000009082d74d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7072` pass. -/
theorem node7072_first : firstCheck 7072 node7072 = true := by
  cega

/-- The fields `13` to `24` of the node `7072` pass. -/
theorem node7072_second : fieldsCheck 13 12 7072 node7072 = true := by
  cega

/-- The stored value of the node `7073`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7073 : ℕ :=
  consChunk 288 0x7ffffffffff65c4e9533a2df7fffffffffeed1fb4aaad1ff80000000000d16a00b77efb5 <|
  consChunk 288 0x7ffffffffffc4745c74ecd778000000000066f46a2a67658800000000005ed67b6e7105f <|
  consChunk 288 0x80000000000288894be034c87ffffffffffefea1a5d19166800000000003cece8e79a499 <|
  consChunk 288 0x7ffffffffffffa24d060585a800000000001e55462f8657c7ffffffffffdee82713852fa <|
  consChunk 288 0x80000000000135011eb33605800000000000a8b178229c207ffffffffffea608b399afe0 <|
  consChunk 288 0x8000000000005cec4ca0e0ab7fffffffffff32e122c47d167fffffffffff8b3468651d61 <|
  consChunk 288 0x8000000000007bed8992a6447fffffffffff2981c6cf2b07800000000000624c7ed4093b <|
  consChunk 288 0x800000000000865d08e8fd3d7fffffffffffe33f0dbe4acd8000000000008b9c1c7724c0 <|
  consChunk 288 0x800000678979eef8c92b28f08000002da4be8222775149387fffffffffffde9f408bb073 <|
  consChunk 288 0x8000000e02f5d52d04804e3e8000000f00ecb91f237e8460800000248e37b3f851c9faf8 <|
  consChunk 288 0x80000000bdd9f29256d857de800000047838590e33f4b4ee8000000699258591d7831569 <|
  consChunk 288 0x800000011abd41acdf587327800000018c9becba7faa1b4a80000002c71ce7b541403fc3 <|
  consChunk 288 0x800000003f1209262bfacd78800000007ba6b04c8726d7fa800000002ee5cab8366cd397 <|
  consChunk 288 0x8000000054739fb2efcb3db780000000040a73f89c889080800000007cd5cb7750d569b9 <|
  consChunk 288 0x8000000030206aba20a8c303800000001b2810bf50461a79800000000809d3f28e9c6155 <|
  consChunk 288 0x8000000001f289a2511642308000000027d29e8efa31295f8000000005905fa76a82146e <|
  consChunk 288 0x80000000000046e5050b24dd8000000000807cede9a0d47380000000159f4edb0bf7a3db <|
  0x80000000004817ee58f14f4c800000000042a61d3be057d280000000000000091fca235b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7073` pass. -/
theorem node7073_first : firstCheck 7073 node7073 = true := by
  cega

/-- The fields `13` to `24` of the node `7073` pass. -/
theorem node7073_second : fieldsCheck 13 12 7073 node7073 = true := by
  cega

/-- The stored value of the node `7074`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7074 : ℕ :=
  consChunk 288 0x7ffffffffff5b9f23fd75e2e7fffffffffedb8b90d88895c80000000000dd445d21e7b8f <|
  consChunk 288 0x7ffffffffffc02be19700663800000000006d5d1d02011d2800000000006556f07b8dece <|
  consChunk 288 0x800000000002b64dbc9f43887ffffffffffee8e046fedcfe800000000004088e02ea1e35 <|
  consChunk 288 0x7ffffffffffff12f1d350ce980000000000203f1e9e8f27e7ffffffffffdce16cf423412 <|
  consChunk 288 0x8000000000014920314306b1800000000000b5aa4ae866657ffffffffffe942eb34e9ffe <|
  consChunk 288 0x800000000000607d7f0160cb7fffffffffff234ea94b62a97fffffffffff88b793803e94 <|
  consChunk 288 0x8000000000007ee93b27164e7fffffffffff1d3f6410a7268000000000006a6e22f27c80 <|
  consChunk 288 0x8000000000008d8b014c868a7fffffffffffe60730c186c580000000000096938426d587 <|
  consChunk 288 0x80000069a42498a2c8a8c0f08000002e82246672a36b6a287fffffffffffdf7320898dcd <|
  consChunk 288 0x8000000e486339cb746eecd88000000f5157da200533664c80000025476026cba4951bf0 <|
  consChunk 288 0x80000000c226f1298c05cd8f800000048ddaa98e2398772880000006bd3c8a548eafcd69 <|
  consChunk 288 0x80000001207801ef2c9f8c1280000001942bf3eb655f971780000002d62cac35ca6e44b3 <|
  consChunk 288 0x800000004065e5c5c27d4fcc800000007e186e6a068c3ee78000000030456475d98f3506 <|
  consChunk 288 0x80000000567490eed400e322800000000424abcc1ffb5980800000007f0bc65e21d27cf0 <|
  consChunk 288 0x8000000030cd95959b3924df800000001bba5b89b481d40b800000000839359386bf59ae <|
  consChunk 288 0x8000000001fc737c35d0ae168000000028e5efe5f0d37e4d8000000005a70833ad5163c5 <|
  consChunk 288 0x800000000000485c1de2958f8000000000804c24fabe348e8000000015e203632f56cddb <|
  0x80000000004abd6ecb9b49788000000000453ff72165862f8000000000000009363b483d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7074` pass. -/
theorem node7074_first : firstCheck 7074 node7074 = true := by
  cega

/-- The fields `13` to `24` of the node `7074` pass. -/
theorem node7074_second : fieldsCheck 13 12 7074 node7074 = true := by
  cega

/-- The stored value of the node `7075`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7075 : ℕ :=
  consChunk 288 0x7ffffffffff51340884a4d987fffffffffec98e2829fb32d80000000000e94c96b338766 <|
  consChunk 288 0x7ffffffffffbbc10482da1b18000000000073eaed1c933f4800000000006c06fc1598e66 <|
  consChunk 288 0x800000000002e5665dd7a3a57ffffffffffed237b24c792e8000000000044370eebe45a2 <|
  consChunk 288 0x7fffffffffffe75f66725e8e800000000002232243e7f7f47ffffffffffdace02051a88a <|
  consChunk 288 0x8000000000015d9f7a684390800000000000c31ee4753b9a7ffffffffffe82126554bc4d <|
  consChunk 288 0x8000000000006419a741121d7fffffffffff132749ad5dff7fffffffffff867fc7c0baa7 <|
  consChunk 288 0x80000000000081a17a0601a37fffffffffff10e58165bb6380000000000072ec30e0ce9c <|
  consChunk 288 0x80000000000094c9cdf6c2547fffffffffffe91b7e258f7f800000000000a1fcd51a2a31 <|
  consChunk 288 0x8000006bae20224b08b135b08000002f5e0929d6c7de1e107fffffffffffe061ca741436 <|
  consChunk 288 0x8000000e8b6bee9e371b6b308000000f9e3daa7daa14f6d880000025f83f85bb4127b888 <|
  consChunk 288 0x80000000c6335ab4dea4000880000004a2db72d8a3c7c63880000006df90954626d6bf90 <|
  consChunk 288 0x8000000126017379408d4284800000019b73d357f6492f2080000002e48de4bcc5c638f4 <|
  consChunk 288 0x8000000041a7e312fc1c846980000000807f95eb059ca11f800000003189791eb13d191a <|
  consChunk 288 0x8000000058619bd737fb5c5e80000000043f595fd9b3e71c8000000081264b0d15e53170 <|
  consChunk 288 0x8000000031729c8aa93042f7800000001c4423d07c3d61e48000000008687fa92bcb8005 <|
  consChunk 288 0x8000000002049dab34f8b16f8000000029f078ebaae6ff638000000005bde4aeaeee5683 <|
  consChunk 288 0x80000000000049d4c122148080000000007ff0b74a6dca67800000001621157646573c0a <|
  0x80000000004d4fafd0fc7f18800000000047c7511ae3d0ed80000000000000094bbb0ba0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7075` pass. -/
theorem node7075_first : firstCheck 7075 node7075 = true := by
  cega

/-- The fields `13` to `24` of the node `7075` pass. -/
theorem node7075_second : fieldsCheck 13 12 7075 node7075 = true := by
  cega

/-- The stored value of the node `7076`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7076 : ℕ :=
  consChunk 288 0x7ffffffffff468ebc21b25fe7fffffffffeb73c5572a25b380000000000f57306cefe35e <|
  consChunk 288 0x7ffffffffffb7384313b9701800000000007a9658d6f79148000000000072df7cdd5f001 <|
  consChunk 288 0x80000000000315a1d01c9aa57ffffffffffebabc6e00b36c8000000000047f3158a4a45a <|
  consChunk 288 0x7fffffffffffdcb85114c48380000000000242c010d5d3577ffffffffffd8b039b165862 <|
  consChunk 288 0x8000000000017265960ed1ec800000000000d1026d4a97d77ffffffffffe6fc996087ab1 <|
  consChunk 288 0x80000000000067bd62c3070b7fffffffffff027a1a1318197fffffffffff84935a546641 <|
  consChunk 288 0x800000000000840faf5774297fffffffffff04858470eca78000000000007bbf45c90ace <|
  consChunk 288 0x8000000000009c0fe5a5696c7fffffffffffec79db0736ef800000000000adcdf9f86b35 <|
  consChunk 288 0x8000006dad1c19eb90756c20800000303b319422782998707fffffffffffe169901253c9 <|
  consChunk 288 0x8000000ecccbd7b324f7bdb88000000fe85c9c0f9f66574480000026a29aeed6c79fb1d0 <|
  consChunk 288 0x80000000ca072262b3d8366d80000004b77786023d284ffe8000000700714b87f0cb7802 <|
  consChunk 288 0x800000012b68073d23b8607780000001a287f534ec7b9a8580000002f26346dbca3e810f <|
  consChunk 288 0x8000000042db1957970982968000000082e1ef7aa990c1df8000000032b2dce6b35a067a <|
  consChunk 288 0x800000005a3ea1e6445319ae80000000045a588319fd66c080000000832c49d407667daf <|
  consChunk 288 0x80000000321260f4f1384a0b800000001cc6befb26e038fe800000000897ef8594fc6a9e <|
  consChunk 288 0x80000000020b1dbca8445407800000002af3cf0be0f002288000000005d4f68a516d1d3e <|
  consChunk 288 0x8000000000004b4dfc9ae4c780000000007f70540f2650ad80000000165ddb2bbf17d335 <|
  0x80000000004fcb81100ff9d580000000004a38fc59fb873080000000000000096024e75d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7076` pass. -/
theorem node7076_first : firstCheck 7076 node7076 = true := by
  cega

/-- The fields `13` to `24` of the node `7076` pass. -/
theorem node7076_second : fieldsCheck 13 12 7076 node7076 = true := by
  cega

/-- The stored value of the node `7077`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7077 : ℕ :=
  consChunk 288 0x7ffffffffff3bbbdf8112a1a7fffffffffea4ad774fedba38000000000101a682f6f11b0 <|
  consChunk 288 0x7ffffffffffb296c6ae38976800000000008156f9e9133d38000000000079d853f45b280 <|
  consChunk 288 0x80000000000346c7d2cda47b7ffffffffffea286f4dea74d800000000004bb8186c26e9c <|
  consChunk 288 0x7fffffffffffd13f2a46dc3580000000000262a204a372667ffffffffffd68ab30dc5c33 <|
  consChunk 288 0x80000000000187567c371f4b800000000000df45d52683d57ffffffffffe5d6c3fb49f47 <|
  consChunk 288 0x8000000000006b64ec8c00c67ffffffffffef158d199d0227fffffffffff82f841510dda <|
  consChunk 288 0x800000000000862d9a58ee747ffffffffffef83227c66d4580000000000084de7563196f <|
  consChunk 288 0x800000000000a352f44ba3897ffffffffffff01f3d54a86c800000000000b9faf050a2b8 <|
  consChunk 288 0x8000006fa6f1375565c798d0800000311c51d745732c30b87fffffffffffe28874e3f7cc <|
  consChunk 288 0x8000000f0d45114b391cd94c80000010307f5a206cfbe5648000002748538e6e38658b98 <|
  consChunk 288 0x80000000cdab443816540d2080000004cbece28af169305280000007203506b3f0692d5b <|
  consChunk 288 0x8000000130ba9ab1ede369ca80000001a97d880eb990743980000002ffd20afa4a628b5f <|
  consChunk 288 0x800000004402ec585c40f01680000000854545b73aabd00d8000000033c2ff93fcdcad11 <|
  consChunk 288 0x800000005c0fe3af564498ce8000000004757fea01d0d1c3800000008524e926df45d48c <|
  consChunk 288 0x8000000032afbd4260bac321800000001d43a9ee82d206138000000008c7c2f5993a9764 <|
  consChunk 288 0x8000000002101394996bb025800000002bf1ba95293654038000000005ec3861f8612887 <|
  consChunk 288 0x8000000000004cc6c58713ef80000000007ed0e6c8e22e24800000001699a838508c0ed1 <|
  0x8000000000522dc8be156f0180000000004c91e137b650eb8000000000000009734decec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7077` pass. -/
theorem node7077_first : firstCheck 7077 node7077 = true := by
  cega

/-- The fields `13` to `24` of the node `7077` pass. -/
theorem node7077_second : fieldsCheck 13 12 7077 node7077 = true := by
  cega

/-- The stored value of the node `7078`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7078 : ℕ :=
  consChunk 288 0x7ffffffffff30c975bab21f17fffffffffe91fb3d3fef3e4800000000010dd4870e8f4c1 <|
  consChunk 288 0x7ffffffffffade25a796a0a38000000000088239770ef3648000000000080e87538875e0 <|
  consChunk 288 0x8000000000037899b2ed56e87ffffffffffe89b39041929c800000000004f80cad71884e <|
  consChunk 288 0x7fffffffffffc4fbf1fed7c2800000000002829b44da8b9a7ffffffffffd460533ada1ab <|
  consChunk 288 0x8000000000019c53c29735c3800000000000edd7ec3f65df7ffffffffffe4b1451d7195a <|
  consChunk 288 0x8000000000006f0c2521b51e7ffffffffffedfd7ab8e987a7fffffffffff81b3fc91c81b <|
  consChunk 288 0x80000000000087f567e4bedc7ffffffffffeebff4868b7d48000000000008e3f56d71b5e <|
  consChunk 288 0x800000000000aa87f740b6097ffffffffffff407ad1242d6800000000000c675d8e6225b <|
  consChunk 288 0x80000071a175f62a95a61fe08000003203fab28b54d472c87fffffffffffe3bc35325bab <|
  consChunk 288 0x8000000f4d9a8180d9a03e3c800000107776bb5b0df17c7080000027eb58f90a70c2f2e8 <|
  consChunk 288 0x80000000d1297a3e1c8bd58780000004e079004fba9cedeb800000073f3639222e5cf01a <|
  consChunk 288 0x80000001360808c566d9400d80000001b069e68e65b46f28800000030d00d0225af1cd29 <|
  consChunk 288 0x800000004522f1c07869eece8000000087af3d193894a8388000000034bbdda22bda2f3a <|
  consChunk 288 0x800000005dd9df7b0c8a9d0f800000000490a27936858ccb80000000871750fc940742a4 <|
  consChunk 288 0x80000000334d7182dde8a746800000001dbc7df8341030f08000000008f836c1d4aa8961 <|
  consChunk 288 0x800000000213a8164f10d5b3800000002cec27d2f94927c78000000006039eb4aeb42c06 <|
  consChunk 288 0x8000000000004e3dfb00e47680000000007e1866468139338000000016d5c5a804afbcc7 <|
  0x800000000054738953b6ac4180000000004ecf03c8db32e0800000000000000985325322

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7078` pass. -/
theorem node7078_first : firstCheck 7078 node7078 = true := by
  cega

/-- The fields `13` to `24` of the node `7078` pass. -/
theorem node7078_second : fieldsCheck 13 12 7078 node7078 = true := by
  cega

/-- The stored value of the node `7079`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7079 : ℕ :=
  consChunk 288 0x7ffffffffff25c6c42f770327fffffffffe7f416860c26418000000000119e9671b23ed6 <|
  consChunk 288 0x7ffffffffffa9215e6381654800000000008ef23c4cb80f4800000000008805fc4a16197 <|
  consChunk 288 0x800000000003aad2dac051847ffffffffffe70621f9be8608000000000053477c382c1dc <|
  consChunk 288 0x7fffffffffffb7f959a0dc50800000000002a27bd9208f277ffffffffffd2343e5dba430 <|
  consChunk 288 0x800000000001b13ceb31663a800000000000fca5872affee7ffffffffffe38dd6e08da4f <|
  consChunk 288 0x80000000000072ae9be466b57ffffffffffece0d3e5e1ab87fffffffffff80cb7febbaae <|
  consChunk 288 0x8000000000008961c8be92087ffffffffffee001ac7ba3be80000000000097d618faf298 <|
  consChunk 288 0x800000000000b1a35d6fef0b7ffffffffffff82e4a4a7fb6800000000000d32f10ecbca3 <|
  consChunk 288 0x80000073a255b046c49f6ac080000032f488a26157c309007fffffffffffe5024eab1f53 <|
  consChunk 288 0x8000000f8e8ab4d4cb50d1c880000010be13e2a4d0493938800000288d9be9257ef10610 <|
  consChunk 288 0x80000000d48bf0aef599f90080000004f55737897e53904a800000075dd0dcff6c7a4548 <|
  consChunk 288 0x800000013b5ec232020b7dd580000001b762075c0806a9ba800000031a16871a70b1c5e9 <|
  consChunk 288 0x80000000463ed76e7ec4e6f9800000008a252f9835a430c280000000359fee3d1e4da8f5 <|
  consChunk 288 0x800000005fa12fd3f960aaf88000000004ab90a655e8be4680000000890a79cb7657734c <|
  consChunk 288 0x8000000033ee12474d5ab11e800000001e32e5719f2c2c958000000009298558bb6a4719 <|
  consChunk 288 0x8000000002160b7f711024d8800000002de517c8099d42ca80000000061b18cf8349ab16 <|
  consChunk 288 0x8000000000004fb268d0e76380000000007d4ca606b23d188000000017136a839ee7510b <|
  0x80000000005699e729c1a3e8800000000050ed8984ac1609800000000000000995cd4f0e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7079` pass. -/
theorem node7079_first : firstCheck 7079 node7079 = true := by
  cega

/-- The fields `13` to `24` of the node `7079` pass. -/
theorem node7079_second : fieldsCheck 13 12 7079 node7079 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
