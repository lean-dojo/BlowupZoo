/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0948
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7680` to `7687` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7680` to `7687`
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

* `node7680` to `node7687`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7680_first`, `_second` to `node7687_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7680`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7680 : ℕ :=
  consChunk 288 0x80000000000000fca32cfca1800000000000011b9d30c9f47ffffffffffffee2a4c920d6 <|
  consChunk 288 0x800000000000007fe4b7446d7fffffffffffff5fbeb40e6b7fffffffffffff384046ae40 <|
  consChunk 288 0x7fffffffffffffb76826b78d800000000000001fdb928bf47fffffffffffffa305f40f46 <|
  consChunk 288 0x8000000000000015512f09937fffffffffffffd6b47f20128000000000000036af75b04c <|
  consChunk 288 0x7fffffffffffffe283ca0ef87fffffffffffffe617f4b44b8000000000000021304015f1 <|
  consChunk 288 0x7ffffffffffffff50bc5c27f800000000000001ae54df43680000000000000026bb1ac23 <|
  consChunk 288 0x7ffffffffffffffd5692110480000000000000114e842a2c7ffffffffffffff210aae3ce <|
  consChunk 288 0x7ffffffffffffff42d9900c07ffffffffffffffec38a61a87ffffffffffffff0469aacc9 <|
  consChunk 288 0x80000005ca1cc4e13eec860480000005e9f7a883550e00138000000000000001a55f52d5 <|
  consChunk 288 0x800000017e2171b636c26a3d800000028b448d65090a4fd6800000046c129f29ca08cb56 <|
  consChunk 288 0x800000000d40fa7523885f678000000079c9512ce3c5ddb280000000e42654c53e59815c <|
  consChunk 288 0x800000001c14be5597e0e60a8000000031332f9b5bf9ddfb800000004f243c3746af2376 <|
  consChunk 288 0x8000000007f3e165b1ffc6ff80000000106e693804ce38928000000008fd3b0b1338af18 <|
  consChunk 288 0x800000000beb9c52dea5058b8000000000caf203b159b49c800000000db17de7b09f7530 <|
  consChunk 288 0x8000000003eb132d7013649a80000000051af5f66724b6058000000001440ce400e128e2 <|
  consChunk 288 0x80000000000e38416b2237f68000000003dbe040cae4c310800000000028c6bdbcd878e0 <|
  consChunk 288 0x80000000000000002bfbc76780000000000e123a21b1d354800000000248b3c997013e90 <|
  0x800000000009e6e08db8b102800000000009e66d7276273280000000000000000318f787

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7680` pass. -/
theorem node7680_first : firstCheck 7680 node7680 = true := by
  cega

/-- The fields `13` to `24` of the node `7680` pass. -/
theorem node7680_second : fieldsCheck 13 12 7680 node7680 = true := by
  cega

/-- The stored value of the node `7681`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7681 : ℕ :=
  consChunk 288 0x80000000000000fc0228f833800000000000011a5a32b6f67ffffffffffffee47455a30d <|
  consChunk 288 0x80000000000000800e7ff9277fffffffffffff5f84d95aa07fffffffffffff384015c89f <|
  consChunk 288 0x7fffffffffffffb783f7e9e0800000000000001fdaabfb7c7fffffffffffffa305b1b405 <|
  consChunk 288 0x80000000000000155842b1307fffffffffffffd6b3b3d2c780000000000000369e286de0 <|
  consChunk 288 0x7fffffffffffffe279e714af7fffffffffffffe613587b1d80000000000000213d6a62e4 <|
  consChunk 288 0x7ffffffffffffff51614474b800000000000001aedfac48b8000000000000002741a5155 <|
  consChunk 288 0x7ffffffffffffffd536aace5800000000000001144d390457ffffffffffffff201ab0e52 <|
  consChunk 288 0x7ffffffffffffff437091ccd7ffffffffffffffece0028a77ffffffffffffff050075f8b <|
  consChunk 288 0x80000005c74f218a1f22614080000005e60df30ebfd9716a80000000000000019147fe48 <|
  consChunk 288 0x800000017ed04bdcc081ea42800000028b97ba172c153065800000046b1ba451b2dacb7c <|
  consChunk 288 0x800000000d459859cba7ed84800000007a004184f62089c980000000e4b10e3344c80c92 <|
  consChunk 288 0x800000001c0c20db534dc45f800000003121b8919e945c87800000004f237bb37cb1d8cb <|
  consChunk 288 0x8000000007edb5e823f3254a800000001074a565d9c3c3848000000008fd2c36be8def68 <|
  consChunk 288 0x800000000bf5bc76ad90dd368000000000c9c9fd81f56779800000000dbb030c1a982f74 <|
  consChunk 288 0x8000000003ed9bbc0ec667718000000005246e66fa878556800000000144850a1df6d22f <|
  consChunk 288 0x80000000000e1272e6b776a98000000003dd9353681a8cd3800000000029dfd9e42fee8b <|
  consChunk 288 0x80000000000000002bad9e1180000000000dfd236e69b3ed800000000244defe08a9e891 <|
  0x800000000009e2d0865998fd800000000009e25d903dd839800000000000000003174925

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7681` pass. -/
theorem node7681_first : firstCheck 7681 node7681 = true := by
  cega

/-- The fields `13` to `24` of the node `7681` pass. -/
theorem node7681_second : fieldsCheck 13 12 7681 node7681 = true := by
  cega

/-- The stored value of the node `7682`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7682 : ℕ :=
  consChunk 288 0x80000000000000fb4b1011cd80000000000001190126d7027ffffffffffffee656c8219a <|
  consChunk 288 0x80000000000000802f988b657fffffffffffff5f58412cfa7fffffffffffff38520fba1a <|
  consChunk 288 0x7fffffffffffffb7a51e21b5800000000000001fd7c35ae97fffffffffffffa30b057ea3 <|
  consChunk 288 0x80000000000000155cd406167fffffffffffffd6b79a448380000000000000368743ee63 <|
  consChunk 288 0x7fffffffffffffe271b77c617fffffffffffffe610bed928800000000000002147a6151b <|
  consChunk 288 0x7ffffffffffffff5204a7132800000000000001af52c6da880000000000000027b8ea97d <|
  consChunk 288 0x7ffffffffffffffd4fc3c34d80000000000000113a2c49777ffffffffffffff1f3b613d0 <|
  consChunk 288 0x7ffffffffffffff4425066257ffffffffffffffed76d23397ffffffffffffff05b15a8be <|
  consChunk 288 0x80000005c470b5ef028bbb9880000005e21563a49a8188fb80000000000000017dd4730d <|
  consChunk 288 0x800000017f7a6eb00b1f4d55800000028be2119068918ada800000046a163b8d2f46e295 <|
  consChunk 288 0x800000000d4a3059f853c836800000007a36ce8bac2d672880000000e539ec4371764af7 <|
  consChunk 288 0x800000001c02edd0f661f69f80000000310fe7ca137f685f800000004f229cfdeaf9ec04 <|
  consChunk 288 0x8000000007e76d0673f6d4d680000000107a5ee9077cb6c78000000008fcd94431c7a602 <|
  consChunk 288 0x800000000bffb6c6134fd4da8000000000c89dd176eb1e4d800000000dc44635bc119477 <|
  consChunk 288 0x8000000003f033f9e8213e2380000000052ddaef2853f78b800000000145074391c62494 <|
  consChunk 288 0x80000000000df2ccd3572f928000000003df700da791b74980000000002b00c88c342834 <|
  consChunk 288 0x80000000000000002b61816680000000000de51e30276b118000000002411bd1c00eafa4 <|
  0x800000000009deadc6e2b080800000000009de3af25cd4ca8000000000000000031591b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7682` pass. -/
theorem node7682_first : firstCheck 7682 node7682 = true := by
  cega

/-- The fields `13` to `24` of the node `7682` pass. -/
theorem node7682_second : fieldsCheck 13 12 7682 node7682 = true := by
  cega

/-- The stored value of the node `7683`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7683 : ℕ :=
  consChunk 288 0x80000000000000fa7df69f878000000000000117922ebd587ffffffffffffee84bffa184 <|
  consChunk 288 0x800000000000008047e3b0117fffffffffffff5f3903bacd7fffffffffffff387638a156 <|
  consChunk 288 0x7fffffffffffffb7cb99b4ad800000000000001fd2d4ecfd7fffffffffffffa315ffe3e9 <|
  consChunk 288 0x80000000000000155ed60def7fffffffffffffd6c03d1c0980000000000000366ac90472 <|
  consChunk 288 0x7fffffffffffffe26b5261847fffffffffffffe61022cd1a80000000000000214ed9be39 <|
  consChunk 288 0x7ffffffffffffff52a6beea9800000000000001afada565f8000000000000002821919f4 <|
  consChunk 288 0x7ffffffffffffffd4ba5a8a980000000000000112e9745387ffffffffffffff1e6cf1aa8 <|
  consChunk 288 0x7ffffffffffffff44f6de1527ffffffffffffffedfd1b2b77ffffffffffffff067bb4c69 <|
  consChunk 288 0x80000005c1817b697aa0babd80000005de0dfb1ffab0122080000000000000016b11ffc7 <|
  consChunk 288 0x80000001801fc97836d357df800000028c23806ad01cd43d80000004690253a99cee39cc <|
  consChunk 288 0x800000000d4ec24ba5a0765b800000007a6cf5af82ef5f7b80000000e5c0e4efa2b4df52 <|
  consChunk 288 0x800000001bf92717125e4e788000000030fdc044451c017b800000004f21a11917899358 <|
  consChunk 288 0x8000000007e106f34e1131bb80000000107f9390ab580d9f8000000008fc42577f602945 <|
  consChunk 288 0x800000000c098978685e9f108000000000c76dc1043e7f07800000000dcd446d6f0de659 <|
  consChunk 288 0x8000000003f2dbb9248af5d88000000005373a64b4d8fc1a8000000001459401e25bca50 <|
  consChunk 288 0x80000000000dd99040076a3e8000000003e17629ae6a146f80000000002c292843dbaf87 <|
  consChunk 288 0x80000000000000002b17651280000000000dca71d3c481ed80000000023d6c4e1c26f1b9 <|
  0x800000000009da78614749e4800000000009da05aad7dd3780000000000000000313d150

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7683` pass. -/
theorem node7683_first : firstCheck 7683 node7683 = true := by
  cega

/-- The fields `13` to `24` of the node `7683` pass. -/
theorem node7683_second : fieldsCheck 13 12 7683 node7683 = true := by
  cega

/-- The stored value of the node `7684`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7684 : ℕ :=
  consChunk 288 0x80000000000000f99b3273dc80000000000001160db0f1367ffffffffffffeea53991ab9 <|
  consChunk 288 0x8000000000000080576fdd207fffffffffffff5f2707f00c7fffffffffffff38ac5c8152 <|
  consChunk 288 0x7fffffffffffffb7f74ac59b800000000000001fcbe9831a7fffffffffffffa3268d17fa <|
  consChunk 288 0x80000000000000155e491e5c7fffffffffffffd6cd9130b4800000000000003648d412eb <|
  consChunk 288 0x7fffffffffffffe266bfb66a7fffffffffffffe6117bd7fd800000000000002152fdda34 <|
  consChunk 288 0x7ffffffffffffff53473fb8d800000000000001aff067ae7800000000000000287c0dff9 <|
  consChunk 288 0x7ffffffffffffffd471b1f4b800000000000001122277f837ffffffffffffff1daf52f2c <|
  consChunk 288 0x7ffffffffffffff45e5935037ffffffffffffffee731ea6f7ffffffffffffff075e50d8f <|
  consChunk 288 0x80000005be8195987c7b26db80000005d9f7e0d6dce662ad8000000000000001590a9e9d <|
  consChunk 288 0x8000000180c05ce8e52593be800000028c5c0d37091246308000000467e0015b99429a22 <|
  consChunk 288 0x800000000d534ec58ece3208800000007aa2bad892f465d180000000e645f984dbac6015 <|
  consChunk 288 0x800000001beed110c09523908000000030eb48a3392db843800000004f208dcda0d26016 <|
  consChunk 288 0x8000000007da8405ec9fd13680000000108442e57fc21bce8000000008fb687ea948f55b <|
  consChunk 288 0x800000000c13335835f7d6858000000000c639fc76d620ae800000000dd5fbd1fb67b469 <|
  consChunk 288 0x8000000003f593107cd18dc78000000005408bbeea72cad78000000001462bcabf0a1559 <|
  consChunk 288 0x80000000000dc6f39a40e4ba8000000003e3a59428cd3eb280000000002d588d8908adfc <|
  consChunk 288 0x80000000000000002acf3cfe80000000000dad6ad45b02b8800000000239d29b3996b87c <|
  0x800000000009d6306ac6d48e800000000009d5bdceffa217800000000000000003120814

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7684` pass. -/
theorem node7684_first : firstCheck 7684 node7684 = true := by
  cega

/-- The fields `13` to `24` of the node `7684` pass. -/
theorem node7684_second : fieldsCheck 13 12 7684 node7684 = true := by
  cega

/-- The stored value of the node `7685`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7685 : ℕ :=
  consChunk 288 0x80000000000000f8a3597c0b8000000000000114745752c67ffffffffffffeec6cf11424 <|
  consChunk 288 0x80000000000000805e76c6647fffffffffffff5f22042b9a7fffffffffffff38f410469e <|
  consChunk 288 0x7fffffffffffffb827f16e28800000000000001fc316684d7fffffffffffffa33c755bba <|
  consChunk 288 0x80000000000000155b3aee0a7fffffffffffffd6df75825e8000000000000036219d015a <|
  consChunk 288 0x7fffffffffffffe263f832107fffffffffffffe614be4ef58000000000000021541cea98 <|
  consChunk 288 0x7ffffffffffffff53e552b29800000000000001b01bd44f080000000000000028c89c416 <|
  consChunk 288 0x7ffffffffffffffd42319d66800000000000001114f9fc897ffffffffffffff1d0239b29 <|
  consChunk 288 0x7ffffffffffffff46f02f0c07ffffffffffffffeed95cc4d7ffffffffffffff08576ef80 <|
  consChunk 288 0x80000005bb714c401dd82b2280000005d5d35d08b217ebb8800000000000000147c4bbce <|
  consChunk 288 0x80000001815c385a7eb6fc6b800000028c8bd4b403b933718000000466af79dc5334b496 <|
  consChunk 288 0x800000000d57d6f35c38afa1800000007ad826ed6b0ffab780000000e6c9347dc71bdf86 <|
  consChunk 288 0x800000001be3f243f325e3f68000000030d88a72c8045b26800000004f1f6c8a07671ffe <|
  consChunk 288 0x8000000007d3e4b998f501fc8000000010886dfa70b3319d8000000008fa4d911be1678f <|
  consChunk 288 0x800000000c1cb3a7af8ce4b58000000000c502abf6128fca800000000dde6b6faabeece6 <|
  consChunk 288 0x8000000003f85a427e6a1285800000000549ce15c89dede0800000000146cf2d6b492f29 <|
  consChunk 288 0x80000000000dbb22adc8ce768000000003e5fe5b21b8b2a780000000002e8e854afca1bb <|
  consChunk 288 0x80000000000000002a88fd4e80000000000d8e597ba9dbaa80000000023650f77b446061 <|
  0x800000000009d1d5f9d05867800000000009d1637554400a80000000000000000310361a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7685` pass. -/
theorem node7685_first : firstCheck 7685 node7685 = true := by
  cega

/-- The fields `13` to `24` of the node `7685` pass. -/
theorem node7685_second : fieldsCheck 13 12 7685 node7685 = true := by
  cega

/-- The stored value of the node `7686`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7686 : ℕ :=
  consChunk 288 0x80000000000000f797324ff18000000000000112c6fea9f17ffffffffffffeee97337a68 <|
  consChunk 288 0x80000000000000805d5353aa7fffffffffffff5f298995c77fffffffffffff394cbed23f <|
  consChunk 288 0x7fffffffffffffb85d350b95800000000000001fb87a837e7fffffffffffffa357654cbf <|
  consChunk 288 0x800000000000001555c3cae57fffffffffffffd6f5b7df838000000000000035f5712c2a <|
  consChunk 288 0x7fffffffffffffe262e8a48f7fffffffffffffe619dc5c0f8000000000000021524fafd0 <|
  consChunk 288 0x7ffffffffffffff547fb4c1f800000000000001b031300dd80000000000000029074a4f0 <|
  consChunk 288 0x7ffffffffffffffd3cf8fbc58000000000000011073368687ffffffffffffff1c6530dd4 <|
  consChunk 288 0x7ffffffffffffff48156305e7ffffffffffffffef308cfee7ffffffffffffff0964e593d <|
  consChunk 288 0x80000005b850fd5d28458f5780000005d1a0cc302dedcff5800000000000000137439186 <|
  consChunk 288 0x8000000181f373d0d62a4a74800000028cb30137d3c682da8000000465710681338c1c57 <|
  consChunk 288 0x800000000d5c5c48b5342735800000007b0d453be03f6e9780000000e74aa556419ba3a2 <|
  consChunk 288 0x800000001bd89284e02f245e8000000030c590c6c3c8ab0b800000004f1e487284d64521 <|
  consChunk 288 0x8000000007cd29a5628d83ae80000000108c16ec5304396d8000000008f8f3e592c52d0e <|
  consChunk 288 0x800000000c2609e967eb141f8000000000c3c7f987ace14c800000000de692e3a8daadc4 <|
  consChunk 288 0x8000000003fb319da12badde80000000055300999027e3b18000000001477eb5bcc83682 <|
  consChunk 288 0x80000000000db63f0c8111948000000003e88091df7be2d680000000002fca98b5d4a80d <|
  consChunk 288 0x80000000000000002a449a5d80000000000d6d909c13ff91800000000232e9a58ab13b1f <|
  0x800000000009cd6929b3f9b7800000000009ccf6b936c3fc8000000000000000030e5b7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7686` pass. -/
theorem node7686_first : firstCheck 7686 node7686 = true := by
  cega

/-- The fields `13` to `24` of the node `7686` pass. -/
theorem node7686_second : fieldsCheck 13 12 7686 node7686 = true := by
  cega

/-- The stored value of the node `7687`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7687 : ℕ :=
  consChunk 288 0x80000000000000f6779a110a8000000000000111069af5367ffffffffffffef0d1763d06 <|
  consChunk 288 0x8000000000000080547040fc7fffffffffffff5f3d1797d67fffffffffffff39b5bf323a <|
  consChunk 288 0x7fffffffffffffb896b117e8800000000000001fac3950b97fffffffffffffa376fc67af <|
  consChunk 288 0x80000000000000154e0191137fffffffffffffd7101d36cf8000000000000035c4a8a187 <|
  consChunk 288 0x7fffffffffffffe26377f6be7fffffffffffffe620c7762a80000000000000214db6542d <|
  consChunk 288 0x7ffffffffffffff5514efc94800000000000001b031f7ee080000000000000029380ba90 <|
  consChunk 288 0x7ffffffffffffffd37829cdb8000000000000010f8fbdd8a7ffffffffffffff1bd7b534a <|
  consChunk 288 0x7ffffffffffffff4953b41a07ffffffffffffffef798cc757ffffffffffffff0a845a60c <|
  consChunk 288 0x80000005b5210a7210d2b63280000005cd608df8da5f2ae28000000000000001278804e5 <|
  consChunk 288 0x80000001828628182f5be84a800000028cd1bf2511e517fc800000046424f3fed0d3a9fb <|
  consChunk 288 0x800000000d60e023f6cf46ec800000007b42205583cf7f9580000000e7ca5b3d7152d478 <|
  consChunk 288 0x800000001bccb9db50c0030a8000000030b2668291878aba800000004f1d2c0e8549be03 <|
  consChunk 288 0x8000000007c6536dc7207def80000000108f402c2f59ad5c8000000008f75dee915aa811 <|
  consChunk 288 0x800000000c2f3598dccdfd908000000000c28a19a62a57d7800000000dee71de97fc755a <|
  consChunk 288 0x8000000003fe195c125e731c80000000055c22847a471b9a8000000001483aded67816c6 <|
  consChunk 288 0x80000000000db860e49940a98000000003eb2c307adebc968000000000310c51992e5f1b <|
  consChunk 288 0x80000000000000002a0208bb80000000000d4b6472d8d8fe80000000022f9ed48ce71edc <|
  0x800000000009c8ea1b673014800000000009c877bbad62978000000000000000030c785e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7687` pass. -/
theorem node7687_first : firstCheck 7687 node7687 = true := by
  cega

/-- The fields `13` to `24` of the node `7687` pass. -/
theorem node7687_second : fieldsCheck 13 12 7687 node7687 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
