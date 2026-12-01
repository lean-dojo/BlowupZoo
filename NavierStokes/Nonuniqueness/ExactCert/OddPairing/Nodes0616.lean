/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0604
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4928` to `4935` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4928` to `4935`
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

* `node4928` to `node4935`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4928_first`, `_second` to `node4935_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4928`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4928 : ℕ :=
  consChunk 288 0x7ffffffffff6b6f8073c4e447fffffffffeef51c1ee1f02d80000000000cef944d27ef9a <|
  consChunk 288 0x7ffffffffffc358c7ba0a24e8000000000062907c2b1d91d80000000000605189ff1fa60 <|
  consChunk 288 0x800000000002835fcfaf90b07ffffffffffed64c0541f3398000000000039b1d6d449d3f <|
  consChunk 288 0x7fffffffffffa4212502b871800000000001b8eb1e19fec17ffffffffffdf5c8c640db25 <|
  consChunk 288 0x8000000000011ded841a78fe800000000000bb0606dfd16a7ffffffffffeca73c5949eb4 <|
  consChunk 288 0x80000000000048f797de2ec57fffffffffff1cdf37a845f97fffffffffffc2c6710c7862 <|
  consChunk 288 0x8000000000003e4cb56b3e127fffffffffff47e063b0ed478000000000007670ed4af3ac <|
  consChunk 288 0x800000000000734fa3dceeec800000000000168fc46c06488000000000009dd53a7320a7 <|
  consChunk 288 0x8000006d657a7d209cf91d0080000036771a147b7edb0f207ffffffffffffe2fa4c87afd <|
  consChunk 288 0x8000000e06c85959aeb4c6728000000e701ea16e64e9cc3c80000022266e863abbc2ff20 <|
  consChunk 288 0x80000000ac3fb01dab149772800000047e343ae59b5586408000000624811a4361ae48a3 <|
  consChunk 288 0x8000000111fcab33b47d29328000000182defc6b823da38380000002a9a2790da7402ee3 <|
  consChunk 288 0x800000003de50ef6ebbd40b18000000076a7e025b24e55f180000000290bbf8e0a33a3d0 <|
  consChunk 288 0x8000000057bc0cea958e8622800000000193d25b4750a8198000000073f8436b359f1f79 <|
  consChunk 288 0x8000000028ef247ec3147995800000001aa9dded28c8f4c68000000007949a7feed00201 <|
  consChunk 288 0x800000000146132f50663536800000002bae28a928a78bdd80000000029092c990cd514c <|
  consChunk 288 0x80000000000053f4f151747980000000001815acf69c1ef58000000011b267ae763515ac <|
  0x8000000000474e93ddf7e63a8000000000443350425b6f6a8000000000000008e5b6c36d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4928` pass. -/
theorem node4928_first : firstCheck 4928 node4928 = true := by
  cega

/-- The fields `13` to `24` of the node `4928` pass. -/
theorem node4928_second : fieldsCheck 13 12 4928 node4928 = true := by
  cega

/-- The stored value of the node `4929`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4929 : ℕ :=
  consChunk 288 0x7ffffffffff7050a65dfd1c17fffffffffef6b7859bf77af80000000000cb2d48cd0c005 <|
  consChunk 288 0x7ffffffffffc58d4bac82b69800000000005fce666d98cc2800000000005d29ce7234a20 <|
  consChunk 288 0x8000000000026d1b9491fa427ffffffffffee3056981c4a98000000000038376f2865a77 <|
  consChunk 288 0x7fffffffffffad65cb2502e0800000000001ad26816adf4f7ffffffffffe04ce04a2e0b0 <|
  consChunk 288 0x80000000000116499045e67e800000000000b3cd1bbef9297ffffffffffed1b8957a5c1a <|
  consChunk 288 0x80000000000046e2e086e6667fffffffffff254cacc1f1f97fffffffffffc1ae40970126 <|
  consChunk 288 0x8000000000003ed38e5611537fffffffffff4b98eea291018000000000007159a94f1d7b <|
  consChunk 288 0x80000000000070711890235b80000000000014d103dbc62f80000000000097c64b70e3b8 <|
  consChunk 288 0x8000006a7d5dc06ae09fd15080000035800157e4363899587ffffffffffffe6856497653 <|
  consChunk 288 0x8000000da1a768c677688db88000000df650b7440d5a79388000002103de3a99e1fc0708 <|
  consChunk 288 0x80000000a5415f09a85cbf3280000004605e1d17e1c02f6180000005ebaefeb1969c1655 <|
  consChunk 288 0x800000010ad5a9059d9c2cc7800000017757303bc7056249800000029253c297c6383d8a <|
  consChunk 288 0x800000003b973bd9545189a780000000737014bb606f627980000000267baf755878a1e8 <|
  consChunk 288 0x80000000546f57c857a6a45e8000000001a579c6f289d2a880000000712f91cee2d1c771 <|
  consChunk 288 0x80000000283c0d64390f44f5800000001997e887572704168000000007461bf7a397c58b <|
  consChunk 288 0x800000000137b4afd31f0bef800000002a00a80390b6bc2580000000029bb2f7ada6c5d9 <|
  consChunk 288 0x8000000000005553f6a185c38000000000164c4ddd04f49e80000000113d082fb38af777 <|
  0x80000000004653a2c86d1f048000000000433a4dfde783188000000000000008f82f5e45

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4929` pass. -/
theorem node4929_first : firstCheck 4929 node4929 = true := by
  cega

/-- The fields `13` to `24` of the node `4929` pass. -/
theorem node4929_second : fieldsCheck 13 12 4929 node4929 = true := by
  cega

/-- The stored value of the node `4930`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4930 : ℕ :=
  consChunk 288 0x7ffffffffff75b63d4c7b5bf7fffffffffeff054caea7e7780000000000c6c26a84dcd0c <|
  consChunk 288 0x7ffffffffffc7f9f7aa99e10800000000005cb857465e3558000000000059ac5c664c4d5 <|
  consChunk 288 0x80000000000254898a319ddf7ffffffffffef0ec77ecd24980000000000368da18aab8b8 <|
  consChunk 288 0x7fffffffffffb739d5b0a3ac8000000000019fe8c14f4f127ffffffffffe158b2055d4b7 <|
  consChunk 288 0x8000000000010dab52a56790800000000000abe31988322f7ffffffffffed9eadcae35fe <|
  consChunk 288 0x80000000000044995c2965c77fffffffffff2e8bafec04587fffffffffffc0ac7f19818e <|
  consChunk 288 0x8000000000003f3cbe05ba807fffffffffff4fe6dafd9a4a8000000000006bcece3885be <|
  consChunk 288 0x8000000000006d35dbf0868080000000000012eed70326b480000000000091235b30e4d3 <|
  consChunk 288 0x8000006755f4a495fc1a15c08000003466f2fd93524225907ffffffffffffe9f243a40a9 <|
  consChunk 288 0x8000000d34c34cd3592ad9b88000000d74ff4387e1afe0368000001fd040804935a35408 <|
  consChunk 288 0x800000009df2e929edef5c21800000043ffa210a6c5179e180000005afe6e67ccedefb85 <|
  consChunk 288 0x80000001030e75fbd0e3255e800000016b006114986b62e88000000279afe81218955ce5 <|
  consChunk 288 0x80000000392c3df0183886c0800000006ffae4a7b50c5ebd8000000023e8b4bc785c1b48 <|
  consChunk 288 0x8000000050f9ab904fdcdc358000000001b7080a2a24bfa9800000006e1e98bdadcaa5e6 <|
  consChunk 288 0x80000000276ea9a9371d7dd880000000187a86ad483e77248000000006f59bc5c877c641 <|
  consChunk 288 0x80000000012873eccc473a9280000000283e24915745eb668000000002a5e191a518604e <|
  consChunk 288 0x80000000000056a7e6d74f2f8000000000149818ddf580fa8000000010beecff2661a87a <|
  0x80000000004540bdef00f0f88000000000422a28d396b33680000000000000090a7e2e1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4930` pass. -/
theorem node4930_first : firstCheck 4930 node4930 = true := by
  cega

/-- The fields `13` to `24` of the node `4930` pass. -/
theorem node4930_second : fieldsCheck 13 12 4930 node4930 = true := by
  cega

/-- The stored value of the node `4931`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4931 : ℕ :=
  consChunk 288 0x7ffffffffff7b9f4049f9a2f7ffffffffff083ab58deafc480000000000c1b7424d02b1d <|
  consChunk 288 0x7ffffffffffca9e2c32c28f180000000000594e8746829268000000000055d9e2fe97ed3 <|
  consChunk 288 0x80000000000239af0a13f97c7ffffffffffefffc7bfc3d288000000000034b4728bec475 <|
  consChunk 288 0x7fffffffffffc196f0276fea8000000000019131f90200ec7ffffffffffe27fe2927449b <|
  consChunk 288 0x8000000000010412488ee8df800000000000a34a4a2423377ffffffffffee30a68b1609f <|
  consChunk 288 0x800000000000421bfcb5fe857fffffffffff38995780fc617fffffffffffbfc36eed4901 <|
  consChunk 288 0x8000000000003f86602d8b2c7fffffffffff54cbd6c02c2b80000000000065d2436a9799 <|
  consChunk 288 0x800000000000699d7802f08e80000000000010e9f707da8880000000000089eedd075eab <|
  consChunk 288 0x80000063f277faeea817ad20800000332ca3b84a34e1f9e87ffffffffffffed396904035 <|
  consChunk 288 0x8000000cc08fd67857c117d88000000cecc00c56509facca8000001e8cfc4bbff1c46848 <|
  consChunk 288 0x80000000965dfbe955a16ee6800000041d28ccfcff44b5948000000571712b6b8dd8cf3b <|
  consChunk 288 0x80000000faaf229f0087ba7b800000015de7e10af2193694800000025fd4055534825bd0 <|
  consChunk 288 0x8000000036a717b2623ce218800000006c4b8a33f6b4fc85800000002156e226e302aa4e <|
  consChunk 288 0x800000004d5f5fc116ea42748000000001c861ed01f46d2b800000006ac86d62b9b075d6 <|
  consChunk 288 0x8000000026876d360bfb845680000000175325f07069801e8000000006a36a3ee1d17fbc <|
  consChunk 288 0x8000000001186ff8b9d6b614800000002668fcf8e95ff2798000000002af046c58d200e0 <|
  consChunk 288 0x80000000000057efb11ca65d800000000012fab1cc132cb18000000010387165edefd698 <|
  0x80000000004415ef8b66bf2380000000004102ef930bbb5680000000000000091c340a36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4931` pass. -/
theorem node4931_first : firstCheck 4931 node4931 = true := by
  cega

/-- The fields `13` to `24` of the node `4931` pass. -/
theorem node4931_second : fieldsCheck 13 12 4931 node4931 = true := by
  cega

/-- The stored value of the node `4932`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4932 : ℕ :=
  consChunk 288 0x7ffffffffff8209e1ef9a0007ffffffffff12560c4b0fc7b80000000000bc0b3ffe8f890 <|
  consChunk 288 0x7ffffffffffcd78f2325acba800000000005591a9fad00a08000000000051b393d84119c <|
  consChunk 288 0x8000000000021c94fc35bb1c7fffffffffff102ed348ddb38000000000032ac2ac3f55b4 <|
  consChunk 288 0x7fffffffffffcc75ad504ae580000000000181046b2f13827ffffffffffe3c22a5956fd8 <|
  consChunk 288 0x800000000000f97f5ba8b58c8000000000009a060df6dd217ffffffffffeed15b98f79ef <|
  consChunk 288 0x8000000000003f6c02aaf2337fffffffffff43716ce685747fffffffffffbef552897bf6 <|
  consChunk 288 0x8000000000003fae9d4b07a57fffffffffff5a48c8957fec8000000000005f66aa2933d7 <|
  consChunk 288 0x80000000000065a7ef2028788000000000000ec35e925f7e800000000000822c3758dfdf <|
  consChunk 288 0x8000006056a77b7372c95c9080000031d20974aad5c97db87fffffffffffff0534bcf3d9 <|
  consChunk 288 0x8000000c4591ed9c10cc448a8000000c5e3a66559324f60e8000001d3ba121e251296808 <|
  consChunk 288 0x800000008e8d1d650659dcca80000003f8101a9728b983c480000005309d7ed13eb958b7 <|
  consChunk 288 0x80000000f1c11e26b933756580000001501cd3fd479e45628000000244e06d770c19a908 <|
  consChunk 288 0x80000000340b140fa542ed4c800000006865c10eee25ca6b800000001eca68ca65794005 <|
  consChunk 288 0x8000000049a530b0135ba1668000000001d96a54978d9405800000006730c4e1f967e46f <|
  consChunk 288 0x80000000258702596a9141d880000000162351bed9ecaa6280000000064fdc500ca017cd <|
  consChunk 288 0x800000000107cb5aeff95a53800000002483c2e805f80d288000000002b7011727552cac <|
  consChunk 288 0x800000000000592a4666c71a8000000000117579ac466096800000000faa0355c92660e9 <|
  0x800000000042d3458430847080000000003fc4b4b6dabc5880000000000000092d41eaf4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4932` pass. -/
theorem node4932_first : firstCheck 4932 node4932 = true := by
  cega

/-- The fields `13` to `24` of the node `4932` pass. -/
theorem node4932_second : fieldsCheck 13 12 4932 node4932 = true := by
  cega

/-- The stored value of the node `4933`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4933 : ℕ :=
  consChunk 288 0x7ffffffffff88f3853f159017ffffffffff1d543d050036480000000000b5beb78a9ab37 <|
  consChunk 288 0x7ffffffffffd088f85cb5220800000000005182f2ec7e017800000000004d3b2747dca7f <|
  consChunk 288 0x800000000001fd47f519a3ff7fffffffffff217adf36dfff80000000000307559a6309c7 <|
  consChunk 288 0x7fffffffffffd7cd84c5a8ad8000000000016f64990a42987ffffffffffe51f17b0c119d <|
  consChunk 288 0x800000000000edf4f2838124800000000000901ae46766a87ffffffffffef809f50c6502 <|
  consChunk 288 0x8000000000003c8afe2b68367fffffffffff4f0e63951a147fffffffffffbe446918ac0f <|
  consChunk 288 0x8000000000003fb3aecaa29d7fffffffffff605dc3eecfd8800000000000588f62c03b4f <|
  consChunk 288 0x8000000000006155c316200c8000000000000c7c4b03a3c780000000000079dfc8ddd46b <|
  consChunk 288 0x8000005c86c8cb29765c2f2080000030585cda90561e1bd07fffffffffffff3385292c6a <|
  consChunk 288 0x8000000bc45f5b9e026d9f068000000bca26b5b847a110128000001bdde5eba73c75c91c <|
  consChunk 288 0x80000000868ba0593f3643aa80000003d0db6e6c5320ae3880000004edc29f03d46398d1 <|
  consChunk 288 0x80000000e84f340e2558d7598000000141b026ff9548f97d8000000228f88f6f41f7fdb3 <|
  consChunk 288 0x80000000315bc3456464dcc580000000644dc50178b8b185800000001c479001ab856057 <|
  consChunk 288 0x8000000045d03a47c00bb57d8000000001ea0258ff1040b980000000635bf4984a691774 <|
  consChunk 288 0x80000000246e4b7c600001c18000000014ecb1b4dda7cbce8000000005fb4b04450b48f1 <|
  consChunk 288 0x8000000000f6abe71688ddd980000000229137b806cdc1c08000000002bdbd12901b9603 <|
  consChunk 288 0x8000000000005a569af2fefd800000000010098d39f6acfe800000000f1423d0529d9bfa <|
  0x80000000004178e6f98a6c8d80000000003e6fa2bf4c982d80000000000000093da0629d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4933` pass. -/
theorem node4933_first : firstCheck 4933 node4933 = true := by
  cega

/-- The fields `13` to `24` of the node `4933` pass. -/
theorem node4933_second : fieldsCheck 13 12 4933 node4933 = true := by
  cega

/-- The stored value of the node `4934`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4934 : ℕ :=
  consChunk 288 0x7ffffffffff9058b7d61791f7ffffffffff2930c843de98f80000000000aed2ec4dc8750 <|
  consChunk 288 0x7ffffffffffd3cc9128f1c5b800000000004d2419d6065fb800000000004872dfb49fd6e <|
  consChunk 288 0x800000000001dbd84cfd36667fffffffffff33d5facaab98800000000002e10d7e4efcff <|
  consChunk 288 0x7fffffffffffe394d388ccb58000000000015c5955a93ed27ffffffffffe6960db1acd52 <|
  consChunk 288 0x800000000000e176febc136e800000000000858e72a11a867fffffffffff03e2dc8e2bc7 <|
  consChunk 288 0x800000000000397aceef66857fffffffffff5b6952a0abf87fffffffffffbdb2ea7ddeae <|
  consChunk 288 0x8000000000003f93e38868247fffffffffff6709fe78eec38000000000005150906ff443 <|
  consChunk 288 0x8000000000005ca7fb72b5e78000000000000a163da41bb6800000000000710eec21b2a4 <|
  consChunk 288 0x8000005887a53ac1726bbc108000002ec11a316915fb01a87fffffffffffff5e0cbc28ca <|
  consChunk 288 0x8000000b3d9e6505116da4b48000000b314dbc2db28be2188000001a75a74c7a3b2b4120 <|
  consChunk 288 0x800000007e6594786034c72a80000003a7bb8083641cf73780000004a93df477ee71f17e <|
  consChunk 288 0x80000000de65859bed777bfe8000000132b481efce34d13c800000020c42cfe9840640d5 <|
  consChunk 288 0x800000002e9cf6d9b6033a8f8000000060084f07b9082ee18000000019d2ac55b925cc90 <|
  consChunk 288 0x8000000041e5f1581e2db4518000000001fa096bdcfa7bf5800000005f4ef08b3a9080a3 <|
  consChunk 288 0x80000000233e64499a7c96178000000013b10791c2cc05f88000000005a612e84a151b06 <|
  consChunk 288 0x8000000000e53a8ee55cf21480000000209448594d4e7efd8000000002c31e13afbebd72 <|
  consChunk 288 0x8000000000005b73a7d18a6b80000000000eb7c2a4c916b9800000000e77672079b17f43 <|
  0x800000000040072445feb72880000000003d03f2db5fb40480000000000000094d4804ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4934` pass. -/
theorem node4934_first : firstCheck 4934 node4934 = true := by
  cega

/-- The fields `13` to `24` of the node `4934` pass. -/
theorem node4934_second : fieldsCheck 13 12 4934 node4934 = true := by
  cega

/-- The stored value of the node `4935`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4935 : ℕ :=
  consChunk 288 0x7ffffffffff98352d9acb36e7ffffffffff35e5b96d82b9380000000000a74a1af1d52e5 <|
  consChunk 288 0x7ffffffffffd741b17da4d208000000000048775dfc8a05680000000000435d8c09f33d9 <|
  consChunk 288 0x800000000001b85a2fed36057fffffffffff4733750ffafa800000000002b7fc96070276 <|
  consChunk 288 0x7fffffffffffefc0dfe48bb480000000000147ebd59b64e17ffffffffffe826435b1061d <|
  consChunk 288 0x800000000000d40b08a6a87b8000000000007a6788500cb27fffffffffff109ac5a7caf2 <|
  consChunk 288 0x800000000000363da31f5c647fffffffffff6879f0e8f58e7fffffffffffbd4302c08d32 <|
  consChunk 288 0x8000000000003f4da49a79357fffffffffff6e4bc6df536b80000000000049af1bf0ffd7 <|
  consChunk 288 0x80000000000057a02ae0523a8000000000000792fccc798580000000000067bff9298d1d <|
  consChunk 288 0x800000545e86328651d9fe108000002d0e019fe41c57c1207fffffffffffff844eb6cbbb <|
  consChunk 288 0x8000000ab20532a2b97f8af68000000a9487b4b75d3803ce8000001904e57c45a9702c0c <|
  consChunk 288 0x800000007627b35b4d7a260a800000037ce6364433ecec1380000004637317a5674922ba <|
  consChunk 288 0x80000000d4117f9e5d6d24db80000001233e338bfa2e9dcb80000001eee858f21fa81894 <|
  consChunk 288 0x800000002bd2bcb07b022736800000005b9a90fa0fe093d580000000177015898d65f416 <|
  consChunk 288 0x800000003dec1b8ed1286bd48000000002095d90733186ae800000005b0f481fa3eb8bea <|
  consChunk 288 0x8000000021f8a24e55aadb618000000012722cc9e52455bf800000000550935830f3df3d <|
  consChunk 288 0x8000000000d3a32a87ed6d1a800000001e900892e1a84cf88000000002c70a5333d2c85d <|
  consChunk 288 0x8000000000005c806c7c6e5780000000000d80a6ae83d20e800000000dd474e3e8b65d28 <|
  0x80000000003e7e285700655580000000003b81e5b60d702b80000000000000095cba652d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4935` pass. -/
theorem node4935_first : firstCheck 4935 node4935 = true := by
  cega

/-- The fields `13` to `24` of the node `4935` pass. -/
theorem node4935_second : fieldsCheck 13 12 4935 node4935 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
