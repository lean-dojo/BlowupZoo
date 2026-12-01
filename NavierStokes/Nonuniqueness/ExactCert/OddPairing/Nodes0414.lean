/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0402
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3312` to `3319` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3312` to `3319`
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

* `node3312` to `node3319`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3312_first`, `_second` to `node3319_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3312`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3312 : ℕ :=
  consChunk 288 0x80000000000005e24b4c1c8480000000000017e0d0b0df357fffffffffffeb15443b0cea <|
  consChunk 288 0x80000000000003ddf85deac07ffffffffffff924e00c29af7ffffffffffffe70ef81bbd6 <|
  consChunk 288 0x7ffffffffffffcc4ffc29c0b800000000000014a24fd64f17fffffffffffffd572fc63d4 <|
  consChunk 288 0x8000000000000002865a86b87fffffffffffffda8d522d83800000000000020a64510801 <|
  consChunk 288 0x7ffffffffffffe6686c7a3247fffffffffffff99aec2a6e38000000000000150817096b8 <|
  consChunk 288 0x800000000000005f754a119d800000000000007ec99ca126800000000000004b0ebfdfd5 <|
  consChunk 288 0x80000000000000224e236d12800000000000004eba6a4d037fffffffffffffd7aa0ac371 <|
  consChunk 288 0x800000000000000c2d2d3a2c7ffffffffffffffae358f4467ffffffffffffed2de3847a9 <|
  consChunk 288 0x800000029856d71c14be3e0c80000002e69292507b11c733800000000000004a5688bd2e <|
  consChunk 288 0x8000000045acd3bc334281cb800000005b6f94002ba2120880000000dec9e57c72076993 <|
  consChunk 288 0x8000000002ab40d2cefa04a980000000178dd36a7979ad63800000003218b3f4df10d4ef <|
  consChunk 288 0x800000000509167d96009d56800000000b816ee08cfe42d480000000100c0335e1b90200 <|
  consChunk 288 0x8000000001bfc4fde0a3445b80000000034a0049f7eac5f6800000000123136423fabdb2 <|
  consChunk 288 0x80000000020b2b7e9a5cb5c38000000000272df023fdb82a8000000002770e79bcad6941 <|
  consChunk 288 0x8000000000adbef078847058800000000170954279e7d08f800000000081e5567c6b42d4 <|
  consChunk 288 0x80000000001b17b33f36ff4d8000000000e9e2e818a6557180000000001791f7c036759f <|
  consChunk 288 0x800000000000005ce68980ac80000000001a525881d4cb2f8000000000ad3f814decd79d <|
  0x800000000009f4c46fc7a8ce80000000000a1517ae6236c680000000000000004f4cd67e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3312` pass. -/
theorem node3312_first : firstCheck 3312 node3312 = true := by
  cega

/-- The fields `13` to `24` of the node `3312` pass. -/
theorem node3312_second : fieldsCheck 13 12 3312 node3312 = true := by
  cega

/-- The stored value of the node `3313`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3313 : ℕ :=
  consChunk 288 0x80000000000005f3a0402fd180000000000017d7aa7b66727fffffffffffeb1a894d4d20 <|
  consChunk 288 0x80000000000003ea9ae23f6e7ffffffffffff92acbe522c07ffffffffffffe6b6d6df9af <|
  consChunk 288 0x7ffffffffffffccc65cb74088000000000000147cd350dc27fffffffffffffd17fdd283f <|
  consChunk 288 0x7ffffffffffffffebd86aee57fffffffffffffd6dac17539800000000000021490311fff <|
  consChunk 288 0x7ffffffffffffe6403eb4bc87fffffffffffff9916cb78e4800000000000014ac235bf15 <|
  consChunk 288 0x800000000000005d4287910f800000000000008567fd69648000000000000046b0341ffa <|
  consChunk 288 0x80000000000000215fb28c728000000000000047c934c7df7fffffffffffffd7295a9c4c <|
  consChunk 288 0x800000000000000605af343d7ffffffffffffffddf4e70d37ffffffffffffed2366bd89e <|
  consChunk 288 0x80000002996cbbc34784a20c80000002e9bfc543fe0f2d9b8000000000000048cac9ba69 <|
  consChunk 288 0x8000000045da2e4af3fdc884800000005bf0dc0abb92334d80000000e028e91cf815ac08 <|
  consChunk 288 0x8000000002ab20d32baa4df28000000017b8080cc08827118000000032663c9d26ee904b <|
  consChunk 288 0x8000000005152727f776fa23800000000b91e2477a33eba880000000101065f5ac40d8c6 <|
  consChunk 288 0x8000000001c2d469c121afb780000000034635692a5f6c5b800000000126710dc96e7e89 <|
  consChunk 288 0x80000000020eeb7e0792991a800000000026ee1f93fc16a580000000027a6779e7b8024b <|
  consChunk 288 0x8000000000adc2c6bdd47100800000000171eaa9e34642718000000000828ec1a082b001 <|
  consChunk 288 0x80000000001ab47ec1a87b328000000000ea7698688d96a08000000000176cce3e23edd8 <|
  consChunk 288 0x800000000000005aa8a0107980000000001972ac1be2bc488000000000ae62e46d4c6103 <|
  0x800000000009fab46618e6a280000000000a1aca90cc26f580000000000000004e2f55eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3313` pass. -/
theorem node3313_first : firstCheck 3313 node3313 = true := by
  cega

/-- The fields `13` to `24` of the node `3313` pass. -/
theorem node3313_second : fieldsCheck 13 12 3313 node3313 = true := by
  cega

/-- The stored value of the node `3314`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3314 : ℕ :=
  consChunk 288 0x800000000000060451a3500c80000000000017ccc4b64f0d7fffffffffffeb20b669f1ce <|
  consChunk 288 0x80000000000003f6cb2a75427ffffffffffff9314a80c39c7ffffffffffffe661e390e7e <|
  consChunk 288 0x7ffffffffffffcd41c3abff580000000000001455fd06a857fffffffffffffcd77c06c07 <|
  consChunk 288 0x7ffffffffffffffb194118677fffffffffffffd2fce24ac5800000000000021e604fbfce <|
  consChunk 288 0x7ffffffffffffe61d760672f7fffffffffffff98803211448000000000000144d29cf0a5 <|
  consChunk 288 0x800000000000005ace7f684e800000000000008bf7f9798e8000000000000042597245c6 <|
  consChunk 288 0x80000000000000204b6982758000000000000040f13a12e37fffffffffffffd6a1bcce26 <|
  consChunk 288 0x7fffffffffffffffc0d9342e8000000000000000c9aefdb87ffffffffffffed1ed75bc6b <|
  consChunk 288 0x800000029a91601820c56e9980000002ecf7b8ae0efa8f0e800000000000004715701adf <|
  consChunk 288 0x800000004609496fd861bb1d800000005c759c4e0be4c49180000000e19153b0a4acd548 <|
  consChunk 288 0x8000000002ab2a0d8fd481b88000000017e31b3af92088d58000000032b5ac5b262a2935 <|
  consChunk 288 0x8000000005216614f2bec1cf800000000ba2bebc659b5f428000000010153e500471dc61 <|
  consChunk 288 0x8000000001c5f6176e505c3680000000034292ab4835bb2c800000000129deae3de8ac36 <|
  consChunk 288 0x800000000212bd768725e394800000000026b79680ffc65380000000027db8a5a73743e3 <|
  consChunk 288 0x8000000000adf54587dc9fcc80000000017348c22814ec4180000000008326c3699291af <|
  consChunk 288 0x80000000001a5b855e4b2e318000000000eaf7b0911af14b80000000001747dfc601119a <|
  consChunk 288 0x80000000000000587a404f2a8000000000189054e12e372f8000000000af8bd746301725 <|
  0x80000000000a009b81c383a480000000000a2074f008133780000000000000004d14062d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3314` pass. -/
theorem node3314_first : firstCheck 3314 node3314 = true := by
  cega

/-- The fields `13` to `24` of the node `3314` pass. -/
theorem node3314_second : fieldsCheck 13 12 3314 node3314 = true := by
  cega

/-- The stored value of the node `3315`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3315 : ℕ :=
  consChunk 288 0x800000000000061463fab86f80000000000017c036bc2dfc7fffffffffffeb27c0886b2d <|
  consChunk 288 0x800000000000040289a7fbd17ffffffffffff938545bb4f57ffffffffffffe60ff5969b5 <|
  consChunk 288 0x7ffffffffffffcdc1e6158e88000000000000142dee048dd7fffffffffffffc95aa78a99 <|
  consChunk 288 0x7ffffffffffffff79a90d0f67fffffffffffffcef51075088000000000000227d3017917 <|
  consChunk 288 0x7ffffffffffffe6001a034047fffffffffffff97ea7d2086800000000000013eb6adf553 <|
  consChunk 288 0x80000000000000581b984c8d800000000000009277e7ac67800000000000003e0d1a22ee <|
  consChunk 288 0x800000000000001f1266e348800000000000003a368ae7327fffffffffffffd6136e1179 <|
  consChunk 288 0x7ffffffffffffff9625312f380000000000000039f21a0dc7ffffffffffffed2022f9c92 <|
  consChunk 288 0x800000029bc4b60bb5d942cb80000002f03a3425fc62b9e8800000000000004538246035 <|
  consChunk 288 0x80000000463a229f30e1266a800000005cfdc93f6363db3480000000e302feea3d21d302 <|
  consChunk 288 0x8000000002ab5c95251d1e8580000000180f0acd341a53d8800000003306f45b189999bd <|
  consChunk 288 0x80000000052dd2e448665092800000000bb3fcd9c1d853de80000000101a8e5ccb18051c <|
  consChunk 288 0x8000000001c929d246887ae980000000033f1a89f979e46780000000012d5b7cc9c95fb5 <|
  consChunk 288 0x800000000216a0cf7d5589658000000000268a18ef0e1259800000000280ff6ddd266554 <|
  consChunk 288 0x8000000000ae564e57ea86a2800000000174af2ba95fe6eb800000000083ae54a6747f7c <|
  consChunk 288 0x80000000001a0c2e31854d1c8000000000eb65f985ff1f13800000000017239da9866831 <|
  consChunk 288 0x80000000000000565af41570800000000017abec3fcc0acf8000000000b0ba843a08a4f6 <|
  0x80000000000a0679556c78f880000000000a26153ed7b1a280000000000000004bfaf745

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3315` pass. -/
theorem node3315_first : firstCheck 3315 node3315 = true := by
  cega

/-- The fields `13` to `24` of the node `3315` pass. -/
theorem node3315_second : fieldsCheck 13 12 3315 node3315 = true := by
  cega

/-- The stored value of the node `3316`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3316 : ℕ :=
  consChunk 288 0x8000000000000623dc25fca880000000000017b2178fbe2e7fffffffffffeb2f9ca03642 <|
  consChunk 288 0x800000000000040dd731eeeb7ffffffffffff93fe1da16707ffffffffffffe5c0e05da36 <|
  consChunk 288 0x7ffffffffffffce467668c7d80000000000001404c774f4e7fffffffffffffc5286b45bc <|
  consChunk 288 0x7ffffffffffffff4427b0e167fffffffffffffcac498b79f8000000000000230e6fdb106 <|
  consChunk 288 0x7ffffffffffffe5e82d2bdce7fffffffffffff97553c38928000000000000138728c227f <|
  consChunk 288 0x80000000000000552c442b9a8000000000000098e62f26d28000000000000039cda09ab1 <|
  consChunk 288 0x800000000000001db5f5e5ba80000000000000339d20d1bf7fffffffffffffd57ea9037f <|
  consChunk 288 0x7ffffffffffffff2edcfb84c80000000000000065c8812447ffffffffffffed273315c12 <|
  consChunk 288 0x800000029d06ae1fd8fc1e1580000002f387008309b0f1f8800000000000004334b028f3 <|
  consChunk 288 0x80000000466cb6d7e7161262800000005d895744728b31cf80000000e47dc5963995db66 <|
  consChunk 288 0x8000000002abb870de68349680000000183bd487aa215a3580000000335a05fd34bf2644 <|
  consChunk 288 0x80000000053a6d3d92636309800000000bc595394439ceef800000001020580668d314b2 <|
  consChunk 288 0x8000000001cc6f67ed61f3ae80000000033bcf6126e1f2e8800000000130e6a962b43f0d <|
  consChunk 288 0x80000000021a94e5ef770622800000000026655e98f1ab2d800000000284395fdb9462fd <|
  consChunk 288 0x8000000000aee59075f0f8e48000000001761d88c79b99008000000000842685dfd5a27f <|
  consChunk 288 0x800000000019c5cdc8c259df8000000000ebc16201d0a0fe8000000000170083f2b9c080 <|
  consChunk 288 0x80000000000000544a48e819800000000016c61b7a6f6d5f8000000000b1ef0f139e307c <|
  0x80000000000a0c4d8b781cef80000000000a2babd7a4c60080000000000000004ae4383b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3316` pass. -/
theorem node3316_first : firstCheck 3316 node3316 = true := by
  cega

/-- The fields `13` to `24` of the node `3316` pass. -/
theorem node3316_second : fieldsCheck 13 12 3316 node3316 = true := by
  cega

/-- The stored value of the node `3317`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3317 : ℕ :=
  consChunk 288 0x8000000000000632bfb4ab1380000000000017a27e35d0b27fffffffffffeb383f52c7ad <|
  consChunk 288 0x8000000000000418b5498abd7ffffffffffff947eafd70bc7ffffffffffffe5746e5ddea <|
  consChunk 288 0x7ffffffffffffcecf20f156c800000000000013daac0ee837fffffffffffffc0e07bc110 <|
  consChunk 288 0x7ffffffffffffff1121e7d8a7fffffffffffffc66c8d868b80000000000002399b922ae0 <|
  consChunk 288 0x7ffffffffffffe5d5ab1f0ba7fffffffffffff96c008ec7d80000000000001320a9865be <|
  consChunk 288 0x800000000000005202e5d8e4800000000000009f41599b6d80000000000000359d410d00 <|
  consChunk 288 0x800000000000001c3797f3e6800000000000002d28f14ccb7fffffffffffffd4e3a75535 <|
  consChunk 288 0x7fffffffffffffec670386c88000000000000008ff0cc5557ffffffffffffed33ec83492 <|
  consChunk 288 0x800000029e573c5b68e70d6680000002f6ddec93e16cb9ed80000000000000410cf0b5f2 <|
  consChunk 288 0x8000000046a103b870c5ff18800000005e183b79c9df28a480000000e601856f5a03af0b <|
  consChunk 288 0x8000000002ac3dacb0678c458000000018697667f2ad9cbb8000000033aed3a8efb42a5d <|
  consChunk 288 0x80000000054734efb1b10a5e800000000bd780c38376d9768000000010269d68d3ef4cd8 <|
  consChunk 288 0x8000000001cfc6a7a52b4a40800000000338b387ccd1ff628000000001347f5ed2118f33 <|
  consChunk 288 0x80000000021e9916b528f34c80000000002649157ba95bbf800000000287643cd355a2a0 <|
  consChunk 288 0x8000000000afa28f29c1a835800000000177937dd052898e800000000084907dd260e63e <|
  consChunk 288 0x80000000001987a985e8db438000000000ec0a0340bb669c800000000016df18853eb6c5 <|
  consChunk 288 0x800000000000005247cfdbeb800000000015df9808352a818000000000b32994c8e3136d <|
  0x80000000000a12187df54e5d80000000000a31391b3bf3be800000000000000049cfd728

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3317` pass. -/
theorem node3317_first : firstCheck 3317 node3317 = true := by
  cega

/-- The fields `13` to `24` of the node `3317` pass. -/
theorem node3317_second : fieldsCheck 13 12 3317 node3317 = true := by
  cega

/-- The stored value of the node `3318`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3318 : ℕ :=
  consChunk 288 0x8000000000000641150e6b83800000000000179181e268097fffffffffffeb419cc2c816 <|
  consChunk 288 0x8000000000000423263ade1f7ffffffffffff95067406d707ffffffffffffe52a5ea6f7f <|
  consChunk 288 0x7ffffffffffffcf5b8a1d29d800000000000013afc0d27e37fffffffffffffbc81c028bf <|
  consChunk 288 0x7fffffffffffffee0ac1092c7fffffffffffffc1edb0ceca8000000000000241f0bc5575 <|
  consChunk 288 0x7ffffffffffffe5c887c04c27fffffffffffff962a876572800000000000012b838162c9 <|
  consChunk 288 0x800000000000004ea1c2846b80000000000000a5881ce1fd80000000000000317df5fd70 <|
  consChunk 288 0x800000000000001a99080d1d8000000000000026ddf6b3ba7fffffffffffffd442a2947e <|
  consChunk 288 0x7fffffffffffffe5d19da1bc800000000000000b842a5c1e7ffffffffffffed462f3c356 <|
  consChunk 288 0x800000029fb65c322d3b5a6f80000002fa3ed09007890f1c800000000000003ec2ce54e0 <|
  consChunk 288 0x8000000046d7086b8a91e93a800000005eaa6c759763433380000000e78e20b65b9cb236 <|
  consChunk 288 0x8000000002acec68084ffb79800000001897eef0294fc89e8000000034055182dfc411d8 <|
  consChunk 288 0x8000000005542a0cbbaf4943800000000be9b8f65119446f80000000102d6121b723bf7a <|
  consChunk 288 0x8000000001d32f61c5cd08c3800000000335c9645773fb1180000000013824c6a64eb0e1 <|
  consChunk 288 0x800000000222acc72c0223c180000000002634e3eeb9ae1080000000028a7e0ddb7b189b <|
  consChunk 288 0x8000000000b08ca7d8a8552f80000000017910b11d82bccf800000000084ed79060014a8 <|
  consChunk 288 0x80000000001950facb7bfe048000000000ec40248d25f094800000000016bfe9966c6c6f <|
  consChunk 288 0x8000000000000050531d7a29800000000014f92076dcd83f8000000000b46a2b3a5fe3b9 <|
  0x80000000000a17da9154b6b980000000000a36bd7483ce15800000000000000048bde136

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3318` pass. -/
theorem node3318_first : firstCheck 3318 node3318 = true := by
  cega

/-- The fields `13` to `24` of the node `3318` pass. -/
theorem node3318_second : fieldsCheck 13 12 3318 node3318 = true := by
  cega

/-- The stored value of the node `3319`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3319 : ℕ :=
  consChunk 288 0x800000000000064ee36601ff800000000000177f39f0d2437fffffffffffeb4ba89f6757 <|
  consChunk 288 0x800000000000042d2d1392777ffffffffffff9594d9eca577ffffffffffffe4e265668fb <|
  consChunk 288 0x7ffffffffffffcfeb4ef3d4c800000000000013842cf0f217fffffffffffffb80a9b8793 <|
  consChunk 288 0x7fffffffffffffeb2dcdb90c7fffffffffffffbd4876528a8000000000000249e7239d6a <|
  consChunk 288 0x7ffffffffffffe5c0af7e8637fffffffffffff95946650ab8000000000000124e23e6217 <|
  consChunk 288 0x800000000000004b0b01027080000000000000abb95a7b41800000000000002d717a2bca <|
  consChunk 288 0x8000000000000018dc36eb558000000000000020c02d236d7fffffffffffffd39bd47329 <|
  consChunk 288 0x7fffffffffffffdf31449e38800000000000000de9ab72777ffffffffffffed5dd69df0a <|
  consChunk 288 0x80000002a124127a652f5cf380000002fda98f7c671826bc800000000000003c58399c1b <|
  consChunk 288 0x80000000470ec636a9f6a5ae800000005f3fe2d7cfdc24c180000000e9237f277a1ba1a7 <|
  consChunk 288 0x8000000002adc4de4196ae498000000018c73d5e456a426380000000345d75d9a6d004f2 <|
  consChunk 288 0x8000000005614cfb9dd8504b800000000bfc381197ed0127800000001034a67f4f7fdbf3 <|
  consChunk 288 0x8000000001d6a9676715e004800000000333137794a6bfaa80000000013bd60e46d393bc <|
  consChunk 288 0x800000000226cf6a418bf47c8000000000262869ef97083e80000000028d85304c5fbb08 <|
  consChunk 288 0x8000000000b1a317427b6ae880000000017a94cb5b774c188000000000853ec9fc031d03 <|
  consChunk 288 0x80000000001920f1b0ccd6888000000000ec643ccf132737800000000016a38b8d455af7 <|
  consChunk 288 0x800000000000004e6bc9a5c2800000000014137a0a2af13f8000000000b5b0e07b8fb65e <|
  0x80000000000a1d943f7c0a7d80000000000a3c396392627d800000000000000047ae62ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3319` pass. -/
theorem node3319_first : firstCheck 3319 node3319 = true := by
  cega

/-- The fields `13` to `24` of the node `3319` pass. -/
theorem node3319_second : fieldsCheck 13 12 3319 node3319 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
