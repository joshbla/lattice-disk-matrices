import LatticeDisk.Claims.NonInteger.Part1

/-!
# The grid search over non-integer radii: blocks `190` to `275`

Each theorem is an exact check of up to five radii by the kernel. Each part takes about 80 seconds
and several GB, so every part imports the one before it: that makes `lake` build them in turn.
-/

namespace LatticeDisk.NonInteger

theorem block_190 : block 190 = true := by decide +kernel
theorem block_195 : block 195 = true := by decide +kernel
theorem block_200 : block 200 = true := by decide +kernel
theorem block_205 : block 205 = true := by decide +kernel
theorem block_210 : block 210 = true := by decide +kernel
theorem block_215 : block 215 = true := by decide +kernel
theorem block_220 : block 220 = true := by decide +kernel
theorem block_225 : block 225 = true := by decide +kernel
theorem block_230 : block 230 = true := by decide +kernel
theorem block_235 : block 235 = true := by decide +kernel
theorem block_240 : block 240 = true := by decide +kernel
theorem block_245 : block 245 = true := by decide +kernel
theorem block_250 : block 250 = true := by decide +kernel
theorem block_255 : block 255 = true := by decide +kernel
theorem block_260 : block 260 = true := by decide +kernel
theorem block_265 : block 265 = true := by decide +kernel
theorem block_270 : block 270 = true := by decide +kernel
theorem block_275 : block 275 = true := by decide +kernel

end LatticeDisk.NonInteger
