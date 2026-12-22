import LatticeDisk.Claims.NonInteger.Part2

/-!
# The grid search over non-integer radii: blocks `280` to `350`

Each theorem is an exact check of up to five radii by the kernel. Each part takes about 80 seconds
and several GB, so every part imports the one before it: that makes `lake` build them in turn.
-/

namespace LatticeDisk.NonInteger

theorem block_280 : block 280 = true := by decide +kernel
theorem block_285 : block 285 = true := by decide +kernel
theorem block_290 : block 290 = true := by decide +kernel
theorem block_295 : block 295 = true := by decide +kernel
theorem block_300 : block 300 = true := by decide +kernel
theorem block_305 : block 305 = true := by decide +kernel
theorem block_310 : block 310 = true := by decide +kernel
theorem block_315 : block 315 = true := by decide +kernel
theorem block_320 : block 320 = true := by decide +kernel
theorem block_325 : block 325 = true := by decide +kernel
theorem block_330 : block 330 = true := by decide +kernel
theorem block_335 : block 335 = true := by decide +kernel
theorem block_340 : block 340 = true := by decide +kernel
theorem block_345 : block 345 = true := by decide +kernel
theorem block_350 : block 350 = true := by decide +kernel

end LatticeDisk.NonInteger
