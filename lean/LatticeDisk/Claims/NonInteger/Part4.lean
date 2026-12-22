import LatticeDisk.Claims.NonInteger.Part3

/-!
# The grid search over non-integer radii: blocks `355` to `410`

Each theorem is an exact check of up to five radii by the kernel. Each part takes about 80 seconds
and several GB, so every part imports the one before it: that makes `lake` build them in turn.
-/

namespace LatticeDisk.NonInteger

theorem block_355 : block 355 = true := by decide +kernel
theorem block_360 : block 360 = true := by decide +kernel
theorem block_365 : block 365 = true := by decide +kernel
theorem block_370 : block 370 = true := by decide +kernel
theorem block_375 : block 375 = true := by decide +kernel
theorem block_380 : block 380 = true := by decide +kernel
theorem block_385 : block 385 = true := by decide +kernel
theorem block_390 : block 390 = true := by decide +kernel
theorem block_395 : block 395 = true := by decide +kernel
theorem block_400 : block 400 = true := by decide +kernel
theorem block_405 : block 405 = true := by decide +kernel
theorem block_410 : block 410 = true := by decide +kernel

end LatticeDisk.NonInteger
