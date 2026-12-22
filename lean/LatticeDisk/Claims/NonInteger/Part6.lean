import LatticeDisk.Claims.NonInteger.Part5

/-!
# The grid search over non-integer radii: blocks `470` to `515`

Each theorem is an exact check of up to five radii by the kernel. Each part takes about 80 seconds
and several GB, so every part imports the one before it: that makes `lake` build them in turn.
-/

namespace LatticeDisk.NonInteger

theorem block_470 : block 470 = true := by decide +kernel
theorem block_475 : block 475 = true := by decide +kernel
theorem block_480 : block 480 = true := by decide +kernel
theorem block_485 : block 485 = true := by decide +kernel
theorem block_490 : block 490 = true := by decide +kernel
theorem block_495 : block 495 = true := by decide +kernel
theorem block_500 : block 500 = true := by decide +kernel
theorem block_505 : block 505 = true := by decide +kernel
theorem block_510 : block 510 = true := by decide +kernel
theorem block_515 : block 515 = true := by decide +kernel

end LatticeDisk.NonInteger
