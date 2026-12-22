import LatticeDisk.Claims.NonInteger.Part6

/-!
# The grid search over non-integer radii: blocks `520` to `560`

Each theorem is an exact check of up to five radii by the kernel. Each part takes about 80 seconds
and several GB, so every part imports the one before it: that makes `lake` build them in turn.
-/

namespace LatticeDisk.NonInteger

theorem block_520 : block 520 = true := by decide +kernel
theorem block_525 : block 525 = true := by decide +kernel
theorem block_530 : block 530 = true := by decide +kernel
theorem block_535 : block 535 = true := by decide +kernel
theorem block_540 : block 540 = true := by decide +kernel
theorem block_545 : block 545 = true := by decide +kernel
theorem block_550 : block 550 = true := by decide +kernel
theorem block_555 : block 555 = true := by decide +kernel
theorem block_560 : block 560 = true := by decide +kernel

end LatticeDisk.NonInteger
