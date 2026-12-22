import LatticeDisk.Claims.NonInteger.Part4

/-!
# The grid search over non-integer radii: blocks `415` to `465`

Each theorem is an exact check of up to five radii by the kernel. Each part takes about 80 seconds
and several GB, so every part imports the one before it: that makes `lake` build them in turn.
-/

namespace LatticeDisk.NonInteger

theorem block_415 : block 415 = true := by decide +kernel
theorem block_420 : block 420 = true := by decide +kernel
theorem block_425 : block 425 = true := by decide +kernel
theorem block_430 : block 430 = true := by decide +kernel
theorem block_435 : block 435 = true := by decide +kernel
theorem block_440 : block 440 = true := by decide +kernel
theorem block_445 : block 445 = true := by decide +kernel
theorem block_450 : block 450 = true := by decide +kernel
theorem block_455 : block 455 = true := by decide +kernel
theorem block_460 : block 460 = true := by decide +kernel
theorem block_465 : block 465 = true := by decide +kernel

end LatticeDisk.NonInteger
