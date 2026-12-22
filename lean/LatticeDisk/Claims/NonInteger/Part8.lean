import LatticeDisk.Claims.NonInteger.Part7

/-!
# The grid search over non-integer radii: blocks `565` to `600`

Each theorem is an exact check of up to five radii by the kernel. Each part takes about 80 seconds
and several GB, so every part imports the one before it: that makes `lake` build them in turn.
-/

namespace LatticeDisk.NonInteger

theorem block_565 : block 565 = true := by decide +kernel
theorem block_570 : block 570 = true := by decide +kernel
theorem block_575 : block 575 = true := by decide +kernel
theorem block_580 : block 580 = true := by decide +kernel
theorem block_585 : block 585 = true := by decide +kernel
theorem block_590 : block 590 = true := by decide +kernel
theorem block_595 : block 595 = true := by decide +kernel
theorem block_600 : (listed 600 || unbeaten 600) = true := by decide +kernel

end LatticeDisk.NonInteger
