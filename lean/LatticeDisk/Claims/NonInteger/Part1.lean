import LatticeDisk.Claims.NonInteger.Def

/-!
# The grid search over non-integer radii: blocks `10` to `185`

Each theorem is an exact check of up to five radii by the kernel. Each part takes about 80 seconds
and several GB, so every part imports the one before it: that makes `lake` build them in turn.
-/

namespace LatticeDisk.NonInteger

theorem block_10 : block 10 = true := by decide +kernel
theorem block_15 : block 15 = true := by decide +kernel
theorem block_20 : block 20 = true := by decide +kernel
theorem block_25 : block 25 = true := by decide +kernel
theorem block_30 : block 30 = true := by decide +kernel
theorem block_35 : block 35 = true := by decide +kernel
theorem block_40 : block 40 = true := by decide +kernel
theorem block_45 : block 45 = true := by decide +kernel
theorem block_50 : block 50 = true := by decide +kernel
theorem block_55 : block 55 = true := by decide +kernel
theorem block_60 : block 60 = true := by decide +kernel
theorem block_65 : block 65 = true := by decide +kernel
theorem block_70 : block 70 = true := by decide +kernel
theorem block_75 : block 75 = true := by decide +kernel
theorem block_80 : block 80 = true := by decide +kernel
theorem block_85 : block 85 = true := by decide +kernel
theorem block_90 : block 90 = true := by decide +kernel
theorem block_95 : block 95 = true := by decide +kernel
theorem block_100 : block 100 = true := by decide +kernel
theorem block_105 : block 105 = true := by decide +kernel
theorem block_110 : block 110 = true := by decide +kernel
theorem block_115 : block 115 = true := by decide +kernel
theorem block_120 : block 120 = true := by decide +kernel
theorem block_125 : block 125 = true := by decide +kernel
theorem block_130 : block 130 = true := by decide +kernel
theorem block_135 : block 135 = true := by decide +kernel
theorem block_140 : block 140 = true := by decide +kernel
theorem block_145 : block 145 = true := by decide +kernel
theorem block_150 : block 150 = true := by decide +kernel
theorem block_155 : block 155 = true := by decide +kernel
theorem block_160 : block 160 = true := by decide +kernel
theorem block_165 : block 165 = true := by decide +kernel
theorem block_170 : block 170 = true := by decide +kernel
theorem block_175 : block 175 = true := by decide +kernel
theorem block_180 : block 180 = true := by decide +kernel
theorem block_185 : block 185 = true := by decide +kernel

end LatticeDisk.NonInteger
