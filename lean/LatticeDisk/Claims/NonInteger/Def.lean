import LatticeDisk.Claims.Evaluate

/-!
# The grid search over non-integer radii: definitions (`obs:noninteger`)

The radii are `k / 10` for `10 ≤ k ≤ 600` and the centres `(p / 40, q / 40)` for `p, q ≤ 20`.
-/

namespace LatticeDisk

namespace NonInteger

open Eval

/-- The rank at radius `k / 10` and centre `(p / 40, q / 40)`. -/
def gridRank (k p q : ℕ) : ℕ := rankEval (16 * k ^ 2) 40 p q (2 * (k / 10) + 2)

/-- No centre of the grid beats the quarter shift at radius `k / 10`; by symmetry `q ≤ p` is
enough. -/
def unbeaten (k : ℕ) : Bool :=
  (List.range 21).all fun p => (List.range (p + 1)).all fun q =>
    Nat.ble (gridRank k p q) (gridRank k 10 10)

/-- For each radius `k / 10` at which the quarter shift is beaten, a triple `(k, p, q)` with a
better centre `(p / 40, q / 40)`. -/
def witnesses : List (ℕ × ℕ × ℕ) :=
  [(11, 0, 0), (12, 7, 6), (15, 15, 15), (16, 19, 19), (17, 14, 14), (18, 11, 11), (21, 7, 3),
    (22, 2, 1), (25, 8, 8), (26, 18, 18), (27, 13, 13), (29, 19, 19), (31, 2, 2), (32, 2, 1),
    (36, 17, 10), (37, 13, 13), (39, 9, 9), (41, 1, 1), (42, 3, 3), (46, 17, 4), (47, 13, 4),
    (51, 3, 3), (52, 6, 6), (56, 17, 17), (57, 13, 13), (62, 6, 6), (66, 17, 17), (67, 13, 6),
    (71, 4, 3), (72, 4, 4), (76, 17, 7), (77, 13, 13), (82, 5, 4), (86, 17, 12), (87, 13, 13),
    (91, 8, 3), (92, 7, 7), (97, 13, 13), (102, 6, 6), (106, 17, 17), (107, 13, 13), (112, 6, 6),
    (117, 13, 7), (121, 4, 3), (122, 5, 5), (127, 13, 13), (132, 8, 7), (136, 17, 12),
    (137, 13, 7), (142, 7, 7), (147, 13, 13), (152, 13, 7), (157, 13, 11), (162, 6, 6),
    (167, 13, 6), (171, 5, 3), (172, 7, 6), (177, 13, 13), (182, 7, 7), (187, 13, 8),
    (192, 7, 6), (197, 13, 13), (202, 12, 7), (207, 13, 13), (212, 6, 6), (217, 13, 6),
    (222, 9, 7), (227, 13, 13), (232, 7, 7), (242, 7, 6), (247, 13, 13), (252, 10, 7),
    (257, 13, 13), (262, 7, 7), (267, 13, 6), (277, 13, 13), (282, 7, 6), (292, 7, 6),
    (297, 13, 13), (302, 9, 7), (312, 6, 6), (317, 13, 13), (327, 13, 13), (332, 7, 6),
    (342, 7, 7), (347, 13, 13), (352, 9, 7), (362, 6, 6), (367, 13, 13), (377, 13, 13),
    (382, 7, 7), (387, 13, 10), (397, 13, 13), (402, 8, 7), (412, 6, 6), (417, 13, 13),
    (427, 13, 11), (432, 7, 7), (437, 13, 10), (447, 13, 13), (452, 9, 7), (462, 7, 7),
    (467, 13, 13), (482, 7, 6), (487, 13, 10), (497, 13, 13), (512, 10, 7), (517, 13, 13),
    (532, 7, 6), (537, 13, 11), (547, 13, 10), (567, 13, 11), (582, 7, 6), (597, 13, 10)]

/-- Whether `k` heads one of the witnesses. -/
def listed (k : ℕ) : Bool := witnesses.any fun w => Nat.beq w.1 k

/-- The unlisted radii among `m, …, m + 4` are unbeaten. -/
def block (m : ℕ) : Bool := (List.range 5).all fun t => listed (m + t) || unbeaten (m + t)

end NonInteger

end LatticeDisk
