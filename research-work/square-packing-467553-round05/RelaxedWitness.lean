import Frozen24Cells

/-! An explicit center-distance relaxation witness for the side 467553/100000.
All cell labels, coordinates and barycentric data are checked against the
24 original rational vertex lists. The direction (1,0) fits each square
separately. Pairwise center-distance is the pair constraint in this result. -/

namespace SquarePackingRelaxed

open Sq17.Propagation Sq17.ExactCells

private structure Row where
  label : Fin 24
  millix : ℕ
  milliy : ℕ
  vertexA : ℕ
  vertexB : ℕ
  vertexC : ℕ
  alpha : ℚ
  beta : ℚ
  gamma : ℚ

-- Label, center in thousandths, three vertex indices and their convex weights.
private def rows : Fin 20 → Row := ![
  ⟨0, 501, 581, 0, 2, 3, 709/790, 1/790, 8/79⟩,
  ⟨1, 3501, 581, 0, 1, 2, 135/158, 17/395, 81/790⟩,
  ⟨2, 501, 4053, 0, 1, 3, 61/395, 1/790, 667/790⟩,
  ⟨3, 3501, 4053, 0, 1, 3, 4/395, 23/158, 667/790⟩,
  ⟨4, 1501, 581, 0, 1, 2, 1483/2116, 405267/1927676, 81/911⟩,
  ⟨5, 1501, 4053, 0, 2, 3, 123/911, 633/2116, 1090745/1927676⟩,
  ⟨6, 1001, 1449, 0, 1, 2, 410/911, 625569/1927676, 477/2116⟩,
  ⟨7, 4001, 1449, 0, 1, 2, 175/911, 1122829/1927676, 477/2116⟩,
  ⟨8, 2501, 581, 0, 1, 2, 539/2056, 207379/318680, 27/310⟩,
  ⟨9, 2501, 4053, 0, 2, 3, 41/310, 1517/2056, 41397/318680⟩,
  ⟨10, 501, 2317, 0, 1, 3, 506287/956040, 1/930, 965/2056⟩,
  ⟨11, 3501, 2317, 0, 1, 3, 16345/63736, 17/62, 965/2056⟩,
  ⟨14, 1001, 3185, 0, 2, 3, 603/2116, 501/911, 318227/1927676⟩,
  ⟨15, 4001, 3185, 0, 1, 2, 175/911, 179033/1927676, 1513/2116⟩,
  ⟨17, 2001, 3185, 3, 4, 5, 96130/621419, 14124410170/16754077659, 61/26961⟩,
  ⟨18, 1501, 2317, 0, 2, 4, 9489/19295, 71/908, 33189/77180⟩,
  ⟨19, 2001, 1449, 0, 3, 4, 69/71, 437094/58554623, 1212332/58554623⟩,
  ⟨21, 2501, 2317, 0, 2, 3, 745/908, 9311/77180, 1136/19295⟩,
  ⟨22, 3001, 1449, 1, 2, 3, 368/817, 13069/26961, 92/1419⟩,
  ⟨23, 3001, 3185, 3, 4, 5, 3680/26961, 259/627, 368/817⟩]

/-- Distinct occupied labels for the twenty-point example. -/
def label (i : Fin 20) : Fin 24 := (rows i).label

/-- Coordinates of the grid points in the original unit-square scale. -/
def centerQ (i : Fin 20) : ℚ × ℚ :=
  ((rows i).millix / 1000, (rows i).milliy / 1000)

def center (i : Fin 20) : ℝ × ℝ := realPoint (centerQ i)

private def triangle (i : Fin 20) : HullTriangleWitness :=
  let v := vertices (label i)
  let r := rows i
  ⟨v.getD r.vertexA (0, 0), v.getD r.vertexB (0, 0), v.getD r.vertexC (0, 0),
   r.alpha, r.beta, r.gamma⟩

private def WallQ (p : ℚ × ℚ) : Prop :=
  (1 : ℚ) ≤ 2 * p.1 ∧ 1 ≤ 2 * (467553/100000 - p.1) ∧
  (1 : ℚ) ≤ 2 * p.2 ∧ 1 ≤ 2 * (467553/100000 - p.2)

private instance (p : ℚ × ℚ) : Decidable (WallQ p) := by unfold WallQ; infer_instance

private theorem row_checks : ∀ i : Fin 20,
    triangleHullCheck (vertices (label i)) (centerQ i) (triangle i) = true ∧
    WallQ (centerQ i) := by decide +kernel

private theorem pair_checks : ∀ i j : Fin 20, i ≠ j →
    label i ≠ label j ∧
    (1 : ℚ) ≤ ((centerQ i).1 - (centerQ j).1)^2 + ((centerQ i).2 - (centerQ j).2)^2 := by
  decide +kernel

private theorem cast_upper (z : ℚ) (h : 1 ≤ 2 * (467553/100000 - z)) :
    (1 : ℝ) ≤ 2 * (467553/100000 - (z : ℝ)) := by
  have h' : ((1 : ℚ) : ℝ) ≤ ((2 * (467553/100000 - z) : ℚ) : ℝ) := by exact_mod_cast h
  simpa only [Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_div, Rat.cast_sub] using h'

/-- Twenty rational centers have different true labels, satisfy the four
unrotated single-square wall constraints, and have mutual distance at least one. -/
theorem twenty_centers :
    Function.Injective label ∧
    (∀ i, center i ∈ cell (label i) ∧
      (1 : ℝ) ≤ 2 * (center i).1 ∧ 1 ≤ 2 * (467553/100000 - (center i).1) ∧
      (1 : ℝ) ≤ 2 * (center i).2 ∧ 1 ≤ 2 * (467553/100000 - (center i).2)) ∧
    (∀ i j, i ≠ j →
      (1 : ℝ) ≤ ((center i).1 - (center j).1)^2 + ((center i).2 - (center j).2)^2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j eq
    by_contra ne
    exact (pair_checks i j ne).1 eq
  · intro i
    obtain ⟨m, a, b, c, d⟩ := row_checks i
    refine ⟨triangleHullCheck_sound _ _ _ m, ?_⟩
    dsimp only [center, realPoint]
    exact ⟨by exact_mod_cast a, cast_upper _ b, by exact_mod_cast c, cast_upper _ d⟩
  · intro i j ij
    dsimp only [center, realPoint]
    exact_mod_cast (pair_checks i j ij).2

/-- At each witness center, the unit square with direction (1,0) meets every wall. -/
theorem single_square_fits (i : Fin 20) :
    DeskCellBridge.closedSquare (center i).1 (center i).2 1 0 ⊆
      DeskCellBridge.container (467553/100000) := by
  obtain ⟨_, xl, xu, yl, yu⟩ := twenty_centers.2.1 i
  apply DeskCellBridge.fits_from_walls (by norm_num)
  · simpa using xl
  · simpa using xu
  · simpa using yl
  · simpa using yu

#print axioms twenty_centers
#print axioms single_square_fits

end SquarePackingRelaxed
