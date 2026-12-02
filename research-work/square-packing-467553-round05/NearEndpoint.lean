import Frozen24Cells

/-! A rational 17-square packing at side 4.675530093604552. Its poses were
obtained by rounding and dilating the configuration described in Oscar
Fitzharding, sq17-lean v1.0.0, EndpointGeometry and EndpointRootData.
All statements below are proved directly from the rational table. -/

namespace SquarePackingNearEndpoint

structure Pose where
  x : ℚ
  y : ℚ
  a : ℚ
  b : ℚ

/-- The exact upper side length used by this certificate. -/
def side : ℚ := 584441261700569 / 125000000000000
def epsilon : ℚ := 1 / 1000000000000000000

private def directions : Fin 3 → ℚ × ℚ := ![
  (1, 0),
  (347569687725522731236344507566617706439 / 452430312274477268763655492433382293561,
   289635114651458706760000000000000000000 / 452430312274477268763655492433382293561),
  (8904729746992620934702724822316355772151 / 11095270253007379065297275177683644227849,
   -6618973494454798208600000000000000000000 / 11095270253007379065297275177683644227849)]

-- Integer center numerators on the 10⁻²² grid, followed by the direction index.
private def grid : Fin 17 → ℕ × ℕ × Fin 3 := ![
  (5000000000000001121115, 5000000000000001121115, 0),
  (15000000000000003363345, 5000000000000001121115, 0),
  (5000000000000001121115, 15000000000000003363345, 0),
  (5000000000000001121115, 41755300936045518878885, 0),
  (41755300936045518878885, 5000000000000001121115, 0),
  (31384500780148934638565, 5000000000000001121115, 0),
  (41755300936045518878885, 15000000000000003363345, 0),
  (41755300936045518878885, 41755300936045518878885, 0),
  (7042021556575177175437, 27042021556575181659897, 1),
  (14360434939982251353725, 33880434332633636805387, 1),
  (15567371631708795228733, 21129358718403523594279, 1),
  (22885785015115869407021, 27967771494461978739769, 1),
  (23104827842372221026346, 14084475458651400200085, 1),
  (30271277845222312904194, 21105248252725851462802, 1),
  (23473248265102856235011, 41755300936045518878885, 0),
  (32450737126569668003528, 33724938614938542837558, 2),
  (41755300936045518878885, 26134601325125646315115, 0)]

def pose (i : Fin 17) : Pose :=
  let row := grid i
  let dir := directions row.2.2
  ⟨(row.1 : ℚ) / 10000000000000000000000, (row.2.1 : ℚ) / 10000000000000000000000,
   dir.1, dir.2⟩

private def separatingIndex : Fin 17 → Fin 17 → Fin 4 := ![
  ![0,0,1,1,0,0,0,0,1,1,2,2,2,2,1,3,0],
  ![0,0,0,1,0,0,0,1,1,1,1,1,2,2,1,3,0],
  ![1,0,0,1,0,0,0,0,1,2,2,2,0,0,1,3,0],
  ![1,1,1,0,0,1,0,0,1,3,3,3,3,3,0,0,0],
  ![0,0,0,0,0,0,1,1,3,3,3,3,3,3,1,1,1],
  ![0,0,0,1,0,0,0,1,3,3,3,3,3,1,1,1,1],
  ![0,0,0,0,1,0,0,1,0,3,0,3,0,3,1,1,1],
  ![0,1,0,0,1,1,1,0,2,0,2,2,2,2,0,3,1],
  ![3,3,3,3,1,1,2,0,0,0,1,0,1,1,0,0,2],
  ![3,3,0,1,1,1,1,2,0,0,1,1,1,1,0,2,2],
  ![0,3,0,1,1,1,2,0,1,1,0,0,1,0,3,0,2],
  ![0,3,0,1,1,1,1,0,0,1,0,0,1,1,3,0,2],
  ![0,0,2,1,1,1,2,0,1,1,1,1,0,0,3,3,0],
  ![0,0,2,1,1,3,1,0,1,1,0,1,0,0,3,3,0],
  ![1,1,1,0,1,1,1,0,2,2,1,1,1,1,0,2,0],
  ![1,1,1,2,3,3,3,1,2,0,2,2,1,1,0,0,0],
  ![0,0,0,0,1,1,1,1,0,0,0,0,2,2,0,2,0]]

def normal (i j : Fin 17) : ℚ × ℚ :=
  let p := pose i
  let q := pose j
  (![ (p.a, p.b), (-p.b, p.a), (q.a, q.b), (-q.b, q.a)] : Fin 4 → ℚ × ℚ)
    (separatingIndex i j)

/-- The half-width of the projection onto the supplied normal. -/
def radiusQ (p : Pose) (n m : ℚ) : ℚ := (|p.a*n + p.b*m| + |p.a*m - p.b*n|)/2

abbrev HasWalls (p : Pose) :=
  p.a^2 + p.b^2 = 1 ∧
  |p.a| + |p.b| + 2*epsilon < 2*p.x ∧ |p.a| + |p.b| + 2*epsilon < 2*(side - p.x) ∧
  |p.a| + |p.b| + 2*epsilon < 2*p.y ∧ |p.a| + |p.b| + 2*epsilon < 2*(side - p.y)

abbrev HasGap (p q : Pose) (v : ℚ × ℚ) :=
  v.1^2 + v.2^2 = 1 ∧
  radiusQ p v.1 v.2 + radiusQ q v.1 v.2 + epsilon < |(p.x-q.x)*v.1 + (p.y-q.y)*v.2|

/-- Every one of the 68 true wall margins is greater than 10⁻¹⁸. -/
theorem certified_walls : ∀ i, HasWalls (pose i) := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- Each supplied normal has length one, and its separating margin exceeds 10⁻¹⁸. -/
theorem certified_gaps : ∀ i j, i < j → HasGap (pose i) (pose j) (normal i j) := by
  decide +kernel

private noncomputable def radius (a b n m : ℝ) : ℝ := (|a*n+b*m| + |a*m-b*n|)/2

private theorem projection_bound {x y a b n m : ℝ} (unit : a^2+b^2=1) {z : ℝ × ℝ}
    (hz : z ∈ Sq17.sq x y a b) :
    |(z.1-x)*n + (z.2-y)*m| ≤ radius a b n m := by
  let u := (z.1-x)*a+(z.2-y)*b
  let v := (z.2-y)*a-(z.1-x)*b
  change |u| ≤ 1/2 ∧ |v| ≤ 1/2 at hz
  have eq : (a*n+b*m)*u + (a*m-b*n)*v = (z.1-x)*n + (z.2-y)*m := by
    dsimp [u, v]
    linear_combination ((z.1-x)*n+(z.2-y)*m)*unit
  rw [← eq]
  calc
    _ ≤ |(a*n+b*m)*u| + |(a*m-b*n)*v| := abs_add_le _ _
    _ = |a*n+b*m| * |u| + |a*m-b*n| * |v| := by rw [abs_mul, abs_mul]
    _ ≤ |a*n+b*m| * (1/2) + |a*m-b*n| * (1/2) :=
      add_le_add (mul_le_mul_of_nonneg_left hz.1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _))
    _ = radius a b n m := by unfold radius; ring

private theorem separated_by_projection {x y a b X Y A B n m : ℝ}
    (u1 : a^2+b^2=1) (u2 : A^2+B^2=1)
    (gap : radius a b n m + radius A B n m < |(x-X)*n+(y-Y)*m|) :
    Disjoint (Sq17.sq x y a b) (Sq17.sq X Y A B) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  have p := projection_bound (n := n) (m := m) u1 h1
  have q := projection_bound (n := n) (m := m) u2 h2
  have eq : (x-X)*n + (y-Y)*m =
      ((z.1-X)*n+(z.2-Y)*m) + (-((z.1-x)*n+(z.2-y)*m)) := by ring
  have tri := abs_add_le ((z.1-X)*n+(z.2-Y)*m) (-((z.1-x)*n+(z.2-y)*m))
  rw [← eq, abs_neg] at tri
  linarith only [gap, tri, p, q]

def square (i : Fin 17) : Set (ℝ × ℝ) :=
  Sq17.sq (pose i).x (pose i).y (pose i).a (pose i).b

private theorem eps_pos : (0 : ℚ) < epsilon := by norm_num [epsilon]

private theorem axis_unit (i : Fin 17) :
    ((pose i).a : ℝ)^2 + ((pose i).b : ℝ)^2 = 1 := by
  exact_mod_cast (certified_walls i).1

private theorem fits (i : Fin 17) :
    square i ⊆ Sq17.Propagation.containerBox (side : ℝ) := by
  obtain ⟨_, w₁, w₂, w₃, w₄⟩ := certified_walls i
  have relax {t : ℚ} (h : |(pose i).a|+|(pose i).b|+2*epsilon < t) :
      |(pose i).a|+|(pose i).b| ≤ t := by linarith only [h, eps_pos]
  apply DeskCellBridge.fits_from_walls (axis_unit i)
  · exact_mod_cast relax w₁
  · exact_mod_cast relax w₂
  · exact_mod_cast relax w₃
  · exact_mod_cast relax w₄

private theorem ordered_disjoint (i j : Fin 17) (ij : i < j) : Disjoint (square i) (square j) := by
  let p := pose i
  let q := pose j
  let n := (normal i j).1
  let m := (normal i j).2
  have g : radiusQ p n m + radiusQ q n m + epsilon < |(p.x-q.x)*n+(p.y-q.y)*m| :=
    (certified_gaps i j ij).2
  have g' : radiusQ p n m + radiusQ q n m < |(p.x-q.x)*n+(p.y-q.y)*m| := by
    linarith only [g, eps_pos]
  apply separated_by_projection (n := (n : ℝ)) (m := (m : ℝ)) (axis_unit i) (axis_unit j)
  change radius (p.a : ℝ) (p.b : ℝ) (n : ℝ) (m : ℝ) +
      radius (q.a : ℝ) (q.b : ℝ) (n : ℝ) (m : ℝ) <
    |((p.x : ℝ) - (q.x : ℝ))*(n : ℝ) + ((p.y : ℝ) - (q.y : ℝ))*(m : ℝ)|
  unfold radiusQ at g'
  unfold radius
  exact_mod_cast g'

/-- Seventeen actual closed unit squares fit in the displayed container.
Even their boundaries are pairwise disjoint in this particular configuration. -/
theorem seventeen_fit :
    ∃ Q : Fin 17 → Set (ℝ × ℝ), (∀ i, Sq17.IsUnitSquare (Q i)) ∧
      (∀ i, Q i ⊆ Sq17.Propagation.containerBox (4675530093604552 / 1000000000000000 : ℝ)) ∧
      (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) := by
  refine ⟨square, ?_, ?_, ?_⟩
  · exact fun i => ⟨(pose i).x, (pose i).y, (pose i).a, (pose i).b, axis_unit i, rfl⟩
  · intro i
    have eq : (side : ℝ) = 4675530093604552 / 1000000000000000 := by norm_num [side]
    simpa only [← eq] using fits i
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact ordered_disjoint i j h
    · exact (ordered_disjoint j i h).symm

#print axioms certified_walls
#print axioms certified_gaps
#print axioms seventeen_fit

end SquarePackingNearEndpoint
