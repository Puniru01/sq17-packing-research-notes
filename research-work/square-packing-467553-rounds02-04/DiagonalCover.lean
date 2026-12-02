import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SquarePackingDiagonal

open scoped BigOperators

/-- Lower-left corners of the 47 lattice boxes, including multiplicities.
Each box has three integer coordinates on each side. -/
private def corners : List (ℤ × ℤ) :=
  [(-7, -2), (-7, -1), (-7, 0), (-6, -3), (-6, 1), (-5, -4),
    (-5, 2), (-4, -5), (-4, -2), (-4, -1), (-4, 0), (-4, 3),
    (-3, -6), (-3, -3), (-3, 1), (-3, 4), (-2, -7), (-2, -4),
    (-2, 2), (-2, 5), (-1, -7), (-1, -4), (-1, -1), (-1, -1),
    (-1, -1), (-1, 2), (-1, 5), (0, -7), (0, -4), (0, 2),
    (0, 5), (1, -6), (1, -3), (1, 1), (1, 4), (2, -5),
    (2, -2), (2, -1), (2, 0), (2, 3), (3, -4), (3, 2),
    (4, -3), (4, 1), (5, -2), (5, -1), (5, 0)]

private def corner (j : Fin 47) : ℤ × ℤ := corners[j.val]'(by simp [corners])

private def hits (j : Fin 47) (u v : ℤ) : Bool :=
  let p := corner j
  decide (p.1 ≤ u ∧ u ≤ p.1 + 2 ∧ p.2 ≤ v ∧ v ≤ p.2 + 2)

private def mass (u v : ℤ) : ℕ :=
  (Finset.univ.filter fun j : Fin 47 => hits j u v).card

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Verify all 225 positions in the bounding box by ordinary kernel computation.
Only the 113 sites with |u| + |v| ≤ 7 carry a covering obligation. -/
private theorem finite_cover :
    ∀ i j : Fin 15, let u := (i.val : ℤ) - 7; let v := (j.val : ℤ) - 7
      |u| + |v| ≤ 7 → 3 ≤ mass u v := by decide +kernel

private theorem cover (u v : ℤ) (h : |u| + |v| ≤ 7) : 3 ≤ mass u v := by
  have hu : -7 ≤ u ∧ u ≤ 7 := by
    have h₁ := (abs_le.mp (show |u| ≤ 7 by linarith [abs_nonneg v])); omega
  have hv : -7 ≤ v ∧ v ≤ 7 := by
    have h₁ := (abs_le.mp (show |v| ≤ 7 by linarith [abs_nonneg u])); omega
  let i : Fin 15 := ⟨(u + 7).toNat, by omega⟩
  let j : Fin 15 := ⟨(v + 7).toNat, by omega⟩
  have hi : (i.val : ℤ) - 7 = u := by dsimp [i]; omega
  have hj : (j.val : ℤ) - 7 = v := by dsimp [j]; omega
  have cert := finite_cover i j
  dsimp only at cert
  rw [hi, hj] at cert
  exact cert h

private noncomputable def snap (x : ℝ) : ℤ := ⌊3*x + 1/2⌋

private theorem snap_interval (x : ℝ) :
    (snap x : ℝ) ≤ 3*x+1/2 ∧ 3*x+1/2 < (snap x : ℝ)+1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private theorem snap_size (x : ℝ) : |(snap x : ℝ)| ≤ 3*|x| + 1/2 := by
  have lo := (snap_interval x).1
  have hi := (snap_interval x).2
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self x, neg_le_abs x]

private theorem snapped_diamond {x y : ℝ} (h : |x| + |y| < 7/3) :
    |snap x| + |snap y| ≤ 7 := by
  have strict : |(snap x : ℝ)| + |(snap y : ℝ)| < 8 := by
    linarith only [h, snap_size x, snap_size y]
  have hz : |snap x| + |snap y| < (8 : ℤ) := by exact_mod_cast strict
  omega

private theorem shared_coordinate {x y : ℝ} {b : ℤ}
    (lx : b ≤ snap x) (ux : snap x ≤ b+2) (ly : b ≤ snap y) (uy : snap y ≤ b+2) :
    |x-y| < 1 := by
  have hxy : (snap x : ℤ) ≤ snap y + 2 := by omega
  have hyx : (snap y : ℤ) ≤ snap x + 2 := by omega
  have h₁ : (snap x : ℝ) ≤ (snap y : ℝ) + 2 := by exact_mod_cast hxy
  have h₂ : (snap y : ℝ) ≤ (snap x : ℝ) + 2 := by exact_mod_cast hyx
  rw [abs_lt]
  constructor <;> linarith [(snap_interval x).1, (snap_interval x).2,
    (snap_interval y).1, (snap_interval y).2]

/-- A finite family in the open radius-7/3 diamond, with sup-norm distances
at least one, has at most fifteen points. -/
theorem diamond_capacity {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    (domain : ∀ i, |u i| + |v i| < 7/3)
    (apart : ∀ i j, i ≠ j → ¬ (|u i - u j| < 1 ∧ |v i - v j| < 1)) :
    Fintype.card ι ≤ 15 := by
  classical
  let w : ι → Fin 47 → ℕ := fun i b => if hits b (snap (u i)) (snap (v i)) then 1 else 0
  have byPoint (i : ι) : 3 ≤ ∑ b, w i b := by
    simpa [w, mass] using cover _ _ (snapped_diamond (domain i))
  have byBox (b : Fin 47) : (∑ i, w i b) ≤ 1 := by
    simp only [w, Finset.sum_boole, Nat.cast_id]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have h (k : ι) (hk : k ∈ Finset.univ.filter (fun l : ι => hits b (snap (u l)) (snap (v l)))) :
        (corner b).1 ≤ snap (u k) ∧ snap (u k) ≤ (corner b).1+2 ∧
        (corner b).2 ≤ snap (v k) ∧ snap (v k) ≤ (corner b).2+2 := by
      simpa [hits] using (Finset.mem_filter.mp hk).2
    obtain ⟨ui, Ui, vi, Vi⟩ := h i hi
    obtain ⟨uj, Uj, vj, Vj⟩ := h j hj
    exact apart i j ne ⟨shared_coordinate ui Ui uj Uj, shared_coordinate vi Vi vj Vj⟩
  have count : Fintype.card ι * 3 ≤ 47 := calc
    Fintype.card ι * 3 = ∑ _i : ι, (3 : ℕ) := by simp
    _ ≤ ∑ i, ∑ b, w i b := Finset.sum_le_sum fun i _ => byPoint i
    _ = ∑ b, ∑ i, w i b := Finset.sum_comm
    _ ≤ ∑ _b : Fin 47, (1 : ℕ) := Finset.sum_le_sum fun b _ => byBox b
    _ = 47 := by simp
  omega

/-- Two wall bounds on each of the original coordinates imply a diamond bound
in the 45-degree coordinate system. -/
private theorem rotated_bound {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |x+y| + |x-y| ≤ 2*r := by
  rcases abs_le.mp hx with ⟨lx, ux⟩
  rcases abs_le.mp hy with ⟨ly, uy⟩
  rcases le_total 0 (x+y) with h₁ | h₁ <;> rcases le_total 0 (x-y) with h₂ | h₂
  all_goals first | rw [abs_of_nonneg h₁] | rw [abs_of_nonpos h₁]
  all_goals first | rw [abs_of_nonneg h₂] | rw [abs_of_nonpos h₂]
  all_goals linarith

private theorem small_manhattan {c x y : ℝ} (h₁ : |c*(x+y)| < 1)
    (h₂ : |c*(x-y)| < 1) : c * (|x| + |y|) < 1 := by
  rcases abs_lt.mp h₁ with ⟨ll, lu⟩
  rcases abs_lt.mp h₂ with ⟨dl, du⟩
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  all_goals first | rw [abs_of_nonneg hx] | rw [abs_of_nonpos hx]
  all_goals first | rw [abs_of_nonneg hy] | rw [abs_of_nonpos hy]
  all_goals linarith

def Inside (x y a b p q : ℝ) : Prop :=
  |a*(p-x)+b*(q-y)| < 1/2 ∧ |-b*(p-x)+a*(q-y)| < 1/2

def Contained {ι : Type*} (s : ℝ) (x y a b : ι → ℝ) : Prop :=
  ∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
    |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*(s-x i) ∧
    |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*(s-y i)

def DisjointInteriors {ι : Type*} (x y a b : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ p q, Inside (x i) (y i) (a i) (b i) p q →
    ¬ Inside (x j) (y j) (a j) (b j) p q

private theorem inside_incircle {x y a b p q : ℝ} (unit : a^2+b^2=1)
    (disk : (p-x)^2+(q-y)^2 < 1/4) : Inside x y a b p q := by
  let u := a*(p-x)+b*(q-y)
  let v := -b*(p-x)+a*(q-y)
  have eq : u^2+v^2 = (p-x)^2+(q-y)^2 := calc
    _ = (a^2+b^2)*((p-x)^2+(q-y)^2) := by dsimp [u, v]; ring
    _ = _ := by rw [unit, one_mul]
  change |u| < 1/2 ∧ |v| < 1/2
  constructor
  · nlinarith [sq_abs u, abs_nonneg u, sq_nonneg v]
  · nlinarith [sq_abs v, abs_nonneg v, sq_nonneg u]

/-- The actual centers in every legal frozen configuration are separated by
Euclidean distance at least one, including contacts at distance exactly one. -/
theorem center_spacing {ι : Type*} (x y a b : ι → ℝ) (unit : ∀ i, a i^2+b i^2=1)
    (disjoint : DisjointInteriors x y a b) {i j : ι} (ij : i ≠ j) :
    1 ≤ (x i-x j)^2+(y i-y j)^2 := by
  by_contra! small
  let p := (x i+x j)/2
  let q := (y i+y j)/2
  have di : (p-x i)^2+(q-y i)^2 < 1/4 := by dsimp [p, q]; nlinarith only [small]
  have dj : (p-x j)^2+(q-y j)^2 < 1/4 := by dsimp [p, q]; nlinarith only [small]
  exact disjoint i j ij p q (inside_incircle (unit i) di) (inside_incircle (unit j) dj)

private theorem coordinate_bound {a b x y c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c) :
    |a*x+b*y| ≤ c*(|x|+|y|) := calc
  _ ≤ |a*x| + |b*y| := abs_add_le _ _
  _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
  _ ≤ c*|x| + c*|y| :=
    add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  _ = _ := by ring

private theorem midpoint_inside {a b x y X Y c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c)
    (gap : c*(|X-x|+|Y-y|) < 1) :
    Inside x y a b ((x+X)/2) ((y+Y)/2) := by
  have hx : (x+X)/2-x = (X-x)/2 := by ring
  have hy : (y+Y)/2-y = (Y-y)/2 := by ring
  have scale : c*(|(X-x)/2| + |(Y-y)/2|) < 1/2 := by
    rw [abs_div, abs_div]
    norm_num
    linarith only [gap]
  unfold Inside
  rw [hx, hy]
  exact ⟨lt_of_le_of_lt (coordinate_bound ha hb) scale,
    lt_of_le_of_lt (coordinate_bound (by simpa only [abs_neg] using hb : |-b| ≤ c) ha) scale⟩

/-- Transfer from squares of independent orientations to the finite certificate.
The two dimension bounds may differ from square to square. -/
theorem diagonal_family_capacity {ι : Type*} [Fintype ι] (s c : ℝ) (hc : 0 < c)
    (x y a b : ι → ℝ) (container : Contained s x y a b) (disjoint : DisjointInteriors x y a b)
    (axes : ∀ i, |a i| ≤ c ∧ |b i| ≤ c)
    (span : ∀ i, c*(s-(|a i|+|b i|)) < 7/3) :
    Fintype.card ι ≤ 15 := by
  let u := fun i => c*((x i-s/2)+(y i-s/2))
  let v := fun i => c*((x i-s/2)-(y i-s/2))
  apply diamond_capacity u v
  · intro i
    obtain ⟨_, xl, xu, yl, yu⟩ := container i
    let r := (s-(|a i|+|b i|))/2
    have hx : |x i-s/2| ≤ r := by rw [abs_le]; dsimp [r]; constructor <;> linarith
    have hy : |y i-s/2| ≤ r := by rw [abs_le]; dsimp [r]; constructor <;> linarith
    dsimp [u, v]
    rw [abs_mul, abs_mul, abs_of_pos hc, ← mul_add]
    calc
      _ ≤ c*(2*r) := mul_le_mul_of_nonneg_left (rotated_bound hx hy) hc.le
      _ = c*(s-(|a i|+|b i|)) := by dsimp [r]; ring
      _ < _ := span i
  · intro i j ne both
    have hplus : |c*((x j-x i)+(y j-y i))| < 1 := by
      rw [show c*((x j-x i)+(y j-y i)) = u j-u i by dsimp [u]; ring, abs_sub_comm]
      exact both.1
    have hminus : |c*((x j-x i)-(y j-y i))| < 1 := by
      rw [show c*((x j-x i)-(y j-y i)) = v j-v i by dsimp [v]; ring, abs_sub_comm]
      exact both.2
    have gap := small_manhattan hplus hminus
    have first := midpoint_inside (axes i).1 (axes i).2 gap
    have reverse : c*(|x i-x j|+|y i-y j|) < 1 := by
      simpa only [abs_sub_comm (x i) (x j), abs_sub_comm (y i) (y j)] using gap
    have second := midpoint_inside (axes j).1 (axes j).2 reverse
    exact disjoint i j ne _ _ first (by simpa only [add_comm (x j) (x i), add_comm (y j) (y i)] using second)

private theorem large_extent {a b : ℝ} (unit : a^2+b^2 = 1)
    (ha : |a| ≤ 143/200) (hb : |b| ≤ 143/200) : (1413 : ℝ)/1000 ≤ |a|+|b| := by
  have low {x y : ℝ} (hxy : x^2+y^2 = 1) (bound : |y| ≤ 143/200) : (69 : ℝ)/100 ≤ |x| := by
    by_contra! smaller
    have small := sq_lt_sq' (show -(69/100 : ℝ) < |x| by linarith [abs_nonneg x]) smaller
    have big := sq_le_sq' (show -(143/200 : ℝ) ≤ |y| by linarith [abs_nonneg y]) bound
    nlinarith only [hxy, small, big, sq_abs x, sq_abs y]
  have la := low unit hb
  have lb := low (show b^2+a^2=1 by linarith only [unit]) ha
  have dif := sq_le_sq' (show -(1/40 : ℝ) ≤ |a|-|b| by linarith)
    (show |a|-|b| ≤ (1/40 : ℝ) by linarith)
  by_contra! h
  have bad := sq_lt_sq' (show -(1413/1000 : ℝ) < |a|+|b| by linarith [abs_nonneg a, abs_nonneg b]) h
  nlinarith only [unit, dif, bad, sq_abs a, sq_abs b]

/-- At the desk's side length, at most fifteen independently rotated squares
have both absolute direction components at most 143/200. -/
theorem near_diagonal_count (x y a b : Fin 17 → ℝ)
    (container : Contained (467553/100000) x y a b) (disjoint : DisjointInteriors x y a b) :
    Fintype.card {i : Fin 17 // |a i| ≤ 143/200 ∧ |b i| ≤ 143/200} ≤ 15 := by
  let J := {i : Fin 17 // |a i| ≤ 143/200 ∧ |b i| ≤ 143/200}
  apply diagonal_family_capacity (ι := J) (467553/100000) (143/200) (by norm_num)
    (fun i => x i.val) (fun i => y i.val) (fun i => a i.val) (fun i => b i.val)
    (fun i => container i.val) (fun i j ne => disjoint i.val j.val (fun h => ne (Subtype.ext h)))
    (fun i => i.property)
  intro i
  have he := large_extent (container i.val).1 i.property.1 i.property.2
  linarith only [he]

/-- Sixteen or more squares oriented at 45 degrees need side at least
10 sqrt(2) / 3. The bound concerns this orientation class. -/
theorem side_for_diagonal_squares {ι : Type*} [Fintype ι] (s : ℝ) (x y a b : ι → ℝ)
    (many : 16 ≤ Fintype.card ι) (container : Contained s x y a b)
    (disjoint : DisjointInteriors x y a b)
    (diagonal : ∀ i, |a i| = Real.sqrt 2/2 ∧ |b i| = Real.sqrt 2/2) :
    10*Real.sqrt 2/3 ≤ s := by
  by_contra! small
  have pos : 0 < Real.sqrt 2/2 := by positivity
  have span (i : ι) : Real.sqrt 2/2*(s-(|a i|+|b i|)) < 7/3 := by
    rw [(diagonal i).1, (diagonal i).2]
    calc
      _ < Real.sqrt 2/2*(10*Real.sqrt 2/3-(Real.sqrt 2/2+Real.sqrt 2/2)) :=
        mul_lt_mul_of_pos_left (sub_lt_sub_right small _) pos
      _ = 7/3 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have few := diagonal_family_capacity s (Real.sqrt 2/2) pos x y a b container disjoint
    (fun i => ⟨(diagonal i).1.le, (diagonal i).2.le⟩) span
  omega

#print axioms diamond_capacity
#print axioms center_spacing
#print axioms diagonal_family_capacity
#print axioms near_diagonal_count
#print axioms side_for_diagonal_squares

end SquarePackingDiagonal
