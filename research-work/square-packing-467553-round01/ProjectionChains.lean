import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SquarePackingRoundOne

abbrev Index := Fin 17

/-- Unit-square interior in the coordinates of the frozen task. -/
def Inside (x y a b p q : ℝ) : Prop :=
  |a * (p - x) + b * (q - y)| < 1 / 2 ∧
  |-b * (p - x) + a * (q - y)| < 1 / 2

def Contained (s : ℝ) (x y a b : Index → ℝ) : Prop :=
  ∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
    |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * (s - x i) ∧
    |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * (s - y i)

def DisjointInteriors (x y a b : Index → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ p q, Inside (x i) (y i) (a i) (b i) p q →
    ¬ Inside (x j) (y j) (a j) (b j) p q

noncomputable def extent (a b : ℝ) : ℝ := |a| + |b|
noncomputable def width (a b : ℝ) : ℝ := 1 / extent a b

private theorem extent_bounds {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) :
    1 ≤ extent a b ∧ extent a b ≤ Real.sqrt 2 := by
  unfold extent
  have hprod := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  have hsum := add_nonneg (abs_nonneg a) (abs_nonneg b)
  constructor
  · nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| + |b| - 1)]
  · nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]

private theorem project_lt {a b dx dy w : ℝ}
    (h : 0 < |a| + |b|) (hx : |dx| < w / 2) (hy : |dy| < w / 2)
    (hw : (|a| + |b|) * w = 1) : |a * dx + b * dy| < 1 / 2 := by
  let r := max |dx| |dy|
  have hr : r < w / 2 := max_lt hx hy
  calc
    |a * dx + b * dy| ≤ |a * dx| + |b * dy| := abs_add_le _ _
    _ = |a| * |dx| + |b| * |dy| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * r + |b| * r :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg a))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg b))
    _ = (|a| + |b|) * r := by ring
    _ < (|a| + |b|) * (w / 2) := mul_lt_mul_of_pos_left hr h
    _ = 1 / 2 := by linarith only [hw]

private theorem inside_inner {x y a b p q : ℝ} (unit : a ^ 2 + b ^ 2 = 1)
    (hx : |p - x| < width a b / 2) (hy : |q - y| < width a b / 2) :
    Inside x y a b p q := by
  have h : 0 < extent a b := lt_of_lt_of_le zero_lt_one (extent_bounds unit).1
  have hw : extent a b * width a b = 1 := by
    simp [width, ne_of_gt h]
  constructor
  · exact project_lt h hx hy hw
  · apply project_lt (a := -b) (b := a) _ hx hy
    · simpa [extent, add_comm] using hw
    · simpa [extent, add_comm] using h

/-- The two projected open intervals are disjoint in this order. -/
private def Before (c w : Index → ℝ) (i j : Index) : Prop :=
  c i + w i / 2 ≤ c j - w j / 2

private theorem common_coordinate {u v r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h₁ : ¬ u + r / 2 ≤ v - t / 2) (h₂ : ¬ v + t / 2 ≤ u - r / 2) :
    ∃ z, |z - u| < r / 2 ∧ |z - v| < t / 2 := by
  let left := max (u - r / 2) (v - t / 2)
  let right := min (u + r / 2) (v + t / 2)
  have hgap : left < right := by
    apply max_lt <;> apply lt_min <;> linarith
  refine ⟨(left + right) / 2, ?_, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith [le_max_left (u - r / 2) (v - t / 2),
      min_le_left (u + r / 2) (v + t / 2)]
  · rw [abs_lt]
    constructor <;> linarith [le_max_right (u - r / 2) (v - t / 2),
      min_le_right (u + r / 2) (v + t / 2)]

private def Steps (R : Index → Index → Prop) : ℕ → Index → Prop
  | 0, _ => True
  | n + 1, j => ∃ i, Steps R n i ∧ R i j

private noncomputable def level (R : Index → Index → Prop) (i : Index) : Fin 4 := by
  classical
  exact if Steps R 3 i then 3 else if Steps R 2 i then 2 else if Steps R 1 i then 1 else 0

private theorem levels_differ {R : Index → Index → Prop}
    (short : ∀ i, ¬ Steps R 4 i) {i j : Index} (edge : R i j) :
    level R i ≠ level R j := by
  classical
  by_cases h3 : Steps R 3 i
  · exact (short j ⟨i, h3, edge⟩).elim
  by_cases h2 : Steps R 2 i
  · have hj : Steps R 3 j := ⟨i, h2, edge⟩
    simp [level, h3, h2, hj]
  by_cases h1 : Steps R 1 i
  · have hj : Steps R 2 j := ⟨i, h1, edge⟩
    simp only [level, ite_eq_right h3, ite_eq_right h2, ite_eq_left h1, ite_eq_left hj]
    split_ifs <;> decide
  · have hj : Steps R 1 j := ⟨i, trivial, edge⟩
    simp only [level, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1, ite_eq_left hj]
    split_ifs <;> decide

private theorem chain_in_one_direction (X Y : Index → Index → Prop)
    (sep : ∀ i j, i ≠ j → X i j ∨ X j i ∨ Y i j ∨ Y j i) :
    (∃ i, Steps X 4 i) ∨ (∃ i, Steps Y 4 i) := by
  classical
  by_contra! short
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k => (level X k, level Y k)) (by decide)
  have hx : level X i = level X j := congrArg Prod.fst eq
  have hy : level Y i = level Y j := congrArg Prod.snd eq
  rcases sep i j ne with a | b | c | d
  · exact levels_differ short.1 a hx
  · exact levels_differ short.1 b hx.symm
  · exact levels_differ short.2 c hy
  · exact levels_differ short.2 d hy.symm

private theorem middle_three (s : ℝ) (c h w : Index → ℝ)
    (bounds : ∀ i, h i ≤ 2 * c i ∧ h i ≤ 2 * (s - c i))
    (pos : ∀ i, 0 < w i) (endCost : ∀ i, 2 ≤ h i + w i)
    (chain : ∃ i, Steps (Before c w) 4 i) :
    ∃ j k l, j ≠ k ∧ k ≠ l ∧ j ≠ l ∧ w j + w k + w l ≤ s - 2 := by
  obtain ⟨m, l, el, hlm⟩ := chain
  obtain ⟨k, ek, hkl⟩ := el
  obtain ⟨j, ej, hjk⟩ := ek
  obtain ⟨i, _, hij⟩ := ej
  unfold Before at hij hjk hkl hlm
  have jk : c j < c k := by linarith [pos j, pos k]
  have kl : c k < c l := by linarith [pos k, pos l]
  refine ⟨j, k, l, fun e => (ne_of_lt jk) (congrArg c e),
    fun e => (ne_of_lt kl) (congrArg c e),
    fun e => (ne_of_lt (lt_trans jk kl)) (congrArg c e), ?_⟩
  linarith [(bounds i).1, (bounds m).2, endCost i, endCost m]

/-- Any legal packing forces three distinct inscribed axis-parallel squares whose
combined widths are at most the container side minus two. -/
theorem three_widths (s : ℝ) (x y a b : Index → ℝ)
    (container : Contained s x y a b) (disjoint : DisjointInteriors x y a b) :
    ∃ j k l, j ≠ k ∧ k ≠ l ∧ j ≠ l ∧
      width (a j) (b j) + width (a k) (b k) + width (a l) (b l) ≤ s - 2 := by
  let h := fun i => extent (a i) (b i)
  let w := fun i => width (a i) (b i)
  have hpos (i) : 0 < h i := lt_of_lt_of_le zero_lt_one (extent_bounds (container i).1).1
  have wpos (i) : 0 < w i := one_div_pos.mpr (hpos i)
  have cost (i) : 2 ≤ h i + w i := by
    change 2 ≤ h i + 1 / h i
    rw [← sub_le_iff_le_add', le_div_iff₀ (hpos i)]
    nlinarith [sq_nonneg (h i - 1)]
  have sep (i j : Index) (ne : i ≠ j) :
      Before x w i j ∨ Before x w j i ∨ Before y w i j ∨ Before y w j i := by
    by_contra! apart
    obtain ⟨p, p₁, p₂⟩ := common_coordinate (wpos i) (wpos j) apart.1 apart.2.1
    obtain ⟨q, q₁, q₂⟩ := common_coordinate (wpos i) (wpos j) apart.2.2.1 apart.2.2.2
    exact disjoint i j ne p q (inside_inner (container i).1 p₁ q₁)
      (inside_inner (container j).1 p₂ q₂)
  rcases chain_in_one_direction (Before x w) (Before y w) sep with hx | hy
  · exact middle_three s x h w (fun i => ⟨(container i).2.1, (container i).2.2.1⟩)
      wpos cost hx
  · exact middle_three s y h w (fun i => (container i).2.2.2) wpos cost hy

private theorem inscribed_width_min {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) :
    1 / Real.sqrt 2 ≤ width a b := by
  have hpos : 0 < extent a b := lt_of_lt_of_le zero_lt_one (extent_bounds unit).1
  exact one_div_le_one_div_of_le hpos (extent_bounds unit).2

/-- The first inequality bounds the smallest width. The second applies after
discarding any one chosen square, so it also bounds the second-smallest width. -/
theorem two_width_thresholds (s : ℝ) (x y a b : Index → ℝ)
    (container : Contained s x y a b) (disjoint : DisjointInteriors x y a b) :
    (∃ i, width (a i) (b i) ≤ (s - 2) / 3) ∧
    (∀ e : Index, ∃ i, i ≠ e ∧ width (a i) (b i) ≤ (s - 2 - 1 / Real.sqrt 2) / 2) := by
  obtain ⟨j, k, l, jk, kl, jl, sum⟩ := three_widths s x y a b container disjoint
  constructor
  · by_contra! greater
    linarith only [sum, greater j, greater k, greater l]
  · intro e
    by_contra! greater
    by_cases je : j = e
    · have ke : k ≠ e := je ▸ Ne.symm jk
      have le : l ≠ e := je ▸ Ne.symm jl
      linarith only [sum, greater k ke, greater l le, inscribed_width_min (container j).1]
    by_cases ke : k = e
    · have le : l ≠ e := ke ▸ Ne.symm kl
      linarith only [sum, greater j je, greater l le, inscribed_width_min (container k).1]
    · linarith only [sum, greater j je, greater k ke, inscribed_width_min (container l).1]

/-- With a single prescribed rotation, its inscribed width adds to four. -/
theorem side_bound_prescribed_rotation (s : ℝ) (x y a b : Index → ℝ) (e : Index)
    (container : Contained s x y a b) (disjoint : DisjointInteriors x y a b)
    (aligned : ∀ i, i ≠ e → extent (a i) (b i) = 1) :
    4 + width (a e) (b e) ≤ s := by
  obtain ⟨j, k, l, jk, kl, jl, sum⟩ := three_widths s x y a b container disjoint
  have one (i) (ne : i ≠ e) : width (a i) (b i) = 1 := by simp [width, aligned i ne]
  by_cases je : j = e
  · have ke : k ≠ e := je ▸ Ne.symm jk
    have le : l ≠ e := je ▸ Ne.symm jl
    rw [one k ke, one l le, je] at sum
    linarith
  by_cases ke : k = e
  · have le : l ≠ e := ke ▸ Ne.symm kl
    rw [one j je, one l le, ke] at sum
    linarith
  · rw [one j je, one k ke] at sum
    by_cases le : l = e
    · rw [le] at sum
      linarith
    · rw [one l le] at sum
      have small : width (a e) (b e) ≤ 1 := by
        exact (div_le_one (lt_of_lt_of_le zero_lt_one (extent_bounds (container e).1).1)).2
          (extent_bounds (container e).1).1
      linarith

theorem side_bound_one_rotated (s : ℝ) (x y a b : Index → ℝ) (e : Index)
    (container : Contained s x y a b) (disjoint : DisjointInteriors x y a b)
    (aligned : ∀ i, i ≠ e → extent (a i) (b i) = 1) :
    4 + 1 / Real.sqrt 2 ≤ s := by
  linarith only [inscribed_width_min (container e).1,
    side_bound_prescribed_rotation s x y a b e container disjoint aligned]

/-- Explicit special case at the rational side length of the desk task. -/
theorem exact_side_excludes_one_rotated (x y a b : Index → ℝ) (e : Index)
    (container : Contained (467553 / 100000) x y a b)
    (aligned : ∀ i, i ≠ e → extent (a i) (b i) = 1) :
    ¬ DisjointInteriors x y a b := by
  intro disjoint
  have bound := side_bound_one_rotated _ x y a b e container disjoint aligned
  have rt : 0 < Real.sqrt 2 := by positivity
  have below : (467553 / 100000 : ℝ) - 4 < 1 / Real.sqrt 2 := by
    apply (lt_div_iff₀ rt).2
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith

/-- The public task statement is definitionally equivalent to the unrestricted
packing exclusion expressed using this file's two predicates. -/
theorem frozen_statement_iff :
    (¬∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ)
    (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ),
    (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧
      |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧
    ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ),
       |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) →
      ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) ↔
    (¬ ∃ x y a b : Index → ℝ,
      Contained (467553 / 100000) x y a b ∧ DisjointInteriors x y a b) := Iff.rfl

#print axioms three_widths
#print axioms two_width_thresholds
#print axioms side_bound_prescribed_rotation
#print axioms exact_side_excludes_one_rotated
#print axioms frozen_statement_iff

end SquarePackingRoundOne
