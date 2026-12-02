import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DeskCellBridge

open Filter Topology

/-- These coordinates unfold to the upstream closed square and container. -/
def closedSquare (x y a b : ℝ) : Set (ℝ × ℝ) :=
  {z | |(z.1-x)*a+(z.2-y)*b| ≤ 1/2 ∧ |(z.2-y)*a-(z.1-x)*b| ≤ 1/2}

def container (s : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ s ∧ 0 ≤ z.2 ∧ z.2 ≤ s}

def strictPoint (x y a b X Y : ℝ) : Prop :=
  |a*(X-x)+b*(Y-y)| < 1/2 ∧ |-b*(X-x)+a*(Y-y)| < 1/2

private theorem coordinate_width {c d u v : ℝ} (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) :
    |c*u+d*v| ≤ (|c|+|d|)/2 := calc
  _ ≤ |c*u| + |d*v| := abs_add_le _ _
  _ = |c| * |u| + |d| * |v| := by rw [abs_mul, abs_mul]
  _ ≤ |c| * (1/2) + |d| * (1/2) :=
    add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
  _ = _ := by ring

theorem fits_from_walls {s x y a b : ℝ} (unit : a^2+b^2=1)
    (xl : |a|+|b| ≤ 2*x) (xu : |a|+|b| ≤ 2*(s-x))
    (yl : |a|+|b| ≤ 2*y) (yu : |a|+|b| ≤ 2*(s-y)) :
    closedSquare x y a b ⊆ container s := by
  intro z hz
  let u := (z.1-x)*a+(z.2-y)*b
  let v := (z.2-y)*a-(z.1-x)*b
  change |u| ≤ 1/2 ∧ |v| ≤ 1/2 at hz
  have ex : a*u+(-b)*v = z.1-x := by
    dsimp [u, v]
    linear_combination (z.1-x)*unit
  have ey : b*u+a*v = z.2-y := by
    dsimp [u, v]
    linear_combination (z.2-y)*unit
  have hx := coordinate_width (c := a) (d := -b) hz.1 hz.2
  have hy := coordinate_width (c := b) (d := a) hz.1 hz.2
  rw [ex, abs_neg] at hx
  rw [ey] at hy
  rcases abs_le.mp hx with ⟨lx, ux⟩
  rcases abs_le.mp hy with ⟨ly, uy⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Move radially outwards by a small positive factor inside a neighborhood of
an interior point; this makes both inequalities at the original point strict. -/
theorem interior_strict {x y a b : ℝ} {z : ℝ × ℝ} (hz : z ∈ interior (closedSquare x y a b)) :
    strictPoint x y a b z.1 z.2 := by
  let p := fun t : ℝ => (z.1+t*(z.1-x), z.2+t*(z.2-y))
  have cont : Continuous p := by dsimp [p]; fun_prop
  have atZero : p 0 = z := by simp [p]
  have localSet : closedSquare x y a b ∈ 𝓝 (p 0) := by
    rw [atZero]
    exact mem_interior_iff_mem_nhds.mp hz
  have pre : p ⁻¹' closedSquare x y a b ∈ 𝓝 0 := cont.continuousAt localSet
  obtain ⟨ε, hε, ball⟩ := Metric.mem_nhds_iff.mp pre
  have hit : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  have mem := ball hit
  change |((p (ε/2)).1-x)*a+((p (ε/2)).2-y)*b| ≤ 1/2 ∧
    |((p (ε/2)).2-y)*a-((p (ε/2)).1-x)*b| ≤ 1/2 at mem
  have X : ((p (ε/2)).1-x)*a+((p (ε/2)).2-y)*b =
      (1+ε/2)*(a*(z.1-x)+b*(z.2-y)) := by dsimp [p]; ring
  have Y : ((p (ε/2)).2-y)*a-((p (ε/2)).1-x)*b =
      (1+ε/2)*(-b*(z.1-x)+a*(z.2-y)) := by dsimp [p]; ring
  rw [X, Y, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1+ε/2)] at mem
  have strict {v : ℝ} (h : (1+ε/2)*v ≤ 1/2) : v < 1/2 := by
    by_contra! hv
    nlinarith [mul_nonneg (le_of_lt hε) (sub_nonneg.mpr hv)]
  exact ⟨strict mem.1, strict mem.2⟩

/-- Transfer of the frozen input data, with the same centers and directions. -/
theorem to_geometric_input {ι : Type*} (s : ℝ) (x y a b : ι → ℝ)
    (bounds : ∀ i, a i^2+b i^2=1 ∧ |a i|+|b i| ≤ 2*x i ∧ |a i|+|b i| ≤ 2*(s-x i) ∧
      |a i|+|b i| ≤ 2*y i ∧ |a i|+|b i| ≤ 2*(s-y i))
    (separated : ∀ i j, i ≠ j → ∀ X Y, strictPoint (x i) (y i) (a i) (b i) X Y →
      ¬strictPoint (x j) (y j) (a j) (b j) X Y) :
    (∀ i, a i^2+b i^2=1) ∧
    (∀ i, closedSquare (x i) (y i) (a i) (b i) ⊆ container s) ∧
    ∀ i j, i ≠ j → Disjoint (interior (closedSquare (x i) (y i) (a i) (b i)))
      (interior (closedSquare (x j) (y j) (a j) (b j))) := by
  refine ⟨fun i => (bounds i).1, ?_, ?_⟩
  · intro i
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := bounds i
    exact fits_from_walls h₁ h₂ h₃ h₄ h₅
  · intro i j ne
    rw [Set.disjoint_left]
    intro z hi hj
    exact separated i j ne z.1 z.2 (interior_strict hi) (interior_strict hj)

#print axioms to_geometric_input

end DeskCellBridge
