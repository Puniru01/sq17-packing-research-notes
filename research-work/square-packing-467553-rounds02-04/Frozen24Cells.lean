import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
This file contains Oscar Fitzharding's MIT-licensed 24-cell packing reduction
and the local coordinate bridge to the square-packing desk's exact side.
The upstream release is v1.0.0 at 0a7167efa8dcae7fa73855890630fb7e2de550ed.
Source tree: https://github.com/ofitzharding/sq17-lean/tree/0a7167efa8dcae7fa73855890630fb7e2de550ed/Sq17Lean
Each upstream section is labelled by its original module name. The license below
applies to those sections. The port makes one subset argument explicit and marks
two real-valued constructions noncomputable for Lean 4.36.
-/

/-
MIT License

Copyright (c) 2026 Oscar Fitzharding

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

/- Sq17Lean.PropagationInvariant -/
section


/-!
Proof contracts for connected propagation certificates.
These are proved theorems about arbitrary pose domains, not a completed
formalization of the Python checker, trigonometric enclosures, or the n=17 result.
-/
namespace Sq17.Propagation

variable {Owner Pose : Type*}

/-- A hypothetical packing is represented by the current pose domains. -/
def Represents (D : Owner → Set Pose) (p : Owner → Pose) : Prop :=
  ∀ i, p i ∈ D i

/-- Replacing one domain preserves a packing if every removed pose conflicts
with every pose in another owner's current domain. -/
theorem pair_prune [DecidableEq Owner]
    (D : Owner → Set Pose) (p : Owner → Pose)
    (compatible : Pose → Pose → Prop) (i j : Owner) (after : Set Pose)
    (hrep : Represents D p) (hpair : compatible (p i) (p j))
    (hremove : ∀ x ∈ D i, x ∉ after → ∀ y ∈ D j, ¬ compatible x y) :
    Represents (Function.update D i after) p := by
  intro k
  by_cases hk : k = i
  · subst k
    simp only [Function.update_self]
    by_contra hx
    exact hremove (p i) (hrep i) hx (p j) (hrep j) hpair
  · simpa [Function.update_of_ne hk] using hrep k

/-- A point satisfying a necessary wall constraint survives a certified wall cut. -/
theorem wall_prune [DecidableEq Owner]
    (D : Owner → Set Pose) (p : Owner → Pose) (i : Owner)
    (after legal : Set Pose) (hrep : Represents D p) (hlegal : p i ∈ legal)
    (hremove : ∀ x ∈ D i, x ∉ after → x ∉ legal) :
    Represents (Function.update D i after) p := by
  intro k
  by_cases hk : k = i
  · subst k
    simp only [Function.update_self]
    by_contra hx
    exact hremove (p i) (hrep i) hx hlegal
  · simpa [Function.update_of_ne hk] using hrep k

/-- Every represented packing chooses a child of a covering branch. Closed
boundary poses may belong to both children; no strict split is assumed. -/
theorem branch_cover [DecidableEq Owner]
    (D : Owner → Set Pose) (p : Owner → Pose) (i : Owner)
    (left right : Set Pose) (hrep : Represents D p)
    (hcover : D i ⊆ left ∪ right) :
    Represents (Function.update D i left) p ∨
    Represents (Function.update D i right) p := by
  rcases hcover (hrep i) with hl | hr
  · left
    intro k
    by_cases hk : k = i
    · subst k; simpa using hl
    · simpa [Function.update_of_ne hk] using hrep k
  · right
    intro k
    by_cases hk : k = i
    · subst k; simpa using hr
    · simpa [Function.update_of_ne hk] using hrep k

/-- An empty owner is incompatible with representation of a complete packing. -/
theorem empty_owner (D : Owner → Set Pose) (p : Owner → Pose)
    (i : Owner) (hempty : D i = ∅) : ¬ Represents D p := by
  intro h
  have hi := h i
  rw [hempty] at hi
  exact hi

/-- The connected invariant is preserved across any finite sequence. -/
theorem chain_preserves (D : ℕ → Owner → Set Pose) (p : Owner → Pose)
    (hstart : Represents (D 0) p)
    (hstep : ∀ k, Represents (D k) p → Represents (D (k+1)) p) :
    ∀ k, Represents (D k) p := by
  intro k
  induction k with
  | zero => exact hstart
  | succ k ih => exact hstep k ih

/-- A certified incompatible subfamily excludes every larger family containing
it. This is the logical basis for reusing a small pattern across many orbits. -/
theorem subfamily_exclusion {Small Big : Type*}
    (D : Big → Set Pose) (embed : Small → Big) (hinj : Function.Injective embed)
    (compatible : Pose → Pose → Prop)
    (hsmall : ¬ ∃ p : Small → Pose,
      Represents (D ∘ embed) p ∧ ∀ i j, i ≠ j → compatible (p i) (p j)) :
    ¬ ∃ p : Big → Pose,
      Represents D p ∧ ∀ i j, i ≠ j → compatible (p i) (p j) := by
  rintro ⟨p, hrep, hpair⟩
  apply hsmall
  refine ⟨p ∘ embed, ?_, ?_⟩
  · intro i
    exact hrep (embed i)
  · intro i j hij
    exact hpair (embed i) (embed j) (fun h => hij (hinj h))

/-- Checking a strict affine inequality on vertices proves it throughout their
convex hull. This is the continuous step used by removed-piece certificates. -/
theorem strict_linear_on_hull
    (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (V : Set (ℝ × ℝ)) (b : ℝ)
    (hvertices : ∀ v ∈ V, b < f v) :
    ∀ x ∈ convexHull ℝ V, b < f x := by
  have hV : V ⊆ {z : ℝ × ℝ | b < f z} := by
    intro z hz
    exact hvertices z hz
  intro x hx
  exact (convexHull_min hV (convex_halfSpace_gt ⟨f.map_add, f.map_smul⟩ b)) hx

/-- Convex removed pieces covered by a certified strict half-plane contain
no feasible centre on its opposite closed half-plane. -/
theorem removed_piece_disjoint
    (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (V : Set (ℝ × ℝ)) (b : ℝ)
    (hvertices : ∀ v ∈ V, b < f v) :
    Disjoint (convexHull ℝ V) {x | f x ≤ b} := by
  rw [Set.disjoint_left]
  intro x hx hlegal
  exact (not_lt_of_ge hlegal) (strict_linear_on_hull f V b hvertices x hx)

end Sq17.Propagation


end

/- Sq17Lean.PropagationTrig -/
section





/-! Rational Taylor polynomials and rigorous sine/cosine remainder bounds.
These are the mathematical enclosures behind the trace kernel's degree-44
calculation. Reported dyadic bounds are treated as untrusted data and checked
against these polynomials; correctness of the Python generator is not assumed. -/
namespace Sq17.Propagation

def trigCoeff : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n+1 => (-(trigCoeff n).2, (trigCoeff n).1)

def cosTaylor (n : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (n+1), (trigCoeff k).1 * x^k / (k.factorial : ℚ)

def sinTaylor (n : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (n+1), (trigCoeff k).2 * x^k / (k.factorial : ℚ)

theorem trigCoeff_sound (n : ℕ) :
    ((trigCoeff n).1 : ℝ) = iteratedDeriv n Real.cos 0 ∧
    ((trigCoeff n).2 : ℝ) = iteratedDeriv n Real.sin 0 := by
  induction n with
  | zero => simp [trigCoeff]
  | succ n ih =>
    simp only [trigCoeff, Rat.cast_neg, Real.iteratedDeriv_add_one_cos,
      Real.iteratedDeriv_add_one_sin, Pi.neg_apply]
    exact ⟨congrArg Neg.neg ih.2, ih.1⟩

theorem cosTaylor_eq (n : ℕ) (x : ℚ) (hx : (x : ℝ) ≠ 0) :
    (cosTaylor n x : ℝ) =
      taylorWithinEval Real.cos n (Set.uIcc 0 (x : ℝ)) 0 x := by
  rw [taylor_within_apply]
  unfold cosTaylor
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx))
    Real.contDiff_cos.contDiffAt Set.left_mem_uIcc, ← (trigCoeff_sound k).1]
  simp only [sub_zero, smul_eq_mul]
  ring

theorem sinTaylor_eq (n : ℕ) (x : ℚ) (hx : (x : ℝ) ≠ 0) :
    (sinTaylor n x : ℝ) =
      taylorWithinEval Real.sin n (Set.uIcc 0 (x : ℝ)) 0 x := by
  rw [taylor_within_apply]
  unfold sinTaylor
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx))
    Real.contDiff_sin.contDiffAt Set.left_mem_uIcc, ← (trigCoeff_sound k).2]
  simp only [sub_zero, smul_eq_mul]
  ring

theorem taylor_remainder_abs (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ (n+1) f) (hd : ∀ y, |iteratedDeriv (n+1) f y| ≤ 1) :
    |f x - taylorWithinEval f n (Set.uIcc 0 x) 0 x| ≤
      |x|^(n+1) / ((n+1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    simp
  obtain ⟨y, _, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm hx) hf.contDiffOn
  rw [hy, sub_zero, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hd y) (by positivity : 0 ≤ |x|^(n+1)))
    (by positivity)

theorem cosTaylor_error (n : ℕ) (x : ℚ) :
    |Real.cos (x : ℝ) - (cosTaylor n x : ℝ)| ≤
      |(x : ℝ)|^(n+1) / ((n+1).factorial : ℝ) := by
  by_cases hx : (x : ℝ) = 0
  · have hxq : x = 0 := by exact_mod_cast hx
    subst x
    simp [cosTaylor, Finset.sum_range_succ', trigCoeff]
  rw [cosTaylor_eq n x hx]
  exact taylor_remainder_abs Real.cos n x Real.contDiff_cos
    (Real.abs_iteratedDeriv_cos_le_one (n+1))

theorem sinTaylor_error (n : ℕ) (x : ℚ) :
    |Real.sin (x : ℝ) - (sinTaylor n x : ℝ)| ≤
      |(x : ℝ)|^(n+1) / ((n+1).factorial : ℝ) := by
  by_cases hx : (x : ℝ) = 0
  · have hxq : x = 0 := by exact_mod_cast hx
    subst x
    simp [sinTaylor, Finset.sum_range_succ', trigCoeff]
  rw [sinTaylor_eq n x hx]
  exact taylor_remainder_abs Real.sin n x Real.contDiff_sin
    (Real.abs_iteratedDeriv_sin_le_one (n+1))

def trigRemainder (n : ℕ) (x : ℚ) : ℚ := |x|^(n+1) / ((n+1).factorial : ℚ)

/-- A finite rational check around the Taylor polynomial certifies an
enclosure of the transcendental value. Degree 44 matches the trace kernel. -/
def rationalCosEnclosure (n : ℕ) (x lo hi : ℚ) : Bool :=
  decide (lo ≤ cosTaylor n x - trigRemainder n x ∧
    cosTaylor n x + trigRemainder n x ≤ hi)

def rationalSinEnclosure (n : ℕ) (x lo hi : ℚ) : Bool :=
  decide (lo ≤ sinTaylor n x - trigRemainder n x ∧
    sinTaylor n x + trigRemainder n x ≤ hi)

theorem rationalCosEnclosure_sound (n : ℕ) (x lo hi : ℚ)
    (hc : rationalCosEnclosure n x lo hi = true) :
    (lo : ℝ) ≤ Real.cos (x : ℝ) ∧ Real.cos (x : ℝ) ≤ hi := by
  have hq : lo ≤ cosTaylor n x - trigRemainder n x ∧
      cosTaylor n x + trigRemainder n x ≤ hi := by
    simpa only [rationalCosEnclosure, decide_eq_true_eq] using hc
  have hr : (lo : ℝ) ≤ (cosTaylor n x : ℝ) - (trigRemainder n x : ℝ) ∧
      (cosTaylor n x : ℝ) + (trigRemainder n x : ℝ) ≤ hi := by exact_mod_cast hq
  have he := abs_le.mp (cosTaylor_error n x)
  have rem : (trigRemainder n x : ℝ) = |(x : ℝ)|^(n+1) / ((n+1).factorial : ℝ) := by
    simp [trigRemainder]
  rw [rem] at hr
  constructor <;> linarith only [hr.1, hr.2, he.1, he.2]

theorem rationalSinEnclosure_sound (n : ℕ) (x lo hi : ℚ)
    (hc : rationalSinEnclosure n x lo hi = true) :
    (lo : ℝ) ≤ Real.sin (x : ℝ) ∧ Real.sin (x : ℝ) ≤ hi := by
  have hq : lo ≤ sinTaylor n x - trigRemainder n x ∧
      sinTaylor n x + trigRemainder n x ≤ hi := by
    simpa only [rationalSinEnclosure, decide_eq_true_eq] using hc
  have hr : (lo : ℝ) ≤ (sinTaylor n x : ℝ) - (trigRemainder n x : ℝ) ∧
      (sinTaylor n x : ℝ) + (trigRemainder n x : ℝ) ≤ hi := by exact_mod_cast hq
  have he := abs_le.mp (sinTaylor_error n x)
  have rem : (trigRemainder n x : ℝ) = |(x : ℝ)|^(n+1) / ((n+1).factorial : ℝ) := by
    simp [trigRemainder]
  rw [rem] at hr
  constructor <;> linarith only [hr.1, hr.2, he.1, he.2]

end Sq17.Propagation

end

/- Sq17Lean.SquareBase -/
section

/-!
# Unit squares in the plane

Definitions shared by the packing (upper bound) and the area bound (lower bound).
-/

namespace Sq17

/-- The closed unit square with centre `(cx, cy)` whose sides are parallel to `(ux, uy)` and
`(-uy, ux)`: the points whose two coordinates in that frame are at most 1/2 in absolute value.
It is a genuine unit square exactly when `(ux, uy)` is a unit vector. -/
def sq (cx cy ux uy : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1 - cx) * ux + (p.2 - cy) * uy| ≤ 1/2 ∧ |(p.2 - cy) * ux - (p.1 - cx) * uy| ≤ 1/2}

/-- A set is a unit square if it is `sq` of some centre and some unit direction. -/
def IsUnitSquare (S : Set (ℝ × ℝ)) : Prop :=
  ∃ cx cy ux uy : ℝ, ux ^ 2 + uy ^ 2 = 1 ∧ S = sq cx cy ux uy

end Sq17
end

/- Sq17Lean.WallCapacityBounds -/
section


/-! Exact polynomial inequalities used by the hand-proved wall-capacity lemma.
This module does not yet formalize the separating-axis geometry. -/
namespace Sq17.WallCapacity

noncomputable def wallPoly (w d b : ℝ) : ℝ :=
  (1 - (d + 1 / 2) * b + b ^ 2 / 2) ^ 2 - (w - b / 2) ^ 2 * (1 - b ^ 2)

private theorem bernstein_pos (x c0 c1 c2 c3 c4 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4) :
    0 < c0 * (1-x)^4 + 4*c1*x*(1-x)^3 + 6*c2*x^2*(1-x)^2 +
      4*c3*x^3*(1-x) + c4*x^4 := by
  by_cases hx : x = 0
  · subst x
    simpa using hc0
  · have hp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hm : 0 ≤ 1-x := sub_nonneg.mpr hx1
    have h0 : 0 ≤ c0 * (1-x)^4 := by positivity
    have h1 : 0 ≤ 4*c1*x*(1-x)^3 := by positivity
    have h2 : 0 ≤ 6*c2*x^2*(1-x)^2 := by positivity
    have h3 : 0 ≤ 4*c3*x^3*(1-x) := by positivity
    have h4 : 0 < c4*x^4 := by positivity
    linarith

private theorem corner_0 (b : ℝ) (hlo : 0 ≤ b) (hhi : b ≤ (1 / 2)) :
    0 < wallPoly (79 / 100) (79 / 100) b := by
  have ht0 : 0 ≤ 2*b-0 := by linarith
  have ht1 : 2*b-0 ≤ 1 := by linarith
  have h := bernstein_pos (2*b-0) (3759 / 10000) (3043 / 20000) (6599 / 120000) (777 / 40000) (117 / 10000)
    ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  unfold wallPoly
  ring

private theorem corner_1 (b : ℝ) (hlo : (1 / 2) ≤ b) (hhi : b ≤ 1) :
    0 < wallPoly (79 / 100) (79 / 100) b := by
  have ht0 : 0 ≤ 2*b-1 := by linarith
  have ht1 : 2*b-1 ≤ 1 := by linarith
  have h := bernstein_pos (2*b-1) (117 / 10000) (159 / 40000) (2891 / 120000) (383 / 10000) (441 / 10000)
    ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  unfold wallPoly
  ring

theorem corner_poly_pos (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 < wallPoly (79 / 100) (79 / 100) b := by
  by_cases h0 : b ≤ (1 / 2)
  · exact corner_0 b (by linarith) h0
  exact corner_1 b (by linarith) hb1

theorem corner_circle_slack :
    (0 : ℝ) < 1/4 - ((79 / 100)-1/2)^2 - ((79 / 100)-1/2)^2 := by norm_num

private theorem outer_0 (b : ℝ) (hlo : 0 ≤ b) (hhi : b ≤ (1 / 4)) :
    0 < wallPoly (529 / 750) (911 / 1000) b := by
  have ht0 : 0 ≤ 4*b-0 := by linarith
  have ht1 : 4*b-0 ≤ 1 := by linarith
  have h := bernstein_pos (4*b-0) (282659 / 562500) (3331919 / 9000000) (234709969 / 864000000) (28593139 / 144000000) (6941983 / 48000000)
    ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  unfold wallPoly
  ring

private theorem outer_1 (b : ℝ) (hlo : (1 / 4) ≤ b) (hhi : b ≤ (1 / 2)) :
    0 < wallPoly (529 / 750) (911 / 1000) b := by
  have ht0 : 0 ≤ 4*b-1 := by linarith
  have ht1 : 4*b-1 ≤ 1 := by linarith
  have h := bernstein_pos (4*b-1) (6941983 / 48000000) (13058759 / 144000000) (48297409 / 864000000) (4889189 / 144000000) (245807 / 12000000)
    ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  unfold wallPoly
  ring

private theorem outer_2 (b : ℝ) (hlo : (1 / 2) ≤ b) (hhi : b ≤ (3 / 4)) :
    0 < wallPoly (529 / 750) (911 / 1000) b := by
  have ht0 : 0 ≤ 4*b-2 := by linarith
  have ht1 : 4*b-2 ≤ 1 := by linarith
  have h := bernstein_pos (4*b-2) (245807 / 12000000) (1010179 / 144000000) (1749289 / 864000000) (82927 / 72000000) (286409 / 144000000)
    ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  unfold wallPoly
  ring

private theorem outer_3 (b : ℝ) (hlo : (3 / 4) ≤ b) (hhi : b ≤ 1) :
    0 < wallPoly (529 / 750) (911 / 1000) b := by
  have ht0 : 0 ≤ 4*b-3 := by linarith
  have ht1 : 4*b-3 ≤ 1 := by linarith
  have h := bernstein_pos (4*b-3) (286409 / 144000000) (101741 / 36000000) (4642609 / 864000000) (520067 / 72000000) (7921 / 1000000)
    ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  unfold wallPoly
  ring

theorem outer_poly_pos (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 < wallPoly (529 / 750) (911 / 1000) b := by
  by_cases h0 : b ≤ (1 / 4)
  · exact outer_0 b (by linarith) h0
  by_cases h1 : b ≤ (1 / 2)
  · exact outer_1 b (by linarith) h1
  by_cases h2 : b ≤ (3 / 4)
  · exact outer_2 b (by linarith) h2
  exact outer_3 b (by linarith) hb1

theorem outer_circle_slack :
    (0 : ℝ) < 1/4 - ((529 / 750)-1/2)^2 - ((911 / 1000)-1/2)^2 := by norm_num

private theorem middle_0 (b : ℝ) (hlo : 0 ≤ b) (hhi : b ≤ (1 / 4)) :
    0 < wallPoly (257 / 375) (93 / 100) b := by
  have ht0 : 0 ≤ 4*b-0 := by linarith
  have ht1 : 4*b-0 ≤ 1 := by linarith
  have h := bernstein_pos (4*b-0) (74576 / 140625) (1774807 / 4500000) (12635609 / 43200000) (31150567 / 144000000) (766027 / 4800000)
    ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  unfold wallPoly
  ring

private theorem middle_1 (b : ℝ) (hlo : (1 / 4) ≤ b) (hhi : b ≤ (1 / 2)) :
    0 < wallPoly (257 / 375) (93 / 100) b := by
  have ht0 : 0 ≤ 4*b-1 := by linarith
  have ht1 : 4*b-1 ≤ 1 := by linarith
  have h := bernstein_pos (4*b-1) (766027 / 4800000) (14811053 / 144000000) (14159503 / 216000000) (372377 / 9000000) (77891 / 3000000)
    ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  unfold wallPoly
  ring

private theorem middle_2 (b : ℝ) (hlo : (1 / 2) ≤ b) (hhi : b ≤ (3 / 4)) :
    0 < wallPoly (257 / 375) (93 / 100) b := by
  have ht0 : 0 ≤ 4*b-2 := by linarith
  have ht1 : 4*b-2 ≤ 1 := by linarith
  have h := bernstein_pos (4*b-2) (77891 / 3000000) (94969 / 9000000) (843919 / 216000000) (240719 / 144000000) (103849 / 72000000)
    ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  unfold wallPoly
  ring

private theorem middle_3 (b : ℝ) (hlo : (3 / 4) ≤ b) (hhi : b ≤ 1) :
    0 < wallPoly (257 / 375) (93 / 100) b := by
  have ht0 : 0 ≤ 4*b-3 := by linarith
  have ht1 : 4*b-3 ≤ 1 := by linarith
  have h := bernstein_pos (4*b-3) (103849 / 72000000) (174677 / 144000000) (645793 / 216000000) (78641 / 18000000) (49 / 10000)
    ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  unfold wallPoly
  ring

theorem middle_poly_pos (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 < wallPoly (257 / 375) (93 / 100) b := by
  by_cases h0 : b ≤ (1 / 4)
  · exact middle_0 b (by linarith) h0
  by_cases h1 : b ≤ (1 / 2)
  · exact middle_1 b (by linarith) h1
  by_cases h2 : b ≤ (3 / 4)
  · exact middle_2 b (by linarith) h2
  exact middle_3 b (by linarith) hb1

theorem middle_circle_slack :
    (0 : ℝ) < 1/4 - ((257 / 375)-1/2)^2 - ((93 / 100)-1/2)^2 := by norm_num

theorem nearest_endpoint (a b x : ℝ) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ e : ℝ, (e = a ∨ e = b) ∧ 4 * (x-e)^2 ≤ (b-a)^2 := by
  by_cases h : 2*x ≤ a+b
  · refine ⟨a, Or.inl rfl, ?_⟩
    have hm : 0 ≤ (b-a-2*(x-a)) * (b-a+2*(x-a)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · refine ⟨b, Or.inr rfl, ?_⟩
    have hm : 0 ≤ (b-a-2*(b-x)) * (b-a+2*(b-x)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- The quantitative core of the four-corner obstruction, with arbitrary rectangle. -/
theorem rectangle_corner (a b c d x y : ℝ)
    (hx0 : a ≤ x) (hx1 : x ≤ b) (hy0 : c ≤ y) (hy1 : y ≤ d)
    (hdiag : (b-a)^2 + (d-c)^2 < 1) :
    ∃ u v : ℝ, (u = a ∨ u = b) ∧ (v = c ∨ v = d) ∧
      (x-u)^2 + (y-v)^2 < 1/4 := by
  obtain ⟨u, hu, hux⟩ := nearest_endpoint a b x hx0 hx1
  obtain ⟨v, hv, hvy⟩ := nearest_endpoint c d y hy0 hy1
  exact ⟨u, v, hu, hv, by nlinarith⟩

end Sq17.WallCapacity

end

/- Sq17Lean.WallMixedSupport -/
section





/-! Algebraic mixed support bound on unit directions in the first quadrant.
The two linear sectors have only the wall-aligned and normal-aligned endpoints. -/
namespace Sq17.WallCapacity

private theorem unit_cone_sum (a b l m : ℝ) (hu : a^2+b^2 = 1)
    (ha : a ≤ 1) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hv : (l+m*a)^2+(m*b)^2 = 1) : 1 ≤ l+m := by
  have he : (l+m)^2-((l+m*a)^2+(m*b)^2) = 2*l*m*(1-a) := by
    calc
      _ = 2*l*m*(1-a)+m^2*(1-(a^2+b^2)) := by ring
      _ = _ := by rw [hu]; ring
  have hn : 0 ≤ 2*l*m*(1-a) := by positivity
  nlinarith

private theorem weighted_min (x y l m : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hs : 1 ≤ l+m) : min x y ≤ l*x+m*y := by
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left x y) hl
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right x y) hm
  have h₃ := mul_le_mul_of_nonneg_left hs (le_min hx hy)
  nlinarith

theorem mixed_support_first_quadrant (a b c s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hu : a^2+b^2 = 1) (hv : c^2+s^2 = 1) :
    min (a+2*b) (1+a*b+b^2) ≤
      |a*c+b*s|+|b*c-a*s|+b*(|c|+|s|) := by
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
  have hcs : 0 ≤ a*c+b*s := add_nonneg (mul_nonneg ha hc) (mul_nonneg hb hs)
  rw [abs_of_nonneg hcs,abs_of_nonneg hc,abs_of_nonneg hs]
  have hx : 0 ≤ a+2*b := by positivity
  have hy : 0 ≤ 1+a*b+b^2 := by positivity
  by_cases hsector : a*s ≤ b*c
  · rw [abs_of_nonneg (sub_nonneg.mpr hsector)]
    by_cases hb0 : b = 0
    · subst b
      have haeq : a = 1 := by nlinarith
      have hseq : s = 0 := by nlinarith
      have hceq : c = 1 := by nlinarith
      simp [haeq,hseq,hceq]
    · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      let l := (b*c-a*s)/b
      let m := s/b
      have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr hsector) hb
      have hm : 0 ≤ m := div_nonneg hs hb
      have hc' : l+m*a = c := by dsimp [l,m]; field_simp; ring
      have hs' : m*b = s := by dsimp [m]; field_simp
      have hsum := unit_cone_sum a b l m hu ha1 hl hm (by rw [hc',hs']; exact hv)
      have hmin := weighted_min (a+2*b) (1+a*b+b^2) l m hx hy hl hm hsum
      have he : a*c+b*s+(b*c-a*s)+b*(c+s) = l*(a+2*b)+m*(1+a*b+b^2) := by
        calc
          _ = l*(a+2*b)+m*((a^2+b^2)+a*b+b^2) := by rw [←hc',←hs']; ring
          _ = _ := by rw [hu]
      rw [he]
      exact hmin
  · have hsector' : b*c ≤ a*s := le_of_not_ge hsector
    rw [abs_of_nonpos (sub_nonpos.mpr hsector')]
    have ha0 : a ≠ 0 := by intro he; subst a; nlinarith
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    let l := (a*s-b*c)/a
    let m := c/a
    have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr hsector') ha
    have hm : 0 ≤ m := div_nonneg hc ha
    have hs' : l+m*b = s := by dsimp [l,m]; field_simp; ring
    have hc' : m*a = c := by dsimp [m]; field_simp
    have hsum := unit_cone_sum b a l m (by linarith) hb1 hl hm
      (by rw [hs',hc']; linarith)
    have hmin := weighted_min (a+2*b) (1+a*b+b^2) l m hx hy hl hm hsum
    have he : a*c+b*s+ -(b*c-a*s)+b*(c+s) = l*(a+2*b)+m*(1+a*b+b^2) := by
      calc
        _ = l*(a+2*b)+m*((a^2+b^2)+a*b+b^2) := by rw [←hc',←hs']; ring
        _ = _ := by rw [hu]
    rw [he]
    exact hmin

def mixedSupportExpr (a b c s : ℝ) : ℝ :=
  |a*c+b*s|+|b*c-a*s|+b*(|c|+|s|)

theorem mixedSupportExpr_quarter_turn (a b c s : ℝ) :
    mixedSupportExpr a b (-s) c = mixedSupportExpr a b c s := by
  have h₁ : a*(-s)+b*c = b*c-a*s := by ring
  have h₂ : b*(-s)-a*c = -(a*c+b*s) := by ring
  simp only [mixedSupportExpr,h₁,h₂,abs_neg]
  ring

theorem mixedSupportExpr_neg (a b c s : ℝ) :
    mixedSupportExpr a b (-c) (-s) = mixedSupportExpr a b c s := by
  have h₁ : a*(-c)+b*(-s) = -(a*c+b*s) := by ring
  have h₂ : b*(-c)-a*(-s) = -(b*c-a*s) := by ring
  simp only [mixedSupportExpr,h₁,h₂,abs_neg]

theorem mixed_support_unit (a b c s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a^2+b^2 = 1) (hv : c^2+s^2 = 1) :
    min (a+2*b) (1+a*b+b^2) ≤
      |a*c+b*s|+|b*c-a*s|+b*(|c|+|s|) := by
  change min (a+2*b) (1+a*b+b^2) ≤ mixedSupportExpr a b c s
  by_cases hc : 0 ≤ c
  · by_cases hs : 0 ≤ s
    · exact mixed_support_first_quadrant a b c s ha hb hc hs hu hv
    · have h := mixed_support_first_quadrant a b (-s) c ha hb (by linarith) hc
        hu (by nlinarith)
      change _ ≤ mixedSupportExpr a b (-s) c at h
      rwa [mixedSupportExpr_quarter_turn] at h
  · by_cases hs : 0 ≤ s
    · have h := mixed_support_first_quadrant a b s (-c) ha hb hs (by linarith)
        hu (by nlinarith)
      change _ ≤ mixedSupportExpr a b s (-c) at h
      have he := mixedSupportExpr_quarter_turn a b s (-c)
      simp only [neg_neg] at he
      rwa [←he] at h
    · have h := mixed_support_first_quadrant a b (-c) (-s) ha hb (by linarith)
        (by linarith) hu (by nlinarith)
      change _ ≤ mixedSupportExpr a b (-c) (-s) at h
      rwa [mixedSupportExpr_neg] at h

/-- Only the vertical component of the separating normal needs a sign choice;
horizontal reflection is absorbed algebraically. -/
theorem mixed_support_normal (a b c s : ℝ) (hb : 0 ≤ b)
    (hu : a^2+b^2 = 1) (hv : c^2+s^2 = 1) :
    min (|a|+2*b) (1+|a| * b+b^2) ≤
      |a*c+b*s|+|b*c-a*s|+b*(|c|+|s|) := by
  by_cases ha : 0 ≤ a
  · simpa only [abs_of_nonneg ha] using mixed_support_unit a b c s ha hb hu hv
  · have h := mixed_support_unit (-a) b (-c) s (by linarith) hb (by nlinarith) (by nlinarith)
    have h₁ : (-a)*(-c)+b*s = a*c+b*s := by ring
    have h₂ : b*(-c)-(-a)*s = -(b*c-a*s) := by ring
    simpa only [abs_of_neg (lt_of_not_ge ha),h₁,h₂,abs_neg] using h

end Sq17.WallCapacity


end

/- Sq17Lean.CellCoverGeometry -/
section






/-! Closed pointwise coverage lemmas for exact vertical-slab certificates. -/
namespace Sq17.CellCover

/-- Every value between the endpoints of a finite chain lies between some
adjacent pair. No strictness or monotonicity is required at chain junctions. -/
theorem interval_chain_cover (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) (y : ℝ)
    (hlo : f 0 ≤ y) (hhi : y ≤ f n) :
    ∃ k : ℕ, k < n ∧ f k ≤ y ∧ y ≤ f (k+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨0,by omega,hlo,hhi⟩
    by_cases hy : y ≤ f n
    · obtain ⟨k,hk,ha,hb⟩ := ih (by omega) hy
      exact ⟨k,by omega,ha,hb⟩
    · exact ⟨n,by omega,(lt_of_not_ge hy).le,hhi⟩

def blend (a b t : ℝ) : ℝ := (1-t)*a+t*b

/-- A closed vertical interval belongs to any convex set containing its ends. -/
theorem vertical_mem {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    (x lo hi y : ℝ) (hl : (x,lo) ∈ C) (hh : (x,hi) ∈ C)
    (hy0 : lo ≤ y) (hy1 : y ≤ hi) : (x,y) ∈ C := by
  by_cases he : lo = hi
  · have : y = lo := by linarith
    simpa [this] using hl
  have hd : 0 < hi-lo := sub_pos.mpr (lt_of_le_of_ne (hy0.trans hy1) he)
  let t := (y-lo)/(hi-lo)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have h := hC hl hh (sub_nonneg.mpr ht1) ht0 (by ring : (1-t)+t=1)
  have hid : (1-t) • (x,lo) + t • (x,hi) = (x,y) := by
    apply Prod.ext
    · dsimp
      ring
    · dsimp [t]
      field_simp
      nlinarith
  rw [hid] at h
  exact h

/-- The four closed corners of a trapezoid suffice to cover every point
between its linearly interpolated lower and upper edges. -/
theorem trapezoid_mem {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    (left right loL loR hiL hiR x y : ℝ)
    (hwidth : left < right) (hx0 : left ≤ x) (hx1 : x ≤ right)
    (hll : (left,loL) ∈ C) (hlr : (right,loR) ∈ C)
    (hhl : (left,hiL) ∈ C) (hhr : (right,hiR) ∈ C)
    (hy0 : blend loL loR ((x-left)/(right-left)) ≤ y)
    (hy1 : y ≤ blend hiL hiR ((x-left)/(right-left))) : (x,y) ∈ C := by
  let t := (x-left)/(right-left)
  have hd : 0 < right-left := sub_pos.mpr hwidth
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx0) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have point (a b : ℝ) : (1-t) • (left,a) + t • (right,b) =
      (x,blend a b t) := by
    apply Prod.ext
    · dsimp [t]
      field_simp
      nlinarith
    · rfl
  have hl := hC hll hlr (sub_nonneg.mpr ht1) ht0 (by ring : (1-t)+t=1)
  have hh := hC hhl hhr (sub_nonneg.mpr ht1) ht0 (by ring : (1-t)+t=1)
  rw [point] at hl hh
  exact vertical_mem hC x _ _ y hl hh hy0 hy1

end Sq17.CellCover

end

/- Sq17Lean.InteriorCellCapacity -/
section









/-!
# Capacity one for the eight interior cells

The geometric lemmas use the actual `Sq17.sq` interiors. Exact rational vertex
certificates below apply to the closed convex hulls, including their boundaries.
This file does not prove coverage of the container, wall-cell capacity, or the
finite orbit census.
-/
namespace Sq17.InteriorCells

def distSq (p q : ℝ × ℝ) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2

theorem distSq_comm (p q : ℝ × ℝ) : distSq p q = distSq q p := by
  unfold distSq
  ring

/-- A squared Euclidean ball is convex, proved algebraically so there is no
norm convention on the product space hidden in the diameter statement. -/
theorem convex_distSq_le (q : ℝ × ℝ) (r : ℝ) :
    Convex ℝ {p | distSq p q ≤ r} := by
  intro x hx y hy a b ha hb hab
  change distSq x q ≤ r at hx
  change distSq y q ≤ r at hy
  change distSq (a • x + b • y) q ≤ r
  have hvar : 0 ≤ a*b*((x.1-y.1)^2+(x.2-y.2)^2) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have he : distSq (a • x + b • y) q =
      a * distSq x q + b * distSq y q -
        a*b*((x.1-y.1)^2+(x.2-y.2)^2) := by
    have hb' : b = 1-a := by linarith
    subst b
    dsimp [distSq]
    ring
  rw [he]
  have h := add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)
  have hr : a*r+b*r = r := by rw [← add_mul, hab, one_mul]
  linarith only [h, hvar, hr]

/-- A vertex-pair bound controls every pair of points in the closed hull. -/
theorem hull_distSq_le (V : Set (ℝ × ℝ)) (r : ℝ)
    (hV : ∀ p ∈ V, ∀ q ∈ V, distSq p q ≤ r)
    {x y : ℝ × ℝ} (hx : x ∈ convexHull ℝ V) (hy : y ∈ convexHull ℝ V) :
    distSq x y ≤ r := by
  have hver (q : ℝ × ℝ) (hq : q ∈ V) :
      ∀ p ∈ convexHull ℝ V, distSq p q ≤ r :=
    convexHull_min (fun p hp => hV p hp q hq) (convex_distSq_le q r)
  have h : convexHull ℝ V ⊆ {p | distSq p x ≤ r} :=
    convexHull_min (fun p hp => by
      change distSq p x ≤ r
      rw [distSq_comm]
      exact hver p hp x hx)
      (convex_distSq_le x r)
  rw [distSq_comm]
  exact h hy

private theorem abs_lt_half_of_sq_lt {a : ℝ} (ha : a^2 < 1/4) : |a| < 1/2 := by
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (a-1/2), sq_nonneg (a+1/2)]

/-- The open radius-one-half disk lies inside the square interior, for every
unit side direction. Contact remains legal: all inequalities here are strict. -/
theorem disk_subset_square_interior (cx cy u v : ℝ) (hu : u^2+v^2=1)
    {z : ℝ × ℝ} (hz : distSq z (cx,cy) < 1/4) :
    z ∈ interior (Sq17.sq cx cy u v) := by
  let O : Set (ℝ × ℝ) := {p | |(p.1-cx)*u+(p.2-cy)*v| < 1/2 ∧
    |(p.2-cy)*u-(p.1-cx)*v| < 1/2}
  have hopen : IsOpen O := by
    change IsOpen ({p : ℝ × ℝ | |(p.1-cx)*u+(p.2-cy)*v| < 1/2} ∩
      {p : ℝ × ℝ | |(p.2-cy)*u-(p.1-cx)*v| < 1/2})
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop))
  have hsub : O ⊆ Sq17.sq cx cy u v := fun _ h => ⟨h.1.le,h.2.le⟩
  apply (hopen.subset_interior_iff.mpr hsub)
  have hid : ((z.1-cx)*u+(z.2-cy)*v)^2 + ((z.2-cy)*u-(z.1-cx)*v)^2 =
      distSq z (cx,cy) := by
    calc
      _ = ((z.1-cx)^2+(z.2-cy)^2)*(u^2+v^2) := by ring
      _ = _ := by rw [hu]; simp [distSq]
  exact ⟨abs_lt_half_of_sq_lt (by nlinarith [sq_nonneg ((z.2-cy)*u-(z.1-cx)*v)]),
    abs_lt_half_of_sq_lt (by nlinarith [sq_nonneg ((z.1-cx)*u+(z.2-cy)*v)])⟩

/-- Centres strictly less than one unit apart force overlap of the actual
square interiors: their midpoint lies in both inscribed open disks. -/
theorem not_disjoint_of_distSq_lt_one (p q : ℝ × ℝ) (u v a b : ℝ)
    (hu : u^2+v^2=1) (ha : a^2+b^2=1) (hd : distSq p q < 1) :
    ¬ Disjoint (interior (Sq17.sq p.1 p.2 u v))
      (interior (Sq17.sq q.1 q.2 a b)) := by
  let m : ℝ × ℝ := ((p.1+q.1)/2,(p.2+q.2)/2)
  have hp : distSq m p = distSq p q / 4 := by dsimp [m,distSq]; ring
  have hq : distSq m q = distSq p q / 4 := by dsimp [m,distSq]; ring
  have hm1 := disk_subset_square_interior p.1 p.2 u v hu (z := m)
    (by simpa only [Prod.eta, hp] using (show distSq p q / 4 < 1/4 by linarith))
  have hm2 := disk_subset_square_interior q.1 q.2 a b ha (z := m)
    (by simpa only [Prod.eta, hq] using (show distSq p q / 4 < 1/4 by linarith))
  exact fun h => Set.disjoint_left.mp h hm1 hm2


/-- Exact vertex columns of `states/cells.txt`, in their original order. -/
def vertices : Fin 8 → List (ℚ × ℚ) := ![
  -- interior-SW
  [(1411/1000, 1411/1000), (91867/46000, 1411/1000), (39044849/19226000, 3707059/1922600), (1048947/519200, 1048947/519200), (3707059/1922600, 39044849/19226000), (1411/1000, 91867/46000)],
  -- interior-NW
  [(1411/1000, 123229/46000), (3707059/1922600, 50855927/19226000), (1048947/519200, 6894161/2596000), (39044849/19226000, 26415093/9613000), (91867/46000, 653/200), (1411/1000, 653/200)],
  -- interior-W
  [(143/100, 999/500), (1048947/519200, 1048947/519200), (1169/500, 1169/500), (1048947/519200, 6894161/2596000), (143/100, 1339/500)],
  -- interior-S
  [(999/500, 143/100), (1339/500, 143/100), (6894161/2596000, 1048947/519200), (1169/500, 1169/500), (1048947/519200, 1048947/519200)],
  -- interior-N
  [(999/500, 1623/500), (1048947/519200, 6894161/2596000), (1169/500, 1169/500), (6894161/2596000, 6894161/2596000), (1339/500, 1623/500)],
  -- interior-E
  [(1169/500, 1169/500), (6894161/2596000, 1048947/519200), (1623/500, 999/500), (1623/500, 1339/500), (6894161/2596000, 6894161/2596000)],
  -- interior-SE
  [(50855927/19226000, 3707059/1922600), (123229/46000, 1411/1000), (653/200, 1411/1000), (653/200, 91867/46000), (26415093/9613000, 39044849/19226000), (6894161/2596000, 1048947/519200)],
  -- interior-NE
  [(50855927/19226000, 26415093/9613000), (6894161/2596000, 6894161/2596000), (26415093/9613000, 50855927/19226000), (653/200, 123229/46000), (653/200, 653/200), (123229/46000, 653/200)]]

def vertexDiameterCheck (vs : List (ℚ × ℚ)) : Bool :=
  vs.all (fun p => vs.all (fun q =>
    decide ((p.1-q.1)^2+(p.2-q.2)^2 ≤ (29377/31250 : ℚ))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- All finite rational checks are proved by kernel reduction, not native_decide. -/
theorem all_vertex_diameter_checks : ∀ i : Fin 8, vertexDiameterCheck (vertices i) = true := by
  decide +kernel

noncomputable def realVertex (p : ℚ × ℚ) : ℝ × ℝ := (p.1,p.2)

/-- The closed hull of one of the eight exact interior vertex lists. -/
noncomputable def cell (i : Fin 8) : Set (ℝ × ℝ) :=
  convexHull ℝ (realVertex '' {p | p ∈ vertices i})

theorem interior_cells_diameter_bound (i : Fin 8) {p q : ℝ × ℝ}
    (hp : p ∈ cell i) (hq : q ∈ cell i) : distSq p q ≤ 29377/31250 := by
  apply hull_distSq_le _ _ ?_ hp hq
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  have hc := all_vertex_diameter_checks i
  simp only [vertexDiameterCheck, List.all_eq_true, decide_eq_true_eq] at hc
  have h := hc a ha b hb
  dsimp [distSq,realVertex]
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  norm_num only [Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] at hr
  exact hr

/-- Two disjoint unit-square interiors cannot have their centres in the same
one of these eight closed hulls. No angle normalization is assumed. -/
theorem interior_cell_capacity_one (i : Fin 8) (p q : ℝ × ℝ) (u v a b : ℝ)
    (hu : u^2+v^2=1) (ha : a^2+b^2=1)
    (hp : p ∈ cell i) (hq : q ∈ cell i) :
    ¬ Disjoint (interior (Sq17.sq p.1 p.2 u v))
      (interior (Sq17.sq q.1 q.2 a b)) := by
  apply not_disjoint_of_distSq_lt_one p q u v a b hu ha
  exact lt_of_le_of_lt (interior_cells_diameter_bound i hp hq) (by norm_num)

/-- Translating the cover by any common vector preserves its capacity bound.
This covers the centred target shift used by the propagation inputs. -/
theorem translated_interior_cell_capacity_one (i : Fin 8) (t p q : ℝ × ℝ)
    (u v a b : ℝ) (hu : u^2+v^2=1) (ha : a^2+b^2=1)
    (hp : p+t ∈ cell i) (hq : q+t ∈ cell i) :
    ¬ Disjoint (interior (Sq17.sq p.1 p.2 u v))
      (interior (Sq17.sq q.1 q.2 a b)) := by
  have h := interior_cells_diameter_bound i hp hq
  have he : distSq (p+t) (q+t) = distSq p q := by dsimp [distSq]; ring
  rw [he] at h
  apply not_disjoint_of_distSq_lt_one p q u v a b hu ha
  exact lt_of_le_of_lt h (by norm_num)

end Sq17.InteriorCells



end

/- Sq17Lean.PropagationGeometry -/
section







/-!
Geometric core containment for the connected propagation checker, stated using
the project's actual `Sq17.sq` definition. The checker must still certify the
support bound throughout each angle interval. This module proves the geometric
implication of that bound; it does not assume core containment as an axiom.
-/
namespace Sq17.Propagation

noncomputable def corePoint (cx cy c s h a b : ℝ) : ℝ × ℝ :=
  (cx + h / 2 * (a * c - b * s), cy + h / 2 * (a * s + b * c))

def core (cx cy c s h : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ p = corePoint cx cy c s h a b}

theorem abs_linear_box (a b D X : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * D + b * X| ≤ |D| + |X| := by
  calc
    |a * D + b * X| ≤ |a * D| + |b * X| := abs_add_le _ _
    _ = |a| * |D| + |b| * |X| := by rw [abs_mul, abs_mul]
    _ ≤ |D| + |X| := by
      simpa only [one_mul] using add_le_add
        (mul_le_mul_of_nonneg_right ha (abs_nonneg D))
        (mul_le_mul_of_nonneg_right hb (abs_nonneg X))

/-- The support inequality checked for a row implies containment of every
point of its core in the corresponding real unit-square predicate. The core
direction need not be exactly normalized, matching the dyadic trace format. -/
theorem corePoint_mem_sq (cx cy c s h a b u v : ℝ)
    (hh : 0 ≤ h) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hsupport : h * (|c*u+s*v| + |c*v-s*u|) ≤ 1) :
    corePoint cx cy c s h a b ∈ Sq17.sq cx cy u v := by
  have hfirst := abs_linear_box a b (c*u+s*v) (c*v-s*u) ha hb
  have hsecond := abs_linear_box b (-a) (c*u+s*v) (c*v-s*u) hb (by simpa using ha)
  have hscale : 0 ≤ h/2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hfirst hscale
  have h2 := mul_le_mul_of_nonneg_left hsecond hscale
  change |((corePoint cx cy c s h a b).1-cx)*u +
      ((corePoint cx cy c s h a b).2-cy)*v| ≤ 1/2 ∧
    |((corePoint cx cy c s h a b).2-cy)*u -
      ((corePoint cx cy c s h a b).1-cx)*v| ≤ 1/2
  have hx : ((corePoint cx cy c s h a b).1-cx)*u +
      ((corePoint cx cy c s h a b).2-cy)*v =
      h/2*(a*(c*u+s*v)+b*(c*v-s*u)) := by dsimp [corePoint]; ring
  have hy : ((corePoint cx cy c s h a b).2-cy)*u -
      ((corePoint cx cy c s h a b).1-cx)*v =
      h/2*(b*(c*u+s*v)+(-a)*(c*v-s*u)) := by dsimp [corePoint]; ring
  rw [hx, hy, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h/2)]
  have hbudget : h/2*(|c*u+s*v| + |c*v-s*u|) ≤ 1/2 := by
    nlinarith only [hsupport]
  exact ⟨h1.trans hbudget, h2.trans hbudget⟩

theorem core_subset_sq (cx cy c s h u v : ℝ) (hh : 0 ≤ h)
    (hsupport : h * (|c*u+s*v| + |c*v-s*u|) ≤ 1) :
    core cx cy c s h ⊆ Sq17.sq cx cy u v := by
  rintro p ⟨a, b, ha, hb, rfl⟩
  exact corePoint_mem_sq cx cy c s h a b u v hh ha hb hsupport

/-- Closed core containment suffices for transferring a strict interior
collision. It does not incorrectly exclude legal boundary contact. -/
theorem core_interior_subset (cx cy c s h u v : ℝ) (hh : 0 ≤ h)
    (hsupport : h * (|c*u+s*v| + |c*v-s*u|) ≤ 1) :
    interior (core cx cy c s h) ⊆ interior (Sq17.sq cx cy u v) :=
  interior_mono (core_subset_sq cx cy c s h u v hh hsupport)

/-- One support certificate valid for every angle in a closed row contains
the same core throughout that row, including its endpoints. -/
theorem row_core_contained (cx cy c s h lo hi : ℝ) (hh : 0 ≤ h)
    (hrow : ∀ θ ∈ Set.Icc lo hi,
      h * (|c*Real.cos θ+s*Real.sin θ| + |c*Real.sin θ-s*Real.cos θ|) ≤ 1) :
    ∀ θ ∈ Set.Icc lo hi, core cx cy c s h ⊆
      Sq17.sq cx cy (Real.cos θ) (Real.sin θ) := by
  intro θ hθ
  exact core_subset_sq cx cy c s h (Real.cos θ) (Real.sin θ) hh (hrow θ hθ)

/-- Strict core inequalities, with no normalization assumption on `(c,s)`. -/
def coreOpen (cx cy c s h : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1-cx)*c+(p.2-cy)*s| < h*(c^2+s^2)/2 ∧
       |(p.2-cy)*c-(p.1-cx)*s| < h*(c^2+s^2)/2}

theorem coreOpen_isOpen (cx cy c s h : ℝ) : IsOpen (coreOpen cx cy c s h) := by
  change IsOpen ({p : ℝ × ℝ | |(p.1-cx)*c+(p.2-cy)*s| < h*(c^2+s^2)/2} ∩
    {p : ℝ × ℝ | |(p.2-cy)*c-(p.1-cx)*s| < h*(c^2+s^2)/2})
  apply IsOpen.inter <;> exact isOpen_lt (by fun_prop) (by fun_prop)

theorem coreOpen_subset_core (cx cy c s h : ℝ) (hh : 0 < h)
    (hn : 0 < c^2+s^2) : coreOpen cx cy c s h ⊆ core cx cy c s h := by
  rintro ⟨x,y⟩ ⟨hp, hq⟩
  have hd : 0 < h*(c^2+s^2) := mul_pos hh hn
  refine ⟨2*((x-cx)*c+(y-cy)*s)/(h*(c^2+s^2)),
    2*((y-cy)*c-(x-cx)*s)/(h*(c^2+s^2)), ?_, ?_, ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos hd]
    norm_num
    apply (div_le_iff₀ hd).mpr
    change |(x-cx)*c+(y-cy)*s| < h*(c^2+s^2)/2 at hp
    linarith
  · rw [abs_div, abs_mul, abs_of_pos hd]
    norm_num
    apply (div_le_iff₀ hd).mpr
    change |(y-cy)*c-(x-cx)*s| < h*(c^2+s^2)/2 at hq
    linarith
  · apply Prod.ext <;> dsimp [corePoint]
    all_goals field_simp [ne_of_gt hh, ne_of_gt hn]
    all_goals ring

theorem coreOpen_subset_interior (cx cy c s h : ℝ) (hh : 0 < h)
    (hn : 0 < c^2+s^2) : coreOpen cx cy c s h ⊆ interior (core cx cy c s h) :=
  (coreOpen_isOpen cx cy c s h).subset_interior_iff.mpr
    (coreOpen_subset_core cx cy c s h hh hn)

/-- A strict rationally checkable core witness lies inside the true square,
provided the row support bound holds for that square's direction. -/
theorem coreOpen_subset_square_interior (cx cy c s h u v : ℝ)
    (hh : 0 < h) (hn : 0 < c^2+s^2)
    (hsupport : h * (|c*u+s*v| + |c*v-s*u|) ≤ 1) :
    coreOpen cx cy c s h ⊆ interior (Sq17.sq cx cy u v) :=
  (coreOpen_subset_interior cx cy c s h hh hn).trans
    (core_interior_subset cx cy c s h u v hh.le hsupport)

end Sq17.Propagation

end

/- Sq17Lean.PropagationRational -/
section



/-! An executable rational half-plane test with a theorem over real geometry.
This is one kernel component, not yet the complete trace checker. -/
namespace Sq17.Propagation

def rationalHalfPlane (V : List (ℚ × ℚ)) (a b threshold : ℚ) : Bool :=
  V.all fun p => decide (threshold < a * p.1 + b * p.2)

def realPoint (p : ℚ × ℚ) : ℝ × ℝ := (p.1, p.2)

def dotMap (a b : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun p := a * p.1 + b * p.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r x := by simp; ring

/-- Acceptance of the executable rational test certifies a strict inequality
at every real point in the convex hull of the rational vertices. -/
theorem rationalHalfPlane_sound (V : List (ℚ × ℚ)) (a b threshold : ℚ)
    (h : rationalHalfPlane V a b threshold = true) :
    ∀ x ∈ convexHull ℝ (realPoint '' {p | p ∈ V}),
      (threshold : ℝ) < (a : ℝ) * x.1 + (b : ℝ) * x.2 := by
  apply strict_linear_on_hull (dotMap a b)
  intro x hx
  rcases hx with ⟨p, hp, rfl⟩
  have hall : ∀ p ∈ V, threshold < a * p.1 + b * p.2 := by
    simpa only [rationalHalfPlane, List.all_eq_true, decide_eq_true_eq] using h
  have hq := hall p hp
  change (threshold : ℝ) < (a : ℝ) * (p.1 : ℝ) + (b : ℝ) * (p.2 : ℝ)
  exact_mod_cast hq

end Sq17.Propagation

end

/- Sq17Lean.WallCapacityObstructions -/
section

/-! The analytic consequences of the exact wall-cell quartics. These exclude
the two candidate separation inequalities from the hand argument; deriving
those candidates from disjoint actual squares remains a geometric obligation. -/
namespace Sq17.WallCapacity

theorem wallPoly_excludes_axis (w d a b : ℝ)
    (hw : 1/2 ≤ w) (hd : 1/2 ≤ d) (hd1 : d < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hunit : a^2+b^2 = 1) (hpoly : 0 < wallPoly w d b) :
    w*a+(d+1/2)*b-(a*b+b^2)/2 < 1 := by
  let L := 1-(d+1/2)*b+b^2/2
  let R := (w-b/2)*a
  have hL : 0 < L := by
    have h := mul_nonneg (show 0 ≤ 1-b by linarith)
      (show 0 ≤ d-b/2 by linarith)
    dsimp [L]
    nlinarith
  have hR : 0 ≤ R := mul_nonneg (by linarith) ha
  have he : (w-b/2)^2*(1-b^2) = R^2 := by
    rw [show 1-b^2 = a^2 by linarith]
    dsimp [R]
    ring
  have hs : R^2 < L^2 := by
    unfold wallPoly at hpoly
    rw [he] at hpoly
    exact sub_pos.mp hpoly
  have hlt : R < L := by nlinarith
  dsimp [R,L] at hlt
  linarith

theorem circle_slack_excludes_axis (w d a b : ℝ)
    (hunit : a^2+b^2 = 1)
    (hslack : 0 < 1/4-(w-1/2)^2-(d-1/2)^2) :
    (w-1/2)*a+(d-1/2)*b < 1/2 := by
  have he : ((w-1/2)*a+(d-1/2)*b)^2+
      ((w-1/2)*b-(d-1/2)*a)^2 =
      ((w-1/2)^2+(d-1/2)^2)*(a^2+b^2) := by ring
  rw [hunit,mul_one] at he
  have hs := sq_nonneg ((w-1/2)*b-(d-1/2)*a)
  nlinarith

/-- Both possible scalar obstructions are strictly below their required
separation thresholds. This includes endpoint orientations. -/
theorem wall_candidates_excluded (w d a b : ℝ)
    (hw : 1/2 ≤ w) (hd : 1/2 ≤ d) (hd1 : d < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hunit : a^2+b^2 = 1)
    (hslack : 0 < 1/4-(w-1/2)^2-(d-1/2)^2)
    (hpoly : ∀ t, 0 ≤ t → t ≤ 1 → 0 < wallPoly w d t) :
    ¬ (1 ≤ w*a+(d+1/2)*b-(a*b+b^2)/2 ∨
      1/2 ≤ (w-1/2)*a+(d-1/2)*b) := by
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
  have h₁ := wallPoly_excludes_axis w d a b hw hd hd1 ha hb hb1 hunit (hpoly b hb hb1)
  have h₂ := circle_slack_excludes_axis w d a b hunit hslack
  rintro (h | h) <;> linarith

theorem corner_candidates_excluded (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hunit : a^2+b^2 = 1) :
    ¬ (1 ≤ (79/100)*a+(79/100+1/2)*b-(a*b+b^2)/2 ∨
      1/2 ≤ (79/100-1/2)*a+(79/100-1/2)*b) :=
  wall_candidates_excluded _ _ a b (by norm_num) (by norm_num) (by norm_num)
    ha hb hunit corner_circle_slack corner_poly_pos

theorem outer_candidates_excluded (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hunit : a^2+b^2 = 1) :
    ¬ (1 ≤ (529/750)*a+(911/1000+1/2)*b-(a*b+b^2)/2 ∨
      1/2 ≤ (529/750-1/2)*a+(911/1000-1/2)*b) :=
  wall_candidates_excluded _ _ a b (by norm_num) (by norm_num) (by norm_num)
    ha hb hunit outer_circle_slack outer_poly_pos

theorem middle_candidates_excluded (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hunit : a^2+b^2 = 1) :
    ¬ (1 ≤ (257/375)*a+(93/100+1/2)*b-(a*b+b^2)/2 ∨
      1/2 ≤ (257/375-1/2)*a+(93/100-1/2)*b) :=
  wall_candidates_excluded _ _ a b (by norm_num) (by norm_num) (by norm_num)
    ha hb hunit middle_circle_slack middle_poly_pos

end Sq17.WallCapacity
end

/- Sq17Lean.PropagationAngleRow -/
section





/-! Endpoint support tests imply containment throughout a closed angle row.
The connected checker restricts row width to at most 1, hence less than pi.
Rational Taylor enclosures of the endpoint values are a separate obligation. -/
namespace Sq17.Propagation

noncomputable def coreD (c s θ : ℝ) : ℝ := c * Real.cos θ + s * Real.sin θ
noncomputable def coreX (c s θ : ℝ) : ℝ := c * Real.sin θ - s * Real.cos θ
noncomputable def rowSupport (c s θ : ℝ) : ℝ := |coreD c s θ| + |coreX c s θ|

/-- A harmonic linear combination cannot become negative between nonnegative
endpoints separated by less than pi. The proof uses positive sine weights. -/
theorem harmonic_nonneg_between (a b lo hi θ : ℝ)
    (horder : lo < hi) (hwidth : hi-lo < Real.pi)
    (hθ : θ ∈ Set.Icc lo hi)
    (hlo : 0 ≤ a*Real.cos lo+b*Real.sin lo)
    (hhi : 0 ≤ a*Real.cos hi+b*Real.sin hi) :
    0 ≤ a*Real.cos θ+b*Real.sin θ := by
  have hden : 0 < Real.sin (hi-lo) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr horder) hwidth
  have hl : 0 ≤ Real.sin (hi-θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.2) (by linarith [hθ.1])
  have hr : 0 ≤ Real.sin (θ-lo) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.1) (by linarith [hθ.2])
  have identity : (a*Real.cos θ+b*Real.sin θ)*Real.sin (hi-lo) =
      (a*Real.cos lo+b*Real.sin lo)*Real.sin (hi-θ) +
      (a*Real.cos hi+b*Real.sin hi)*Real.sin (θ-lo) := by
    simp only [Real.sin_sub]
    ring
  exact nonneg_of_mul_nonneg_left
    (identity.symm ▸ add_nonneg (mul_nonneg hlo hl) (mul_nonneg hhi hr)) hden

theorem hasDerivAt_coreD (c s θ : ℝ) :
    HasDerivAt (coreD c s) (-coreX c s θ) θ := by
  convert ((Real.hasDerivAt_cos θ).const_mul c).add
    ((Real.hasDerivAt_sin θ).const_mul s) using 1
  · rfl
  · simp only [coreX]
    ring

theorem hasDerivAt_coreX (c s θ : ℝ) :
    HasDerivAt (coreX c s) (coreD c s θ) θ := by
  convert ((Real.hasDerivAt_sin θ).const_mul c).sub
    ((Real.hasDerivAt_cos θ).const_mul s) using 1
  · rfl
  · simp only [coreD]
    ring

/-- The endpoint cone checks used in `core_ok` hold throughout a row shorter
than pi. No normalization or exact midpoint assumption on the core is needed. -/
theorem row_cone (c s lo hi : ℝ) (horder : lo < hi)
    (hwidth : hi-lo < Real.pi)
    (hlo : |coreX c s lo| ≤ coreD c s lo)
    (hhi : |coreX c s hi| ≤ coreD c s hi) :
    ∀ θ ∈ Set.Icc lo hi,
      0 ≤ coreD c s θ + coreX c s θ ∧ 0 ≤ coreD c s θ - coreX c s θ := by
  have pl : 0 ≤ coreD c s lo + coreX c s lo := by
    linarith only [hlo, neg_le_abs (coreX c s lo)]
  have ph : 0 ≤ coreD c s hi + coreX c s hi := by
    linarith only [hhi, neg_le_abs (coreX c s hi)]
  have ml : 0 ≤ coreD c s lo - coreX c s lo := by
    linarith only [hlo, le_abs_self (coreX c s lo)]
  have mh : 0 ≤ coreD c s hi - coreX c s hi := by
    linarith only [hhi, le_abs_self (coreX c s hi)]
  have plus (t : ℝ) : coreD c s t + coreX c s t =
      (c-s)*Real.cos t+(c+s)*Real.sin t := by dsimp [coreD, coreX]; ring
  have minus (t : ℝ) : coreD c s t - coreX c s t =
      (c+s)*Real.cos t+(s-c)*Real.sin t := by dsimp [coreD, coreX]; ring
  intro θ hθ
  constructor
  · rw [plus]
    exact harmonic_nonneg_between (c-s) (c+s) lo hi θ horder hwidth hθ
      (by simpa only [plus] using pl) (by simpa only [plus] using ph)
  · rw [minus]
    exact harmonic_nonneg_between (c+s) (s-c) lo hi θ horder hwidth hθ
      (by simpa only [minus] using ml) (by simpa only [minus] using mh)

/-- The actual endpoint cone and support inequalities suffice for the whole
closed row, including its endpoints. This also handles a zero-width row. -/
theorem endpoint_support_row (c s h lo hi : ℝ) (hh : 0 ≤ h)
    (horder : lo ≤ hi) (hwidth : hi-lo < Real.pi)
    (hlo : |coreX c s lo| ≤ coreD c s lo)
    (hhi : |coreX c s hi| ≤ coreD c s hi)
    (hleft : h * rowSupport c s lo ≤ 1)
    (hright : h * rowSupport c s hi ≤ 1) :
    ∀ θ ∈ Set.Icc lo hi, h * rowSupport c s θ ≤ 1 := by
  rcases horder.eq_or_lt with heq | hlt
  · intro θ hθ
    have : θ = lo := by rcases hθ with ⟨h1,h2⟩; linarith
    simpa only [this] using hleft
  have hc := row_cone c s lo hi hlt hwidth hlo hhi
  have hpderiv (θ : ℝ) : HasDerivAt (fun t => coreD c s t + coreX c s t)
      (coreD c s θ - coreX c s θ) θ := by
    convert (hasDerivAt_coreD c s θ).add (hasDerivAt_coreX c s θ) using 1 <;> ring
  have hmderiv (θ : ℝ) : HasDerivAt (fun t => coreD c s t - coreX c s t)
      (-(coreD c s θ + coreX c s θ)) θ := by
    convert (hasDerivAt_coreD c s θ).sub (hasDerivAt_coreX c s θ) using 1 <;> ring
  have hpmono : MonotoneOn (fun t => coreD c s t + coreX c s t) (Set.Icc lo hi) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc lo hi)
      (continuous_iff_continuousAt.mpr (fun θ => (hpderiv θ).continuousAt)).continuousOn
      (fun θ _ => (hpderiv θ).hasDerivWithinAt)
    intro θ hθ
    exact (hc θ (interior_subset hθ)).2
  have hmanti : AntitoneOn (fun t => coreD c s t - coreX c s t) (Set.Icc lo hi) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc lo hi)
      (continuous_iff_continuousAt.mpr (fun θ => (hmderiv θ).continuousAt)).continuousOn
      (fun θ _ => (hmderiv θ).hasDerivWithinAt)
    intro θ hθ
    exact neg_nonpos.mpr (hc θ (interior_subset hθ)).1
  intro θ hθ
  have hp := hpmono hθ ⟨hlt.le,le_refl hi⟩ hθ.2
  have hm := hmanti ⟨le_refl lo,hlt.le⟩ hθ hθ.1
  have ep : coreD c s hi + coreX c s hi ≤ rowSupport c s hi :=
    add_le_add (le_abs_self _) (le_abs_self _)
  have em : coreD c s lo - coreX c s lo ≤ rowSupport c s lo := by
    exact add_le_add (le_abs_self _) (neg_le_abs _)
  have bp := (mul_le_mul_of_nonneg_left (hp.trans ep) hh).trans hright
  have bm := (mul_le_mul_of_nonneg_left (hm.trans em) hh).trans hleft
  have hd : 0 ≤ coreD c s θ := by
    have hcone := hc θ hθ
    linarith only [hcone.1, hcone.2]
  by_cases hx : 0 ≤ coreX c s θ
  · simpa only [rowSupport, abs_of_nonneg hd, abs_of_nonneg hx] using bp
  · simpa only [rowSupport, abs_of_nonneg hd, abs_of_nonpos (le_of_not_ge hx),
      sub_eq_add_neg] using bm

/-- Composition with the project's real square definition. -/
theorem endpoint_core_contained (cx cy c s h lo hi : ℝ) (hh : 0 ≤ h)
    (horder : lo ≤ hi) (hwidth : hi-lo ≤ 1)
    (hlo : |coreX c s lo| ≤ coreD c s lo)
    (hhi : |coreX c s hi| ≤ coreD c s hi)
    (hleft : h * rowSupport c s lo ≤ 1)
    (hright : h * rowSupport c s hi ≤ 1) :
    ∀ θ ∈ Set.Icc lo hi, core cx cy c s h ⊆
      Sq17.sq cx cy (Real.cos θ) (Real.sin θ) := by
  apply row_core_contained cx cy c s h lo hi hh
  exact endpoint_support_row c s h lo hi hh horder
    (by linarith [Real.pi_gt_three]) hlo hhi hleft hright

end Sq17.Propagation

end

/- Sq17Lean.PropagationClip -/
section


/-! Exact coverage for clipping a segment by a closed half-plane. This is a
primitive for polygon clipping, not yet a proof of the full polygon algorithm.
The boundary point is retained, including a cut at either endpoint. -/
namespace Sq17.Propagation

theorem segment_clip_coverage (f : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (u v : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (hdir : f u < f v) :
    segment ℝ u v ∩ {x | f x ≤ f u + r*(f v-f u)} =
      segment ℝ u (u + r • (v-u)) := by
  have hd : 0 < f v-f u := sub_pos.mpr hdir
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hf⟩
    rw [segment_eq_image'] at hx ⊢
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    change f (u+t • (v-u)) ≤ f u+r*(f v-f u) at hf
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at hf
    have ht : t ≤ r := by
      by_contra ht
      have hm := mul_lt_mul_of_pos_right (lt_of_not_ge ht) hd
      linarith
    by_cases hz : r = 0
    · subst r
      have htzero : t = 0 := by linarith
      subst t
      exact ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
    · have hp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
      refine ⟨t/r, ⟨div_nonneg ht0 hr.1, (div_le_one hp).mpr ht⟩, ?_⟩
      simp only [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hz]
  · intro x hx
    rw [segment_eq_image'] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [add_sub_cancel_left, smul_smul]
    have htr0 : 0 ≤ t*r := mul_nonneg ht0 hr.1
    have htr : t*r ≤ r := by nlinarith [mul_le_mul_of_nonneg_right ht1 hr.1]
    constructor
    · rw [segment_eq_image']
      exact ⟨t*r, ⟨htr0, htr.trans hr.2⟩, rfl⟩
    · change f (u+(t*r) • (v-u)) ≤ f u+r*(f v-f u)
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
      exact add_le_add (le_refl (f u)) (mul_le_mul_of_nonneg_right htr hd.le)

/-- The exact division formula used to form an edge intersection supplies
the required cut parameter, even when the retained side is just an endpoint. -/
theorem segment_clip_at (f : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (u v : ℝ × ℝ) (q : ℝ) (hu : f u ≤ q) (hv : q < f v) :
    segment ℝ u v ∩ {x | f x ≤ q} =
      segment ℝ u (u + ((q-f u)/(f v-f u)) • (v-u)) := by
  have hd : 0 < f v-f u := by linarith
  have hr : 0 ≤ (q-f u)/(f v-f u) ∧ (q-f u)/(f v-f u) ≤ 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hu) hd.le, (div_le_one hd).mpr (by linarith)⟩
  have heq : f u + (q-f u)/(f v-f u)*(f v-f u) = q := by
    rw [div_mul_cancel₀ _ (ne_of_gt hd)]
    ring
  simpa only [heq] using segment_clip_coverage f u v _ hr (by linarith)

end Sq17.Propagation

end

/- Sq17Lean.PropagationCollision -/
section


/-! An executable strict-overlap witness and its real-geometric soundness.
Angle-row support certificates remain premises; this does not yet implement
the trace checker or certify every point in a removed polygon. -/
namespace Sq17.Propagation

def rationalCoreWitness (cx cy c s h : ℚ) (p : ℚ × ℚ) : Bool :=
  decide (0 < h ∧ 0 < c^2+s^2 ∧
    |(p.1-cx)*c+(p.2-cy)*s| < h*(c^2+s^2)/2 ∧
    |(p.2-cy)*c-(p.1-cx)*s| < h*(c^2+s^2)/2)

/-- The rational checker places its witness strictly inside the true square
whenever the core support bound for that square is certified. -/
theorem rationalCoreWitness_sound (cx cy c s h : ℚ) (p : ℚ × ℚ)
    (u v : ℝ) (hw : rationalCoreWitness cx cy c s h p = true)
    (hsupport : (h : ℝ) * (|(c : ℝ)*u+(s : ℝ)*v| +
      |(c : ℝ)*v-(s : ℝ)*u|) ≤ 1) :
    realPoint p ∈ interior (Sq17.sq cx cy u v) := by
  have hq : 0 < h ∧ 0 < c^2+s^2 ∧
      |(p.1-cx)*c+(p.2-cy)*s| < h*(c^2+s^2)/2 ∧
      |(p.2-cy)*c-(p.1-cx)*s| < h*(c^2+s^2)/2 := by
    simpa only [rationalCoreWitness, decide_eq_true_eq] using hw
  have hh : (0 : ℝ) < h := by exact_mod_cast hq.1
  have hn : (0 : ℝ) < (c : ℝ)^2+(s : ℝ)^2 := by exact_mod_cast hq.2.1
  apply coreOpen_subset_square_interior cx cy c s h u v hh hn hsupport
  change |((p.1 : ℝ)-(cx : ℝ))*(c : ℝ)+((p.2 : ℝ)-(cy : ℝ))*(s : ℝ)| <
      (h : ℝ)*((c : ℝ)^2+(s : ℝ)^2)/2 ∧
    |((p.2 : ℝ)-(cy : ℝ))*(c : ℝ)-((p.1 : ℝ)-(cx : ℝ))*(s : ℝ)| <
      (h : ℝ)*((c : ℝ)^2+(s : ℝ)^2)/2
  exact_mod_cast hq.2.2

def rationalCollision (cx cy c s h dx dy e f k : ℚ) (p : ℚ × ℚ) : Bool :=
  rationalCoreWitness cx cy c s h p && rationalCoreWitness dx dy e f k p

/-- A common strict core witness proves genuine interior overlap. Merely
touching along an edge or vertex cannot satisfy this certificate. -/
theorem rationalCollision_sound (cx cy c s h dx dy e f k : ℚ) (p : ℚ × ℚ)
    (u v w z : ℝ)
    (hc : rationalCollision cx cy c s h dx dy e f k p = true)
    (hsupport : (h : ℝ) * (|(c : ℝ)*u+(s : ℝ)*v| +
      |(c : ℝ)*v-(s : ℝ)*u|) ≤ 1)
    (ksupport : (k : ℝ) * (|(e : ℝ)*w+(f : ℝ)*z| +
      |(e : ℝ)*z-(f : ℝ)*w|) ≤ 1) :
    ¬ Disjoint (interior (Sq17.sq cx cy u v))
      (interior (Sq17.sq dx dy w z)) := by
  have hw := Bool.and_eq_true_iff.mp hc
  exact Set.not_disjoint_iff.mpr ⟨realPoint p,
    rationalCoreWitness_sound cx cy c s h p u v hw.1 hsupport,
    rationalCoreWitness_sound dx dy e f k p w z hw.2 ksupport⟩

-- Kernel-checked controls: genuine overlap, boundary contact, and a
-- degenerate direction. No native evaluation is used here.
example : rationalCollision 0 0 1 0 1 (1/2) 0 1 0 1 (1/4, 0) = true := by
  norm_num [rationalCollision, rationalCoreWitness]
example : rationalCollision 0 0 1 0 1 1 0 1 0 1 (1/2, 0) = false := by
  norm_num [rationalCollision, rationalCoreWitness]
example : rationalCoreWitness 0 0 0 0 1 (0, 0) = false := by
  norm_num [rationalCoreWitness]

end Sq17.Propagation

end

/- Sq17Lean.WallSquareSupport -/
section



/-! Exact support and ordinary convex separation for the actual unit-square
sets. The separation conclusion permits legal boundary contact. -/
namespace Sq17.WallCapacity

noncomputable def squareSupport (ux uy a b : ℝ) : ℝ :=
  (|a*ux+b*uy|+|b*ux-a*uy|)/2

theorem square_convex (cx cy ux uy : ℝ) : Convex ℝ (Sq17.sq cx cy ux uy) := by
  intro x hx y hy a b ha hb hab
  have combine (X Y : ℝ) (hX : |X| ≤ 1/2) (hY : |Y| ≤ 1/2) :
      |a*X+b*Y| ≤ 1/2 := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hX ha)
      (mul_le_mul_of_nonneg_left hY hb)
    have ht := abs_add_le (a*X) (b*Y)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at ht
    nlinarith
  change |((a • x+b • y).1-cx)*ux+((a • x+b • y).2-cy)*uy| ≤ 1/2 ∧
    |((a • x+b • y).2-cy)*ux-((a • x+b • y).1-cx)*uy| ≤ 1/2
  have he₁ : ((a • x+b • y).1-cx)*ux+((a • x+b • y).2-cy)*uy =
      a*((x.1-cx)*ux+(x.2-cy)*uy)+b*((y.1-cx)*ux+(y.2-cy)*uy) := by
    have hc : b = 1-a := by linarith
    subst b; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  have he₂ : ((a • x+b • y).2-cy)*ux-((a • x+b • y).1-cx)*uy =
      a*((x.2-cy)*ux-(x.1-cx)*uy)+b*((y.2-cy)*ux-(y.1-cx)*uy) := by
    have hc : b = 1-a := by linarith
    subst b; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  rw [he₁, he₂]
  exact ⟨combine _ _ hx.1 hy.1, combine _ _ hx.2 hy.2⟩

theorem square_closed (cx cy ux uy : ℝ) : IsClosed (Sq17.sq cx cy ux uy) := by
  change IsClosed ({p : ℝ × ℝ | |(p.1-cx)*ux+(p.2-cy)*uy| ≤ 1/2} ∩
    {p : ℝ × ℝ | |(p.2-cy)*ux-(p.1-cx)*uy| ≤ 1/2})
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop))

theorem square_center_mem_interior (cx cy ux uy : ℝ) :
    (cx,cy) ∈ interior (Sq17.sq cx cy ux uy) := by
  let O : Set (ℝ × ℝ) := {p | |(p.1-cx)*ux+(p.2-cy)*uy| < 1/2 ∧
    |(p.2-cy)*ux-(p.1-cx)*uy| < 1/2}
  have ho : IsOpen O := by
    change IsOpen ({p : ℝ × ℝ | |(p.1-cx)*ux+(p.2-cy)*uy| < 1/2} ∩
      {p : ℝ × ℝ | |(p.2-cy)*ux-(p.1-cx)*uy| < 1/2})
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop))
  have hsub : O ⊆ Sq17.sq cx cy ux uy := fun _ h => ⟨h.1.le,h.2.le⟩
  apply ho.subset_interior_iff.mpr hsub
  norm_num [O]

theorem square_closure_interior (cx cy ux uy : ℝ) :
    closure (interior (Sq17.sq cx cy ux uy)) = Sq17.sq cx cy ux uy := by
  rw [(square_convex cx cy ux uy).closure_interior_eq_closure_of_nonempty_interior
    ⟨(cx,cy), square_center_mem_interior cx cy ux uy⟩,
    (square_closed cx cy ux uy).closure_eq]

private theorem sign_mul (x : ℝ) : (if 0 ≤ x then 1 else -1)*x = |x| := by
  split <;> rename_i h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

theorem squareSupport_attained (cx cy ux uy a b : ℝ) (hu : ux^2+uy^2=1) :
    ∃ p ∈ Sq17.sq cx cy ux uy, a*p.1+b*p.2 = a*cx+b*cy+squareSupport ux uy a b := by
  let D := a*ux+b*uy
  let E := b*ux-a*uy
  let A : ℝ := if 0 ≤ D then 1 else -1
  let B : ℝ := if 0 ≤ E then 1 else -1
  have hA : |A| ≤ 1 := by dsimp [A]; split <;> norm_num
  have hB : |B| ≤ 1 := by dsimp [B]; split <;> norm_num
  have hsupport : 1*(|ux*ux+uy*uy|+|ux*uy-uy*ux|) ≤ 1 := by
    have he : ux*ux+uy*uy = 1 := by nlinarith [hu]
    rw [he, mul_comm uy ux, sub_self]; norm_num
  refine ⟨Sq17.Propagation.corePoint cx cy ux uy 1 A B,
    Sq17.Propagation.corePoint_mem_sq cx cy ux uy 1 A B ux uy
      (by norm_num) hA hB hsupport, ?_⟩
  have hAD : A*D = |D| := sign_mul D
  have hBE : B*E = |E| := sign_mul E
  change a*(cx+1/2*(A*ux-B*uy))+b*(cy+1/2*(A*uy+B*ux)) = _
  change A*(a*ux+b*uy) = |a*ux+b*uy| at hAD
  change B*(b*ux-a*uy) = |b*ux-a*uy| at hBE
  dsimp [squareSupport]
  nlinarith only [hAD,hBE]

theorem squareSupport_neg (ux uy a b : ℝ) :
    squareSupport ux uy (-a) (-b) = squareSupport ux uy a b := by
  unfold squareSupport
  have he₁ : (-a)*ux+(-b)*uy = -(a*ux+b*uy) := by ring
  have he₂ : (-b)*ux-(-a)*uy = -(b*ux-a*uy) := by ring
  rw [he₁, he₂, abs_neg, abs_neg]

theorem squareSupport_upper (cx cy ux uy a b : ℝ) (hu : ux^2+uy^2=1)
    (z : ℝ × ℝ) (hz : z ∈ Sq17.sq cx cy ux uy) :
    a*z.1+b*z.2 ≤ a*cx+b*cy+squareSupport ux uy a b := by
  have bound (d x : ℝ) (hx : |x| ≤ 1/2) : d*x ≤ |d|/2 := by
    have h := mul_le_mul_of_nonneg_left hx (abs_nonneg d)
    have hd := le_abs_self (d*x)
    rw [abs_mul] at hd
    linarith
  have h₁ := bound (a*ux+b*uy) ((z.1-cx)*ux+(z.2-cy)*uy) hz.1
  have h₂ := bound (b*ux-a*uy) ((z.2-cy)*ux-(z.1-cx)*uy) hz.2
  have he : a*(z.1-cx)+b*(z.2-cy) =
      (a*ux+b*uy)*((z.1-cx)*ux+(z.2-cy)*uy)+
      (b*ux-a*uy)*((z.2-cy)*ux-(z.1-cx)*uy) := by
    calc
      _ = (a*(z.1-cx)+b*(z.2-cy))*(ux^2+uy^2) := by rw [hu]; ring
      _ = _ := by ring
  dsimp [squareSupport]
  linarith only [h₁,h₂,he]

theorem squareSupport_ge_half (ux uy a b : ℝ)
    (hu : ux^2+uy^2=1) (hm : a^2+b^2=1) : 1/2 ≤ squareSupport ux uy a b := by
  have he : (a*ux+b*uy)^2+(b*ux-a*uy)^2 = 1 := by
    calc
      _ = (a^2+b^2)*(ux^2+uy^2) := by ring
      _ = 1 := by rw [hu,hm]; norm_num
  have ha := abs_nonneg (a*ux+b*uy)
  have hb := abs_nonneg (b*ux-a*uy)
  have hp := mul_nonneg ha hb
  have ha2 := sq_abs (a*ux+b*uy)
  have hb2 := sq_abs (b*ux-a*uy)
  dsimp [squareSupport]
  nlinarith

theorem squareSupport_wall_bound (cx cy ux uy : ℝ) (hu : ux^2+uy^2=1)
    (hfit : Sq17.sq cx cy ux uy ⊆ {p | 0 ≤ p.2}) :
    squareSupport ux uy 0 1 ≤ cy := by
  obtain ⟨z,hz,he⟩ := squareSupport_attained cx cy ux uy 0 (-1) hu
  have hs : squareSupport ux uy 0 (-1) = squareSupport ux uy 0 1 := by
    simpa using squareSupport_neg ux uy 0 1
  rw [hs] at he
  have hz0 := hfit hz
  change 0 ≤ z.2 at hz0
  norm_num at he
  linarith

theorem squareSupport_div (ux uy a b r : ℝ) (hr : 0 < r) :
    squareSupport ux uy (a/r) (b/r) = squareSupport ux uy a b / r := by
  unfold squareSupport
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ←add_div,
    div_mul_eq_mul_div, div_mul_eq_mul_div, ←sub_div,
    abs_div, abs_div, abs_of_pos hr]
  ring

private theorem functional_coords (f : (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    f p = p.1*f (1,0)+p.2*f (0,1) := by
  have he : p = p.1 • (1,0)+p.2 • (0,1) := by ext <;> simp
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  rfl

/-- Weak separation of closed unit squares follows from disjoint interiors,
so touching configurations remain covered. The normal has Euclidean length one. -/
theorem square_disjoint_unit_separator (p q : ℝ × ℝ) (ux uy vx vy : ℝ)
    (hu : ux^2+uy^2=1) (hv : vx^2+vy^2=1)
    (hdis : Disjoint (interior (Sq17.sq p.1 p.2 ux uy))
      (interior (Sq17.sq q.1 q.2 vx vy))) :
    ∃ a b : ℝ, a^2+b^2=1 ∧
      squareSupport ux uy a b+squareSupport vx vy a b ≤ a*(q.1-p.1)+b*(q.2-p.2) := by
  have hd : Disjoint (interior (Sq17.sq p.1 p.2 ux uy)) (Sq17.sq q.1 q.2 vx vy) := by
    simpa only [square_closure_interior] using hdis.closure_right isOpen_interior
  obtain ⟨f, t, hf, hleft, hright⟩ := geometric_hahn_banach_of_nonempty_interior
    (square_convex p.1 p.2 ux uy) (square_convex q.1 q.2 vx vy) hd
    ⟨p, square_center_mem_interior p.1 p.2 ux uy⟩
    ⟨q, interior_subset (square_center_mem_interior q.1 q.2 vx vy)⟩
  let a := f (1,0)
  let b := f (0,1)
  have hn : 0 < a^2+b^2 := by
    by_contra h
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    apply hf
    apply ContinuousLinearMap.ext
    intro z
    rw [functional_coords]
    change z.1*a+z.2*b = 0
    rw [ha,hb]; ring
  obtain ⟨x,hx,heqx⟩ := squareSupport_attained p.1 p.2 ux uy a b hu
  obtain ⟨y,hy,heqy⟩ := squareSupport_attained q.1 q.2 vx vy (-a) (-b) hv
  rw [squareSupport_neg] at heqy
  have hx' := hleft x hx
  have hy' := hright y hy
  rw [functional_coords] at hx' hy'
  change x.1*a+x.2*b ≤ t at hx'
  change t ≤ y.1*a+y.2*b at hy'
  have hsep : squareSupport ux uy a b+squareSupport vx vy a b ≤
      a*(q.1-p.1)+b*(q.2-p.2) := by nlinarith only [heqx,heqy,hx',hy']
  let r := Real.sqrt (a^2+b^2)
  have hr : 0 < r := Real.sqrt_pos.2 hn
  have hr2 : r^2 = a^2+b^2 := Real.sq_sqrt hn.le
  refine ⟨a/r,b/r,?_,?_⟩
  · field_simp [ne_of_gt hr]
    nlinarith only [hr2]
  · rw [squareSupport_div _ _ _ _ _ hr, squareSupport_div _ _ _ _ _ hr]
    have h := div_le_div_of_nonneg_right hsep hr.le
    convert h using 1 <;> ring

end Sq17.WallCapacity

end

/- Sq17Lean.PropagationClipHull -/
section



/-! Coverage of a half-plane cut by retained vertices and all crossing pairs.
The construction does not depend on cyclic vertex ordering. -/
namespace Sq17.Propagation
open scoped BigOperators

/-- Algebra behind the finite clipping certificate, for one coordinate. -/
theorem clip_weight_reconstruction {I J : Type*} [Fintype I] [Fintype J]
    (α a u : I → ℝ) (β b v : J → ℝ) (A B : ℝ)
    (hA : A = ∑ i, α i * (-a i)) (hB : B = ∑ j, β j * b j)
    (hA0 : A ≠ 0) (hab : ∀ i j, b j - a i ≠ 0) :
    (∑ i, α i * (1-B/A) * u i) +
      (∑ i, ∑ j, (α i * β j * (b j-a i)/A) *
        ((b j*u i-a i*v j)/(b j-a i))) =
      (∑ i, α i*u i) + ∑ j, β j*v j := by
  have term (i : I) (j : J) :
      (α i * β j * (b j-a i)/A) * ((b j*u i-a i*v j)/(b j-a i)) =
        (α i*u i/A)*(β j*b j) + (α i*(-a i))*(β j*v j/A) := by
    field_simp [hA0, hab i j]
    <;> ring
  simp_rw [term, Finset.sum_add_distrib]
  have mixed : (∑ i, ∑ j, (α i*(-a i))*(β j*v j/A)) = ∑ j, β j*v j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← hA]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [mixed]
  simp_rw [← Finset.mul_sum, ← hB]
  have left : (∑ i, α i*(1-B/A)*u i) + (∑ i, α i*u i/A*B) =
      ∑ i, α i*u i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
    <;> ring
  linarith

end Sq17.Propagation

end

/- Sq17Lean.PropagationEndpoint -/
section

/-! Executable rational endpoint checks, with real square containment.
The supplied D/X intervals must still be established by certified trigonometric
enclosures. This module proves the checker's implication from those intervals. -/
namespace Sq17.Propagation

structure EndpointBounds where
  dLo : ℚ
  dHi : ℚ
  xLo : ℚ
  xHi : ℚ

def EndpointBounds.Holds (b : EndpointBounds) (D X : ℝ) : Prop :=
  (b.dLo : ℝ) ≤ D ∧ D ≤ b.dHi ∧ (b.xLo : ℝ) ≤ X ∧ X ≤ b.xHi

theorem mul_interval (a lo hi x : ℝ) (hx : lo ≤ x ∧ x ≤ hi) :
    min (a*lo) (a*hi) ≤ a*x ∧ a*x ≤ max (a*lo) (a*hi) := by
  by_cases ha : 0 ≤ a
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1 ha),
      (mul_le_mul_of_nonneg_left hx.2 ha).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge ha)),
      (mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge ha)).trans (le_max_left _ _)⟩

/-- The exact signed interval arithmetic used by the endpoint checker. -/
def trigEndpointBounds (c s cl ch sl sh : ℚ) : EndpointBounds where
  dLo := min (c*cl) (c*ch) + min (s*sl) (s*sh)
  dHi := max (c*cl) (c*ch) + max (s*sl) (s*sh)
  xLo := min (c*sl) (c*sh) + min ((-s)*cl) ((-s)*ch)
  xHi := max (c*sl) (c*sh) + max ((-s)*cl) ((-s)*ch)

theorem trigEndpointBounds_sound (c s cl ch sl sh : ℚ) (θ : ℝ)
    (hc : (cl : ℝ) ≤ Real.cos θ ∧ Real.cos θ ≤ ch)
    (hs : (sl : ℝ) ≤ Real.sin θ ∧ Real.sin θ ≤ sh) :
    (trigEndpointBounds c s cl ch sl sh).Holds (coreD c s θ) (coreX c s θ) := by
  have d1 := mul_interval c cl ch (Real.cos θ) hc
  have d2 := mul_interval s sl sh (Real.sin θ) hs
  have x1 := mul_interval c sl sh (Real.sin θ) hs
  have x2 := mul_interval (-(s : ℝ)) cl ch (Real.cos θ) hc
  dsimp [EndpointBounds.Holds, trigEndpointBounds, coreD, coreX]
  push_cast
  simpa only [sub_eq_add_neg, neg_mul] using
    And.intro (add_le_add d1.1 d2.1) (And.intro (add_le_add d1.2 d2.2)
      (And.intro (add_le_add x1.1 x2.1) (add_le_add x1.2 x2.2)))

def rationalEndpointCheck (h : ℚ) (b : EndpointBounds) : Bool :=
  decide (0 ≤ h ∧ 0 < b.dLo ∧ b.dLo ≤ b.dHi ∧ b.xLo ≤ b.xHi ∧
    max |b.xLo| |b.xHi| ≤ b.dLo ∧ h * (b.dHi + max |b.xLo| |b.xHi|) ≤ 1)

theorem rationalEndpointCheck_sound (h : ℚ) (b : EndpointBounds) (D X : ℝ)
    (hc : rationalEndpointCheck h b = true) (hb : b.Holds D X) :
    0 ≤ (h : ℝ) ∧ |X| ≤ D ∧ (h : ℝ) * (|D| + |X|) ≤ 1 := by
  have hq : 0 ≤ h ∧ 0 < b.dLo ∧ b.dLo ≤ b.dHi ∧ b.xLo ≤ b.xHi ∧
      max |b.xLo| |b.xHi| ≤ b.dLo ∧ h * (b.dHi + max |b.xLo| |b.xHi|) ≤ 1 := by
    simpa only [rationalEndpointCheck, decide_eq_true_eq] using hc
  have hr : 0 ≤ (h : ℝ) ∧ 0 < (b.dLo : ℝ) ∧ (b.dLo : ℝ) ≤ b.dHi ∧
      (b.xLo : ℝ) ≤ b.xHi ∧ max |(b.xLo : ℝ)| |(b.xHi : ℝ)| ≤ b.dLo ∧
      (h : ℝ) * ((b.dHi : ℝ) + max |(b.xLo : ℝ)| |(b.xHi : ℝ)|) ≤ 1 := by
    exact_mod_cast hq
  rcases hb with ⟨hdl,hdh,hxl,hxh⟩
  have hx : |X| ≤ max |(b.xLo : ℝ)| |(b.xHi : ℝ)| := by
    apply abs_le.mpr
    exact ⟨(abs_le.mp (le_max_left |(b.xLo : ℝ)| |(b.xHi : ℝ)|)).1.trans hxl,
      hxh.trans (abs_le.mp (le_max_right |(b.xLo : ℝ)| |(b.xHi : ℝ)|)).2⟩
  refine ⟨hr.1, hx.trans (hr.2.2.2.2.1.trans hdl), ?_⟩
  rw [abs_of_pos (hr.2.1.trans_le hdl)]
  exact (mul_le_mul_of_nonneg_left (add_le_add hdh hx) hr.1).trans hr.2.2.2.2.2

def rationalAngleRowCheck (h lo hi : ℚ) (left right : EndpointBounds) : Bool :=
  decide (0 ≤ hi-lo ∧ hi-lo ≤ 1) &&
    (rationalEndpointCheck h left && rationalEndpointCheck h right)

/-- Accepted rational endpoint tests imply real core containment throughout
the row, provided the two D/X enclosures are correct. This replaces an
interval-wide geometric premise by four scalar bounds at each endpoint. -/
theorem rationalAngleRowCheck_sound (cx cy : ℝ) (c s h lo hi : ℚ)
    (left right : EndpointBounds)
    (hc : rationalAngleRowCheck h lo hi left right = true)
    (hl : left.Holds (coreD c s lo) (coreX c s lo))
    (hr : right.Holds (coreD c s hi) (coreX c s hi)) :
    ∀ θ ∈ Set.Icc (lo : ℝ) (hi : ℝ), core cx cy c s h ⊆
      Sq17.sq cx cy (Real.cos θ) (Real.sin θ) := by
  have hc' : decide (0 ≤ hi-lo ∧ hi-lo ≤ 1) = true ∧
      rationalEndpointCheck h left = true ∧ rationalEndpointCheck h right = true := by
    simpa only [rationalAngleRowCheck, Bool.and_eq_true_iff] using hc
  have hq : 0 ≤ hi-lo ∧ hi-lo ≤ 1 := of_decide_eq_true hc'.1
  have hw : (0 : ℝ) ≤ (hi : ℝ)-(lo : ℝ) ∧ (hi : ℝ)-(lo : ℝ) ≤ 1 := by
    exact_mod_cast hq
  have hleft := rationalEndpointCheck_sound h left _ _ hc'.2.1 hl
  have hright := rationalEndpointCheck_sound h right _ _ hc'.2.2 hr
  exact endpoint_core_contained cx cy c s h lo hi hleft.1 (sub_nonneg.mp hw.1)
    hw.2 hleft.2.1 hright.2.1 hleft.2.2 hright.2.2

-- Acceptance at a tight support bound; rejection of an oversized core and
-- rejection of an endpoint outside the permitted support cone.
example : rationalEndpointCheck 1 ⟨1,1,0,0⟩ = true := by
  norm_num [rationalEndpointCheck]
example : rationalEndpointCheck (101/100) ⟨1,1,0,0⟩ = false := by
  norm_num [rationalEndpointCheck]
example : rationalEndpointCheck (1/10) ⟨1,1,2,2⟩ = false := by
  norm_num [rationalEndpointCheck]

end Sq17.Propagation

end

/- Sq17Lean.PropagationWallSupport -/
section

/-! Endpoint lower bounds for a harmonic function throughout a short row.
This supplies the analytic ingredient for stronger angle-dependent wall cuts. -/
namespace Sq17.Propagation

/-- A nonnegative common endpoint lower bound persists throughout an interval
shorter than pi. No assumption about the signs of sine or cosine is needed. -/
theorem harmonic_lower_between (a b d lo hi θ : ℝ)
    (hd : 0 ≤ d) (horder : lo ≤ hi) (hwidth : hi-lo < Real.pi)
    (hθ : θ ∈ Set.Icc lo hi)
    (hlo : d ≤ a*Real.cos lo+b*Real.sin lo)
    (hhi : d ≤ a*Real.cos hi+b*Real.sin hi) :
    d ≤ a*Real.cos θ+b*Real.sin θ := by
  rcases horder.eq_or_lt with heq | hlt
  · have ht : θ = lo := by rcases hθ with ⟨h1,h2⟩; linarith
    simpa only [ht] using hlo
  have hden : 0 < Real.sin (hi-lo) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) hwidth
  have hl : 0 ≤ Real.sin (hi-θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.2) (by linarith [hθ.1])
  have hr : 0 ≤ Real.sin (θ-lo) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.1) (by linarith [hθ.2])
  have hweights : Real.sin (hi-lo) ≤ Real.sin (hi-θ)+Real.sin (θ-lo) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one (θ-lo)) hl
    have h2 := mul_le_mul_of_nonneg_right (Real.cos_le_one (hi-θ)) hr
    have heq : hi-lo = (hi-θ)+(θ-lo) := by ring
    rw [heq, Real.sin_add]
    nlinarith
  have identity : (a*Real.cos θ+b*Real.sin θ)*Real.sin (hi-lo) =
      (a*Real.cos lo+b*Real.sin lo)*Real.sin (hi-θ) +
      (a*Real.cos hi+b*Real.sin hi)*Real.sin (θ-lo) := by
    simp only [Real.sin_sub]
    ring
  have hle : d*Real.sin (hi-lo) ≤
      (a*Real.cos θ+b*Real.sin θ)*Real.sin (hi-lo) := by
    rw [identity]
    calc
      _ ≤ d*(Real.sin (hi-θ)+Real.sin (θ-lo)) :=
        mul_le_mul_of_nonneg_left hweights hd
      _ = d*Real.sin (hi-θ)+d*Real.sin (θ-lo) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hlo hl)
        (mul_le_mul_of_nonneg_right hhi hr)
  by_contra h
  have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge h) hden
  linarith

end Sq17.Propagation

end

/- Sq17Lean.WallCapacityRectangle -/
section



/-! Actual square capacity for a rectangle next to a wall. Ordinary convex
separation and the mixed-support inequality suffice; no edge-normal theorem
or unverified geometric premise is used. -/
namespace Sq17.WallCapacity

private theorem wall_rectangle_ordered (w d x0 : ℝ) (p q : ℝ × ℝ)
    (ux uy vx vy : ℝ) (hw : 1/2 ≤ w) (hw1 : w < 1)
    (hd : 1/2 ≤ d) (hd1 : d < 1)
    (hslack : 0 < 1/4-(w-1/2)^2-(d-1/2)^2)
    (hpoly : ∀ t, 0 ≤ t → t ≤ 1 → 0 < wallPoly w d t)
    (hu : ux^2+uy^2=1) (hv : vx^2+vy^2=1)
    (hpfit : Sq17.sq p.1 p.2 ux uy ⊆ {z | 0 ≤ z.2})
    (hpx : x0 ≤ p.1 ∧ p.1 ≤ x0+w) (hqx : x0 ≤ q.1 ∧ q.1 ≤ x0+w)
    (hqy : q.2 ≤ 1/2+d) (horder : p.2 ≤ q.2) :
    ¬ Disjoint (interior (Sq17.sq p.1 p.2 ux uy))
      (interior (Sq17.sq q.1 q.2 vx vy)) := by
  intro hdis
  obtain ⟨a,b,hm,hsep⟩ := square_disjoint_unit_separator p q ux uy vx vy hu hv hdis
  have haunit : |a|^2+b^2 = 1 := by simpa only [sq_abs] using hm
  have ha1 : |a| ≤ 1 := by nlinarith [sq_abs a,sq_nonneg b,abs_nonneg a]
  have hpS := squareSupport_ge_half ux uy a b hu hm
  have hqS := squareSupport_ge_half vx vy a b hv hm
  have hdx : |q.1-p.1| ≤ w := abs_le.mpr ⟨by linarith [hpx.2,hqx.1],by linarith [hpx.1,hqx.2]⟩
  have hx : a*(q.1-p.1) ≤ |a| * w := calc
    _ ≤ |a*(q.1-p.1)| := le_abs_self _
    _ = |a| * |q.1-p.1| := abs_mul _ _
    _ ≤ |a| * w := mul_le_mul_of_nonneg_left hdx (abs_nonneg a)
  have hb : 0 ≤ b := by
    by_contra hn
    have hby : b*(q.2-p.2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hn)) (sub_nonneg.mpr horder)
    have haw : |a| * w ≤ w := by nlinarith [mul_nonneg (show 0 ≤ w by linarith) (sub_nonneg.mpr ha1)]
    linarith
  have hwall := squareSupport_wall_bound p.1 p.2 ux uy hu hpfit
  have hwm := mul_le_mul_of_nonneg_left hwall hb
  have hqy' := mul_le_mul_of_nonneg_left hqy hb
  have hsum : squareSupport ux uy a b+b*squareSupport ux uy 0 1+1/2 ≤
      |a| * w+b*(1/2+d) := by linarith
  have hmix := mixed_support_normal a b ux uy hb hm hu
  have hmixed : min (|a|+2*b) (1+|a| * b+b^2) ≤
      2*(squareSupport ux uy a b+b*squareSupport ux uy 0 1) := by
    have he : 2*(squareSupport ux uy a b+b*squareSupport ux uy 0 1) =
        |a*ux+b*uy|+|b*ux-a*uy|+b*(|ux|+|uy|) := by
      simp only [squareSupport,zero_mul,one_mul,zero_add,sub_zero]
      ring
    rw [he]
    exact hmix
  apply wall_candidates_excluded w d |a| b hw hd hd1 (abs_nonneg a) hb haunit hslack hpoly
  by_cases hmin : |a|+2*b ≤ 1+|a| * b+b^2
  · rw [min_eq_left hmin] at hmixed
    right
    nlinarith only [hmixed,hsum]
  · rw [min_eq_right (le_of_not_ge hmin)] at hmixed
    left
    nlinarith only [hmixed,hsum]

theorem wall_rectangle_capacity (w d x0 : ℝ) (p q : ℝ × ℝ)
    (ux uy vx vy : ℝ) (hw : 1/2 ≤ w) (hw1 : w < 1)
    (hd : 1/2 ≤ d) (hd1 : d < 1)
    (hslack : 0 < 1/4-(w-1/2)^2-(d-1/2)^2)
    (hpoly : ∀ t, 0 ≤ t → t ≤ 1 → 0 < wallPoly w d t)
    (hu : ux^2+uy^2=1) (hv : vx^2+vy^2=1)
    (hpfit : Sq17.sq p.1 p.2 ux uy ⊆ {z | 0 ≤ z.2})
    (hqfit : Sq17.sq q.1 q.2 vx vy ⊆ {z | 0 ≤ z.2})
    (hpx : x0 ≤ p.1 ∧ p.1 ≤ x0+w) (hqx : x0 ≤ q.1 ∧ q.1 ≤ x0+w)
    (hpy : p.2 ≤ 1/2+d) (hqy : q.2 ≤ 1/2+d) :
    ¬ Disjoint (interior (Sq17.sq p.1 p.2 ux uy))
      (interior (Sq17.sq q.1 q.2 vx vy)) := by
  by_cases horder : p.2 ≤ q.2
  · exact wall_rectangle_ordered w d x0 p q ux uy vx vy hw hw1 hd hd1 hslack hpoly
      hu hv hpfit hpx hqx hqy horder
  · intro hdis
    exact wall_rectangle_ordered w d x0 q p vx vy ux uy hw hw1 hd hd1 hslack hpoly
      hv hu hqfit hqx hpx hpy (le_of_not_ge horder) hdis.symm

end Sq17.WallCapacity
end

/- Sq17Lean.PropagationClipCover -/
section

/-! Finite convex-hull coverage for a closed half-plane cut. -/
namespace Sq17.Propagation
open scoped BigOperators

/-- A crossing point is computed using exact scalar division. -/
noncomputable def cutPoint (a b : ℝ) (u v : ℝ × ℝ) : ℝ × ℝ :=
  ((b*u.1-a*v.1)/(b-a), (b*u.2-a*v.2)/(b-a))

/-- A split barycentric combination on the retained side can be reconstructed
using retained vertices and all retained/outside crossing points. -/
theorem split_clip_mem_hull {I J : Type*} [Fintype I] [Fintype J]
    (α a : I → ℝ) (u : I → ℝ × ℝ)
    (β b : J → ℝ) (v : J → ℝ × ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (ha : ∀ i, a i ≤ 0) (hb : ∀ j, 0 < b j)
    (hmass : (∑ i, α i) + ∑ j, β j = 1)
    (hweak : (∑ i, α i*a i) + ∑ j, β j*b j ≤ 0) :
    (∑ i, α i • u i) + (∑ j, β j • v j) ∈
      convexHull ℝ (Set.range u ∪ Set.range (fun ij : I × J =>
        cutPoint (a ij.1) (b ij.2) (u ij.1) (v ij.2))) := by
  classical
  let A := ∑ i, α i * (-a i)
  let B := ∑ j, β j * b j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => mul_nonneg (hβ j) (hb j).le
  have hAB : B ≤ A := by
    have hneg : A = -(∑ i, α i*a i) := by simp [A, Finset.sum_neg_distrib]
    dsimp [B]
    linarith
  by_cases hzero : A = 0
  · have hBzero : B = 0 := le_antisymm (hAB.trans_eq hzero) hB
    have hβzero : ∀ j, β j = 0 := by
      intro j
      have hle : β j*b j ≤ B := Finset.single_le_sum
        (fun k _ => mul_nonneg (hβ k) (hb k).le) (Finset.mem_univ j)
      have hp : β j*b j = 0 := le_antisymm (hle.trans_eq hBzero)
        (mul_nonneg (hβ j) (hb j).le)
      exact (mul_eq_zero.mp hp).resolve_right (ne_of_gt (hb j))
    have hm : ∑ i, α i = 1 := by simpa [hβzero] using hmass
    simp only [hβzero, zero_smul, Finset.sum_const_zero, add_zero]
    exact mem_convexHull_of_exists_fintype α u hα hm
      (fun i => Or.inl ⟨i, rfl⟩) rfl
  have hA : 0 < A := lt_of_le_of_ne (hB.trans hAB) (Ne.symm hzero)
  have hden (i : I) (j : J) : b j-a i ≠ 0 := ne_of_gt (by linarith [ha i, hb j])
  let weights : I ⊕ (I × J) → ℝ := Sum.elim
    (fun i => α i*(1-B/A)) (fun ij => α ij.1*β ij.2*(b ij.2-a ij.1)/A)
  let points : I ⊕ (I × J) → ℝ × ℝ := Sum.elim u
    (fun ij => cutPoint (a ij.1) (b ij.2) (u ij.1) (v ij.2))
  apply mem_convexHull_of_exists_fintype weights points
  · intro k
    cases k with
    | inl i =>
      exact mul_nonneg (hα i) (sub_nonneg.mpr ((div_le_one hA).mpr hAB))
    | inr ij =>
      exact div_nonneg (mul_nonneg (mul_nonneg (hα ij.1) (hβ ij.2))
        (by linarith [ha ij.1, hb ij.2])) hA.le
  · have hid := clip_weight_reconstruction α a (fun _ => 1) β b (fun _ => 1)
      A B rfl rfl (ne_of_gt hA) hden
    simp only [mul_one, div_self (hden _ _)] at hid
    simpa only [weights, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr] using hid.trans hmass
  · intro k
    cases k with
    | inl i => exact Set.mem_union_left _ ⟨i, rfl⟩
    | inr ij => exact Set.mem_union_right _ ⟨ij, rfl⟩
  · have hfirst := clip_weight_reconstruction α a (fun i => (u i).1)
      β b (fun j => (v j).1) A B rfl rfl (ne_of_gt hA) hden
    have hsecond := clip_weight_reconstruction α a (fun i => (u i).2)
      β b (fun j => (v j).2) A B rfl rfl (ne_of_gt hA) hden
    ext <;> simp only [weights, points, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Prod.fst_sum,
      Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cutPoint]
    · exact hfirst
    · exact hsecond

end Sq17.Propagation

end

/- Sq17Lean.PropagationCoreCheck -/
section


/-! A complete rational checker for one angle-row core-containment certificate.
Its soundness theorem has no trigonometric or geometric certificate premises.
This is one component of the global propagation checker, not that whole checker. -/
namespace Sq17.Propagation

structure TrigBounds where
  cosLo : ℚ
  cosHi : ℚ
  sinLo : ℚ
  sinHi : ℚ

def TrigBounds.check (b : TrigBounds) (n : ℕ) (x : ℚ) : Bool :=
  rationalCosEnclosure n x b.cosLo b.cosHi &&
  rationalSinEnclosure n x b.sinLo b.sinHi

def TrigBounds.endpoint (b : TrigBounds) (c s : ℚ) : EndpointBounds :=
  trigEndpointBounds c s b.cosLo b.cosHi b.sinLo b.sinHi

theorem TrigBounds.endpoint_sound (b : TrigBounds) (n : ℕ) (x c s : ℚ)
    (hc : b.check n x = true) :
    (b.endpoint c s).Holds (coreD c s x) (coreX c s x) := by
  have ht := Bool.and_eq_true_iff.mp hc
  exact trigEndpointBounds_sound c s b.cosLo b.cosHi b.sinLo b.sinHi x
    (rationalCosEnclosure_sound n x b.cosLo b.cosHi ht.1)
    (rationalSinEnclosure_sound n x b.sinLo b.sinHi ht.2)

structure CoreRowCertificate where
  lo : ℚ
  hi : ℚ
  c : ℚ
  s : ℚ
  side : ℚ
  left : TrigBounds
  right : TrigBounds

def CoreRowCertificate.check (r : CoreRowCertificate) (degree : ℕ := 44) : Bool :=
  r.left.check degree r.lo && (r.right.check degree r.hi &&
    rationalAngleRowCheck r.side r.lo r.hi (r.left.endpoint r.c r.s) (r.right.endpoint r.c r.s))

/-- Acceptance of a finite rational certificate guarantees the core lies
inside every real unit square at an angle in its row. No exact direction
normalization or generator correctness is assumed. -/
theorem CoreRowCertificate.check_sound (r : CoreRowCertificate) (n : ℕ)
    (hc : r.check n = true) (cx cy : ℝ) :
    ∀ θ ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ), core cx cy r.c r.s r.side ⊆
      Sq17.sq cx cy (Real.cos θ) (Real.sin θ) := by
  have h := Bool.and_eq_true_iff.mp hc
  have h' := Bool.and_eq_true_iff.mp h.2
  exact rationalAngleRowCheck_sound cx cy r.c r.s r.side r.lo r.hi
    (r.left.endpoint r.c r.s) (r.right.endpoint r.c r.s) h'.2
    (r.left.endpoint_sound n r.lo r.c r.s h.1)
    (r.right.endpoint_sound n r.hi r.c r.s h'.1)

end Sq17.Propagation

end

/- Sq17Lean.PropagationHullTriangle -/
section


/-! Small rational witnesses for membership in a polygon's convex hull. -/
namespace Sq17.Propagation

structure HullTriangleWitness where
  u : ℚ × ℚ
  v : ℚ × ℚ
  w : ℚ × ℚ
  alpha : ℚ
  beta : ℚ
  gamma : ℚ

def triangleHullCheck (vertices : List (ℚ × ℚ)) (p : ℚ × ℚ)
    (t : HullTriangleWitness) : Bool := decide
  (t.u ∈ vertices ∧ t.v ∈ vertices ∧ t.w ∈ vertices ∧
   0 ≤ t.alpha ∧ 0 ≤ t.beta ∧ 0 ≤ t.gamma ∧
   t.alpha+t.beta+t.gamma = 1 ∧
   t.alpha*t.u.1+t.beta*t.v.1+t.gamma*t.w.1 = p.1 ∧
   t.alpha*t.u.2+t.beta*t.v.2+t.gamma*t.w.2 = p.2)

theorem triangleHullCheck_sound (vertices : List (ℚ × ℚ)) (p : ℚ × ℚ)
    (t : HullTriangleWitness) (hc : triangleHullCheck vertices p t = true) :
    realPoint p ∈ convexHull ℝ (realPoint '' {v | v ∈ vertices}) := by
  simp only [triangleHullCheck, decide_eq_true_eq] at hc
  rcases hc with ⟨hu,hv,hw,ha,hb,hg,hm,hx,hy⟩
  have ha' : 0 ≤ (t.alpha : ℝ) := by exact_mod_cast ha
  have hb' : 0 ≤ (t.beta : ℝ) := by exact_mod_cast hb
  have hg' : 0 ≤ (t.gamma : ℝ) := by exact_mod_cast hg
  have hm' : (t.alpha : ℝ)+t.beta+t.gamma = 1 := by exact_mod_cast hm
  have hx' : (t.alpha : ℝ)*(t.u.1 : ℝ)+t.beta*(t.v.1 : ℝ)+t.gamma*(t.w.1 : ℝ)
      = (p.1 : ℝ) := by exact_mod_cast hx
  have hy' : (t.alpha : ℝ)*(t.u.2 : ℝ)+t.beta*(t.v.2 : ℝ)+t.gamma*(t.w.2 : ℝ)
      = (p.2 : ℝ) := by exact_mod_cast hy
  apply mem_convexHull_of_exists_fintype
    (![t.alpha, t.beta, t.gamma] : Fin 3 → ℝ)
    (![realPoint t.u, realPoint t.v, realPoint t.w] : Fin 3 → ℝ × ℝ)
  · intro i
    fin_cases i <;> simp [ha',hb',hg']
  · simpa [Fin.sum_univ_succ, add_assoc] using hm'
  · intro i
    fin_cases i
    · exact ⟨t.u,hu,rfl⟩
    · exact ⟨t.v,hv,rfl⟩
    · exact ⟨t.w,hw,rfl⟩
  · ext
    · simpa [Fin.sum_univ_succ, realPoint, add_assoc] using hx'
    · simpa [Fin.sum_univ_succ, realPoint, add_assoc] using hy'

/-- Checking each source point gives containment of the entire source hull. -/
theorem triangleHullCheck_list_sound (source target : List (ℚ × ℚ))
    (witness : (ℚ × ℚ) → HullTriangleWitness)
    (hc : source.all (fun p => triangleHullCheck target p (witness p)) = true) :
    convexHull ℝ (realPoint '' {v | v ∈ source}) ⊆
      convexHull ℝ (realPoint '' {v | v ∈ target}) := by
  apply convexHull_min
  · rintro _ ⟨p,hp,rfl⟩
    exact triangleHullCheck_sound target p (witness p) ((List.all_eq_true.mp hc) p hp)
  · exact convex_convexHull ℝ _

end Sq17.Propagation

end

/- Sq17Lean.CellCoverCertificate -/
section


/-! A finite rational certificate for pointwise closed vertical-slab coverage.
The supplied target polygons need not form a disjoint partition. -/
namespace Sq17.CellCover
open Sq17.Propagation

structure BandCertificate where
  owner : Fin 24
  lowerLeft : HullTriangleWitness
  lowerRight : HullTriangleWitness
  upperLeft : HullTriangleWitness
  upperRight : HullTriangleWitness

private def zeroTriangle : HullTriangleWitness := ⟨(0,0),(0,0),(0,0),1,0,0⟩
private def zeroBand : BandCertificate := ⟨0,zeroTriangle,zeroTriangle,zeroTriangle,zeroTriangle⟩

structure SlabCertificate where
  left : ℚ
  right : ℚ
  levels : List (ℚ × ℚ)
  bands : List BandCertificate

def SlabCertificate.count (s : SlabCertificate) : ℕ := s.levels.length - 1

def SlabCertificate.level (s : SlabCertificate) (j : ℕ) : ℚ × ℚ :=
  s.levels.getD j (0,0)

def SlabCertificate.band (s : SlabCertificate) (j : ℕ) : BandCertificate :=
  s.bands.getD j zeroBand

def BandCertificate.check (b : BandCertificate) (V : Fin 24 → List (ℚ × ℚ))
    (left right : ℚ) (lo hi : ℚ × ℚ) : Bool :=
  triangleHullCheck (V b.owner) (left,lo.1) b.lowerLeft &&
  triangleHullCheck (V b.owner) (right,lo.2) b.lowerRight &&
  triangleHullCheck (V b.owner) (left,hi.1) b.upperLeft &&
  triangleHullCheck (V b.owner) (right,hi.2) b.upperRight

def SlabCertificate.check (s : SlabCertificate) (V : Fin 24 → List (ℚ × ℚ))
    (bottom top : ℚ) : Bool :=
  decide (s.left < s.right ∧ 0 < s.count ∧ s.bands.length = s.count ∧
    s.level 0 = (bottom,bottom) ∧ s.level s.count = (top,top)) &&
  (List.range s.count).all (fun j =>
    (s.band j).check V s.left s.right (s.level j) (s.level (j+1)))

def polygon (V : Fin 24 → List (ℚ × ℚ)) (i : Fin 24) : Set (ℝ × ℝ) :=
  convexHull ℝ (realPoint '' {v | v ∈ V i})

theorem BandCertificate.check_sound (b : BandCertificate) (V : Fin 24 → List (ℚ × ℚ))
    (left right : ℚ) (lo hi : ℚ × ℚ)
    (hc : b.check V left right lo hi = true)
    (x y : ℝ) (hw : (left : ℝ) < right) (hx0 : (left : ℝ) ≤ x) (hx1 : x ≤ right)
    (hy0 : blend lo.1 lo.2 ((x-left)/(right-left)) ≤ y)
    (hy1 : y ≤ blend hi.1 hi.2 ((x-left)/(right-left))) :
    (x,y) ∈ polygon V b.owner := by
  simp only [BandCertificate.check, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨hll,hlr⟩,hhl⟩,hhr⟩
  exact trapezoid_mem (convex_convexHull ℝ _) left right lo.1 lo.2 hi.1 hi.2 x y
    hw hx0 hx1 (triangleHullCheck_sound _ _ _ hll)
    (triangleHullCheck_sound _ _ _ hlr) (triangleHullCheck_sound _ _ _ hhl)
    (triangleHullCheck_sound _ _ _ hhr) hy0 hy1

/-- Every point of the whole closed slab belongs to a certified target hull.
In particular, neither shared horizontal edges nor vertical slab boundaries
are discarded by the finite checking rules. -/
theorem SlabCertificate.check_sound (s : SlabCertificate)
    (V : Fin 24 → List (ℚ × ℚ)) (bottom top : ℚ)
    (hc : s.check V bottom top = true) (x y : ℝ)
    (hx0 : (s.left : ℝ) ≤ x) (hx1 : x ≤ s.right)
    (hy0 : (bottom : ℝ) ≤ y) (hy1 : y ≤ top) :
    ∃ i : Fin 24, (x,y) ∈ polygon V i := by
  simp only [SlabCertificate.check, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hc
  rcases hc with ⟨⟨hw,hn,_hlen,hfirst,hlast⟩,hbands⟩
  let f : ℕ → ℝ := fun j => blend (s.level j).1 (s.level j).2
    ((x-s.left)/(s.right-s.left))
  have hf0 : f 0 = bottom := by dsimp [f]; rw [hfirst]; dsimp [blend]; ring
  have hfn : f s.count = top := by dsimp [f]; rw [hlast]; dsimp [blend]; ring
  obtain ⟨j,hj,hlo,hhi⟩ := interval_chain_cover s.count hn f y
    (by rwa [hf0]) (by rwa [hfn])
  refine ⟨(s.band j).owner, ?_⟩
  apply BandCertificate.check_sound _ _ _ _ _ _ (hbands j hj) x y _ hx0 hx1 hlo hhi
  exact_mod_cast hw

end Sq17.CellCover

end

/- Sq17Lean.PropagationHalfplaneCover -/
section

/-! A strict half-plane portion of a convex hull is covered by retained source
points and all crossing intersections. For a finite source this is finite. -/
namespace Sq17.Propagation
open scoped BigOperators

def clipCandidates (s : Set (ℝ × ℝ)) (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (q : ℝ) :
    Set (ℝ × ℝ) :=
  (s ∩ {u | f u ≤ q}) ∪ {z | ∃ u ∈ s, ∃ v ∈ s,
    f u ≤ q ∧ q < f v ∧ z = cutPoint (f u-q) (f v-q) u v}

/-- Whole-hull coverage, including a cut through an edge or vertex, independent
of edge order or polygon orientation. -/
theorem closed_halfplane_hull_coverage
    (s : Set (ℝ × ℝ)) (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (q : ℝ)
    (x : ℝ × ℝ) (hx : x ∈ convexHull ℝ s) (hcut : f x ≤ q) :
    x ∈ convexHull ℝ (clipCandidates s f q) := by
  classical
  rcases mem_convexHull_iff_exists_fintype.mp hx with ⟨K, _, w, z, hw, hm, hz, hx⟩
  let a : K → ℝ := fun i => f (z i)-q
  let I := {i : K // a i ≤ 0}
  let J := {i : K // ¬a i ≤ 0}
  have hmass : (∑ i : I, w i) + (∑ j : J, w j) = 1 :=
    (Fintype.sum_subtype_add_sum_subtype (fun i => a i ≤ 0) w).trans hm
  have hform : (∑ i, w i*a i) = f x-q := by
    rw [← hx, map_sum]
    simp only [a, mul_sub, map_smul, smul_eq_mul, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hm, one_mul]
  have hstrict : (∑ i : I, w i*a i) + (∑ j : J, w j*a j) ≤ 0 := by
    rw [Fintype.sum_subtype_add_sum_subtype (fun i => a i ≤ 0) (fun i => w i*a i)]
    rw [hform]
    linarith
  have hc := split_clip_mem_hull (fun i : I => w i) (fun i : I => a i)
    (fun i : I => z i) (fun j : J => w j) (fun j : J => a j) (fun j : J => z j)
    (fun i => hw i) (fun j => hw j) (fun i => i.property)
    (fun j => lt_of_not_ge j.property) hmass hstrict
  have heq : (∑ i : I, w i • z i) + (∑ j : J, w j • z j) = x :=
    (Fintype.sum_subtype_add_sum_subtype (fun i => a i ≤ 0)
      (fun i => w i • z i)).trans hx
  rw [heq] at hc
  apply convexHull_mono (s := Set.range (fun i : I => z i) ∪
    Set.range (fun ij : I × J => cutPoint (a ij.1) (a ij.2) (z ij.1) (z ij.2))) ?_ hc
  intro y hy
  rcases hy with ⟨i, rfl⟩ | ⟨⟨i,j⟩, rfl⟩
  · exact Or.inl ⟨hz i, sub_nonpos.mp i.property⟩
  · exact Or.inr ⟨z i, hz i, z j, hz j, sub_nonpos.mp i.property,
      sub_pos.mp (lt_of_not_ge j.property), rfl⟩

/-- Strict removal is an immediate special case of closed coverage. -/
theorem strict_halfplane_hull_coverage
    (s : Set (ℝ × ℝ)) (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (q : ℝ)
    (x : ℝ × ℝ) (hx : x ∈ convexHull ℝ s) (hcut : f x < q) :
    x ∈ convexHull ℝ (clipCandidates s f q) :=
  closed_halfplane_hull_coverage s f q x hx hcut.le

end Sq17.Propagation

end

/- Sq17Lean.PropagationPolygonCollision -/
section



/-! Finite strict-overlap witnesses extend to whole pairs of convex polygons.
Together with checked angle rows, this rules out every placement in the product
of the two polygons. Polygon coverage and trace-state transitions are separate
obligations; this module does not yet check an entire propagation trace. -/
namespace Sq17.Propagation

private theorem abs_combo_lt (x y r a b : ℝ) (hx : |x| < r) (hy : |y| < r)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) : |a*x+b*y| < r := by
  calc
    |a*x+b*y| ≤ |a*x|+|b*y| := abs_add_le _ _
    _ = a*|x|+b*|y| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    _ < a*r+b*r := add_lt_add (mul_lt_mul_of_pos_left hx ha) (mul_lt_mul_of_pos_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

theorem coreOpen_combo (x y p q : ℝ × ℝ) (c s h a b : ℝ)
    (hp : p ∈ coreOpen x.1 x.2 c s h) (hq : q ∈ coreOpen y.1 y.2 c s h)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    a • p + b • q ∈ coreOpen (a*x.1+b*y.1) (a*x.2+b*y.2) c s h := by
  rcases hp with ⟨hp₁, hp₂⟩
  rcases hq with ⟨hq₁, hq₂⟩
  change |(a*p.1+b*q.1-(a*x.1+b*y.1))*c +
      (a*p.2+b*q.2-(a*x.2+b*y.2))*s| < h*(c^2+s^2)/2 ∧
    |(a*p.2+b*q.2-(a*x.2+b*y.2))*c -
      (a*p.1+b*q.1-(a*x.1+b*y.1))*s| < h*(c^2+s^2)/2
  constructor
  · convert abs_combo_lt _ _ _ a b hp₁ hq₁ ha hb hab using 1
    congr 1
    ring
  · convert abs_combo_lt _ _ _ a b hp₂ hq₂ ha hb hab using 1
    congr 1
    ring

def collisionRegion (c s h e f k : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {xy | ∃ p, p ∈ coreOpen xy.1.1 xy.1.2 c s h ∧
             p ∈ coreOpen xy.2.1 xy.2.2 e f k}

/-- Mixing the centers and their respective witnesses preserves strict overlap.
The witness is allowed to vary with the center pair. -/
theorem collisionRegion_convex (c s h e f k : ℝ) :
    Convex ℝ (collisionRegion c s h e f k) := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨p, hpx, hpy⟩
  rcases hy with ⟨q, hqx, hqy⟩
  exact ⟨a • p + b • q,
    coreOpen_combo x.1 y.1 p q c s h a b hpx hqx ha hb hab,
    coreOpen_combo x.2 y.2 p q e f k a b hpy hqy ha hb hab⟩

theorem rationalCoreWitness_mem_coreOpen (cx cy c s h : ℚ) (p : ℚ × ℚ)
    (hw : rationalCoreWitness cx cy c s h p = true) :
    realPoint p ∈ coreOpen cx cy c s h := by
  have hq : 0 < h ∧ 0 < c^2+s^2 ∧
      |(p.1-cx)*c+(p.2-cy)*s| < h*(c^2+s^2)/2 ∧
      |(p.2-cy)*c-(p.1-cx)*s| < h*(c^2+s^2)/2 := by
    simpa only [rationalCoreWitness, decide_eq_true_eq] using hw
  change |((p.1 : ℝ)-(cx : ℝ))*(c : ℝ)+((p.2 : ℝ)-(cy : ℝ))*(s : ℝ)| <
      (h : ℝ)*((c : ℝ)^2+(s : ℝ)^2)/2 ∧
    |((p.2 : ℝ)-(cy : ℝ))*(c : ℝ)-((p.1 : ℝ)-(cx : ℝ))*(s : ℝ)| <
      (h : ℝ)*((c : ℝ)^2+(s : ℝ)^2)/2
  exact_mod_cast hq.2.2

/-- The untrusted witness supplier is queried only on the finite vertex pairs.
Every pair is checked, including pairs involving boundary vertices. -/
def rationalPolygonCollision (V W : List (ℚ × ℚ)) (c s h e f k : ℚ)
    (witness : (ℚ × ℚ) → (ℚ × ℚ) → (ℚ × ℚ)) : Bool :=
  decide (0 < h ∧ 0 < c^2+s^2 ∧ 0 < k ∧ 0 < e^2+f^2) &&
    V.all (fun v => W.all (fun w =>
      rationalCollision v.1 v.2 c s h w.1 w.2 e f k (witness v w)))

theorem rationalPolygonCollision_centers (V W : List (ℚ × ℚ)) (c s h e f k : ℚ)
    (witness : (ℚ × ℚ) → (ℚ × ℚ) → (ℚ × ℚ))
    (hc : rationalPolygonCollision V W c s h e f k witness = true)
    (x y : ℝ × ℝ) (hx : x ∈ convexHull ℝ (realPoint '' {p | p ∈ V}))
    (hy : y ∈ convexHull ℝ (realPoint '' {p | p ∈ W})) :
    (x, y) ∈ collisionRegion c s h e f k := by
  have hall : ∀ v ∈ V, ∀ w ∈ W,
      rationalCollision v.1 v.2 c s h w.1 w.2 e f k (witness v w) = true := by
    have hb := (Bool.and_eq_true_iff.mp hc).2
    simpa only [List.all_eq_true] using hb
  have hv : (realPoint '' {p | p ∈ V}) ×ˢ (realPoint '' {p | p ∈ W}) ⊆
      collisionRegion (c : ℝ) s h e f k := by
    rintro ⟨v,w⟩ ⟨⟨v', hv', rfl⟩, ⟨w', hw', rfl⟩⟩
    have hp := Bool.and_eq_true_iff.mp (hall v' hv' w' hw')
    exact ⟨realPoint (witness v' w'),
      rationalCoreWitness_mem_coreOpen _ _ _ _ _ _ hp.1,
      rationalCoreWitness_mem_coreOpen _ _ _ _ _ _ hp.2⟩
  exact convexHull_min hv (collisionRegion_convex c s h e f k)
    (mk_mem_convexHull_prod hx hy)

/-- Checked rational vertex witnesses and checked angle rows imply genuine
square-interior overlap for every center pair in the two convex hulls, and every
angle pair in the two closed rows. No normalization assumption is needed. -/
theorem rationalPolygonCollision_sound (V W : List (ℚ × ℚ))
    (r t : CoreRowCertificate) (nr nt : ℕ)
    (witness : (ℚ × ℚ) → (ℚ × ℚ) → (ℚ × ℚ))
    (hr : r.check nr = true) (ht : t.check nt = true)
    (hc : rationalPolygonCollision V W r.c r.s r.side t.c t.s t.side witness = true)
    (x y : ℝ × ℝ) (hx : x ∈ convexHull ℝ (realPoint '' {p | p ∈ V}))
    (hy : y ∈ convexHull ℝ (realPoint '' {p | p ∈ W}))
    (θ φ : ℝ) (hθ : θ ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ))
    (hφ : φ ∈ Set.Icc (t.lo : ℝ) (t.hi : ℝ)) :
    ¬ Disjoint (interior (Sq17.sq x.1 x.2 (Real.cos θ) (Real.sin θ)))
      (interior (Sq17.sq y.1 y.2 (Real.cos φ) (Real.sin φ))) := by
  have hpos : (0 : ℚ) < r.side ∧ 0 < r.c^2+r.s^2 ∧
      0 < t.side ∧ 0 < t.c^2+t.s^2 := by
    have hp := (Bool.and_eq_true_iff.mp hc).1
    simpa only [decide_eq_true_eq] using hp
  have hposR : (0 : ℝ) < r.side ∧ 0 < (r.c : ℝ)^2+(r.s : ℝ)^2 ∧
      0 < (t.side : ℝ) ∧ 0 < (t.c : ℝ)^2+(t.s : ℝ)^2 := by exact_mod_cast hpos
  rcases rationalPolygonCollision_centers V W r.c r.s r.side t.c t.s t.side
      witness hc x y hx hy with ⟨p, hp, hq⟩
  apply Set.not_disjoint_iff.mpr
  refine ⟨p, ?_, ?_⟩
  · exact interior_mono (r.check_sound nr hr x.1 x.2 θ hθ)
      (coreOpen_subset_interior x.1 x.2 r.c r.s r.side hposR.1 hposR.2.1 hp)
  · exact interior_mono (t.check_sound nt ht y.1 y.2 φ hφ)
      (coreOpen_subset_interior y.1 y.2 t.c t.s t.side hposR.2.2.1 hposR.2.2.2 hq)

end Sq17.Propagation

end

/- Sq17Lean.PropagationWall -/
section


/-! Wall exclusion from a checked inner core. These certificates may be weaker
than the trace checker's angle-specific wall rule; coverage and translation of
actual wall records remain separate obligations. All comparisons are strict
on the excluded side, so legal boundary contact is preserved. -/
namespace Sq17.Propagation

def containerBox (L : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ L}

/-- Four corners of an inner core supply necessary bounds on its center.
No normalization or sign assumption on the rational core direction is needed. -/
theorem core_center_bounds (cx cy c s h L : ℝ)
    (hf : core cx cy c s h ⊆ containerBox L) :
    h*(c+s)/2 ≤ cx ∧ cx ≤ L-h*(c+s)/2 ∧
    h*(c+s)/2 ≤ cy ∧ cy ≤ L-h*(c+s)/2 := by
  have hl := hf (show corePoint cx cy c s h (-1) 1 ∈ core cx cy c s h from
    ⟨-1, 1, by norm_num, by norm_num, rfl⟩)
  have hr := hf (show corePoint cx cy c s h 1 (-1) ∈ core cx cy c s h from
    ⟨1, -1, by norm_num, by norm_num, rfl⟩)
  have hb := hf (show corePoint cx cy c s h (-1) (-1) ∈ core cx cy c s h from
    ⟨-1, -1, by norm_num, by norm_num, rfl⟩)
  have ht := hf (show corePoint cx cy c s h 1 1 ∈ core cx cy c s h from
    ⟨1, 1, by norm_num, by norm_num, rfl⟩)
  change 0 ≤ (corePoint cx cy c s h (-1) 1).1 ∧ _ at hl
  change _ ∧ (corePoint cx cy c s h 1 (-1)).1 ≤ L ∧ _ at hr
  change _ ∧ _ ∧ 0 ≤ (corePoint cx cy c s h (-1) (-1)).2 ∧ _ at hb
  change _ ∧ _ ∧ _ ∧ (corePoint cx cy c s h 1 1).2 ≤ L at ht
  dsimp [corePoint] at hl hr hb ht
  exact ⟨by linarith [hl.1], by linarith [hr.2.1],
    by linarith [hb.2.2.1], by linarith [ht.2.2.2]⟩

def rationalWallCheck (V : List (ℚ × ℚ)) (r : CoreRowCertificate)
    (L : ℚ) (n : ℕ) : Bool :=
  let d := r.side*(r.c+r.s)/2
  r.check n && (rationalHalfPlane V (-1) 0 (-d) ||
    rationalHalfPlane V 1 0 (L-d) ||
    rationalHalfPlane V 0 (-1) (-d) || rationalHalfPlane V 0 1 (L-d))

theorem rationalWallCheck_sound (V : List (ℚ × ℚ)) (r : CoreRowCertificate)
    (L : ℚ) (n : ℕ) (hc : rationalWallCheck V r L n = true)
    (x : ℝ × ℝ) (hx : x ∈ convexHull ℝ (realPoint '' {p | p ∈ V}))
    (θ : ℝ) (hθ : θ ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ)) :
    ¬ Sq17.sq x.1 x.2 (Real.cos θ) (Real.sin θ) ⊆ containerBox L := by
  intro hfit
  have hb := Bool.and_eq_true_iff.mp hc
  have bounds := core_center_bounds x.1 x.2 r.c r.s r.side L
    (Set.Subset.trans (r.check_sound n hb.1 x.1 x.2 θ hθ) hfit)
  have hw : rationalHalfPlane V (-1) 0 (-(r.side*(r.c+r.s)/2)) = true ∨
      rationalHalfPlane V 1 0 (L-r.side*(r.c+r.s)/2) = true ∨
      rationalHalfPlane V 0 (-1) (-(r.side*(r.c+r.s)/2)) = true ∨
      rationalHalfPlane V 0 1 (L-r.side*(r.c+r.s)/2) = true := by
    simpa only [Bool.or_eq_true, or_assoc] using hb.2
  rcases hw with hw | hw | hw | hw
  all_goals
    have hv := rationalHalfPlane_sound _ _ _ _ hw x hx
    push_cast at hv
    norm_num at hv
    linarith

end Sq17.Propagation

end

/- Sq17Lean.ExactCellCoverData -/
section

/-! Generated exact closed cover certificates from states/cells.txt.
Regenerate with capture/engine/export_lean_cell_cover.py. The generator is
untrusted: all inclusions and structural bindings below are kernel-checked. -/
namespace Sq17.ExactCells
open Sq17.CellCover Sq17.Propagation

def vertices : Fin 24 → List (ℚ × ℚ) := ![
  -- corner-SW
  [(1/2, 1/2), (129/100, 1/2), (129/100, 129/100), (1/2, 129/100)],
  -- corner-SE
  [(1693/500, 1/2), (522/125, 1/2), (522/125, 129/100), (1693/500, 129/100)],
  -- corner-NW
  [(1/2, 1693/500), (129/100, 1693/500), (129/100, 522/125), (1/2, 522/125)],
  -- corner-NE
  [(1693/500, 1693/500), (522/125, 1693/500), (522/125, 522/125), (1693/500, 522/125)],
  -- side-S0
  [(129/100, 1/2), (2993/1500, 1/2), (2993/1500, 1411/1000), (129/100, 1411/1000)],
  -- side-N0
  [(129/100, 653/200), (2993/1500, 653/200), (2993/1500, 522/125), (129/100, 522/125)],
  -- side-W0
  [(1/2, 129/100), (1411/1000, 129/100), (1411/1000, 2993/1500), (1/2, 2993/1500)],
  -- side-E0
  [(653/200, 129/100), (522/125, 129/100), (522/125, 2993/1500), (653/200, 2993/1500)],
  -- side-S1
  [(2993/1500, 1/2), (4021/1500, 1/2), (4021/1500, 143/100), (2993/1500, 143/100)],
  -- side-N1
  [(2993/1500, 1623/500), (4021/1500, 1623/500), (4021/1500, 522/125), (2993/1500, 522/125)],
  -- side-W1
  [(1/2, 2993/1500), (143/100, 2993/1500), (143/100, 4021/1500), (1/2, 4021/1500)],
  -- side-E1
  [(1623/500, 2993/1500), (522/125, 2993/1500), (522/125, 4021/1500), (1623/500, 4021/1500)],
  -- side-S2
  [(4021/1500, 1/2), (1693/500, 1/2), (1693/500, 1411/1000), (4021/1500, 1411/1000)],
  -- side-N2
  [(4021/1500, 653/200), (1693/500, 653/200), (1693/500, 522/125), (4021/1500, 522/125)],
  -- side-W2
  [(1/2, 4021/1500), (1411/1000, 4021/1500), (1411/1000, 1693/500), (1/2, 1693/500)],
  -- side-E2
  [(653/200, 4021/1500), (522/125, 4021/1500), (522/125, 1693/500), (653/200, 1693/500)],
  -- interior-SW
  [(1411/1000, 1411/1000), (91867/46000, 1411/1000), (39044849/19226000, 3707059/1922600), (1048947/519200, 1048947/519200), (3707059/1922600, 39044849/19226000), (1411/1000, 91867/46000)],
  -- interior-NW
  [(1411/1000, 123229/46000), (3707059/1922600, 50855927/19226000), (1048947/519200, 6894161/2596000), (39044849/19226000, 26415093/9613000), (91867/46000, 653/200), (1411/1000, 653/200)],
  -- interior-W
  [(143/100, 999/500), (1048947/519200, 1048947/519200), (1169/500, 1169/500), (1048947/519200, 6894161/2596000), (143/100, 1339/500)],
  -- interior-S
  [(999/500, 143/100), (1339/500, 143/100), (6894161/2596000, 1048947/519200), (1169/500, 1169/500), (1048947/519200, 1048947/519200)],
  -- interior-N
  [(999/500, 1623/500), (1048947/519200, 6894161/2596000), (1169/500, 1169/500), (6894161/2596000, 6894161/2596000), (1339/500, 1623/500)],
  -- interior-E
  [(1169/500, 1169/500), (6894161/2596000, 1048947/519200), (1623/500, 999/500), (1623/500, 1339/500), (6894161/2596000, 6894161/2596000)],
  -- interior-SE
  [(50855927/19226000, 3707059/1922600), (123229/46000, 1411/1000), (653/200, 1411/1000), (653/200, 91867/46000), (26415093/9613000, 39044849/19226000), (6894161/2596000, 1048947/519200)],
  -- interior-NE
  [(50855927/19226000, 26415093/9613000), (6894161/2596000, 6894161/2596000), (26415093/9613000, 50855927/19226000), (653/200, 123229/46000), (653/200, 653/200), (123229/46000, 653/200)]]

def xBreaks (j : ℕ) : ℚ :=
  ([1/2, 129/100, 1411/1000, 143/100, 3707059/1922600, 2993/1500, 91867/46000, 999/500, 22981/11500, 1048947/519200, 39044849/19226000, 1169/500, 50855927/19226000, 6894161/2596000, 30793/11500, 1339/500, 123229/46000, 4021/1500, 26415093/9613000, 1623/500, 653/200, 1693/500, 522/125] : List ℚ).getD j 0

private def tri (i : Fin 24) (a b c : ℕ) (α β γ : ℚ) : HullTriangleWitness :=
  ⟨(vertices i).getD a (0,0), (vertices i).getD b (0,0),
    (vertices i).getD c (0,0), α, β, γ⟩

def slabs : Fin 22 → SlabCertificate := ![
  -- slab 0
  ⟨1/2, 129/100,
    [(1/2, 1/2), (129/100, 129/100), (2993/1500, 2993/1500), (4021/1500, 4021/1500), (1693/500, 1693/500), (522/125, 522/125)],
    [
      ⟨0, tri 0 0 0 0 (1) (0) (0),
        tri 0 1 1 1 (1) (0) (0),
        tri 0 3 3 3 (1) (0) (0),
        tri 0 2 2 2 (1) (0) (0)⟩,
      ⟨6, tri 6 0 0 0 (1) (0) (0),
        tri 6 0 1 2 (121/911) (790/911) (0),
        tri 6 3 3 3 (1) (0) (0),
        tri 6 0 2 3 (0) (790/911) (121/911)⟩,
      ⟨10, tri 10 0 0 0 (1) (0) (0),
        tri 10 0 1 2 (14/93) (79/93) (0),
        tri 10 3 3 3 (1) (0) (0),
        tri 10 0 2 3 (0) (79/93) (14/93)⟩,
      ⟨14, tri 14 0 0 0 (1) (0) (0),
        tri 14 0 1 2 (121/911) (790/911) (0),
        tri 14 3 3 3 (1) (0) (0),
        tri 14 0 2 3 (0) (790/911) (121/911)⟩,
      ⟨2, tri 2 0 0 0 (1) (0) (0),
        tri 2 1 1 1 (1) (0) (0),
        tri 2 3 3 3 (1) (0) (0),
        tri 2 2 2 2 (1) (0) (0)⟩]⟩,
  -- slab 1
  ⟨129/100, 1411/1000,
    [(1/2, 1/2), (1411/1000, 1411/1000), (2993/1500, 2993/1500), (4021/1500, 4021/1500), (1693/500, 1693/500), (522/125, 522/125)],
    [
      ⟨4, tri 4 0 0 0 (1) (0) (0),
        tri 4 0 1 2 (1753/2116) (363/2116) (0),
        tri 4 3 3 3 (1) (0) (0),
        tri 4 0 2 3 (0) (363/2116) (1753/2116)⟩,
      ⟨6, tri 6 0 1 2 (121/911) (1340947/1927676) (363/2116),
        tri 6 0 1 2 (0) (1753/2116) (363/2116),
        tri 6 0 2 3 (0) (790/911) (121/911),
        tri 6 2 2 2 (1) (0) (0)⟩,
      ⟨10, tri 10 0 1 2 (14/93) (79/93) (0),
        tri 10 0 1 2 (19/930) (911/930) (0),
        tri 10 0 2 3 (0) (79/93) (14/93),
        tri 10 0 2 3 (0) (911/930) (19/930)⟩,
      ⟨14, tri 14 0 1 2 (121/911) (790/911) (0),
        tri 14 1 1 1 (1) (0) (0),
        tri 14 0 2 3 (0) (790/911) (121/911),
        tri 14 2 2 2 (1) (0) (0)⟩,
      ⟨5, tri 5 0 1 3 (790/911) (0) (121/911),
        tri 5 0 1 2 (1753/2116) (74657/1927676) (121/911),
        tri 5 3 3 3 (1) (0) (0),
        tri 5 0 2 3 (0) (363/2116) (1753/2116)⟩]⟩,
  -- slab 2
  ⟨1411/1000, 143/100,
    [(1/2, 1/2), (1411/1000, 1411/1000), (91867/46000, 22981/11500), (4021/1500, 4021/1500), (653/200, 653/200), (522/125, 522/125)],
    [
      ⟨4, tri 4 0 1 2 (1753/2116) (363/2116) (0),
        tri 4 0 1 2 (424/529) (105/529) (0),
        tri 4 0 2 3 (0) (363/2116) (1753/2116),
        tri 4 0 2 3 (0) (105/529) (424/529)⟩,
      ⟨16, tri 16 0 0 0 (1) (0) (0),
        tri 16 0 1 2 (1373/1419) (46/1419) (0),
        tri 16 5 5 5 (1) (0) (0),
        tri 16 0 4 5 (0) (182647/4971352) (4788705/4971352)⟩,
      ⟨10, tri 10 0 1 2 (19/930) (42965443/43977840) (245/94576),
        tri 10 0 1 2 (0) (5885/5911) (26/5911),
        tri 10 0 2 3 (0) (911/930) (19/930),
        tri 10 2 2 2 (1) (0) (0)⟩,
      ⟨17, tri 17 0 1 5 (80638/80883) (0) (245/80883),
        tri 17 0 1 3 (707938643/730788744) (1783688237509/480922084980232) (7998016/290216073),
        tri 17 5 5 5 (1) (0) (0),
        tri 17 0 4 5 (0) (46/1419) (1373/1419)⟩,
      ⟨5, tri 5 0 1 2 (1753/2116) (363/2116) (0),
        tri 5 0 1 2 (424/529) (105/529) (0),
        tri 5 0 2 3 (0) (363/2116) (1753/2116),
        tri 5 0 2 3 (0) (105/529) (424/529)⟩]⟩,
  -- slab 3
  ⟨143/100, 3707059/1922600,
    [(1/2, 1/2), (1411/1000, 1411/1000), (22981/11500, 39044849/19226000), (1339/500, 7834706935567/2946297983000), (653/200, 653/200), (522/125, 522/125)],
    [
      ⟨4, tri 4 0 1 2 (424/529) (105/529) (0),
        tri 4 0 1 2 (1937533/20341108) (18403575/20341108) (0),
        tri 4 0 2 3 (0) (105/529) (424/529),
        tri 4 0 2 3 (0) (18403575/20341108) (1937533/20341108)⟩,
      ⟨16, tri 16 0 1 2 (1373/1419) (46/1419) (0),
        tri 16 0 1 2 (30493901/259176093) (228682192/259176093) (0),
        tri 16 0 4 5 (0) (182647/4971352) (4788705/4971352),
        tri 16 4 4 4 (1) (0) (0)⟩,
      ⟨18, tri 18 0 1 4 (1954/1955) (0) (1/1955),
        tri 18 0 1 2 (1974259/10920368) (435332665427/562885590899) (412649744885/9006169454384),
        tri 18 4 4 4 (1) (0) (0),
        tri 18 0 3 4 (0) (2486295636/2946297983) (460002347/2946297983)⟩,
      ⟨17, tri 17 0 1 2 (4807345/4971352) (117302219141/9814736428168) (41536/1974259),
        tri 17 0 1 2 (2211389982838715/14647084370383016) (2843172481/1523674645832) (2495973524/2946297983),
        tri 17 0 4 5 (0) (46/1419) (1373/1419),
        tri 17 0 4 5 (0) (228682192/259176093) (30493901/259176093)⟩,
      ⟨5, tri 5 0 1 2 (424/529) (105/529) (0),
        tri 5 0 1 2 (1937533/20341108) (18403575/20341108) (0),
        tri 5 0 2 3 (0) (105/529) (424/529),
        tri 5 0 2 3 (0) (18403575/20341108) (1937533/20341108)⟩]⟩,
  -- slab 4
  ⟨3707059/1922600, 2993/1500,
    [(1/2, 1/2), (1411/1000, 1411/1000), (39044849/19226000, 14141929/6990000), (7834706935567/2946297983000, 2035583213/766227500), (653/200, 653/200), (522/125, 522/125)],
    [
      ⟨4, tri 4 0 1 2 (1937533/20341108) (18403575/20341108) (0),
        tri 4 1 1 1 (1) (0) (0),
        tri 4 0 2 3 (0) (18403575/20341108) (1937533/20341108),
        tri 4 2 2 2 (1) (0) (0)⟩,
      ⟨16, tri 16 0 1 2 (30493901/259176093) (228682192/259176093) (0),
        tri 16 0 1 2 (245/80883) (80638/80883) (0),
        tri 16 4 4 4 (1) (0) (0),
        tri 16 0 3 4 (0) (5029835668/6900035205) (1870199537/6900035205)⟩,
      ⟨18, tri 18 0 1 2 (1974259/10920368) (435332665427/562885590899) (412649744885/9006169454384),
        tri 18 0 1 2 (194549/3970320) (249129683/265432435) (31644871/2548151376),
        tri 18 0 3 4 (0) (2486295636/2946297983) (460002347/2946297983),
        tri 18 0 3 4 (0) (4402816/4597365) (194549/4597365)⟩,
      ⟨17, tri 17 0 1 2 (2211389982838715/14647084370383016) (2843172481/1523674645832) (2495973524/2946297983),
        tri 17 0 1 2 (187052832481/4571023937496) (22821029431662409/45121925739084577320) (2900126633536/3025463075845),
        tri 17 0 4 5 (0) (228682192/259176093) (30493901/259176093),
        tri 17 0 4 5 (0) (80638/80883) (245/80883)⟩,
      ⟨5, tri 5 0 1 2 (1937533/20341108) (18403575/20341108) (0),
        tri 5 1 1 1 (1) (0) (0),
        tri 5 0 2 3 (0) (18403575/20341108) (1937533/20341108),
        tri 5 2 2 2 (1) (0) (0)⟩]⟩,
  -- slab 5
  ⟨2993/1500, 91867/46000,
    [(1/2, 1/2), (143/100, 143/100), (14141929/6990000, 54205297/26795000), (2035583213/766227500, 187268924891/70492930000), (653/200, 653/200), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 0 0 (1) (0) (0),
        tri 8 0 1 2 (94331/94576) (245/94576) (0),
        tri 8 3 3 3 (1) (0) (0),
        tri 8 0 2 3 (0) (245/94576) (94331/94576)⟩,
      ⟨16, tri 16 0 1 2 (416/80883) (385256744083/402097863816) (182647/4971352),
        tri 16 0 1 2 (1/473) (2260086113/2351449496) (182647/4971352),
        tri 16 0 3 4 (0) (5029835668/6900035205) (1870199537/6900035205),
        tri 16 0 3 4 (0) (39581083498/52900269905) (13319186407/52900269905)⟩,
      ⟨18, tri 18 0 1 2 (194549/3970320) (249129683/265432435) (31644871/2548151376),
        tri 18 0 1 2 (1385539/30439120) (1479454219573/1568971123285) (57919686817/5020707594512),
        tri 18 0 3 4 (0) (4402816/4597365) (194549/4597365),
        tri 18 0 3 4 (0) (33860926/35246465) (1385539/35246465)⟩,
      ⟨17, tri 17 0 1 2 (187052832481/4571023937496) (22821029431662409/45121925739084577320) (2900126633536/3025463075845),
        tri 17 0 1 2 (57919686817/1523674645832) (162526799406401999/345934763999648426120) (66907787651738/69585650744435),
        tri 17 0 4 5 (0) (80638/80883) (245/80883),
        tri 17 4 4 4 (1) (0) (0)⟩,
      ⟨9, tri 9 0 1 3 (911/930) (0) (19/930),
        tri 9 0 1 3 (42965443/43977840) (245/94576) (19/930),
        tri 9 3 3 3 (1) (0) (0),
        tri 9 0 2 3 (0) (245/94576) (94331/94576)⟩]⟩,
  -- slab 6
  ⟨91867/46000, 999/500,
    [(1/2, 1/2), (143/100, 143/100), (54205297/26795000, 4713267/2330000), (187268924891/70492930000, 2035505977/766227500), (653/200, 4877/1500), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 1 2 (94331/94576) (245/94576) (0),
        tri 8 0 1 2 (256/257) (1/257) (0),
        tri 8 0 2 3 (0) (245/94576) (94331/94576),
        tri 8 0 2 3 (0) (1/257) (256/257)⟩,
      ⟨16, tri 16 0 1 2 (1/473) (2260086113/2351449496) (182647/4971352),
        tri 16 0 1 2 (16/26961) (129028733873/134032621272) (182647/4971352),
        tri 16 0 3 4 (0) (39581083498/52900269905) (13319186407/52900269905),
        tri 16 0 3 4 (0) (1743159484/2300011735) (556852251/2300011735)⟩,
      ⟨18, tri 18 0 1 2 (1385539/30439120) (1479454219573/1568971123285) (57919686817/5020707594512),
        tri 18 0 1 2 (57927/1323440) (64473588179/68216135795) (2421522381/218291634544),
        tri 18 0 3 4 (0) (33860926/35246465) (1385539/35246465),
        tri 18 0 3 4 (0) (1474528/1532455) (57927/1532455)⟩,
      ⟨17, tri 17 0 1 2 (57919686817/1523674645832) (162526799406401999/345934763999648426120) (66907787651738/69585650744435),
        tri 17 0 1 2 (55695014763/1523674645832) (6794965648180707/15040641913028192440) (2913506230624/3025463075845),
        tri 17 4 4 4 (1) (0) (0),
        tri 17 0 3 4 (0) (394133/14914056) (14519923/14914056)⟩,
      ⟨9, tri 9 0 1 3 (42965443/43977840) (245/94576) (19/930),
        tri 9 0 1 3 (355064/358515) (1/257) (8/1395),
        tri 9 0 2 3 (0) (245/94576) (94331/94576),
        tri 9 0 2 3 (0) (1/257) (256/257)⟩]⟩,
  -- slab 7
  ⟨999/500, 22981/11500,
    [(1/2, 1/2), (143/100, 143/100), (4713267/2330000, 108403013/53590000), (2035505977/766227500, 46816405763/17623232500), (4877/1500, 1623/500), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 1 2 (256/257) (1/257) (0),
        tri 8 0 1 2 (5885/5911) (26/5911) (0),
        tri 8 0 2 3 (0) (1/257) (256/257),
        tri 8 0 2 3 (0) (26/5911) (5885/5911)⟩,
      ⟨16, tri 16 0 1 2 (16/26961) (129028733873/134032621272) (182647/4971352),
        tri 16 0 1 2 (0) (4788705/4971352) (182647/4971352),
        tri 16 0 3 4 (0) (1743159484/2300011735) (556852251/2300011735),
        tri 16 0 3 4 (0) (40292310916/52900269905) (12607958989/52900269905)⟩,
      ⟨18, tri 18 0 1 2 (57927/1323440) (64473588179/68216135795) (2421522381/218291634544),
        tri 18 0 1 2 (1311553/30439120) (1484234307061/1568971123285) (54826850059/5020707594512),
        tri 18 0 3 4 (0) (1474528/1532455) (57927/1532455),
        tri 18 0 3 4 (0) (33934912/35246465) (1311553/35246465)⟩,
      ⟨17, tri 17 0 1 2 (55695014763/1523674645832) (6794965648180707/15040641913028192440) (2913506230624/3025463075845),
        tri 17 0 1 2 (54826850059/1523674645832) (153848077421035973/345934763999648426120) (67050782095616/69585650744435),
        tri 17 0 3 4 (0) (394133/14914056) (14519923/14914056),
        tri 17 0 3 4 (0) (182647/4971352) (4788705/4971352)⟩,
      ⟨9, tri 9 0 1 3 (355064/358515) (1/257) (8/1395),
        tri 9 0 1 2 (5885/5911) (26/5911) (0),
        tri 9 0 2 3 (0) (1/257) (256/257),
        tri 9 0 2 3 (0) (26/5911) (5885/5911)⟩]⟩,
  -- slab 8
  ⟨22981/11500, 1048947/519200,
    [(1/2, 1/2), (143/100, 143/100), (191747867/133232100, 1048947/519200), (108403013/53590000, 1048947/519200), (46816405763/17623232500, 6894161/2596000), (1623/500, 11328371/3894000), (1623/500, 1623/500), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 1 2 (5885/5911) (26/5911) (0),
        tri 8 0 1 2 (20011/20768) (757/20768) (0),
        tri 8 0 2 3 (0) (26/5911) (5885/5911),
        tri 8 0 2 3 (0) (757/20768) (20011/20768)⟩,
      ⟨19, tri 19 0 1 2 (1954/1955) (1/1955) (0),
        tri 19 0 1 2 (1707353/1765280) (57927/1765280) (0),
        tri 19 0 1 4 (1311553/1332321) (0) (20768/1332321),
        tri 19 4 4 4 (1) (0) (0)⟩,
      ⟨16, tri 16 0 1 2 (12259640/11973568827) (814750822100535/862678628047016) (361196353007/6623436667992),
        tri 16 3 3 3 (1) (0) (0),
        tri 16 0 3 4 (0) (40292310916/52900269905) (12607958989/52900269905),
        tri 16 3 3 3 (1) (0) (0)⟩,
      ⟨18, tri 18 0 1 2 (1311553/30439120) (1484234307061/1568971123285) (54826850059/5020707594512),
        tri 18 1 1 1 (1) (0) (0),
        tri 18 0 3 4 (0) (33934912/35246465) (1311553/35246465),
        tri 18 3 3 3 (1) (0) (0)⟩,
      ⟨17, tri 17 0 1 2 (54826850059/1523674645832) (153848077421035973/345934763999648426120) (67050782095616/69585650744435),
        tri 17 2 2 2 (1) (0) (0),
        tri 17 0 3 4 (0) (182647/4971352) (4788705/4971352),
        tri 17 0 3 4 (0) (13319186407/19358444688) (6039258281/19358444688)⟩,
      ⟨20, tri 20 0 1 4 (1954/1955) (0) (1/1955),
        tri 20 0 1 2 (1974259/4423584) (183515723/351327738) (38120967031/1216062410464),
        tri 20 0 1 4 (1954/1955) (0) (1/1955),
        tri 20 0 1 4 (1707353/1765280) (0) (57927/1765280)⟩,
      ⟨9, tri 9 0 1 2 (5885/5911) (26/5911) (0),
        tri 9 0 1 2 (20011/20768) (757/20768) (0),
        tri 9 0 2 3 (0) (26/5911) (5885/5911),
        tri 9 0 2 3 (0) (757/20768) (20011/20768)⟩]⟩,
  -- slab 9
  ⟨1048947/519200, 39044849/19226000,
    [(1/2, 1/2), (143/100, 143/100), (1048947/519200, 39044849/19226000), (6894161/2596000, 50855927/19226000), (1623/500, 1623/500), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 1 2 (20011/20768) (757/20768) (0),
        tri 8 0 1 2 (37480945/39528656) (2047711/39528656) (0),
        tri 8 0 2 3 (0) (757/20768) (20011/20768),
        tri 8 0 2 3 (0) (2047711/39528656) (37480945/39528656)⟩,
      ⟨19, tri 19 0 1 2 (1707353/1765280) (57927/1765280) (0),
        tri 19 0 1 2 (12442379/13073680) (631301/13073680) (0),
        tri 19 4 4 4 (1) (0) (0),
        tri 19 0 3 4 (0) (262576447/7927966069) (7665389622/7927966069)⟩,
      ⟨18, tri 18 1 1 1 (1) (0) (0),
        tri 18 0 1 2 (0) (7665389622/7927966069) (262576447/7927966069),
        tri 18 3 3 3 (1) (0) (0),
        tri 18 0 2 3 (0) (262576447/7927966069) (7665389622/7927966069)⟩,
      ⟨20, tri 20 1 1 1 (1) (0) (0),
        tri 20 0 1 2 (0) (7665389622/7927966069) (262576447/7927966069),
        tri 20 0 1 4 (1707353/1765280) (0) (57927/1765280),
        tri 20 0 1 4 (12442379/13073680) (0) (631301/13073680)⟩,
      ⟨9, tri 9 0 1 2 (20011/20768) (757/20768) (0),
        tri 9 0 1 2 (37480945/39528656) (2047711/39528656) (0),
        tri 9 0 2 3 (0) (757/20768) (20011/20768),
        tri 9 0 2 3 (0) (2047711/39528656) (37480945/39528656)⟩]⟩,
  -- slab 10
  ⟨39044849/19226000, 1169/500,
    [(1/2, 1/2), (143/100, 143/100), (39044849/19226000, 1169/500), (50855927/19226000, 1169/500), (1623/500, 1623/500), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 1 2 (37480945/39528656) (2047711/39528656) (0),
        tri 8 0 1 2 (1/2) (1/2) (0),
        tri 8 0 2 3 (0) (2047711/39528656) (37480945/39528656),
        tri 8 0 2 3 (0) (1/2) (1/2)⟩,
      ⟨19, tri 19 0 1 2 (12442379/13073680) (631301/13073680) (0),
        tri 19 0 1 2 (1/2) (1/2) (0),
        tri 19 0 3 4 (0) (262576447/7927966069) (7665389622/7927966069),
        tri 19 3 3 3 (1) (0) (0)⟩,
      ⟨18, tri 18 0 1 2 (0) (7665389622/7927966069) (262576447/7927966069),
        tri 18 2 2 2 (1) (0) (0),
        tri 18 0 2 3 (0) (262576447/7927966069) (7665389622/7927966069),
        tri 18 2 2 2 (1) (0) (0)⟩,
      ⟨20, tri 20 0 1 2 (0) (7665389622/7927966069) (262576447/7927966069),
        tri 20 2 2 2 (1) (0) (0),
        tri 20 0 1 4 (12442379/13073680) (0) (631301/13073680),
        tri 20 0 1 4 (1/2) (0) (1/2)⟩,
      ⟨9, tri 9 0 1 2 (37480945/39528656) (2047711/39528656) (0),
        tri 9 0 1 2 (1/2) (1/2) (0),
        tri 9 0 2 3 (0) (2047711/39528656) (37480945/39528656),
        tri 9 0 2 3 (0) (1/2) (1/2)⟩]⟩,
  -- slab 11
  ⟨1169/500, 50855927/19226000,
    [(1/2, 1/2), (143/100, 143/100), (1169/500, 39044849/19226000), (1169/500, 50855927/19226000), (1623/500, 1623/500), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 1 2 (1/2) (1/2) (0),
        tri 8 0 1 2 (2047711/39528656) (37480945/39528656) (0),
        tri 8 0 2 3 (0) (1/2) (1/2),
        tri 8 0 2 3 (0) (37480945/39528656) (2047711/39528656)⟩,
      ⟨19, tri 19 0 1 2 (1/2) (1/2) (0),
        tri 19 0 1 2 (631301/13073680) (12442379/13073680) (0),
        tri 19 3 3 3 (1) (0) (0),
        tri 19 0 2 3 (0) (7665389622/7927966069) (262576447/7927966069)⟩,
      ⟨21, tri 21 0 0 0 (1) (0) (0),
        tri 21 0 1 2 (262576447/7927966069) (7665389622/7927966069) (0),
        tri 21 0 0 0 (1) (0) (0),
        tri 21 0 1 4 (262576447/7927966069) (0) (7665389622/7927966069)⟩,
      ⟨20, tri 20 2 2 2 (1) (0) (0),
        tri 20 0 2 3 (0) (262576447/7927966069) (7665389622/7927966069),
        tri 20 0 1 4 (1/2) (0) (1/2),
        tri 20 0 1 4 (631301/13073680) (0) (12442379/13073680)⟩,
      ⟨9, tri 9 0 1 2 (1/2) (1/2) (0),
        tri 9 0 1 2 (2047711/39528656) (37480945/39528656) (0),
        tri 9 0 2 3 (0) (1/2) (1/2),
        tri 9 0 2 3 (0) (37480945/39528656) (2047711/39528656)⟩]⟩,
  -- slab 12
  ⟨50855927/19226000, 6894161/2596000,
    [(1/2, 1/2), (143/100, 143/100), (39044849/19226000, 1048947/519200), (50855927/19226000, 6894161/2596000), (1623/500, 1623/500), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 1 2 (2047711/39528656) (37480945/39528656) (0),
        tri 8 0 1 2 (757/20768) (20011/20768) (0),
        tri 8 0 2 3 (0) (37480945/39528656) (2047711/39528656),
        tri 8 0 2 3 (0) (20011/20768) (757/20768)⟩,
      ⟨19, tri 19 0 1 2 (631301/13073680) (12442379/13073680) (0),
        tri 19 0 1 2 (57927/1765280) (1707353/1765280) (0),
        tri 19 0 2 3 (0) (7665389622/7927966069) (262576447/7927966069),
        tri 19 2 2 2 (1) (0) (0)⟩,
      ⟨21, tri 21 0 1 2 (262576447/7927966069) (7665389622/7927966069) (0),
        tri 21 1 1 1 (1) (0) (0),
        tri 21 0 1 4 (262576447/7927966069) (0) (7665389622/7927966069),
        tri 21 4 4 4 (1) (0) (0)⟩,
      ⟨20, tri 20 0 2 3 (0) (262576447/7927966069) (7665389622/7927966069),
        tri 20 3 3 3 (1) (0) (0),
        tri 20 0 1 4 (631301/13073680) (0) (12442379/13073680),
        tri 20 0 1 4 (57927/1765280) (0) (1707353/1765280)⟩,
      ⟨9, tri 9 0 1 2 (2047711/39528656) (37480945/39528656) (0),
        tri 9 0 1 2 (757/20768) (20011/20768) (0),
        tri 9 0 2 3 (0) (37480945/39528656) (2047711/39528656),
        tri 9 0 2 3 (0) (20011/20768) (757/20768)⟩]⟩,
  -- slab 13
  ⟨6894161/2596000, 30793/11500,
    [(1/2, 1/2), (143/100, 143/100), (1048947/519200, 191747867/133232100), (1048947/519200, 108403013/53590000), (6894161/2596000, 46816405763/17623232500), (11328371/3894000, 1623/500), (1623/500, 1623/500), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 1 2 (757/20768) (20011/20768) (0),
        tri 8 0 1 2 (26/5911) (5885/5911) (0),
        tri 8 0 2 3 (0) (20011/20768) (757/20768),
        tri 8 0 2 3 (0) (5885/5911) (26/5911)⟩,
      ⟨19, tri 19 0 1 2 (57927/1765280) (1707353/1765280) (0),
        tri 19 0 1 2 (1/1955) (1954/1955) (0),
        tri 19 2 2 2 (1) (0) (0),
        tri 19 0 1 2 (0) (1311553/1332321) (20768/1332321)⟩,
      ⟨22, tri 22 5 5 5 (1) (0) (0),
        tri 22 0 1 2 (361196353007/6623436667992) (814750822100535/862678628047016) (12259640/11973568827),
        tri 22 5 5 5 (1) (0) (0),
        tri 22 0 4 5 (0) (12607958989/52900269905) (40292310916/52900269905)⟩,
      ⟨21, tri 21 1 1 1 (1) (0) (0),
        tri 21 0 1 2 (54826850059/5020707594512) (1484234307061/1568971123285) (1311553/30439120),
        tri 21 4 4 4 (1) (0) (0),
        tri 21 0 3 4 (0) (1311553/35246465) (33934912/35246465)⟩,
      ⟨23, tri 23 1 1 1 (1) (0) (0),
        tri 23 0 1 2 (527050509617167/14362478313651384) (25880460267706561/35906195784128460) (17416218484757963/71812391568256920),
        tri 23 0 1 5 (13319186407/19358444688) (0) (6039258281/19358444688),
        tri 23 0 1 5 (182647/4971352) (0) (4788705/4971352)⟩,
      ⟨20, tri 20 0 3 4 (38120967031/2705212162400) (2623106/4597365) (3370757026427/8115636487200),
        tri 20 0 1 4 (1/1955) (0) (1954/1955),
        tri 20 0 1 4 (57927/1765280) (0) (1707353/1765280),
        tri 20 0 1 4 (1/1955) (0) (1954/1955)⟩,
      ⟨9, tri 9 0 1 2 (757/20768) (20011/20768) (0),
        tri 9 0 1 2 (26/5911) (5885/5911) (0),
        tri 9 0 2 3 (0) (20011/20768) (757/20768),
        tri 9 0 2 3 (0) (5885/5911) (26/5911)⟩]⟩,
  -- slab 14
  ⟨30793/11500, 1339/500,
    [(1/2, 1/2), (143/100, 143/100), (108403013/53590000, 4713267/2330000), (46816405763/17623232500, 2035505977/766227500), (1623/500, 4877/1500), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 1 2 (26/5911) (5885/5911) (0),
        tri 8 0 1 2 (1/257) (256/257) (0),
        tri 8 0 2 3 (0) (5885/5911) (26/5911),
        tri 8 0 2 3 (0) (256/257) (1/257)⟩,
      ⟨22, tri 22 0 1 2 (182647/4971352) (4788705/4971352) (0),
        tri 22 0 1 2 (182647/4971352) (129028733873/134032621272) (16/26961),
        tri 22 0 4 5 (0) (12607958989/52900269905) (40292310916/52900269905),
        tri 22 0 4 5 (0) (556852251/2300011735) (1743159484/2300011735)⟩,
      ⟨21, tri 21 0 1 2 (54826850059/5020707594512) (1484234307061/1568971123285) (1311553/30439120),
        tri 21 0 1 2 (2421522381/218291634544) (64473588179/68216135795) (57927/1323440),
        tri 21 0 3 4 (0) (1311553/35246465) (33934912/35246465),
        tri 21 0 3 4 (0) (57927/1532455) (1474528/1532455)⟩,
      ⟨23, tri 23 0 1 2 (527050509617167/14362478313651384) (25880460267706561/35906195784128460) (17416218484757963/71812391568256920),
        tri 23 0 1 2 (7759364882851/208151859618136) (372778349603693/520379649045340) (256405774469039/1040759298090680),
        tri 23 0 1 5 (182647/4971352) (0) (4788705/4971352),
        tri 23 0 1 5 (394133/14914056) (0) (14519923/14914056)⟩,
      ⟨9, tri 9 0 1 2 (26/5911) (5885/5911) (0),
        tri 9 0 1 2 (1/257) (355064/358515) (8/1395),
        tri 9 0 2 3 (0) (5885/5911) (26/5911),
        tri 9 0 2 3 (0) (256/257) (1/257)⟩]⟩,
  -- slab 15
  ⟨1339/500, 123229/46000,
    [(1/2, 1/2), (143/100, 143/100), (4713267/2330000, 54205297/26795000), (2035505977/766227500, 187268924891/70492930000), (4877/1500, 653/200), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 1 2 (1/257) (256/257) (0),
        tri 8 0 1 2 (245/94576) (94331/94576) (0),
        tri 8 0 2 3 (0) (256/257) (1/257),
        tri 8 0 2 3 (0) (94331/94576) (245/94576)⟩,
      ⟨22, tri 22 0 1 2 (182647/4971352) (129028733873/134032621272) (16/26961),
        tri 22 0 1 2 (182647/4971352) (2260086113/2351449496) (1/473),
        tri 22 0 4 5 (0) (556852251/2300011735) (1743159484/2300011735),
        tri 22 0 4 5 (0) (13319186407/52900269905) (39581083498/52900269905)⟩,
      ⟨21, tri 21 0 1 2 (2421522381/218291634544) (64473588179/68216135795) (57927/1323440),
        tri 21 0 1 2 (57919686817/5020707594512) (1479454219573/1568971123285) (1385539/30439120),
        tri 21 0 3 4 (0) (57927/1532455) (1474528/1532455),
        tri 21 0 3 4 (0) (1385539/35246465) (33860926/35246465)⟩,
      ⟨23, tri 23 0 1 2 (7759364882851/208151859618136) (372778349603693/520379649045340) (256405774469039/1040759298090680),
        tri 23 0 1 2 (556781949371821/14362478313651384) (25314898625959723/35906195784128460) (18398684569478369/71812391568256920),
        tri 23 0 1 5 (394133/14914056) (0) (14519923/14914056),
        tri 23 5 5 5 (1) (0) (0)⟩,
      ⟨9, tri 9 0 1 2 (1/257) (355064/358515) (8/1395),
        tri 9 0 1 2 (245/94576) (42965443/43977840) (19/930),
        tri 9 0 2 3 (0) (256/257) (1/257),
        tri 9 0 2 3 (0) (94331/94576) (245/94576)⟩]⟩,
  -- slab 16
  ⟨123229/46000, 4021/1500,
    [(1/2, 1/2), (143/100, 143/100), (54205297/26795000, 14141929/6990000), (187268924891/70492930000, 2035583213/766227500), (653/200, 653/200), (522/125, 522/125)],
    [
      ⟨8, tri 8 0 1 2 (245/94576) (94331/94576) (0),
        tri 8 1 1 1 (1) (0) (0),
        tri 8 0 2 3 (0) (94331/94576) (245/94576),
        tri 8 2 2 2 (1) (0) (0)⟩,
      ⟨22, tri 22 0 1 2 (182647/4971352) (2260086113/2351449496) (1/473),
        tri 22 0 1 2 (182647/4971352) (385256744083/402097863816) (416/80883),
        tri 22 0 4 5 (0) (13319186407/52900269905) (39581083498/52900269905),
        tri 22 0 4 5 (0) (1870199537/6900035205) (5029835668/6900035205)⟩,
      ⟨21, tri 21 0 1 2 (57919686817/5020707594512) (1479454219573/1568971123285) (1385539/30439120),
        tri 21 0 1 2 (31644871/2548151376) (249129683/265432435) (194549/3970320),
        tri 21 0 3 4 (0) (1385539/35246465) (33860926/35246465),
        tri 21 0 3 4 (0) (194549/4597365) (4402816/4597365)⟩,
      ⟨23, tri 23 0 1 2 (556781949371821/14362478313651384) (25314898625959723/35906195784128460) (18398684569478369/71812391568256920),
        tri 23 0 1 2 (78179951245211/1873366736563224) (3196251001381493/4683416841408060) (2583431923827079/9366833682816120),
        tri 23 5 5 5 (1) (0) (0),
        tri 23 0 4 5 (0) (245/80883) (80638/80883)⟩,
      ⟨9, tri 9 0 1 2 (245/94576) (42965443/43977840) (19/930),
        tri 9 0 1 2 (0) (911/930) (19/930),
        tri 9 0 2 3 (0) (94331/94576) (245/94576),
        tri 9 2 2 2 (1) (0) (0)⟩]⟩,
  -- slab 17
  ⟨4021/1500, 26415093/9613000,
    [(1/2, 1/2), (1411/1000, 1411/1000), (14141929/6990000, 39044849/19226000), (2035583213/766227500, 7834706935567/2946297983000), (653/200, 653/200), (522/125, 522/125)],
    [
      ⟨12, tri 12 0 0 0 (1) (0) (0),
        tri 12 0 1 2 (18403575/20341108) (1937533/20341108) (0),
        tri 12 3 3 3 (1) (0) (0),
        tri 12 0 2 3 (0) (1937533/20341108) (18403575/20341108)⟩,
      ⟨22, tri 22 0 1 2 (0) (80638/80883) (245/80883),
        tri 22 0 1 2 (0) (228682192/259176093) (30493901/259176093),
        tri 22 0 4 5 (0) (1870199537/6900035205) (5029835668/6900035205),
        tri 22 4 4 4 (1) (0) (0)⟩,
      ⟨21, tri 21 0 1 2 (31644871/2548151376) (249129683/265432435) (194549/3970320),
        tri 21 0 1 2 (412649744885/9006169454384) (435332665427/562885590899) (1974259/10920368),
        tri 21 0 3 4 (0) (194549/4597365) (4402816/4597365),
        tri 21 0 3 4 (0) (460002347/2946297983) (2486295636/2946297983)⟩,
      ⟨23, tri 23 0 1 2 (78179951245211/1873366736563224) (3196251001381493/4683416841408060) (2583431923827079/9366833682816120),
        tri 23 0 2 3 (1922938/15018059) (63202267147121/74660057645768) (38738547479/1523674645832),
        tri 23 0 4 5 (0) (245/80883) (80638/80883),
        tri 23 0 4 5 (0) (30493901/259176093) (228682192/259176093)⟩,
      ⟨13, tri 13 0 0 0 (1) (0) (0),
        tri 13 0 1 2 (18403575/20341108) (1937533/20341108) (0),
        tri 13 3 3 3 (1) (0) (0),
        tri 13 0 2 3 (0) (1937533/20341108) (18403575/20341108)⟩]⟩,
  -- slab 18
  ⟨26415093/9613000, 1623/500,
    [(1/2, 1/2), (1411/1000, 1411/1000), (39044849/19226000, 22981/11500), (7834706935567/2946297983000, 1339/500), (653/200, 653/200), (522/125, 522/125)],
    [
      ⟨12, tri 12 0 1 2 (18403575/20341108) (1937533/20341108) (0),
        tri 12 0 1 2 (105/529) (424/529) (0),
        tri 12 0 2 3 (0) (1937533/20341108) (18403575/20341108),
        tri 12 0 2 3 (0) (424/529) (105/529)⟩,
      ⟨22, tri 22 0 1 2 (0) (228682192/259176093) (30493901/259176093),
        tri 22 0 1 2 (0) (46/1419) (1373/1419),
        tri 22 4 4 4 (1) (0) (0),
        tri 22 0 3 4 (0) (4788705/4971352) (182647/4971352)⟩,
      ⟨21, tri 21 0 1 2 (412649744885/9006169454384) (435332665427/562885590899) (1974259/10920368),
        tri 21 0 2 3 (0) (1954/1955) (1/1955),
        tri 21 0 3 4 (0) (460002347/2946297983) (2486295636/2946297983),
        tri 21 3 3 3 (1) (0) (0)⟩,
      ⟨23, tri 23 0 2 3 (1922938/15018059) (63202267147121/74660057645768) (38738547479/1523674645832),
        tri 23 0 2 3 (307616/96738691) (15836107449973/480922084980232) (234800353/243596248),
        tri 23 0 4 5 (0) (30493901/259176093) (228682192/259176093),
        tri 23 0 4 5 (0) (1373/1419) (46/1419)⟩,
      ⟨13, tri 13 0 1 2 (18403575/20341108) (1937533/20341108) (0),
        tri 13 0 1 2 (105/529) (424/529) (0),
        tri 13 0 2 3 (0) (1937533/20341108) (18403575/20341108),
        tri 13 0 2 3 (0) (424/529) (105/529)⟩]⟩,
  -- slab 19
  ⟨1623/500, 653/200,
    [(1/2, 1/2), (1411/1000, 1411/1000), (22981/11500, 91867/46000), (4021/1500, 4021/1500), (653/200, 653/200), (522/125, 522/125)],
    [
      ⟨12, tri 12 0 1 2 (105/529) (424/529) (0),
        tri 12 0 1 2 (363/2116) (1753/2116) (0),
        tri 12 0 2 3 (0) (424/529) (105/529),
        tri 12 0 2 3 (0) (1753/2116) (363/2116)⟩,
      ⟨22, tri 22 0 1 2 (0) (46/1419) (1373/1419),
        tri 22 2 2 2 (1) (0) (0),
        tri 22 0 3 4 (0) (4788705/4971352) (182647/4971352),
        tri 22 3 3 3 (1) (0) (0)⟩,
      ⟨11, tri 11 0 1 3 (5885/5911) (0) (26/5911),
        tri 11 0 1 2 (911/930) (784547/43977840) (245/94576),
        tri 11 3 3 3 (1) (0) (0),
        tri 11 0 2 3 (0) (19/930) (911/930)⟩,
      ⟨23, tri 23 0 1 3 (5243769424513/194238087683808) (120421685857/32373014613968) (95363267/98385312),
        tri 23 0 3 4 (0) (80638/80883) (245/80883),
        tri 23 0 4 5 (0) (1373/1419) (46/1419),
        tri 23 4 4 4 (1) (0) (0)⟩,
      ⟨13, tri 13 0 1 2 (105/529) (424/529) (0),
        tri 13 0 1 2 (363/2116) (1753/2116) (0),
        tri 13 0 2 3 (0) (424/529) (105/529),
        tri 13 0 2 3 (0) (1753/2116) (363/2116)⟩]⟩,
  -- slab 20
  ⟨653/200, 1693/500,
    [(1/2, 1/2), (1411/1000, 1411/1000), (2993/1500, 2993/1500), (4021/1500, 4021/1500), (1693/500, 1693/500), (522/125, 522/125)],
    [
      ⟨12, tri 12 0 1 2 (363/2116) (1753/2116) (0),
        tri 12 1 1 1 (1) (0) (0),
        tri 12 0 2 3 (0) (1753/2116) (363/2116),
        tri 12 2 2 2 (1) (0) (0)⟩,
      ⟨7, tri 7 0 1 3 (1753/2116) (0) (363/2116),
        tri 7 0 1 3 (1340947/1927676) (121/911) (363/2116),
        tri 7 3 3 3 (1) (0) (0),
        tri 7 0 2 3 (0) (121/911) (790/911)⟩,
      ⟨11, tri 11 0 1 2 (911/930) (19/930) (0),
        tri 11 0 1 2 (79/93) (14/93) (0),
        tri 11 0 2 3 (0) (19/930) (911/930),
        tri 11 0 2 3 (0) (14/93) (79/93)⟩,
      ⟨15, tri 15 0 0 0 (1) (0) (0),
        tri 15 0 1 2 (790/911) (121/911) (0),
        tri 15 3 3 3 (1) (0) (0),
        tri 15 0 2 3 (0) (121/911) (790/911)⟩,
      ⟨13, tri 13 0 1 2 (363/2116) (1340947/1927676) (121/911),
        tri 13 0 1 2 (0) (790/911) (121/911),
        tri 13 0 2 3 (0) (1753/2116) (363/2116),
        tri 13 2 2 2 (1) (0) (0)⟩]⟩,
  -- slab 21
  ⟨1693/500, 522/125,
    [(1/2, 1/2), (129/100, 129/100), (2993/1500, 2993/1500), (4021/1500, 4021/1500), (1693/500, 1693/500), (522/125, 522/125)],
    [
      ⟨1, tri 1 0 0 0 (1) (0) (0),
        tri 1 1 1 1 (1) (0) (0),
        tri 1 3 3 3 (1) (0) (0),
        tri 1 2 2 2 (1) (0) (0)⟩,
      ⟨7, tri 7 0 1 2 (790/911) (121/911) (0),
        tri 7 1 1 1 (1) (0) (0),
        tri 7 0 2 3 (0) (121/911) (790/911),
        tri 7 2 2 2 (1) (0) (0)⟩,
      ⟨11, tri 11 0 1 2 (79/93) (14/93) (0),
        tri 11 1 1 1 (1) (0) (0),
        tri 11 0 2 3 (0) (14/93) (79/93),
        tri 11 2 2 2 (1) (0) (0)⟩,
      ⟨15, tri 15 0 1 2 (790/911) (121/911) (0),
        tri 15 1 1 1 (1) (0) (0),
        tri 15 0 2 3 (0) (121/911) (790/911),
        tri 15 2 2 2 (1) (0) (0)⟩,
      ⟨3, tri 3 0 0 0 (1) (0) (0),
        tri 3 1 1 1 (1) (0) (0),
        tri 3 3 3 3 (1) (0) (0),
        tri 3 2 2 2 (1) (0) (0)⟩]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Exact checking includes every closed trapezoid corner and both x endpoints. -/
theorem all_slab_checks : ∀ i : Fin 22,
    (slabs i).check vertices (1/2) (522/125) = true ∧
    (slabs i).left = xBreaks i ∧ (slabs i).right = xBreaks (i+1) := by
  decide +kernel

end Sq17.ExactCells

end

/- Sq17Lean.PropagationPolygonBatch -/
section

/-! A finite collection of partner rows for a single removed polygon.
The geometric conclusion is unconditional after the finite checks. Connecting
the listed regions to a live trace state remains a separate obligation. -/
namespace Sq17.Propagation

structure PolygonPartnerCertificate where
  row : CoreRowCertificate
  vertices : List (ℚ × ℚ)
  witness : (ℚ × ℚ) → (ℚ × ℚ) → (ℚ × ℚ)

def PolygonPartnerCertificate.check (t : PolygonPartnerCertificate)
    (V : List (ℚ × ℚ)) (r : CoreRowCertificate) (n : ℕ) : Bool :=
  t.row.check n && rationalPolygonCollision V t.vertices
    r.c r.s r.side t.row.c t.row.s t.row.side t.witness

def polygonBatchCheck (V : List (ℚ × ℚ)) (r : CoreRowCertificate)
    (partners : List PolygonPartnerCertificate) (n : ℕ) : Bool :=
  r.check n && partners.all (fun t => t.check V r n)

theorem polygonBatchCheck_sound (V : List (ℚ × ℚ)) (r : CoreRowCertificate)
    (partners : List PolygonPartnerCertificate) (n : ℕ)
    (hc : polygonBatchCheck V r partners n = true)
    (t : PolygonPartnerCertificate) (ht : t ∈ partners)
    (x y : ℝ × ℝ)
    (hx : x ∈ convexHull ℝ (realPoint '' {p | p ∈ V}))
    (hy : y ∈ convexHull ℝ (realPoint '' {p | p ∈ t.vertices}))
    (θ φ : ℝ) (hθ : θ ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ))
    (hφ : φ ∈ Set.Icc (t.row.lo : ℝ) (t.row.hi : ℝ)) :
    ¬ Disjoint (interior (Sq17.sq x.1 x.2 (Real.cos θ) (Real.sin θ)))
      (interior (Sq17.sq y.1 y.2 (Real.cos φ) (Real.sin φ))) := by
  have hb := Bool.and_eq_true_iff.mp hc
  have hall : ∀ u ∈ partners, u.check V r n = true := by
    simpa only [List.all_eq_true] using hb.2
  have hu := Bool.and_eq_true_iff.mp (hall t ht)
  exact rationalPolygonCollision_sound V t.vertices r t.row n n t.witness
    hb.1 hu.1 hu.2 x y hx hy θ φ hθ hφ

end Sq17.Propagation

end

/- Sq17Lean.PropagationRationalClip -/
section

/-! Executable rational coverage certificates for strict polygon cuts. -/
namespace Sq17.Propagation

def rationalCutPoint (a b : ℚ) (u v : ℚ × ℚ) : ℚ × ℚ :=
  ((b*u.1-a*v.1)/(b-a), (b*u.2-a*v.2)/(b-a))

/-- Every retained vertex and every crossing pair must occur in the candidate
list. The list may contain additional points, which must also pass overlap. -/
def rationalClipCheck (before candidates : List (ℚ × ℚ)) (a b q : ℚ) : Bool :=
  before.all (fun u => decide (a*u.1+b*u.2 ≤ q → u ∈ candidates)) &&
  before.all (fun u => before.all (fun v => decide
    (a*u.1+b*u.2 ≤ q ∧ q < a*v.1+b*v.2 →
      rationalCutPoint (a*u.1+b*u.2-q) (a*v.1+b*v.2-q) u v ∈ candidates)))

theorem realPoint_rationalCutPoint (a b : ℚ) (u v : ℚ × ℚ) :
    realPoint (rationalCutPoint a b u v) = cutPoint (a : ℝ) (b : ℝ)
      (realPoint u) (realPoint v) := by
  ext <;> simp [realPoint, rationalCutPoint, cutPoint]

/-- Acceptance covers every real center strictly on the removed side,
including centers in the interior rather than just source vertices. -/
theorem rationalClipCheck_sound_closed (before candidates : List (ℚ × ℚ)) (a b q : ℚ)
    (hc : rationalClipCheck before candidates a b q = true)
    (x : ℝ × ℝ)
    (hx : x ∈ convexHull ℝ (realPoint '' {v | v ∈ before}))
    (hcut : (a : ℝ)*x.1+(b : ℝ)*x.2 ≤ (q : ℝ)) :
    x ∈ convexHull ℝ (realPoint '' {v | v ∈ candidates}) := by
  simp only [rationalClipCheck, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hc
  have hh := closed_halfplane_hull_coverage (realPoint '' {v | v ∈ before})
    (dotMap a b) q x hx hcut
  apply convexHull_mono (s := clipCandidates (realPoint '' {v | v ∈ before})
    (dotMap a b) q) ?_ hh
  intro y hy
  rcases hy with ⟨⟨u, hu, rfl⟩, hret⟩ | ⟨u, ⟨ur, hur, rfl⟩, v, ⟨vr, hvr, rfl⟩,
    hret, hout, rfl⟩
  · have hq : a*u.1+b*u.2 ≤ q := by
      change (a : ℝ)*(u.1 : ℝ)+(b : ℝ)*(u.2 : ℝ) ≤ (q : ℝ) at hret
      exact_mod_cast hret
    exact ⟨u, hc.1 u hu hq, rfl⟩
  · have hi : a*ur.1+b*ur.2 ≤ q := by
      change (a : ℝ)*(ur.1 : ℝ)+(b : ℝ)*(ur.2 : ℝ) ≤ (q : ℝ) at hret
      exact_mod_cast hret
    have ho : q < a*vr.1+b*vr.2 := by
      change (q : ℝ) < (a : ℝ)*(vr.1 : ℝ)+(b : ℝ)*(vr.2 : ℝ) at hout
      exact_mod_cast hout
    refine ⟨rationalCutPoint (a*ur.1+b*ur.2-q) (a*vr.1+b*vr.2-q) ur vr,
      hc.2 ur hur vr hvr ⟨hi,ho⟩, ?_⟩
    rw [realPoint_rationalCutPoint]
    simp [dotMap, realPoint]

/-- Strict removal is covered by the same closed candidate certificate. -/
theorem rationalClipCheck_sound (before candidates : List (ℚ × ℚ)) (a b q : ℚ)
    (hc : rationalClipCheck before candidates a b q = true)
    (x : ℝ × ℝ)
    (hx : x ∈ convexHull ℝ (realPoint '' {v | v ∈ before}))
    (hcut : (a : ℝ)*x.1+(b : ℝ)*x.2 < (q : ℝ)) :
    x ∈ convexHull ℝ (realPoint '' {v | v ∈ candidates}) :=
  rationalClipCheck_sound_closed before candidates a b q hc x hx hcut.le

end Sq17.Propagation

end

/- Sq17Lean.PropagationWallAngle -/
section


/-! Angle-dependent necessary wall bounds from checked endpoint enclosures.
The coefficients select points of the actual unit square, rather than a
shrunken inner core. Closed row endpoints and legal wall contact are preserved. -/
namespace Sq17.Propagation

theorem square_center_signed_bounds (cx cy θ a b L : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hfit : Sq17.sq cx cy (Real.cos θ) (Real.sin θ) ⊆ containerBox L) :
    (a*Real.cos θ+b*Real.sin θ)/2 ≤ cx ∧
    cx ≤ L-(a*Real.cos θ+b*Real.sin θ)/2 ∧
    (a*Real.cos θ+b*Real.sin θ)/2 ≤ cy ∧
    cy ≤ L-(a*Real.cos θ+b*Real.sin θ)/2 := by
  have hsum : Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hcross : Real.cos θ*Real.sin θ-Real.sin θ*Real.cos θ = 0 := by ring
  have hsupport : 1*(|Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ|+
      |Real.cos θ*Real.sin θ-Real.sin θ*Real.cos θ|) ≤ 1 := by
    rw [hsum, hcross]
    norm_num
  have hpoint (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
      corePoint cx cy (Real.cos θ) (Real.sin θ) 1 u v ∈ containerBox L :=
    hfit (corePoint_mem_sq cx cy (Real.cos θ) (Real.sin θ) 1 u v
      (Real.cos θ) (Real.sin θ) (by norm_num) hu hv hsupport)
  have hl := hpoint (-a) b (by simpa using ha) hb
  have hr := hpoint a (-b) ha (by simpa using hb)
  have hd := hpoint (-b) (-a) (by simpa using hb) (by simpa using ha)
  have ht := hpoint b a hb ha
  change 0 ≤ (corePoint cx cy (Real.cos θ) (Real.sin θ) 1 (-a) b).1 ∧ _ at hl
  change _ ∧ (corePoint cx cy (Real.cos θ) (Real.sin θ) 1 a (-b)).1 ≤ L ∧ _ at hr
  change _ ∧ _ ∧ 0 ≤ (corePoint cx cy (Real.cos θ) (Real.sin θ) 1 (-b) (-a)).2 ∧ _ at hd
  change _ ∧ _ ∧ _ ∧ (corePoint cx cy (Real.cos θ) (Real.sin θ) 1 b a).2 ≤ L at ht
  dsimp [corePoint] at hl hr hd ht
  exact ⟨by linarith [hl.1], by linarith [hr.2.1],
    by linarith [hd.2.2.1], by linarith [ht.2.2.2]⟩

structure WallRowCertificate where
  lo : ℚ
  hi : ℚ
  a : ℚ
  b : ℚ
  span : ℚ
  left : TrigBounds
  right : TrigBounds

def WallRowCertificate.check (r : WallRowCertificate) (n : ℕ) : Bool :=
  r.left.check n r.lo && r.right.check n r.hi && decide
    (|r.a| ≤ 1 ∧ |r.b| ≤ 1 ∧ 0 ≤ r.span ∧ r.lo ≤ r.hi ∧ r.hi-r.lo ≤ 1 ∧
      r.span ≤ (r.left.endpoint r.a r.b).dLo ∧
      r.span ≤ (r.right.endpoint r.a r.b).dLo)

theorem WallRowCertificate.span_sound (r : WallRowCertificate) (n : ℕ)
    (hc : r.check n = true) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ)) :
    (r.span : ℝ) ≤ (r.a : ℝ)*Real.cos θ+(r.b : ℝ)*Real.sin θ := by
  simp only [WallRowCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨hl,hr⟩,ha,hb,hd,horder,hwidth,hleft,hright⟩
  have hlower := (r.left.endpoint_sound n r.lo r.a r.b hl).1
  have hupper := (r.right.endpoint_sound n r.hi r.a r.b hr).1
  have hd' : 0 ≤ (r.span : ℝ) := by exact_mod_cast hd
  have horder' : (r.lo : ℝ) ≤ r.hi := by exact_mod_cast horder
  have hwidth' : (r.hi : ℝ)-r.lo ≤ 1 := by exact_mod_cast hwidth
  have hleft' : (r.span : ℝ) ≤ (r.left.endpoint r.a r.b).dLo := by exact_mod_cast hleft
  have hright' : (r.span : ℝ) ≤ (r.right.endpoint r.a r.b).dLo := by exact_mod_cast hright
  exact harmonic_lower_between r.a r.b r.span r.lo r.hi θ hd' horder'
    (by linarith [Real.pi_gt_three]) hθ (hleft'.trans hlower) (hright'.trans hupper)

theorem WallRowCertificate.center_bounds (r : WallRowCertificate) (n : ℕ)
    (hc : r.check n = true) (cx cy θ L : ℝ)
    (hθ : θ ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ))
    (hfit : Sq17.sq cx cy (Real.cos θ) (Real.sin θ) ⊆ containerBox L) :
    (r.span : ℝ)/2 ≤ cx ∧ cx ≤ L-(r.span : ℝ)/2 ∧
    (r.span : ℝ)/2 ≤ cy ∧ cy ≤ L-(r.span : ℝ)/2 := by
  have hs := r.span_sound n hc θ hθ
  have hb := hc
  simp only [WallRowCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at hb
  have ha : |(r.a : ℝ)| ≤ 1 := by exact_mod_cast hb.2.1
  have hb' : |(r.b : ℝ)| ≤ 1 := by exact_mod_cast hb.2.2.1
  have h := square_center_signed_bounds cx cy θ r.a r.b L ha hb' hfit
  exact ⟨by linarith [h.1], by linarith [h.2.1],
    by linarith [h.2.2.1], by linarith [h.2.2.2]⟩

def rationalAngleWallCheck (V : List (ℚ × ℚ)) (r : WallRowCertificate)
    (L : ℚ) (n : ℕ) : Bool :=
  r.check n && (rationalHalfPlane V (-1) 0 (-(r.span/2)) ||
    rationalHalfPlane V 1 0 (L-r.span/2) ||
    rationalHalfPlane V 0 (-1) (-(r.span/2)) ||
    rationalHalfPlane V 0 1 (L-r.span/2))

theorem rationalAngleWallCheck_sound (V : List (ℚ × ℚ)) (r : WallRowCertificate)
    (L : ℚ) (n : ℕ) (hc : rationalAngleWallCheck V r L n = true)
    (x : ℝ × ℝ) (hx : x ∈ convexHull ℝ (realPoint '' {p | p ∈ V}))
    (θ : ℝ) (hθ : θ ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ)) :
    ¬ Sq17.sq x.1 x.2 (Real.cos θ) (Real.sin θ) ⊆ containerBox L := by
  intro hfit
  have hb := Bool.and_eq_true_iff.mp hc
  have bounds := r.center_bounds n hb.1 x.1 x.2 θ L hθ hfit
  have hw : rationalHalfPlane V (-1) 0 (-(r.span/2)) = true ∨
      rationalHalfPlane V 1 0 (L-r.span/2) = true ∨
      rationalHalfPlane V 0 (-1) (-(r.span/2)) = true ∨
      rationalHalfPlane V 0 1 (L-r.span/2) = true := by
    simpa only [Bool.or_eq_true, or_assoc] using hb.2
  rcases hw with hw | hw | hw | hw
  all_goals
    have hv := rationalHalfPlane_sound _ _ _ _ hw x hx
    push_cast at hv
    norm_num at hv
    linarith

end Sq17.Propagation

end

/- Sq17Lean.PropagationPolygonPrune -/
section

/-! Connect the finite polygon checker to preservation of an actual packing.
Coverage of the removed poses and of the live partner domain is explicit;
these premises must eventually be discharged by the concrete state checker. -/
namespace Sq17.Propagation

structure AnglePose where
  center : ℝ × ℝ
  angle : ℝ

noncomputable def AnglePose.square (p : AnglePose) : Set (ℝ × ℝ) :=
  Sq17.sq p.center.1 p.center.2 (Real.cos p.angle) (Real.sin p.angle)

def polygonRowRegion (V : List (ℚ × ℚ)) (r : CoreRowCertificate) : Set AnglePose :=
  {p | p.center ∈ convexHull ℝ (realPoint '' {v | v ∈ V}) ∧
    p.angle ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ)}

def polygonPartnerRegion (partners : List PolygonPartnerCertificate) : Set AnglePose :=
  {p | ∃ t ∈ partners, p ∈ polygonRowRegion t.vertices t.row}

theorem polygonBatch_incompatible (V : List (ℚ × ℚ)) (r : CoreRowCertificate)
    (partners : List PolygonPartnerCertificate) (n : ℕ)
    (hc : polygonBatchCheck V r partners n = true)
    (p q : AnglePose) (hp : p ∈ polygonRowRegion V r)
    (hq : q ∈ polygonPartnerRegion partners) :
    ¬ Disjoint (interior p.square) (interior q.square) := by
  rcases hq with ⟨t, ht, hq⟩
  exact polygonBatchCheck_sound V r partners n hc t ht
    p.center q.center hp.1 hq.1 p.angle q.angle hp.2 hq.2

/-- A finite accepted batch supplies the geometric contradiction needed by
the generic pair-pruning invariant. The partner comes from the same live
domain represented by the packing. Coverage is required, not assumed silently. -/
theorem polygonBatch_prune {Owner : Type*} [DecidableEq Owner]
    (D : Owner → Set AnglePose) (p : Owner → AnglePose) (i j : Owner)
    (after : Set AnglePose) (V : List (ℚ × ℚ)) (r : CoreRowCertificate)
    (partners : List PolygonPartnerCertificate) (n : ℕ)
    (hc : polygonBatchCheck V r partners n = true)
    (hrep : Represents D p)
    (hpair : Disjoint (interior (p i).square) (interior (p j).square))
    (hremoved : ∀ q ∈ D i, q ∉ after → q ∈ polygonRowRegion V r)
    (hpartner : D j ⊆ polygonPartnerRegion partners) :
    Represents (Function.update D i after) p := by
  apply pair_prune D p
    (fun q z => Disjoint (interior q.square) (interior z.square)) i j after hrep hpair
  intro q hq hqa z hz hdisjoint
  exact polygonBatch_incompatible V r partners n hc q z
    (hremoved q hq hqa) (hpartner hz) hdisjoint

end Sq17.Propagation

end

/- Sq17Lean.PropagationWallBaseline -/
section

/-! Every actual unit square has coordinate width at least one. Combining this
baseline with a checked angle-row span strengthens wall bounds, including in
the translated container `[-d, S+d]²`. All wall-contact inequalities are closed. -/
namespace Sq17.Propagation

theorem abs_cos_add_abs_sin_ge_one (θ : ℝ) :
    1 ≤ |Real.cos θ| + |Real.sin θ| := by
  have hc := abs_nonneg (Real.cos θ)
  have hs := abs_nonneg (Real.sin θ)
  have hprod := mul_nonneg hc hs
  have hunit := Real.sin_sq_add_cos_sq θ
  have hc2 := sq_abs (Real.cos θ)
  have hs2 := sq_abs (Real.sin θ)
  nlinarith

theorem square_center_baseline_bounds (cx cy θ L : ℝ)
    (hfit : Sq17.sq cx cy (Real.cos θ) (Real.sin θ) ⊆ containerBox L) :
    1/2 ≤ cx ∧ cx ≤ L-1/2 ∧ 1/2 ≤ cy ∧ cy ≤ L-1/2 := by
  let a : ℝ := if 0 ≤ Real.cos θ then 1 else -1
  let b : ℝ := if 0 ≤ Real.sin θ then 1 else -1
  have ha : |a| ≤ 1 := by dsimp [a]; split <;> norm_num
  have hb : |b| ≤ 1 := by dsimp [b]; split <;> norm_num
  have hac : a * Real.cos θ = |Real.cos θ| := by
    dsimp [a]
    split <;> rename_i h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hbs : b * Real.sin θ = |Real.sin θ| := by
    dsimp [b]
    split <;> rename_i h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have h := square_center_signed_bounds cx cy θ a b L ha hb hfit
  rw [hac, hbs] at h
  have hwidth := abs_cos_add_abs_sin_ge_one θ
  exact ⟨by linarith [h.1], by linarith [h.2.1],
    by linarith [h.2.2.1], by linarith [h.2.2.2]⟩

theorem WallRowCertificate.center_bounds_max (r : WallRowCertificate) (n : ℕ)
    (hc : r.check n = true) (cx cy θ L : ℝ)
    (hθ : θ ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ))
    (hfit : Sq17.sq cx cy (Real.cos θ) (Real.sin θ) ⊆ containerBox L) :
    max 1 (r.span : ℝ)/2 ≤ cx ∧ cx ≤ L-max 1 (r.span : ℝ)/2 ∧
    max 1 (r.span : ℝ)/2 ≤ cy ∧ cy ≤ L-max 1 (r.span : ℝ)/2 := by
  by_cases hs : (r.span : ℝ) ≤ 1
  · simpa only [max_eq_left hs] using square_center_baseline_bounds cx cy θ L hfit
  · simpa only [max_eq_right (le_of_not_ge hs)] using
      r.center_bounds n hc cx cy θ L hθ hfit

/-- Reject a polygon lying strictly beyond a necessary wall bound. The unit
width baseline remains available even when the checked row span is smaller. -/
def rationalStrongWallCheck (V : List (ℚ × ℚ)) (r : WallRowCertificate)
    (L : ℚ) (n : ℕ) : Bool :=
  r.check n && (rationalHalfPlane V (-1) 0 (-(max 1 r.span/2)) ||
    rationalHalfPlane V 1 0 (L-max 1 r.span/2) ||
    rationalHalfPlane V 0 (-1) (-(max 1 r.span/2)) ||
    rationalHalfPlane V 0 1 (L-max 1 r.span/2))

theorem rationalStrongWallCheck_sound (V : List (ℚ × ℚ)) (r : WallRowCertificate)
    (L : ℚ) (n : ℕ) (hc : rationalStrongWallCheck V r L n = true)
    (x : ℝ × ℝ) (hx : x ∈ convexHull ℝ (realPoint '' {p | p ∈ V}))
    (θ : ℝ) (hθ : θ ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ)) :
    ¬ Sq17.sq x.1 x.2 (Real.cos θ) (Real.sin θ) ⊆ containerBox L := by
  intro hfit
  have hb := Bool.and_eq_true_iff.mp hc
  have bounds := r.center_bounds_max n hb.1 x.1 x.2 θ L hθ hfit
  have hw : rationalHalfPlane V (-1) 0 (-(max 1 r.span/2)) = true ∨
      rationalHalfPlane V 1 0 (L-max 1 r.span/2) = true ∨
      rationalHalfPlane V 0 (-1) (-(max 1 r.span/2)) = true ∨
      rationalHalfPlane V 0 1 (L-max 1 r.span/2) = true := by
    simpa only [Bool.or_eq_true, or_assoc] using hb.2
  rcases hw with hw | hw | hw | hw
  all_goals
    have hv := rationalHalfPlane_sound _ _ _ _ hw x hx
    push_cast at hv
    norm_num at hv
    linarith

/-- Translation of both the square and its enclosing frame by `(d,d)`. -/
theorem square_fit_translate (cx cy ux uy S d : ℝ)
    (hfit : Sq17.sq cx cy ux uy ⊆
      {p | -d ≤ p.1 ∧ p.1 ≤ S+d ∧ -d ≤ p.2 ∧ p.2 ≤ S+d}) :
    Sq17.sq (cx+d) (cy+d) ux uy ⊆ containerBox (S+2*d) := by
  intro p hp
  have hp' : (p.1-d, p.2-d) ∈ Sq17.sq cx cy ux uy := by
    change |((p.1-d)-cx)*ux+((p.2-d)-cy)*uy| ≤ 1/2 ∧
      |((p.2-d)-cy)*ux-((p.1-d)-cx)*uy| ≤ 1/2
    have hx : (p.1-d)-cx = p.1-(cx+d) := by ring
    have hy : (p.2-d)-cy = p.2-(cy+d) := by ring
    rw [hx, hy]
    exact hp
  have h := hfit hp'
  change -d ≤ p.1-d ∧ p.1-d ≤ S+d ∧ -d ≤ p.2-d ∧ p.2-d ≤ S+d at h
  change 0 ≤ p.1 ∧ p.1 ≤ S+2*d ∧ 0 ≤ p.2 ∧ p.2 ≤ S+2*d
  exact ⟨by linarith [h.1], by linarith [h.2.1],
    by linarith [h.2.2.1], by linarith [h.2.2.2]⟩

theorem WallRowCertificate.center_bounds_max_translated (r : WallRowCertificate) (n : ℕ)
    (hc : r.check n = true) (cx cy θ S d : ℝ)
    (hθ : θ ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ))
    (hfit : Sq17.sq cx cy (Real.cos θ) (Real.sin θ) ⊆
      {p | -d ≤ p.1 ∧ p.1 ≤ S+d ∧ -d ≤ p.2 ∧ p.2 ≤ S+d}) :
    max 1 (r.span : ℝ)/2-d ≤ cx ∧ cx ≤ S+d-max 1 (r.span : ℝ)/2 ∧
    max 1 (r.span : ℝ)/2-d ≤ cy ∧ cy ≤ S+d-max 1 (r.span : ℝ)/2 := by
  have h := r.center_bounds_max n hc (cx+d) (cy+d) θ (S+2*d) hθ
    (square_fit_translate cx cy (Real.cos θ) (Real.sin θ) S d hfit)
  exact ⟨by linarith [h.1], by linarith [h.2.1],
    by linarith [h.2.2.1], by linarith [h.2.2.2]⟩

end Sq17.Propagation

end

/- Sq17Lean.ExactCellCover -/
section



/-!
# Exact pointwise cell coverage and finite packing assignments

The 24 cells here are the closed convex hulls of the exact rational vertex lists
in `states/cells.txt`. Pointwise coverage is proved by 22 closed vertical slabs
and 114 closed trapezoids; it is not inferred from an area comparison.

Capacity for the eight interior cells is proved. Injectivity and the 17-element
subset conclusion explicitly assume `WallCapacity` for the other sixteen cells.
Neither this premise nor the 43,593-orbit census is proved in this file.
-/
namespace Sq17.ExactCells
open Sq17.CellCover Sq17.Propagation

def cell (i : Fin 24) : Set (ℝ × ℝ) := polygon vertices i

/-- Every point of the entire closed centre box lies in at least one exact cell. -/
theorem centre_box_covered (x y : ℝ)
    (hx0 : 1/2 ≤ x) (hx1 : x ≤ 522/125)
    (hy0 : 1/2 ≤ y) (hy1 : y ≤ 522/125) :
    ∃ i : Fin 24, (x,y) ∈ cell i := by
  obtain ⟨j,hj,hlo,hhi⟩ := interval_chain_cover 22 (by decide)
    (fun k => (xBreaks k : ℝ)) x
    (by simpa [xBreaks] using hx0) (by simpa [xBreaks] using hx1)
  let i : Fin 22 := ⟨j,hj⟩
  have hc := all_slab_checks i
  apply (slabs i).check_sound vertices (1/2) (522/125) hc.1 x y
  · simpa only [hc.2.1] using hlo
  · simpa only [hc.2.2] using hhi
  · norm_num only [Rat.cast_div, Rat.cast_ofNat] at *
    exact hy0
  · norm_num only [Rat.cast_div, Rat.cast_ofNat] at *
    exact hy1

/-- A fitted square's actual centre can be assigned a cell. The container may
be any size at most the cover-frame side 1169/250. -/
theorem fitted_centre_covered (p : ℝ × ℝ) (θ L : ℝ) (hL : L ≤ 1169/250)
    (hfit : Sq17.sq p.1 p.2 (Real.cos θ) (Real.sin θ) ⊆ containerBox L) :
    ∃ i : Fin 24, p ∈ cell i := by
  have h := square_center_baseline_bounds p.1 p.2 θ L hfit
  exact centre_box_covered p.1 p.2 h.1 (by linarith [h.2.1]) h.2.2.1
    (by linarith [h.2.2.2])

/-- A common shift into the cover frame also receives a cell assignment.
For a centred target use σ=(1169/250-L)/2 with L≤1169/250. -/
theorem shifted_fitted_centre_covered (p : ℝ × ℝ) (θ L σ : ℝ)
    (hσ : 0 ≤ σ) (hLσ : L+σ ≤ 1169/250)
    (hfit : Sq17.sq p.1 p.2 (Real.cos θ) (Real.sin θ) ⊆ containerBox L) :
    ∃ i : Fin 24, (p.1+σ,p.2+σ) ∈ cell i := by
  have h := square_center_baseline_bounds p.1 p.2 θ L hfit
  exact centre_box_covered (p.1+σ) (p.2+σ) (by linarith [h.1])
    (by linarith [h.2.1]) (by linarith [h.2.2.1]) (by linarith [h.2.2.2])

/-- Cell selection uses the proved pointwise cover; boundary points may belong
to several cells, and any such choice is sound. -/
theorem exists_cell_assignment {I : Type*} (p : I → ℝ × ℝ) (θ : I → ℝ)
    (L : ℝ) (hL : L ≤ 1169/250)
    (hfit : ∀ i, Sq17.sq (p i).1 (p i).2 (Real.cos (θ i)) (Real.sin (θ i)) ⊆
      containerBox L) :
    ∃ assign : I → Fin 24, ∀ i, p i ∈ cell (assign i) := by
  classical
  choose assign hassign using (fun i => fitted_centre_covered (p i) (θ i) L hL (hfit i))
  exact ⟨assign,hassign⟩

def interiorIndex (i : Fin 8) : Fin 24 := ⟨16+i.val,by omega⟩
def wallIndex (i : Fin 16) : Fin 24 := ⟨i.val,by omega⟩

/-- The eight interior polygons are exactly those of the capacity theorem,
with the source-file index offset; this is a kernel-checked data identity. -/
theorem interior_vertices_match : ∀ i : Fin 8,
    vertices (interiorIndex i) = Sq17.InteriorCells.vertices i := by decide +kernel

theorem interior_cell_match (i : Fin 8) :
    cell (interiorIndex i) = Sq17.InteriorCells.cell i := by
  unfold cell polygon Sq17.InteriorCells.cell
  rw [interior_vertices_match]
  rfl

/-- The remaining geometric premise: capacity one for each of the sixteen
wall cells, for squares contained in the cover-frame container. -/
def WallCapacity : Prop :=
  ∀ i : Fin 16, ∀ p q : ℝ × ℝ, ∀ θ φ : ℝ,
    Sq17.sq p.1 p.2 (Real.cos θ) (Real.sin θ) ⊆ containerBox (1169/250) →
    Sq17.sq q.1 q.2 (Real.cos φ) (Real.sin φ) ⊆ containerBox (1169/250) →
    p ∈ cell (wallIndex i) → q ∈ cell (wallIndex i) →
    ¬ Disjoint (interior (Sq17.sq p.1 p.2 (Real.cos θ) (Real.sin θ)))
      (interior (Sq17.sq q.1 q.2 (Real.cos φ) (Real.sin φ)))

/-- All-cell capacity uses the eight proved interior cases and only the
explicit remaining wall-capacity premise. -/
theorem cell_capacity_one (hwall : WallCapacity) (i : Fin 24)
    (p q : ℝ × ℝ) (θ φ : ℝ)
    (hpfit : Sq17.sq p.1 p.2 (Real.cos θ) (Real.sin θ) ⊆ containerBox (1169/250))
    (hqfit : Sq17.sq q.1 q.2 (Real.cos φ) (Real.sin φ) ⊆ containerBox (1169/250))
    (hp : p ∈ cell i) (hq : q ∈ cell i) :
    ¬ Disjoint (interior (Sq17.sq p.1 p.2 (Real.cos θ) (Real.sin θ)))
      (interior (Sq17.sq q.1 q.2 (Real.cos φ) (Real.sin φ))) := by
  by_cases hi : i.val < 16
  · exact hwall ⟨i.val,hi⟩ p q θ φ hpfit hqfit hp hq
  · let j : Fin 8 := ⟨i.val-16,by omega⟩
    have he : interiorIndex j = i := by apply Fin.ext; dsimp [interiorIndex,j]; omega
    have hp' : p ∈ Sq17.InteriorCells.cell j := by rwa [← interior_cell_match,he]
    have hq' : q ∈ Sq17.InteriorCells.cell j := by rwa [← interior_cell_match,he]
    exact Sq17.InteriorCells.interior_cell_capacity_one j p q _ _ _ _
      (by nlinarith [Real.sin_sq_add_cos_sq θ])
      (by nlinarith [Real.sin_sq_add_cos_sq φ]) hp' hq'

/-- Distinct squares in a packing receive distinct cells, conditional exactly
on the remaining sixteen wall capacities. -/
theorem exists_injective_cell_assignment {I : Type*} (hwall : WallCapacity)
    (p : I → ℝ × ℝ) (θ : I → ℝ)
    (hfit : ∀ i, Sq17.sq (p i).1 (p i).2 (Real.cos (θ i)) (Real.sin (θ i)) ⊆
      containerBox (1169/250))
    (hdis : ∀ i j, i ≠ j → Disjoint
      (interior (Sq17.sq (p i).1 (p i).2 (Real.cos (θ i)) (Real.sin (θ i))))
      (interior (Sq17.sq (p j).1 (p j).2 (Real.cos (θ j)) (Real.sin (θ j))))) :
    ∃ assign : I → Fin 24, Function.Injective assign ∧ ∀ i, p i ∈ cell (assign i) := by
  obtain ⟨assign,ha⟩ := exists_cell_assignment p θ (1169/250) le_rfl hfit
  refine ⟨assign,?_,ha⟩
  intro i j hij
  by_contra hne
  exact cell_capacity_one hwall (assign i) (p i) (p j) (θ i) (θ j)
    (hfit i) (hfit j) (ha i) (by simpa only [hij] using ha j) (hdis i j hne)

/-- The precise finite object required by the subsequent orbit census:
a 17-element subset of the actual 24 cells, containing every assigned centre. -/
theorem exists_seventeen_cell_subset (hwall : WallCapacity)
    (p : Fin 17 → ℝ × ℝ) (θ : Fin 17 → ℝ)
    (hfit : ∀ i, Sq17.sq (p i).1 (p i).2 (Real.cos (θ i)) (Real.sin (θ i)) ⊆
      containerBox (1169/250))
    (hdis : ∀ i j, i ≠ j → Disjoint
      (interior (Sq17.sq (p i).1 (p i).2 (Real.cos (θ i)) (Real.sin (θ i))))
      (interior (Sq17.sq (p j).1 (p j).2 (Real.cos (θ j)) (Real.sin (θ j))))) :
    ∃ occupied : Finset (Fin 24), occupied.card = 17 ∧
      ∃ assign : Fin 17 → Fin 24, Function.Injective assign ∧
        ∀ i, assign i ∈ occupied ∧ p i ∈ cell (assign i) := by
  classical
  obtain ⟨assign,hinj,ha⟩ := exists_injective_cell_assignment hwall p θ hfit hdis
  refine ⟨Finset.univ.image assign,?_,assign,hinj,?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro i
    exact ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,ha i⟩

end Sq17.ExactCells

end

/- Sq17Lean.PropagationCutPrune -/
section


/-! A checked geometric state transition: remove a strict half-plane portion
of one row after checking coverage and collision against the live partner. -/
namespace Sq17.Propagation

theorem polygonCut_prune {Owner : Type*} [DecidableEq Owner]
    (D : Owner → Set AnglePose) (p : Owner → AnglePose) (i j : Owner)
    (before candidates : List (ℚ × ℚ)) (r : CoreRowCertificate)
    (partners : List PolygonPartnerCertificate) (n : ℕ) (a b q : ℚ)
    (hclip : rationalClipCheck before candidates a b q = true)
    (hbatch : polygonBatchCheck candidates r partners n = true)
    (hrep : Represents D p)
    (hpair : Disjoint (interior (p i).square) (interior (p j).square))
    (hsource : D i ⊆ polygonRowRegion before r)
    (hpartner : D j ⊆ polygonPartnerRegion partners) :
    Represents (Function.update D i (D i ∩
      {z | (q : ℝ) ≤ (a : ℝ)*z.center.1+(b : ℝ)*z.center.2})) p := by
  apply polygonBatch_prune D p i j _ candidates r partners n hbatch hrep hpair
    ?_ hpartner
  intro z hz hremoved
  have hs := hsource hz
  have hcut : (a : ℝ)*z.center.1+(b : ℝ)*z.center.2 < (q : ℝ) := by
    apply lt_of_not_ge
    intro h
    exact hremoved ⟨hz,h⟩
  exact ⟨rationalClipCheck_sound before candidates a b q hclip z.center hs.1 hcut,
    hs.2⟩

end Sq17.Propagation

end

/- Sq17Lean.CellSymmetry -/
section


/-! The eight actual symmetries of the square cover, with exact finite
permutations and geometric action on the complete real cell hulls. -/
namespace Sq17.CellSymmetry
open Sq17.Propagation Sq17.ExactCells

/-- Identity, x reflection, y reflection, half turn, diagonal reflection,
quarter turn, inverse quarter turn, other diagonal reflection. -/
def action {K : Type*} [Field K] (g : Fin 8) (p : K × K) : K × K :=
  let U : K := 1169/250
  match g.val with
  | 0 => p
  | 1 => (U-p.1,p.2)
  | 2 => (p.1,U-p.2)
  | 3 => (U-p.1,U-p.2)
  | 4 => (p.2,p.1)
  | 5 => (U-p.2,p.1)
  | 6 => (p.2,U-p.1)
  | _ => (U-p.2,U-p.1)

def perm : Fin 8 → Fin 24 → Fin 24 := ![
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  ![1, 0, 3, 2, 12, 13, 7, 6, 8, 9, 11, 10, 4, 5, 15, 14, 22, 23, 21, 19, 20, 18, 16, 17],
  ![2, 3, 0, 1, 5, 4, 14, 15, 9, 8, 10, 11, 13, 12, 6, 7, 17, 16, 18, 20, 19, 21, 23, 22],
  ![3, 2, 1, 0, 13, 12, 15, 14, 9, 8, 11, 10, 5, 4, 7, 6, 23, 22, 21, 20, 19, 18, 17, 16],
  ![0, 2, 1, 3, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 16, 22, 19, 18, 21, 20, 17, 23],
  ![1, 3, 0, 2, 7, 6, 12, 13, 11, 10, 8, 9, 15, 14, 4, 5, 22, 16, 19, 21, 18, 20, 23, 17],
  ![2, 0, 3, 1, 14, 15, 5, 4, 10, 11, 9, 8, 6, 7, 13, 12, 17, 23, 20, 18, 21, 19, 16, 22],
  ![3, 1, 2, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 23, 17, 20, 21, 18, 19, 22, 16]]

def comp : Fin 8 → Fin 8 → Fin 8 := ![
  ![0, 1, 2, 3, 4, 5, 6, 7],
  ![1, 0, 3, 2, 5, 4, 7, 6],
  ![2, 3, 0, 1, 6, 7, 4, 5],
  ![3, 2, 1, 0, 7, 6, 5, 4],
  ![4, 6, 5, 7, 0, 2, 1, 3],
  ![5, 7, 4, 6, 1, 3, 0, 2],
  ![6, 4, 7, 5, 2, 0, 3, 1],
  ![7, 5, 6, 4, 3, 1, 2, 0]]

def inv : Fin 8 → Fin 8 := ![0,1,2,3,4,6,5,7]

theorem perm_identity : ∀ i : Fin 24, perm 0 i = i := by decide +kernel
theorem perm_inverse : ∀ g : Fin 8, ∀ i : Fin 24, perm (inv g) (perm g i) = i := by
  decide +kernel
theorem inverse_inverse : ∀ g : Fin 8, inv (inv g) = g := by decide +kernel
theorem perm_comp : ∀ g h : Fin 8, ∀ i : Fin 24, perm (comp g h) i = perm g (perm h i) := by
  decide +kernel
theorem comp_assoc : ∀ g h k : Fin 8, comp (comp g h) k = comp g (comp h k) := by
  decide +kernel
theorem comp_identity : ∀ g : Fin 8, comp 0 g = g ∧ comp g 0 = g := by decide +kernel
theorem comp_inverse : ∀ g : Fin 8, comp (inv g) g = 0 ∧ comp g (inv g) = 0 := by
  decide +kernel

def cellEquiv (g : Fin 8) : Fin 24 ≃ Fin 24 where
  toFun := perm g
  invFun := perm (inv g)
  left_inv := perm_inverse g
  right_inv i := by simpa only [inverse_inverse] using perm_inverse (inv g) i

/-- Every source vertex maps to an actual vertex of the designated target cell. -/
theorem vertex_action_checked : ∀ g : Fin 8, ∀ i : Fin 24,
    (vertices i).all (fun p => decide (action g p ∈ vertices (perm g i))) = true := by
  decide +kernel

theorem action_cast (g : Fin 8) (p : ℚ × ℚ) :
    realPoint (action g p) = action g (realPoint p) := by
  fin_cases g <;> ext <;>
    simp [action,realPoint,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]

theorem action_inverse (g : Fin 8) (p : ℝ × ℝ) : action (inv g) (action g p) = p := by
  fin_cases g <;> ext <;> simp [inv,action]

/-- Every square symmetry preserves affine combinations whose weights sum to one. -/
theorem action_affine (g : Fin 8) (p q : ℝ × ℝ) (a b : ℝ) (hab : a+b=1) :
    action g (a • p + b • q) = a • action g p + b • action g q := by
  fin_cases g <;> ext <;> simp [action] <;> nlinarith only [hab]

theorem action_comp (g h : Fin 8) (p : ℝ × ℝ) :
    action (comp g h) p = action g (action h p) := by
  fin_cases g <;> fin_cases h <;> ext <;> simp [comp,action]

/-- Vertex checking lifts to the entire real closed hull, not just listed points. -/
theorem action_mem_cell (g : Fin 8) (i : Fin 24) {p : ℝ × ℝ}
    (hp : p ∈ cell i) : action g p ∈ cell (perm g i) := by
  let T := cell (perm g i)
  have ht : Convex ℝ T := convex_convexHull ℝ _
  have hpre : Convex ℝ {x | action g x ∈ T} := by
    intro x hx y hy a b ha hb hab
    change action g (a • x+b • y) ∈ T
    rw [action_affine g x y a b hab]
    exact ht hx hy ha hb hab
  apply convexHull_min (t := {x | action g x ∈ T}) ?_ hpre hp
  rintro _ ⟨q,hq,rfl⟩
  change action g (realPoint q) ∈ T
  rw [← action_cast]
  apply subset_convexHull ℝ _
  refine ⟨action g q,?_,rfl⟩
  exact of_decide_eq_true ((List.all_eq_true.mp (vertex_action_checked g i)) q hq)

/-- Exact equality of the transformed cell and its finite permutation image. -/
theorem action_cell_image (g : Fin 8) (i : Fin 24) :
    action g '' cell i = cell (perm g i) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact action_mem_cell g i hp
  · intro q hq
    refine ⟨action (inv g) q,?_,?_⟩
    · simpa only [perm_inverse] using action_mem_cell (inv g) (perm g i) hq
    · simpa only [inverse_inverse] using action_inverse (inv g) q

end Sq17.CellSymmetry

end

/- Sq17Lean.PropagationPolygonReplace -/
section


/-! Finite checked replacement of a row's center polygon. Both sides of the
cut are covered: removed poses collide, retained poses lie in the new polygon. -/
namespace Sq17.Propagation

def polygonReplaceCheck (before after removed kept : List (ℚ × ℚ))
    (r : CoreRowCertificate) (partners : List PolygonPartnerCertificate)
    (n : ℕ) (a b q : ℚ) (keepWitness : (ℚ × ℚ) → HullTriangleWitness) : Bool :=
  rationalClipCheck before removed a b q &&
  rationalClipCheck before kept (-a) (-b) (-q) &&
  kept.all (fun p => triangleHullCheck after p (keepWitness p)) &&
  polygonBatchCheck removed r partners n

/-- The unchecked generator supplies only finite data. No removed-piece or
retained-piece coverage premise is needed once this certificate accepts.
`rest` represents the owner's other live rows. -/
theorem polygonReplace_prune {Owner : Type*} [DecidableEq Owner]
    (D : Owner → Set AnglePose) (p : Owner → AnglePose) (i j : Owner)
    (rest : Set AnglePose) (before after removed kept : List (ℚ × ℚ))
    (r : CoreRowCertificate) (partners : List PolygonPartnerCertificate)
    (n : ℕ) (a b q : ℚ) (keepWitness : (ℚ × ℚ) → HullTriangleWitness)
    (hc : polygonReplaceCheck before after removed kept r partners n a b q
      keepWitness = true)
    (hrep : Represents D p)
    (hpair : Disjoint (interior (p i).square) (interior (p j).square))
    (hsource : D i ⊆ rest ∪ polygonRowRegion before r)
    (hpartner : D j ⊆ polygonPartnerRegion partners) :
    Represents (Function.update D i (rest ∪ polygonRowRegion after r)) p := by
  simp only [polygonReplaceCheck, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨hremove,hkeep⟩,htriangle⟩,hbatch⟩
  apply polygonBatch_prune D p i j _ removed r partners n hbatch hrep hpair
    ?_ hpartner
  intro z hz hnot
  rcases hsource hz with hr | hs
  · exact False.elim (hnot (Or.inl hr))
  · by_cases hcut : (a : ℝ)*z.center.1+(b : ℝ)*z.center.2 < (q : ℝ)
    · exact ⟨rationalClipCheck_sound before removed a b q hremove z.center hs.1 hcut,
        hs.2⟩
    · have hclosed : ((-a : ℚ) : ℝ)*z.center.1+((-b : ℚ) : ℝ)*z.center.2 ≤
          ((-q : ℚ) : ℝ) := by
        push_cast
        linarith
      have hkept := rationalClipCheck_sound_closed before kept (-a) (-b) (-q)
        hkeep z.center hs.1 hclosed
      have hafter := triangleHullCheck_list_sound kept after keepWitness htriangle hkept
      exact False.elim (hnot (Or.inr ⟨hafter,hs.2⟩))

end Sq17.Propagation

end

/- Sq17Lean.PropagationState -/
section

/-! Concrete finite row domains and checked binding to the live partner state.
These state lemmas do not assume correctness of a trace parser or exporter. -/
namespace Sq17.Propagation

structure PolygonRow where
  vertices : List (ℚ × ℚ)
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def PolygonRow.region (r : PolygonRow) : Set AnglePose :=
  {p | p.center ∈ convexHull ℝ (realPoint '' {v | v ∈ r.vertices}) ∧
    p.angle ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ)}

def PolygonRow.ofCertificate (vertices : List (ℚ × ℚ))
    (r : CoreRowCertificate) : PolygonRow := ⟨vertices,r.lo,r.hi⟩

def rowsRegion (rows : List PolygonRow) : Set AnglePose :=
  {p | ∃ r ∈ rows, p ∈ r.region}

def stateDomains {Owner : Type*} (S : Owner → List PolygonRow) : Owner → Set AnglePose :=
  fun i => rowsRegion (S i)

def livePartnerCheck (rows : List PolygonRow)
    (partners : List PolygonPartnerCertificate) : Bool :=
  rows.all fun r => partners.any fun t => decide
    (r.vertices = t.vertices ∧ t.row.lo ≤ r.lo ∧ r.hi ≤ t.row.hi)

theorem livePartnerCheck_sound (rows : List PolygonRow)
    (partners : List PolygonPartnerCertificate)
    (hc : livePartnerCheck rows partners = true) :
    rowsRegion rows ⊆ polygonPartnerRegion partners := by
  intro p hp
  rcases hp with ⟨r,hr,hp⟩
  have hall := List.all_eq_true.mp hc
  rcases List.any_eq_true.mp (hall r hr) with ⟨t,ht,hcov⟩
  have hcov' : r.vertices = t.vertices ∧ t.row.lo ≤ r.lo ∧ r.hi ≤ t.row.hi :=
    of_decide_eq_true hcov
  refine ⟨t,ht,?_,?_,?_⟩
  · simpa only [← hcov'.1] using hp.1
  · exact (show (t.row.lo : ℝ) ≤ (r.lo : ℝ) by exact_mod_cast hcov'.2.1).trans hp.2.1
  · exact hp.2.2.trans (show (r.hi : ℝ) ≤ (t.row.hi : ℝ) by exact_mod_cast hcov'.2.2)

theorem rowsRegion_replace (preRows suffix : List PolygonRow) (r : PolygonRow) :
    rowsRegion (preRows ++ r :: suffix) = rowsRegion (preRows ++ suffix) ∪ r.region := by
  ext p
  simp only [rowsRegion, Set.mem_setOf_eq, List.mem_append, List.mem_cons, Set.mem_union]
  aesop

/-- Concrete row replacement preserves every represented packing. Source
selection is an exact list equality, and every live partner row is checked. -/
theorem polygonStateReplace_prune {Owner : Type*} [DecidableEq Owner]
    (S : Owner → List PolygonRow) (p : Owner → AnglePose) (i j : Owner)
    (preRows suffix : List PolygonRow) (before after removed kept : List (ℚ × ℚ))
    (r : CoreRowCertificate) (partners : List PolygonPartnerCertificate)
    (n : ℕ) (a b q : ℚ) (keepWitness : (ℚ × ℚ) → HullTriangleWitness)
    (hc : polygonReplaceCheck before after removed kept r partners n a b q
      keepWitness = true)
    (hsource : S i = preRows ++ PolygonRow.ofCertificate before r :: suffix)
    (hpartners : livePartnerCheck (S j) partners = true)
    (hrep : Represents (stateDomains S) p)
    (hpair : Disjoint (interior (p i).square) (interior (p j).square)) :
    Represents (stateDomains (Function.update S i
      (preRows ++ PolygonRow.ofCertificate after r :: suffix))) p := by
  have hs : stateDomains S i ⊆ rowsRegion (preRows ++ suffix) ∪ polygonRowRegion before r := by
    rw [stateDomains, hsource, rowsRegion_replace]
    exact Set.Subset.rfl
  have hp := polygonReplace_prune (stateDomains S) p i j (rowsRegion (preRows ++ suffix))
    before after removed kept r partners n a b q keepWitness hc hrep hpair hs
    (livePartnerCheck_sound (S j) partners hpartners)
  have heq : stateDomains (Function.update S i
      (preRows ++ PolygonRow.ofCertificate after r :: suffix)) =
      Function.update (stateDomains S) i (rowsRegion (preRows ++ suffix) ∪ polygonRowRegion after r) := by
    funext k
    by_cases h : k = i
    · subst k
      simp only [stateDomains, Function.update_self, rowsRegion_replace]
      rfl
    · simp only [stateDomains, Function.update_of_ne h]
  rw [heq]
  exact hp

end Sq17.Propagation

end

/- Sq17Lean.WallSquareSymmetry -/
section

namespace Sq17.CellSymmetry
open Sq17.Propagation

def direction (g : Fin 8) (u : ℝ × ℝ) : ℝ × ℝ :=
  match g.val with
  | 0 => u
  | 1 => (-u.1,u.2)
  | 2 => (u.1,-u.2)
  | 3 => (-u.1,-u.2)
  | 4 => (u.2,u.1)
  | 5 => (-u.2,u.1)
  | 6 => (u.2,-u.1)
  | _ => (-u.2,-u.1)

noncomputable def homeomorph (g : Fin 8) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := action g
  invFun := action (inv g)
  left_inv := action_inverse g
  right_inv p := by simpa only [inverse_inverse] using action_inverse (inv g) p
  continuous_toFun := by
    change Continuous (fun p => action g p)
    fin_cases g <;> simp only [action] <;> fun_prop
  continuous_invFun := by
    change Continuous (fun p => action (inv g) p)
    fin_cases g <;> simp [inv,action] <;> constructor <;> fun_prop

theorem direction_unit (g : Fin 8) (u : ℝ × ℝ) (hu : u.1^2+u.2^2=1) :
    (direction g u).1^2+(direction g u).2^2=1 := by
  fin_cases g <;> simp [direction] <;> nlinarith only [hu]

theorem action_mem_square (g : Fin 8) (p u z : ℝ × ℝ) :
    action g z ∈ Sq17.sq (action g p).1 (action g p).2
      (direction g u).1 (direction g u).2 ↔ z ∈ Sq17.sq p.1 p.2 u.1 u.2 := by
  fin_cases g <;> simp only [action,direction,Sq17.sq,Set.mem_ofPred_eq,abs_le] <;>
    constructor <;> intro h <;> rcases h with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ <;>
    constructor <;> constructor <;> nlinarith only [h1,h2,h3,h4]

theorem action_square_image (g : Fin 8) (p u : ℝ × ℝ) :
    action g '' Sq17.sq p.1 p.2 u.1 u.2 =
      Sq17.sq (action g p).1 (action g p).2 (direction g u).1 (direction g u).2 := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (action_mem_square g p u x).2 hx
  · intro hz
    obtain ⟨x,rfl⟩ := (homeomorph g).surjective z
    exact ⟨x,(action_mem_square g p u x).1 hz,rfl⟩

theorem action_square_disjoint (g : Fin 8) (p q u v : ℝ × ℝ)
    (hd : Disjoint (interior (Sq17.sq p.1 p.2 u.1 u.2))
      (interior (Sq17.sq q.1 q.2 v.1 v.2))) :
    Disjoint (interior (Sq17.sq (action g p).1 (action g p).2
      (direction g u).1 (direction g u).2))
      (interior (Sq17.sq (action g q).1 (action g q).2
      (direction g v).1 (direction g v).2)) := by
  rw [← action_square_image,← action_square_image]
  change Disjoint (interior ((homeomorph g) '' _)) (interior ((homeomorph g) '' _))
  rw [← (homeomorph g).image_interior,← (homeomorph g).image_interior]
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hxy : y = x := (homeomorph g).injective he
  exact Set.disjoint_left.mp hd hx (hxy ▸ hy)

theorem action_mem_container (g : Fin 8) (z : ℝ × ℝ)
    (hz : z ∈ containerBox (1169/250)) : action g z ∈ containerBox (1169/250) := by
  fin_cases g <;> simp only [action,containerBox,Set.mem_ofPred_eq] at * <;>
    rcases hz with ⟨h1,h2,h3,h4⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem action_square_fit (g : Fin 8) (p u : ℝ × ℝ)
    (hfit : Sq17.sq p.1 p.2 u.1 u.2 ⊆ containerBox (1169/250)) :
    Sq17.sq (action g p).1 (action g p).2 (direction g u).1 (direction g u).2 ⊆
      containerBox (1169/250) := by
  rw [← action_square_image]
  rintro _ ⟨z,hz,rfl⟩
  exact action_mem_container g z (hfit hz)

end Sq17.CellSymmetry
end

/- Sq17Lean.ExactWallCapacity -/
section


/-! Capacity one for all sixteen exact wall cells. The finite vertex and
symmetry checks are kernel reductions; all hulls and square interiors are real. -/
namespace Sq17.ExactCells
open Sq17.Propagation Sq17.WallCapacity Sq17.CellSymmetry

def wallCanonical : Fin 3 → Fin 24 := ![0,4,8]
def wallWidth : Fin 3 → ℚ := ![79/100,529/750,257/375]
def wallDepth : Fin 3 → ℚ := ![79/100,911/1000,93/100]
def wallStart : Fin 3 → ℚ := ![1/2,129/100,2993/1500]
def wallClass : Fin 16 → Fin 3 := ![0,0,0,0,1,1,1,1,2,2,2,2,1,1,1,1]
def wallAction : Fin 16 → Fin 8 := ![0,1,2,3,0,2,4,6,0,2,4,6,1,3,5,7]

theorem wall_action_checked : ∀ i : Fin 16,
    perm (wallAction i) (wallIndex i) = wallCanonical (wallClass i) := by decide +kernel

theorem wall_vertex_bounds_checked : ∀ k : Fin 3,
    (vertices (wallCanonical k)).all (fun p => decide
      (wallStart k ≤ p.1 ∧ p.1 ≤ wallStart k+wallWidth k ∧
        p.2 ≤ 1/2+wallDepth k)) = true := by decide +kernel

theorem wall_cell_bounds (k : Fin 3) (p : ℝ × ℝ) (hp : p ∈ cell (wallCanonical k)) :
    (wallStart k : ℝ) ≤ p.1 ∧ p.1 ≤ (wallStart k : ℝ)+(wallWidth k : ℝ) ∧
      p.2 ≤ 1/2+(wallDepth k : ℝ) := by
  have hc : Convex ℝ {p : ℝ × ℝ | (wallStart k : ℝ) ≤ p.1 ∧
      p.1 ≤ (wallStart k : ℝ)+(wallWidth k : ℝ) ∧ p.2 ≤ 1/2+(wallDepth k : ℝ)} := by
    intro x hx y hy a b ha hb hab
    change (wallStart k : ℝ) ≤ a*x.1+b*y.1 ∧
      a*x.1+b*y.1 ≤ (wallStart k : ℝ)+(wallWidth k : ℝ) ∧
      a*x.2+b*y.2 ≤ 1/2+(wallDepth k : ℝ)
    have he : b = 1-a := by linarith
    subst b
    refine ⟨?_,?_,?_⟩
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.1),mul_nonneg hb (sub_nonneg.mpr hy.1)]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.1),mul_nonneg hb (sub_nonneg.mpr hy.2.1)]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.2),mul_nonneg hb (sub_nonneg.mpr hy.2.2)]
  apply convexHull_min (t := {p : ℝ × ℝ | _}) ?_ hc hp
  rintro _ ⟨v,hv,rfl⟩
  have h := of_decide_eq_true ((List.all_eq_true.mp (wall_vertex_bounds_checked k)) v hv)
  change (wallStart k : ℝ) ≤ (v.1 : ℝ) ∧
    (v.1 : ℝ) ≤ (wallStart k : ℝ)+(wallWidth k : ℝ) ∧
    (v.2 : ℝ) ≤ 1/2+(wallDepth k : ℝ)
  refine ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.1,?_⟩
  have hc3 := (Rat.cast_le (K := ℝ)).mpr h.2.2
  norm_num only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at hc3
  exact hc3

theorem wall_parameters (k : Fin 3) :
    (1/2 : ℝ) ≤ wallWidth k ∧ (wallWidth k : ℝ) < 1 ∧
    (1/2 : ℝ) ≤ wallDepth k ∧ (wallDepth k : ℝ) < 1 ∧
    0 < 1/4-((wallWidth k : ℝ)-1/2)^2-((wallDepth k : ℝ)-1/2)^2 ∧
    ∀ b : ℝ, 0 ≤ b → b ≤ 1 → 0 < wallPoly (wallWidth k) (wallDepth k) b := by
  fin_cases k
  · norm_num [wallWidth,wallDepth]
    exact corner_poly_pos
  · norm_num [wallWidth,wallDepth]
    exact outer_poly_pos
  · norm_num [wallWidth,wallDepth]
    exact middle_poly_pos

/-- The actual sixteen wall cells have capacity one in the cover container. -/
theorem wall_capacity : WallCapacity := by
  intro i p q θ φ hpfit hqfit hp hq hdis
  let g := wallAction i
  let k := wallClass i
  let u : ℝ × ℝ := (Real.cos θ,Real.sin θ)
  let v : ℝ × ℝ := (Real.cos φ,Real.sin φ)
  have hpc : action g p ∈ cell (wallCanonical k) := by
    simpa only [g,k,wall_action_checked] using action_mem_cell g (wallIndex i) hp
  have hqc : action g q ∈ cell (wallCanonical k) := by
    simpa only [g,k,wall_action_checked] using action_mem_cell g (wallIndex i) hq
  have hpb := wall_cell_bounds k (action g p) hpc
  have hqb := wall_cell_bounds k (action g q) hqc
  have hu : u.1^2+u.2^2=1 := by dsimp [u]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hv : v.1^2+v.2^2=1 := by dsimp [v]; nlinarith [Real.sin_sq_add_cos_sq φ]
  have hpf := action_square_fit g p u hpfit
  have hqf := action_square_fit g q v hqfit
  obtain ⟨hw,hw1,hd,hd1,hslack,hpoly⟩ := wall_parameters k
  exact wall_rectangle_capacity (wallWidth k) (wallDepth k) (wallStart k)
    (action g p) (action g q) (direction g u).1 (direction g u).2
    (direction g v).1 (direction g v).2 hw hw1 hd hd1 hslack hpoly
    (direction_unit g u hu) (direction_unit g v hv)
    (fun z hz => (hpf hz).2.2.1) (fun z hz => (hqf hz).2.2.1)
    ⟨hpb.1,hpb.2.1⟩ ⟨hqb.1,hqb.2.1⟩ hpb.2.2 hqb.2.2
    (action_square_disjoint g p q u v hdis)

end Sq17.ExactCells

end

/- Sq17Lean.PropagationStateSeed -/
section

/-! Finite checked initialization from a rational cell polygon and a closed
angle interval. Converting arbitrary square directions into that angle interval
and placing centers in the supplied cells are explicit, separate obligations. -/
namespace Sq17.Propagation

/-- Ordered closed intervals may overlap. Each next interval must start no
later than the current covered endpoint; at least one row must cover the end. -/
def angleRowsCoverCheck (lo hi : ℚ) : List PolygonRow → Bool
  | [] => false
  | r :: rows => decide (r.lo ≤ lo) &&
      (decide (hi ≤ r.hi) || angleRowsCoverCheck r.hi hi rows)

theorem angleRowsCoverCheck_sound (lo hi : ℚ) (rows : List PolygonRow)
    (hc : angleRowsCoverCheck lo hi rows = true) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (lo : ℝ) (hi : ℝ)) :
    ∃ r ∈ rows, θ ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ) := by
  induction rows generalizing lo with
  | nil => simp [angleRowsCoverCheck] at hc
  | cons r rows ih =>
    have hh := Bool.and_eq_true_iff.mp hc
    have hlo : (r.lo : ℝ) ≤ lo := by exact_mod_cast of_decide_eq_true hh.1
    by_cases hright : θ ≤ (r.hi : ℝ)
    · exact ⟨r, List.mem_cons_self, hlo.trans hθ.1, hright⟩
    · have hrest : angleRowsCoverCheck r.hi hi rows = true := by
        rcases Bool.or_eq_true_iff.mp hh.2 with hstop | hnext
        · have hhi : (hi : ℝ) ≤ r.hi := by exact_mod_cast of_decide_eq_true hstop
          exact (hright (hθ.2.trans hhi)).elim
        · exact hnext
      obtain ⟨s, hs, hsθ⟩ := ih r.hi hrest ⟨(lt_of_not_ge hright).le, hθ.2⟩
      exact ⟨s, List.mem_cons_of_mem r hs, hsθ⟩

def polygonSeedCheck (cell : List (ℚ × ℚ)) (rows : List PolygonRow)
    (lo hi : ℚ) (witness : PolygonRow → (ℚ × ℚ) → HullTriangleWitness) : Bool :=
  angleRowsCoverCheck lo hi rows && rows.all (fun r =>
    cell.all (fun v => triangleHullCheck r.vertices v (witness r v)))

theorem polygonSeedCheck_sound (cell : List (ℚ × ℚ)) (rows : List PolygonRow)
    (lo hi : ℚ) (witness : PolygonRow → (ℚ × ℚ) → HullTriangleWitness)
    (hc : polygonSeedCheck cell rows lo hi witness = true) (p : AnglePose)
    (hcenter : p.center ∈ convexHull ℝ (realPoint '' {v | v ∈ cell}))
    (hangle : p.angle ∈ Set.Icc (lo : ℝ) (hi : ℝ)) :
    p ∈ rowsRegion rows := by
  have hh := Bool.and_eq_true_iff.mp hc
  obtain ⟨r, hr, hθ⟩ := angleRowsCoverCheck_sound lo hi rows hh.1 p.angle hangle
  have hpoly := triangleHullCheck_list_sound cell r.vertices (witness r)
    ((List.all_eq_true.mp hh.2) r hr)
  exact ⟨r, hr, hpoly hcenter, hθ⟩

/-- A generic state is seeded once each owner's finite check passes and its
actual center and angle satisfy the declared cell and angle assumptions. -/
theorem polygonStateSeedCheck_sound {Owner : Type*}
    (cells : Owner → List (ℚ × ℚ)) (S : Owner → List PolygonRow)
    (lo hi : ℚ) (witness : Owner → PolygonRow → (ℚ × ℚ) → HullTriangleWitness)
    (hc : ∀ i, polygonSeedCheck (cells i) (S i) lo hi (witness i) = true)
    (p : Owner → AnglePose)
    (hcenter : ∀ i, (p i).center ∈ convexHull ℝ (realPoint '' {v | v ∈ cells i}))
    (hangle : ∀ i, (p i).angle ∈ Set.Icc (lo : ℝ) (hi : ℝ)) :
    Represents (stateDomains S) p := by
  intro i
  exact polygonSeedCheck_sound (cells i) (S i) lo hi (witness i) (hc i)
    (p i) (hcenter i) (hangle i)

end Sq17.Propagation

end

/- Sq17Lean.PropagationAngleNormalize -/
section



/-! Unit-square direction normalization preserves the actual closed square.
The selected angle lies in `[-π/4, π/4]`, hence in the rational outer interval
used by the initial rows of the expanded A trace. -/
namespace Sq17.Propagation

theorem square_neg_direction (cx cy ux uy : ℝ) :
    Sq17.sq cx cy (-ux) (-uy) = Sq17.sq cx cy ux uy := by
  ext p
  have h₁ : (p.1-cx)*(-ux)+(p.2-cy)*(-uy) = -((p.1-cx)*ux+(p.2-cy)*uy) := by ring
  have h₂ : (p.2-cy)*(-ux)-(p.1-cx)*(-uy) = -((p.2-cy)*ux-(p.1-cx)*uy) := by ring
  simp only [Sq17.sq, Set.mem_ofPred_eq, h₁, h₂, abs_neg]

theorem square_quarter_turn (cx cy ux uy : ℝ) :
    Sq17.sq cx cy (-uy) ux = Sq17.sq cx cy ux uy := by
  ext p
  have h₁ : (p.1-cx)*(-uy)+(p.2-cy)*ux = (p.2-cy)*ux-(p.1-cx)*uy := by ring
  have h₂ : (p.2-cy)*(-uy)-(p.1-cx)*ux = -((p.1-cx)*ux+(p.2-cy)*uy) := by ring
  simp only [Sq17.sq, Set.mem_ofPred_eq, h₁, h₂, abs_neg, and_comm]

theorem square_angle_quarter_turn (cx cy θ : ℝ) :
    Sq17.sq cx cy (Real.cos (θ+Real.pi/2)) (Real.sin (θ+Real.pi/2)) =
      Sq17.sq cx cy (Real.cos θ) (Real.sin θ) := by
  simpa only [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] using
    square_quarter_turn cx cy (Real.cos θ) (Real.sin θ)

theorem square_angle_normalize_half (cx cy θ : ℝ)
    (hθ : θ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)) :
    ∃ φ ∈ Set.Icc (-(Real.pi/4)) (Real.pi/4),
      Sq17.sq cx cy (Real.cos φ) (Real.sin φ) =
        Sq17.sq cx cy (Real.cos θ) (Real.sin θ) := by
  by_cases hlo : θ < -(Real.pi/4)
  · exact ⟨θ+Real.pi/2, ⟨by linarith [hθ.1], by linarith⟩,
      square_angle_quarter_turn cx cy θ⟩
  · by_cases hhi : Real.pi/4 < θ
    · refine ⟨θ-Real.pi/2, ⟨by linarith, by linarith [hθ.2]⟩, ?_⟩
      have h := square_angle_quarter_turn cx cy (θ-Real.pi/2)
      rw [sub_add_cancel] at h
      exact h.symm
    · exact ⟨θ, ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩, rfl⟩

theorem square_unit_direction_normalize (cx cy ux uy : ℝ)
    (hunit : ux^2+uy^2 = 1) :
    ∃ θ ∈ Set.Icc (-(Real.pi/4)) (Real.pi/4),
      Sq17.sq cx cy (Real.cos θ) (Real.sin θ) = Sq17.sq cx cy ux uy := by
  have hnonneg (a b : ℝ) (ha : 0 ≤ a) (hu : a^2+b^2 = 1) :
      Sq17.sq cx cy (Real.cos (Real.arcsin b)) (Real.sin (Real.arcsin b)) =
        Sq17.sq cx cy a b := by
    have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
    have hs := Real.sin_arcsin hb.1 hb.2
    have hc : Real.cos (Real.arcsin b) = a := by
      have ht := Real.sin_sq_add_cos_sq (Real.arcsin b)
      rw [hs] at ht
      nlinarith [Real.cos_arcsin_nonneg b]
    rw [hc, hs]
  by_cases hx : 0 ≤ ux
  · obtain ⟨θ, hθ, heq⟩ := square_angle_normalize_half cx cy (Real.arcsin uy)
      ⟨Real.neg_pi_div_two_le_arcsin uy, Real.arcsin_le_pi_div_two uy⟩
    exact ⟨θ, hθ, heq.trans (hnonneg ux uy hx hunit)⟩
  · obtain ⟨θ, hθ, heq⟩ := square_angle_normalize_half cx cy (Real.arcsin (-uy))
      ⟨Real.neg_pi_div_two_le_arcsin (-uy), Real.arcsin_le_pi_div_two (-uy)⟩
    refine ⟨θ, hθ, heq.trans ((hnonneg (-ux) (-uy) (by linarith) ?_).trans
      (square_neg_direction cx cy ux uy))⟩
    nlinarith

def initialAngleRadius : ℚ := 884279719004579 / 1125899906842624

theorem pi_div_four_lt_initialAngleRadius : Real.pi/4 < (initialAngleRadius : ℝ) := by
  have hp := Real.pi_lt_d20
  norm_num [initialAngleRadius] at *
  linarith

theorem square_unit_direction_normalize_initial (cx cy ux uy : ℝ)
    (hunit : ux^2+uy^2 = 1) :
    ∃ θ ∈ Set.Icc (-(initialAngleRadius : ℝ)) (initialAngleRadius : ℝ),
      Sq17.sq cx cy (Real.cos θ) (Real.sin θ) = Sq17.sq cx cy ux uy := by
  obtain ⟨θ, hθ, heq⟩ := square_unit_direction_normalize cx cy ux uy hunit
  have hp := pi_div_four_lt_initialAngleRadius
  exact ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, heq⟩

/-- Every family of actual unit squares with centers in the checked cell hulls
has a represented angle-pose family with the same centers and closed squares.
Consequently containment and interior-disjointness can be transported by equality. -/
theorem polygonSeedCheck_represents_unit_squares {Owner : Type*}
    (cells : Owner → List (ℚ × ℚ)) (S : Owner → List PolygonRow)
    (witness : Owner → PolygonRow → (ℚ × ℚ) → HullTriangleWitness)
    (hc : ∀ i, polygonSeedCheck (cells i) (S i) (-initialAngleRadius)
      initialAngleRadius (witness i) = true)
    (c u : Owner → ℝ × ℝ) (hunit : ∀ i, (u i).1^2+(u i).2^2 = 1)
    (hcenter : ∀ i, c i ∈ convexHull ℝ (realPoint '' {v | v ∈ cells i})) :
    ∃ p : Owner → AnglePose, Represents (stateDomains S) p ∧
      (∀ i, (p i).center = c i) ∧
      ∀ i, (p i).square = Sq17.sq (c i).1 (c i).2 (u i).1 (u i).2 := by
  choose θ hθ heq using fun i =>
    square_unit_direction_normalize_initial (c i).1 (c i).2 (u i).1 (u i).2 (hunit i)
  refine ⟨fun i => ⟨c i, θ i⟩, ?_, fun _ => rfl, heq⟩
  apply polygonStateSeedCheck_sound cells S (-initialAngleRadius) initialAngleRadius
    witness hc (fun i => ⟨c i, θ i⟩) hcenter
  intro i
  simpa only [Rat.cast_neg] using hθ i

end Sq17.Propagation

end

/- Sq17Lean.PackingCellReduction -/
section


/-! Unconditional reduction of actual unit-square packings to seventeen distinct
cells. All 24 capacity obligations and the pointwise cover are proved imports. -/
namespace Sq17.ExactCells
open Sq17.Propagation

theorem unit_packing_cell_subset (side : ℝ) (hside : side ≤ 1169/250)
    (p u : Fin 17 → ℝ × ℝ) (hunit : ∀ i, (u i).1^2+(u i).2^2=1)
    (hfit : ∀ i, Sq17.sq (p i).1 (p i).2 (u i).1 (u i).2 ⊆ containerBox side)
    (hdis : ∀ i j, i ≠ j → Disjoint
      (interior (Sq17.sq (p i).1 (p i).2 (u i).1 (u i).2))
      (interior (Sq17.sq (p j).1 (p j).2 (u j).1 (u j).2))) :
    ∃ occupied : Finset (Fin 24), occupied.card = 17 ∧
      ∃ assign : Fin 17 → Fin 24, Function.Injective assign ∧
        ∀ i, assign i ∈ occupied ∧ p i ∈ cell (assign i) := by
  choose θ hθ heq using fun i => square_unit_direction_normalize
    (p i).1 (p i).2 (u i).1 (u i).2 (hunit i)
  apply exists_seventeen_cell_subset wall_capacity p θ
  · intro i z hz
    rw [heq i] at hz
    have hh := hfit i hz
    exact ⟨hh.1,hh.2.1.trans hside,hh.2.2.1,hh.2.2.2.trans hside⟩
  · intro i j hij
    rw [heq i,heq j]
    exact hdis i j hij

/-- Set-valued formulation using the project's original IsUnitSquare predicate.
The returned centers and directions describe exactly the supplied square sets. -/
theorem square_packing_cell_subset (side : ℝ) (hside : side ≤ 1169/250)
    (Q : Fin 17 → Set (ℝ × ℝ)) (hunit : ∀ i, Sq17.IsUnitSquare (Q i))
    (hfit : ∀ i, Q i ⊆ containerBox side)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) :
    ∃ p u : Fin 17 → ℝ × ℝ,
      (∀ i, (u i).1^2+(u i).2^2=1 ∧ Q i = Sq17.sq (p i).1 (p i).2 (u i).1 (u i).2) ∧
      ∃ occupied : Finset (Fin 24), occupied.card = 17 ∧
        ∃ assign : Fin 17 → Fin 24, Function.Injective assign ∧
          ∀ i, assign i ∈ occupied ∧ p i ∈ cell (assign i) := by
  choose cx cy ux uy hn he using hunit
  let p : Fin 17 → ℝ × ℝ := fun i => (cx i,cy i)
  let u : Fin 17 → ℝ × ℝ := fun i => (ux i,uy i)
  refine ⟨p,u,fun i => ⟨hn i,he i⟩,?_⟩
  apply unit_packing_cell_subset side hside p u hn
  · intro i
    dsimp [p,u]
    rw [←he i]
    exact hfit i
  · intro i j hij
    dsimp [p,u]
    rw [←he i,←he j]
    exact hdis i j hij

end Sq17.ExactCells
end

#print axioms Sq17.ExactCells.unit_packing_cell_subset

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

namespace SquarePackingFrozenCells

/-- Apply Fitzharding's 24-cell reduction directly to the frozen desk data.
The output records the original centers, with no change of their labels. -/
theorem occupied_cells (x y a b : Fin 17 → ℝ)
    (bounds : ∀ i, a i^2+b i^2=1 ∧ |a i|+|b i| ≤ 2*x i ∧
      |a i|+|b i| ≤ 2*((467553/100000 : ℝ)-x i) ∧ |a i|+|b i| ≤ 2*y i ∧
      |a i|+|b i| ≤ 2*((467553/100000 : ℝ)-y i))
    (separated : ∀ i j, i ≠ j → ∀ X Y,
      |a i*(X-x i)+b i*(Y-y i)| < 1/2 ∧ |-b i*(X-x i)+a i*(Y-y i)| < 1/2 →
      ¬ (|a j*(X-x j)+b j*(Y-y j)| < 1/2 ∧ |-b j*(X-x j)+a j*(Y-y j)| < 1/2)) :
    ∃ occupied : Finset (Fin 24), occupied.card = 17 ∧
      ∃ assign : Fin 17 → Fin 24, Function.Injective assign ∧
        ∀ i, assign i ∈ occupied ∧ (x i, y i) ∈ Sq17.ExactCells.cell (assign i) := by
  obtain ⟨unit, fit, dis⟩ :=
    DeskCellBridge.to_geometric_input (467553/100000) x y a b bounds separated
  exact Sq17.ExactCells.unit_packing_cell_subset (467553/100000) (by norm_num)
    (fun i => (x i, y i)) (fun i => (a i, b i)) unit fit dis

#print axioms occupied_cells

end SquarePackingFrozenCells
