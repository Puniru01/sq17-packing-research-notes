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
F2 at 4.676 and the 4.67553 desk. The 24-cell vertices, square support and
separation proofs below are from Oscar Fitzharding, sq17-lean, release v1.0.0,
commit 0a7167efa8dcae7fa73855890630fb7e2de550ed, via the local Lean 4.36 port.
Source: https://github.com/ofitzharding/sq17-lean
The F2 rectangle certificate and its proof rules follow the credited sections.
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

namespace Sq17

def sq (cx cy ux uy : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1 - cx) * ux + (p.2 - cy) * uy| ≤ 1/2 ∧ |(p.2 - cy) * ux - (p.1 - cx) * uy| ≤ 1/2}

end Sq17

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

def realPoint (p : ℚ × ℚ) : ℝ × ℝ := (p.1, p.2)

def dotMap (a b : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun p := a * p.1 + b * p.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r x := by simp; ring

end Sq17.Propagation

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

namespace Sq17.CellCover

open Sq17.Propagation

def polygon (V : Fin 24 → List (ℚ × ℚ)) (i : Fin 24) : Set (ℝ × ℝ) :=
  convexHull ℝ (realPoint '' {v | v ∈ V i})

end Sq17.CellCover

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

def cell (i : Fin 24) : Set (ℝ × ℝ) := polygon vertices i

end Sq17.ExactCells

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

/-! Rectangular interval proof rules. All endpoints are thousandths.
The geometry needed to use the finite proof is explicit in Model. -/
namespace F2

structure Box where
  x : Nat
  X : Nat
  y : Nat
  Y : Nat
  deriving DecidableEq

def lo (b : Box) (vertical : Bool) (z : Nat) : Box :=
  if vertical then {b with Y := z} else {b with X := z}

def hi (b : Box) (vertical : Bool) (z : Nat) : Box :=
  if vertical then {b with y := z} else {b with x := z}

def radius (u : Box) : Nat :=
  500000 / min 1415 (2 * min (min u.X (4676-u.x)) (min u.Y (4676-u.y)))

def badPair (u v : Box) : Bool :=
  let x := max (u.X-v.x) (v.X-u.x)
  let y := max (u.Y-v.y) (v.Y-u.y)
  let a := radius u
  let b := radius v
  let circleSquare := fun r => (x-r)*(x-r) + (y-r)*(y-r) < 250000
  decide (x*x+y*y < 1000000 ∨ max x y < a+b ∨ circleSquare a ∨ circleSquare b)

structure Facet where
  a : Int
  b : Int
  c : Int

def outside (f : Facet) (u : Box) : Bool :=
  decide (f.c < f.a * ((if 0 ≤ f.a then u.x else u.X : Nat) : Int) +
                f.b * ((if 0 ≤ f.b then u.y else u.Y : Nat) : Int))

structure Data where
  root : Nat → Box
  facet : Nat → Nat → Facet

structure Model (d : Data) where
  here : Nat → Box → Prop
  root : ∀ j, j < 11 → here j (d.root j)
  split : ∀ j v axis z, here j v → here j (lo v axis z) ∨ here j (hi v axis z)
  polygon : ∀ i u k, outside (d.facet i k) u = true → ¬here i u
  pair : ∀ i j u v, i ≠ j → badPair u v = true → here i u → here j v → False

inductive Cover where
  | bad
  | old (k : Nat)
  | cut (axis : Bool) (z : Nat) (l r : Cover)

def accepts (known : List Box) (u v : Box) : Cover → Bool
  | .bad => badPair u v
  | .old k => decide (known[k]? = some v)
  | .cut axis z l r =>
    accepts known u (lo v axis z) l && accepts known u (hi v axis z) r

def Known {d : Data} (m : Model d) (j : Nat) (bs : List Box) : Prop :=
  ∀ v ∈ bs, ¬ m.here j v

theorem nilKnown {d : Data} {m : Model d} {j} : Known m j [] := by
  intro v h
  cases h

theorem consKnown {d : Data} {m : Model d} {j v vs}
    (a : ¬ m.here j v) (b : Known m j vs) : Known m j (v::vs) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | ht
  · exact a
  · exact b w ht

theorem coverSound {d : Data} (m : Model d) {i j u vs} (ij : i ≠ j)
    (known : Known m j vs) (h : m.here i u) (t : Cover) (v : Box)
    (ok : accepts vs u v t = true) (hv : m.here j v) : False := by
  induction t generalizing v with
  | bad => exact m.pair i j u v ij ok h hv
  | old k =>
    have he : vs[k]? = some v := of_decide_eq_true ok
    exact known v (List.mem_of_getElem? he) hv
  | cut axis z l r il ir =>
    have both := Bool.and_eq_true_iff.mp ok
    rcases m.split j v axis z hv with hh | hh
    · exact il _ both.1 hh
    · exact ir _ both.2 hh

theorem via {d : Data} (m : Model d) {i u} (j : Nat) (vs : List Box) (t : Cover)
    (ij : i ≠ j) (hj : j < 11) (ok : accepts vs u (d.root j) t = true)
    (known : Known m j vs) : ¬ m.here i u :=
  fun h => coverSound m ij known h t (d.root j) ok (m.root j hj)

theorem merge {d : Data} (m : Model d) {i u} (axis : Bool) (z : Nat)
    (l : ¬ m.here i (lo u axis z)) (r : ¬ m.here i (hi u axis z)) :
    ¬ m.here i u := fun h => (m.split i u axis z h).elim l r

end F2

namespace F2.Trial
open F2
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def rootBox : Nat → Box
  | 0 => ⟨500, 1290, 500, 1290⟩
  | 1 => ⟨3386, 4176, 500, 1290⟩
  | 2 => ⟨1290, 1996, 500, 1411⟩
  | 3 => ⟨500, 1411, 1290, 1996⟩
  | 4 => ⟨1995, 2681, 500, 1430⟩
  | 5 => ⟨2680, 3386, 500, 1411⟩
  | 6 => ⟨1411, 2031, 1411, 2031⟩
  | 7 => ⟨1411, 2031, 2645, 3265⟩
  | 8 => ⟨1430, 2338, 1998, 2678⟩
  | 9 => ⟨1998, 2678, 1430, 2338⟩
  | 10 => ⟨1998, 2678, 2338, 3246⟩
  | _ => ⟨0,0,0,0⟩

def rawFacet : Nat → Nat → Facet
  | 0, 0 => ⟨0, -1, -500⟩
  | 0, 1 => ⟨1, 0, 1290⟩
  | 0, 2 => ⟨0, 1, 1290⟩
  | 0, 3 => ⟨-1, 0, -500⟩
  | 1, 0 => ⟨0, -1, -500⟩
  | 1, 1 => ⟨1, 0, 4176⟩
  | 1, 2 => ⟨0, 1, 1290⟩
  | 1, 3 => ⟨-1, 0, -3386⟩
  | 2, 0 => ⟨0, -1, -500⟩
  | 2, 1 => ⟨3, 0, 5986⟩
  | 2, 2 => ⟨0, 1, 1411⟩
  | 2, 3 => ⟨-1, 0, -1290⟩
  | 3, 0 => ⟨0, -1, -1290⟩
  | 3, 1 => ⟨1, 0, 1411⟩
  | 3, 2 => ⟨0, 3, 5986⟩
  | 3, 3 => ⟨-1, 0, -500⟩
  | 4, 0 => ⟨0, -1, -500⟩
  | 4, 1 => ⟨3, 0, 8042⟩
  | 4, 2 => ⟨0, 1, 1430⟩
  | 4, 3 => ⟨-3, 0, -5986⟩
  | 5, 0 => ⟨0, -1, -500⟩
  | 5, 1 => ⟨1, 0, 3386⟩
  | 5, 2 => ⟨0, 1, 1411⟩
  | 5, 3 => ⟨-3, 0, -8042⟩
  | 6, 0 => ⟨0, -1, -1411⟩
  | 6, 1 => ⟨46, -3, 87634⟩
  | 6, 2 => ⟨2330, 266, 5244735⟩
  | 6, 3 => ⟨266, 2330, 5244735⟩
  | 6, 4 => ⟨-3, 46, 87634⟩
  | 6, 5 => ⟨-1, 0, -1411⟩
  | 7, 0 => ⟨-3, -46, -127462⟩
  | 7, 1 => ⟨266, -2330, -5650345⟩
  | 7, 2 => ⟨2330, -266, 4000919⟩
  | 7, 3 => ⟨46, 3, 101662⟩
  | 7, 4 => ⟨0, 1, 3265⟩
  | 7, 5 => ⟨-1, 0, -1411⟩
  | 8, 0 => ⟨57927, -1532455, -2979009480⟩
  | 8, 1 => ⟨1, -1, 0⟩
  | 8, 2 => ⟨1, 1, 4676⟩
  | 8, 3 => ⟨57927, 1532455, 4186750100⟩
  | 8, 4 => ⟨-1, 0, -1430⟩
  | 9, 0 => ⟨0, -1, -1430⟩
  | 9, 1 => ⟨1532455, 57927, 4186750100⟩
  | 9, 2 => ⟨1, 1, 4676⟩
  | 9, 3 => ⟨-1, 1, 0⟩
  | 9, 4 => ⟨-1532455, 57927, -2979009480⟩
  | 10, 0 => ⟨-1532455, -57927, -3249876132⟩
  | 10, 1 => ⟨-1, -1, -4676⟩
  | 10, 2 => ⟨1, -1, 0⟩
  | 10, 3 => ⟨1532455, -57927, 3915883448⟩
  | 10, 4 => ⟨0, 1, 3246⟩
  | _, _ => ⟨0,0,0⟩

def facetOf (i k : Nat) : Facet :=
  if k < 8 then rawFacet i k else ⟨0, 0, 0⟩

def template : Data := ⟨rootBox, facetOf⟩

private def b0 : Box := ⟨1290, 1370, 500, 610⟩
private theorem t0 (m : Model template) : ¬ m.here 2 b0 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 .bad (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 .bad (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) (.cut false 640 .bad .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b1 : Box := ⟨2001, 2011, 1411, 1421⟩
private theorem t1 (m : Model template) : ¬ m.here 6 b1 :=
  m.polygon 6 b1 1 (by decide +kernel)

private def b2 : Box := ⟨2001, 2011, 1421, 1441⟩
private theorem t2 (m : Model template) : ¬ m.here 6 b2 :=
  m.polygon 6 b2 1 (by decide +kernel)

private def b3 : Box := ⟨2011, 2031, 1411, 1441⟩
private theorem t3 (m : Model template) : ¬ m.here 6 b3 :=
  m.polygon 6 b3 1 (by decide +kernel)

private def b4 : Box := ⟨2011, 2031, 1441, 1481⟩
private theorem t4 (m : Model template) : ¬ m.here 6 b4 :=
  m.polygon 6 b4 1 (by decide +kernel)

private def b5 : Box := ⟨1190, 1411, 1640, 1996⟩
private theorem t5 (m : Model template) : ¬ m.here 3 b5 :=
  via m 6 [b1, b2, b3, b4]
    (.cut false 1721 .bad (.cut true 1721 (.cut false 1871 .bad (.cut true 1561 (.cut false 1951 .bad (.cut true 1481 (.cut false 1991 .bad (.cut true 1441 (.cut false 2011 (.cut true 1421 (.cut false 2001 .bad (.old 0)) (.cut false 2001 .bad (.old 1))) (.old 2)) (.cut false 2011 .bad (.old 3)))) .bad)) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t1 m) (consKnown (t2 m) (consKnown (t3 m) (consKnown (t4 m) nilKnown))))

private def b6 : Box := ⟨500, 540, 1090, 1140⟩
private theorem t6 (m : Model template) : ¬ m.here 0 b6 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b7 : Box := ⟨540, 550, 1090, 1110⟩
private theorem t7 (m : Model template) : ¬ m.here 0 b7 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b8 : Box := ⟨550, 560, 1090, 1110⟩
private theorem t8 (m : Model template) : ¬ m.here 0 b8 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b9 : Box := ⟨540, 560, 1090, 1110⟩
private theorem t9 (m : Model template) : ¬ m.here 0 b9 :=
  merge m false 550 (t7 m) (t8 m)

private def b10 : Box := ⟨540, 560, 1110, 1140⟩
private theorem t10 (m : Model template) : ¬ m.here 0 b10 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b11 : Box := ⟨540, 560, 1090, 1140⟩
private theorem t11 (m : Model template) : ¬ m.here 0 b11 :=
  merge m true 1110 (t9 m) (t10 m)

private def b12 : Box := ⟨500, 540, 1140, 1190⟩
private theorem t12 (m : Model template) : ¬ m.here 0 b12 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b13 : Box := ⟨540, 590, 1140, 1190⟩
private theorem t13 (m : Model template) : ¬ m.here 0 b13 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b14 : Box := ⟨500, 590, 1140, 1190⟩
private theorem t14 (m : Model template) : ¬ m.here 0 b14 :=
  merge m false 540 (t12 m) (t13 m)

private def b15 : Box := ⟨500, 590, 1190, 1290⟩
private theorem t15 (m : Model template) : ¬ m.here 0 b15 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b16 : Box := ⟨590, 640, 1190, 1290⟩
private theorem t16 (m : Model template) : ¬ m.here 0 b16 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b17 : Box := ⟨640, 690, 1190, 1290⟩
private theorem t17 (m : Model template) : ¬ m.here 0 b17 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b18 : Box := ⟨590, 690, 1190, 1290⟩
private theorem t18 (m : Model template) : ¬ m.here 0 b18 :=
  merge m false 640 (t16 m) (t17 m)

private def b19 : Box := ⟨500, 690, 1190, 1290⟩
private theorem t19 (m : Model template) : ¬ m.here 0 b19 :=
  merge m false 590 (t15 m) (t18 m)

private def b20 : Box := ⟨1370, 1460, 500, 550⟩
private theorem t20 (m : Model template) : ¬ m.here 2 b20 :=
  via m 0 [b6, b11, b14, b19]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 .bad (.cut true 790 (.cut false 590 (.cut true 740 .bad (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 840 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad))) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) .bad) (.cut false 540 (.cut true 1060 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.old 0) (.cut false 560 (.old 1) .bad)) (.old 2)) .bad) (.old 3)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t6 m) (consKnown (t11 m) (consKnown (t14 m) (consKnown (t19 m) nilKnown))))

private def b21 : Box := ⟨560, 570, 1110, 1140⟩
private theorem t21 (m : Model template) : ¬ m.here 0 b21 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b22 : Box := ⟨570, 580, 1110, 1120⟩
private theorem t22 (m : Model template) : ¬ m.here 0 b22 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b23 : Box := ⟨580, 590, 1110, 1120⟩
private theorem t23 (m : Model template) : ¬ m.here 0 b23 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b24 : Box := ⟨570, 590, 1110, 1120⟩
private theorem t24 (m : Model template) : ¬ m.here 0 b24 :=
  merge m false 580 (t22 m) (t23 m)

private def b25 : Box := ⟨570, 590, 1120, 1140⟩
private theorem t25 (m : Model template) : ¬ m.here 0 b25 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b26 : Box := ⟨570, 590, 1110, 1140⟩
private theorem t26 (m : Model template) : ¬ m.here 0 b26 :=
  merge m true 1120 (t24 m) (t25 m)

private def b27 : Box := ⟨560, 590, 1110, 1140⟩
private theorem t27 (m : Model template) : ¬ m.here 0 b27 :=
  merge m false 570 (t21 m) (t26 m)

private def b28 : Box := ⟨590, 610, 1140, 1190⟩
private theorem t28 (m : Model template) : ¬ m.here 0 b28 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b29 : Box := ⟨610, 620, 1140, 1160⟩
private theorem t29 (m : Model template) : ¬ m.here 0 b29 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b30 : Box := ⟨620, 640, 1140, 1160⟩
private theorem t30 (m : Model template) : ¬ m.here 0 b30 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b31 : Box := ⟨610, 640, 1140, 1160⟩
private theorem t31 (m : Model template) : ¬ m.here 0 b31 :=
  merge m false 620 (t29 m) (t30 m)

private def b32 : Box := ⟨610, 640, 1160, 1190⟩
private theorem t32 (m : Model template) : ¬ m.here 0 b32 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b33 : Box := ⟨610, 640, 1140, 1190⟩
private theorem t33 (m : Model template) : ¬ m.here 0 b33 :=
  merge m true 1160 (t31 m) (t32 m)

private def b34 : Box := ⟨590, 640, 1140, 1190⟩
private theorem t34 (m : Model template) : ¬ m.here 0 b34 :=
  merge m false 610 (t28 m) (t33 m)

private def b35 : Box := ⟨1370, 1460, 550, 610⟩
private theorem t35 (m : Model template) : ¬ m.here 2 b35 :=
  via m 0 [b6, b27, b14, b34, b19]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 .bad (.cut true 790 .bad (.cut false 590 (.cut true 840 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad))) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1060 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad))) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.old 0) (.cut false 560 .bad (.cut true 1110 .bad (.old 1)))) (.old 2)) (.cut false 640 (.cut true 1140 .bad (.old 3)) .bad)) (.old 4)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t6 m) (consKnown (t27 m) (consKnown (t14 m) (consKnown (t34 m) (consKnown (t19 m) nilKnown)))))

private def b36 : Box := ⟨1370, 1460, 500, 610⟩
private theorem t36 (m : Model template) : ¬ m.here 2 b36 :=
  merge m true 550 (t20 m) (t35 m)

private def b37 : Box := ⟨1290, 1460, 500, 610⟩
private theorem t37 (m : Model template) : ¬ m.here 2 b37 :=
  merge m false 1370 (t0 m) (t36 m)

private def b38 : Box := ⟨690, 790, 1190, 1290⟩
private theorem t38 (m : Model template) : ¬ m.here 0 b38 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b39 : Box := ⟨1290, 1460, 610, 730⟩
private theorem t39 (m : Model template) : ¬ m.here 2 b39 :=
  via m 0 [b6, b14, b34, b19, b38]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 .bad (.cut true 790 .bad (.cut false 590 (.cut true 840 .bad (.cut false 540 .bad .bad)) .bad))) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 .bad .bad) (.cut false 540 .bad (.cut false 560 .bad .bad))) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.old 0) (.cut false 560 .bad .bad)) (.old 1)) (.cut false 640 (.cut true 1140 (.cut false 610 .bad .bad) (.old 2)) (.cut true 1140 .bad (.cut false 660 .bad .bad)))) (.old 3)) (.cut false 790 (.cut true 1190 .bad (.old 4)) .bad)))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t6 m) (consKnown (t14 m) (consKnown (t34 m) (consKnown (t19 m) (consKnown (t38 m) nilKnown)))))

private def b40 : Box := ⟨1290, 1460, 500, 730⟩
private theorem t40 (m : Model template) : ¬ m.here 2 b40 :=
  merge m true 610 (t37 m) (t39 m)

private def b41 : Box := ⟨1290, 1460, 730, 960⟩
private theorem t41 (m : Model template) : ¬ m.here 2 b41 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 .bad .bad) (.cut true 640 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad))) .bad) .bad) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 .bad (.cut false 590 (.cut true 1040 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 .bad (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad))) (.cut false 640 (.cut true 1240 .bad (.cut false 610 .bad .bad)) .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b42 : Box := ⟨500, 610, 1290, 1370⟩
private theorem t42 (m : Model template) : ¬ m.here 3 b42 :=
  via m 0 []
    (.cut false 890 .bad (.cut true 890 (.cut false 1090 .bad (.cut true 690 (.cut false 1190 (.cut true 590 (.cut false 1140 .bad (.cut true 540 .bad .bad)) .bad) (.cut true 590 (.cut false 1240 (.cut true 540 .bad .bad) (.cut true 540 .bad .bad)) (.cut false 1240 .bad (.cut true 640 .bad .bad)))) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b43 : Box := ⟨500, 550, 1370, 1410⟩
private theorem t43 (m : Model template) : ¬ m.here 3 b43 :=
  via m 0 []
    (.cut false 890 .bad (.cut true 890 (.cut false 1090 .bad (.cut true 690 (.cut false 1190 (.cut true 590 (.cut false 1140 .bad (.cut true 540 .bad .bad)) .bad) (.cut true 590 (.cut false 1240 (.cut true 540 .bad .bad) (.cut true 540 .bad .bad)) .bad)) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b44 : Box := ⟨1250, 1260, 500, 510⟩
private theorem t44 (m : Model template) : ¬ m.here 0 b44 :=
  via m 2 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b45 : Box := ⟨1250, 1260, 510, 520⟩
private theorem t45 (m : Model template) : ¬ m.here 0 b45 :=
  via m 2 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b46 : Box := ⟨1250, 1260, 500, 520⟩
private theorem t46 (m : Model template) : ¬ m.here 0 b46 :=
  merge m true 510 (t44 m) (t45 m)

private def b47 : Box := ⟨1260, 1270, 500, 510⟩
private theorem t47 (m : Model template) : ¬ m.here 0 b47 :=
  via m 2 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b48 : Box := ⟨1260, 1270, 510, 520⟩
private theorem t48 (m : Model template) : ¬ m.here 0 b48 :=
  via m 2 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b49 : Box := ⟨1260, 1270, 500, 520⟩
private theorem t49 (m : Model template) : ¬ m.here 0 b49 :=
  merge m true 510 (t47 m) (t48 m)

private def b50 : Box := ⟨1270, 1290, 500, 520⟩
private theorem t50 (m : Model template) : ¬ m.here 0 b50 :=
  via m 2 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b51 : Box := ⟨1260, 1290, 500, 520⟩
private theorem t51 (m : Model template) : ¬ m.here 0 b51 :=
  merge m false 1270 (t49 m) (t50 m)

private def b52 : Box := ⟨500, 520, 1410, 1460⟩
private theorem t52 (m : Model template) : ¬ m.here 3 b52 :=
  via m 0 [b46, b51]
    (.cut false 890 .bad (.cut true 890 (.cut false 1090 .bad (.cut true 690 (.cut false 1190 (.cut true 590 (.cut false 1140 (.cut true 540 (.cut false 1110 .bad (.cut true 520 (.cut false 1120 (.cut true 510 .bad .bad) (.cut false 1130 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad)) .bad) (.cut true 540 (.cut false 1160 (.cut true 520 (.cut false 1150 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) (.cut true 520 (.cut false 1170 (.cut true 510 .bad .bad) (.cut false 1180 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad)) .bad)) .bad) (.cut true 590 (.cut false 1240 (.cut true 540 (.cut false 1210 (.cut true 520 (.cut false 1200 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) (.cut true 520 (.cut false 1220 (.cut true 510 .bad .bad) (.cut false 1230 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad)) (.cut false 1210 .bad (.cut true 560 .bad .bad))) (.cut true 540 (.cut false 1260 (.cut true 520 (.cut false 1250 (.cut true 510 .bad .bad) (.old 0)) .bad) (.cut true 520 (.old 1) .bad)) (.cut false 1260 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)))) .bad)) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t46 m) (consKnown (t51 m) nilKnown))

private def b53 : Box := ⟨520, 550, 1410, 1430⟩
private theorem t53 (m : Model template) : ¬ m.here 3 b53 :=
  via m 0 []
    (.cut false 890 .bad (.cut true 890 (.cut false 1090 .bad (.cut true 690 (.cut false 1190 (.cut true 590 (.cut false 1140 (.cut true 540 .bad .bad) (.cut true 540 (.cut false 1160 (.cut true 520 .bad .bad) (.cut true 520 .bad .bad)) .bad)) .bad) (.cut true 590 (.cut false 1240 (.cut true 540 (.cut false 1210 (.cut true 520 .bad .bad) (.cut true 520 .bad .bad)) (.cut false 1210 .bad (.cut true 560 .bad .bad))) (.cut true 540 (.cut false 1260 (.cut true 520 .bad .bad) (.cut true 520 .bad .bad)) (.cut false 1260 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)))) .bad)) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b54 : Box := ⟨1270, 1280, 520, 530⟩
private theorem t54 (m : Model template) : ¬ m.here 0 b54 :=
  via m 2 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b55 : Box := ⟨1270, 1280, 530, 540⟩
private theorem t55 (m : Model template) : ¬ m.here 0 b55 :=
  via m 2 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b56 : Box := ⟨1270, 1280, 520, 540⟩
private theorem t56 (m : Model template) : ¬ m.here 0 b56 :=
  merge m true 530 (t54 m) (t55 m)

private def b57 : Box := ⟨1280, 1290, 520, 540⟩
private theorem t57 (m : Model template) : ¬ m.here 0 b57 :=
  via m 2 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b58 : Box := ⟨1270, 1290, 520, 540⟩
private theorem t58 (m : Model template) : ¬ m.here 0 b58 :=
  merge m false 1280 (t56 m) (t57 m)

private def b59 : Box := ⟨1280, 1290, 540, 550⟩
private theorem t59 (m : Model template) : ¬ m.here 0 b59 :=
  via m 2 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b60 : Box := ⟨1280, 1290, 550, 560⟩
private theorem t60 (m : Model template) : ¬ m.here 0 b60 :=
  via m 2 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b61 : Box := ⟨1280, 1290, 540, 560⟩
private theorem t61 (m : Model template) : ¬ m.here 0 b61 :=
  merge m true 550 (t59 m) (t60 m)

private def b62 : Box := ⟨530, 550, 1430, 1440⟩
private theorem t62 (m : Model template) : ¬ m.here 3 b62 :=
  via m 0 [b46, b51, b58, b61]
    (.cut false 890 .bad (.cut true 890 (.cut false 1090 .bad (.cut true 690 (.cut false 1190 (.cut true 590 (.cut false 1140 (.cut true 540 (.cut false 1110 .bad (.cut true 520 .bad .bad)) .bad) (.cut true 540 (.cut false 1160 (.cut true 520 .bad .bad) (.cut true 520 .bad .bad)) .bad)) .bad) (.cut true 590 (.cut false 1240 (.cut true 540 (.cut false 1210 (.cut true 520 (.cut false 1200 .bad (.cut true 510 .bad .bad)) (.cut false 1200 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut true 520 (.cut false 1220 (.cut true 510 .bad .bad) (.cut false 1230 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1220 (.cut true 530 .bad .bad) (.cut false 1230 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) (.cut false 1210 .bad (.cut true 560 (.cut false 1220 (.cut true 550 .bad .bad) (.cut false 1230 (.cut true 550 .bad .bad) (.cut true 550 .bad .bad))) .bad))) (.cut true 540 (.cut false 1260 (.cut true 520 (.cut false 1250 (.cut true 510 .bad .bad) (.old 0)) (.cut false 1250 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut true 520 (.old 1) (.cut false 1270 (.cut true 530 .bad .bad) (.old 2)))) (.cut false 1260 (.cut true 560 (.cut false 1250 (.cut true 550 .bad .bad) (.cut true 550 .bad .bad)) (.cut true 570 .bad .bad)) (.cut true 560 (.cut false 1270 (.cut true 550 .bad .bad) (.cut false 1280 (.cut true 550 .bad .bad) (.old 3))) (.cut false 1270 (.cut true 570 .bad .bad) (.cut true 570 .bad .bad)))))) (.cut false 1240 .bad (.cut true 640 (.cut false 1260 .bad (.cut true 610 .bad .bad)) .bad)))) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t46 m) (consKnown (t51 m) (consKnown (t58 m) (consKnown (t61 m) nilKnown))))

private def b63 : Box := ⟨550, 580, 1370, 1410⟩
private theorem t63 (m : Model template) : ¬ m.here 3 b63 :=
  via m 0 []
    (.cut false 890 .bad (.cut true 890 (.cut false 1090 .bad (.cut true 690 (.cut false 1190 (.cut true 590 (.cut false 1140 (.cut true 540 .bad .bad) (.cut true 540 .bad .bad)) .bad) (.cut true 590 (.cut false 1240 (.cut true 540 (.cut false 1210 .bad (.cut true 520 .bad .bad)) (.cut false 1210 .bad (.cut true 560 .bad .bad))) (.cut true 540 (.cut false 1260 (.cut true 520 .bad .bad) (.cut true 520 .bad .bad)) (.cut false 1260 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)))) .bad)) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b64 : Box := ⟨580, 610, 1370, 1410⟩
private theorem t64 (m : Model template) : ¬ m.here 3 b64 :=
  via m 0 []
    (.cut false 890 .bad (.cut true 890 (.cut false 1090 (.cut true 690 (.cut false 990 .bad (.cut true 590 .bad .bad)) .bad) (.cut true 690 (.cut false 1190 (.cut true 590 (.cut false 1140 (.cut true 540 .bad .bad) (.cut true 540 .bad .bad)) .bad) (.cut true 590 (.cut false 1240 (.cut true 540 .bad (.cut false 1210 .bad (.cut true 560 .bad .bad))) (.cut true 540 (.cut false 1260 .bad (.cut true 520 .bad .bad)) (.cut false 1260 (.cut true 560 .bad .bad) (.cut true 560 .bad (.cut false 1270 (.cut true 570 .bad .bad) (.cut true 570 .bad (.cut false 1280 (.cut true 580 .bad .bad) (.cut true 580 .bad .bad)))))))) (.cut false 1240 .bad (.cut true 640 (.cut false 1260 .bad (.cut true 610 (.cut false 1270 .bad (.cut false 1280 (.cut true 600 .bad .bad) (.cut true 600 .bad .bad))) .bad)) .bad)))) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b65 : Box := ⟨550, 610, 1370, 1410⟩
private theorem t65 (m : Model template) : ¬ m.here 3 b65 :=
  merge m false 580 (t63 m) (t64 m)

private def b66 : Box := ⟨610, 730, 1290, 1370⟩
private theorem t66 (m : Model template) : ¬ m.here 3 b66 :=
  via m 0 []
    (.cut false 890 .bad (.cut true 890 (.cut false 1090 .bad (.cut true 690 (.cut false 1190 (.cut true 590 .bad .bad) (.cut true 590 (.cut false 1240 .bad (.cut true 540 .bad .bad)) (.cut false 1240 .bad (.cut true 640 .bad .bad)))) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b67 : Box := ⟨610, 670, 1370, 1410⟩
private theorem t67 (m : Model template) : ¬ m.here 3 b67 :=
  via m 0 []
    (.cut false 890 .bad (.cut true 890 (.cut false 1090 (.cut true 690 (.cut false 990 .bad (.cut true 590 .bad .bad)) .bad) (.cut true 690 (.cut false 1190 (.cut true 590 (.cut false 1140 .bad (.cut true 540 .bad .bad)) .bad) (.cut true 590 (.cut false 1240 (.cut true 540 .bad .bad) (.cut true 540 .bad (.cut false 1260 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)))) (.cut false 1240 (.cut true 640 .bad .bad) (.cut true 640 (.cut false 1260 (.cut true 610 .bad .bad) (.cut true 610 .bad (.cut false 1270 .bad (.cut true 620 .bad .bad)))) (.cut false 1260 .bad (.cut true 660 .bad .bad)))))) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b68 : Box := ⟨730, 960, 1290, 1460⟩
private theorem t68 (m : Model template) : ¬ m.here 3 b68 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 .bad (.cut true 540 .bad .bad)) .bad) (.cut true 590 (.cut false 640 (.cut true 540 .bad .bad) (.cut true 540 .bad .bad)) .bad)) .bad) .bad) .bad) (.cut true 890 (.cut false 1090 (.cut true 690 (.cut false 990 .bad (.cut true 590 (.cut false 1040 (.cut true 540 .bad .bad) (.cut true 540 .bad .bad)) .bad)) .bad) (.cut true 690 (.cut false 1190 (.cut true 590 (.cut false 1140 (.cut true 540 .bad .bad) (.cut true 540 .bad .bad)) .bad) (.cut true 590 (.cut false 1240 (.cut true 540 (.cut false 1210 .bad (.cut true 520 .bad .bad)) (.cut false 1210 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad))) (.cut true 540 (.cut false 1260 (.cut true 520 .bad .bad) (.cut true 520 .bad .bad)) (.cut false 1260 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)))) (.cut false 1240 (.cut true 640 .bad .bad) (.cut true 640 (.cut false 1260 (.cut true 610 .bad .bad) (.cut true 610 .bad .bad)) .bad)))) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b69 : Box := ⟨1411, 1481, 1871, 1951⟩
private theorem t69 (m : Model template) : ¬ m.here 6 b69 :=
  via m 3 [b42, b43, b52, b53, b62, b65, b66, b67, b68]
    (.cut false 960 (.cut true 1640 (.cut false 730 (.cut true 1460 (.cut false 610 (.cut true 1370 (.old 0) (.cut false 550 (.cut true 1410 (.old 1) (.cut false 520 (.old 2) (.cut true 1430 (.old 3) (.cut false 530 .bad (.cut true 1440 (.old 4) (.cut false 540 .bad .bad)))))) (.cut true 1410 (.old 5) (.cut false 580 (.cut true 1430 (.cut false 560 .bad (.cut false 570 .bad .bad)) (.cut false 560 .bad .bad)) (.cut true 1430 (.cut false 590 .bad .bad) (.cut false 590 .bad .bad)))))) (.cut true 1370 (.old 6) (.cut false 670 (.cut true 1410 (.old 7) (.cut false 640 (.cut true 1430 (.cut false 620 .bad .bad) .bad) .bad)) .bad))) (.cut false 610 (.cut true 1550 (.cut false 550 (.cut true 1500 (.cut false 520 (.cut true 1480 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1480 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad))) (.cut false 520 (.cut true 1520 (.cut false 510 .bad .bad) (.cut true 1530 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) (.cut true 1520 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad)))) (.cut true 1500 (.cut false 580 (.cut true 1480 (.cut false 560 .bad .bad) (.cut false 560 .bad .bad)) .bad) (.cut false 580 (.cut true 1520 (.cut false 560 .bad .bad) (.cut false 560 .bad .bad)) .bad))) (.cut false 550 (.cut true 1590 (.cut false 520 (.cut true 1570 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1570 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad))) (.cut false 520 (.cut true 1610 (.cut false 510 .bad .bad) (.cut true 1620 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) (.cut true 1610 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad)))) (.cut true 1590 (.cut false 580 (.cut true 1570 (.cut false 560 .bad .bad) (.cut false 560 .bad .bad)) .bad) .bad))) .bad)) (.cut true 1460 (.old 8) .bad)) (.cut false 730 (.cut true 1820 (.cut false 610 (.cut true 1730 (.cut false 550 (.cut true 1680 (.cut false 520 (.cut true 1660 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1660 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad))) (.cut false 520 (.cut true 1700 (.cut false 510 .bad .bad) (.cut true 1710 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) .bad)) .bad) (.cut false 550 (.cut true 1770 (.cut false 520 (.cut true 1750 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad) .bad) .bad)) .bad) .bad) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t42 m) (consKnown (t43 m) (consKnown (t52 m) (consKnown (t53 m) (consKnown (t62 m) (consKnown (t65 m) (consKnown (t66 m) (consKnown (t67 m) (consKnown (t68 m) nilKnown)))))))))

private def b70 : Box := ⟨2050, 2110, 2628, 2678⟩
private theorem t70 (m : Model template) : ¬ m.here 8 b70 :=
  m.polygon 8 b70 2 (by decide +kernel)

private def b71 : Box := ⟨2310, 2338, 2378, 2418⟩
private theorem t71 (m : Model template) : ¬ m.here 8 b71 :=
  m.polygon 8 b71 2 (by decide +kernel)

private def b72 : Box := ⟨2220, 2280, 2458, 2508⟩
private theorem t72 (m : Model template) : ¬ m.here 8 b72 :=
  m.polygon 8 b72 2 (by decide +kernel)

private def b73 : Box := ⟨2280, 2338, 2418, 2508⟩
private theorem t73 (m : Model template) : ¬ m.here 8 b73 :=
  m.polygon 8 b73 2 (by decide +kernel)

private def b74 : Box := ⟨2190, 2220, 2508, 2548⟩
private theorem t74 (m : Model template) : ¬ m.here 8 b74 :=
  m.polygon 8 b74 2 (by decide +kernel)

private def b75 : Box := ⟨2160, 2220, 2548, 2588⟩
private theorem t75 (m : Model template) : ¬ m.here 8 b75 :=
  m.polygon 8 b75 2 (by decide +kernel)

private def b76 : Box := ⟨2110, 2220, 2588, 2678⟩
private theorem t76 (m : Model template) : ¬ m.here 8 b76 :=
  m.polygon 8 b76 2 (by decide +kernel)

private def b77 : Box := ⟨2220, 2338, 2508, 2678⟩
private theorem t77 (m : Model template) : ¬ m.here 8 b77 :=
  m.polygon 8 b77 2 (by decide +kernel)

private def b78 : Box := ⟨1481, 1561, 1871, 1951⟩
private theorem t78 (m : Model template) : ¬ m.here 6 b78 :=
  via m 8 [b70, b71, b72, b73, b74, b75, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 .bad (.cut false 1990 .bad (.cut true 2588 .bad (.cut false 2050 .bad (.cut true 2628 .bad (.old 0)))))) (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 (.cut false 2280 .bad (.cut true 2378 .bad (.cut false 2310 .bad (.old 1)))) (.cut false 2280 (.cut true 2458 .bad (.old 2)) (.old 3)))) (.cut false 2220 (.cut true 2588 (.cut false 2160 .bad (.cut true 2548 (.cut false 2190 .bad (.old 4)) (.old 5))) (.old 6)) (.old 7))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t70 m) (consKnown (t71 m) (consKnown (t72 m) (consKnown (t73 m) (consKnown (t74 m) (consKnown (t75 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown))))))))

private def b79 : Box := ⟨1411, 1561, 1871, 1951⟩
private theorem t79 (m : Model template) : ¬ m.here 6 b79 :=
  merge m false 1481 (t69 m) (t78 m)

private def b80 : Box := ⟨1411, 1441, 1951, 1991⟩
private theorem t80 (m : Model template) : ¬ m.here 6 b80 :=
  via m 3 [b42, b43, b65, b66, b67]
    (.cut false 960 (.cut true 1640 (.cut false 730 (.cut true 1460 (.cut false 610 (.cut true 1370 (.old 0) (.cut false 550 (.cut true 1410 (.old 1) (.cut false 520 .bad .bad)) (.cut true 1410 (.old 2) (.cut false 580 .bad .bad)))) (.cut true 1370 (.old 3) (.cut false 670 (.cut true 1410 (.old 4) (.cut false 640 .bad .bad)) .bad))) (.cut false 610 (.cut true 1550 (.cut false 550 .bad .bad) (.cut false 550 .bad .bad)) .bad)) .bad) (.cut false 730 (.cut true 1820 (.cut false 610 (.cut true 1730 (.cut false 550 .bad .bad) .bad) .bad) .bad) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t42 m) (consKnown (t43 m) (consKnown (t65 m) (consKnown (t66 m) (consKnown (t67 m) nilKnown)))))

private def b81 : Box := ⟨1441, 1481, 1951, 1991⟩
private theorem t81 (m : Model template) : ¬ m.here 6 b81 :=
  via m 8 [b71, b72, b73, b75, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 .bad (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 (.cut false 2280 .bad (.cut true 2378 .bad (.cut false 2310 .bad (.old 0)))) (.cut false 2280 (.cut true 2458 .bad (.old 1)) (.old 2)))) (.cut false 2220 (.cut true 2588 (.cut false 2160 .bad (.cut true 2548 .bad (.old 3))) (.old 4)) (.old 5))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t71 m) (consKnown (t72 m) (consKnown (t73 m) (consKnown (t75 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown))))))

private def b82 : Box := ⟨1411, 1481, 1951, 1991⟩
private theorem t82 (m : Model template) : ¬ m.here 6 b82 :=
  merge m false 1441 (t80 m) (t81 m)

private def b83 : Box := ⟨2320, 2338, 2358, 2378⟩
private theorem t83 (m : Model template) : ¬ m.here 8 b83 :=
  m.polygon 8 b83 2 (by decide +kernel)

private def b84 : Box := ⟨1411, 1481, 1991, 2031⟩
private theorem t84 (m : Model template) : ¬ m.here 6 b84 :=
  via m 8 [b83, b71, b72, b73, b75, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 .bad (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 (.cut false 2280 .bad (.cut true 2378 (.cut false 2310 .bad (.cut true 2358 .bad (.cut false 2320 .bad (.old 0)))) (.cut false 2310 .bad (.old 1)))) (.cut false 2280 (.cut true 2458 .bad (.old 2)) (.old 3)))) (.cut false 2220 (.cut true 2588 (.cut false 2160 .bad (.cut true 2548 .bad (.old 4))) (.old 5)) (.old 6))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t83 m) (consKnown (t71 m) (consKnown (t72 m) (consKnown (t73 m) (consKnown (t75 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown)))))))

private def b85 : Box := ⟨1411, 1481, 1951, 2031⟩
private theorem t85 (m : Model template) : ¬ m.here 6 b85 :=
  merge m true 1991 (t82 m) (t84 m)

private def b86 : Box := ⟨1481, 1561, 1951, 2031⟩
private theorem t86 (m : Model template) : ¬ m.here 6 b86 :=
  via m 8 [b73, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 .bad (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 .bad (.cut false 2280 .bad (.old 0)))) (.cut false 2220 (.cut true 2588 .bad (.old 1)) (.old 2))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t73 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown)))

private def b87 : Box := ⟨1411, 1561, 1951, 2031⟩
private theorem t87 (m : Model template) : ¬ m.here 6 b87 :=
  merge m false 1481 (t85 m) (t86 m)

private def b88 : Box := ⟨1411, 1561, 1871, 2031⟩
private theorem t88 (m : Model template) : ¬ m.here 6 b88 :=
  merge m true 1951 (t79 m) (t87 m)

private def b89 : Box := ⟨1641, 1721, 1791, 1871⟩
private theorem t89 (m : Model template) : ¬ m.here 6 b89 :=
  via m 8 [b70, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 .bad (.cut false 1990 .bad (.cut true 2588 .bad (.cut false 2050 .bad (.cut true 2628 .bad (.old 0)))))) (.cut true 2508 .bad (.cut false 2220 (.cut true 2588 .bad (.old 1)) (.old 2))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t70 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown)))

private def b90 : Box := ⟨1561, 1721, 1871, 2031⟩
private theorem t90 (m : Model template) : ¬ m.here 6 b90 :=
  via m 8 [b73, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 .bad (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 .bad (.cut false 2280 .bad (.old 0)))) (.cut false 2220 (.cut true 2588 .bad (.old 1)) (.old 2))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t73 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown)))

private def b91 : Box := ⟨1370, 1410, 500, 550⟩
private theorem t91 (m : Model template) : ¬ m.here 2 b91 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 .bad (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 .bad (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b92 : Box := ⟨1410, 1430, 500, 550⟩
private theorem t92 (m : Model template) : ¬ m.here 2 b92 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 .bad (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.cut true 1110 .bad (.cut false 520 .bad .bad)) .bad) (.cut false 540 (.cut true 1160 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad))) (.cut false 640 .bad .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b93 : Box := ⟨500, 510, 1260, 1270⟩
private theorem t93 (m : Model template) : ¬ m.here 0 b93 :=
  via m 3 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b94 : Box := ⟨510, 520, 1260, 1270⟩
private theorem t94 (m : Model template) : ¬ m.here 0 b94 :=
  via m 3 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b95 : Box := ⟨500, 520, 1260, 1270⟩
private theorem t95 (m : Model template) : ¬ m.here 0 b95 :=
  merge m false 510 (t93 m) (t94 m)

private def b96 : Box := ⟨500, 520, 1270, 1290⟩
private theorem t96 (m : Model template) : ¬ m.here 0 b96 :=
  via m 3 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b97 : Box := ⟨500, 520, 1260, 1290⟩
private theorem t97 (m : Model template) : ¬ m.here 0 b97 :=
  merge m true 1270 (t95 m) (t96 m)

private def b98 : Box := ⟨1430, 1460, 500, 520⟩
private theorem t98 (m : Model template) : ¬ m.here 2 b98 :=
  via m 0 [b97]
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 .bad (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.cut true 1110 .bad (.cut false 520 (.cut true 1120 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 1160 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1170 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1220 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.old 0) .bad)) (.cut false 560 .bad .bad))) .bad)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t97 m) nilKnown)

private def b99 : Box := ⟨520, 530, 1270, 1290⟩
private theorem t99 (m : Model template) : ¬ m.here 0 b99 :=
  via m 3 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b100 : Box := ⟨530, 540, 1270, 1290⟩
private theorem t100 (m : Model template) : ¬ m.here 0 b100 :=
  via m 3 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b101 : Box := ⟨520, 540, 1270, 1290⟩
private theorem t101 (m : Model template) : ¬ m.here 0 b101 :=
  merge m false 530 (t99 m) (t100 m)

private def b102 : Box := ⟨1430, 1440, 520, 550⟩
private theorem t102 (m : Model template) : ¬ m.here 2 b102 :=
  via m 0 [b97, b101]
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 .bad (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.cut true 1110 .bad (.cut false 520 .bad .bad)) .bad) (.cut false 540 (.cut true 1160 (.cut false 520 .bad .bad) (.cut false 520 .bad (.cut true 1170 .bad (.cut false 530 .bad .bad)))) .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 (.cut false 520 (.cut false 510 .bad .bad) (.cut false 530 .bad .bad)) (.cut false 520 (.cut true 1220 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1220 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad)))) (.cut false 560 (.cut true 1210 (.cut false 550 .bad .bad) (.cut true 1220 (.cut false 550 .bad .bad) (.cut false 550 .bad .bad))) (.cut true 1210 .bad (.cut false 570 .bad .bad)))) (.cut false 540 (.cut true 1260 (.cut false 520 (.cut false 510 .bad .bad) (.cut false 530 .bad .bad)) (.cut false 520 (.old 0) (.cut true 1270 (.cut false 530 .bad .bad) (.old 1)))) (.cut false 560 (.cut true 1260 (.cut false 550 .bad .bad) (.cut true 1270 (.cut false 550 .bad .bad) (.cut false 550 .bad .bad))) (.cut true 1260 (.cut false 570 .bad .bad) (.cut false 570 .bad .bad))))) (.cut false 640 (.cut true 1240 .bad (.cut false 610 .bad .bad)) .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t97 m) (consKnown (t101 m) nilKnown))

private def b103 : Box := ⟨1370, 1410, 550, 580⟩
private theorem t103 (m : Model template) : ¬ m.here 2 b103 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 .bad (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 .bad (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad))) .bad)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b104 : Box := ⟨1370, 1410, 580, 610⟩
private theorem t104 (m : Model template) : ¬ m.here 2 b104 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 (.cut false 690 (.cut true 990 .bad (.cut false 590 .bad .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 .bad (.cut false 520 .bad .bad)) (.cut false 560 .bad (.cut true 1260 .bad (.cut false 570 .bad (.cut true 1270 .bad (.cut false 580 .bad .bad))))))) (.cut false 640 (.cut true 1240 .bad (.cut false 610 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 600 .bad .bad))) .bad)) .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b105 : Box := ⟨1370, 1410, 550, 610⟩
private theorem t105 (m : Model template) : ¬ m.here 2 b105 :=
  merge m true 580 (t103 m) (t104 m)

private def b106 : Box := ⟨1410, 1420, 560, 580⟩
private theorem t106 (m : Model template) : ¬ m.here 2 b106 :=
  via m 0 [b97, b101]
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 .bad (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 .bad (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 .bad .bad) (.cut false 520 (.old 0) (.cut true 1270 (.cut false 530 .bad .bad) (.old 1)))) (.cut false 560 (.cut true 1260 (.cut false 550 .bad .bad) (.cut true 1270 (.cut false 550 .bad .bad) (.cut false 550 .bad .bad))) (.cut true 1260 (.cut false 570 .bad .bad) (.cut false 570 .bad .bad))))) .bad)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t97 m) (consKnown (t101 m) nilKnown))

private def b107 : Box := ⟨1290, 1370, 610, 730⟩
private theorem t107 (m : Model template) : ¬ m.here 2 b107 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 .bad (.cut false 690 (.cut true 1190 (.cut false 590 .bad .bad) (.cut false 590 (.cut true 1240 .bad (.cut false 540 .bad .bad)) (.cut false 640 .bad .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b108 : Box := ⟨1370, 1410, 610, 670⟩
private theorem t108 (m : Model template) : ¬ m.here 2 b108 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 (.cut false 690 (.cut true 990 .bad (.cut false 590 .bad .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 .bad (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 .bad .bad) (.cut false 540 .bad (.cut false 560 .bad .bad))) (.cut false 640 (.cut true 1240 .bad (.cut false 610 .bad (.cut true 1260 .bad (.cut false 620 .bad .bad)))) (.cut true 1240 .bad (.cut false 660 .bad .bad))))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b109 : Box := ⟨1871, 1951, 1411, 1481⟩
private theorem t109 (m : Model template) : ¬ m.here 6 b109 :=
  via m 2 [b0, b91, b92, b98, b102, b105, b106, b107, b108, b41]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) (.cut true 550 (.cut false 1410 (.old 1) (.cut false 1430 (.old 2) (.cut true 520 (.old 3) (.cut false 1440 (.old 4) (.cut true 530 .bad (.cut false 1450 (.cut true 540 .bad .bad) .bad)))))) (.cut false 1410 (.old 5) (.cut true 580 (.cut false 1430 (.cut true 560 .bad (.cut false 1420 (.old 6) (.cut true 570 .bad .bad))) (.cut false 1440 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad))) (.cut false 1430 (.cut true 590 .bad .bad) (.cut false 1440 (.cut true 590 .bad .bad) (.cut true 590 .bad .bad))))))) (.cut false 1370 (.old 7) (.cut true 670 (.cut false 1410 (.old 8) (.cut true 640 (.cut false 1430 (.cut true 620 .bad .bad) .bad) .bad)) .bad))) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 (.cut false 1480 (.cut false 1470 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1490 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1480 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1520 (.cut true 520 (.cut false 1510 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.cut false 1530 (.cut true 510 .bad .bad) (.cut false 1540 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1530 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) (.cut false 1500 (.cut true 580 (.cut false 1480 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)) .bad) (.cut true 580 (.cut false 1520 (.cut true 560 .bad .bad) (.cut false 1530 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad))) .bad))) (.cut true 550 (.cut false 1590 (.cut true 520 (.cut false 1570 (.cut false 1560 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1580 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1570 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1610 (.cut true 520 (.cut false 1600 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.cut false 1620 (.cut true 510 .bad .bad) (.cut false 1630 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1620 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) (.cut false 1590 (.cut true 580 (.cut false 1570 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)) .bad) .bad))) .bad)) (.cut false 1460 (.old 9) .bad)) (.cut true 730 (.cut false 1820 (.cut true 610 (.cut false 1730 (.cut true 550 (.cut false 1680 (.cut true 520 (.cut false 1660 (.cut false 1650 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1670 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1660 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1700 (.cut true 520 (.cut false 1690 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) (.cut true 520 (.cut false 1710 (.cut true 510 .bad .bad) (.cut false 1720 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad))) .bad) (.cut true 550 (.cut false 1770 (.cut true 520 (.cut false 1750 (.cut false 1740 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1760 (.cut true 510 .bad .bad) .bad)) .bad) .bad) .bad)) .bad) .bad) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t91 m) (consKnown (t92 m) (consKnown (t98 m) (consKnown (t102 m) (consKnown (t105 m) (consKnown (t106 m) (consKnown (t107 m) (consKnown (t108 m) (consKnown (t41 m) nilKnown))))))))))

private def b110 : Box := ⟨2628, 2678, 2050, 2110⟩
private theorem t110 (m : Model template) : ¬ m.here 9 b110 :=
  m.polygon 9 b110 2 (by decide +kernel)

private def b111 : Box := ⟨2378, 2418, 2310, 2338⟩
private theorem t111 (m : Model template) : ¬ m.here 9 b111 :=
  m.polygon 9 b111 2 (by decide +kernel)

private def b112 : Box := ⟨2458, 2508, 2220, 2280⟩
private theorem t112 (m : Model template) : ¬ m.here 9 b112 :=
  m.polygon 9 b112 2 (by decide +kernel)

private def b113 : Box := ⟨2418, 2508, 2280, 2338⟩
private theorem t113 (m : Model template) : ¬ m.here 9 b113 :=
  m.polygon 9 b113 2 (by decide +kernel)

private def b114 : Box := ⟨2508, 2548, 2190, 2220⟩
private theorem t114 (m : Model template) : ¬ m.here 9 b114 :=
  m.polygon 9 b114 2 (by decide +kernel)

private def b115 : Box := ⟨2548, 2588, 2160, 2220⟩
private theorem t115 (m : Model template) : ¬ m.here 9 b115 :=
  m.polygon 9 b115 2 (by decide +kernel)

private def b116 : Box := ⟨2588, 2678, 2110, 2220⟩
private theorem t116 (m : Model template) : ¬ m.here 9 b116 :=
  m.polygon 9 b116 2 (by decide +kernel)

private def b117 : Box := ⟨2508, 2678, 2220, 2338⟩
private theorem t117 (m : Model template) : ¬ m.here 9 b117 :=
  m.polygon 9 b117 2 (by decide +kernel)

private def b118 : Box := ⟨1871, 1951, 1481, 1561⟩
private theorem t118 (m : Model template) : ¬ m.here 6 b118 :=
  via m 9 [b110, b111, b112, b113, b114, b115, b116, b117]
    (.cut true 1880 .bad (.cut false 2338 .bad (.cut true 2110 (.cut false 2508 .bad (.cut true 1990 .bad (.cut false 2588 .bad (.cut true 2050 .bad (.cut false 2628 .bad (.old 0)))))) (.cut false 2508 (.cut true 2220 .bad (.cut false 2418 (.cut true 2280 .bad (.cut false 2378 .bad (.cut true 2310 .bad (.old 1)))) (.cut true 2280 (.cut false 2458 .bad (.old 2)) (.old 3)))) (.cut true 2220 (.cut false 2588 (.cut true 2160 .bad (.cut false 2548 (.cut true 2190 .bad (.old 4)) (.old 5))) (.old 6)) (.old 7))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t110 m) (consKnown (t111 m) (consKnown (t112 m) (consKnown (t113 m) (consKnown (t114 m) (consKnown (t115 m) (consKnown (t116 m) (consKnown (t117 m) nilKnown))))))))

private def b119 : Box := ⟨1871, 1951, 1411, 1561⟩
private theorem t119 (m : Model template) : ¬ m.here 6 b119 :=
  merge m true 1481 (t109 m) (t118 m)

private def b120 : Box := ⟨1951, 1991, 1411, 1441⟩
private theorem t120 (m : Model template) : ¬ m.here 6 b120 :=
  via m 2 [b0, b91, b92, b105, b107, b108]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) (.cut true 550 (.cut false 1410 (.old 1) (.cut false 1430 (.old 2) .bad)) (.cut false 1410 (.old 3) (.cut true 580 .bad .bad)))) (.cut false 1370 (.old 4) (.cut true 670 (.cut false 1410 (.old 5) (.cut true 640 .bad .bad)) .bad))) (.cut true 610 (.cut false 1550 (.cut true 550 .bad .bad) (.cut true 550 .bad .bad)) .bad)) .bad) (.cut true 730 (.cut false 1820 (.cut true 610 (.cut false 1730 (.cut true 550 .bad .bad) .bad) .bad) .bad) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t91 m) (consKnown (t92 m) (consKnown (t105 m) (consKnown (t107 m) (consKnown (t108 m) nilKnown))))))

private def b121 : Box := ⟨1951, 1991, 1441, 1481⟩
private theorem t121 (m : Model template) : ¬ m.here 6 b121 :=
  via m 9 [b111, b112, b113, b115, b116, b117]
    (.cut true 1880 .bad (.cut false 2338 .bad (.cut true 2110 .bad (.cut false 2508 (.cut true 2220 .bad (.cut false 2418 (.cut true 2280 .bad (.cut false 2378 .bad (.cut true 2310 .bad (.old 0)))) (.cut true 2280 (.cut false 2458 .bad (.old 1)) (.old 2)))) (.cut true 2220 (.cut false 2588 (.cut true 2160 .bad (.cut false 2548 .bad (.old 3))) (.old 4)) (.old 5))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t111 m) (consKnown (t112 m) (consKnown (t113 m) (consKnown (t115 m) (consKnown (t116 m) (consKnown (t117 m) nilKnown))))))

private def b122 : Box := ⟨1951, 1991, 1411, 1481⟩
private theorem t122 (m : Model template) : ¬ m.here 6 b122 :=
  merge m true 1441 (t120 m) (t121 m)

private def b123 : Box := ⟨2358, 2378, 2320, 2338⟩
private theorem t123 (m : Model template) : ¬ m.here 9 b123 :=
  m.polygon 9 b123 2 (by decide +kernel)

private def b124 : Box := ⟨1991, 2031, 1411, 1481⟩
private theorem t124 (m : Model template) : ¬ m.here 6 b124 :=
  via m 9 [b123, b111, b112, b113, b115, b116, b117]
    (.cut true 1880 .bad (.cut false 2338 .bad (.cut true 2110 .bad (.cut false 2508 (.cut true 2220 .bad (.cut false 2418 (.cut true 2280 .bad (.cut false 2378 (.cut true 2310 .bad (.cut false 2358 .bad (.cut true 2320 .bad (.old 0)))) (.cut true 2310 .bad (.old 1)))) (.cut true 2280 (.cut false 2458 .bad (.old 2)) (.old 3)))) (.cut true 2220 (.cut false 2588 (.cut true 2160 .bad (.cut false 2548 .bad (.old 4))) (.old 5)) (.old 6))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t123 m) (consKnown (t111 m) (consKnown (t112 m) (consKnown (t113 m) (consKnown (t115 m) (consKnown (t116 m) (consKnown (t117 m) nilKnown)))))))

private def b125 : Box := ⟨1951, 2031, 1411, 1481⟩
private theorem t125 (m : Model template) : ¬ m.here 6 b125 :=
  merge m false 1991 (t122 m) (t124 m)

private def b126 : Box := ⟨1951, 2031, 1481, 1561⟩
private theorem t126 (m : Model template) : ¬ m.here 6 b126 :=
  via m 9 [b113, b116, b117]
    (.cut true 1880 .bad (.cut false 2338 .bad (.cut true 2110 .bad (.cut false 2508 (.cut true 2220 .bad (.cut false 2418 .bad (.cut true 2280 .bad (.old 0)))) (.cut true 2220 (.cut false 2588 .bad (.old 1)) (.old 2))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t113 m) (consKnown (t116 m) (consKnown (t117 m) nilKnown)))

private def b127 : Box := ⟨1951, 2031, 1411, 1561⟩
private theorem t127 (m : Model template) : ¬ m.here 6 b127 :=
  merge m true 1481 (t125 m) (t126 m)

private def b128 : Box := ⟨1871, 2031, 1411, 1561⟩
private theorem t128 (m : Model template) : ¬ m.here 6 b128 :=
  merge m false 1951 (t119 m) (t127 m)

private def b129 : Box := ⟨1871, 2031, 1561, 1721⟩
private theorem t129 (m : Model template) : ¬ m.here 6 b129 :=
  via m 9 [b113, b116, b117]
    (.cut true 1880 .bad (.cut false 2338 .bad (.cut true 2110 .bad (.cut false 2508 (.cut true 2220 .bad (.cut false 2418 .bad (.cut true 2280 .bad (.old 0)))) (.cut true 2220 (.cut false 2588 .bad (.old 1)) (.old 2))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t113 m) (consKnown (t116 m) (consKnown (t117 m) nilKnown)))

private def b130 : Box := ⟨1871, 2031, 1411, 1721⟩
private theorem t130 (m : Model template) : ¬ m.here 6 b130 :=
  merge m true 1561 (t128 m) (t129 m)

private def b131 : Box := ⟨1721, 1791, 1791, 1871⟩
private theorem t131 (m : Model template) : ¬ m.here 6 b131 :=
  via m 8 [b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 .bad (.cut true 2508 .bad (.cut false 2220 (.cut true 2588 .bad (.old 0)) (.old 1))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t76 m) (consKnown (t77 m) nilKnown))

private def b132 : Box := ⟨1791, 1871, 1721, 1871⟩
private theorem t132 (m : Model template) : ¬ m.here 6 b132 :=
  via m 9 [b116, b117]
    (.cut true 1880 .bad (.cut false 2338 .bad (.cut true 2110 .bad (.cut false 2508 .bad (.cut true 2220 (.cut false 2588 .bad (.old 0)) (.old 1))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t116 m) (consKnown (t117 m) nilKnown))

private def b133 : Box := ⟨1721, 1871, 1871, 2031⟩
private theorem t133 (m : Model template) : ¬ m.here 6 b133 :=
  via m 8 [b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 .bad (.cut true 2508 .bad (.cut false 2220 .bad (.old 0))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t77 m) nilKnown)

private def b134 : Box := ⟨1871, 2031, 1721, 1871⟩
private theorem t134 (m : Model template) : ¬ m.here 6 b134 :=
  via m 9 [b117]
    (.cut true 1880 .bad (.cut false 2338 .bad (.cut true 2110 .bad (.cut false 2508 .bad (.cut true 2220 .bad (.old 0))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t117 m) nilKnown)

private def b135 : Box := ⟨1871, 1951, 1871, 2031⟩
private theorem t135 (m : Model template) : ¬ m.here 6 b135 :=
  via m 8 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b136 : Box := ⟨1951, 2031, 1871, 2031⟩
private theorem t136 (m : Model template) : ¬ m.here 6 b136 :=
  via m 9 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b137 : Box := ⟨1871, 2031, 1871, 2031⟩
private theorem t137 (m : Model template) : ¬ m.here 6 b137 :=
  merge m false 1951 (t135 m) (t136 m)

private def b138 : Box := ⟨1871, 2031, 1721, 2031⟩
private theorem t138 (m : Model template) : ¬ m.here 6 b138 :=
  merge m true 1871 (t134 m) (t137 m)

private def b139 : Box := ⟨1290, 1640, 960, 1411⟩
private theorem t139 (m : Model template) : ¬ m.here 2 b139 :=
  via m 6 [b88, b89, b90, b130, b131, b132, b133, b138]
    (.cut false 1721 (.cut true 1721 .bad (.cut false 1561 (.cut true 1871 .bad (.old 0)) (.cut true 1871 (.cut false 1641 .bad (.cut true 1791 .bad (.old 1))) (.old 2)))) (.cut true 1721 (.cut false 1871 .bad (.old 3)) (.cut false 1871 (.cut true 1871 (.cut false 1791 (.cut true 1791 .bad (.old 4)) (.old 5)) (.old 6)) (.old 7))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t88 m) (consKnown (t89 m) (consKnown (t90 m) (consKnown (t130 m) (consKnown (t131 m) (consKnown (t132 m) (consKnown (t133 m) (consKnown (t138 m) nilKnown))))))))

private def b140 : Box := ⟨1640, 1820, 960, 1190⟩
private theorem t140 (m : Model template) : ¬ m.here 2 b140 :=
  via m 6 [b88, b90, b133, b138]
    (.cut false 1721 (.cut true 1721 .bad (.cut false 1561 (.cut true 1871 .bad (.old 0)) (.cut true 1871 .bad (.old 1)))) (.cut true 1721 .bad (.cut false 1871 (.cut true 1871 .bad (.old 2)) (.old 3))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t88 m) (consKnown (t90 m) (consKnown (t133 m) (consKnown (t138 m) nilKnown))))

private def b141 : Box := ⟨1820, 1996, 960, 1070⟩
private theorem t141 (m : Model template) : ¬ m.here 2 b141 :=
  via m 4 []
    (.cut true 960 (.cut false 2335 .bad (.cut true 730 (.cut false 2505 .bad (.cut true 610 .bad .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b142 : Box := ⟨1820, 1910, 1070, 1130⟩
private theorem t142 (m : Model template) : ¬ m.here 2 b142 :=
  via m 4 []
    (.cut true 960 (.cut false 2335 .bad (.cut true 730 (.cut false 2505 .bad (.cut true 610 (.cut false 2595 .bad (.cut true 550 .bad .bad)) (.cut false 2595 .bad (.cut true 670 (.cut false 2635 .bad (.cut true 640 .bad .bad)) .bad)))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b143 : Box := ⟨1411, 1441, 2011, 2031⟩
private theorem t143 (m : Model template) : ¬ m.here 6 b143 :=
  m.polygon 6 b143 4 (by decide +kernel)

private def b144 : Box := ⟨1820, 1860, 1130, 1190⟩
private theorem t144 (m : Model template) : ¬ m.here 2 b144 :=
  via m 6 [b143]
    (.cut false 1721 (.cut true 1721 .bad (.cut false 1561 (.cut true 1871 .bad (.cut true 1951 .bad (.cut false 1481 (.cut true 1991 .bad (.cut false 1441 (.cut true 2011 .bad (.old 0)) .bad)) .bad))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t143 m) nilKnown)

private def b145 : Box := ⟨1860, 1910, 1130, 1190⟩
private theorem t145 (m : Model template) : ¬ m.here 2 b145 :=
  via m 4 []
    (.cut true 960 (.cut false 2335 .bad (.cut true 730 (.cut false 2505 .bad (.cut true 610 .bad (.cut false 2595 .bad (.cut true 670 .bad .bad)))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b146 : Box := ⟨1820, 1910, 1130, 1190⟩
private theorem t146 (m : Model template) : ¬ m.here 2 b146 :=
  merge m false 1860 (t144 m) (t145 m)

private def b147 : Box := ⟨1820, 1910, 1070, 1190⟩
private theorem t147 (m : Model template) : ¬ m.here 2 b147 :=
  merge m true 1130 (t142 m) (t146 m)

private def b148 : Box := ⟨1910, 1996, 1070, 1190⟩
private theorem t148 (m : Model template) : ¬ m.here 2 b148 :=
  via m 4 []
    (.cut true 960 (.cut false 2335 .bad (.cut true 730 (.cut false 2505 .bad (.cut true 610 .bad .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b149 : Box := ⟨1820, 1996, 1070, 1190⟩
private theorem t149 (m : Model template) : ¬ m.here 2 b149 :=
  merge m false 1910 (t147 m) (t148 m)

private def b150 : Box := ⟨1820, 1996, 960, 1190⟩
private theorem t150 (m : Model template) : ¬ m.here 2 b150 :=
  merge m true 1070 (t141 m) (t149 m)

private def b151 : Box := ⟨1640, 1996, 960, 1190⟩
private theorem t151 (m : Model template) : ¬ m.here 2 b151 :=
  merge m false 1820 (t140 m) (t150 m)

private def b152 : Box := ⟨1411, 1421, 2001, 2011⟩
private theorem t152 (m : Model template) : ¬ m.here 6 b152 :=
  m.polygon 6 b152 4 (by decide +kernel)

private def b153 : Box := ⟨1421, 1431, 2001, 2011⟩
private theorem t153 (m : Model template) : ¬ m.here 6 b153 :=
  m.polygon 6 b153 4 (by decide +kernel)

private def b154 : Box := ⟨1441, 1461, 2011, 2031⟩
private theorem t154 (m : Model template) : ¬ m.here 6 b154 :=
  m.polygon 6 b154 4 (by decide +kernel)

private def b155 : Box := ⟨1640, 1996, 1190, 1411⟩
private theorem t155 (m : Model template) : ¬ m.here 2 b155 :=
  via m 6 [b152, b153, b143, b154]
    (.cut false 1721 (.cut true 1721 .bad (.cut false 1561 (.cut true 1871 .bad (.cut true 1951 .bad (.cut false 1481 (.cut true 1991 .bad (.cut false 1441 (.cut true 2011 (.cut false 1421 (.cut true 2001 .bad (.old 0)) (.cut false 1431 (.cut true 2001 .bad (.old 1)) .bad)) (.old 2)) (.cut false 1461 (.cut true 2011 .bad (.old 3)) .bad))) .bad))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t152 m) (consKnown (t153 m) (consKnown (t143 m) (consKnown (t154 m) nilKnown))))

private def b156 : Box := ⟨1640, 1996, 960, 1411⟩
private theorem t156 (m : Model template) : ¬ m.here 2 b156 :=
  merge m true 1190 (t151 m) (t155 m)

private def b157 : Box := ⟨1290, 1996, 960, 1411⟩
private theorem t157 (m : Model template) : ¬ m.here 2 b157 :=
  merge m false 1640 (t139 m) (t156 m)

private def b158 : Box := ⟨1995, 2335, 500, 960⟩
private theorem t158 (m : Model template) : ¬ m.here 4 b158 :=
  via m 2 [b40, b41, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) .bad) (.cut false 1460 (.old 1) .bad)) .bad) (.old 2))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t41 m) (consKnown (t157 m) nilKnown)))

private def b159 : Box := ⟨1460, 1480, 780, 810⟩
private theorem t159 (m : Model template) : ¬ m.here 2 b159 :=
  via m 0 [b97, b101]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad) (.cut true 560 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 570 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad))) .bad) (.cut true 640 (.cut false 540 (.cut true 610 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 620 (.cut false 510 .bad .bad) .bad) .bad)) .bad) .bad)) .bad) .bad) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 .bad (.cut false 540 (.cut true 960 .bad (.cut false 520 (.cut true 970 .bad (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1070 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.cut true 1110 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1120 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1160 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1170 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad))) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1220 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.old 0) (.cut true 1270 .bad (.old 1)))) (.cut false 560 .bad (.cut true 1260 (.cut false 570 .bad .bad) (.cut false 570 .bad .bad))))) (.cut false 640 (.cut true 1240 (.cut false 610 .bad .bad) (.cut false 610 .bad .bad)) .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t97 m) (consKnown (t101 m) nilKnown))

private def b160 : Box := ⟨1460, 1480, 810, 840⟩
private theorem t160 (m : Model template) : ¬ m.here 2 b160 :=
  via m 0 [b97]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad) (.cut true 560 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 570 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad))) .bad) (.cut true 640 (.cut false 540 (.cut true 610 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 620 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 660 (.cut false 520 (.cut false 510 .bad .bad) .bad) .bad) .bad))) .bad) .bad) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 .bad (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1070 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.cut true 1110 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1120 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 1160 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1170 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad))) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1220 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.old 0) .bad)) (.cut false 560 .bad (.cut true 1260 .bad (.cut false 570 .bad .bad))))) (.cut false 640 (.cut true 1240 .bad (.cut false 610 .bad .bad)) .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t97 m) nilKnown)

private def b161 : Box := ⟨1460, 1480, 840, 870⟩
private theorem t161 (m : Model template) : ¬ m.here 2 b161 :=
  via m 0 [b97]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad) (.cut true 560 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 570 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad))) (.cut true 540 .bad .bad)) (.cut true 640 (.cut false 540 (.cut true 610 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 620 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 660 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 670 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad))) .bad) .bad) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 .bad (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 .bad (.cut false 520 (.cut true 1020 .bad (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1070 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.cut true 1110 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1120 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 1160 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1170 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad))) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1220 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.old 0) .bad)) (.cut false 560 .bad .bad))) .bad)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t97 m) nilKnown)

private def b162 : Box := ⟨1411, 1481, 1721, 1871⟩
private theorem t162 (m : Model template) : ¬ m.here 6 b162 :=
  via m 3 [b42, b43, b52, b53, b65, b66, b67]
    (.cut false 960 (.cut true 1640 (.cut false 730 (.cut true 1460 (.cut false 610 (.cut true 1370 (.old 0) (.cut false 550 (.cut true 1410 (.old 1) (.cut false 520 (.old 2) (.cut true 1430 (.old 3) (.cut false 530 .bad .bad)))) (.cut true 1410 (.old 4) (.cut false 580 (.cut true 1430 (.cut false 560 .bad .bad) (.cut false 560 .bad .bad)) .bad)))) (.cut true 1370 (.old 5) (.cut false 670 (.cut true 1410 (.old 6) .bad) .bad))) (.cut false 610 (.cut true 1550 (.cut false 550 (.cut true 1500 (.cut false 520 (.cut true 1480 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1480 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad))) (.cut false 520 (.cut true 1520 (.cut false 510 .bad .bad) (.cut true 1530 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) (.cut true 1520 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad)))) (.cut true 1500 (.cut false 580 (.cut true 1480 (.cut false 560 .bad .bad) (.cut false 560 .bad .bad)) .bad) (.cut false 580 (.cut true 1520 (.cut false 560 .bad .bad) .bad) .bad))) (.cut false 550 (.cut true 1590 (.cut false 520 (.cut true 1570 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1570 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad))) (.cut false 520 (.cut true 1610 (.cut false 510 .bad .bad) (.cut true 1620 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) (.cut true 1610 (.cut false 530 .bad .bad) .bad))) .bad)) .bad)) .bad) (.cut false 730 (.cut true 1820 (.cut false 610 (.cut true 1730 (.cut false 550 (.cut true 1680 (.cut false 520 (.cut true 1660 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad) .bad) .bad) .bad) .bad) (.cut false 610 (.cut true 1910 .bad (.cut false 550 (.cut true 1950 (.cut false 520 (.cut true 1930 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad) (.cut false 520 (.cut true 1970 (.cut false 510 .bad .bad) (.cut true 1980 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) .bad)) .bad)) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t42 m) (consKnown (t43 m) (consKnown (t52 m) (consKnown (t53 m) (consKnown (t65 m) (consKnown (t66 m) (consKnown (t67 m) nilKnown)))))))

private def b163 : Box := ⟨2020, 2030, 2658, 2678⟩
private theorem t163 (m : Model template) : ¬ m.here 8 b163 :=
  m.polygon 8 b163 2 (by decide +kernel)

private def b164 : Box := ⟨2030, 2050, 2648, 2678⟩
private theorem t164 (m : Model template) : ¬ m.here 8 b164 :=
  m.polygon 8 b164 2 (by decide +kernel)

private def b165 : Box := ⟨2080, 2110, 2608, 2628⟩
private theorem t165 (m : Model template) : ¬ m.here 8 b165 :=
  m.polygon 8 b165 2 (by decide +kernel)

private def b166 : Box := ⟨2330, 2338, 2348, 2358⟩
private theorem t166 (m : Model template) : ¬ m.here 8 b166 :=
  m.polygon 8 b166 2 (by decide +kernel)

private def b167 : Box := ⟨2280, 2310, 2398, 2418⟩
private theorem t167 (m : Model template) : ¬ m.here 8 b167 :=
  m.polygon 8 b167 2 (by decide +kernel)

private def b168 : Box := ⟨2250, 2280, 2438, 2458⟩
private theorem t168 (m : Model template) : ¬ m.here 8 b168 :=
  m.polygon 8 b168 2 (by decide +kernel)

private def b169 : Box := ⟨2130, 2160, 2548, 2588⟩
private theorem t169 (m : Model template) : ¬ m.here 8 b169 :=
  m.polygon 8 b169 2 (by decide +kernel)

private def b170 : Box := ⟨2160, 2190, 2528, 2548⟩
private theorem t170 (m : Model template) : ¬ m.here 8 b170 :=
  m.polygon 8 b170 2 (by decide +kernel)

private def b171 : Box := ⟨1481, 1491, 1841, 1851⟩
private theorem t171 (m : Model template) : ¬ m.here 6 b171 :=
  via m 8 [b163, b164, b165, b70, b166, b83, b167, b71, b168, b72, b73, b169, b170, b74, b75, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 .bad (.cut false 1990 .bad (.cut true 2588 .bad (.cut false 2050 (.cut true 2628 .bad (.cut false 2020 .bad (.cut true 2648 .bad (.cut false 2030 (.cut true 2658 .bad (.old 0)) (.old 1))))) (.cut true 2628 (.cut false 2080 .bad (.cut true 2608 .bad (.old 2))) (.old 3)))))) (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 (.cut false 2280 .bad (.cut true 2378 (.cut false 2310 .bad (.cut true 2358 (.cut false 2320 .bad (.cut false 2330 .bad (.cut true 2348 .bad (.old 4)))) (.cut false 2320 .bad (.old 5)))) (.cut false 2310 (.cut true 2398 .bad (.old 6)) (.old 7)))) (.cut false 2280 (.cut true 2458 (.cut false 2250 .bad (.cut true 2438 .bad (.old 8))) (.old 9)) (.old 10)))) (.cut false 2220 (.cut true 2588 (.cut false 2160 (.cut true 2548 .bad (.cut false 2130 .bad (.old 11))) (.cut true 2548 (.cut false 2190 (.cut true 2528 .bad (.old 12)) (.old 13)) (.old 14))) (.old 15)) (.old 16))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t163 m) (consKnown (t164 m) (consKnown (t165 m) (consKnown (t70 m) (consKnown (t166 m) (consKnown (t83 m) (consKnown (t167 m) (consKnown (t71 m) (consKnown (t168 m) (consKnown (t72 m) (consKnown (t73 m) (consKnown (t169 m) (consKnown (t170 m) (consKnown (t74 m) (consKnown (t75 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown)))))))))))))))))

private def b172 : Box := ⟨1491, 1501, 1831, 1851⟩
private theorem t172 (m : Model template) : ¬ m.here 6 b172 :=
  via m 8 [b163, b164, b165, b70, b83, b167, b71, b168, b72, b73, b169, b170, b74, b75, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 .bad (.cut false 1990 .bad (.cut true 2588 .bad (.cut false 2050 (.cut true 2628 .bad (.cut false 2020 .bad (.cut true 2648 .bad (.cut false 2030 (.cut true 2658 .bad (.old 0)) (.old 1))))) (.cut true 2628 (.cut false 2080 .bad (.cut true 2608 .bad (.old 2))) (.old 3)))))) (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 (.cut false 2280 .bad (.cut true 2378 (.cut false 2310 .bad (.cut true 2358 .bad (.cut false 2320 .bad (.old 4)))) (.cut false 2310 (.cut true 2398 .bad (.old 5)) (.old 6)))) (.cut false 2280 (.cut true 2458 (.cut false 2250 .bad (.cut true 2438 .bad (.old 7))) (.old 8)) (.old 9)))) (.cut false 2220 (.cut true 2588 (.cut false 2160 (.cut true 2548 .bad (.cut false 2130 .bad (.old 10))) (.cut true 2548 (.cut false 2190 (.cut true 2528 .bad (.old 11)) (.old 12)) (.old 13))) (.old 14)) (.old 15))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t163 m) (consKnown (t164 m) (consKnown (t165 m) (consKnown (t70 m) (consKnown (t83 m) (consKnown (t167 m) (consKnown (t71 m) (consKnown (t168 m) (consKnown (t72 m) (consKnown (t73 m) (consKnown (t169 m) (consKnown (t170 m) (consKnown (t74 m) (consKnown (t75 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown))))))))))))))))

private def b173 : Box := ⟨1481, 1501, 1851, 1871⟩
private theorem t173 (m : Model template) : ¬ m.here 6 b173 :=
  via m 8 [b164, b70, b83, b167, b71, b168, b72, b73, b169, b74, b75, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 .bad (.cut false 1990 .bad (.cut true 2588 .bad (.cut false 2050 (.cut true 2628 .bad (.cut false 2020 .bad (.cut true 2648 .bad (.cut false 2030 .bad (.old 0))))) (.cut true 2628 .bad (.old 1)))))) (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 (.cut false 2280 .bad (.cut true 2378 (.cut false 2310 .bad (.cut true 2358 .bad (.cut false 2320 .bad (.old 2)))) (.cut false 2310 (.cut true 2398 .bad (.old 3)) (.old 4)))) (.cut false 2280 (.cut true 2458 (.cut false 2250 .bad (.cut true 2438 .bad (.old 5))) (.old 6)) (.old 7)))) (.cut false 2220 (.cut true 2588 (.cut false 2160 (.cut true 2548 .bad (.cut false 2130 .bad (.old 8))) (.cut true 2548 (.cut false 2190 .bad (.old 9)) (.old 10))) (.old 11)) (.old 12))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t164 m) (consKnown (t70 m) (consKnown (t83 m) (consKnown (t167 m) (consKnown (t71 m) (consKnown (t168 m) (consKnown (t72 m) (consKnown (t73 m) (consKnown (t169 m) (consKnown (t74 m) (consKnown (t75 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown)))))))))))))

private def b174 : Box := ⟨1501, 1521, 1831, 1871⟩
private theorem t174 (m : Model template) : ¬ m.here 6 b174 :=
  via m 8 [b164, b165, b70, b71, b72, b73, b169, b74, b75, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 .bad (.cut false 1990 .bad (.cut true 2588 .bad (.cut false 2050 (.cut true 2628 .bad (.cut false 2020 .bad (.cut true 2648 .bad (.cut false 2030 .bad (.old 0))))) (.cut true 2628 (.cut false 2080 .bad (.cut true 2608 .bad (.old 1))) (.old 2)))))) (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 (.cut false 2280 .bad (.cut true 2378 .bad (.cut false 2310 .bad (.old 3)))) (.cut false 2280 (.cut true 2458 .bad (.old 4)) (.old 5)))) (.cut false 2220 (.cut true 2588 (.cut false 2160 (.cut true 2548 .bad (.cut false 2130 .bad (.old 6))) (.cut true 2548 (.cut false 2190 .bad (.old 7)) (.old 8))) (.old 9)) (.old 10))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t164 m) (consKnown (t165 m) (consKnown (t70 m) (consKnown (t71 m) (consKnown (t72 m) (consKnown (t73 m) (consKnown (t169 m) (consKnown (t74 m) (consKnown (t75 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown)))))))))))

private def b175 : Box := ⟨1521, 1561, 1831, 1871⟩
private theorem t175 (m : Model template) : ¬ m.here 6 b175 :=
  via m 8 [b70, b71, b72, b73, b74, b75, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 .bad (.cut false 1990 .bad (.cut true 2588 .bad (.cut false 2050 .bad (.cut true 2628 .bad (.old 0)))))) (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 (.cut false 2280 .bad (.cut true 2378 .bad (.cut false 2310 .bad (.old 1)))) (.cut false 2280 (.cut true 2458 .bad (.old 2)) (.old 3)))) (.cut false 2220 (.cut true 2588 (.cut false 2160 .bad (.cut true 2548 (.cut false 2190 .bad (.old 4)) (.old 5))) (.old 6)) (.old 7))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t70 m) (consKnown (t71 m) (consKnown (t72 m) (consKnown (t73 m) (consKnown (t74 m) (consKnown (t75 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown))))))))

private def b176 : Box := ⟨1561, 1641, 1791, 1871⟩
private theorem t176 (m : Model template) : ¬ m.here 6 b176 :=
  via m 8 [b163, b164, b165, b70, b72, b73, b74, b75, b76, b77]
    (.cut false 1880 .bad (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 .bad (.cut false 1990 .bad (.cut true 2588 .bad (.cut false 2050 (.cut true 2628 .bad (.cut false 2020 .bad (.cut true 2648 .bad (.cut false 2030 (.cut true 2658 .bad (.old 0)) (.old 1))))) (.cut true 2628 (.cut false 2080 .bad (.cut true 2608 .bad (.old 2))) (.old 3)))))) (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 .bad (.cut false 2280 (.cut true 2458 .bad (.old 4)) (.old 5)))) (.cut false 2220 (.cut true 2588 (.cut false 2160 .bad (.cut true 2548 (.cut false 2190 .bad (.old 6)) (.old 7))) (.old 8)) (.old 9))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t163 m) (consKnown (t164 m) (consKnown (t165 m) (consKnown (t70 m) (consKnown (t72 m) (consKnown (t73 m) (consKnown (t74 m) (consKnown (t75 m) (consKnown (t76 m) (consKnown (t77 m) nilKnown))))))))))

private def b177 : Box := ⟨1480, 1500, 850, 870⟩
private theorem t177 (m : Model template) : ¬ m.here 2 b177 :=
  via m 6 [b162, b171, b172, b173, b174, b175, b88, b176, b89, b90, b130, b131, b132, b133, b138]
    (.cut false 1721 (.cut true 1721 .bad (.cut false 1561 (.cut true 1871 (.cut false 1481 (.old 0) (.cut true 1791 .bad (.cut false 1521 (.cut true 1831 .bad (.cut false 1501 (.cut true 1851 (.cut false 1491 (.cut true 1841 .bad (.old 1)) (.old 2)) (.old 3)) (.old 4))) (.cut true 1831 .bad (.old 5))))) (.old 6)) (.cut true 1871 (.cut false 1641 (.cut true 1791 .bad (.old 7)) (.cut true 1791 .bad (.old 8))) (.old 9)))) (.cut true 1721 (.cut false 1871 .bad (.old 10)) (.cut false 1871 (.cut true 1871 (.cut false 1791 (.cut true 1791 .bad (.old 11)) (.old 12)) (.old 13)) (.old 14))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t162 m) (consKnown (t171 m) (consKnown (t172 m) (consKnown (t173 m) (consKnown (t174 m) (consKnown (t175 m) (consKnown (t88 m) (consKnown (t176 m) (consKnown (t89 m) (consKnown (t90 m) (consKnown (t130 m) (consKnown (t131 m) (consKnown (t132 m) (consKnown (t133 m) (consKnown (t138 m) nilKnown)))))))))))))))

private def b178 : Box := ⟨1460, 1500, 870, 900⟩
private theorem t178 (m : Model template) : ¬ m.here 2 b178 :=
  via m 6 [b162, b173, b174, b175, b88, b176, b89, b90, b130, b131, b132, b133, b138]
    (.cut false 1721 (.cut true 1721 .bad (.cut false 1561 (.cut true 1871 (.cut false 1481 (.old 0) (.cut true 1791 .bad (.cut false 1521 (.cut true 1831 .bad (.cut false 1501 (.cut true 1851 .bad (.old 1)) (.old 2))) (.cut true 1831 .bad (.old 3))))) (.old 4)) (.cut true 1871 (.cut false 1641 (.cut true 1791 .bad (.old 5)) (.cut true 1791 .bad (.old 6))) (.old 7)))) (.cut true 1721 (.cut false 1871 .bad (.old 8)) (.cut false 1871 (.cut true 1871 (.cut false 1791 (.cut true 1791 .bad (.old 9)) (.old 10)) (.old 11)) (.old 12))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t162 m) (consKnown (t173 m) (consKnown (t174 m) (consKnown (t175 m) (consKnown (t88 m) (consKnown (t176 m) (consKnown (t89 m) (consKnown (t90 m) (consKnown (t130 m) (consKnown (t131 m) (consKnown (t132 m) (consKnown (t133 m) (consKnown (t138 m) nilKnown)))))))))))))

private def b179 : Box := ⟨1460, 1550, 900, 960⟩
private theorem t179 (m : Model template) : ¬ m.here 2 b179 :=
  via m 6 [b88, b89, b90, b130, b131, b132, b133, b138]
    (.cut false 1721 (.cut true 1721 .bad (.cut false 1561 (.cut true 1871 .bad (.old 0)) (.cut true 1871 (.cut false 1641 .bad (.cut true 1791 .bad (.old 1))) (.old 2)))) (.cut true 1721 (.cut false 1871 .bad (.old 3)) (.cut false 1871 (.cut true 1871 (.cut false 1791 (.cut true 1791 .bad (.old 4)) (.old 5)) (.old 6)) (.old 7))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t88 m) (consKnown (t89 m) (consKnown (t90 m) (consKnown (t130 m) (consKnown (t131 m) (consKnown (t132 m) (consKnown (t133 m) (consKnown (t138 m) nilKnown))))))))

private def b180 : Box := ⟨2335, 2415, 500, 610⟩
private theorem t180 (m : Model template) : ¬ m.here 4 b180 :=
  via m 2 [b40, b41, b159, b160, b161, b177, b178, b179, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) .bad) (.cut false 1460 (.old 1) (.cut true 840 (.cut false 1550 (.cut true 780 .bad (.cut false 1500 (.cut true 810 (.cut false 1480 (.old 2) .bad) (.cut false 1480 (.old 3) .bad)) .bad)) .bad) (.cut false 1550 (.cut true 900 (.cut false 1500 (.cut true 870 (.cut false 1480 (.old 4) (.cut true 850 .bad (.old 5))) (.old 6)) .bad) (.old 7)) .bad)))) .bad) (.old 8))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t41 m) (consKnown (t159 m) (consKnown (t160 m) (consKnown (t161 m) (consKnown (t177 m) (consKnown (t178 m) (consKnown (t179 m) (consKnown (t157 m) nilKnown)))))))))

private def b181 : Box := ⟨500, 510, 1060, 1070⟩
private theorem t181 (m : Model template) : ¬ m.here 0 b181 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b182 : Box := ⟨510, 520, 1060, 1070⟩
private theorem t182 (m : Model template) : ¬ m.here 0 b182 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b183 : Box := ⟨500, 520, 1060, 1070⟩
private theorem t183 (m : Model template) : ¬ m.here 0 b183 :=
  merge m false 510 (t181 m) (t182 m)

private def b184 : Box := ⟨500, 520, 1070, 1090⟩
private theorem t184 (m : Model template) : ¬ m.here 0 b184 :=
  via m 3 [b5]
    (.cut false 960 .bad (.cut true 1640 .bad (.cut false 1190 .bad (.old 0))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t5 m) nilKnown)

private def b185 : Box := ⟨500, 520, 1060, 1090⟩
private theorem t185 (m : Model template) : ¬ m.here 0 b185 :=
  merge m true 1070 (t183 m) (t184 m)

private def b186 : Box := ⟨1460, 1480, 580, 610⟩
private theorem t186 (m : Model template) : ¬ m.here 2 b186 :=
  via m 0 [b185, b6, b11, b27, b14, b34, b19]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 .bad (.cut true 790 (.cut false 590 (.cut true 740 .bad (.cut false 540 (.cut true 760 .bad (.cut false 520 (.cut true 770 .bad (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 840 (.cut false 540 (.cut true 810 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 820 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 860 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 870 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad))) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 (.cut true 910 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 920 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 960 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 970 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad))) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.old 0) (.cut true 1070 .bad (.cut false 530 .bad .bad)))) (.cut false 560 .bad (.cut true 1060 (.cut false 570 .bad .bad) (.cut false 570 .bad .bad))))) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.old 1) (.cut false 560 (.old 2) (.cut true 1110 (.cut false 570 .bad .bad) (.old 3)))) (.old 4)) (.cut false 640 (.cut true 1140 (.cut false 610 (.cut true 1110 .bad (.cut true 1120 .bad (.cut false 600 .bad .bad))) .bad) (.old 5)) .bad)) (.old 6)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t185 m) (consKnown (t6 m) (consKnown (t11 m) (consKnown (t27 m) (consKnown (t14 m) (consKnown (t34 m) (consKnown (t19 m) nilKnown)))))))

private def b187 : Box := ⟨1460, 1480, 610, 640⟩
private theorem t187 (m : Model template) : ¬ m.here 2 b187 :=
  via m 0 [b185, b6, b11, b27, b14, b34, b19]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 .bad (.cut true 790 .bad (.cut false 590 (.cut true 840 (.cut false 540 (.cut true 810 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 820 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 860 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 870 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad))) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 (.cut true 910 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 920 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 960 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 970 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad))) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.old 0) .bad)) (.cut false 560 .bad (.cut true 1060 .bad (.cut false 570 .bad .bad))))) (.cut false 640 (.cut true 1040 .bad (.cut false 610 .bad .bad)) .bad))) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.old 1) (.cut false 560 (.old 2) (.cut true 1110 (.cut false 570 .bad .bad) (.old 3)))) (.old 4)) (.cut false 640 (.cut true 1140 (.cut false 610 .bad (.cut true 1110 .bad (.cut false 620 .bad .bad))) (.old 5)) .bad)) (.old 6)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t185 m) (consKnown (t6 m) (consKnown (t11 m) (consKnown (t27 m) (consKnown (t14 m) (consKnown (t34 m) (consKnown (t19 m) nilKnown)))))))

private def b188 : Box := ⟨1460, 1480, 640, 670⟩
private theorem t188 (m : Model template) : ¬ m.here 2 b188 :=
  via m 0 [b185, b6, b27, b14, b34, b19, b38]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 .bad (.cut true 790 .bad (.cut false 590 (.cut true 840 (.cut false 540 (.cut true 810 .bad (.cut false 520 (.cut true 820 .bad (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 860 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 870 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad))) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 (.cut true 910 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 920 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 960 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 970 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad))) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.old 0) .bad)) (.cut false 560 .bad .bad))) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.old 1) (.cut false 560 .bad (.cut true 1110 .bad (.old 2)))) (.old 3)) (.cut false 640 (.cut true 1140 (.cut false 610 .bad .bad) (.old 4)) .bad)) (.old 5)) (.cut false 790 (.cut true 1190 .bad (.old 6)) .bad)))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t185 m) (consKnown (t6 m) (consKnown (t27 m) (consKnown (t14 m) (consKnown (t34 m) (consKnown (t19 m) (consKnown (t38 m) nilKnown)))))))

private def b189 : Box := ⟨1460, 1480, 670, 700⟩
private theorem t189 (m : Model template) : ¬ m.here 2 b189 :=
  via m 0 [b185, b6, b14, b34, b19, b38]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) .bad) .bad) .bad) .bad) .bad) .bad) (.cut true 790 .bad (.cut false 590 (.cut true 840 .bad (.cut false 540 (.cut true 860 .bad (.cut false 520 (.cut true 870 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad))) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 (.cut true 910 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 920 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 960 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 970 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.old 0) .bad)) (.cut false 560 .bad .bad))) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.old 1) (.cut false 560 .bad .bad)) (.old 2)) (.cut false 640 (.cut true 1140 (.cut false 610 .bad .bad) (.old 3)) .bad)) (.old 4)) (.cut false 790 (.cut true 1190 .bad (.old 5)) .bad)))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t185 m) (consKnown (t6 m) (consKnown (t14 m) (consKnown (t34 m) (consKnown (t19 m) (consKnown (t38 m) nilKnown))))))

private def b190 : Box := ⟨1460, 1480, 700, 730⟩
private theorem t190 (m : Model template) : ¬ m.here 2 b190 :=
  via m 0 [b185, b6, b14, b34, b19]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad) .bad) .bad) .bad) .bad) .bad) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 (.cut true 910 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 920 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 960 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 970 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.old 0) .bad)) (.cut false 560 .bad .bad))) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.old 1) (.cut false 560 .bad .bad)) (.old 2)) (.cut false 640 (.cut true 1140 .bad (.old 3)) .bad)) (.old 4)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t185 m) (consKnown (t6 m) (consKnown (t14 m) (consKnown (t34 m) (consKnown (t19 m) nilKnown)))))

private def b191 : Box := ⟨1460, 1480, 730, 750⟩
private theorem t191 (m : Model template) : ¬ m.here 2 b191 :=
  via m 0 [b97, b101]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad) (.cut true 560 (.cut false 520 (.cut false 510 .bad .bad) .bad) .bad)) .bad) .bad) .bad) .bad) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 (.cut true 910 .bad (.cut false 520 (.cut true 920 .bad (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 960 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 970 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1070 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad))) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.cut true 1110 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1120 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1160 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1170 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad))) (.cut false 640 (.cut true 1140 .bad (.cut false 610 .bad .bad)) .bad)) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1220 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1220 .bad (.cut false 530 .bad .bad)))) (.cut false 560 .bad (.cut true 1210 (.cut false 570 .bad .bad) (.cut false 570 .bad .bad)))) (.cut false 540 (.cut true 1260 (.cut false 520 (.cut false 510 .bad .bad) (.cut false 530 .bad .bad)) (.cut false 520 (.old 0) (.cut true 1270 (.cut false 530 .bad .bad) (.old 1)))) (.cut false 560 (.cut true 1260 (.cut false 550 .bad .bad) (.cut true 1270 (.cut false 550 .bad .bad) (.cut false 550 .bad .bad))) (.cut true 1260 (.cut false 570 .bad .bad) (.cut false 570 .bad (.cut true 1270 (.cut false 580 .bad .bad) (.cut false 580 .bad .bad))))))) (.cut false 640 (.cut true 1240 (.cut false 610 .bad .bad) (.cut false 610 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 600 .bad .bad))) (.cut true 1260 (.cut false 620 .bad .bad) (.cut false 620 .bad .bad)))) (.cut true 1240 .bad (.cut false 660 .bad .bad))))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t97 m) (consKnown (t101 m) nilKnown))

private def b192 : Box := ⟨1460, 1480, 750, 780⟩
private theorem t192 (m : Model template) : ¬ m.here 2 b192 :=
  via m 0 [b97, b101]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad) (.cut true 560 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 570 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad))) .bad) .bad) .bad) .bad) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 .bad (.cut false 540 (.cut true 960 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 970 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1070 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.cut true 1110 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1120 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1160 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1170 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad))) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1220 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad (.cut true 1210 .bad (.cut false 570 .bad .bad)))) (.cut false 540 (.cut true 1260 (.cut false 520 (.cut false 510 .bad .bad) (.cut false 530 .bad .bad)) (.cut false 520 (.old 0) (.cut true 1270 (.cut false 530 .bad .bad) (.old 1)))) (.cut false 560 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 550 .bad .bad))) (.cut true 1260 (.cut false 570 .bad .bad) (.cut false 570 .bad (.cut true 1270 .bad (.cut false 580 .bad .bad))))))) (.cut false 640 (.cut true 1240 (.cut false 610 .bad .bad) (.cut false 610 .bad (.cut true 1260 .bad (.cut false 620 .bad .bad)))) .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t97 m) (consKnown (t101 m) nilKnown))

private def b193 : Box := ⟨2415, 2455, 500, 520⟩
private theorem t193 (m : Model template) : ¬ m.here 4 b193 :=
  via m 2 [b40, b186, b187, b188, b189, b190, b41, b191, b192, b159, b160, b161, b178, b179, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 .bad (.cut false 1500 (.cut true 580 .bad (.cut false 1480 (.old 1) .bad)) .bad)) .bad) (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 (.cut false 1480 (.old 2) .bad) (.cut false 1480 (.old 3) .bad)) .bad) (.cut false 1500 (.cut true 700 (.cut false 1480 (.old 4) .bad) (.cut false 1480 (.old 5) .bad)) .bad)) .bad))) (.cut false 1460 (.old 6) (.cut true 840 (.cut false 1550 (.cut true 780 (.cut false 1500 (.cut true 750 (.cut false 1480 (.old 7) .bad) (.cut false 1480 (.old 8) .bad)) .bad) (.cut false 1500 (.cut true 810 (.cut false 1480 (.old 9) .bad) (.cut false 1480 (.old 10) .bad)) .bad)) .bad) (.cut false 1550 (.cut true 900 (.cut false 1500 (.cut true 870 (.cut false 1480 (.old 11) .bad) (.old 12)) .bad) (.old 13)) .bad)))) .bad) (.old 14))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t186 m) (consKnown (t187 m) (consKnown (t188 m) (consKnown (t189 m) (consKnown (t190 m) (consKnown (t41 m) (consKnown (t191 m) (consKnown (t192 m) (consKnown (t159 m) (consKnown (t160 m) (consKnown (t161 m) (consKnown (t178 m) (consKnown (t179 m) (consKnown (t157 m) nilKnown)))))))))))))))

private def b194 : Box := ⟨1411, 1481, 1641, 1721⟩
private theorem t194 (m : Model template) : ¬ m.here 6 b194 :=
  via m 3 [b42, b43, b52, b53]
    (.cut false 960 (.cut true 1640 (.cut false 730 (.cut true 1460 (.cut false 610 (.cut true 1370 (.old 0) (.cut false 550 (.cut true 1410 (.old 1) (.cut false 520 (.old 2) (.cut true 1430 (.old 3) (.cut false 530 .bad .bad)))) .bad)) .bad) (.cut false 610 (.cut true 1550 (.cut false 550 (.cut true 1500 (.cut false 520 (.cut true 1480 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad) (.cut false 520 (.cut true 1520 (.cut false 510 .bad .bad) (.cut true 1530 (.cut false 510 .bad .bad) .bad)) .bad)) .bad) .bad) .bad)) .bad) (.cut false 730 (.cut true 1820 .bad (.cut false 610 (.cut true 1910 (.cut false 550 (.cut true 1860 (.cut false 520 (.cut true 1840 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad) (.cut false 520 (.cut true 1880 (.cut false 510 .bad .bad) (.cut true 1890 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) .bad)) .bad) (.cut false 550 (.cut true 1950 (.cut false 520 (.cut true 1930 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1930 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad))) (.cut false 520 (.cut true 1970 (.cut false 510 .bad .bad) (.cut true 1980 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) (.cut true 1970 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad)))) .bad)) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t42 m) (consKnown (t43 m) (consKnown (t52 m) (consKnown (t53 m) nilKnown))))

private def b195 : Box := ⟨1430, 1650, 2508, 2678⟩
private theorem t195 (m : Model template) : ¬ m.here 8 b195 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b196 : Box := ⟨2358, 2368, 2338, 2348⟩
private theorem t196 (m : Model template) : ¬ m.here 10 b196 :=
  m.polygon 10 b196 2 (by decide +kernel)

private def b197 : Box := ⟨2368, 2378, 2338, 2358⟩
private theorem t197 (m : Model template) : ¬ m.here 10 b197 :=
  m.polygon 10 b197 2 (by decide +kernel)

private def b198 : Box := ⟨2378, 2418, 2338, 2358⟩
private theorem t198 (m : Model template) : ¬ m.here 10 b198 :=
  m.polygon 10 b198 2 (by decide +kernel)

private def b199 : Box := ⟨2398, 2418, 2358, 2388⟩
private theorem t199 (m : Model template) : ¬ m.here 10 b199 :=
  m.polygon 10 b199 2 (by decide +kernel)

private def b200 : Box := ⟨2418, 2508, 2338, 2388⟩
private theorem t200 (m : Model template) : ¬ m.here 10 b200 :=
  m.polygon 10 b200 2 (by decide +kernel)

private def b201 : Box := ⟨2458, 2508, 2388, 2448⟩
private theorem t201 (m : Model template) : ¬ m.here 10 b201 :=
  m.polygon 10 b201 2 (by decide +kernel)

private def b202 : Box := ⟨2508, 2678, 2338, 2448⟩
private theorem t202 (m : Model template) : ¬ m.here 10 b202 :=
  m.polygon 10 b202 2 (by decide +kernel)

private def b203 : Box := ⟨2508, 2588, 2448, 2498⟩
private theorem t203 (m : Model template) : ¬ m.here 10 b203 :=
  m.polygon 10 b203 2 (by decide +kernel)

private def b204 : Box := ⟨2588, 2678, 2448, 2558⟩
private theorem t204 (m : Model template) : ¬ m.here 10 b204 :=
  m.polygon 10 b204 2 (by decide +kernel)

private def b205 : Box := ⟨1991, 2031, 3185, 3265⟩
private theorem t205 (m : Model template) : ¬ m.here 7 b205 :=
  via m 10 [b196, b197, b198, b199, b200, b201, b202, b203, b204]
    (.cut true 2788 (.cut false 2338 .bad (.cut true 2558 (.cut false 2508 (.cut true 2448 (.cut false 2418 (.cut true 2388 (.cut false 2378 (.cut true 2358 (.cut false 2358 .bad (.cut false 2368 (.cut true 2348 (.old 0) .bad) (.old 1))) .bad) (.cut true 2358 (.old 2) (.cut false 2398 .bad (.old 3)))) .bad) (.cut true 2388 (.old 4) (.cut false 2458 .bad (.old 5)))) .bad) (.cut true 2448 (.old 6) (.cut false 2588 (.cut true 2498 (.old 7) .bad) (.old 8)))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t196 m) (consKnown (t197 m) (consKnown (t198 m) (consKnown (t199 m) (consKnown (t200 m) (consKnown (t201 m) (consKnown (t202 m) (consKnown (t203 m) (consKnown (t204 m) nilKnown)))))))))

private def b206 : Box := ⟨1650, 1760, 2338, 2508⟩
private theorem t206 (m : Model template) : ¬ m.here 8 b206 :=
  via m 7 [b205]
    (.cut false 1721 .bad (.cut true 2955 .bad (.cut false 1871 .bad (.cut true 3105 .bad (.cut false 1951 .bad (.cut true 3185 .bad (.cut false 1991 .bad (.old 0))))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t205 m) nilKnown)

private def b207 : Box := ⟨1411, 1441, 1411, 1481⟩
private theorem t207 (m : Model template) : ¬ m.here 6 b207 :=
  via m 3 []
    (.cut false 960 (.cut true 1640 .bad (.cut false 730 (.cut true 1820 (.cut false 610 (.cut true 1730 .bad (.cut false 550 .bad .bad)) .bad) (.cut false 610 (.cut true 1910 (.cut false 550 .bad .bad) (.cut false 550 (.cut true 1950 .bad (.cut false 520 .bad .bad)) (.cut true 1950 .bad (.cut false 580 .bad .bad)))) (.cut true 1910 .bad (.cut false 670 (.cut true 1950 .bad (.cut false 640 .bad .bad)) .bad)))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b208 : Box := ⟨1970, 1980, 500, 510⟩
private theorem t208 (m : Model template) : ¬ m.here 2 b208 :=
  via m 4 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b209 : Box := ⟨1970, 1980, 510, 520⟩
private theorem t209 (m : Model template) : ¬ m.here 2 b209 :=
  via m 4 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b210 : Box := ⟨1970, 1980, 500, 520⟩
private theorem t210 (m : Model template) : ¬ m.here 2 b210 :=
  merge m true 510 (t208 m) (t209 m)

private def b211 : Box := ⟨1980, 1990, 500, 510⟩
private theorem t211 (m : Model template) : ¬ m.here 2 b211 :=
  via m 4 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b212 : Box := ⟨1980, 1990, 510, 520⟩
private theorem t212 (m : Model template) : ¬ m.here 2 b212 :=
  via m 4 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b213 : Box := ⟨1980, 1990, 500, 520⟩
private theorem t213 (m : Model template) : ¬ m.here 2 b213 :=
  merge m true 510 (t211 m) (t212 m)

private def b214 : Box := ⟨1990, 1996, 500, 520⟩
private theorem t214 (m : Model template) : ¬ m.here 2 b214 :=
  via m 4 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b215 : Box := ⟨1980, 1996, 500, 520⟩
private theorem t215 (m : Model template) : ¬ m.here 2 b215 :=
  merge m false 1990 (t213 m) (t214 m)

private def b216 : Box := ⟨1970, 1996, 500, 520⟩
private theorem t216 (m : Model template) : ¬ m.here 2 b216 :=
  merge m false 1980 (t210 m) (t215 m)

private def b217 : Box := ⟨1990, 1996, 530, 540⟩
private theorem t217 (m : Model template) : ¬ m.here 2 b217 :=
  via m 4 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b218 : Box := ⟨1990, 1996, 540, 550⟩
private theorem t218 (m : Model template) : ¬ m.here 2 b218 :=
  via m 4 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b219 : Box := ⟨1990, 1996, 530, 550⟩
private theorem t219 (m : Model template) : ¬ m.here 2 b219 :=
  merge m true 540 (t217 m) (t218 m)

private def b220 : Box := ⟨1441, 1481, 1411, 1481⟩
private theorem t220 (m : Model template) : ¬ m.here 6 b220 :=
  via m 2 [b216, b219]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 .bad (.cut true 610 (.cut false 1550 .bad (.cut true 550 (.cut false 1590 .bad (.cut false 1610 .bad (.cut true 520 (.cut false 1620 .bad (.cut false 1630 .bad (.cut true 510 .bad .bad))) .bad))) .bad)) .bad)) .bad) (.cut true 730 (.cut false 1820 (.cut true 610 (.cut false 1730 (.cut true 550 (.cut false 1680 (.cut true 520 (.cut false 1660 (.cut false 1650 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1670 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad) (.cut false 1700 (.cut true 520 (.cut false 1690 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) (.cut true 520 (.cut false 1710 (.cut true 510 .bad .bad) (.cut false 1720 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1710 .bad (.cut true 530 .bad .bad))))) .bad) (.cut true 550 (.cut false 1770 (.cut true 520 (.cut false 1750 (.cut false 1740 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1760 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1750 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1790 (.cut true 520 (.cut false 1780 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.cut false 1800 (.cut true 510 .bad .bad) (.cut false 1810 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1800 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) (.cut false 1770 .bad (.cut true 580 (.cut false 1790 .bad (.cut false 1800 .bad (.cut true 560 .bad .bad))) .bad)))) .bad) (.cut true 610 (.cut false 1910 (.cut true 550 (.cut false 1860 (.cut true 520 (.cut false 1840 (.cut false 1830 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1850 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1840 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1880 (.cut true 520 (.cut false 1870 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.cut false 1890 (.cut true 510 .bad .bad) (.cut false 1900 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1890 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) (.cut false 1860 (.cut true 580 (.cut false 1840 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)) .bad) (.cut true 580 (.cut false 1880 (.cut true 560 .bad .bad) (.cut false 1890 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad))) .bad))) (.cut true 550 (.cut false 1950 (.cut true 520 (.cut false 1930 (.cut false 1920 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1940 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1930 (.cut true 530 .bad .bad) (.cut true 530 .bad (.cut false 1940 .bad (.cut true 540 .bad .bad))))) (.cut false 1970 (.cut true 520 (.cut false 1960 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad (.cut false 1960 (.cut true 540 .bad .bad) (.cut true 540 .bad .bad)))) (.cut true 520 (.old 0) (.cut false 1980 (.cut true 530 .bad (.cut true 540 .bad .bad)) (.cut true 530 .bad (.cut false 1990 (.cut true 540 .bad .bad) (.old 1))))))) (.cut false 1950 (.cut true 580 (.cut false 1930 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)) (.cut false 1930 .bad (.cut true 590 .bad .bad))) (.cut true 580 (.cut false 1970 (.cut true 560 .bad .bad) (.cut false 1980 (.cut true 560 .bad (.cut true 570 .bad .bad)) (.cut true 560 .bad (.cut false 1990 (.cut true 570 .bad .bad) (.cut true 570 .bad .bad))))) (.cut false 1970 (.cut true 590 .bad .bad) (.cut false 1980 (.cut true 590 .bad .bad) (.cut true 590 .bad (.cut false 1990 (.cut true 600 .bad .bad) (.cut true 600 .bad .bad))))))))) (.cut false 1910 .bad (.cut true 670 (.cut false 1950 (.cut true 640 .bad .bad) (.cut true 640 (.cut false 1970 (.cut true 620 .bad .bad) (.cut false 1980 (.cut true 620 .bad .bad) (.cut true 620 .bad .bad))) (.cut false 1970 .bad (.cut false 1980 .bad (.cut true 650 .bad .bad))))) .bad)))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t216 m) (consKnown (t219 m) nilKnown))

private def b221 : Box := ⟨1411, 1481, 1411, 1481⟩
private theorem t221 (m : Model template) : ¬ m.here 6 b221 :=
  merge m false 1441 (t207 m) (t220 m)

private def b222 : Box := ⟨1411, 1481, 1481, 1561⟩
private theorem t222 (m : Model template) : ¬ m.here 6 b222 :=
  via m 3 [b42]
    (.cut false 960 (.cut true 1640 (.cut false 730 (.cut true 1460 (.cut false 610 (.cut true 1370 (.old 0) .bad) .bad) .bad) .bad) (.cut false 730 (.cut true 1820 (.cut false 610 (.cut true 1730 (.cut false 550 (.cut true 1680 (.cut false 520 (.cut true 1660 .bad (.cut false 510 .bad .bad)) .bad) (.cut false 520 (.cut true 1700 (.cut false 510 .bad .bad) (.cut true 1710 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) .bad)) .bad) (.cut false 550 (.cut true 1770 (.cut false 520 (.cut true 1750 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1750 .bad (.cut false 530 .bad .bad))) (.cut false 520 (.cut true 1790 (.cut false 510 .bad .bad) (.cut true 1800 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) (.cut true 1790 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad)))) .bad)) .bad) (.cut false 610 (.cut true 1910 (.cut false 550 (.cut true 1860 (.cut false 520 (.cut true 1840 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1840 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad))) (.cut false 520 (.cut true 1880 (.cut false 510 .bad .bad) (.cut true 1890 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) (.cut true 1880 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad)))) (.cut true 1860 (.cut false 580 (.cut true 1840 .bad (.cut false 560 .bad .bad)) .bad) (.cut false 580 (.cut true 1880 (.cut false 560 .bad .bad) (.cut false 560 .bad .bad)) .bad))) (.cut false 550 (.cut true 1950 (.cut false 520 (.cut true 1930 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1930 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad))) (.cut false 520 (.cut true 1970 (.cut false 510 .bad .bad) (.cut true 1980 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) (.cut true 1970 (.cut false 530 .bad .bad) (.cut false 530 .bad (.cut true 1980 .bad (.cut false 540 .bad .bad)))))) (.cut true 1950 (.cut false 580 (.cut true 1930 (.cut false 560 .bad .bad) (.cut false 560 .bad .bad)) .bad) (.cut false 580 (.cut true 1970 (.cut false 560 .bad .bad) (.cut false 560 .bad .bad)) (.cut true 1970 .bad (.cut false 590 .bad .bad)))))) (.cut true 1910 .bad (.cut false 670 (.cut true 1950 .bad (.cut false 640 .bad .bad)) .bad)))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t42 m) nilKnown)

private def b223 : Box := ⟨1411, 1481, 1411, 1561⟩
private theorem t223 (m : Model template) : ¬ m.here 6 b223 :=
  merge m true 1481 (t221 m) (t222 m)

private def b224 : Box := ⟨1481, 1561, 1411, 1481⟩
private theorem t224 (m : Model template) : ¬ m.here 6 b224 :=
  via m 2 [b0, b216, b219]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) .bad) .bad) .bad) .bad) (.cut true 730 (.cut false 1820 (.cut true 610 (.cut false 1730 (.cut true 550 (.cut false 1680 (.cut true 520 (.cut false 1660 .bad (.cut false 1670 .bad (.cut true 510 .bad .bad))) .bad) (.cut false 1700 (.cut true 520 (.cut false 1690 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) (.cut true 520 (.cut false 1710 (.cut true 510 .bad .bad) (.cut false 1720 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad))) .bad) (.cut true 550 (.cut false 1770 (.cut true 520 (.cut false 1750 (.cut false 1740 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1760 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1750 .bad (.cut true 530 .bad .bad))) (.cut false 1790 (.cut true 520 (.cut false 1780 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.cut false 1800 (.cut true 510 .bad .bad) (.cut false 1810 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1800 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) .bad)) .bad) (.cut true 610 (.cut false 1910 (.cut true 550 (.cut false 1860 (.cut true 520 (.cut false 1840 (.cut false 1830 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1850 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1840 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1880 (.cut true 520 (.cut false 1870 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.cut false 1890 (.cut true 510 .bad .bad) (.cut false 1900 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1890 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) (.cut false 1860 (.cut true 580 (.cut false 1840 .bad (.cut true 560 .bad .bad)) .bad) (.cut true 580 (.cut false 1880 (.cut true 560 .bad .bad) (.cut false 1890 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad))) .bad))) (.cut true 550 (.cut false 1950 (.cut true 520 (.cut false 1930 (.cut false 1920 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1940 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1930 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1970 (.cut true 520 (.cut false 1960 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.old 1) (.cut false 1980 (.cut true 530 .bad .bad) (.cut true 530 .bad (.cut false 1990 (.cut true 540 .bad .bad) (.old 2))))))) (.cut false 1950 (.cut true 580 (.cut false 1930 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)) .bad) (.cut true 580 (.cut false 1970 (.cut true 560 .bad .bad) (.cut false 1980 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad))) (.cut false 1970 .bad (.cut false 1980 (.cut true 590 .bad .bad) (.cut true 590 .bad .bad))))))) (.cut false 1910 .bad (.cut true 670 (.cut false 1950 .bad (.cut true 640 .bad .bad)) .bad)))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t216 m) (consKnown (t219 m) nilKnown)))

private def b225 : Box := ⟨1561, 1641, 1411, 1481⟩
private theorem t225 (m : Model template) : ¬ m.here 6 b225 :=
  via m 2 [b0, b91, b92, b98, b216]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) (.cut true 550 (.cut false 1410 (.old 1) (.cut false 1430 (.old 2) (.cut true 520 (.old 3) .bad))) .bad)) .bad) .bad) .bad) (.cut true 730 (.cut false 1820 (.cut true 610 (.cut false 1730 .bad (.cut true 550 (.cut false 1770 (.cut true 520 (.cut false 1750 .bad (.cut false 1760 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad) (.cut false 1790 (.cut true 520 (.cut false 1780 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) (.cut true 520 (.cut false 1800 (.cut true 510 .bad .bad) (.cut false 1810 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad))) .bad)) .bad) (.cut true 610 (.cut false 1910 (.cut true 550 (.cut false 1860 (.cut true 520 (.cut false 1840 (.cut false 1830 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1850 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1840 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1880 (.cut true 520 (.cut false 1870 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.cut false 1890 (.cut true 510 .bad .bad) (.cut false 1900 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1890 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) .bad) (.cut true 550 (.cut false 1950 (.cut true 520 (.cut false 1930 (.cut false 1920 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1940 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1930 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1970 (.cut true 520 (.cut false 1960 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.old 4) (.cut false 1980 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) (.cut false 1950 (.cut true 580 (.cut false 1930 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)) .bad) (.cut true 580 (.cut false 1970 (.cut true 560 .bad .bad) (.cut false 1980 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad))) .bad)))) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t91 m) (consKnown (t92 m) (consKnown (t98 m) (consKnown (t216 m) nilKnown)))))

private def b226 : Box := ⟨1641, 1721, 1411, 1481⟩
private theorem t226 (m : Model template) : ¬ m.here 6 b226 :=
  via m 2 [b0, b91, b92, b98, b102, b216]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) (.cut true 550 (.cut false 1410 (.old 1) (.cut false 1430 (.old 2) (.cut true 520 (.old 3) (.cut false 1440 (.old 4) (.cut true 530 .bad .bad))))) .bad)) .bad) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 (.cut false 1480 (.cut false 1470 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1490 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad) (.cut false 1520 (.cut true 520 (.cut false 1510 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) (.cut true 520 (.cut false 1530 (.cut true 510 .bad .bad) .bad) .bad))) .bad) .bad) .bad)) .bad) (.cut true 730 (.cut false 1820 .bad (.cut true 610 (.cut false 1910 (.cut true 550 (.cut false 1860 (.cut true 520 (.cut false 1840 (.cut false 1830 .bad (.cut true 510 .bad .bad)) (.cut false 1850 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad) (.cut false 1880 (.cut true 520 (.cut false 1870 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) (.cut true 520 (.cut false 1890 (.cut true 510 .bad .bad) (.cut false 1900 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad))) .bad) (.cut true 550 (.cut false 1950 (.cut true 520 (.cut false 1930 (.cut false 1920 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1940 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1930 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1970 (.cut true 520 (.cut false 1960 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.old 5) (.cut false 1980 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) .bad)) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t91 m) (consKnown (t92 m) (consKnown (t98 m) (consKnown (t102 m) (consKnown (t216 m) nilKnown))))))

private def b227 : Box := ⟨1721, 1791, 1411, 1481⟩
private theorem t227 (m : Model template) : ¬ m.here 6 b227 :=
  via m 2 [b0, b91, b92, b98, b102, b105, b107, b216]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) (.cut true 550 (.cut false 1410 (.old 1) (.cut false 1430 (.old 2) (.cut true 520 (.old 3) (.cut false 1440 (.old 4) (.cut true 530 .bad .bad))))) (.cut false 1410 (.old 5) (.cut true 580 (.cut false 1430 (.cut true 560 .bad .bad) .bad) .bad)))) (.cut false 1370 (.old 6) .bad)) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 (.cut false 1480 (.cut false 1470 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1490 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1480 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1520 (.cut true 520 (.cut false 1510 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.cut false 1530 (.cut true 510 .bad .bad) (.cut false 1540 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad))) .bad) (.cut true 550 (.cut false 1590 (.cut true 520 (.cut false 1570 (.cut false 1560 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1580 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad) (.cut false 1610 (.cut true 520 (.cut false 1600 (.cut true 510 .bad .bad) .bad) .bad) .bad)) .bad)) .bad)) .bad) (.cut true 730 (.cut false 1820 .bad (.cut true 610 (.cut false 1910 .bad (.cut true 550 (.cut false 1950 (.cut true 520 (.cut false 1930 (.cut false 1920 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1940 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad) (.cut false 1970 (.cut true 520 (.cut false 1960 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) (.cut true 520 (.old 7) .bad))) .bad)) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t91 m) (consKnown (t92 m) (consKnown (t98 m) (consKnown (t102 m) (consKnown (t105 m) (consKnown (t107 m) (consKnown (t216 m) nilKnown))))))))

private def b228 : Box := ⟨1791, 1871, 1411, 1481⟩
private theorem t228 (m : Model template) : ¬ m.here 6 b228 :=
  via m 2 [b0, b91, b92, b98, b102, b105, b107, b108, b216]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) (.cut true 550 (.cut false 1410 (.old 1) (.cut false 1430 (.old 2) (.cut true 520 (.old 3) (.cut false 1440 (.old 4) (.cut true 530 .bad .bad))))) (.cut false 1410 (.old 5) (.cut true 580 (.cut false 1430 (.cut true 560 .bad .bad) (.cut false 1440 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad))) .bad)))) (.cut false 1370 (.old 6) (.cut true 670 (.cut false 1410 (.old 7) .bad) .bad))) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 (.cut false 1480 (.cut false 1470 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1490 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1480 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1520 (.cut true 520 (.cut false 1510 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.cut false 1530 (.cut true 510 .bad .bad) (.cut false 1540 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1530 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) (.cut false 1500 (.cut true 580 (.cut false 1480 (.cut true 560 .bad .bad) (.cut true 560 .bad .bad)) .bad) (.cut true 580 (.cut false 1520 (.cut true 560 .bad .bad) .bad) .bad))) (.cut true 550 (.cut false 1590 (.cut true 520 (.cut false 1570 (.cut false 1560 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1580 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 1570 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut false 1610 (.cut true 520 (.cut false 1600 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut true 530 .bad .bad)) (.cut true 520 (.cut false 1620 (.cut true 510 .bad .bad) (.cut false 1630 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad))) .bad)) .bad)) .bad) (.cut true 730 (.cut false 1820 (.cut true 610 (.cut false 1730 (.cut true 550 (.cut false 1680 (.cut true 520 (.cut false 1660 (.cut false 1650 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 1670 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad) .bad) .bad) .bad) .bad) (.cut true 610 (.cut false 1910 .bad (.cut true 550 (.cut false 1950 .bad (.cut false 1970 .bad (.cut true 520 (.old 8) .bad))) .bad)) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t91 m) (consKnown (t92 m) (consKnown (t98 m) (consKnown (t102 m) (consKnown (t105 m) (consKnown (t107 m) (consKnown (t108 m) (consKnown (t216 m) nilKnown)))))))))

private def b229 : Box := ⟨1760, 1820, 2338, 2418⟩
private theorem t229 (m : Model template) : ¬ m.here 8 b229 :=
  via m 6 [b223, b224, b225, b226, b227, b228, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) .bad) (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 2) .bad) (.cut true 1481 (.old 3) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 (.cut true 1481 (.old 4) .bad) (.cut true 1481 (.old 5) .bad)) .bad) (.old 6)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t225 m) (consKnown (t226 m) (consKnown (t227 m) (consKnown (t228 m) (consKnown (t130 m) nilKnown)))))))

private def b230 : Box := ⟨1820, 1880, 2338, 2378⟩
private theorem t230 (m : Model template) : ¬ m.here 8 b230 :=
  via m 6 [b223, b224, b225]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) .bad) (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 2) .bad) .bad) .bad)) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t225 m) nilKnown)))

private def b231 : Box := ⟨1820, 1850, 2378, 2418⟩
private theorem t231 (m : Model template) : ¬ m.here 8 b231 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b232 : Box := ⟨1850, 1860, 2378, 2398⟩
private theorem t232 (m : Model template) : ¬ m.here 8 b232 :=
  via m 6 [b223, b224, b225, b226, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) .bad) (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 2) .bad) (.cut true 1481 (.old 3) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 .bad (.old 4)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t225 m) (consKnown (t226 m) (consKnown (t130 m) nilKnown)))))

private def b233 : Box := ⟨1860, 1870, 2378, 2398⟩
private theorem t233 (m : Model template) : ¬ m.here 8 b233 :=
  via m 6 [b223, b224, b225, b226, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) .bad) (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 2) .bad) (.cut true 1481 (.old 3) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 .bad (.old 4)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t225 m) (consKnown (t226 m) (consKnown (t130 m) nilKnown)))))

private def b234 : Box := ⟨1870, 1880, 2378, 2388⟩
private theorem t234 (m : Model template) : ¬ m.here 8 b234 :=
  via m 6 [b223, b224, b225, b226]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) .bad) (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 2) .bad) (.cut true 1481 (.old 3) .bad)) .bad)) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t225 m) (consKnown (t226 m) nilKnown))))

private def b235 : Box := ⟨1870, 1880, 2388, 2398⟩
private theorem t235 (m : Model template) : ¬ m.here 8 b235 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b236 : Box := ⟨1870, 1880, 2378, 2398⟩
private theorem t236 (m : Model template) : ¬ m.here 8 b236 :=
  merge m true 2388 (t234 m) (t235 m)

private def b237 : Box := ⟨1860, 1880, 2378, 2398⟩
private theorem t237 (m : Model template) : ¬ m.here 8 b237 :=
  merge m false 1870 (t233 m) (t236 m)

private def b238 : Box := ⟨1850, 1880, 2378, 2398⟩
private theorem t238 (m : Model template) : ¬ m.here 8 b238 :=
  merge m false 1860 (t232 m) (t237 m)

private def b239 : Box := ⟨1850, 1880, 2398, 2418⟩
private theorem t239 (m : Model template) : ¬ m.here 8 b239 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b240 : Box := ⟨1850, 1880, 2378, 2418⟩
private theorem t240 (m : Model template) : ¬ m.here 8 b240 :=
  merge m true 2398 (t238 m) (t239 m)

private def b241 : Box := ⟨1820, 1880, 2378, 2418⟩
private theorem t241 (m : Model template) : ¬ m.here 8 b241 :=
  merge m false 1850 (t231 m) (t240 m)

private def b242 : Box := ⟨1820, 1880, 2338, 2418⟩
private theorem t242 (m : Model template) : ¬ m.here 8 b242 :=
  merge m true 2378 (t230 m) (t241 m)

private def b243 : Box := ⟨1760, 1880, 2338, 2418⟩
private theorem t243 (m : Model template) : ¬ m.here 8 b243 :=
  merge m false 1820 (t229 m) (t242 m)

private def b244 : Box := ⟨1760, 1880, 2418, 2508⟩
private theorem t244 (m : Model template) : ¬ m.here 8 b244 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b245 : Box := ⟨1760, 1880, 2338, 2508⟩
private theorem t245 (m : Model template) : ¬ m.here 8 b245 :=
  merge m true 2418 (t243 m) (t244 m)

private def b246 : Box := ⟨1650, 1880, 2338, 2508⟩
private theorem t246 (m : Model template) : ¬ m.here 8 b246 :=
  merge m false 1760 (t206 m) (t245 m)

private def b247 : Box := ⟨1650, 1880, 2508, 2678⟩
private theorem t247 (m : Model template) : ¬ m.here 8 b247 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b248 : Box := ⟨1650, 1880, 2338, 2678⟩
private theorem t248 (m : Model template) : ¬ m.here 8 b248 :=
  merge m true 2508 (t246 m) (t247 m)

private def b249 : Box := ⟨2260, 2280, 2308, 2338⟩
private theorem t249 (m : Model template) : ¬ m.here 8 b249 :=
  via m 9 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b250 : Box := ⟨2280, 2338, 2248, 2338⟩
private theorem t250 (m : Model template) : ¬ m.here 8 b250 :=
  via m 9 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b251 : Box := ⟨2050, 2080, 2478, 2508⟩
private theorem t251 (m : Model template) : ¬ m.here 8 b251 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b252 : Box := ⟨2080, 2110, 2458, 2508⟩
private theorem t252 (m : Model template) : ¬ m.here 8 b252 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b253 : Box := ⟨1880, 1990, 2508, 2678⟩
private theorem t253 (m : Model template) : ¬ m.here 8 b253 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b254 : Box := ⟨1990, 2050, 2508, 2588⟩
private theorem t254 (m : Model template) : ¬ m.here 8 b254 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b255 : Box := ⟨2050, 2110, 2508, 2588⟩
private theorem t255 (m : Model template) : ¬ m.here 8 b255 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b256 : Box := ⟨1990, 2110, 2508, 2588⟩
private theorem t256 (m : Model template) : ¬ m.here 8 b256 :=
  merge m false 2050 (t254 m) (t255 m)

private def b257 : Box := ⟨1990, 2110, 2588, 2678⟩
private theorem t257 (m : Model template) : ¬ m.here 8 b257 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b258 : Box := ⟨1990, 2110, 2508, 2678⟩
private theorem t258 (m : Model template) : ¬ m.here 8 b258 :=
  merge m true 2588 (t256 m) (t257 m)

private def b259 : Box := ⟨1880, 2110, 2508, 2678⟩
private theorem t259 (m : Model template) : ¬ m.here 8 b259 :=
  merge m false 1990 (t253 m) (t258 m)

private def b260 : Box := ⟨2190, 2220, 2378, 2418⟩
private theorem t260 (m : Model template) : ¬ m.here 8 b260 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b261 : Box := ⟨2130, 2160, 2418, 2458⟩
private theorem t261 (m : Model template) : ¬ m.here 8 b261 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b262 : Box := ⟨2110, 2160, 2458, 2508⟩
private theorem t262 (m : Model template) : ¬ m.here 8 b262 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b263 : Box := ⟨2160, 2220, 2418, 2508⟩
private theorem t263 (m : Model template) : ¬ m.here 8 b263 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b264 : Box := ⟨2220, 2250, 2358, 2378⟩
private theorem t264 (m : Model template) : ¬ m.here 8 b264 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b265 : Box := ⟨2250, 2260, 2348, 2358⟩
private theorem t265 (m : Model template) : ¬ m.here 8 b265 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b266 : Box := ⟨2260, 2280, 2338, 2358⟩
private theorem t266 (m : Model template) : ¬ m.here 8 b266 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b267 : Box := ⟨2250, 2280, 2358, 2378⟩
private theorem t267 (m : Model template) : ¬ m.here 8 b267 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b268 : Box := ⟨2220, 2280, 2378, 2418⟩
private theorem t268 (m : Model template) : ¬ m.here 8 b268 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b269 : Box := ⟨2280, 2338, 2338, 2418⟩
private theorem t269 (m : Model template) : ¬ m.here 8 b269 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b270 : Box := ⟨2220, 2338, 2418, 2508⟩
private theorem t270 (m : Model template) : ¬ m.here 8 b270 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b271 : Box := ⟨2110, 2338, 2508, 2678⟩
private theorem t271 (m : Model template) : ¬ m.here 8 b271 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b272 : Box := ⟨1561, 1641, 1641, 1721⟩
private theorem t272 (m : Model template) : ¬ m.here 6 b272 :=
  via m 8 [b195, b248, b249, b250, b251, b252, b259, b260, b261, b262, b263, b264, b265, b266, b267, b268, b269, b270, b271]
    (.cut false 1880 (.cut true 2338 .bad (.cut false 1650 (.cut true 2508 .bad (.old 0)) (.old 1))) (.cut true 2338 (.cut false 2110 .bad (.cut true 2168 .bad (.cut false 2220 .bad (.cut true 2248 .bad (.cut false 2280 (.cut true 2288 .bad (.cut false 2250 .bad (.cut true 2308 .bad (.cut false 2260 .bad (.old 2))))) (.old 3)))))) (.cut false 2110 (.cut true 2508 (.cut false 1990 .bad (.cut true 2418 .bad (.cut false 2050 .bad (.cut true 2458 .bad (.cut false 2080 (.cut true 2478 .bad (.old 4)) (.old 5)))))) (.old 6)) (.cut true 2508 (.cut false 2220 (.cut true 2418 (.cut false 2160 .bad (.cut true 2378 .bad (.cut false 2190 .bad (.old 7)))) (.cut false 2160 (.cut true 2458 (.cut false 2130 .bad (.old 8)) (.old 9)) (.old 10))) (.cut true 2418 (.cut false 2280 (.cut true 2378 (.cut false 2250 (.cut true 2358 .bad (.old 11)) (.cut true 2358 (.cut false 2260 (.cut true 2348 .bad (.old 12)) (.old 13)) (.old 14))) (.old 15)) (.old 16)) (.old 17))) (.old 18)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t195 m) (consKnown (t248 m) (consKnown (t249 m) (consKnown (t250 m) (consKnown (t251 m) (consKnown (t252 m) (consKnown (t259 m) (consKnown (t260 m) (consKnown (t261 m) (consKnown (t262 m) (consKnown (t263 m) (consKnown (t264 m) (consKnown (t265 m) (consKnown (t266 m) (consKnown (t267 m) (consKnown (t268 m) (consKnown (t269 m) (consKnown (t270 m) (consKnown (t271 m) nilKnown)))))))))))))))))))

private def b273 : Box := ⟨1641, 1721, 1641, 1721⟩
private theorem t273 (m : Model template) : ¬ m.here 6 b273 :=
  via m 8 [b195, b248, b259, b262, b263, b268, b269, b270, b271]
    (.cut false 1880 (.cut true 2338 .bad (.cut false 1650 (.cut true 2508 .bad (.old 0)) (.old 1))) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 .bad (.old 2)) (.cut true 2508 (.cut false 2220 (.cut true 2418 .bad (.cut false 2160 (.cut true 2458 .bad (.old 3)) (.old 4))) (.cut true 2418 (.cut false 2280 (.cut true 2378 .bad (.old 5)) (.old 6)) (.old 7))) (.old 8)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t195 m) (consKnown (t248 m) (consKnown (t259 m) (consKnown (t262 m) (consKnown (t263 m) (consKnown (t268 m) (consKnown (t269 m) (consKnown (t270 m) (consKnown (t271 m) nilKnown)))))))))

private def b274 : Box := ⟨2220, 2338, 2168, 2248⟩
private theorem t274 (m : Model template) : ¬ m.here 8 b274 :=
  via m 9 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b275 : Box := ⟨1481, 1561, 1721, 1871⟩
private theorem t275 (m : Model template) : ¬ m.here 6 b275 :=
  via m 8 [b248, b274, b249, b250, b252, b259, b260, b261, b262, b263, b264, b265, b266, b267, b268, b269, b270, b271]
    (.cut false 1880 (.cut true 2338 .bad (.cut false 1650 .bad (.old 0))) (.cut true 2338 (.cut false 2110 .bad (.cut true 2168 .bad (.cut false 2220 .bad (.cut true 2248 (.old 1) (.cut false 2280 (.cut true 2288 .bad (.cut false 2250 .bad (.cut true 2308 .bad (.cut false 2260 .bad (.old 2))))) (.old 3)))))) (.cut false 2110 (.cut true 2508 (.cut false 1990 .bad (.cut true 2418 .bad (.cut false 2050 .bad (.cut true 2458 .bad (.cut false 2080 .bad (.old 4)))))) (.old 5)) (.cut true 2508 (.cut false 2220 (.cut true 2418 (.cut false 2160 .bad (.cut true 2378 .bad (.cut false 2190 .bad (.old 6)))) (.cut false 2160 (.cut true 2458 (.cut false 2130 .bad (.old 7)) (.old 8)) (.old 9))) (.cut true 2418 (.cut false 2280 (.cut true 2378 (.cut false 2250 (.cut true 2358 .bad (.old 10)) (.cut true 2358 (.cut false 2260 (.cut true 2348 .bad (.old 11)) (.old 12)) (.old 13))) (.old 14)) (.old 15)) (.old 16))) (.old 17)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t248 m) (consKnown (t274 m) (consKnown (t249 m) (consKnown (t250 m) (consKnown (t252 m) (consKnown (t259 m) (consKnown (t260 m) (consKnown (t261 m) (consKnown (t262 m) (consKnown (t263 m) (consKnown (t264 m) (consKnown (t265 m) (consKnown (t266 m) (consKnown (t267 m) (consKnown (t268 m) (consKnown (t269 m) (consKnown (t270 m) (consKnown (t271 m) nilKnown))))))))))))))))))

private def b276 : Box := ⟨1411, 1561, 1721, 1871⟩
private theorem t276 (m : Model template) : ¬ m.here 6 b276 :=
  merge m false 1481 (t162 m) (t275 m)

private def b277 : Box := ⟨1411, 1561, 1721, 2031⟩
private theorem t277 (m : Model template) : ¬ m.here 6 b277 :=
  merge m true 1871 (t276 m) (t88 m)

private def b278 : Box := ⟨1561, 1721, 1721, 2031⟩
private theorem t278 (m : Model template) : ¬ m.here 6 b278 :=
  via m 8 [b195, b248, b259, b263, b268, b269, b270, b271]
    (.cut false 1880 (.cut true 2338 .bad (.cut false 1650 (.cut true 2508 .bad (.old 0)) (.old 1))) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 .bad (.old 2)) (.cut true 2508 (.cut false 2220 (.cut true 2418 .bad (.cut false 2160 .bad (.old 3))) (.cut true 2418 (.cut false 2280 (.cut true 2378 .bad (.old 4)) (.old 5)) (.old 6))) (.old 7)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t195 m) (consKnown (t248 m) (consKnown (t259 m) (consKnown (t263 m) (consKnown (t268 m) (consKnown (t269 m) (consKnown (t270 m) (consKnown (t271 m) nilKnown))))))))

private def b279 : Box := ⟨1411, 1721, 1721, 2031⟩
private theorem t279 (m : Model template) : ¬ m.here 6 b279 :=
  merge m false 1561 (t277 m) (t278 m)

private def b280 : Box := ⟨1430, 1480, 2458, 2508⟩
private theorem t280 (m : Model template) : ¬ m.here 8 b280 :=
  via m 7 [b205]
    (.cut false 1721 .bad (.cut true 2955 .bad (.cut false 1871 .bad (.cut true 3105 .bad (.cut false 1951 .bad (.cut true 3185 .bad (.cut false 1991 .bad (.old 0))))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t205 m) nilKnown)

private def b281 : Box := ⟨1480, 1540, 2418, 2508⟩
private theorem t281 (m : Model template) : ¬ m.here 8 b281 :=
  via m 7 [b205]
    (.cut false 1721 .bad (.cut true 2955 .bad (.cut false 1871 .bad (.cut true 3105 .bad (.cut false 1951 .bad (.cut true 3185 .bad (.cut false 1991 .bad (.old 0))))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t205 m) nilKnown)

private def b282 : Box := ⟨1540, 1650, 2338, 2418⟩
private theorem t282 (m : Model template) : ¬ m.here 8 b282 :=
  via m 6 [b223, b224, b225, b226, b227, b228, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) .bad) (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 2) .bad) (.cut true 1481 (.old 3) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 (.cut true 1481 (.old 4) .bad) (.cut true 1481 (.old 5) .bad)) .bad) (.old 6)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t225 m) (consKnown (t226 m) (consKnown (t227 m) (consKnown (t228 m) (consKnown (t130 m) nilKnown)))))))

private def b283 : Box := ⟨1540, 1650, 2418, 2508⟩
private theorem t283 (m : Model template) : ¬ m.here 8 b283 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b284 : Box := ⟨1540, 1650, 2338, 2508⟩
private theorem t284 (m : Model template) : ¬ m.here 8 b284 :=
  merge m true 2418 (t282 m) (t283 m)

private def b285 : Box := ⟨2030, 2050, 2488, 2508⟩
private theorem t285 (m : Model template) : ¬ m.here 8 b285 :=
  via m 10 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b286 : Box := ⟨1721, 1871, 1561, 1721⟩
private theorem t286 (m : Model template) : ¬ m.here 6 b286 :=
  via m 8 [b280, b281, b284, b195, b248, b285, b251, b252, b259, b262, b263, b268, b269, b270, b271]
    (.cut false 1880 (.cut true 2338 .bad (.cut false 1650 (.cut true 2508 (.cut false 1540 (.cut true 2418 .bad (.cut false 1480 (.cut true 2458 .bad (.old 0)) (.old 1))) (.old 2)) (.old 3)) (.old 4))) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 (.cut false 1990 .bad (.cut true 2418 .bad (.cut false 2050 (.cut true 2458 .bad (.cut false 2020 .bad (.cut true 2478 .bad (.cut false 2030 .bad (.cut true 2488 .bad (.old 5)))))) (.cut true 2458 .bad (.cut false 2080 (.cut true 2478 .bad (.old 6)) (.old 7)))))) (.old 8)) (.cut true 2508 (.cut false 2220 (.cut true 2418 .bad (.cut false 2160 (.cut true 2458 .bad (.old 9)) (.old 10))) (.cut true 2418 (.cut false 2280 (.cut true 2378 .bad (.old 11)) (.old 12)) (.old 13))) (.old 14)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t280 m) (consKnown (t281 m) (consKnown (t284 m) (consKnown (t195 m) (consKnown (t248 m) (consKnown (t285 m) (consKnown (t251 m) (consKnown (t252 m) (consKnown (t259 m) (consKnown (t262 m) (consKnown (t263 m) (consKnown (t268 m) (consKnown (t269 m) (consKnown (t270 m) (consKnown (t271 m) nilKnown)))))))))))))))

private def b287 : Box := ⟨1721, 2031, 1721, 2031⟩
private theorem t287 (m : Model template) : ¬ m.here 6 b287 :=
  via m 8 [b195, b248, b259, b270, b271]
    (.cut false 1880 (.cut true 2338 .bad (.cut false 1650 (.cut true 2508 .bad (.old 0)) (.old 1))) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 .bad (.old 2)) (.cut true 2508 (.cut false 2220 .bad (.cut true 2418 .bad (.old 3))) (.old 4)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t195 m) (consKnown (t248 m) (consKnown (t259 m) (consKnown (t270 m) (consKnown (t271 m) nilKnown)))))

private def b288 : Box := ⟨1460, 1550, 730, 840⟩
private theorem t288 (m : Model template) : ¬ m.here 2 b288 :=
  via m 6 [b194, b272, b273, b279, b286, b130, b287]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 .bad (.cut true 1641 .bad (.cut false 1481 (.old 0) .bad))) (.cut true 1561 .bad (.cut false 1641 (.cut true 1641 .bad (.old 1)) (.cut true 1641 .bad (.old 2))))) (.old 3)) (.cut true 1721 (.cut false 1871 (.cut true 1561 .bad (.old 4)) (.old 5)) (.old 6)))
    (by decide) (by decide) (by decide +kernel) (consKnown (t194 m) (consKnown (t272 m) (consKnown (t273 m) (consKnown (t279 m) (consKnown (t286 m) (consKnown (t130 m) (consKnown (t287 m) nilKnown)))))))

private def b289 : Box := ⟨1460, 1640, 840, 960⟩
private theorem t289 (m : Model template) : ¬ m.here 2 b289 :=
  via m 6 [b279, b130, b287]
    (.cut false 1721 (.cut true 1721 .bad (.old 0)) (.cut true 1721 (.cut false 1871 .bad (.old 1)) (.old 2)))
    (by decide) (by decide) (by decide +kernel) (consKnown (t279 m) (consKnown (t130 m) (consKnown (t287 m) nilKnown)))

private def b290 : Box := ⟨2415, 2455, 520, 550⟩
private theorem t290 (m : Model template) : ¬ m.here 4 b290 :=
  via m 2 [b40, b187, b188, b189, b190, b41, b288, b289, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 .bad (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 (.cut false 1480 (.old 1) .bad) (.cut false 1480 (.old 2) .bad)) .bad) (.cut false 1500 (.cut true 700 (.cut false 1480 (.old 3) .bad) (.cut false 1480 (.old 4) .bad)) .bad)) .bad))) (.cut false 1460 (.old 5) (.cut true 840 (.cut false 1550 (.old 6) .bad) (.old 7)))) .bad) (.old 8))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t187 m) (consKnown (t188 m) (consKnown (t189 m) (consKnown (t190 m) (consKnown (t41 m) (consKnown (t288 m) (consKnown (t289 m) (consKnown (t157 m) nilKnown)))))))))

private def b291 : Box := ⟨2415, 2455, 500, 550⟩
private theorem t291 (m : Model template) : ¬ m.here 4 b291 :=
  merge m true 520 (t193 m) (t290 m)

private def b292 : Box := ⟨1460, 1480, 500, 520⟩
private theorem t292 (m : Model template) : ¬ m.here 2 b292 :=
  via m 0 [b185, b6, b14, b19]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 .bad (.cut true 790 (.cut false 590 (.cut true 740 (.cut false 540 (.cut true 710 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 720 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 760 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 770 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 840 (.cut false 540 (.cut true 810 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 820 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 860 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 870 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad))) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 (.cut true 910 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 920 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 960 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 970 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.old 0) .bad)) .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.old 1) .bad) (.old 2)) .bad) (.old 3)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t185 m) (consKnown (t6 m) (consKnown (t14 m) (consKnown (t19 m) nilKnown))))

private def b293 : Box := ⟨2415, 2455, 550, 610⟩
private theorem t293 (m : Model template) : ¬ m.here 4 b293 :=
  via m 2 [b40, b292, b188, b189, b190, b41, b288, b289, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 (.cut false 1480 (.old 1) .bad) .bad) .bad) .bad) .bad) (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 .bad (.cut false 1480 (.old 2) .bad)) .bad) (.cut false 1500 (.cut true 700 (.cut false 1480 (.old 3) .bad) (.cut false 1480 (.old 4) .bad)) .bad)) .bad))) (.cut false 1460 (.old 5) (.cut true 840 (.cut false 1550 (.old 6) .bad) (.old 7)))) .bad) (.old 8))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t292 m) (consKnown (t188 m) (consKnown (t189 m) (consKnown (t190 m) (consKnown (t41 m) (consKnown (t288 m) (consKnown (t289 m) (consKnown (t157 m) nilKnown)))))))))

private def b294 : Box := ⟨1460, 1480, 520, 550⟩
private theorem t294 (m : Model template) : ¬ m.here 2 b294 :=
  via m 0 [b185, b6, b11, b14, b19]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 .bad (.cut true 790 (.cut false 590 (.cut true 740 (.cut false 540 (.cut true 710 .bad (.cut false 520 (.cut true 720 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 760 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 770 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 840 (.cut false 540 (.cut true 810 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 820 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 860 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 870 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad))) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 (.cut true 910 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 920 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 960 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 970 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1020 .bad (.cut false 530 .bad .bad)))) .bad) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) (.cut false 530 .bad .bad)) (.cut false 520 (.old 0) (.cut true 1070 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad)))) .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.old 1) (.cut false 560 (.old 2) .bad)) (.old 3)) .bad) (.old 4)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t185 m) (consKnown (t6 m) (consKnown (t11 m) (consKnown (t14 m) (consKnown (t19 m) nilKnown)))))

private def b295 : Box := ⟨1460, 1480, 550, 580⟩
private theorem t295 (m : Model template) : ¬ m.here 2 b295 :=
  via m 0 [b185, b6, b11, b27, b14, b34, b19]
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 .bad (.cut true 790 (.cut false 590 (.cut true 740 .bad (.cut false 540 (.cut true 760 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 770 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad) (.cut false 590 (.cut true 840 (.cut false 540 (.cut true 810 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 820 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad) (.cut false 540 (.cut true 860 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 870 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) .bad)) .bad))) .bad) (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 (.cut false 540 (.cut true 910 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 920 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 960 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 970 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad))) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 (.cut true 1010 (.cut false 520 (.cut false 510 .bad .bad) .bad) (.cut false 520 (.cut true 1020 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1060 (.cut false 520 (.cut false 510 .bad .bad) (.cut false 530 .bad .bad)) (.cut false 520 (.old 0) (.cut true 1070 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad)))) (.cut false 560 (.cut true 1060 .bad (.cut true 1070 .bad (.cut false 550 .bad .bad))) (.cut true 1060 .bad (.cut false 570 .bad .bad))))) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 (.old 1) (.cut false 560 (.old 2) (.cut true 1110 (.cut false 570 .bad .bad) (.old 3)))) (.old 4)) (.cut false 640 (.cut true 1140 .bad (.old 5)) .bad)) (.old 6)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t185 m) (consKnown (t6 m) (consKnown (t11 m) (consKnown (t27 m) (consKnown (t14 m) (consKnown (t34 m) (consKnown (t19 m) nilKnown)))))))

private def b296 : Box := ⟨2455, 2465, 560, 580⟩
private theorem t296 (m : Model template) : ¬ m.here 4 b296 :=
  via m 2 [b40, b292, b294, b295, b186, b187, b188, b189, b190, b41, b288, b289, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 (.cut false 1480 (.old 1) .bad) (.cut false 1480 (.old 2) .bad)) .bad) (.cut false 1500 (.cut true 580 (.cut false 1480 (.old 3) .bad) (.cut false 1480 (.old 4) .bad)) .bad)) .bad) (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 (.cut false 1480 (.old 5) .bad) (.cut false 1480 (.old 6) .bad)) .bad) (.cut false 1500 (.cut true 700 (.cut false 1480 (.old 7) .bad) (.cut false 1480 (.old 8) .bad)) .bad)) .bad))) (.cut false 1460 (.old 9) (.cut true 840 (.cut false 1550 (.old 10) .bad) (.old 11)))) .bad) (.old 12))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t292 m) (consKnown (t294 m) (consKnown (t295 m) (consKnown (t186 m) (consKnown (t187 m) (consKnown (t188 m) (consKnown (t189 m) (consKnown (t190 m) (consKnown (t41 m) (consKnown (t288 m) (consKnown (t289 m) (consKnown (t157 m) nilKnown)))))))))))))

private def b297 : Box := ⟨2455, 2465, 580, 590⟩
private theorem t297 (m : Model template) : ¬ m.here 4 b297 :=
  via m 2 [b40, b292, b294, b295, b186, b187, b188, b189, b190, b41, b288, b289, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 (.cut false 1480 (.old 1) .bad) (.cut false 1480 (.old 2) .bad)) .bad) (.cut false 1500 (.cut true 580 (.cut false 1480 (.old 3) .bad) (.cut false 1480 (.old 4) .bad)) .bad)) .bad) (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 (.cut false 1480 (.old 5) .bad) (.cut false 1480 (.old 6) .bad)) .bad) (.cut false 1500 (.cut true 700 (.cut false 1480 (.old 7) .bad) (.cut false 1480 (.old 8) .bad)) .bad)) .bad))) (.cut false 1460 (.old 9) (.cut true 840 (.cut false 1550 (.old 10) .bad) (.old 11)))) .bad) (.old 12))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t292 m) (consKnown (t294 m) (consKnown (t295 m) (consKnown (t186 m) (consKnown (t187 m) (consKnown (t188 m) (consKnown (t189 m) (consKnown (t190 m) (consKnown (t41 m) (consKnown (t288 m) (consKnown (t289 m) (consKnown (t157 m) nilKnown)))))))))))))

private def b298 : Box := ⟨2455, 2465, 590, 610⟩
private theorem t298 (m : Model template) : ¬ m.here 4 b298 :=
  via m 2 [b40, b292, b294, b295, b186, b187, b188, b189, b190, b41, b288, b289, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 (.cut false 1480 (.old 1) .bad) (.cut false 1480 (.old 2) .bad)) .bad) (.cut false 1500 (.cut true 580 (.cut false 1480 (.old 3) .bad) (.cut false 1480 (.old 4) .bad)) .bad)) .bad) (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 (.cut false 1480 (.old 5) .bad) (.cut false 1480 (.old 6) .bad)) .bad) (.cut false 1500 (.cut true 700 (.cut false 1480 (.old 7) .bad) (.cut false 1480 (.old 8) .bad)) .bad)) .bad))) (.cut false 1460 (.old 9) (.cut true 840 (.cut false 1550 (.old 10) .bad) (.old 11)))) .bad) (.old 12))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t292 m) (consKnown (t294 m) (consKnown (t295 m) (consKnown (t186 m) (consKnown (t187 m) (consKnown (t188 m) (consKnown (t189 m) (consKnown (t190 m) (consKnown (t41 m) (consKnown (t288 m) (consKnown (t289 m) (consKnown (t157 m) nilKnown)))))))))))))

private def b299 : Box := ⟨2335, 2415, 610, 730⟩
private theorem t299 (m : Model template) : ¬ m.here 4 b299 :=
  via m 2 [b40, b41, b179, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) .bad) (.cut false 1460 (.old 1) (.cut true 840 .bad (.cut false 1550 (.cut true 900 .bad (.old 2)) .bad)))) .bad) (.old 3))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t41 m) (consKnown (t179 m) (consKnown (t157 m) nilKnown))))

private def b300 : Box := ⟨2415, 2455, 610, 670⟩
private theorem t300 (m : Model template) : ¬ m.here 4 b300 :=
  via m 2 [b40, b292, b294, b295, b190, b41, b288, b289, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 (.cut false 1480 (.old 1) .bad) (.cut false 1480 (.old 2) .bad)) .bad) (.cut false 1500 (.cut true 580 (.cut false 1480 (.old 3) .bad) .bad) .bad)) .bad) (.cut false 1550 (.cut true 670 .bad (.cut false 1500 (.cut true 700 .bad (.cut false 1480 (.old 4) .bad)) .bad)) .bad))) (.cut false 1460 (.old 5) (.cut true 840 (.cut false 1550 (.old 6) .bad) (.old 7)))) .bad) (.old 8))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t292 m) (consKnown (t294 m) (consKnown (t295 m) (consKnown (t190 m) (consKnown (t41 m) (consKnown (t288 m) (consKnown (t289 m) (consKnown (t157 m) nilKnown)))))))))

private def b301 : Box := ⟨2415, 2455, 670, 730⟩
private theorem t301 (m : Model template) : ¬ m.here 4 b301 :=
  via m 2 [b40, b292, b294, b295, b186, b187, b41, b192, b159, b160, b161, b178, b179, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 (.cut false 1480 (.old 1) .bad) (.cut false 1480 (.old 2) .bad)) .bad) (.cut false 1500 (.cut true 580 (.cut false 1480 (.old 3) .bad) (.cut false 1480 (.old 4) .bad)) .bad)) .bad) (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 (.cut false 1480 (.old 5) .bad) .bad) .bad) .bad) .bad))) (.cut false 1460 (.old 6) (.cut true 840 (.cut false 1550 (.cut true 780 (.cut false 1500 (.cut true 750 .bad (.cut false 1480 (.old 7) .bad)) .bad) (.cut false 1500 (.cut true 810 (.cut false 1480 (.old 8) .bad) (.cut false 1480 (.old 9) .bad)) .bad)) .bad) (.cut false 1550 (.cut true 900 (.cut false 1500 (.cut true 870 (.cut false 1480 (.old 10) .bad) (.old 11)) .bad) (.old 12)) .bad)))) .bad) (.old 13))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t292 m) (consKnown (t294 m) (consKnown (t295 m) (consKnown (t186 m) (consKnown (t187 m) (consKnown (t41 m) (consKnown (t192 m) (consKnown (t159 m) (consKnown (t160 m) (consKnown (t161 m) (consKnown (t178 m) (consKnown (t179 m) (consKnown (t157 m) nilKnown))))))))))))))

private def b302 : Box := ⟨2335, 2415, 730, 840⟩
private theorem t302 (m : Model template) : ¬ m.here 4 b302 :=
  via m 2 [b40, b294, b41, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 .bad (.cut false 1480 (.old 1) .bad)) .bad) .bad) .bad) .bad)) (.cut false 1460 (.old 2) .bad)) .bad) (.old 3))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t294 m) (consKnown (t41 m) (consKnown (t157 m) nilKnown))))

private def b303 : Box := ⟨2415, 2435, 730, 750⟩
private theorem t303 (m : Model template) : ¬ m.here 4 b303 :=
  via m 2 [b40, b294, b41, b179, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 .bad (.cut false 1480 (.old 1) .bad)) .bad) .bad) .bad) .bad)) (.cut false 1460 (.old 2) (.cut true 840 .bad (.cut false 1550 (.cut true 900 .bad (.old 3)) .bad)))) .bad) (.old 4))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t294 m) (consKnown (t41 m) (consKnown (t179 m) (consKnown (t157 m) nilKnown)))))

private def b304 : Box := ⟨2415, 2435, 750, 780⟩
private theorem t304 (m : Model template) : ¬ m.here 4 b304 :=
  via m 2 [b40, b294, b295, b41, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 .bad (.cut false 1480 (.old 1) .bad)) .bad) (.cut false 1500 (.cut true 580 (.cut false 1480 (.old 2) .bad) .bad) .bad)) .bad) .bad)) (.cut false 1460 (.old 3) .bad)) .bad) (.old 4))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t294 m) (consKnown (t295 m) (consKnown (t41 m) (consKnown (t157 m) nilKnown)))))

private def b305 : Box := ⟨2415, 2435, 780, 810⟩
private theorem t305 (m : Model template) : ¬ m.here 4 b305 :=
  via m 2 [b40, b294, b295, b186, b41, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 .bad (.cut false 1480 (.old 1) .bad)) .bad) (.cut false 1500 (.cut true 580 (.cut false 1480 (.old 2) .bad) (.cut false 1480 (.old 3) .bad)) .bad)) .bad) .bad)) (.cut false 1460 (.old 4) .bad)) .bad) (.old 5))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t294 m) (consKnown (t295 m) (consKnown (t186 m) (consKnown (t41 m) (consKnown (t157 m) nilKnown))))))

private def b306 : Box := ⟨1998, 2338, 1430, 1880⟩
private theorem t306 (m : Model template) : ¬ m.here 9 b306 :=
  via m 6 [b223, b162, b88]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) .bad) .bad) .bad) (.cut false 1561 (.cut true 1871 (.cut false 1481 (.old 1) .bad) (.old 2)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t162 m) (consKnown (t88 m) nilKnown)))

private def b307 : Box := ⟨1430, 1880, 1998, 2338⟩
private theorem t307 (m : Model template) : ¬ m.here 8 b307 :=
  via m 6 [b223, b224, b228, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) .bad) .bad) .bad) (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 .bad (.cut true 1481 (.old 2) .bad)) .bad) (.old 3)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t228 m) (consKnown (t130 m) nilKnown))))

private def b308 : Box := ⟨1430, 1480, 2338, 2378⟩
private theorem t308 (m : Model template) : ¬ m.here 8 b308 :=
  via m 6 [b226, b227, b228, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 .bad (.cut true 1561 (.cut false 1641 .bad (.cut true 1481 (.old 0) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 (.cut true 1481 (.old 1) .bad) (.cut true 1481 (.old 2) .bad)) .bad) (.old 3)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t226 m) (consKnown (t227 m) (consKnown (t228 m) (consKnown (t130 m) nilKnown))))

private def b309 : Box := ⟨2658, 2678, 2020, 2050⟩
private theorem t309 (m : Model template) : ¬ m.here 9 b309 :=
  m.polygon 9 b309 1 (by decide +kernel)

private def b310 : Box := ⟨2398, 2418, 2280, 2310⟩
private theorem t310 (m : Model template) : ¬ m.here 9 b310 :=
  m.polygon 9 b310 2 (by decide +kernel)

private def b311 : Box := ⟨2438, 2458, 2250, 2280⟩
private theorem t311 (m : Model template) : ¬ m.here 9 b311 :=
  m.polygon 9 b311 2 (by decide +kernel)

private def b312 : Box := ⟨2548, 2588, 2130, 2160⟩
private theorem t312 (m : Model template) : ¬ m.here 9 b312 :=
  m.polygon 9 b312 2 (by decide +kernel)

private def b313 : Box := ⟨1851, 1871, 1481, 1521⟩
private theorem t313 (m : Model template) : ¬ m.here 6 b313 :=
  via m 9 [b309, b110, b123, b310, b111, b311, b112, b113, b312, b114, b115, b116, b117]
    (.cut true 1880 .bad (.cut false 2338 .bad (.cut true 2110 (.cut false 2508 .bad (.cut true 1990 .bad (.cut false 2588 .bad (.cut true 2050 (.cut false 2628 .bad (.cut true 2020 .bad (.cut false 2648 .bad (.cut false 2658 .bad (.old 0))))) (.cut false 2628 .bad (.old 1)))))) (.cut false 2508 (.cut true 2220 .bad (.cut false 2418 (.cut true 2280 .bad (.cut false 2378 (.cut true 2310 .bad (.cut false 2358 .bad (.cut true 2320 .bad (.old 2)))) (.cut true 2310 (.cut false 2398 .bad (.old 3)) (.old 4)))) (.cut true 2280 (.cut false 2458 (.cut true 2250 .bad (.cut false 2438 .bad (.old 5))) (.old 6)) (.old 7)))) (.cut true 2220 (.cut false 2588 (.cut true 2160 (.cut false 2548 .bad (.cut true 2130 .bad (.old 8))) (.cut false 2548 (.cut true 2190 .bad (.old 9)) (.old 10))) (.old 11)) (.old 12))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t309 m) (consKnown (t110 m) (consKnown (t123 m) (consKnown (t310 m) (consKnown (t111 m) (consKnown (t311 m) (consKnown (t112 m) (consKnown (t113 m) (consKnown (t312 m) (consKnown (t114 m) (consKnown (t115 m) (consKnown (t116 m) (consKnown (t117 m) nilKnown)))))))))))))

private def b314 : Box := ⟨1430, 1440, 2378, 2388⟩
private theorem t314 (m : Model template) : ¬ m.here 8 b314 :=
  via m 6 [b226, b227, b228, b313, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 .bad (.cut true 1561 (.cut false 1641 .bad (.cut true 1481 (.old 0) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 (.cut true 1481 (.old 1) .bad) (.cut true 1481 (.old 2) (.cut false 1831 .bad (.cut true 1521 (.cut false 1851 .bad (.old 3)) .bad)))) .bad) (.old 4)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t226 m) (consKnown (t227 m) (consKnown (t228 m) (consKnown (t313 m) (consKnown (t130 m) nilKnown)))))

private def b315 : Box := ⟨1998, 2338, 2338, 2788⟩
private theorem t315 (m : Model template) : ¬ m.here 10 b315 :=
  via m 8 [b307, b308]
    (.cut false 1880 (.cut true 2338 (.old 0) (.cut false 1650 (.cut true 2508 (.cut false 1540 (.cut true 2418 (.cut false 1480 (.cut true 2378 (.old 1) .bad) .bad) .bad) .bad) .bad) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t307 m) (consKnown (t308 m) nilKnown))

private def b316 : Box := ⟨2338, 2418, 2338, 2448⟩
private theorem t316 (m : Model template) : ¬ m.here 10 b316 :=
  via m 8 [b307, b280, b195]
    (.cut false 1880 (.cut true 2338 (.old 0) (.cut false 1650 (.cut true 2508 (.cut false 1540 (.cut true 2418 .bad (.cut false 1480 (.cut true 2458 .bad (.old 1)) .bad)) .bad) (.old 2)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t307 m) (consKnown (t280 m) (consKnown (t195 m) nilKnown)))

private def b317 : Box := ⟨2418, 2438, 2388, 2398⟩
private theorem t317 (m : Model template) : ¬ m.here 10 b317 :=
  m.polygon 10 b317 2 (by decide +kernel)

private def b318 : Box := ⟨2418, 2428, 2398, 2418⟩
private theorem t318 (m : Model template) : ¬ m.here 10 b318 :=
  via m 8 [b307, b308, b280, b195]
    (.cut false 1880 (.cut true 2338 (.old 0) (.cut false 1650 (.cut true 2508 (.cut false 1540 (.cut true 2418 (.cut false 1480 (.cut true 2378 (.old 1) .bad) .bad) (.cut false 1480 (.cut true 2458 .bad (.old 2)) .bad)) .bad) (.old 3)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t307 m) (consKnown (t308 m) (consKnown (t280 m) (consKnown (t195 m) nilKnown))))

private def b319 : Box := ⟨2428, 2438, 2398, 2418⟩
private theorem t319 (m : Model template) : ¬ m.here 10 b319 :=
  m.polygon 10 b319 2 (by decide +kernel)

private def b320 : Box := ⟨2418, 2438, 2398, 2418⟩
private theorem t320 (m : Model template) : ¬ m.here 10 b320 :=
  merge m false 2428 (t318 m) (t319 m)

private def b321 : Box := ⟨2418, 2438, 2388, 2418⟩
private theorem t321 (m : Model template) : ¬ m.here 10 b321 :=
  merge m true 2398 (t317 m) (t320 m)

private def b322 : Box := ⟨2438, 2458, 2388, 2418⟩
private theorem t322 (m : Model template) : ¬ m.here 10 b322 :=
  m.polygon 10 b322 2 (by decide +kernel)

private def b323 : Box := ⟨2418, 2458, 2388, 2418⟩
private theorem t323 (m : Model template) : ¬ m.here 10 b323 :=
  merge m false 2438 (t321 m) (t322 m)

private def b324 : Box := ⟨1290, 1370, 1070, 1190⟩
private theorem t324 (m : Model template) : ¬ m.here 2 b324 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 .bad .bad) .bad) (.cut true 590 .bad .bad)) (.cut true 790 (.cut false 590 .bad .bad) .bad)) .bad) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b325 : Box := ⟨1290, 1370, 1190, 1300⟩
private theorem t325 (m : Model template) : ¬ m.here 2 b325 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) .bad) (.cut true 520 .bad (.cut false 530 .bad .bad))) (.cut true 560 (.cut false 520 .bad .bad) .bad)) (.cut true 540 .bad (.cut false 560 .bad (.cut true 560 .bad (.cut false 570 .bad .bad))))) (.cut true 640 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad))) (.cut true 590 (.cut false 640 (.cut true 540 .bad .bad) .bad) (.cut false 640 (.cut true 640 (.cut false 610 .bad .bad) .bad) (.cut true 640 .bad .bad)))) (.cut true 790 (.cut false 590 .bad .bad) (.cut false 590 .bad .bad))) (.cut true 690 (.cut false 790 (.cut true 590 .bad .bad) .bad) .bad)) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b326 : Box := ⟨1370, 1410, 1190, 1240⟩
private theorem t326 (m : Model template) : ¬ m.here 2 b326 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) .bad) (.cut true 520 .bad .bad)) (.cut true 560 (.cut false 520 .bad .bad) .bad)) (.cut true 540 .bad (.cut false 560 .bad (.cut true 560 .bad .bad)))) (.cut true 640 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 .bad .bad))) (.cut true 590 (.cut false 640 (.cut true 540 .bad .bad) .bad) (.cut false 640 (.cut true 640 (.cut false 610 .bad .bad) .bad) .bad))) (.cut true 790 (.cut false 590 (.cut true 740 (.cut false 540 .bad .bad) .bad) .bad) (.cut false 590 .bad .bad))) (.cut true 690 (.cut false 790 (.cut true 590 .bad .bad) .bad) .bad)) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b327 : Box := ⟨1370, 1390, 1240, 1270⟩
private theorem t327 (m : Model template) : ¬ m.here 2 b327 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) .bad) (.cut true 520 .bad .bad)) (.cut true 560 (.cut false 520 .bad .bad) .bad)) (.cut true 540 .bad (.cut false 560 .bad (.cut true 560 .bad .bad)))) (.cut true 640 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad))) (.cut true 590 (.cut false 640 (.cut true 540 .bad .bad) .bad) (.cut false 640 (.cut true 640 (.cut false 610 .bad .bad) .bad) (.cut true 640 .bad .bad)))) (.cut true 790 (.cut false 590 .bad .bad) (.cut false 590 .bad .bad))) (.cut true 690 (.cut false 790 (.cut true 590 .bad .bad) .bad) .bad)) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b328 : Box := ⟨1390, 1410, 1240, 1250⟩
private theorem t328 (m : Model template) : ¬ m.here 2 b328 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) .bad) (.cut true 520 .bad (.cut false 530 .bad .bad))) (.cut true 560 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad))) (.cut true 540 .bad (.cut false 560 .bad (.cut true 560 .bad (.cut false 570 .bad .bad))))) (.cut true 640 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 .bad .bad))) (.cut true 590 (.cut false 640 (.cut true 540 .bad .bad) .bad) (.cut false 640 (.cut true 640 (.cut false 610 .bad .bad) .bad) (.cut true 640 .bad .bad)))) (.cut true 790 (.cut false 590 (.cut true 740 (.cut false 540 .bad .bad) .bad) .bad) (.cut false 590 .bad .bad))) (.cut true 690 (.cut false 790 (.cut true 590 .bad .bad) .bad) .bad)) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b329 : Box := ⟨1390, 1400, 1250, 1270⟩
private theorem t329 (m : Model template) : ¬ m.here 2 b329 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad (.cut true 510 .bad .bad)) .bad) (.cut true 520 .bad (.cut false 530 .bad .bad))) (.cut true 560 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad))) (.cut true 540 (.cut false 560 (.cut true 520 .bad .bad) .bad) (.cut false 560 (.cut true 560 (.cut false 550 .bad .bad) .bad) (.cut true 560 .bad (.cut false 570 .bad .bad))))) (.cut true 640 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 .bad .bad))) (.cut true 590 (.cut false 640 (.cut true 540 .bad .bad) .bad) (.cut false 640 (.cut true 640 (.cut false 610 .bad .bad) .bad) (.cut true 640 .bad .bad)))) (.cut true 790 (.cut false 590 (.cut true 740 (.cut false 540 .bad .bad) .bad) .bad) (.cut false 590 .bad .bad))) (.cut true 690 (.cut false 790 (.cut true 590 .bad .bad) .bad) .bad)) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b330 : Box := ⟨2021, 2031, 2021, 2031⟩
private theorem t330 (m : Model template) : ¬ m.here 6 b330 :=
  m.polygon 6 b330 2 (by decide +kernel)

private def b331 : Box := ⟨1400, 1410, 1250, 1270⟩
private theorem t331 (m : Model template) : ¬ m.here 2 b331 :=
  via m 6 [b330]
    (.cut false 1721 .bad (.cut true 1721 .bad (.cut false 1871 .bad (.cut true 1871 .bad (.cut false 1951 .bad (.cut true 1951 .bad (.cut false 1991 .bad (.cut true 1991 .bad (.cut false 2011 .bad (.cut true 2011 .bad (.cut false 2021 .bad (.cut true 2021 .bad (.old 0)))))))))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t330 m) nilKnown)

private def b332 : Box := ⟨1390, 1410, 1250, 1270⟩
private theorem t332 (m : Model template) : ¬ m.here 2 b332 :=
  merge m false 1400 (t329 m) (t331 m)

private def b333 : Box := ⟨1390, 1410, 1240, 1270⟩
private theorem t333 (m : Model template) : ¬ m.here 2 b333 :=
  merge m true 1250 (t328 m) (t332 m)

private def b334 : Box := ⟨1370, 1410, 1240, 1270⟩
private theorem t334 (m : Model template) : ¬ m.here 2 b334 :=
  merge m false 1390 (t327 m) (t333 m)

private def b335 : Box := ⟨1370, 1390, 1270, 1280⟩
private theorem t335 (m : Model template) : ¬ m.here 2 b335 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad (.cut true 510 .bad .bad)) .bad) (.cut true 520 .bad (.cut false 530 .bad .bad))) (.cut true 560 (.cut false 520 .bad .bad) .bad)) (.cut true 540 (.cut false 560 (.cut true 520 .bad .bad) .bad) (.cut false 560 .bad (.cut true 560 .bad (.cut false 570 .bad .bad))))) (.cut true 640 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 .bad .bad))) (.cut true 590 (.cut false 640 (.cut true 540 .bad .bad) .bad) (.cut false 640 (.cut true 640 (.cut false 610 .bad .bad) .bad) (.cut true 640 .bad .bad)))) (.cut true 790 (.cut false 590 .bad .bad) (.cut false 590 .bad .bad))) (.cut true 690 (.cut false 790 (.cut true 590 .bad .bad) .bad) .bad)) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b336 : Box := ⟨1370, 1390, 1280, 1300⟩
private theorem t336 (m : Model template) : ¬ m.here 2 b336 :=
  via m 3 []
    (.cut false 960 (.cut true 1640 .bad (.cut false 730 (.cut true 1820 (.cut false 610 .bad .bad) (.cut false 610 (.cut true 1910 (.cut false 550 .bad .bad) (.cut false 550 (.cut true 1950 .bad (.cut false 520 .bad .bad)) (.cut true 1950 (.cut false 580 .bad .bad) (.cut false 580 .bad (.cut true 1970 .bad (.cut false 590 .bad .bad)))))) (.cut true 1910 (.cut false 670 .bad .bad) (.cut false 670 (.cut true 1950 (.cut false 640 .bad .bad) (.cut false 640 (.cut true 1970 .bad (.cut false 620 .bad (.cut true 1980 .bad (.cut false 630 .bad .bad)))) (.cut true 1970 .bad (.cut false 650 .bad (.cut true 1980 .bad (.cut false 660 .bad .bad)))))) (.cut true 1950 .bad (.cut false 700 (.cut true 1970 .bad (.cut false 680 .bad (.cut true 1980 .bad (.cut false 690 .bad .bad)))) .bad)))))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b337 : Box := ⟨1370, 1390, 1270, 1300⟩
private theorem t337 (m : Model template) : ¬ m.here 2 b337 :=
  merge m true 1280 (t335 m) (t336 m)

private def b338 : Box := ⟨1390, 1410, 1270, 1300⟩
private theorem t338 (m : Model template) : ¬ m.here 2 b338 :=
  via m 6 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b339 : Box := ⟨1370, 1410, 1270, 1300⟩
private theorem t339 (m : Model template) : ¬ m.here 2 b339 :=
  merge m false 1390 (t337 m) (t338 m)

private def b340 : Box := ⟨1370, 1410, 1240, 1300⟩
private theorem t340 (m : Model template) : ¬ m.here 2 b340 :=
  merge m true 1270 (t334 m) (t339 m)

private def b341 : Box := ⟨1410, 1460, 1240, 1300⟩
private theorem t341 (m : Model template) : ¬ m.here 2 b341 :=
  via m 6 [b330]
    (.cut false 1721 .bad (.cut true 1721 .bad (.cut false 1871 .bad (.cut true 1871 .bad (.cut false 1951 .bad (.cut true 1951 .bad (.cut false 1991 .bad (.cut true 1991 .bad (.cut false 2011 .bad (.cut true 2011 .bad (.cut false 2021 .bad (.cut true 2021 .bad (.old 0)))))))))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t330 m) nilKnown)

private def b342 : Box := ⟨1370, 1460, 1240, 1300⟩
private theorem t342 (m : Model template) : ¬ m.here 2 b342 :=
  merge m false 1410 (t340 m) (t341 m)

private def b343 : Box := ⟨1290, 1370, 1300, 1411⟩
private theorem t343 (m : Model template) : ¬ m.here 2 b343 :=
  via m 3 []
    (.cut false 960 (.cut true 1640 .bad (.cut false 730 (.cut true 1820 (.cut false 610 .bad .bad) (.cut false 610 (.cut true 1910 (.cut false 550 .bad .bad) (.cut false 550 .bad (.cut true 1950 .bad (.cut false 580 .bad .bad)))) (.cut true 1910 .bad (.cut false 670 (.cut true 1950 .bad (.cut false 640 .bad .bad)) .bad)))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b344 : Box := ⟨1370, 1460, 1300, 1411⟩
private theorem t344 (m : Model template) : ¬ m.here 2 b344 :=
  via m 6 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b345 : Box := ⟨1290, 1460, 1300, 1411⟩
private theorem t345 (m : Model template) : ¬ m.here 2 b345 :=
  merge m false 1370 (t343 m) (t344 m)

private def b346 : Box := ⟨1460, 1640, 1300, 1411⟩
private theorem t346 (m : Model template) : ¬ m.here 2 b346 :=
  via m 6 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b347 : Box := ⟨1995, 2165, 500, 610⟩
private theorem t347 (m : Model template) : ¬ m.here 4 b347 :=
  via m 2 [b324, b325, b326, b342, b345, b346, b155]
    (.cut true 960 .bad (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 .bad (.cut false 1370 (.old 0) .bad)) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 1) (.cut true 1240 (.cut false 1410 (.old 2) .bad) (.old 3))) (.old 4)) (.cut true 1300 .bad (.old 5)))) (.cut true 1190 .bad (.old 6))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t324 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) (consKnown (t155 m) nilKnown)))))))

private def b348 : Box := ⟨1995, 2165, 610, 730⟩
private theorem t348 (m : Model template) : ¬ m.here 4 b348 :=
  via m 2 [b324, b325, b326, b342, b345, b346]
    (.cut true 960 .bad (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 .bad (.cut false 1370 (.old 0) .bad)) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 1) (.cut true 1240 (.cut false 1410 (.old 2) .bad) (.old 3))) (.old 4)) (.cut true 1300 .bad (.old 5)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t324 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))

private def b349 : Box := ⟨1995, 2165, 500, 730⟩
private theorem t349 (m : Model template) : ¬ m.here 4 b349 :=
  merge m true 610 (t347 m) (t348 m)

private def b350 : Box := ⟨1290, 1460, 960, 1070⟩
private theorem t350 (m : Model template) : ¬ m.here 2 b350 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 .bad .bad) (.cut true 560 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad))) (.cut true 540 .bad (.cut false 560 .bad .bad))) (.cut true 640 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 .bad .bad))) (.cut true 590 .bad .bad)) (.cut true 790 (.cut false 590 (.cut true 740 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 840 (.cut false 540 .bad .bad) .bad) .bad))) .bad) (.cut true 1090 .bad (.cut false 690 (.cut true 1190 .bad (.cut false 590 (.cut true 1240 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad)) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b351 : Box := ⟨2165, 2245, 500, 550⟩
private theorem t351 (m : Model template) : ¬ m.here 4 b351 :=
  via m 2 [b41, b350, b324, b325, b326, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 .bad (.cut false 1460 (.old 0) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 1) (.cut false 1370 (.old 2) .bad)) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 3) (.cut true 1240 (.cut false 1410 (.old 4) .bad) (.old 5))) (.old 6)) (.cut true 1300 .bad (.old 7)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))))

private def b352 : Box := ⟨2165, 2205, 550, 610⟩
private theorem t352 (m : Model template) : ¬ m.here 4 b352 :=
  via m 2 [b41, b350, b324, b325, b326, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 .bad (.cut false 1460 (.old 0) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 1) (.cut false 1370 (.old 2) .bad)) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 3) (.cut true 1240 (.cut false 1410 (.old 4) .bad) (.old 5))) (.old 6)) (.cut true 1300 .bad (.old 7)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))))

private def b353 : Box := ⟨2205, 2245, 550, 580⟩
private theorem t353 (m : Model template) : ¬ m.here 4 b353 :=
  via m 2 [b41, b350, b324, b325, b326, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 .bad (.cut false 1460 (.old 0) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 1) (.cut false 1370 (.old 2) .bad)) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 3) (.cut true 1240 (.cut false 1410 (.old 4) .bad) (.old 5))) (.old 6)) (.cut true 1300 .bad (.old 7)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))))

private def b354 : Box := ⟨1370, 1410, 1130, 1190⟩
private theorem t354 (m : Model template) : ¬ m.here 2 b354 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 .bad .bad) .bad) (.cut true 540 .bad (.cut false 560 .bad .bad))) (.cut true 640 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad))) (.cut true 590 .bad (.cut false 640 .bad .bad))) (.cut true 790 (.cut false 590 .bad .bad) .bad)) .bad) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b355 : Box := ⟨2205, 2245, 580, 610⟩
private theorem t355 (m : Model template) : ¬ m.here 4 b355 :=
  via m 2 [b41, b350, b324, b354, b325, b326, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 .bad (.cut false 1460 (.old 0) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 1) (.cut false 1370 (.old 2) (.cut true 1130 .bad (.cut false 1410 (.old 3) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 4) (.cut true 1240 (.cut false 1410 (.old 5) .bad) (.old 6))) (.old 7)) (.cut true 1300 .bad (.old 8)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown)))))))))

private def b356 : Box := ⟨2205, 2245, 550, 610⟩
private theorem t356 (m : Model template) : ¬ m.here 4 b356 :=
  merge m true 580 (t353 m) (t355 m)

private def b357 : Box := ⟨2165, 2245, 550, 610⟩
private theorem t357 (m : Model template) : ¬ m.here 4 b357 :=
  merge m false 2205 (t352 m) (t356 m)

private def b358 : Box := ⟨2165, 2245, 500, 610⟩
private theorem t358 (m : Model template) : ¬ m.here 4 b358 :=
  merge m true 550 (t351 m) (t357 m)

private def b359 : Box := ⟨2645, 2655, 500, 510⟩
private theorem t359 (m : Model template) : ¬ m.here 4 b359 :=
  via m 5 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b360 : Box := ⟨2645, 2655, 510, 520⟩
private theorem t360 (m : Model template) : ¬ m.here 4 b360 :=
  via m 5 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b361 : Box := ⟨2645, 2655, 500, 520⟩
private theorem t361 (m : Model template) : ¬ m.here 4 b361 :=
  merge m true 510 (t359 m) (t360 m)

private def b362 : Box := ⟨2655, 2681, 500, 520⟩
private theorem t362 (m : Model template) : ¬ m.here 4 b362 :=
  via m 5 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b363 : Box := ⟨2665, 2681, 520, 530⟩
private theorem t363 (m : Model template) : ¬ m.here 4 b363 :=
  via m 5 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b364 : Box := ⟨2665, 2675, 530, 540⟩
private theorem t364 (m : Model template) : ¬ m.here 4 b364 :=
  via m 5 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b365 : Box := ⟨2665, 2675, 540, 550⟩
private theorem t365 (m : Model template) : ¬ m.here 4 b365 :=
  via m 5 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b366 : Box := ⟨2665, 2675, 530, 550⟩
private theorem t366 (m : Model template) : ¬ m.here 4 b366 :=
  merge m true 540 (t364 m) (t365 m)

private def b367 : Box := ⟨2675, 2681, 530, 550⟩
private theorem t367 (m : Model template) : ¬ m.here 4 b367 :=
  via m 5 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b368 : Box := ⟨2665, 2681, 530, 550⟩
private theorem t368 (m : Model template) : ¬ m.here 4 b368 :=
  merge m false 2675 (t366 m) (t367 m)

private def b369 : Box := ⟨2665, 2681, 520, 550⟩
private theorem t369 (m : Model template) : ¬ m.here 4 b369 :=
  merge m true 530 (t363 m) (t368 m)

private def b370 : Box := ⟨2338, 2418, 1430, 1480⟩
private theorem t370 (m : Model template) : ¬ m.here 9 b370 :=
  via m 4 [b349, b358, b361, b362, b369]
    (.cut true 960 (.cut false 2335 (.cut true 730 (.cut false 2165 (.old 0) (.cut true 610 (.cut false 2245 (.old 1) .bad) .bad)) .bad) (.cut true 730 (.cut false 2505 .bad (.cut true 610 (.cut false 2595 (.cut true 550 (.cut false 2545 (.cut true 520 (.cut false 2525 .bad (.cut false 2535 .bad (.cut true 510 .bad .bad))) .bad) (.cut false 2565 (.cut true 520 (.cut false 2555 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) (.cut true 520 (.cut false 2575 (.cut true 510 .bad .bad) (.cut false 2585 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad))) .bad) (.cut true 550 (.cut false 2635 (.cut true 520 (.cut false 2615 (.cut false 2605 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 2625 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 2615 .bad (.cut true 530 .bad .bad))) (.cut false 2655 (.cut true 520 (.cut false 2645 (.cut true 510 .bad .bad) (.old 2)) (.cut true 530 .bad .bad)) (.cut true 520 (.old 3) (.cut false 2665 (.cut true 530 .bad .bad) (.old 4))))) .bad)) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t349 m) (consKnown (t358 m) (consKnown (t361 m) (consKnown (t362 m) (consKnown (t369 m) nilKnown)))))

private def b371 : Box := ⟨2245, 2285, 500, 520⟩
private theorem t371 (m : Model template) : ¬ m.here 4 b371 :=
  via m 2 [b0, b107, b41, b350, b324, b325, b326, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) .bad) (.cut false 1370 (.old 1) .bad)) .bad) (.cut false 1460 (.old 2) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 3) (.cut false 1370 (.old 4) .bad)) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 5) (.cut true 1240 (.cut false 1410 (.old 6) .bad) (.old 7))) (.old 8)) (.cut true 1300 .bad (.old 9)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t107 m) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))))))

private def b372 : Box := ⟨2245, 2285, 520, 550⟩
private theorem t372 (m : Model template) : ¬ m.here 4 b372 :=
  via m 2 [b107, b41, b350, b324, b354, b325, b326, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 .bad (.cut false 1370 (.old 0) .bad)) .bad) (.cut false 1460 (.old 1) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 2) (.cut false 1370 (.old 3) (.cut true 1130 .bad (.cut false 1410 (.old 4) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 5) (.cut true 1240 (.cut false 1410 (.old 6) .bad) (.old 7))) (.old 8)) (.cut true 1300 .bad (.old 9)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t107 m) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))))))

private def b373 : Box := ⟨2245, 2285, 500, 550⟩
private theorem t373 (m : Model template) : ¬ m.here 4 b373 :=
  merge m true 520 (t371 m) (t372 m)

private def b374 : Box := ⟨2285, 2305, 500, 520⟩
private theorem t374 (m : Model template) : ¬ m.here 4 b374 :=
  via m 2 [b0, b107, b41, b350, b324, b354, b325, b326, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) .bad) (.cut false 1370 (.old 1) .bad)) .bad) (.cut false 1460 (.old 2) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 3) (.cut false 1370 (.old 4) (.cut true 1130 .bad (.cut false 1410 (.old 5) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 6) (.cut true 1240 (.cut false 1410 (.old 7) .bad) (.old 8))) (.old 9)) (.cut true 1300 .bad (.old 10)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t107 m) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown)))))))))))

private def b375 : Box := ⟨2285, 2305, 520, 530⟩
private theorem t375 (m : Model template) : ¬ m.here 4 b375 :=
  via m 2 [b0, b107, b41, b350, b324, b354, b325, b326, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) .bad) (.cut false 1370 (.old 1) .bad)) .bad) (.cut false 1460 (.old 2) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 3) (.cut false 1370 (.old 4) (.cut true 1130 .bad (.cut false 1410 (.old 5) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 6) (.cut true 1240 (.cut false 1410 (.old 7) .bad) (.old 8))) (.old 9)) (.cut true 1300 .bad (.old 10)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t107 m) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown)))))))))))

private def b376 : Box := ⟨1410, 1420, 1220, 1240⟩
private theorem t376 (m : Model template) : ¬ m.here 2 b376 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad (.cut true 510 .bad .bad)) (.cut false 510 .bad .bad)) (.cut true 520 .bad (.cut false 530 .bad .bad))) (.cut true 560 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad))) (.cut true 540 (.cut false 560 (.cut true 520 .bad .bad) .bad) (.cut false 560 (.cut true 560 (.cut false 550 .bad .bad) .bad) (.cut true 560 .bad (.cut false 570 .bad .bad))))) (.cut true 640 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 .bad .bad))) (.cut true 590 (.cut false 640 (.cut true 540 .bad .bad) .bad) (.cut false 640 (.cut true 640 (.cut false 610 .bad .bad) .bad) (.cut true 640 .bad .bad)))) (.cut true 790 (.cut false 590 (.cut true 740 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 .bad .bad))) (.cut true 690 (.cut false 790 (.cut true 590 .bad .bad) .bad) .bad)) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b377 : Box := ⟨2285, 2295, 530, 550⟩
private theorem t377 (m : Model template) : ¬ m.here 4 b377 :=
  via m 2 [b0, b107, b41, b350, b324, b354, b325, b326, b376, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) .bad) (.cut false 1370 (.old 1) .bad)) .bad) (.cut false 1460 (.old 2) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 3) (.cut false 1370 (.old 4) (.cut true 1130 .bad (.cut false 1410 (.old 5) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 6) (.cut true 1240 (.cut false 1410 (.old 7) (.cut false 1430 (.cut true 1210 .bad (.cut true 1220 .bad (.cut false 1420 (.old 8) .bad))) .bad)) (.old 9))) (.old 10)) (.cut true 1300 .bad (.old 11)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t107 m) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t376 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))))))))

private def b378 : Box := ⟨2295, 2305, 530, 540⟩
private theorem t378 (m : Model template) : ¬ m.here 4 b378 :=
  via m 2 [b0, b107, b41, b350, b324, b354, b325, b326, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) .bad) (.cut false 1370 (.old 1) .bad)) .bad) (.cut false 1460 (.old 2) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 3) (.cut false 1370 (.old 4) (.cut true 1130 .bad (.cut false 1410 (.old 5) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 6) (.cut true 1240 (.cut false 1410 (.old 7) .bad) (.old 8))) (.old 9)) (.cut true 1300 .bad (.old 10)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t107 m) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown)))))))))))

private def b379 : Box := ⟨2295, 2305, 540, 550⟩
private theorem t379 (m : Model template) : ¬ m.here 4 b379 :=
  via m 2 [b0, b107, b41, b350, b324, b354, b325, b326, b376, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) .bad) (.cut false 1370 (.old 1) .bad)) .bad) (.cut false 1460 (.old 2) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 3) (.cut false 1370 (.old 4) (.cut true 1130 .bad (.cut false 1410 (.old 5) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 6) (.cut true 1240 (.cut false 1410 (.old 7) (.cut false 1430 (.cut true 1210 .bad (.cut true 1220 .bad (.cut false 1420 (.old 8) .bad))) .bad)) (.old 9))) (.old 10)) (.cut true 1300 .bad (.old 11)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t107 m) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t376 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))))))))

private def b380 : Box := ⟨2295, 2305, 530, 550⟩
private theorem t380 (m : Model template) : ¬ m.here 4 b380 :=
  merge m true 540 (t378 m) (t379 m)

private def b381 : Box := ⟨2285, 2305, 530, 550⟩
private theorem t381 (m : Model template) : ¬ m.here 4 b381 :=
  merge m false 2295 (t377 m) (t380 m)

private def b382 : Box := ⟨2285, 2305, 520, 550⟩
private theorem t382 (m : Model template) : ¬ m.here 4 b382 :=
  merge m true 530 (t375 m) (t381 m)

private def b383 : Box := ⟨2285, 2305, 500, 550⟩
private theorem t383 (m : Model template) : ¬ m.here 4 b383 :=
  merge m true 520 (t374 m) (t382 m)

private def b384 : Box := ⟨2305, 2315, 500, 520⟩
private theorem t384 (m : Model template) : ¬ m.here 4 b384 :=
  via m 2 [b0, b107, b41, b350, b324, b354, b325, b326, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) .bad) (.cut false 1370 (.old 1) .bad)) .bad) (.cut false 1460 (.old 2) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 3) (.cut false 1370 (.old 4) (.cut true 1130 .bad (.cut false 1410 (.old 5) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 6) (.cut true 1240 (.cut false 1410 (.old 7) .bad) (.old 8))) (.old 9)) (.cut true 1300 .bad (.old 10)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t107 m) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown)))))))))))

private def b385 : Box := ⟨2418, 2508, 1430, 1480⟩
private theorem t385 (m : Model template) : ¬ m.here 9 b385 :=
  via m 4 [b349, b358, b373, b383, b384, b361, b362]
    (.cut true 960 (.cut false 2335 (.cut true 730 (.cut false 2165 (.old 0) (.cut true 610 (.cut false 2245 (.old 1) (.cut true 550 (.cut false 2285 (.old 2) (.cut false 2305 (.old 3) (.cut true 520 (.cut false 2315 (.old 4) .bad) .bad))) .bad)) .bad)) .bad) (.cut true 730 (.cut false 2505 .bad (.cut true 610 (.cut false 2595 .bad (.cut true 550 (.cut false 2635 (.cut true 520 (.cut false 2615 .bad (.cut false 2625 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad) (.cut false 2655 (.cut true 520 (.cut false 2645 (.cut true 510 .bad .bad) (.old 5)) .bad) (.cut true 520 (.old 6) .bad))) .bad)) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t349 m) (consKnown (t358 m) (consKnown (t373 m) (consKnown (t383 m) (consKnown (t384 m) (consKnown (t361 m) (consKnown (t362 m) nilKnown)))))))

private def b386 : Box := ⟨1460, 1550, 1240, 1300⟩
private theorem t386 (m : Model template) : ¬ m.here 2 b386 :=
  via m 6 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b387 : Box := ⟨2315, 2325, 500, 520⟩
private theorem t387 (m : Model template) : ¬ m.here 4 b387 :=
  via m 2 [b0, b107, b41, b350, b324, b354, b325, b326, b376, b342, b345, b386, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) .bad) (.cut false 1370 (.old 1) .bad)) .bad) (.cut false 1460 (.old 2) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 3) (.cut false 1370 (.old 4) (.cut true 1130 .bad (.cut false 1410 (.old 5) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 6) (.cut true 1240 (.cut false 1410 (.old 7) (.cut false 1430 (.cut true 1210 .bad (.cut true 1220 .bad (.cut false 1420 (.old 8) .bad))) .bad)) (.old 9))) (.old 10)) (.cut true 1300 (.cut false 1550 (.cut true 1240 .bad (.old 11)) .bad) (.old 12)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t107 m) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t376 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t386 m) (consKnown (t346 m) nilKnown)))))))))))))

private def b388 : Box := ⟨2508, 2588, 1430, 1480⟩
private theorem t388 (m : Model template) : ¬ m.here 9 b388 :=
  via m 4 [b349, b358, b373, b383, b384, b387]
    (.cut true 960 (.cut false 2335 (.cut true 730 (.cut false 2165 (.old 0) (.cut true 610 (.cut false 2245 (.old 1) (.cut true 550 (.cut false 2285 (.old 2) (.cut false 2305 (.old 3) (.cut true 520 (.cut false 2315 (.old 4) (.cut false 2325 (.old 5) (.cut true 510 .bad .bad))) (.cut false 2315 (.cut true 530 .bad .bad) .bad)))) .bad)) .bad)) .bad) (.cut true 730 (.cut false 2505 (.cut true 610 (.cut false 2415 (.cut true 550 (.cut false 2375 (.cut true 520 (.cut false 2355 (.cut false 2345 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 2365 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad) (.cut true 520 (.cut false 2395 (.cut false 2385 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) .bad)) .bad) .bad) .bad) .bad) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t349 m) (consKnown (t358 m) (consKnown (t373 m) (consKnown (t383 m) (consKnown (t384 m) (consKnown (t387 m) nilKnown))))))

private def b389 : Box := ⟨2165, 2205, 610, 670⟩
private theorem t389 (m : Model template) : ¬ m.here 4 b389 :=
  via m 2 [b350, b324, b354, b325, b326, b342, b345, b346]
    (.cut true 960 .bad (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 0) (.cut false 1370 (.old 1) (.cut true 1130 .bad (.cut false 1410 (.old 2) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 3) (.cut true 1240 (.cut false 1410 (.old 4) .bad) (.old 5))) (.old 6)) (.cut true 1300 .bad (.old 7)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))))

private def b390 : Box := ⟨1370, 1460, 1070, 1130⟩
private theorem t390 (m : Model template) : ¬ m.here 2 b390 :=
  via m 0 []
    (.cut false 890 (.cut true 890 (.cut false 690 (.cut true 690 (.cut false 590 (.cut true 590 (.cut false 540 (.cut true 540 (.cut false 520 (.cut true 520 (.cut false 510 .bad .bad) .bad) (.cut true 520 .bad (.cut false 530 .bad .bad))) (.cut true 560 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad))) (.cut true 540 .bad (.cut false 560 .bad (.cut true 560 .bad .bad)))) (.cut true 640 (.cut false 540 (.cut true 610 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad)) (.cut false 540 .bad (.cut false 560 .bad .bad)))) (.cut true 590 .bad (.cut false 640 (.cut true 640 (.cut false 610 .bad .bad) .bad) .bad))) (.cut true 790 (.cut false 590 (.cut true 740 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 840 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad))) .bad) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b391 : Box := ⟨2205, 2245, 610, 640⟩
private theorem t391 (m : Model template) : ¬ m.here 4 b391 :=
  via m 2 [b41, b350, b324, b390, b354, b325, b326, b376, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 .bad (.cut false 1460 (.old 0) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 1) (.cut false 1370 (.old 2) (.cut true 1130 (.old 3) (.cut false 1410 (.old 4) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 5) (.cut true 1240 (.cut false 1410 (.old 6) (.cut false 1430 (.cut true 1210 .bad (.cut true 1220 .bad (.cut false 1420 (.old 7) .bad))) .bad)) (.old 8))) (.old 9)) (.cut true 1300 .bad (.old 10)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t390 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t376 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown)))))))))))

private def b392 : Box := ⟨2205, 2225, 640, 670⟩
private theorem t392 (m : Model template) : ¬ m.here 4 b392 :=
  via m 2 [b350, b324, b354, b325, b326, b342, b345, b346]
    (.cut true 960 .bad (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 0) (.cut false 1370 (.old 1) (.cut true 1130 .bad (.cut false 1410 (.old 2) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 3) (.cut true 1240 (.cut false 1410 (.old 4) .bad) (.old 5))) (.old 6)) (.cut true 1300 .bad (.old 7)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))))

private def b393 : Box := ⟨2225, 2245, 640, 650⟩
private theorem t393 (m : Model template) : ¬ m.here 4 b393 :=
  via m 2 [b41, b350, b324, b390, b354, b325, b326, b376, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 .bad (.cut false 1460 (.old 0) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 1) (.cut false 1370 (.old 2) (.cut true 1130 (.old 3) (.cut false 1410 (.old 4) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 5) (.cut true 1240 (.cut false 1410 (.old 6) (.cut false 1430 (.cut true 1210 .bad (.cut true 1220 .bad (.cut false 1420 (.old 7) .bad))) .bad)) (.old 8))) (.old 9)) (.cut true 1300 .bad (.old 10)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t390 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t376 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown)))))))))))

private def b394 : Box := ⟨2225, 2235, 650, 670⟩
private theorem t394 (m : Model template) : ¬ m.here 4 b394 :=
  via m 2 [b350, b324, b354, b325, b326, b376, b342, b345, b346]
    (.cut true 960 .bad (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 0) (.cut false 1370 (.old 1) (.cut true 1130 .bad (.cut false 1410 (.old 2) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 3) (.cut true 1240 (.cut false 1410 (.old 4) (.cut false 1430 (.cut true 1210 .bad (.cut true 1220 .bad (.cut false 1420 (.old 5) .bad))) .bad)) (.old 6))) (.old 7)) (.cut true 1300 .bad (.old 8)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t376 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown)))))))))

private def b395 : Box := ⟨2235, 2245, 650, 660⟩
private theorem t395 (m : Model template) : ¬ m.here 4 b395 :=
  via m 2 [b41, b350, b324, b354, b325, b326, b376, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 .bad (.cut false 1460 (.old 0) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 1) (.cut false 1370 (.old 2) (.cut true 1130 .bad (.cut false 1410 (.old 3) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 4) (.cut true 1240 (.cut false 1410 (.old 5) (.cut false 1430 (.cut true 1210 .bad (.cut true 1220 .bad (.cut false 1420 (.old 6) .bad))) .bad)) (.old 7))) (.old 8)) (.cut true 1300 .bad (.old 9)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t376 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))))))

private def b396 : Box := ⟨2235, 2245, 660, 670⟩
private theorem t396 (m : Model template) : ¬ m.here 4 b396 :=
  via m 2 [b41, b350, b324, b354, b325, b326, b376, b342, b345, b346]
    (.cut true 960 (.cut false 1640 (.cut true 730 .bad (.cut false 1460 (.old 0) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 1) (.cut false 1370 (.old 2) (.cut true 1130 .bad (.cut false 1410 (.old 3) .bad)))) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 4) (.cut true 1240 (.cut false 1410 (.old 5) (.cut false 1430 (.cut true 1210 .bad (.cut true 1220 .bad (.cut false 1420 (.old 6) .bad))) .bad)) (.old 7))) (.old 8)) (.cut true 1300 .bad (.old 9)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t354 m) (consKnown (t325 m) (consKnown (t326 m) (consKnown (t376 m) (consKnown (t342 m) (consKnown (t345 m) (consKnown (t346 m) nilKnown))))))))))

private def b397 : Box := ⟨2235, 2245, 650, 670⟩
private theorem t397 (m : Model template) : ¬ m.here 4 b397 :=
  merge m true 660 (t395 m) (t396 m)

private def b398 : Box := ⟨2225, 2245, 650, 670⟩
private theorem t398 (m : Model template) : ¬ m.here 4 b398 :=
  merge m false 2235 (t394 m) (t397 m)

private def b399 : Box := ⟨2225, 2245, 640, 670⟩
private theorem t399 (m : Model template) : ¬ m.here 4 b399 :=
  merge m true 650 (t393 m) (t398 m)

private def b400 : Box := ⟨2205, 2245, 640, 670⟩
private theorem t400 (m : Model template) : ¬ m.here 4 b400 :=
  merge m false 2225 (t392 m) (t399 m)

private def b401 : Box := ⟨2205, 2245, 610, 670⟩
private theorem t401 (m : Model template) : ¬ m.here 4 b401 :=
  merge m true 640 (t391 m) (t400 m)

private def b402 : Box := ⟨2165, 2245, 610, 670⟩
private theorem t402 (m : Model template) : ¬ m.here 4 b402 :=
  merge m false 2205 (t389 m) (t401 m)

private def b403 : Box := ⟨1995, 2165, 730, 960⟩
private theorem t403 (m : Model template) : ¬ m.here 4 b403 :=
  via m 2 [b325, b345]
    (.cut true 960 .bad (.cut false 1640 (.cut true 1190 .bad (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 0) .bad) (.old 1)) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t325 m) (consKnown (t345 m) nilKnown))

private def b404 : Box := ⟨2588, 2678, 1430, 1480⟩
private theorem t404 (m : Model template) : ¬ m.here 9 b404 :=
  via m 4 [b349, b358, b373, b383, b384, b387, b402, b403]
    (.cut true 960 (.cut false 2335 (.cut true 730 (.cut false 2165 (.old 0) (.cut true 610 (.cut false 2245 (.old 1) (.cut true 550 (.cut false 2285 (.old 2) (.cut false 2305 (.old 3) (.cut true 520 (.cut false 2315 (.old 4) (.cut false 2325 (.old 5) (.cut true 510 .bad .bad))) (.cut false 2315 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))))) (.cut false 2285 (.cut true 580 .bad .bad) (.cut true 580 .bad .bad)))) (.cut false 2245 (.cut true 670 (.old 6) .bad) .bad))) (.cut false 2165 (.old 7) .bad)) (.cut true 730 (.cut false 2505 (.cut true 610 (.cut false 2415 (.cut true 550 (.cut false 2375 (.cut true 520 (.cut false 2355 (.cut false 2345 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 2365 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 2355 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad))) (.cut true 520 (.cut false 2395 (.cut false 2385 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 2405 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) (.cut false 2395 (.cut true 530 .bad .bad) (.cut true 530 .bad .bad)))) .bad) (.cut true 550 (.cut false 2455 (.cut true 520 (.cut false 2435 (.cut false 2425 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) (.cut false 2445 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad))) .bad) (.cut false 2475 (.cut true 520 (.cut false 2465 (.cut true 510 .bad .bad) (.cut true 510 .bad .bad)) .bad) (.cut true 520 (.cut false 2485 (.cut true 510 .bad .bad) .bad) .bad))) .bad)) .bad) .bad) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t349 m) (consKnown (t358 m) (consKnown (t373 m) (consKnown (t383 m) (consKnown (t384 m) (consKnown (t387 m) (consKnown (t402 m) (consKnown (t403 m) nilKnown))))))))

private def b405 : Box := ⟨2418, 2438, 2418, 2428⟩
private theorem t405 (m : Model template) : ¬ m.here 10 b405 :=
  via m 9 [b306, b370, b385, b388, b404]
    (.cut true 1880 (.cut false 2338 (.old 0) (.cut true 1650 (.cut false 2508 (.cut true 1540 (.cut false 2418 (.cut true 1480 (.old 1) .bad) (.cut true 1480 (.old 2) .bad)) .bad) (.cut true 1540 (.cut false 2588 (.cut true 1480 (.old 3) .bad) (.cut true 1480 (.old 4) .bad)) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t306 m) (consKnown (t370 m) (consKnown (t385 m) (consKnown (t388 m) (consKnown (t404 m) nilKnown)))))

private def b406 : Box := ⟨2418, 2428, 2428, 2448⟩
private theorem t406 (m : Model template) : ¬ m.here 10 b406 :=
  via m 8 [b307, b308, b314, b280, b195]
    (.cut false 1880 (.cut true 2338 (.old 0) (.cut false 1650 (.cut true 2508 (.cut false 1540 (.cut true 2418 (.cut false 1480 (.cut true 2378 (.old 1) (.cut false 1450 (.cut true 2398 (.cut false 1440 (.cut true 2388 (.old 2) .bad) .bad) .bad) .bad)) .bad) (.cut false 1480 (.cut true 2458 .bad (.old 3)) .bad)) .bad) (.old 4)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t307 m) (consKnown (t308 m) (consKnown (t314 m) (consKnown (t280 m) (consKnown (t195 m) nilKnown)))))

private def b407 : Box := ⟨2428, 2438, 2428, 2448⟩
private theorem t407 (m : Model template) : ¬ m.here 10 b407 :=
  via m 9 [b306, b370, b385, b388, b404]
    (.cut true 1880 (.cut false 2338 (.old 0) (.cut true 1650 (.cut false 2508 (.cut true 1540 (.cut false 2418 (.cut true 1480 (.old 1) .bad) (.cut true 1480 (.old 2) .bad)) .bad) (.cut true 1540 (.cut false 2588 (.cut true 1480 (.old 3) .bad) (.cut true 1480 (.old 4) .bad)) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t306 m) (consKnown (t370 m) (consKnown (t385 m) (consKnown (t388 m) (consKnown (t404 m) nilKnown)))))

private def b408 : Box := ⟨2418, 2438, 2428, 2448⟩
private theorem t408 (m : Model template) : ¬ m.here 10 b408 :=
  merge m false 2428 (t406 m) (t407 m)

private def b409 : Box := ⟨2418, 2438, 2418, 2448⟩
private theorem t409 (m : Model template) : ¬ m.here 10 b409 :=
  merge m true 2428 (t405 m) (t408 m)

private def b410 : Box := ⟨2438, 2458, 2418, 2448⟩
private theorem t410 (m : Model template) : ¬ m.here 10 b410 :=
  via m 9 [b306, b370, b385, b388, b404]
    (.cut true 1880 (.cut false 2338 (.old 0) (.cut true 1650 (.cut false 2508 (.cut true 1540 (.cut false 2418 (.cut true 1480 (.old 1) .bad) (.cut true 1480 (.old 2) .bad)) .bad) (.cut true 1540 (.cut false 2588 (.cut true 1480 (.old 3) .bad) (.cut true 1480 (.old 4) .bad)) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t306 m) (consKnown (t370 m) (consKnown (t385 m) (consKnown (t388 m) (consKnown (t404 m) nilKnown)))))

private def b411 : Box := ⟨2418, 2458, 2418, 2448⟩
private theorem t411 (m : Model template) : ¬ m.here 10 b411 :=
  merge m false 2438 (t409 m) (t410 m)

private def b412 : Box := ⟨2418, 2458, 2388, 2448⟩
private theorem t412 (m : Model template) : ¬ m.here 10 b412 :=
  merge m true 2418 (t323 m) (t411 m)

private def b413 : Box := ⟨2418, 2508, 2388, 2448⟩
private theorem t413 (m : Model template) : ¬ m.here 10 b413 :=
  merge m false 2458 (t412 m) (t201 m)

private def b414 : Box := ⟨2418, 2508, 2338, 2448⟩
private theorem t414 (m : Model template) : ¬ m.here 10 b414 :=
  merge m true 2388 (t200 m) (t413 m)

private def b415 : Box := ⟨2338, 2508, 2338, 2448⟩
private theorem t415 (m : Model template) : ¬ m.here 10 b415 :=
  merge m false 2418 (t316 m) (t414 m)

private def b416 : Box := ⟨2468, 2478, 2448, 2458⟩
private theorem t416 (m : Model template) : ¬ m.here 10 b416 :=
  m.polygon 10 b416 2 (by decide +kernel)

private def b417 : Box := ⟨2478, 2508, 2448, 2468⟩
private theorem t417 (m : Model template) : ¬ m.here 10 b417 :=
  m.polygon 10 b417 2 (by decide +kernel)

private def b418 : Box := ⟨2488, 2508, 2468, 2478⟩
private theorem t418 (m : Model template) : ¬ m.here 10 b418 :=
  m.polygon 10 b418 2 (by decide +kernel)

private def b419 : Box := ⟨2528, 2548, 2498, 2508⟩
private theorem t419 (m : Model template) : ¬ m.here 10 b419 :=
  m.polygon 10 b419 2 (by decide +kernel)

private def b420 : Box := ⟨2548, 2588, 2498, 2528⟩
private theorem t420 (m : Model template) : ¬ m.here 10 b420 :=
  m.polygon 10 b420 2 (by decide +kernel)

private def b421 : Box := ⟨2568, 2588, 2528, 2558⟩
private theorem t421 (m : Model template) : ¬ m.here 10 b421 :=
  m.polygon 10 b421 2 (by decide +kernel)

private def b422 : Box := ⟨2588, 2628, 2558, 2578⟩
private theorem t422 (m : Model template) : ¬ m.here 10 b422 :=
  m.polygon 10 b422 2 (by decide +kernel)

private def b423 : Box := ⟨2608, 2628, 2578, 2588⟩
private theorem t423 (m : Model template) : ¬ m.here 10 b423 :=
  m.polygon 10 b423 2 (by decide +kernel)

private def b424 : Box := ⟨2628, 2678, 2558, 2608⟩
private theorem t424 (m : Model template) : ¬ m.here 10 b424 :=
  m.polygon 10 b424 2 (by decide +kernel)

private def b425 : Box := ⟨2648, 2678, 2608, 2638⟩
private theorem t425 (m : Model template) : ¬ m.here 10 b425 :=
  m.polygon 10 b425 2 (by decide +kernel)

private def b426 : Box := ⟨1901, 1911, 3245, 3265⟩
private theorem t426 (m : Model template) : ¬ m.here 7 b426 :=
  via m 10 [b315, b415, b416, b417, b418, b202, b203, b419, b420, b421, b204, b422, b423, b424, b425]
    (.cut true 2788 (.cut false 2338 (.old 0) (.cut true 2558 (.cut false 2508 (.cut true 2448 (.old 1) (.cut false 2418 .bad (.cut true 2498 (.cut false 2458 .bad (.cut false 2478 (.cut true 2468 (.cut false 2468 .bad (.cut true 2458 (.old 2) .bad)) .bad) (.cut true 2468 (.old 3) (.cut false 2488 .bad (.cut true 2478 (.old 4) .bad))))) .bad))) (.cut true 2448 (.old 5) (.cut false 2588 (.cut true 2498 (.old 6) (.cut false 2548 (.cut true 2528 (.cut false 2528 .bad (.cut true 2508 (.old 7) .bad)) .bad) (.cut true 2528 (.old 8) (.cut false 2568 .bad (.old 9))))) (.old 10)))) (.cut false 2508 .bad (.cut true 2668 (.cut false 2588 .bad (.cut true 2608 (.cut false 2628 (.cut true 2578 (.old 11) (.cut false 2608 .bad (.cut true 2588 (.old 12) .bad))) (.old 13)) (.cut false 2628 .bad (.cut true 2638 (.cut false 2648 .bad (.old 14)) .bad)))) .bad)))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t315 m) (consKnown (t415 m) (consKnown (t416 m) (consKnown (t417 m) (consKnown (t418 m) (consKnown (t202 m) (consKnown (t203 m) (consKnown (t419 m) (consKnown (t420 m) (consKnown (t421 m) (consKnown (t204 m) (consKnown (t422 m) (consKnown (t423 m) (consKnown (t424 m) (consKnown (t425 m) nilKnown)))))))))))))))

private def b427 : Box := ⟨1911, 1951, 3185, 3265⟩
private theorem t427 (m : Model template) : ¬ m.here 7 b427 :=
  via m 10 [b315, b415, b417, b202, b203, b420, b421, b204, b422, b424, b425]
    (.cut true 2788 (.cut false 2338 (.old 0) (.cut true 2558 (.cut false 2508 (.cut true 2448 (.old 1) (.cut false 2418 .bad (.cut true 2498 (.cut false 2458 .bad (.cut false 2478 .bad (.cut true 2468 (.old 2) .bad))) .bad))) (.cut true 2448 (.old 3) (.cut false 2588 (.cut true 2498 (.old 4) (.cut false 2548 .bad (.cut true 2528 (.old 5) (.cut false 2568 .bad (.old 6))))) (.old 7)))) (.cut false 2508 .bad (.cut true 2668 (.cut false 2588 .bad (.cut true 2608 (.cut false 2628 (.cut true 2578 (.old 8) .bad) (.old 9)) (.cut false 2628 .bad (.cut true 2638 (.cut false 2648 .bad (.old 10)) .bad)))) .bad)))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t315 m) (consKnown (t415 m) (consKnown (t417 m) (consKnown (t202 m) (consKnown (t203 m) (consKnown (t420 m) (consKnown (t421 m) (consKnown (t204 m) (consKnown (t422 m) (consKnown (t424 m) (consKnown (t425 m) nilKnown)))))))))))

private def b428 : Box := ⟨1951, 2031, 3105, 3265⟩
private theorem t428 (m : Model template) : ¬ m.here 7 b428 :=
  via m 10 [b315, b415, b202, b203, b204, b424]
    (.cut true 2788 (.cut false 2338 (.old 0) (.cut true 2558 (.cut false 2508 (.cut true 2448 (.old 1) .bad) (.cut true 2448 (.old 2) (.cut false 2588 (.cut true 2498 (.old 3) .bad) (.old 4)))) (.cut false 2508 .bad (.cut true 2668 (.cut false 2588 .bad (.cut true 2608 (.cut false 2628 .bad (.old 5)) .bad)) .bad)))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t315 m) (consKnown (t415 m) (consKnown (t202 m) (consKnown (t203 m) (consKnown (t204 m) (consKnown (t424 m) nilKnown))))))

private def b429 : Box := ⟨1430, 1440, 2388, 2398⟩
private theorem t429 (m : Model template) : ¬ m.here 8 b429 :=
  via m 7 [b426, b427, b428]
    (.cut false 1721 .bad (.cut true 2955 .bad (.cut false 1871 .bad (.cut true 3105 .bad (.cut false 1951 (.cut true 3185 .bad (.cut false 1911 (.cut true 3225 .bad (.cut false 1891 .bad (.cut true 3245 .bad (.cut false 1901 .bad (.old 0))))) (.old 1))) (.old 2))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t426 m) (consKnown (t427 m) (consKnown (t428 m) nilKnown)))

private def b430 : Box := ⟨1430, 1440, 2378, 2398⟩
private theorem t430 (m : Model template) : ¬ m.here 8 b430 :=
  merge m true 2388 (t314 m) (t429 m)

private def b431 : Box := ⟨2658, 2678, 1990, 2020⟩
private theorem t431 (m : Model template) : ¬ m.here 9 b431 :=
  m.polygon 9 b431 1 (by decide +kernel)

private def b432 : Box := ⟨2648, 2658, 2030, 2050⟩
private theorem t432 (m : Model template) : ¬ m.here 9 b432 :=
  m.polygon 9 b432 2 (by decide +kernel)

private def b433 : Box := ⟨2608, 2628, 2080, 2110⟩
private theorem t433 (m : Model template) : ¬ m.here 9 b433 :=
  m.polygon 9 b433 2 (by decide +kernel)

private def b434 : Box := ⟨2488, 2508, 2190, 2220⟩
private theorem t434 (m : Model template) : ¬ m.here 9 b434 :=
  m.polygon 9 b434 2 (by decide +kernel)

private def b435 : Box := ⟨2338, 2378, 2280, 2338⟩
private theorem t435 (m : Model template) : ¬ m.here 9 b435 :=
  via m 8 [b307, b195]
    (.cut false 1880 (.cut true 2338 (.old 0) (.cut false 1650 (.cut true 2508 .bad (.old 1)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t307 m) (consKnown (t195 m) nilKnown))

private def b436 : Box := ⟨2378, 2398, 2280, 2310⟩
private theorem t436 (m : Model template) : ¬ m.here 9 b436 :=
  via m 8 [b307, b195]
    (.cut false 1880 (.cut true 2338 (.old 0) (.cut false 1650 (.cut true 2508 .bad (.old 1)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t307 m) (consKnown (t195 m) nilKnown))

private def b437 : Box := ⟨2378, 2418, 2280, 2310⟩
private theorem t437 (m : Model template) : ¬ m.here 9 b437 :=
  merge m false 2398 (t436 m) (t310 m)

private def b438 : Box := ⟨2378, 2418, 2280, 2338⟩
private theorem t438 (m : Model template) : ¬ m.here 9 b438 :=
  merge m true 2310 (t437 m) (t111 m)

private def b439 : Box := ⟨2338, 2418, 2280, 2338⟩
private theorem t439 (m : Model template) : ¬ m.here 9 b439 :=
  merge m false 2378 (t435 m) (t438 m)

private def b440 : Box := ⟨2418, 2438, 2260, 2280⟩
private theorem t440 (m : Model template) : ¬ m.here 9 b440 :=
  m.polygon 9 b440 2 (by decide +kernel)

private def b441 : Box := ⟨2528, 2548, 2160, 2190⟩
private theorem t441 (m : Model template) : ¬ m.here 9 b441 :=
  m.polygon 9 b441 2 (by decide +kernel)

private def b442 : Box := ⟨1831, 1871, 1481, 1561⟩
private theorem t442 (m : Model template) : ¬ m.here 6 b442 :=
  via m 9 [b431, b432, b309, b433, b110, b434, b439, b440, b311, b112, b113, b312, b441, b114, b115, b116, b117]
    (.cut true 1880 .bad (.cut false 2338 .bad (.cut true 2110 (.cut false 2508 .bad (.cut true 1990 .bad (.cut false 2588 .bad (.cut true 2050 (.cut false 2628 .bad (.cut true 2020 (.cut false 2648 .bad (.cut false 2658 .bad (.old 0))) (.cut false 2648 .bad (.cut false 2658 (.cut true 2030 .bad (.old 1)) (.old 2))))) (.cut false 2628 (.cut true 2080 .bad (.cut false 2608 .bad (.old 3))) (.old 4)))))) (.cut false 2508 (.cut true 2220 (.cut false 2418 .bad (.cut true 2160 .bad (.cut false 2458 .bad (.cut true 2190 .bad (.cut false 2478 .bad (.cut false 2488 .bad (.old 5))))))) (.cut false 2418 (.cut true 2280 .bad (.old 6)) (.cut true 2280 (.cut false 2458 (.cut true 2250 .bad (.cut false 2438 (.cut true 2260 .bad (.old 7)) (.old 8))) (.old 9)) (.old 10)))) (.cut true 2220 (.cut false 2588 (.cut true 2160 (.cut false 2548 .bad (.cut true 2130 .bad (.old 11))) (.cut false 2548 (.cut true 2190 (.cut false 2528 .bad (.old 12)) (.old 13)) (.old 14))) (.old 15)) (.old 16))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t431 m) (consKnown (t432 m) (consKnown (t309 m) (consKnown (t433 m) (consKnown (t110 m) (consKnown (t434 m) (consKnown (t439 m) (consKnown (t440 m) (consKnown (t311 m) (consKnown (t112 m) (consKnown (t113 m) (consKnown (t312 m) (consKnown (t441 m) (consKnown (t114 m) (consKnown (t115 m) (consKnown (t116 m) (consKnown (t117 m) nilKnown)))))))))))))))))

private def b443 : Box := ⟨1440, 1450, 2378, 2398⟩
private theorem t443 (m : Model template) : ¬ m.here 8 b443 :=
  via m 6 [b225, b226, b227, b228, b442, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 .bad (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 0) .bad) (.cut true 1481 (.old 1) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 (.cut true 1481 (.old 2) .bad) (.cut true 1481 (.old 3) (.cut false 1831 .bad (.old 4)))) .bad) (.old 5)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t225 m) (consKnown (t226 m) (consKnown (t227 m) (consKnown (t228 m) (consKnown (t442 m) (consKnown (t130 m) nilKnown))))))

private def b444 : Box := ⟨1430, 1450, 2378, 2398⟩
private theorem t444 (m : Model template) : ¬ m.here 8 b444 :=
  merge m false 1440 (t430 m) (t443 m)

private def b445 : Box := ⟨1430, 1450, 2398, 2418⟩
private theorem t445 (m : Model template) : ¬ m.here 8 b445 :=
  via m 7 [b427, b428]
    (.cut false 1721 .bad (.cut true 2955 .bad (.cut false 1871 .bad (.cut true 3105 .bad (.cut false 1951 (.cut true 3185 .bad (.cut false 1911 .bad (.old 0))) (.old 1))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t427 m) (consKnown (t428 m) nilKnown))

private def b446 : Box := ⟨1430, 1450, 2378, 2418⟩
private theorem t446 (m : Model template) : ¬ m.here 8 b446 :=
  merge m true 2398 (t444 m) (t445 m)

private def b447 : Box := ⟨1450, 1480, 2378, 2418⟩
private theorem t447 (m : Model template) : ¬ m.here 8 b447 :=
  via m 7 [b427, b428]
    (.cut false 1721 .bad (.cut true 2955 .bad (.cut false 1871 .bad (.cut true 3105 .bad (.cut false 1951 (.cut true 3185 .bad (.cut false 1911 .bad (.old 0))) (.old 1))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t427 m) (consKnown (t428 m) nilKnown))

private def b448 : Box := ⟨1430, 1480, 2378, 2418⟩
private theorem t448 (m : Model template) : ¬ m.here 8 b448 :=
  merge m false 1450 (t446 m) (t447 m)

private def b449 : Box := ⟨1430, 1480, 2338, 2418⟩
private theorem t449 (m : Model template) : ¬ m.here 8 b449 :=
  merge m true 2378 (t308 m) (t448 m)

private def b450 : Box := ⟨1480, 1540, 2338, 2378⟩
private theorem t450 (m : Model template) : ¬ m.here 8 b450 :=
  via m 6 [b227, b228, b130]
    (.cut false 1721 .bad (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 (.cut true 1481 (.old 0) .bad) (.cut true 1481 (.old 1) .bad)) .bad) (.old 2)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t227 m) (consKnown (t228 m) (consKnown (t130 m) nilKnown)))

private def b451 : Box := ⟨1480, 1510, 2378, 2398⟩
private theorem t451 (m : Model template) : ¬ m.here 8 b451 :=
  via m 6 [b225, b226, b227, b228, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 .bad (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 0) .bad) (.cut true 1481 (.old 1) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 (.cut true 1481 (.old 2) .bad) (.cut true 1481 (.old 3) .bad)) .bad) (.old 4)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t225 m) (consKnown (t226 m) (consKnown (t227 m) (consKnown (t228 m) (consKnown (t130 m) nilKnown)))))

private def b452 : Box := ⟨1480, 1490, 2398, 2408⟩
private theorem t452 (m : Model template) : ¬ m.here 8 b452 :=
  via m 6 [b223, b224, b225, b226, b227, b228, b313, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) .bad) (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 2) .bad) (.cut true 1481 (.old 3) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 (.cut true 1481 (.old 4) .bad) (.cut true 1481 (.old 5) (.cut false 1831 .bad (.cut true 1521 (.cut false 1851 .bad (.old 6)) .bad)))) .bad) (.old 7)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t225 m) (consKnown (t226 m) (consKnown (t227 m) (consKnown (t228 m) (consKnown (t313 m) (consKnown (t130 m) nilKnown))))))))

private def b453 : Box := ⟨1480, 1490, 2408, 2418⟩
private theorem t453 (m : Model template) : ¬ m.here 8 b453 :=
  via m 7 [b205]
    (.cut false 1721 .bad (.cut true 2955 .bad (.cut false 1871 .bad (.cut true 3105 .bad (.cut false 1951 .bad (.cut true 3185 .bad (.cut false 1991 .bad (.old 0))))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t205 m) nilKnown)

private def b454 : Box := ⟨1480, 1490, 2398, 2418⟩
private theorem t454 (m : Model template) : ¬ m.here 8 b454 :=
  merge m true 2408 (t452 m) (t453 m)

private def b455 : Box := ⟨1490, 1500, 2398, 2408⟩
private theorem t455 (m : Model template) : ¬ m.here 8 b455 :=
  via m 6 [b223, b225, b226, b227, b228, b313, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) .bad) .bad) (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 1) .bad) (.cut true 1481 (.old 2) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 (.cut true 1481 (.old 3) .bad) (.cut true 1481 (.old 4) (.cut false 1831 .bad (.cut true 1521 (.cut false 1851 .bad (.old 5)) .bad)))) .bad) (.old 6)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t225 m) (consKnown (t226 m) (consKnown (t227 m) (consKnown (t228 m) (consKnown (t313 m) (consKnown (t130 m) nilKnown)))))))

private def b456 : Box := ⟨1490, 1500, 2408, 2418⟩
private theorem t456 (m : Model template) : ¬ m.here 8 b456 :=
  via m 7 [b205]
    (.cut false 1721 .bad (.cut true 2955 .bad (.cut false 1871 .bad (.cut true 3105 .bad (.cut false 1951 .bad (.cut true 3185 .bad (.cut false 1991 .bad (.old 0))))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t205 m) nilKnown)

private def b457 : Box := ⟨1490, 1500, 2398, 2418⟩
private theorem t457 (m : Model template) : ¬ m.here 8 b457 :=
  merge m true 2408 (t455 m) (t456 m)

private def b458 : Box := ⟨2348, 2358, 2330, 2338⟩
private theorem t458 (m : Model template) : ¬ m.here 9 b458 :=
  m.polygon 9 b458 2 (by decide +kernel)

private def b459 : Box := ⟨1841, 1851, 1481, 1501⟩
private theorem t459 (m : Model template) : ¬ m.here 6 b459 :=
  via m 9 [b309, b433, b110, b458, b123, b310, b111, b311, b112, b113, b312, b441, b114, b115, b116, b117]
    (.cut true 1880 .bad (.cut false 2338 .bad (.cut true 2110 (.cut false 2508 .bad (.cut true 1990 .bad (.cut false 2588 .bad (.cut true 2050 (.cut false 2628 .bad (.cut true 2020 .bad (.cut false 2648 .bad (.cut false 2658 .bad (.old 0))))) (.cut false 2628 (.cut true 2080 .bad (.cut false 2608 .bad (.old 1))) (.old 2)))))) (.cut false 2508 (.cut true 2220 .bad (.cut false 2418 (.cut true 2280 .bad (.cut false 2378 (.cut true 2310 .bad (.cut false 2358 (.cut true 2320 .bad (.cut false 2348 .bad (.cut true 2330 .bad (.old 3)))) (.cut true 2320 .bad (.old 4)))) (.cut true 2310 (.cut false 2398 .bad (.old 5)) (.old 6)))) (.cut true 2280 (.cut false 2458 (.cut true 2250 .bad (.cut false 2438 .bad (.old 7))) (.old 8)) (.old 9)))) (.cut true 2220 (.cut false 2588 (.cut true 2160 (.cut false 2548 .bad (.cut true 2130 .bad (.old 10))) (.cut false 2548 (.cut true 2190 (.cut false 2528 .bad (.old 11)) (.old 12)) (.old 13))) (.old 14)) (.old 15))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t309 m) (consKnown (t433 m) (consKnown (t110 m) (consKnown (t458 m) (consKnown (t123 m) (consKnown (t310 m) (consKnown (t111 m) (consKnown (t311 m) (consKnown (t112 m) (consKnown (t113 m) (consKnown (t312 m) (consKnown (t441 m) (consKnown (t114 m) (consKnown (t115 m) (consKnown (t116 m) (consKnown (t117 m) nilKnown))))))))))))))))

private def b460 : Box := ⟨1500, 1510, 2398, 2418⟩
private theorem t460 (m : Model template) : ¬ m.here 8 b460 :=
  via m 6 [b223, b224, b225, b226, b227, b228, b459, b313, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) .bad) (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 2) .bad) (.cut true 1481 (.old 3) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 (.cut true 1481 (.old 4) .bad) (.cut true 1481 (.old 5) (.cut false 1831 .bad (.cut true 1521 (.cut false 1851 (.cut true 1501 (.cut false 1841 .bad (.old 6)) .bad) (.old 7)) .bad)))) .bad) (.old 8)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t225 m) (consKnown (t226 m) (consKnown (t227 m) (consKnown (t228 m) (consKnown (t459 m) (consKnown (t313 m) (consKnown (t130 m) nilKnown)))))))))

private def b461 : Box := ⟨1490, 1510, 2398, 2418⟩
private theorem t461 (m : Model template) : ¬ m.here 8 b461 :=
  merge m false 1500 (t457 m) (t460 m)

private def b462 : Box := ⟨1480, 1510, 2398, 2418⟩
private theorem t462 (m : Model template) : ¬ m.here 8 b462 :=
  merge m false 1490 (t454 m) (t461 m)

private def b463 : Box := ⟨1480, 1510, 2378, 2418⟩
private theorem t463 (m : Model template) : ¬ m.here 8 b463 :=
  merge m true 2398 (t451 m) (t462 m)

private def b464 : Box := ⟨1510, 1540, 2378, 2418⟩
private theorem t464 (m : Model template) : ¬ m.here 8 b464 :=
  via m 6 [b223, b224, b225, b226, b227, b228, b313, b130]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) .bad) (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 2) .bad) (.cut true 1481 (.old 3) .bad)) .bad)) .bad) (.cut true 1721 (.cut false 1871 (.cut true 1561 (.cut false 1791 (.cut true 1481 (.old 4) .bad) (.cut true 1481 (.old 5) (.cut false 1831 .bad (.cut true 1521 (.cut false 1851 .bad (.old 6)) .bad)))) .bad) (.old 7)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t225 m) (consKnown (t226 m) (consKnown (t227 m) (consKnown (t228 m) (consKnown (t313 m) (consKnown (t130 m) nilKnown))))))))

private def b465 : Box := ⟨1480, 1540, 2378, 2418⟩
private theorem t465 (m : Model template) : ¬ m.here 8 b465 :=
  merge m false 1510 (t463 m) (t464 m)

private def b466 : Box := ⟨1480, 1540, 2338, 2418⟩
private theorem t466 (m : Model template) : ¬ m.here 8 b466 :=
  merge m true 2378 (t450 m) (t465 m)

private def b467 : Box := ⟨1430, 1540, 2338, 2418⟩
private theorem t467 (m : Model template) : ¬ m.here 8 b467 :=
  merge m false 1480 (t449 m) (t466 m)

private def b468 : Box := ⟨1430, 1540, 2418, 2508⟩
private theorem t468 (m : Model template) : ¬ m.here 8 b468 :=
  via m 7 [b428]
    (.cut false 1721 .bad (.cut true 2955 .bad (.cut false 1871 .bad (.cut true 3105 .bad (.cut false 1951 .bad (.old 0))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t428 m) nilKnown)

private def b469 : Box := ⟨1430, 1540, 2338, 2508⟩
private theorem t469 (m : Model template) : ¬ m.here 8 b469 :=
  merge m true 2418 (t467 m) (t468 m)

private def b470 : Box := ⟨1430, 1650, 2338, 2508⟩
private theorem t470 (m : Model template) : ¬ m.here 8 b470 :=
  merge m false 1540 (t469 m) (t284 m)

private def b471 : Box := ⟨1430, 1650, 2338, 2678⟩
private theorem t471 (m : Model template) : ¬ m.here 8 b471 :=
  merge m true 2508 (t470 m) (t195 m)

private def b472 : Box := ⟨1430, 1880, 2338, 2678⟩
private theorem t472 (m : Model template) : ¬ m.here 8 b472 :=
  merge m false 1650 (t471 m) (t248 m)

private def b473 : Box := ⟨1430, 1880, 1998, 2678⟩
private theorem t473 (m : Model template) : ¬ m.here 8 b473 :=
  merge m true 2338 (t307 m) (t472 m)

private def b474 : Box := ⟨1880, 1930, 2418, 2508⟩
private theorem t474 (m : Model template) : ¬ m.here 8 b474 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b475 : Box := ⟨1930, 1990, 2458, 2508⟩
private theorem t475 (m : Model template) : ¬ m.here 8 b475 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b476 : Box := ⟨1990, 2020, 2478, 2508⟩
private theorem t476 (m : Model template) : ¬ m.here 8 b476 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b477 : Box := ⟨2338, 2508, 1650, 1880⟩
private theorem t477 (m : Model template) : ¬ m.here 9 b477 :=
  via m 8 [b473, b474, b475, b476, b259, b271]
    (.cut false 1880 (.old 0) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 (.cut false 1990 (.cut true 2418 .bad (.cut false 1930 (.old 1) (.cut true 2458 .bad (.old 2)))) (.cut true 2418 .bad (.cut false 2050 (.cut true 2458 .bad (.cut false 2020 (.cut true 2478 .bad (.old 3)) .bad)) .bad))) (.old 4)) (.cut true 2508 .bad (.old 5)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t473 m) (consKnown (t474 m) (consKnown (t475 m) (consKnown (t476 m) (consKnown (t259 m) (consKnown (t271 m) nilKnown))))))

private def b478 : Box := ⟨2508, 2588, 1760, 1880⟩
private theorem t478 (m : Model template) : ¬ m.here 9 b478 :=
  via m 8 [b473, b474, b259, b271]
    (.cut false 1880 (.old 0) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 (.cut false 1990 (.cut true 2418 .bad (.cut false 1930 (.old 1) .bad)) .bad) (.old 2)) (.cut true 2508 .bad (.old 3)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t473 m) (consKnown (t474 m) (consKnown (t259 m) (consKnown (t271 m) nilKnown))))

private def b479 : Box := ⟨2588, 2628, 1760, 1820⟩
private theorem t479 (m : Model template) : ¬ m.here 9 b479 :=
  via m 8 [b473, b474, b475, b259, b271]
    (.cut false 1880 (.old 0) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 (.cut false 1990 (.cut true 2418 .bad (.cut false 1930 (.old 1) (.cut true 2458 .bad (.old 2)))) .bad) (.old 3)) (.cut true 2508 .bad (.old 4)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t473 m) (consKnown (t474 m) (consKnown (t475 m) (consKnown (t259 m) (consKnown (t271 m) nilKnown)))))

private def b480 : Box := ⟨1880, 1900, 2398, 2418⟩
private theorem t480 (m : Model template) : ¬ m.here 8 b480 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b481 : Box := ⟨1930, 1960, 2438, 2458⟩
private theorem t481 (m : Model template) : ¬ m.here 8 b481 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b482 : Box := ⟨2628, 2648, 1760, 1790⟩
private theorem t482 (m : Model template) : ¬ m.here 9 b482 :=
  via m 8 [b473, b480, b474, b481, b475, b259, b271]
    (.cut false 1880 (.old 0) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 (.cut false 1990 (.cut true 2418 (.cut false 1930 (.cut true 2378 .bad (.cut false 1900 (.cut true 2398 .bad (.old 1)) .bad)) .bad) (.cut false 1930 (.old 2) (.cut true 2458 (.cut false 1960 (.cut true 2438 .bad (.old 3)) .bad) (.old 4)))) .bad) (.old 5)) (.cut true 2508 .bad (.old 6)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t473 m) (consKnown (t480 m) (consKnown (t474 m) (consKnown (t481 m) (consKnown (t475 m) (consKnown (t259 m) (consKnown (t271 m) nilKnown)))))))

private def b483 : Box := ⟨1880, 1890, 2378, 2388⟩
private theorem t483 (m : Model template) : ¬ m.here 8 b483 :=
  via m 6 [b223, b224, b225, b226]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) .bad) (.cut true 1561 (.cut false 1641 (.cut true 1481 (.old 2) .bad) (.cut true 1481 (.old 3) .bad)) .bad)) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t225 m) (consKnown (t226 m) nilKnown))))

private def b484 : Box := ⟨1880, 1890, 2388, 2398⟩
private theorem t484 (m : Model template) : ¬ m.here 8 b484 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b485 : Box := ⟨1880, 1890, 2378, 2398⟩
private theorem t485 (m : Model template) : ¬ m.here 8 b485 :=
  merge m true 2388 (t483 m) (t484 m)

private def b486 : Box := ⟨1900, 1910, 2408, 2418⟩
private theorem t486 (m : Model template) : ¬ m.here 8 b486 :=
  via m 7 []
    .bad
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b487 : Box := ⟨2648, 2658, 1760, 1790⟩
private theorem t487 (m : Model template) : ¬ m.here 9 b487 :=
  via m 8 [b473, b485, b480, b486, b474, b481, b475, b476, b259, b271]
    (.cut false 1880 (.old 0) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 (.cut false 1990 (.cut true 2418 (.cut false 1930 (.cut true 2378 .bad (.cut false 1900 (.cut true 2398 (.cut false 1890 (.old 1) .bad) (.old 2)) (.cut true 2398 .bad (.cut false 1910 (.cut true 2408 .bad (.old 3)) .bad)))) .bad) (.cut false 1930 (.old 4) (.cut true 2458 (.cut false 1960 (.cut true 2438 .bad (.old 5)) .bad) (.old 6)))) (.cut true 2418 .bad (.cut false 2050 (.cut true 2458 .bad (.cut false 2020 (.cut true 2478 .bad (.old 7)) .bad)) .bad))) (.old 8)) (.cut true 2508 .bad (.old 9)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t473 m) (consKnown (t485 m) (consKnown (t480 m) (consKnown (t486 m) (consKnown (t474 m) (consKnown (t481 m) (consKnown (t475 m) (consKnown (t476 m) (consKnown (t259 m) (consKnown (t271 m) nilKnown))))))))))

private def b488 : Box := ⟨2658, 2668, 1770, 1790⟩
private theorem t488 (m : Model template) : ¬ m.here 9 b488 :=
  via m 8 [b473, b485, b480, b486, b474, b481, b475, b476, b259, b271]
    (.cut false 1880 (.old 0) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 (.cut false 1990 (.cut true 2418 (.cut false 1930 (.cut true 2378 .bad (.cut false 1900 (.cut true 2398 (.cut false 1890 (.old 1) .bad) (.old 2)) (.cut true 2398 .bad (.cut false 1910 (.cut true 2408 .bad (.old 3)) .bad)))) .bad) (.cut false 1930 (.old 4) (.cut true 2458 (.cut false 1960 (.cut true 2438 .bad (.old 5)) .bad) (.old 6)))) (.cut true 2418 .bad (.cut false 2050 (.cut true 2458 .bad (.cut false 2020 (.cut true 2478 .bad (.old 7)) .bad)) .bad))) (.old 8)) (.cut true 2508 .bad (.old 9)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t473 m) (consKnown (t485 m) (consKnown (t480 m) (consKnown (t486 m) (consKnown (t474 m) (consKnown (t481 m) (consKnown (t475 m) (consKnown (t476 m) (consKnown (t259 m) (consKnown (t271 m) nilKnown))))))))))

private def b489 : Box := ⟨2668, 2678, 1770, 1790⟩
private theorem t489 (m : Model template) : ¬ m.here 9 b489 :=
  m.polygon 9 b489 1 (by decide +kernel)

private def b490 : Box := ⟨2658, 2678, 1770, 1790⟩
private theorem t490 (m : Model template) : ¬ m.here 9 b490 :=
  merge m false 2668 (t488 m) (t489 m)

private def b491 : Box := ⟨2628, 2678, 1790, 1820⟩
private theorem t491 (m : Model template) : ¬ m.here 9 b491 :=
  via m 8 [b473, b485, b480, b474, b481, b475, b259, b271]
    (.cut false 1880 (.old 0) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 (.cut false 1990 (.cut true 2418 (.cut false 1930 (.cut true 2378 .bad (.cut false 1900 (.cut true 2398 (.cut false 1890 (.old 1) .bad) (.old 2)) .bad)) .bad) (.cut false 1930 (.old 3) (.cut true 2458 (.cut false 1960 (.cut true 2438 .bad (.old 4)) .bad) (.old 5)))) .bad) (.old 6)) (.cut true 2508 .bad (.old 7)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t473 m) (consKnown (t485 m) (consKnown (t480 m) (consKnown (t474 m) (consKnown (t481 m) (consKnown (t475 m) (consKnown (t259 m) (consKnown (t271 m) nilKnown))))))))

private def b492 : Box := ⟨2588, 2678, 1820, 1880⟩
private theorem t492 (m : Model template) : ¬ m.here 9 b492 :=
  via m 8 [b473, b474, b475, b259, b271]
    (.cut false 1880 (.old 0) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 (.cut false 1990 (.cut true 2418 .bad (.cut false 1930 (.old 1) (.cut true 2458 .bad (.old 2)))) .bad) (.old 3)) (.cut true 2508 .bad (.old 4)))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t473 m) (consKnown (t474 m) (consKnown (t475 m) (consKnown (t259 m) (consKnown (t271 m) nilKnown)))))

private def b493 : Box := ⟨1998, 2678, 1880, 2338⟩
private theorem t493 (m : Model template) : ¬ m.here 9 b493 :=
  via m 8 [b473, b474, b259]
    (.cut false 1880 (.old 0) (.cut true 2338 .bad (.cut false 2110 (.cut true 2508 (.cut false 1990 (.cut true 2418 .bad (.cut false 1930 (.old 1) .bad)) .bad) (.old 2)) .bad)))
    (by decide) (by decide) (by decide +kernel) (consKnown (t473 m) (consKnown (t474 m) (consKnown (t259 m) nilKnown)))

private def b494 : Box := ⟨2435, 2445, 800, 810⟩
private theorem t494 (m : Model template) : ¬ m.here 4 b494 :=
  via m 9 [b306, b477, b478, b479, b482, b487, b490, b491, b492, b493]
    (.cut true 1880 (.cut false 2338 (.old 0) (.cut true 1650 .bad (.cut false 2508 (.old 1) (.cut true 1760 .bad (.cut false 2588 (.old 2) (.cut true 1820 (.cut false 2628 (.old 3) (.cut true 1790 (.cut false 2648 (.old 4) (.cut false 2658 (.old 5) (.cut true 1770 .bad (.old 6)))) (.old 7))) (.old 8))))))) (.old 9))
    (by decide) (by decide) (by decide +kernel) (consKnown (t306 m) (consKnown (t477 m) (consKnown (t478 m) (consKnown (t479 m) (consKnown (t482 m) (consKnown (t487 m) (consKnown (t490 m) (consKnown (t491 m) (consKnown (t492 m) (consKnown (t493 m) nilKnown))))))))))

private def b495 : Box := ⟨2415, 2455, 810, 840⟩
private theorem t495 (m : Model template) : ¬ m.here 4 b495 :=
  via m 9 [b306, b477, b478, b479, b482, b487, b490, b491, b492, b493]
    (.cut true 1880 (.cut false 2338 (.old 0) (.cut true 1650 .bad (.cut false 2508 (.old 1) (.cut true 1760 .bad (.cut false 2588 (.old 2) (.cut true 1820 (.cut false 2628 (.old 3) (.cut true 1790 (.cut false 2648 (.old 4) (.cut false 2658 (.old 5) (.cut true 1770 .bad (.old 6)))) (.old 7))) (.old 8))))))) (.old 9))
    (by decide) (by decide) (by decide +kernel) (consKnown (t306 m) (consKnown (t477 m) (consKnown (t478 m) (consKnown (t479 m) (consKnown (t482 m) (consKnown (t487 m) (consKnown (t490 m) (consKnown (t491 m) (consKnown (t492 m) (consKnown (t493 m) nilKnown))))))))))

private def b496 : Box := ⟨2335, 2505, 840, 960⟩
private theorem t496 (m : Model template) : ¬ m.here 4 b496 :=
  via m 9 [b306, b477, b478, b479, b482, b487, b490, b491, b492, b493]
    (.cut true 1880 (.cut false 2338 (.old 0) (.cut true 1650 .bad (.cut false 2508 (.old 1) (.cut true 1760 .bad (.cut false 2588 (.old 2) (.cut true 1820 (.cut false 2628 (.old 3) (.cut true 1790 (.cut false 2648 (.old 4) (.cut false 2658 (.old 5) (.cut true 1770 .bad (.old 6)))) (.old 7))) (.old 8))))))) (.old 9))
    (by decide) (by decide) (by decide +kernel) (consKnown (t306 m) (consKnown (t477 m) (consKnown (t478 m) (consKnown (t479 m) (consKnown (t482 m) (consKnown (t487 m) (consKnown (t490 m) (consKnown (t491 m) (consKnown (t492 m) (consKnown (t493 m) nilKnown))))))))))

private def b497 : Box := ⟨1995, 2165, 960, 1190⟩
private theorem t497 (m : Model template) : ¬ m.here 4 b497 :=
  via m 2 [b0, b107]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) .bad) (.cut false 1370 (.old 1) .bad)) .bad) .bad) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t107 m) nilKnown))

private def b498 : Box := ⟨2165, 2335, 960, 1190⟩
private theorem t498 (m : Model template) : ¬ m.here 4 b498 :=
  via m 9 [b478, b491, b492, b493]
    (.cut true 1880 (.cut false 2338 .bad (.cut true 1650 .bad (.cut false 2508 .bad (.cut true 1760 .bad (.cut false 2588 (.old 0) (.cut true 1820 (.cut false 2628 .bad (.cut true 1790 .bad (.old 1))) (.old 2))))))) (.old 3))
    (by decide) (by decide) (by decide +kernel) (consKnown (t478 m) (consKnown (t491 m) (consKnown (t492 m) (consKnown (t493 m) nilKnown))))

private def b499 : Box := ⟨1995, 2335, 960, 1190⟩
private theorem t499 (m : Model template) : ¬ m.here 4 b499 :=
  merge m false 2165 (t497 m) (t498 m)

private def b500 : Box := ⟨1995, 2335, 1190, 1430⟩
private theorem t500 (m : Model template) : ¬ m.here 4 b500 :=
  via m 9 [b493]
    (.cut true 1880 .bad (.old 0))
    (by decide) (by decide) (by decide +kernel) (consKnown (t493 m) nilKnown)

private def b501 : Box := ⟨1995, 2335, 960, 1430⟩
private theorem t501 (m : Model template) : ¬ m.here 4 b501 :=
  merge m true 1190 (t499 m) (t500 m)

private def b502 : Box := ⟨2335, 2681, 960, 1430⟩
private theorem t502 (m : Model template) : ¬ m.here 4 b502 :=
  via m 9 [b306, b493]
    (.cut true 1880 (.cut false 2338 (.old 0) .bad) (.old 1))
    (by decide) (by decide) (by decide +kernel) (consKnown (t306 m) (consKnown (t493 m) nilKnown))

private def b503 : Box := ⟨1995, 2681, 960, 1430⟩
private theorem t503 (m : Model template) : ¬ m.here 4 b503 :=
  merge m false 2335 (t501 m) (t502 m)

private def b504 : Box := ⟨2680, 3386, 500, 960⟩
private theorem t504 (m : Model template) : ¬ m.here 5 b504 :=
  via m 4 [b158, b180, b291, b293, b296, b297, b298, b299, b300, b301, b302, b303, b304, b305, b494, b495, b496, b503]
    (.cut true 960 (.cut false 2335 (.old 0) (.cut true 730 (.cut false 2505 (.cut true 610 (.cut false 2415 (.old 1) (.cut true 550 (.cut false 2455 (.old 2) .bad) (.cut false 2455 (.old 3) (.cut true 580 (.cut false 2475 (.cut true 560 .bad (.cut false 2465 (.old 4) .bad)) .bad) (.cut false 2475 (.cut true 590 (.cut false 2465 (.old 5) .bad) (.cut false 2465 (.old 6) .bad)) .bad))))) (.cut false 2415 (.old 7) (.cut true 670 (.cut false 2455 (.old 8) .bad) (.cut false 2455 (.old 9) .bad)))) .bad) (.cut false 2505 (.cut true 840 (.cut false 2415 (.old 10) (.cut true 780 (.cut false 2455 (.cut true 750 (.cut false 2435 (.old 11) .bad) (.cut false 2435 (.old 12) .bad)) .bad) (.cut false 2455 (.cut true 810 (.cut false 2435 (.old 13) (.cut true 790 .bad (.cut false 2445 (.cut true 800 .bad (.old 14)) .bad))) (.old 15)) .bad))) (.old 16)) .bad))) (.old 17))
    (by decide) (by decide) (by decide +kernel) (consKnown (t158 m) (consKnown (t180 m) (consKnown (t291 m) (consKnown (t293 m) (consKnown (t296 m) (consKnown (t297 m) (consKnown (t298 m) (consKnown (t299 m) (consKnown (t300 m) (consKnown (t301 m) (consKnown (t302 m) (consKnown (t303 m) (consKnown (t304 m) (consKnown (t305 m) (consKnown (t494 m) (consKnown (t495 m) (consKnown (t496 m) (consKnown (t503 m) nilKnown))))))))))))))))))

private def b505 : Box := ⟨1370, 1460, 670, 730⟩
private theorem t505 (m : Model template) : ¬ m.here 2 b505 :=
  via m 0 [b97, b101]
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 .bad (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 .bad .bad) (.cut false 540 (.cut true 1160 .bad (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad))) (.cut false 640 .bad .bad)) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 .bad .bad) (.cut false 520 (.old 0) (.cut true 1270 .bad (.old 1)))) (.cut false 560 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 550 .bad .bad))) (.cut true 1260 (.cut false 570 .bad .bad) (.cut false 570 .bad (.cut true 1270 .bad (.cut false 580 .bad .bad))))))) (.cut false 640 (.cut true 1240 (.cut false 610 .bad .bad) (.cut false 610 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 600 .bad .bad))) (.cut true 1260 (.cut false 620 .bad .bad) (.cut false 620 .bad (.cut true 1270 .bad (.cut false 630 .bad .bad)))))) (.cut true 1240 .bad (.cut false 660 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 650 .bad .bad))) (.cut true 1260 .bad (.cut false 670 .bad .bad))))))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t97 m) (consKnown (t101 m) nilKnown))

private def b506 : Box := ⟨1995, 2165, 1190, 1310⟩
private theorem t506 (m : Model template) : ¬ m.here 4 b506 :=
  via m 2 [b0, b105, b107, b108, b505, b41]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) (.cut true 550 .bad (.cut false 1410 (.old 1) .bad))) (.cut false 1370 (.old 2) (.cut true 670 (.cut false 1410 (.old 3) (.cut true 640 .bad .bad)) (.old 4)))) (.cut true 610 .bad .bad)) (.cut false 1460 (.old 5) .bad)) .bad) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t105 m) (consKnown (t107 m) (consKnown (t108 m) (consKnown (t505 m) (consKnown (t41 m) nilKnown))))))

private def b507 : Box := ⟨1410, 1430, 620, 640⟩
private theorem t507 (m : Model template) : ¬ m.here 2 b507 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 .bad (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) (.cut false 560 .bad (.cut true 1260 .bad (.cut false 570 .bad (.cut true 1270 .bad (.cut false 580 .bad .bad))))))) (.cut false 640 (.cut true 1240 (.cut false 610 .bad .bad) (.cut false 610 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 600 .bad .bad))) (.cut true 1260 .bad (.cut false 620 .bad (.cut true 1270 .bad (.cut false 630 .bad .bad)))))) .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b508 : Box := ⟨1410, 1430, 640, 670⟩
private theorem t508 (m : Model template) : ¬ m.here 2 b508 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 (.cut false 690 (.cut true 990 .bad (.cut false 590 (.cut true 1040 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 .bad .bad) (.cut false 540 (.cut true 1260 .bad (.cut false 520 .bad .bad)) (.cut false 560 .bad (.cut true 1260 .bad (.cut false 570 .bad .bad))))) (.cut false 640 (.cut true 1240 .bad (.cut false 610 .bad (.cut true 1260 .bad (.cut false 620 .bad .bad)))) (.cut true 1240 .bad (.cut false 660 .bad .bad))))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b509 : Box := ⟨1995, 2075, 1310, 1430⟩
private theorem t509 (m : Model template) : ¬ m.here 4 b509 :=
  via m 2 [b0, b91, b92, b105, b107, b108, b507, b508, b505, b41]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) (.cut true 550 (.cut false 1410 (.old 1) (.cut false 1430 (.old 2) (.cut true 520 .bad .bad))) (.cut false 1410 (.old 3) (.cut true 580 (.cut false 1430 (.cut true 560 .bad .bad) .bad) (.cut false 1430 (.cut true 590 .bad (.cut false 1420 (.cut true 600 .bad .bad) .bad)) (.cut false 1440 (.cut true 590 .bad .bad) .bad)))))) (.cut false 1370 (.old 4) (.cut true 670 (.cut false 1410 (.old 5) (.cut true 640 (.cut false 1430 (.cut true 620 .bad (.old 6)) .bad) (.cut false 1430 (.old 7) .bad))) (.old 8)))) (.cut true 610 (.cut false 1550 (.cut true 550 (.cut false 1500 (.cut true 520 .bad .bad) .bad) (.cut false 1500 (.cut true 580 .bad .bad) .bad)) (.cut true 550 .bad .bad)) (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 .bad .bad) .bad) .bad) .bad))) (.cut false 1460 (.old 9) .bad)) (.cut true 730 (.cut false 1820 (.cut true 610 (.cut false 1730 (.cut true 550 .bad .bad) .bad) .bad) .bad) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t91 m) (consKnown (t92 m) (consKnown (t105 m) (consKnown (t107 m) (consKnown (t108 m) (consKnown (t507 m) (consKnown (t508 m) (consKnown (t505 m) (consKnown (t41 m) nilKnown))))))))))

private def b510 : Box := ⟨1410, 1420, 600, 610⟩
private theorem t510 (m : Model template) : ¬ m.here 2 b510 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 (.cut false 690 (.cut true 990 .bad (.cut false 590 (.cut true 1040 .bad (.cut false 540 .bad .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 .bad (.cut false 520 .bad .bad)) (.cut false 560 .bad (.cut true 1260 .bad (.cut false 570 .bad (.cut true 1270 .bad (.cut false 580 .bad .bad))))))) (.cut false 640 (.cut true 1240 .bad (.cut false 610 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 600 .bad .bad))) .bad)) .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b511 : Box := ⟨1410, 1420, 610, 620⟩
private theorem t511 (m : Model template) : ¬ m.here 2 b511 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 (.cut false 690 (.cut true 990 .bad (.cut false 590 (.cut true 1040 .bad (.cut false 540 .bad .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1240 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 .bad (.cut false 520 .bad .bad)) (.cut false 560 .bad (.cut true 1260 .bad (.cut false 570 .bad .bad))))) (.cut false 640 (.cut true 1240 .bad (.cut false 610 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 600 .bad .bad))) .bad)) .bad))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b512 : Box := ⟨1430, 1440, 640, 670⟩
private theorem t512 (m : Model template) : ¬ m.here 2 b512 :=
  via m 0 []
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 .bad (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) (.cut false 640 .bad .bad)) (.cut false 590 (.cut true 1240 (.cut false 540 .bad (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 .bad .bad) (.cut false 520 .bad .bad)) (.cut false 560 .bad (.cut true 1260 .bad (.cut false 570 .bad (.cut true 1270 .bad (.cut false 580 .bad .bad))))))) (.cut false 640 (.cut true 1240 (.cut false 610 .bad .bad) (.cut false 610 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 600 .bad .bad))) (.cut true 1260 .bad (.cut false 620 .bad (.cut true 1270 .bad (.cut false 630 .bad .bad)))))) (.cut true 1240 .bad (.cut false 660 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 650 .bad .bad))) .bad))))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b513 : Box := ⟨2075, 2165, 1310, 1370⟩
private theorem t513 (m : Model template) : ¬ m.here 4 b513 :=
  via m 2 [b0, b91, b92, b105, b510, b107, b108, b511, b507, b508, b512, b505, b41]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) (.cut true 550 (.cut false 1410 (.old 1) (.cut false 1430 (.old 2) (.cut true 520 .bad .bad))) (.cut false 1410 (.old 3) (.cut true 580 (.cut false 1430 (.cut true 560 .bad .bad) .bad) (.cut false 1430 (.cut true 590 .bad (.cut false 1420 (.cut true 600 .bad (.old 4)) (.cut true 600 .bad .bad))) (.cut false 1440 (.cut true 590 .bad .bad) .bad)))))) (.cut false 1370 (.old 5) (.cut true 670 (.cut false 1410 (.old 6) (.cut true 640 (.cut false 1430 (.cut true 620 (.cut false 1420 (.old 7) .bad) (.old 8)) (.cut false 1440 (.cut true 620 .bad .bad) .bad)) (.cut false 1430 (.old 9) (.cut false 1440 (.old 10) (.cut true 650 .bad .bad))))) (.old 11)))) (.cut true 610 (.cut false 1550 (.cut true 550 .bad (.cut false 1500 (.cut true 580 .bad .bad) .bad)) (.cut true 550 .bad .bad)) (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 .bad .bad) .bad) .bad) .bad))) (.cut false 1460 (.old 12) .bad)) (.cut true 730 (.cut false 1820 (.cut true 610 .bad .bad) .bad) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t91 m) (consKnown (t92 m) (consKnown (t105 m) (consKnown (t510 m) (consKnown (t107 m) (consKnown (t108 m) (consKnown (t511 m) (consKnown (t507 m) (consKnown (t508 m) (consKnown (t512 m) (consKnown (t505 m) (consKnown (t41 m) nilKnown)))))))))))))

private def b514 : Box := ⟨2075, 2165, 1370, 1430⟩
private theorem t514 (m : Model template) : ¬ m.here 4 b514 :=
  via m 6 [b143]
    (.cut false 1721 (.cut true 1721 .bad (.cut false 1561 (.cut true 1871 .bad (.cut true 1951 .bad (.cut false 1481 (.cut true 1991 .bad (.cut false 1441 (.cut true 2011 .bad (.old 0)) .bad)) .bad))) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t143 m) nilKnown)

private def b515 : Box := ⟨2075, 2165, 1310, 1430⟩
private theorem t515 (m : Model template) : ¬ m.here 4 b515 :=
  merge m true 1370 (t513 m) (t514 m)

private def b516 : Box := ⟨1995, 2165, 1310, 1430⟩
private theorem t516 (m : Model template) : ¬ m.here 4 b516 :=
  merge m false 2075 (t509 m) (t515 m)

private def b517 : Box := ⟨1995, 2165, 1190, 1430⟩
private theorem t517 (m : Model template) : ¬ m.here 4 b517 :=
  merge m true 1310 (t506 m) (t516 m)

private def b518 : Box := ⟨2680, 3030, 960, 1411⟩
private theorem t518 (m : Model template) : ¬ m.here 5 b518 :=
  via m 4 [b158, b180, b299, b497, b517]
    (.cut true 960 (.cut false 2335 (.old 0) (.cut true 730 (.cut false 2505 (.cut true 610 (.cut false 2415 (.old 1) (.cut true 550 .bad .bad)) (.cut false 2415 (.old 2) (.cut true 670 .bad .bad))) (.cut true 610 (.cut false 2595 (.cut true 550 .bad .bad) (.cut true 550 .bad .bad)) .bad)) .bad)) (.cut false 2335 (.cut true 1190 (.cut false 2165 (.old 3) .bad) (.cut false 2165 (.old 4) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t158 m) (consKnown (t180 m) (consKnown (t299 m) (consKnown (t497 m) (consKnown (t517 m) nilKnown)))))

private def b519 : Box := ⟨2165, 2335, 960, 1070⟩
private theorem t519 (m : Model template) : ¬ m.here 4 b519 :=
  via m 2 [b40, b41, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 .bad .bad)) (.cut false 1460 (.old 1) .bad)) .bad) (.old 2))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t41 m) (consKnown (t157 m) nilKnown)))

private def b520 : Box := ⟨2165, 2245, 1070, 1190⟩
private theorem t520 (m : Model template) : ¬ m.here 4 b520 :=
  via m 2 [b0, b105, b107, b108, b505, b41, b345]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) (.cut true 550 .bad (.cut false 1410 (.old 1) .bad))) (.cut false 1370 (.old 2) (.cut true 670 (.cut false 1410 (.old 3) (.cut true 640 .bad .bad)) (.old 4)))) (.cut true 610 .bad .bad)) (.cut false 1460 (.old 5) .bad)) .bad) (.cut false 1640 (.cut true 1190 .bad (.cut false 1460 (.cut true 1300 .bad (.old 6)) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t105 m) (consKnown (t107 m) (consKnown (t108 m) (consKnown (t505 m) (consKnown (t41 m) (consKnown (t345 m) nilKnown)))))))

private def b521 : Box := ⟨2165, 2245, 1190, 1310⟩
private theorem t521 (m : Model template) : ¬ m.here 4 b521 :=
  via m 2 [b40, b187, b188, b189, b41, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 .bad (.cut false 1500 (.cut true 580 .bad .bad) .bad)) .bad) (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 (.cut false 1480 (.old 1) .bad) (.cut false 1480 (.old 2) .bad)) .bad) (.cut false 1500 (.cut true 700 (.cut false 1480 (.old 3) .bad) .bad) .bad)) .bad))) (.cut false 1460 (.old 4) .bad)) (.cut true 730 (.cut false 1820 (.cut true 610 .bad .bad) .bad) .bad)) (.old 5))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t187 m) (consKnown (t188 m) (consKnown (t189 m) (consKnown (t41 m) (consKnown (t157 m) nilKnown))))))

private def b522 : Box := ⟨2245, 2285, 1190, 1250⟩
private theorem t522 (m : Model template) : ¬ m.here 4 b522 :=
  via m 2 [b40, b187, b188, b189, b41, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 .bad (.cut false 1500 (.cut true 580 .bad .bad) .bad)) .bad) (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 (.cut false 1480 (.old 1) .bad) (.cut false 1480 (.old 2) .bad)) .bad) (.cut false 1500 (.cut true 700 (.cut false 1480 (.old 3) .bad) .bad) .bad)) .bad))) (.cut false 1460 (.old 4) .bad)) .bad) (.old 5))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t187 m) (consKnown (t188 m) (consKnown (t189 m) (consKnown (t41 m) (consKnown (t157 m) nilKnown))))))

private def b523 : Box := ⟨2245, 2285, 1250, 1310⟩
private theorem t523 (m : Model template) : ¬ m.here 4 b523 :=
  via m 6 [b162, b171, b173, b174, b88, b90]
    (.cut false 1721 (.cut true 1721 .bad (.cut false 1561 (.cut true 1871 (.cut false 1481 (.old 0) (.cut true 1791 .bad (.cut false 1521 (.cut true 1831 .bad (.cut false 1501 (.cut true 1851 (.cut false 1491 (.cut true 1841 .bad (.old 1)) .bad) (.old 2)) (.old 3))) .bad))) (.old 4)) (.cut true 1871 .bad (.old 5)))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t162 m) (consKnown (t171 m) (consKnown (t173 m) (consKnown (t174 m) (consKnown (t88 m) (consKnown (t90 m) nilKnown))))))

private def b524 : Box := ⟨1998, 2338, 2110, 2338⟩
private theorem t524 (m : Model template) : ¬ m.here 9 b524 :=
  via m 8 [b195]
    (.cut false 1880 (.cut true 2338 .bad (.cut false 1650 (.cut true 2508 .bad (.old 0)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t195 m) nilKnown)

private def b525 : Box := ⟨2408, 2418, 2270, 2280⟩
private theorem t525 (m : Model template) : ¬ m.here 9 b525 :=
  m.polygon 9 b525 2 (by decide +kernel)

private def b526 : Box := ⟨2165, 2335, 1310, 1430⟩
private theorem t526 (m : Model template) : ¬ m.here 4 b526 :=
  via m 9 [b524, b525, b439, b440, b311, b112, b113, b115, b116, b117]
    (.cut true 1880 .bad (.cut false 2338 (.cut true 2110 .bad (.old 0)) (.cut true 2110 .bad (.cut false 2508 (.cut true 2220 .bad (.cut false 2418 (.cut true 2280 (.cut false 2378 .bad (.cut true 2250 .bad (.cut false 2398 .bad (.cut true 2260 .bad (.cut false 2408 .bad (.cut true 2270 .bad (.old 1))))))) (.old 2)) (.cut true 2280 (.cut false 2458 (.cut true 2250 .bad (.cut false 2438 (.cut true 2260 .bad (.old 3)) (.old 4))) (.old 5)) (.old 6)))) (.cut true 2220 (.cut false 2588 (.cut true 2160 .bad (.cut false 2548 .bad (.old 7))) (.old 8)) (.old 9))))))
    (by decide) (by decide) (by decide +kernel) (consKnown (t524 m) (consKnown (t525 m) (consKnown (t439 m) (consKnown (t440 m) (consKnown (t311 m) (consKnown (t112 m) (consKnown (t113 m) (consKnown (t115 m) (consKnown (t116 m) (consKnown (t117 m) nilKnown))))))))))

private def b527 : Box := ⟨3030, 3210, 960, 1190⟩
private theorem t527 (m : Model template) : ¬ m.here 5 b527 :=
  via m 4 [b158, b180, b299, b497, b519, b520, b517, b521, b522, b523, b526]
    (.cut true 960 (.cut false 2335 (.old 0) (.cut true 730 (.cut false 2505 (.cut true 610 (.cut false 2415 (.old 1) .bad) (.cut false 2415 (.old 2) .bad)) .bad) .bad)) (.cut false 2335 (.cut true 1190 (.cut false 2165 (.old 3) (.cut true 1070 (.old 4) (.cut false 2245 (.old 5) .bad))) (.cut false 2165 (.old 6) (.cut true 1310 (.cut false 2245 (.old 7) (.cut true 1250 (.cut false 2285 (.old 8) .bad) (.cut false 2285 (.old 9) .bad))) (.old 10)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t158 m) (consKnown (t180 m) (consKnown (t299 m) (consKnown (t497 m) (consKnown (t519 m) (consKnown (t520 m) (consKnown (t517 m) (consKnown (t521 m) (consKnown (t522 m) (consKnown (t523 m) (consKnown (t526 m) nilKnown)))))))))))

private def b528 : Box := ⟨3210, 3386, 960, 1070⟩
private theorem t528 (m : Model template) : ¬ m.here 5 b528 :=
  via m 1 []
    (.cut false 3776 .bad (.cut true 890 (.cut false 3976 .bad (.cut true 690 (.cut false 4076 (.cut true 590 .bad .bad) (.cut true 590 (.cut false 4126 (.cut true 540 .bad (.cut false 4096 .bad .bad)) (.cut true 540 (.cut false 4146 .bad (.cut true 520 .bad (.cut false 4156 .bad .bad))) (.cut false 4146 .bad .bad))) (.cut false 4126 (.cut true 640 (.cut false 4096 .bad .bad) (.cut false 4096 .bad .bad)) (.cut true 640 (.cut false 4146 .bad .bad) (.cut false 4146 .bad .bad))))) (.cut false 4076 .bad (.cut true 790 (.cut false 4126 .bad (.cut true 740 (.cut false 4146 .bad .bad) (.cut false 4146 .bad .bad))) (.cut false 4126 .bad (.cut true 840 (.cut false 4146 .bad .bad) .bad)))))) (.cut false 3976 .bad (.cut true 1090 .bad (.cut false 4076 .bad (.cut true 1190 .bad (.cut false 4126 .bad (.cut true 1240 (.cut false 4146 .bad .bad) (.cut false 4146 .bad .bad)))))))))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b529 : Box := ⟨3210, 3300, 1070, 1130⟩
private theorem t529 (m : Model template) : ¬ m.here 5 b529 :=
  via m 1 []
    (.cut false 3776 .bad (.cut true 890 (.cut false 3976 .bad (.cut true 690 (.cut false 4076 (.cut true 590 .bad (.cut false 4026 .bad (.cut true 640 .bad .bad))) (.cut true 590 (.cut false 4126 (.cut true 540 .bad (.cut false 4096 .bad (.cut true 560 .bad (.cut false 4106 .bad .bad)))) (.cut true 540 (.cut false 4146 (.cut true 520 .bad .bad) (.cut true 520 (.cut false 4156 .bad (.cut false 4166 .bad .bad)) (.cut false 4156 .bad (.cut false 4166 .bad .bad)))) (.cut false 4146 (.cut true 560 (.cut false 4136 .bad .bad) .bad) (.cut true 560 (.cut false 4156 .bad .bad) (.cut false 4156 .bad .bad))))) (.cut false 4126 (.cut true 640 (.cut false 4096 .bad .bad) (.cut false 4096 .bad .bad)) (.cut true 640 (.cut false 4146 .bad .bad) (.cut false 4146 .bad .bad))))) (.cut false 4076 .bad (.cut true 790 (.cut false 4126 (.cut true 740 (.cut false 4096 .bad .bad) .bad) (.cut true 740 (.cut false 4146 .bad .bad) (.cut false 4146 .bad .bad))) (.cut false 4126 .bad (.cut true 840 (.cut false 4146 .bad .bad) (.cut false 4146 .bad .bad))))))) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b530 : Box := ⟨2245, 2335, 1070, 1130⟩
private theorem t530 (m : Model template) : ¬ m.here 4 b530 :=
  via m 2 [b40, b187, b188, b41, b157]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.old 0) (.cut true 610 (.cut false 1550 (.cut true 550 .bad .bad) .bad) (.cut false 1550 (.cut true 670 (.cut false 1500 (.cut true 640 (.cut false 1480 (.old 1) .bad) (.cut false 1480 (.old 2) .bad)) .bad) .bad) .bad))) (.cut false 1460 (.old 3) .bad)) .bad) (.old 4))
    (by decide) (by decide) (by decide +kernel) (consKnown (t40 m) (consKnown (t187 m) (consKnown (t188 m) (consKnown (t41 m) (consKnown (t157 m) nilKnown)))))

private def b531 : Box := ⟨1440, 1450, 650, 670⟩
private theorem t531 (m : Model template) : ¬ m.here 2 b531 :=
  via m 0 [b101]
    (.cut false 890 (.cut true 890 .bad (.cut true 1090 (.cut false 690 (.cut true 990 (.cut false 590 (.cut true 940 .bad (.cut false 540 .bad .bad)) .bad) (.cut false 590 (.cut true 1040 (.cut false 540 .bad .bad) (.cut false 540 .bad .bad)) .bad)) .bad) (.cut false 690 (.cut true 1190 (.cut false 590 (.cut true 1140 (.cut false 540 .bad .bad) (.cut false 540 .bad (.cut false 560 .bad .bad))) (.cut false 640 .bad .bad)) (.cut false 590 (.cut true 1240 (.cut false 540 (.cut true 1210 .bad (.cut false 520 .bad .bad)) (.cut false 560 .bad .bad)) (.cut false 540 (.cut true 1260 (.cut false 520 .bad .bad) (.cut false 520 .bad (.cut true 1270 .bad (.old 0)))) (.cut false 560 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 550 .bad .bad))) (.cut true 1260 (.cut false 570 .bad .bad) (.cut false 570 .bad (.cut true 1270 .bad (.cut false 580 .bad .bad))))))) (.cut false 640 (.cut true 1240 (.cut false 610 .bad .bad) (.cut false 610 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 600 .bad .bad))) (.cut true 1260 (.cut false 620 .bad .bad) (.cut false 620 .bad (.cut true 1270 .bad (.cut false 630 .bad .bad)))))) (.cut true 1240 .bad (.cut false 660 (.cut true 1260 .bad (.cut true 1270 .bad (.cut false 650 .bad .bad))) .bad))))) .bad))) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t101 m) nilKnown)

private def b532 : Box := ⟨2245, 2285, 1130, 1190⟩
private theorem t532 (m : Model template) : ¬ m.here 4 b532 :=
  via m 2 [b0, b91, b105, b107, b108, b511, b507, b508, b512, b531, b505, b41, b350, b324, b325, b345]
    (.cut true 960 (.cut false 1640 (.cut true 730 (.cut false 1460 (.cut true 610 (.cut false 1370 (.old 0) (.cut true 550 (.cut false 1410 (.old 1) .bad) (.cut false 1410 (.old 2) (.cut true 580 .bad (.cut false 1430 (.cut true 590 .bad (.cut false 1420 (.cut true 600 .bad .bad) .bad)) .bad))))) (.cut false 1370 (.old 3) (.cut true 670 (.cut false 1410 (.old 4) (.cut true 640 (.cut false 1430 (.cut true 620 (.cut false 1420 (.old 5) .bad) (.old 6)) (.cut false 1440 (.cut true 620 .bad .bad) .bad)) (.cut false 1430 (.old 7) (.cut false 1440 (.old 8) (.cut true 650 .bad (.cut false 1450 (.old 9) .bad)))))) (.old 10)))) (.cut true 610 (.cut false 1550 (.cut true 550 .bad .bad) .bad) (.cut false 1550 (.cut true 670 .bad .bad) .bad))) (.cut false 1460 (.old 11) .bad)) .bad) (.cut false 1640 (.cut true 1190 (.cut false 1460 (.cut true 1070 (.old 12) (.cut false 1370 (.old 13) .bad)) .bad) (.cut false 1460 (.cut true 1300 (.cut false 1370 (.old 14) .bad) (.old 15)) .bad)) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t0 m) (consKnown (t91 m) (consKnown (t105 m) (consKnown (t107 m) (consKnown (t108 m) (consKnown (t511 m) (consKnown (t507 m) (consKnown (t508 m) (consKnown (t512 m) (consKnown (t531 m) (consKnown (t505 m) (consKnown (t41 m) (consKnown (t350 m) (consKnown (t324 m) (consKnown (t325 m) (consKnown (t345 m) nilKnown))))))))))))))))

private def b533 : Box := ⟨3210, 3250, 1130, 1190⟩
private theorem t533 (m : Model template) : ¬ m.here 5 b533 :=
  via m 4 [b158, b180, b299, b302, b497, b519, b520, b530, b532, b517, b521, b522, b523, b526]
    (.cut true 960 (.cut false 2335 (.old 0) (.cut true 730 (.cut false 2505 (.cut true 610 (.cut false 2415 (.old 1) (.cut true 550 .bad .bad)) (.cut false 2415 (.old 2) (.cut true 670 (.cut false 2455 (.cut true 640 .bad .bad) .bad) .bad))) (.cut true 610 .bad .bad)) (.cut false 2505 (.cut true 840 (.cut false 2415 (.old 3) .bad) .bad) .bad))) (.cut false 2335 (.cut true 1190 (.cut false 2165 (.old 4) (.cut true 1070 (.old 5) (.cut false 2245 (.old 6) (.cut true 1130 (.old 7) (.cut false 2285 (.old 8) .bad))))) (.cut false 2165 (.old 9) (.cut true 1310 (.cut false 2245 (.old 10) (.cut true 1250 (.cut false 2285 (.old 11) .bad) (.cut false 2285 (.old 12) .bad))) (.old 13)))) .bad))
    (by decide) (by decide) (by decide +kernel) (consKnown (t158 m) (consKnown (t180 m) (consKnown (t299 m) (consKnown (t302 m) (consKnown (t497 m) (consKnown (t519 m) (consKnown (t520 m) (consKnown (t530 m) (consKnown (t532 m) (consKnown (t517 m) (consKnown (t521 m) (consKnown (t522 m) (consKnown (t523 m) (consKnown (t526 m) nilKnown))))))))))))))

private def b534 : Box := ⟨3250, 3300, 1130, 1190⟩
private theorem t534 (m : Model template) : ¬ m.here 5 b534 :=
  via m 1 []
    (.cut false 3776 .bad (.cut true 890 (.cut false 3976 (.cut true 690 .bad .bad) (.cut true 690 (.cut false 4076 (.cut true 590 .bad (.cut false 4026 .bad .bad)) (.cut true 590 (.cut false 4126 (.cut true 540 .bad (.cut false 4096 .bad .bad)) (.cut true 540 (.cut false 4146 .bad (.cut true 520 .bad .bad)) (.cut false 4146 .bad .bad))) (.cut false 4126 .bad .bad))) (.cut false 4076 .bad (.cut true 790 (.cut false 4126 .bad .bad) (.cut false 4126 .bad .bad))))) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b535 : Box := ⟨3210, 3300, 1130, 1190⟩
private theorem t535 (m : Model template) : ¬ m.here 5 b535 :=
  merge m false 3250 (t533 m) (t534 m)

private def b536 : Box := ⟨3210, 3300, 1070, 1190⟩
private theorem t536 (m : Model template) : ¬ m.here 5 b536 :=
  merge m true 1130 (t529 m) (t535 m)

private def b537 : Box := ⟨3300, 3386, 1070, 1190⟩
private theorem t537 (m : Model template) : ¬ m.here 5 b537 :=
  via m 1 []
    (.cut false 3776 .bad (.cut true 890 (.cut false 3976 .bad (.cut true 690 (.cut false 4076 (.cut true 590 .bad .bad) (.cut true 590 (.cut false 4126 .bad .bad) .bad)) (.cut false 4076 .bad .bad))) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b538 : Box := ⟨3210, 3386, 1070, 1190⟩
private theorem t538 (m : Model template) : ¬ m.here 5 b538 :=
  merge m false 3300 (t536 m) (t537 m)

private def b539 : Box := ⟨3210, 3386, 960, 1190⟩
private theorem t539 (m : Model template) : ¬ m.here 5 b539 :=
  merge m true 1070 (t528 m) (t538 m)

private def b540 : Box := ⟨3030, 3386, 960, 1190⟩
private theorem t540 (m : Model template) : ¬ m.here 5 b540 :=
  merge m false 3210 (t527 m) (t539 m)

private def b541 : Box := ⟨3030, 3210, 1190, 1411⟩
private theorem t541 (m : Model template) : ¬ m.here 5 b541 :=
  via m 9 [b306, b477, b493]
    (.cut true 1880 (.cut false 2338 (.old 0) (.cut true 1650 .bad (.cut false 2508 (.old 1) .bad))) (.old 2))
    (by decide) (by decide) (by decide +kernel) (consKnown (t306 m) (consKnown (t477 m) (consKnown (t493 m) nilKnown)))

private def b542 : Box := ⟨1411, 1481, 1561, 1641⟩
private theorem t542 (m : Model template) : ¬ m.here 6 b542 :=
  via m 3 [b42, b43, b52]
    (.cut false 960 (.cut true 1640 (.cut false 730 (.cut true 1460 (.cut false 610 (.cut true 1370 (.old 0) (.cut false 550 (.cut true 1410 (.old 1) (.cut false 520 (.old 2) .bad)) .bad)) .bad) .bad) .bad) (.cut false 730 (.cut true 1820 (.cut false 610 (.cut true 1730 .bad (.cut false 550 (.cut true 1770 (.cut false 520 (.cut true 1750 .bad (.cut false 510 .bad .bad)) .bad) (.cut false 520 (.cut true 1790 (.cut false 510 .bad .bad) (.cut true 1800 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) .bad)) .bad)) .bad) (.cut false 610 (.cut true 1910 (.cut false 550 (.cut true 1860 (.cut false 520 (.cut true 1840 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1840 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad))) (.cut false 520 (.cut true 1880 (.cut false 510 .bad .bad) (.cut true 1890 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) (.cut true 1880 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad)))) .bad) (.cut false 550 (.cut true 1950 (.cut false 520 (.cut true 1930 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad)) (.cut true 1930 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad))) (.cut false 520 (.cut true 1970 (.cut false 510 .bad .bad) (.cut true 1980 (.cut false 510 .bad .bad) (.cut false 510 .bad .bad))) (.cut true 1970 (.cut false 530 .bad .bad) (.cut false 530 .bad .bad)))) (.cut true 1950 (.cut false 580 (.cut true 1930 (.cut false 560 .bad .bad) (.cut false 560 .bad .bad)) .bad) (.cut false 580 (.cut true 1970 (.cut false 560 .bad .bad) (.cut false 560 .bad .bad)) .bad)))) .bad)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t42 m) (consKnown (t43 m) (consKnown (t52 m) nilKnown)))

private def b543 : Box := ⟨2338, 2418, 1430, 1540⟩
private theorem t543 (m : Model template) : ¬ m.here 9 b543 :=
  via m 6 [b223, b542, b194, b279]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) .bad) (.cut true 1641 (.cut false 1481 (.old 1) .bad) (.cut false 1481 (.old 2) .bad))) .bad) (.old 3)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t542 m) (consKnown (t194 m) (consKnown (t279 m) nilKnown))))

private def b544 : Box := ⟨2338, 2418, 1540, 1650⟩
private theorem t544 (m : Model template) : ¬ m.here 9 b544 :=
  via m 6 [b223, b542, b194, b162, b88]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) .bad) (.cut true 1641 (.cut false 1481 (.old 1) .bad) (.cut false 1481 (.old 2) .bad))) .bad) (.cut false 1561 (.cut true 1871 (.cut false 1481 (.old 3) .bad) (.old 4)) .bad)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t542 m) (consKnown (t194 m) (consKnown (t162 m) (consKnown (t88 m) nilKnown)))))

private def b545 : Box := ⟨3210, 3300, 1190, 1300⟩
private theorem t545 (m : Model template) : ¬ m.here 5 b545 :=
  via m 9 [b306, b543, b544, b477, b478, b493]
    (.cut true 1880 (.cut false 2338 (.old 0) (.cut true 1650 (.cut false 2508 (.cut true 1540 (.cut false 2418 (.old 1) .bad) (.cut false 2418 (.old 2) .bad)) .bad) (.cut false 2508 (.old 3) (.cut true 1760 .bad (.cut false 2588 (.old 4) .bad))))) (.old 5))
    (by decide) (by decide) (by decide +kernel) (consKnown (t306 m) (consKnown (t543 m) (consKnown (t544 m) (consKnown (t477 m) (consKnown (t478 m) (consKnown (t493 m) nilKnown))))))

private def b546 : Box := ⟨3300, 3386, 1190, 1300⟩
private theorem t546 (m : Model template) : ¬ m.here 5 b546 :=
  via m 1 []
    (.cut false 3776 .bad (.cut true 890 (.cut false 3976 (.cut true 690 (.cut false 3876 .bad (.cut true 590 .bad .bad)) .bad) (.cut true 690 (.cut false 4076 (.cut true 590 (.cut false 4026 .bad (.cut true 540 .bad .bad)) (.cut false 4026 (.cut true 640 .bad .bad) (.cut true 640 (.cut false 4046 .bad .bad) .bad))) (.cut true 590 (.cut false 4126 (.cut true 540 .bad (.cut false 4096 (.cut true 560 .bad .bad) (.cut true 560 .bad (.cut false 4106 .bad .bad)))) (.cut true 540 (.cut false 4146 (.cut true 520 .bad .bad) (.cut true 520 (.cut false 4156 .bad (.cut false 4166 (.cut true 510 .bad .bad) .bad)) (.cut false 4156 .bad .bad))) (.cut false 4146 .bad .bad))) (.cut false 4126 (.cut true 640 (.cut false 4096 .bad .bad) .bad) .bad))) (.cut false 4076 .bad .bad))) .bad))
    (by decide) (by decide) (by decide +kernel) nilKnown

private def b547 : Box := ⟨3210, 3386, 1190, 1300⟩
private theorem t547 (m : Model template) : ¬ m.here 5 b547 :=
  merge m false 3300 (t545 m) (t546 m)

private def b548 : Box := ⟨2418, 2458, 1540, 1590⟩
private theorem t548 (m : Model template) : ¬ m.here 9 b548 :=
  via m 6 [b223, b542, b194, b279]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) .bad) (.cut true 1641 (.cut false 1481 (.old 1) .bad) (.cut false 1481 (.old 2) .bad))) .bad) (.old 3)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t542 m) (consKnown (t194 m) (consKnown (t279 m) nilKnown))))

private def b549 : Box := ⟨2418, 2458, 1590, 1650⟩
private theorem t549 (m : Model template) : ¬ m.here 9 b549 :=
  via m 6 [b223, b224, b542, b194, b279]
    (.cut false 1721 (.cut true 1721 (.cut false 1561 (.cut true 1561 (.cut false 1481 (.old 0) (.cut true 1481 (.old 1) .bad)) (.cut true 1641 (.cut false 1481 (.old 2) .bad) (.cut false 1481 (.old 3) .bad))) .bad) (.old 4)) .bad)
    (by decide) (by decide) (by decide +kernel) (consKnown (t223 m) (consKnown (t224 m) (consKnown (t542 m) (consKnown (t194 m) (consKnown (t279 m) nilKnown)))))

private def b550 : Box := ⟨3210, 3386, 1300, 1411⟩
private theorem t550 (m : Model template) : ¬ m.here 5 b550 :=
  via m 9 [b306, b543, b544, b548, b549, b477, b478, b493]
    (.cut true 1880 (.cut false 2338 (.old 0) (.cut true 1650 (.cut false 2508 (.cut true 1540 (.cut false 2418 (.old 1) .bad) (.cut false 2418 (.old 2) (.cut true 1590 (.cut false 2458 (.old 3) .bad) (.cut false 2458 (.old 4) .bad)))) .bad) (.cut false 2508 (.old 5) (.cut true 1760 .bad (.cut false 2588 (.old 6) .bad))))) (.old 7))
    (by decide) (by decide) (by decide +kernel) (consKnown (t306 m) (consKnown (t543 m) (consKnown (t544 m) (consKnown (t548 m) (consKnown (t549 m) (consKnown (t477 m) (consKnown (t478 m) (consKnown (t493 m) nilKnown))))))))

private def b551 : Box := ⟨3210, 3386, 1190, 1411⟩
private theorem t551 (m : Model template) : ¬ m.here 5 b551 :=
  merge m true 1300 (t547 m) (t550 m)

private def b552 : Box := ⟨3030, 3386, 1190, 1411⟩
private theorem t552 (m : Model template) : ¬ m.here 5 b552 :=
  merge m false 3210 (t541 m) (t551 m)

private def b553 : Box := ⟨3030, 3386, 960, 1411⟩
private theorem t553 (m : Model template) : ¬ m.here 5 b553 :=
  merge m true 1190 (t540 m) (t552 m)

private def b554 : Box := ⟨2680, 3386, 960, 1411⟩
private theorem t554 (m : Model template) : ¬ m.here 5 b554 :=
  merge m false 3030 (t518 m) (t553 m)

private def b555 : Box := ⟨2680, 3386, 500, 1411⟩
private theorem t555 (m : Model template) : ¬ m.here 5 b555 :=
  merge m true 960 (t504 m) (t554 m)

theorem no_F2_model (m : Model template) : False :=
  t555 m (m.root 5 (by decide))

#print axioms no_F2_model
end F2.Trial

namespace F2.Geometry
open F2 F2.Trial Sq17.Propagation

def label (i : Fin 11) : Fin 24 := ![0,1,4,6,8,12,16,17,18,19,20] i

def InBox (u : Box) (x y : ℝ) : Prop :=
  u.x ≤ 1000*x ∧ 1000*x ≤ u.X ∧ u.y ≤ 1000*y ∧ 1000*y ≤ u.Y

theorem split_box (u : Box) (axis : Bool) (z : Nat) (x y : ℝ) (h : InBox u x y) :
    InBox (lo u axis z) x y ∨ InBox (hi u axis z) x y := by
  obtain ⟨a,b,c,d⟩ := h
  cases axis
  · rcases le_total (1000*x) (z : ℝ) with hh | hh
    · exact Or.inl ⟨a,hh,c,d⟩
    · exact Or.inr ⟨hh,b,c,d⟩
  · rcases le_total (1000*y) (z : ℝ) with hh | hh
    · exact Or.inl ⟨a,b,c,hh⟩
    · exact Or.inr ⟨a,b,hh,d⟩

def rectangleEdge (b : Box) (k : Fin 4) : Facet :=
  ![⟨-1,0,-(b.x:Int)⟩,⟨1,0,b.X⟩,⟨0,-1,-(b.y:Int)⟩,⟨0,1,b.Y⟩] k

def onVertices (i : Fin 11) (f : Facet) : Bool :=
  (Sq17.ExactCells.vertices (label i)).all fun p =>
    decide ((f.a : ℚ)*(1000*p.1)+(f.b : ℚ)*(1000*p.2) ≤ (f.c : ℚ))

private theorem checkEdges : ∀ i : Fin 11, ∀ j : Fin 4,
    onVertices i (rectangleEdge (rootBox i) j) = true := by decide +kernel
private theorem checkFacets : ∀ i : Fin 11, ∀ k : Fin 8,
    onVertices i (facetOf i k) = true := by decide +kernel

theorem onCell (i : Fin 11) (f : Facet) (hc : onVertices i f = true)
    (x y : ℝ) (hp : (x,y) ∈ Sq17.ExactCells.cell (label i)) :
    (f.a : ℝ)*(1000*x)+(f.b : ℝ)*(1000*y) ≤ (f.c : ℝ) := by
  let T := dotMap ((f.a:ℝ)*1000) ((f.b:ℝ)*1000)
  have sub : convexHull ℝ (realPoint '' {v | v ∈ Sq17.ExactCells.vertices (label i)}) ⊆
      {v | T v ≤ (f.c : ℝ)} := by
    apply convexHull_min _ (convex_halfSpace_le ⟨T.map_add,T.map_smul⟩ (f.c : ℝ))
    rintro _ ⟨p,hp,rfl⟩
    have hv := of_decide_eq_true (List.all_eq_true.mp hc p hp)
    change (f.a : ℚ)*(1000*p.1)+(f.b : ℚ)*(1000*p.2) ≤ (f.c : ℚ) at hv
    change (f.a:ℝ)*1000*(p.1:ℝ)+(f.b:ℝ)*1000*(p.2:ℝ) ≤ (f.c:ℝ)
    simp only [mul_assoc]
    exact_mod_cast hv
  have h := sub hp
  change (f.a:ℝ)*1000*x+(f.b:ℝ)*1000*y ≤ (f.c:ℝ) at h
  simpa only [mul_assoc] using h

theorem inRoot (i : Fin 11) (x y : ℝ) (hp : (x,y) ∈ Sq17.ExactCells.cell (label i)) :
    InBox (rootBox i) x y := by
  have h := fun k => onCell i _ (checkEdges i k) x y hp
  obtain ⟨h0,h1,h2,h3⟩ := And.intro (h 0) (And.intro (h 1) (And.intro (h 2) (h 3)))
  norm_num [rectangleEdge] at h0 h1 h2 h3
  exact ⟨h0,h1,h2,h3⟩

private theorem floorTerm (a : Int) (l u : Nat) (t : ℝ) (hl : l ≤ t) (hu : t ≤ u) :
    (a : ℝ)*((if 0 ≤ a then l else u : Nat) : ℝ) ≤ (a : ℝ)*t := by
  split
  next h => exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast h)
  next h => exact mul_le_mul_of_nonpos_left hu (by exact_mod_cast (le_of_lt (lt_of_not_ge h)))

theorem inside_facet (i : Fin 11) (x y : ℝ) (hp : (x,y) ∈ Sq17.ExactCells.cell (label i))
    (u : Box) (k : Nat) (hout : outside (facetOf i k) u = true) : ¬ InBox u x y := by
  intro h
  by_cases hk : k < 8
  · let f := facetOf i k
    have top := onCell i f (checkFacets i ⟨k,hk⟩) x y hp
    have low := of_decide_eq_true hout
    change f.c < f.a * ((if 0 ≤ f.a then u.x else u.X : Nat):Int)
               + f.b * ((if 0 ≤ f.b then u.y else u.Y : Nat):Int) at low
    have bad : (f.c:ℝ) < (f.a:ℝ)*((if 0 ≤ f.a then u.x else u.X : Nat):ℝ) +
                    (f.b:ℝ)*((if 0 ≤ f.b then u.y else u.Y : Nat):ℝ) := by exact_mod_cast low
    exact (not_lt_of_ge ((add_le_add (floorTerm _ _ _ _ h.1 h.2.1)
        (floorTerm _ _ _ _ h.2.2.1 h.2.2.2)).trans top)) bad
  · simp [outside,facetOf,hk] at hout

end F2.Geometry

namespace F2.Geometry
open F2 Sq17.WallCapacity

def Walls (x y a b : ℝ) : Prop :=
  |a|+|b| ≤ 2*x ∧ |a|+|b| ≤ 2*(4676/1000-x) ∧
  |a|+|b| ≤ 2*y ∧ |a|+|b| ≤ 2*(4676/1000-y)

private theorem subBound (u v : Nat) : (u:ℝ)-v ≤ (u-v:Nat) := by
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (show u ≤ (u-v)+v by omega)

private def denom (u : Box) : Nat :=
  min 1415 (2*min (min u.X (4676-u.x)) (min u.Y (4676-u.y)))

private theorem radius_bound (u : Box) {x y a b : ℝ} (hn : a^2+b^2=1)
    (w : Walls x y a b) (h : InBox u x y) : (radius u : ℝ)*(|a|+|b|) ≤ 500 := by
  have hsq : (|a|+|b|)^2 ≤ 2 := by nlinarith only [sq_abs a,sq_abs b,hn,sq_nonneg (|a|-|b|)]
  have hdiag : 1000*(|a|+|b|) ≤ 1415 := by
    by_contra! ht
    have hc := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1415) ht
    nlinarith only [hc,hsq]
  have sx := subBound 4676 u.x
  have sy := subBound 4676 u.y
  norm_num only [Nat.cast_ofNat] at sx sy
  have walls : 1000*(|a|+|b|) ≤ (denom u : ℝ) := by
    simp only [denom,Nat.cast_min,Nat.cast_mul,Nat.cast_ofNat]
    apply le_min hdiag
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
        mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
        mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min (le_min (by linarith only [w.1,h.2.1]) (by linarith only [w.2.1,h.1,sx]))
      (le_min (by linarith only [w.2.2.1,h.2.2.2]) (by linarith only [w.2.2.2,h.2.2.1,sy]))
  have div : (radius u:ℝ)*(denom u:ℝ) ≤ 500000 := by
    exact_mod_cast (Nat.div_mul_le_self 500000 (denom u))
  nlinarith only [div,mul_le_mul_of_nonneg_left walls (Nat.cast_nonneg (radius u) : (0:ℝ) ≤ _)]

private theorem support_box (u : Box) {x y a b c d : ℝ} (hn : a^2+b^2=1)
    (hd : c^2+d^2=1) (w : Walls x y a b) (h : InBox u x y) :
    (radius u:ℝ)*(|c|+|d|) ≤ 1000*squareSupport a b c d := by
  let U := c*a+d*b
  let V := d*a-c*b
  have ec : a*U+(-b)*V=c := by dsimp [U,V]; linear_combination c*hn
  have ed : b*U+a*V=d := by dsimp [U,V]; linear_combination d*hn
  have tc := abs_add_le (a*U) ((-b)*V)
  have td := abs_add_le (b*U) (a*V)
  rw [ec,abs_mul,abs_mul,abs_neg] at tc
  rw [ed,abs_mul,abs_mul] at td
  have prod : |c|+|d| ≤ (|a|+|b|)*(2*squareSupport a b c d) := by
    change |c|+|d| ≤ (|a|+|b|)*(2*((|U|+|V|)/2))
    linarith only [tc,td]
  have hs := squareSupport_ge_half a b c d hn hd
  have r := radius_bound u hn w h
  have prod' := mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg (radius u) : (0:ℝ) ≤ _)
  have scaled := mul_le_mul_of_nonneg_right r (show 0 ≤ 2*squareSupport a b c d by linarith)
  nlinarith only [prod',scaled]

private theorem gap_bound (l r L R : Nat) (x X : ℝ)
    (a : l ≤ 1000*x) (b : 1000*x ≤ r) (c : L ≤ 1000*X) (d : 1000*X ≤ R) :
    |1000*(X-x)| ≤ (max (r-L) (R-l) : Nat) := by
  have e : ((r-L:Nat):ℝ) ≤ (max (r-L) (R-l) : Nat) := by exact_mod_cast Nat.le_max_left (r-L) (R-l)
  have f : ((R-l:Nat):ℝ) ≤ (max (r-L) (R-l) : Nat) := by exact_mod_cast Nat.le_max_right (r-L) (R-l)
  exact abs_le.mpr ⟨by linarith only [b,c,subBound r L,e],by linarith only [a,d,subBound R l,f]⟩

private theorem cauchy_lower {p q A B C : ℝ} (h : p^2+q^2=1) (hc : 0 ≤ C)
    (hs : C ≤ p*A+q*B) : C*C ≤ A*A+B*B := by
  have id : (p*A+q*B)^2+(p*B-q*A)^2=A*A+B*B := by linear_combination (A*A+B*B)*h
  nlinarith only [id,sq_nonneg (p*B-q*A),mul_self_le_mul_self hc hs]

private theorem mixed_lower {p q : ℝ} (dx dy r : Nat) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : p^2+q^2=1) (hs : 500+(r:ℝ)*(p+q) ≤ p*dx+q*dy) :
    250000 ≤ (dx-r)*(dx-r)+(dy-r)*(dy-r) := by
  have hx := mul_le_mul_of_nonneg_left (subBound dx r) hp
  have hy := mul_le_mul_of_nonneg_left (subBound dy r) hq
  have h := cauchy_lower hn (by norm_num : (0:ℝ) ≤ 500)
    (show 500 ≤ p*(dx-r:Nat)+q*(dy-r:Nat) by linarith only [hs,hx,hy])
  norm_num only [show (500:ℝ)*500=250000 by norm_num] at h
  exact_mod_cast h

theorem pair_bound (u v : Box) (x y a b X Y A B : ℝ)
    (hn : a^2+b^2=1) (hN : A^2+B^2=1)
    (w : Walls x y a b) (W : Walls X Y A B)
    (inp : InBox u x y) (inq : InBox v X Y)
    (hd : Disjoint (interior (Sq17.sq x y a b)) (interior (Sq17.sq X Y A B))) :
    badPair u v = false := by
  obtain ⟨c,d,hm,sep⟩ := square_disjoint_unit_separator (x,y) (X,Y) a b A B hn hN hd
  let dx := max (u.X-v.x) (v.X-u.x)
  let dy := max (u.Y-v.y) (v.Y-u.y)
  have gx := gap_bound _ _ _ _ _ _ inp.1 inp.2.1 inq.1 inq.2.1
  have gy := gap_bound _ _ _ _ _ _ inp.2.2.1 inp.2.2.2 inq.2.2.1 inq.2.2.2
  have coord (s t g : ℝ) (h : |1000*t| ≤ g) : 1000*(s*t) ≤ |s| * g := by
    calc
      _ = s*(1000*t) := by ring
      _ ≤ |s*(1000*t)| := le_abs_self _
      _ = |s| * |1000*t| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg s)
  change squareSupport a b c d+squareSupport A B c d ≤ c*(X-x)+d*(Y-y) at sep
  have total : 1000*squareSupport a b c d+1000*squareSupport A B c d ≤ |c| * dx+|d| * dy := by
    linarith only [sep,coord c _ _ gx,coord d _ _ gy]
  have a0 := squareSupport_ge_half a b c d hn hm
  have b0 := squareSupport_ge_half A B c d hN hm
  have ar := support_box u hn hm w inp
  have br := support_box v hN hm W inq
  have hp := abs_nonneg c
  have hq := abs_nonneg d
  have norm : |c|^2+|d|^2=1 := by simpa only [sq_abs] using hm
  have hcircle := cauchy_lower norm (by norm_num : (0:ℝ) ≤ 1000)
    (show 1000 ≤ |c| * (dx:ℝ)+|d| * (dy:ℝ) by linarith only [total,a0,b0])
  have circle : 1000000 ≤ dx*dx+dy*dy := by exact_mod_cast hcircle
  have aMix := mixed_lower dx dy (radius u) hp hq norm (by linarith only [total,ar,b0])
  have bMix := mixed_lower dx dy (radius v) hp hq norm (by linarith only [total,br,a0])
  have xbox : (dx:ℝ) ≤ (max dx dy : Nat) := by exact_mod_cast Nat.le_max_left dx dy
  have ybox : (dy:ℝ) ≤ (max dx dy : Nat) := by exact_mod_cast Nat.le_max_right dx dy
  have sum : 0 < |c|+|d| := by
    by_contra! h
    have hc : |c|=0 := by linarith
    have hd' : |d|=0 := by linarith
    rw [hc,hd'] at norm
    norm_num at norm
  have mb : (radius u:ℝ)+(radius v:ℝ) ≤ (max dx dy : Nat) := by
    apply le_of_mul_le_mul_right (a := |c|+|d|)
    · nlinarith only [ar,br,total,mul_le_mul_of_nonneg_left xbox hp,mul_le_mul_of_nonneg_left ybox hq]
    · exact sum
  have box : radius u+radius v ≤ max dx dy := by exact_mod_cast mb
  change decide (_ ∨ _ ∨ _ ∨ _) = false
  apply decide_eq_false
  exact fun h => h.elim (not_lt_of_ge circle) (fun h' => h'.elim (not_lt_of_ge box)
    (fun h'' => h''.elim (not_lt_of_ge aMix) (not_lt_of_ge bMix)))

end F2.Geometry

namespace F2.Geometry
open F2 F2.Trial

/-- All eleven indicated closed template cells cannot simultaneously receive
distinct unit squares in the 4.676 container. Boundaries may touch. -/
theorem forbidden_F2 (x y a b : Fin 11 → ℝ)
    (unit : ∀ i, a i^2+b i^2=1)
    (walls : ∀ i, Walls (x i) (y i) (a i) (b i))
    (centers : ∀ i, (x i,y i) ∈ Sq17.ExactCells.cell (label i))
    (separated : ∀ i j, i ≠ j →
      Disjoint (interior (Sq17.sq (x i) (y i) (a i) (b i)))
        (interior (Sq17.sq (x j) (y j) (a j) (b j)))) : False := by
  apply no_F2_model
  let here := fun (i : Nat) (u : Box) => ∃ h : i<11, InBox u (x ⟨i,h⟩) (y ⟨i,h⟩)
  refine {here := here, root := ?_, split := ?_, polygon := ?_, pair := ?_}
  · intro i h
    exact ⟨h,inRoot ⟨i,h⟩ _ _ (centers _)⟩
  · rintro j v axis z ⟨h,hv⟩
    rcases split_box v axis z _ _ hv with l | r
    · exact Or.inl ⟨h,l⟩
    · exact Or.inr ⟨h,r⟩
  · rintro i u k hout ⟨h,hv⟩
    exact inside_facet ⟨i,h⟩ _ _ (centers _) u k hout hv
  · rintro i j u v hne hbad ⟨hi,hu⟩ ⟨hj,hv⟩
    let I : Fin 11 := ⟨i,hi⟩
    let J : Fin 11 := ⟨j,hj⟩
    have ne : I ≠ J := fun eq => hne (congrArg Fin.val eq)
    have h := pair_bound u v _ _ _ _ _ _ _ _ (unit I) (unit J) (walls I) (walls J)
      hu hv (separated I J ne)
    simp [h] at hbad

/-- Uses exactly the wall inequalities and open interiors of the desk, with
an arbitrary choice of eleven distinct square indices among its seventeen. -/
theorem forbidden_F2_at_desk (x y a b : Fin 17 → ℝ)
    (bounds : ∀ i, a i^2+b i^2=1 ∧ |a i|+|b i| ≤ 2*x i ∧
      |a i|+|b i| ≤ 2*((467553/100000:ℝ)-x i) ∧ |a i|+|b i| ≤ 2*y i ∧
      |a i|+|b i| ≤ 2*((467553/100000:ℝ)-y i))
    (sep : ∀ i j, i ≠ j → ∀ X Y, DeskCellBridge.strictPoint (x i) (y i) (a i) (b i) X Y →
      ¬DeskCellBridge.strictPoint (x j) (y j) (a j) (b j) X Y)
    (who : Fin 11 → Fin 17) (inj : Function.Injective who)
    (cells : ∀ i, (x (who i),y (who i)) ∈ Sq17.ExactCells.cell (label i)) : False := by
  obtain ⟨units,_,dis⟩ := DeskCellBridge.to_geometric_input _ x y a b bounds sep
  apply forbidden_F2 (x ∘ who) (y ∘ who) (a ∘ who) (b ∘ who) (fun i => units _) _ cells
  · exact fun i j h => dis (who i) (who j) (fun e => h (inj e))
  · intro i
    obtain ⟨_,l,r,d,u⟩ := bounds (who i)
    exact ⟨l,by dsimp; linarith only [r],d,by dsimp; linarith only [u]⟩

#print axioms forbidden_F2
#print axioms forbidden_F2_at_desk
end F2.Geometry
