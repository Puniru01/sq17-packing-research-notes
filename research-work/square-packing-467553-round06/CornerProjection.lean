import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Center elimination for the upper right square, with closed wall bounds
and weak projected separations. The parameter L is not rounded. -/

namespace CornerProjection

abbrev Centers := Fin 17 → ℝ × ℝ
def dotAt (P : Centers) (c s : ℝ) (i : Fin 17) := c*(P i).1+s*(P i).2

noncomputable def xFloor (L c s : ℝ) := 1/2+(2+c*s+3*s-s*L)/c
noncomputable def yFloor (L c s : ℝ) := 3/2+(2+3*c-c*L)/s

/-- Lower support chains reaching squares 14, 16 and 11. -/
structure LowerChains (P : Centers) (L c s : ℝ) : Prop where
  x0 : 1/2 ≤ (P 0).1
  y0 : 1/2 ≤ (P 0).2
  y1 : 1/2 ≤ (P 1).2
  x2 : 1/2 ≤ (P 2).1
  x8 : (c+s)/2 ≤ (P 8).1
  y14 : (P 14).2 ≤ L-1/2
  x16 : (P 16).1 ≤ L-1/2
  east01 : (P 0).1+1 ≤ (P 1).1
  north02 : (P 0).2+1 ≤ (P 2).2
  north28 : (P 2).2+(1+c+s)/2 ≤ (P 8).2
  dir89 : dotAt P c s 8+1 ≤ dotAt P c s 9
  dir914 : dotAt P c s 9+(1+c+s)/2 ≤ dotAt P c s 14
  dir210 : dotAt P c s 2+(1+c+s)/2 ≤ dotAt P c s 10
  dir1011 : dotAt P c s 10+1 ≤ dotAt P c s 11
  dir112 : dotAt P c s 1+(1+c+s)/2 ≤ dotAt P c s 12
  dir1213 : dotAt P c s 12+1 ≤ dotAt P c s 13
  dir1316 : dotAt P c s 13+(1+c+s)/2 ≤ dotAt P c s 16

theorem center_floors (P : Centers) (L c s : ℝ) (hc : 0<c) (hs : 0<s)
    (unit : c^2+s^2=1) (h : LowerChains P L c s) :
    xFloor L c s ≤ (P 14).1 ∧ yFloor L c s ≤ (P 16).2 ∧
      3/2+c+2*s ≤ dotAt P c s 11 := by
  have y2 : 3/2 ≤ (P 2).2 := by linarith only [h.y0, h.north02]
  have x1 : 3/2 ≤ (P 1).1 := by linarith only [h.x0, h.east01]
  have y8 : 2+(c+s)/2 ≤ (P 8).2 := by linarith only [y2, h.north28]
  have low8 : 1/2+c*s+2*s ≤ dotAt P c s 8 := by
    unfold dotAt
    nlinarith only [mul_le_mul_of_nonneg_left h.x8 hc.le,
      mul_le_mul_of_nonneg_left y8 hs.le, unit]
  have low1 : (3*c+s)/2 ≤ dotAt P c s 1 := by
    unfold dotAt
    linarith only [mul_le_mul_of_nonneg_left x1 hc.le,
      mul_le_mul_of_nonneg_left h.y1 hs.le]
  have low2 : (c+3*s)/2 ≤ dotAt P c s 2 := by
    unfold dotAt
    linarith only [mul_le_mul_of_nonneg_left h.x2 hc.le,
      mul_le_mul_of_nonneg_left y2 hs.le]
  have to14 : 2+c*s+2*s+(c+s)/2 ≤ dotAt P c s 14 := by
    linarith only [low8, h.dir89, h.dir914]
  have to16 : 2+(5*c+3*s)/2 ≤ dotAt P c s 16 := by
    linarith only [low1, h.dir112, h.dir1213, h.dir1316]
  unfold dotAt at to14 to16
  refine ⟨?_, ?_, ?_⟩
  · unfold xFloor
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hc]
    nlinarith only [to14, mul_le_mul_of_nonneg_left h.y14 hs.le]
  · unfold yFloor
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hs]
    nlinarith only [to16, mul_le_mul_of_nonneg_left h.x16 hc.le]
  · linarith only [low2, h.dir210, h.dir1011]

noncomputable def residualA (L c s d e : ℝ) :=
  d*(L-3/2-xFloor L c s)+e*(L-3/2-yFloor L c s)-1
noncomputable def residualB (L c s d e : ℝ) :=
  (c*d-s*e)*(d*(L-1)-e*(yFloor L c s+1/2)-1) +
  (c*e+s*d)*((d+e)*(L-1)-1) - (2+c+2*s)

/-- At a large second angle only these two red-axis separations are needed. -/
theorem rightA (P : Centers) (L c s d e : ℝ) (hc : 0<c) (hs : 0<s)
    (hd : 0≤d) (he : 0≤e) (unit : c^2+s^2=1) (h : LowerChains P L c s)
    (a : dotAt P d (-e) 14+(1+d+e)/2 ≤ dotAt P d (-e) 15)
    (b : dotAt P d (-e) 15+(1+d+e)/2 ≤ dotAt P d (-e) 16) :
    0 ≤ residualA L c s d e := by
  obtain ⟨hx, hy, _⟩ := center_floors P L c s hc hs unit h
  unfold dotAt at a b
  unfold residualA
  nlinarith only [a,b,mul_le_mul_of_nonneg_left hx hd,mul_le_mul_of_nonneg_left hy he,
    mul_le_mul_of_nonneg_left h.y14 he,mul_le_mul_of_nonneg_left h.x16 hd]

/-- The other red-angle range uses the oblique support of square 11
and two adjacent supports at the upper and right walls. -/
theorem rightB (P : Centers) (L c s d e : ℝ) (hc : 0<c) (hs : 0<s)
    (hd : 0≤d) (he : 0≤e) (unit : c^2+s^2=1) (redUnit : d^2+e^2=1)
    (hk : 0≤c*d-s*e) (h : LowerChains P L c s)
    (x7 : (P 7).1 ≤ L-1/2) (y7 : (P 7).2 ≤ L-1/2)
    (rs : dotAt P d (-e) 15+(1+d+e)/2 ≤ dotAt P d (-e) 16)
    (rt : dotAt P e d 15+(1+d+e)/2 ≤ dotAt P e d 7)
    (vr : dotAt P c s 11+(1+(c*d-s*e)+(c*e+s*d))/2 ≤ dotAt P c s 15) :
    0 ≤ residualB L c s d e := by
  obtain ⟨_, hy, hw⟩ := center_floors P L c s hc hs unit h
  have hl : 0≤c*e+s*d := add_nonneg (mul_nonneg hc.le he) (mul_nonneg hs.le hd)
  have up : dotAt P d (-e) 15 ≤ d*(L-1)-e*(yFloor L c s+1/2)-1/2 := by
    unfold dotAt at rs ⊢
    nlinarith only [rs, mul_le_mul_of_nonneg_left hy he,
      mul_le_mul_of_nonneg_left h.x16 hd]
  have top : dotAt P e d 15 ≤ (d+e)*(L-1)-1/2 := by
    unfold dotAt at rt ⊢
    nlinarith only [rt, mul_le_mul_of_nonneg_left x7 he, mul_le_mul_of_nonneg_left y7 hd]
  have orth : (c*d-s*e)*dotAt P d (-e) 15+(c*e+s*d)*dotAt P e d 15 =
      dotAt P c s 15 := by
    unfold dotAt
    calc
      _ = (d^2+e^2)*(c*(P 15).1+s*(P 15).2) := by ring
      _ = _ := by rw [redUnit, one_mul]
  unfold residualB
  nlinarith only [mul_le_mul_of_nonneg_left up hk, mul_le_mul_of_nonneg_left top hl,
    orth, vr, hw]

#print axioms rightA
#print axioms rightB
end CornerProjection
