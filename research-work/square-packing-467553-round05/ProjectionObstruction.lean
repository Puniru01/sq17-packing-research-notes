import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A directed chain of five unit squares, supported at one end by a
sixth square below it. The common oblique axis is (s,-c). Directions
of the individual squares are unrestricted. -/

namespace ProjectionObstruction

structure Pose where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  unit : a^2 + b^2 = 1

/-- Projection half-widths on either coordinate axis, and on the chosen axis. -/
noncomputable def m (p : Pose) : ℝ := (|p.a| + |p.b|) / 2
noncomputable def r (p : Pose) (s c : ℝ) : ℝ := (|p.a*s - p.b*c| + |-(p.b*s) - p.a*c|) / 2
def u (p : Pose) (s c : ℝ) : ℝ := s*p.x - c*p.y

def Fits (L : ℝ) (p : Pose) : Prop :=
  m p ≤ p.x ∧ p.x ≤ L-m p ∧ m p ≤ p.y ∧ p.y ≤ L-m p

/-- Successive projection intervals may overlap by at most ε. -/
def Before (s c ε : ℝ) (p q : Pose) : Prop :=
  u p s c + r p s c ≤ u q s c - r q s c + ε

private theorem width_ge_one {a b : ℝ} (norm : a^2 + b^2 = 1) :
    1 ≤ |a| + |b| := by
  have hs : 1 ≤ (|a| + |b|)^2 := by
    nlinarith only [sq_abs a, sq_abs b, norm, mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  by_contra! h
  have hp : 0 < 1 + (|a| + |b|) := by linarith only [abs_nonneg a, abs_nonneg b]
  nlinarith only [hs, mul_pos (sub_pos.mpr h) hp]

theorem coordinate_width (p : Pose) : 1 ≤ 2*m p := by
  unfold m
  linarith only [width_ge_one p.unit]

theorem oblique_width (p : Pose) {s c : ℝ} (norm : s^2+c^2=1) : 1 ≤ 2*r p s c := by
  have h : (p.a*s-p.b*c)^2 + (-(p.b*s)-p.a*c)^2 = 1 := by
    calc
      _ = (p.a^2+p.b^2)*(s^2+c^2) := by ring
      _ = 1 := by rw [p.unit, norm]; ring
  unfold r
  linarith only [width_ge_one h]

/-- Width in each of the two square-adapted axes recovers a bound on s+c
through the inverse orthogonal coordinate change. -/
theorem endpoint_width (p : Pose) {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    s+c ≤ (s+c)*m p+r p s c := by
  let U := p.a*s-p.b*c
  let V := -(p.b*s)-p.a*c
  let M := |p.a|+|p.b|
  let R := |U|+|V|
  have recS : p.a*U + (-p.b)*V = s := by
    calc
      _ = (p.a^2+p.b^2)*s := by dsimp [U, V]; ring
      _ = s := by rw [p.unit, one_mul]
  have recC : p.b*U + p.a*V = -c := by
    calc
      _ = (p.a^2+p.b^2)*(-c) := by dsimp [U, V]; ring
      _ = -c := by rw [p.unit, one_mul]
  have sBound := abs_add_le (p.a*U) ((-p.b)*V)
  have cBound := abs_add_le (p.b*U) (p.a*V)
  rw [recS, abs_of_nonneg hs, abs_mul, abs_mul, abs_neg] at sBound
  rw [recC, abs_neg, abs_of_nonneg hc, abs_mul, abs_mul] at cBound
  have product : s+c ≤ M*R := by dsimp [M, R]; linarith only [sBound, cBound]
  have positive : 0 < M := by
    have h : 1 ≤ M := width_ge_one p.unit
    linarith
  have total : 0 ≤ ((s+c)*M+R-2*(s+c))*M := by
    nlinarith only [product, mul_nonneg (add_nonneg hs hc) (sq_nonneg (M-1))]
  have lower : 0 ≤ (s+c)*M+R-2*(s+c) := nonneg_of_mul_nonneg_left total positive
  change s+c ≤ (s+c)*(M/2)+R/2
  linarith only [lower]

/-- A common oblique separating axis along A,D,E,F,C and vertical
separation of B below C, with a uniform allowance ε in all five tests. -/
theorem chain_with_tolerance (A D E F C B : Pose) (s c L ε : ℝ)
    (hs : 0 ≤ s) (hc : 0 ≤ c) (norm : s^2+c^2=1)
    (wallA : Fits L A) (wallC : Fits L C) (bottomB : m B ≤ B.y)
    (AD : Before s c ε A D) (DE : Before s c ε D E)
    (EF : Before s c ε E F) (FC : Before s c ε F C)
    (BC : B.y+m B ≤ C.y-m C+ε) :
    3+c+2*(s+c) ≤ (s+c)*L + (4+c)*ε := by
  have xGap : C.x-A.x ≤ L-m A-m C := by
    linarith only [wallA.1, wallC.2.1]
  have yGap : A.y-C.y ≤ L-m A-m C-2*m B+ε := by
    linarith only [wallA.2.2.2, bottomB, BC]
  have projGap : u C s c-u A s c ≤ (s+c)*L-(s+c)*(m A+m C)-c*(2*m B)+c*ε := by
    unfold u
    nlinarith only [mul_le_mul_of_nonneg_left xGap hs, mul_le_mul_of_nonneg_left yGap hc]
  have chain : r A s c + 2*r D s c + 2*r E s c + 2*r F s c + r C s c
      ≤ u C s c-u A s c+4*ε := by
    unfold Before at AD DE EF FC
    linarith only [AD, DE, EF, FC]
  have bBound := mul_le_mul_of_nonneg_left (coordinate_width B) hc
  nlinarith only [projGap, chain, endpoint_width A hs hc, endpoint_width C hs hc,
    oblique_width D norm, oblique_width E norm, oblique_width F norm, bBound]

theorem chain_exact (A D E F C B : Pose) (s c L : ℝ)
    (hs : 0 ≤ s) (hc : 0 ≤ c) (norm : s^2+c^2=1)
    (wallA : Fits L A) (wallC : Fits L C) (bottomB : m B ≤ B.y)
    (AD : Before s c 0 A D) (DE : Before s c 0 D E)
    (EF : Before s c 0 E F) (FC : Before s c 0 F C)
    (BC : B.y+m B ≤ C.y-m C) :
    3+c+2*(s+c) ≤ (s+c)*L := by
  simpa using chain_with_tolerance A D E F C B s c L 0 hs hc norm wallA wallC bottomB
    AD DE EF FC (by simpa using BC)

#print axioms chain_with_tolerance
#print axioms chain_exact

end ProjectionObstruction
