import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Project two consecutive true separations back onto the last square's
axis, while the middle square rotates independently. The signed transverse
coordinates add when both separations use the middle normal. -/
namespace TwoStepSupport

private theorem signed_lower (h q K : ℝ) (bound : |q| ≤ K) :
    -(|h| * K) ≤ h*q := by
  have le := mul_le_mul_of_nonneg_left bound (abs_nonneg h)
  rw [← abs_mul] at le
  linarith only [le, neg_abs_le (h*q)]

/-- C and h are the relative cosine and sine. The first square has
support at least C*r+g*h on the middle normal, and support r on the last
normal. The second separation may use either normal. -/
theorem two_steps (C h g r u₁ u₂ f₁ f₂ : ℝ) (pos : 0 < C) (cap : C ≤ 1)
    (first : C*r + g*h + 1/2 ≤ C*u₁ + h*f₁)
    (last : (1+C+|h|)/2 ≤ C*u₂ + h*f₂ ∨ (1+C+|h|)/2 ≤ u₂)
    (joint : |g-(f₁+f₂)| ≤ 1/2) (one : |g-f₁| ≤ C/2) :
    r+3/2 ≤ u₁+u₂ := by
  apply (mul_le_mul_iff_right₀ pos).mp
  rcases last with middle | anchor
  · have sign := signed_lower h (g-(f₁+f₂)) (1/2) joint
    nlinarith only [first, middle, sign, cap]
  · have sign := signed_lower h (g-f₁) (C/2) one
    have second := mul_le_mul_of_nonneg_left anchor pos.le
    nlinarith only [first, second, sign, sq_nonneg (1-C)]

#print axioms two_steps
end TwoStepSupport
