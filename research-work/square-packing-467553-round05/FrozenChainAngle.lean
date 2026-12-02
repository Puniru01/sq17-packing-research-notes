import ProjectionObstruction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The range of directed separators ruled out at the exact frozen side. -/

namespace FrozenChainAngle
open ProjectionObstruction

noncomputable def bound : ℝ := 3620439 / 10000000
noncomputable def side : ℝ := 467553 / 100000
noncomputable def slack : ℝ := 14 / 1000000000
noncomputable def s (t : ℝ) := 2*t / (1+t^2)
noncomputable def c (t : ℝ) := (1-t^2) / (1+t^2)

theorem deficit (t : ℝ) (hb : t ≤ bound) :
    (s t+c t)*side + (4+c t)*slack < 3+c t+2*(s t+c t) := by
  have denom : 0 < 1+t^2 := by positivity
  have hsin : s t*(1+t^2)=2*t := div_mul_cancel₀ _ denom.ne'
  have hcos : c t*(1+t^2)=1-t^2 := div_mul_cancel₀ _ denom.ne'
  let p (z : ℝ) := (6-5*slack-side)+(4-2*side)*z+(side-3*slack)*z^2
  have endpoint : 0 < p bound := by norm_num [p, bound, side, slack]
  have bracket : 0 ≤ 2*side-4-(side-3*slack)*(bound+t) := by
    dsimp [bound, side, slack] at hb ⊢
    linarith
  have poly : 0 < p t := by
    have h := mul_nonneg (sub_nonneg.mpr hb) bracket
    dsimp [p] at endpoint ⊢
    nlinarith only [endpoint, h]
  have clear : ((3+c t+2*(s t+c t))-((s t+c t)*side + (4+c t)*slack))*(1+t^2) = p t := by
    dsimp [p]
    linear_combination (3-side-slack)*hcos + (2-side)*hsin
  exact sub_pos.mp ((mul_pos_iff_of_pos_right denom).mp (clear.symm ▸ poly))

/-- Error allowance applies separately to each of the five ordered pairs.
All six unit squares may have different orientations. -/
theorem impossible (A D E F C B : Pose) (t : ℝ) (ht : 0 ≤ t) (hb : t ≤ bound)
    (wallA : Fits side A) (wallC : Fits side C) (bottomB : m B ≤ B.y)
    (AD : Before (s t) (c t) slack A D) (DE : Before (s t) (c t) slack D E)
    (EF : Before (s t) (c t) slack E F) (FC : Before (s t) (c t) slack F C)
    (BC : B.y+m B ≤ C.y-m C+slack) : False := by
  have denom : 0 < 1+t^2 := by positivity
  have hs : 0 ≤ s t := div_nonneg (by positivity) denom.le
  have hc : 0 ≤ c t := by
    apply div_nonneg ?_ denom.le
    have t1 : t ≤ 1 := le_trans hb (by norm_num [bound])
    nlinarith only [mul_nonneg (sub_nonneg.mpr t1) (show 0 ≤ 1+t by linarith)]
  have norm : (s t)^2 + (c t)^2 = 1 := by
    unfold s c
    field_simp
    ring
  exact (deficit t hb).not_ge
    (chain_with_tolerance A D E F C B (s t) (c t) side slack hs hc norm
      wallA wallC bottomB AD DE EF FC BC)

#print axioms impossible
end FrozenChainAngle
