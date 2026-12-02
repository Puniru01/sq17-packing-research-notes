import UpperCornerAngles
import UpperCornerExactBasis
import UpperCornerExactData
import Mathlib.Tactic.LinearCombination

/-! Exact comparison principle for the two upper-right inequalities. -/
namespace UpperCornerExactCore
open UpperCornerAngles UpperCornerExactBasis UpperCornerExactData
noncomputable section

def canon (t : ℝ) := (6+4*t)/(1+2*t-t*t)
def xa (t : ℝ) := (1000*t-362)/53
def ya (b : ℝ) := (10000*b-3309)/6691
def yb (b : ℝ) := 1-1000*b/331
def lowerL : ℝ := 467553/100000
def upperL : ℝ := 467554/100000
def zl (L : ℝ) := (L-lowerL)*100000

def board (n m : ℕ) (lo hi : List (List ℤ)) (L x y : ℝ) :=
  blend (zl L) (surface n m (atR lo) x y) (surface n m (atR hi) x y)

private theorem compare_board (n m : ℕ) (lo hi : List (List ℤ))
    (hlo : Ordered n m lo) (hhi : Ordered n m hi) (cross : Gap n m hi lo)
    {L K x X y Y : ℝ} (hLK : L < K) (hK0 : lowerL ≤ K) (hK1 : K ≤ upperL)
    (hx : 0 ≤ x) (hX : X ≤ 1) (hxX : x ≤ X)
    (hy : 0 ≤ y) (hY : Y ≤ 1) (hyY : y ≤ Y) :
    board n m lo hi K x y < board n m lo hi L X Y := by
  have z0 : 0 ≤ zl K := by unfold zl; linarith
  have z1 : zl K ≤ 1 := by unfold zl lowerL upperL at *; linarith
  have dz : 0 < zl K-zl L := by unfold zl; linarith
  have hl := ordered_surface n m lo hlo hx hxX hX hy hyY hY
  have hh := ordered_surface n m hi hhi hx hxX hX hy hyY hY
  have hgap := gap_surface n m hi lo cross (le_trans hx hxX) hX (le_trans hy hyY) hY
  have dd : 0 < surface n m (atR lo) X Y-surface n m (atR hi) X Y := by linarith only [hgap]
  have mono : board n m lo hi K x y ≤ board n m lo hi K X Y := by
    exact add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr z1))
      (mul_le_mul_of_nonneg_left hh z0)
  apply lt_of_le_of_lt mono
  unfold board blend
  nlinarith only [mul_pos dz dd]

def da (t b : ℝ) := (1+b*b)*(1-t*t)*(1+t*t)*(2*t)
def db (t b : ℝ) := (1+t*t)*(1+b*b)^2*(2*t)
def na (L t b : ℝ) :=
  let H := 1+t*t
  let C := 1-t*t
  let U := 2*t
  let V := 1+b*b
  let D := 1-b*b
  let E := 2*b
  D*((L-2)*C*H-2*H*H-C*U-(3-L)*U*H)*U+
    E*((L-3)*U-2*H-(3-L)*C)*C*H-V*C*H*U
def nb (L t b : ℝ) :=
  let H := 1+t*t
  let C := 1-t*t
  let U := 2*t
  let V := 1+b*b
  let D := 1-b*b
  let E := 2*b
  (C*D-U*E)*((D*(L-1)-2*E-V)*U-E*(2*H+(3-L)*C))+
    (C*E+U*D)*((D+E)*(L-1)-V)*U-(2*H+C+2*U)*V^2*U

theorem rA (L t b : ℝ) (hp : 0 < t) (hc : 0 < 1-t*t) :
    residualAAt L t b*da t b = na L t b := by
  have h1 : 0 < 1+b*b := by nlinarith only [sq_nonneg b]
  have h2 : 0 < 1+t*t := by nlinarith only [sq_nonneg t]
  have h3 : 1-t^2 ≠ 0 := by nlinarith
  unfold residualAAt xFloorAt yFloorAt cosine sine na da
  simp only [← sq]
  field_simp [hp.ne', h3, h1.ne', h2.ne']
  ring
theorem rB (L t b : ℝ) (hp : 0 < t) : residualBAt L t b*db t b = nb L t b := by
  have h1 : 0 < 1+b*b := by nlinarith only [sq_nonneg b]
  have h2 : 0 < 1+t*t := by nlinarith only [sq_nonneg t]
  unfold residualBAt yFloorAt cosine sine nb db
  field_simp [hp.ne', h1.ne', h2.ne']
  ring

private theorem tablesA :
    Ordered 6 2 tabALo ∧ Ordered 6 2 tabAHi ∧ Gap 6 2 tabAHi tabALo := by
  unfold Ordered Gap
  decide +kernel
private theorem tablesB :
    Ordered 4 4 tabBLo ∧ Ordered 4 4 tabBHi ∧ Gap 4 4 tabBHi tabBLo := by
  unfold Ordered Gap
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem interpolateA (L t b : ℝ) :
    board 6 2 tabALo tabAHi L (xa t) (ya b) = (scaleA:ℝ)*(-na L t b) := by
  simp [board, surface, casteljau, atR, atZ, blend, tabALo, tabAHi,
    scaleA, xa, ya, zl, lowerL, na, List.getD]
  ring

set_option maxHeartbeats 2000000 in
private theorem interpolateB (L t b : ℝ) :
    board 4 4 tabBLo tabBHi L (xa t) (yb b) = (scaleB:ℝ)*(-nb L t b) := by
  simp [board, surface, casteljau, atR, atZ, blend, tabBLo, tabBHi,
    scaleB, xa, yb, zl, lowerL, nb, List.getD]
  ring

/-- Comparison with a point on the two zero sets. Reference root existence
is not needed for this implication. -/
theorem high_of_root {K T B L t b : ℝ}
    (hk0 : lowerL ≤ K) (hk1 : K ≤ upperL) (hLK : L < K)
    (ht0 : (362/1000:ℝ) ≤ T) (ht1 : t ≤ 415/1000) (ht : T ≤ t)
    (hb0 : (3309/10000:ℝ) ≤ B) (hb1 : b ≤ 1) (hb : B ≤ b)
    (zero : na K T B=0) : residualAAt L t b < 0 := by
  have h := compare_board 6 2 tabALo tabAHi tablesA.1 tablesA.2.1 tablesA.2.2
    hLK hk0 hk1 (x:=xa T) (X:=xa t) (y:=ya B) (Y:=ya b)
    (by unfold xa; linarith) (by unfold xa; linarith) (by unfold xa; linarith)
    (by unfold ya; linarith) (by unfold ya; linarith) (by unfold ya; linarith)
  rw [interpolateA, interpolateA, zero, neg_zero, mul_zero] at h
  have neg := pos_of_mul_pos_right h (show (0:ℝ) ≤ scaleA by positivity)
  have hp : 0 < t := by linarith
  have hc : 0 < 1-t*t := by
    nlinarith only [mul_pos (show 0 < 1-t by linarith) (show 0 < 1+t by linarith)]
  have h1 : 0 < 1+b*b := by nlinarith only [sq_nonneg b]
  have h2 : 0 < 1+t*t := by nlinarith only [sq_nonneg t]
  have hd : 0 < da t b := by unfold da; positivity
  apply (mul_lt_mul_iff_of_pos_right hd).mp
  rw [rA L t b hp hc, zero_mul]
  linarith only [neg]

theorem low_of_root {K T B L t b : ℝ}
    (hk0 : lowerL ≤ K) (hk1 : K ≤ upperL) (hLK : L < K)
    (ht0 : (362/1000:ℝ) ≤ T) (ht1 : t ≤ 415/1000) (ht : T ≤ t)
    (hb0 : 0 ≤ b) (hb1 : B ≤ (331/1000:ℝ)) (hb : b ≤ B)
    (zero : nb K T B=0) : residualBAt L t b < 0 := by
  have h := compare_board 4 4 tabBLo tabBHi tablesB.1 tablesB.2.1 tablesB.2.2
    hLK hk0 hk1 (x:=xa T) (X:=xa t) (y:=yb B) (Y:=yb b)
    (by unfold xa; linarith) (by unfold xa; linarith) (by unfold xa; linarith)
    (by unfold yb; linarith) (by unfold yb; linarith) (by unfold yb; linarith)
  rw [interpolateB, interpolateB, zero, neg_zero, mul_zero] at h
  have neg := pos_of_mul_pos_right h (show (0:ℝ) ≤ scaleB by positivity)
  have hp : 0 < t := by linarith
  have h1 : 0 < 1+b*b := by nlinarith only [sq_nonneg b]
  have h2 : 0 < 1+t*t := by nlinarith only [sq_nonneg t]
  have hd : 0 < db t b := by unfold db; positivity
  apply (mul_lt_mul_iff_of_pos_right hd).mp
  rw [rB L t b hp, zero_mul]
  linarith only [neg]

end
end UpperCornerExactCore
