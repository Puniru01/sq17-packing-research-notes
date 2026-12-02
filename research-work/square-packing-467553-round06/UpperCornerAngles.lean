import UpperCornerAngleData
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Certified signs of the two residuals for the upper-right contact mode.
The certificates are polynomial identities over all reals. On the specified
closed rectangles, every coefficient and every basis factor is nonnegative. -/

namespace UpperCornerAngles
open UpperCornerAngleData
noncomputable section

def side : ℝ := 467553 / 100000
def sharpSide : ℝ := 467553009360 / 100000000000
def ultraSide : ℝ := 4675530093604550951633 / 1000000000000000000000
def ultraT : ℝ := 36204389331432338345 / 100000000000000000000
def ultraB : ℝ := 33094867472273991043 / 100000000000000000000
def cosine (w : ℝ) := (1-w*w)/(1+w*w)
def sine (w : ℝ) := (2*w)/(1+w*w)
def xFloorAt (L t : ℝ) :=
  1/2+(2+cosine t*sine t+3*sine t-sine t*L)/cosine t
def yFloorAt (L t : ℝ) :=
  3/2+(2+3*cosine t-cosine t*L)/sine t
def xFloor (t : ℝ) := xFloorAt side t
def yFloor (t : ℝ) := yFloorAt side t

def residualAAt (L t b : ℝ) :=
  cosine b*(L-3/2-xFloorAt L t)+sine b*(L-3/2-yFloorAt L t)-1
def residualBAt (L t b : ℝ) :=
  (cosine t*cosine b-sine t*sine b)*
    (cosine b*(L-1)-sine b*(yFloorAt L t+1/2)-1) +
  (cosine t*sine b+sine t*cosine b)*((cosine b+sine b)*(L-1)-1) -
  (2+cosine t+2*sine t)
def residualA (t b : ℝ) := residualAAt side t b
def residualB (t b : ℝ) := residualBAt side t b

private def dA (t b : ℝ) := (1+b*b)*(1-t*t)*(1+t*t)*(2*t)
private def dB (t b : ℝ) := (1+t*t)*(1+b*b)^2*(2*t)

private def nA (L t b : ℝ) :=
  let H := 1+t*t
  let C := 1-t*t
  let U := 2*t
  let V := 1+b*b
  let D := 1-b*b
  let E := 2*b
  D*((L-2)*C*H-2*H*H-C*U-(3-L)*U*H)*U +
    E*((L-3)*U-2*H-(3-L)*C)*C*H - V*C*H*U

private def nB (L t b : ℝ) :=
  let H := 1+t*t
  let C := 1-t*t
  let U := 2*t
  let V := 1+b*b
  let D := 1-b*b
  let E := 2*b
  (C*D-U*E)*((D*(L-1)-2*E-V)*U-E*(2*H+(3-L)*C)) +
    (C*E+U*D)*((D+E)*(L-1)-V)*U - (2*H+C+2*U)*V^2*U

private theorem denominatorA {t b : ℝ} (hp : 0 < t) (hc : 0 < 1-t*t) :
    0 < dA t b := by
  have h1 : 0 < 1+b*b := by nlinarith only [sq_nonneg b]
  have h2 : 0 < 1+t*t := by nlinarith only [sq_nonneg t]
  unfold dA
  positivity

private theorem denominatorB {t b : ℝ} (hp : 0 < t) : 0 < dB t b := by
  have h1 : 0 < 1+b*b := by nlinarith only [sq_nonneg b]
  have h2 : 0 < 1+t*t := by nlinarith only [sq_nonneg t]
  unfold dB
  positivity

private theorem clearA (L : ℝ) {t b : ℝ} (hp : 0 < t) (hc : 0 < 1-t*t) :
    residualAAt L t b*dA t b = nA L t b := by
  have h1 : 0 < 1+b*b := by nlinarith only [sq_nonneg b]
  have h2 : 0 < 1+t*t := by nlinarith only [sq_nonneg t]
  have h3 : 1-t^2 ≠ 0 := by nlinarith
  unfold residualAAt xFloorAt yFloorAt cosine sine nA dA
  simp only [← sq]
  field_simp [hp.ne', h3, h1.ne', h2.ne']
  ring

private theorem clearB (L : ℝ) {t b : ℝ} (hp : 0 < t) :
    residualBAt L t b*dB t b = nB L t b := by
  have h1 : 0 < 1+b*b := by nlinarith only [sq_nonneg b]
  have h2 : 0 < 1+t*t := by nlinarith only [sq_nonneg t]
  unfold residualBAt yFloorAt cosine sine nB dB
  field_simp [hp.ne', h1.ne', h2.ne']
  ring

private def row (x y : ℝ) : List ℕ → ℝ
  | [] => 0
  | a :: as => (a:ℝ)*y^(as.length) + x*row x y as

private def grid (x y u v : ℝ) : List (List ℕ) → ℝ
  | [] => 0
  | r :: rs => row u v r*y^(rs.length) + x*grid x y u v rs

private theorem row_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xs : List ℕ) : 0 ≤ row x y xs := by
  induction xs with
  | nil => exact le_refl _
  | cons a as ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy _)) (mul_nonneg hx ih)

private theorem grid_nonneg {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (rs : List (List ℕ)) : 0 ≤ grid x y u v rs := by
  induction rs with
  | nil => exact le_refl _
  | cons r rs ih =>
    exact add_nonneg (mul_nonneg (row_nonneg hu hv _) (pow_nonneg hy _)) (mul_nonneg hx ih)

private theorem bernsteinA (t b : ℝ) :
    (scaleA:ℝ)*(-nA side t b - dA t b/10000000 - 1/1000000000000) =
      grid (t-3620439/10000000) (415/1000-t) (b-3309487/10000000) (1-b) weightsA := by
  simp only [weightsA, scaleA, grid, row, List.length_cons, List.length_nil, Nat.cast_ofNat,
    nA, dA, side]
  ring

private theorem bernsteinB (t b : ℝ) :
    (scaleB:ℝ)*(-nB side t b - dB t b/10000000 - 1/1000000000000) =
      grid (t-3620439/10000000) (415/1000-t) b (3309487/10000000-b) weightsB := by
  simp only [weightsB, scaleB, grid, row, List.length_cons, List.length_nil, Nat.cast_ofNat,
    nB, dB, side]
  ring
private theorem bernsteinASharp (t b : ℝ) :
    (scaleASharp:ℝ)*(-nA sharpSide t b - dA t b/1000000000000 - 1/10000000000000) =
      grid (t-36204389331432338/100000000000000000) (415/1000-t)
        (b-33094867472273991/100000000000000000) (1-b) weightsASharp := by
  simp only [weightsASharp, scaleASharp, grid, row, List.length_cons, List.length_nil,
    Nat.cast_ofNat, nA, dA, sharpSide]
  ring

private theorem bernsteinBSharp (t b : ℝ) :
    (scaleBSharp:ℝ)*(-nB sharpSide t b - dB t b/1000000000000 - 1/10000000000000) =
      grid (t-36204389331432338/100000000000000000) (415/1000-t)
        b (33094867472273991/100000000000000000-b) weightsBSharp := by
  simp only [weightsBSharp, scaleBSharp, grid, row, List.length_cons, List.length_nil,
    Nat.cast_ofNat, nB, dB, sharpSide]
  ring

private theorem bernsteinAUltra (t b : ℝ) :
    (scaleAUltra:ℝ)*(-nA ultraSide t b - dA t b/10^22 - 1/10^26) =
      grid (t-ultraT) (415/1000-t) (b-ultraB) (1-b) weightsAUltra := by
  simp only [weightsAUltra, scaleAUltra, grid, row, List.length_cons, List.length_nil,
    Nat.cast_ofNat, nA, dA, ultraSide, ultraT, ultraB]
  ring

private theorem bernsteinBUltra (t b : ℝ) :
    (scaleBUltra:ℝ)*(-nB ultraSide t b - dB t b/10^22 - 1/10^26) =
      grid (t-ultraT) (415/1000-t) b (ultraB-b) weightsBUltra := by
  simp only [weightsBUltra, scaleBUltra, grid, row, List.length_cons, List.length_nil,
    Nat.cast_ofNat, nB, dB, ultraSide, ultraT, ultraB]
  ring

private theorem first_sign {L t b g e k : ℝ} (hp : 0 < t) (ht1 : t ≤ 415/1000)
    (hk : 0 < k) (he : 0 < e) (h : 0 ≤ k*(-nA L t b-dA t b/g-e)) :
    residualAAt L t b < -(1/g) := by
  have h3 : 0 < 1-t := by linarith
  have hc : 0 < 1-t*t := by nlinarith only [mul_pos h3 (show 0 < 1+t by linarith only [hp])]
  have q := nonneg_of_mul_nonneg_right h hk
  apply (mul_lt_mul_iff_of_pos_right (denominatorA hp hc (b := b))).mp
  rw [clearA L hp hc]
  simp only [div_eq_mul_inv, one_mul] at q ⊢
  nlinarith only [q, he]

private theorem second_sign {L t b g e k : ℝ} (hp : 0 < t)
    (hk : 0 < k) (he : 0 < e) (h : 0 ≤ k*(-nB L t b-dB t b/g-e)) :
    residualBAt L t b < -(1/g) := by
  have q := nonneg_of_mul_nonneg_right h hk
  apply (mul_lt_mul_iff_of_pos_right (denominatorB hp (b := b))).mp
  rw [clearB L hp]
  simp only [div_eq_mul_inv, one_mul] at q ⊢
  nlinarith only [q, he]

theorem highA (t b : ℝ) (ht : (3620439/10000000:ℝ) ≤ t) (ht1 : t ≤ 415/1000)
    (hb : (3309487/10000000:ℝ) ≤ b) (hb1 : b ≤ 1) : residualA t b < -(1/10000000:ℝ) := by
  have h := grid_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht1)
    (sub_nonneg.mpr hb) (sub_nonneg.mpr hb1) weightsA
  rw [← bernsteinA] at h
  exact first_sign (lt_of_lt_of_le (by norm_num) ht) ht1 (by norm_num [scaleA]) (by norm_num) h

theorem lowB (t b : ℝ) (ht : (3620439/10000000:ℝ) ≤ t) (ht1 : t ≤ 415/1000)
    (hb : 0 ≤ b) (hb1 : b ≤ 3309487/10000000) : residualB t b < -(1/10000000:ℝ) := by
  have h := grid_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht1)
    hb (sub_nonneg.mpr hb1) weightsB
  rw [← bernsteinB] at h
  exact second_sign (lt_of_lt_of_le (by norm_num) ht) (by norm_num [scaleB]) (by norm_num) h

theorem sharp_highA (t b : ℝ) (ht : (36204389331432338/100000000000000000:ℝ) ≤ t)
    (ht1 : t ≤ 415/1000) (hb : (33094867472273991/100000000000000000:ℝ) ≤ b)
    (hb1 : b ≤ 1) : residualAAt sharpSide t b < -(1/1000000000000:ℝ) := by
  have h := grid_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht1)
    (sub_nonneg.mpr hb) (sub_nonneg.mpr hb1) weightsASharp
  rw [← bernsteinASharp] at h
  exact first_sign (lt_of_lt_of_le (by norm_num) ht) ht1 (by norm_num [scaleASharp]) (by norm_num) h

theorem sharp_lowB (t b : ℝ) (ht : (36204389331432338/100000000000000000:ℝ) ≤ t)
    (ht1 : t ≤ 415/1000) (hb : 0 ≤ b) (hb1 : b ≤ 33094867472273991/100000000000000000) :
    residualBAt sharpSide t b < -(1/1000000000000:ℝ) := by
  have h := grid_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht1)
    hb (sub_nonneg.mpr hb1) weightsBSharp
  rw [← bernsteinBSharp] at h
  exact second_sign (lt_of_lt_of_le (by norm_num) ht) (by norm_num [scaleBSharp]) (by norm_num) h

theorem ultra_highA (t b : ℝ) (ht : ultraT ≤ t) (ht1 : t ≤ 415/1000) (hb : ultraB ≤ b)
    (hb1 : b ≤ 1) : residualAAt ultraSide t b < -(1/10^22:ℝ) := by
  have h := grid_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht1)
    (sub_nonneg.mpr hb) (sub_nonneg.mpr hb1) weightsAUltra
  rw [← bernsteinAUltra] at h
  exact first_sign (lt_of_lt_of_le (by norm_num [ultraT]) ht) ht1
    (by norm_num [scaleAUltra]) (by norm_num) h

theorem ultra_lowB (t b : ℝ) (ht : ultraT ≤ t) (ht1 : t ≤ 415/1000) (hb : 0 ≤ b)
    (hb1 : b ≤ ultraB) : residualBAt ultraSide t b < -(1/10^22:ℝ) := by
  have h := grid_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht1)
    hb (sub_nonneg.mpr hb1) weightsBUltra
  rw [← bernsteinBUltra] at h
  exact second_sign (lt_of_lt_of_le (by norm_num [ultraT]) ht)
    (by norm_num [scaleBUltra]) (by norm_num) h

private theorem small_of_endpoint (L T t : ℝ) (hL : 4 ≤ L) (hT : T ≤ 415/1000)
    (h : t ≤ T) (p : 0 < 6+4*T-L*(1+2*T-T*T)) :
    (sine t+cosine t)*L < 3+cosine t+2*(sine t+cosine t) := by
  have pos : 0 < 1+t*t := by nlinarith only [sq_nonneg t]
  have hcs : cosine t*(1+t*t)=1-t*t := div_mul_cancel₀ _ pos.ne'
  have hsn : sine t*(1+t*t)=2*t := div_mul_cancel₀ _ pos.ne'
  have m : 0 ≤ 2-T-t := by linarith
  have r : 0 ≤ 2*L-4-L*(T+t) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) m, hT, h]
  have poly : 0 < 6+4*t-L*(1+2*t-t*t) := by
    nlinarith only [p, mul_nonneg (sub_nonneg.mpr h) r]
  have eq : (3+cosine t+2*(sine t+cosine t)-(sine t+cosine t)*L)*(1+t*t) =
      6+4*t-L*(1+2*t-t*t) := by
    linear_combination (3-L)*hcs + (2-L)*hsn
  exact sub_pos.mp ((mul_pos_iff_of_pos_right pos).mp (eq.symm ▸ poly))

theorem sharp_small (t : ℝ) (_ht : 0 ≤ t) (hb : t ≤ 36204389331432338/100000000000000000) :
    (sine t+cosine t)*sharpSide < 3+cosine t+2*(sine t+cosine t) :=
  small_of_endpoint _ _ _ (by norm_num [sharpSide]) (by norm_num) hb (by norm_num [sharpSide])

theorem ultra_small (t : ℝ) (_ht : 0 ≤ t) (hb : t ≤ ultraT) :
    (sine t+cosine t)*ultraSide < 3+cosine t+2*(sine t+cosine t) :=
  small_of_endpoint _ _ _ (by norm_num [ultraSide]) (by norm_num [ultraT]) hb
    (by norm_num [ultraSide, ultraT])

theorem one_residual_negative (t b : ℝ) (ht : (3620439/10000000:ℝ) ≤ t)
    (ht1 : t ≤ 415/1000) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    residualA t b < -(1/10000000:ℝ) ∨ residualB t b < -(1/10000000:ℝ) := by
  rcases le_total (3309487/10000000:ℝ) b with h | h
  · exact Or.inl (highA t b ht ht1 h hb1)
  · exact Or.inr (lowB t b ht ht1 hb h)

#print axioms one_residual_negative
#print axioms sharp_highA
#print axioms sharp_lowB
#print axioms sharp_small
#print axioms ultra_highA
#print axioms ultra_lowB
#print axioms ultra_small
end
end UpperCornerAngles
