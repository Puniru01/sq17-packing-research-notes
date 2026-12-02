import CornerLayout
import UpperCornerAngles

/-! The frozen side and a larger 21-decimal rational side are impossible
for this contact order. Positions vary independently over all real numbers. -/

namespace CriticalFamily
open CornerProjection CornerLayout UpperCornerAngles
noncomputable section

theorem unit_pair (w : ℝ) : cosine w^2+sine w^2=1 := by
  have den : 0<1+w*w := by nlinarith [sq_nonneg w]
  unfold cosine sine
  field_simp [den.ne']
  ring

theorem cosine_nonneg {w : ℝ} (h0 : 0≤w) (h1 : w≤1) : 0≤cosine w := by
  unfold cosine
  apply div_nonneg
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (show 0≤1+w by linarith)]
  · nlinarith only [sq_nonneg w]

theorem cosine_pos {w : ℝ} (h0 : 0≤w) (h1 : w<1) : 0<cosine w := by
  unfold cosine
  apply div_pos
  · nlinarith only [mul_pos (sub_pos.mpr h1) (show 0<1+w by linarith)]
  · nlinarith only [sq_nonneg w]

theorem sine_nonneg {w : ℝ} (h0 : 0≤w) : 0≤sine w := by
  unfold sine
  exact div_nonneg (by linarith) (by nlinarith only [sq_nonneg w])

theorem sine_pos {w : ℝ} (h0 : 0<w) : 0<sine w := by
  unfold sine
  exact div_pos (by linarith) (by nlinarith only [sq_nonneg w])

def axes (t b : ℝ) (ht : 0≤t) (ht1 : t≤415/1000) (hb : 0≤b) (hb1 : b≤1) : Axes :=
  ⟨cosine t,sine t,cosine b,sine b,unit_pair _,unit_pair _,
    cosine_nonneg ht (le_trans ht1 (by norm_num)),sine_nonneg ht,
    cosine_nonneg hb hb1,sine_nonneg hb⟩

theorem mixed_nonneg {t b : ℝ} (ht : 0≤t) (ht1 : t≤1/2) (hb : 0≤b) (hb1 : b≤1/3) :
    0≤cosine t*cosine b-sine t*sine b := by
  have htDen : 0<1+t*t := by nlinarith only [sq_nonneg t]
  have hbDen : 0<1+b*b := by nlinarith only [sq_nonneg b]
  have htb : t*b ≤ 1/6 := by
    nlinarith only [mul_le_mul_of_nonneg_left hb1 ht, ht1]
  have left : 0≤1-t*b-t-b := by linarith
  have right : 0≤1-t*b+t+b := by linarith
  have eqn : cosine t*cosine b-sine t*sine b =
      ((1-t*b-t-b)*(1-t*b+t+b))/((1+t*t)*(1+b*b)) := by
    unfold cosine sine
    field_simp [htDen.ne', hbDen.ne']
    ring
  rw [eqn]
  exact div_nonneg (mul_nonneg left right) (mul_pos htDen hbDen).le

theorem walls_mono {P : Centers} {z : Axes} {l L : ℝ} (h : l≤L)
    (w : Walls P z l) : Walls P z L := by
  intro i
  obtain ⟨x0,x1,y0,y1⟩ := w i
  exact ⟨x0,le_trans x1 (sub_le_sub_right h _),y0,le_trans y1 (sub_le_sub_right h _)⟩

/-- For each value of the two angles, only the stated branch of red-square
separations is required. Walls and all projection comparisons allow equality. -/
theorem mode_lower_bound (P : Centers) (L t b : ℝ) (ht : 0≤t) (ht1 : t≤415/1000)
    (hb : 0≤b) (hb1 : b≤1) (walls : Walls P (axes t b ht ht1 hb hb1) L)
    (oblique : ObliqueChain P (axes t b ht ht1 hb hb1))
    (lower : LowerOrder P (axes t b ht ht1 hb hb1))
    (redHi : ultraB≤b → RedHigh P (axes t b ht ht1 hb hb1))
    (redLo : b≤ultraB → RedLow P (axes t b ht ht1 hb hb1)) :
    ultraSide < L := by
  by_contra! h
  let z := axes t b ht ht1 hb hb1
  have w : Walls P z ultraSide := walls_mono h walls
  rcases le_total t ultraT with small | large
  · exact (ultra_small t ht small).not_ge (small_necessary P z ultraSide w oblique)
  have cs : 0<z.c := cosine_pos ht (lt_of_le_of_lt ht1 (by norm_num))
  have ss : 0<z.s := sine_pos (lt_of_lt_of_le (by norm_num [ultraT]) large)
  rcases le_total ultraB b with big | little
  · have hgeom : 0 ≤ residualAAt ultraSide t b :=
      high_necessary P z ultraSide cs ss w lower (redHi big)
    have hnum := ultra_highA t b large ht1 big hb1
    linarith
  · have mix : 0≤z.c*z.d-z.s*z.e :=
      mixed_nonneg ht (le_trans ht1 (by norm_num)) hb (le_trans little (by norm_num [ultraB]))
    have hgeom : 0 ≤ residualBAt ultraSide t b :=
      low_necessary P z ultraSide cs ss mix w lower (redLo little)
    have hnum := ultra_lowB t b large ht1 hb little
    linarith

/-- Stated directly at the frozen rational side. -/
theorem frozen_impossible (P : Centers) (t b : ℝ) (ht : 0≤t) (ht1 : t≤415/1000)
    (hb : 0≤b) (hb1 : b≤1) (walls : Walls P (axes t b ht ht1 hb hb1) (467553/100000))
    (oblique : ObliqueChain P (axes t b ht ht1 hb hb1))
    (lower : LowerOrder P (axes t b ht ht1 hb hb1))
    (redHi : ultraB≤b → RedHigh P (axes t b ht ht1 hb hb1))
    (redLo : b≤ultraB → RedLow P (axes t b ht ht1 hb hb1)) : False :=
  (not_lt.mpr (by norm_num [ultraSide] : (467553 / 100000 : ℝ) ≤ ultraSide))
    (mode_lower_bound P _ t b ht ht1 hb hb1 walls oblique lower redHi redLo)

#print axioms mode_lower_bound
#print axioms frozen_impossible
end
end CriticalFamily
