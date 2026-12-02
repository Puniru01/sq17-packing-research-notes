import UpperCornerExactCore
import UpperCornerEndpointRoot

/-! The exact, canonically selected algebraic endpoint for the two residuals. -/
namespace UpperCornerExact
open UpperCornerAngles UpperCornerExactCore Sq17.PolynomialBox
noncomputable section

def rootT : ℝ := Sq17.EndpointRoot.coordinates.1
def rootB : ℝ := Sq17.EndpointRoot.coordinates.2
def endpoint : ℝ := canon rootT

private theorem tight :
    ((36204389330/100000000000:ℝ) ≤ rootT ∧ rootT ≤ 36204389333/100000000000) ∧
    ((3309/10000:ℝ) ≤ rootB ∧ rootB ≤ 331/1000) := by
  have h := Sq17.EndpointRoot.coordinates_spec.1
  change |rootT - (Sq17.EndpointRoot.midpoint.1 : ℝ)| ≤ (Sq17.EndpointRoot.radius : ℝ) ∧
    |rootB - (Sq17.EndpointRoot.midpoint.2 : ℝ)| ≤ (Sq17.EndpointRoot.radius : ℝ) at h
  obtain ⟨ht0,ht1⟩ := abs_le.mp h.1
  obtain ⟨hb0,hb1⟩ := abs_le.mp h.2
  norm_num [Sq17.EndpointRoot.midpoint,Sq17.EndpointRoot.radius] at ht0 ht1 hb0 hb1
  constructor <;> constructor <;> linarith

theorem rootT_range : (362/1000:ℝ) ≤ rootT ∧ rootT ≤ 415/1000 := by
  obtain ⟨_,_⟩ := tight.1
  constructor <;> linarith
theorem rootB_range : (3309/10000:ℝ) ≤ rootB ∧ rootB ≤ 331/1000 := tight.2
theorem rootT_pos : 0 < rootT := lt_of_lt_of_le (by norm_num) rootT_range.1

private theorem wpos : 0 < 1+2*rootT-rootT*rootT := by
  have h := mul_pos rootT_pos (show 0 < 2-rootT by linarith only [rootT_range.2])
  nlinarith only [h]

theorem endpoint_range : lowerL ≤ endpoint ∧ endpoint ≤ upperL := by
  obtain ⟨lo,hi⟩ := tight.1
  let a : ℝ := 36204389330/100000000000
  let b : ℝ := 36204389333/100000000000
  have sqlo : a*a ≤ rootT*rootT := mul_self_le_mul_self (by norm_num [a]) lo
  have sqhi : rootT*rootT ≤ b*b := mul_self_le_mul_self rootT_pos.le hi
  change lowerL ≤ (6+4*rootT)/(1+2*rootT-rootT*rootT) ∧ _ ≤ upperL
  constructor
  · apply (le_div_iff₀ wpos).mpr
    dsimp [a,b,lowerL] at *
    linarith only [lo, hi, sqlo]
  · apply (div_le_iff₀ wpos).mpr
    dsimp [a,b,upperL] at *
    linarith only [lo, hi, sqhi]

private theorem idA (t b : ℝ) (hw : 1+2*t-t*t ≠ 0) :
    na (canon t) t b*(t*(t+1)*(1+t*t)*(1+b*b)) =
      eval Sq17.EndpointRoot.polynomial0 (t,b)*da t b := by
  have z : canon t*(1+2*t-t*t)=6+4*t := div_mul_cancel₀ _ hw
  simp only [na,da,Sq17.EndpointRoot.polynomial0,eval,Term.eval]
  linear_combination ((1+t*t)*((1-b*b)*(2*t)+(2*b)*(1-t*t))*
    (t*(t+1)*(1+t*t)*(1+b*b)))*z

private theorem idB (t b : ℝ) (hw : 1+2*t-t*t ≠ 0) :
    nb (canon t) t b*(t*(t+1)*(1+t*t)^2*(1+b*b)^2) =
      (((1-t*t)*(1-b*b)-2*t*(2*b))*eval Sq17.EndpointRoot.polynomial0 (t,b)+
        2*t*eval Sq17.EndpointRoot.polynomial1 (t,b))*db t b := by
  have z : canon t*(1+2*t-t*t)=6+4*t := div_mul_cancel₀ _ hw
  simp only [nb,db,Sq17.EndpointRoot.polynomial0,Sq17.EndpointRoot.polynomial1,eval,Term.eval]
  linear_combination ((1-b*b)*((1-b*b)*(2*t)+(2*b)*(1-t*t))*
    (t*(t+1)*(1+t*t)^2*(1+b*b)^2))*z

theorem endpoint_zeros : na endpoint rootT rootB=0 ∧ nb endpoint rootT rootB=0 := by
  have ht := rootT_pos
  have h1 : 0 < 1+rootT*rootT := by nlinarith only [sq_nonneg rootT]
  have h2 : 0 < 1+rootB*rootB := by nlinarith only [sq_nonneg rootB]
  have h0 : eval Sq17.EndpointRoot.polynomial0 (rootT,rootB)=0 :=
    Sq17.EndpointRoot.coordinates_spec.2.1
  have h3 : eval Sq17.EndpointRoot.polynomial1 (rootT,rootB)=0 :=
    Sq17.EndpointRoot.coordinates_spec.2.2
  have a := idA rootT rootB wpos.ne'
  have b := idB rootT rootB wpos.ne'
  rw [h0, zero_mul] at a
  rw [h0,h3,mul_zero,mul_zero,add_zero,zero_mul] at b
  exact ⟨(mul_eq_zero.mp a).resolve_right (by positivity),
         (mul_eq_zero.mp b).resolve_right (by positivity)⟩

theorem high (L t b : ℝ) (hL : L < endpoint) (hT : rootT ≤ t) (ht1 : t ≤ 415/1000)
    (hB : rootB ≤ b) (hb1 : b ≤ 1) : residualAAt L t b < 0 :=
  high_of_root endpoint_range.1 endpoint_range.2 hL rootT_range.1 ht1 hT rootB_range.1 hb1
    hB endpoint_zeros.1

theorem low (L t b : ℝ) (hL : L < endpoint) (hT : rootT ≤ t) (ht1 : t ≤ 415/1000)
    (hb0 : 0 ≤ b) (hB : b ≤ rootB) : residualBAt L t b < 0 :=
  low_of_root endpoint_range.1 endpoint_range.2 hL rootT_range.1 ht1 hT hb0 rootB_range.2
    hB endpoint_zeros.2

theorem small (L t : ℝ) (hL : L < endpoint) (ht0 : 0 ≤ t) (hT : t ≤ rootT) :
    (sine t+cosine t)*L < 3+cosine t+2*(sine t+cosine t) := by
  have Kmin : 4 ≤ endpoint := le_trans (by norm_num [lowerL]) endpoint_range.1
  have Kpoly : endpoint*(1+2*rootT-rootT*rootT)=6+4*rootT := div_mul_cancel₀ _ wpos.ne'
  have hRt := rootT_range.2
  have htpos : 0 < 1+t*t := by nlinarith only [sq_nonneg t]
  have wtpos : 0 < 1+2*t-t*t := by
    nlinarith only [mul_nonneg ht0 (show 0 ≤ 2-t by linarith only [hRt,hT])]
  have hdir : 0 ≤ 2*endpoint-4-endpoint*(rootT+t) := by
    have help := mul_nonneg (sub_nonneg.mpr Kmin) (show 0 ≤ 2-rootT-t by linarith only [hRt,hT])
    nlinarith only [help,hRt,hT]
  have hslope := mul_nonneg (sub_nonneg.mpr hT) hdir
  have hstrict := mul_pos (sub_pos.mpr hL) wtpos
  have poly : 0 < 6+4*t-L*(1+2*t-t*t) := by nlinarith only [Kpoly,hslope,hstrict]
  have hcs : cosine t*(1+t*t)=1-t*t := div_mul_cancel₀ _ htpos.ne'
  have hsn : sine t*(1+t*t)=2*t := div_mul_cancel₀ _ htpos.ne'
  have eq : (3+cosine t+2*(sine t+cosine t)-(sine t+cosine t)*L)*(1+t*t) =
      6+4*t-L*(1+2*t-t*t) := by
    linear_combination (3-L)*hcs + (2-L)*hsn
  exact sub_pos.mp ((mul_pos_iff_of_pos_right htpos).mp (eq.symm ▸ poly))

#print axioms high
#print axioms low
#print axioms small
end
end UpperCornerExact
