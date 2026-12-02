import CriticalFamily
import UpperCornerExact

/-! Lower bound at the actual algebraic endpoint for the closed projection
orders of the critical packing family. -/
namespace ExactCriticalFamily
open CornerProjection CornerLayout CriticalFamily UpperCornerAngles
noncomputable section

theorem endpoint_le (P : Centers) (L t b : ℝ) (ht : 0≤t) (ht1 : t≤415/1000)
    (hb : 0≤b) (hb1 : b≤1) (walls : Walls P (axes t b ht ht1 hb hb1) L)
    (oblique : ObliqueChain P (axes t b ht ht1 hb hb1))
    (lower : LowerOrder P (axes t b ht ht1 hb hb1))
    (redHi : UpperCornerExact.rootB≤b → RedHigh P (axes t b ht ht1 hb hb1))
    (redLo : b≤UpperCornerExact.rootB → RedLow P (axes t b ht ht1 hb hb1)) :
    UpperCornerExact.endpoint ≤ L := by
  by_contra! hL
  let z := axes t b ht ht1 hb hb1
  rcases le_total t UpperCornerExact.rootT with left | right
  · exact (UpperCornerExact.small L t hL ht left).not_ge (small_necessary P z L walls oblique)
  have hc : 0 < z.c := cosine_pos ht (lt_of_le_of_lt ht1 (by norm_num))
  have hroot : 0 < UpperCornerExact.rootT := lt_of_lt_of_le (by norm_num) UpperCornerExact.rootT_range.1
  have hs : 0 < z.s := sine_pos (lt_of_lt_of_le hroot right)
  rcases le_total UpperCornerExact.rootB b with big | little
  · have needed : 0 ≤ residualAAt L t b := high_necessary P z L hc hs walls lower (redHi big)
    exact (UpperCornerExact.high L t b hL right ht1 big hb1).not_ge needed
  · have hbsmall : b ≤ 1/3 := le_trans little (le_trans UpperCornerExact.rootB_range.2 (by norm_num))
    have nonneg : 0 ≤ z.c*z.d-z.s*z.e := mixed_nonneg ht (le_trans ht1 (by norm_num)) hb hbsmall
    have needed : 0 ≤ residualBAt L t b := low_necessary P z L hc hs nonneg walls lower (redLo little)
    exact (UpperCornerExact.low L t b hL right ht1 hb little).not_ge needed

#print axioms endpoint_le
end
end ExactCriticalFamily
