import CornerProjection
import ProjectionObstruction

/-! A geometric interface for the named contact branch. No pair is
required to touch; the hypotheses compare their closed projection intervals. -/
namespace CornerLayout
open CornerProjection
noncomputable section

structure Axes where
  c : ℝ
  s : ℝ
  d : ℝ
  e : ℝ
  unit : c^2+s^2=1
  redUnit : d^2+e^2=1
  hc : 0≤c
  hs : 0≤s
  hd : 0≤d
  he : 0≤e

inductive Kind | white | blue | red

def kind (i : Fin 17) : Kind :=
  if i.val = 15 then .red else if 8 ≤ i.val ∧ i.val ≤ 13 then .blue else .white

def vector (z : Axes) : Kind → ℝ × ℝ
  | .white => (1,0)
  | .blue => (z.c,z.s)
  | .red => (z.d,-z.e)

/-- Half the projection length of a unit square on the specified axis. -/
def half (z : Axes) (k : Kind) (nx ny : ℝ) : ℝ :=
  let v := vector z k
  (|v.1*nx+v.2*ny| + |-(v.2*nx)+v.1*ny|)/2

def pose (P : Centers) (z : Axes) (i : Fin 17) : ProjectionObstruction.Pose where
  x := (P i).1
  y := (P i).2
  a := (vector z (kind i)).1
  b := (vector z (kind i)).2
  unit := by
    cases kind i
    · norm_num [vector]
    · exact z.unit
    · simpa [vector] using z.redUnit

def Walls (P : Centers) (z : Axes) (L : ℝ) :=
  ∀ i, ProjectionObstruction.Fits L (pose P z i)

def Lead (P : Centers) (z : Axes) (nx ny : ℝ) (i j : Fin 17) : Prop :=
  dotAt P nx ny i + half z (kind i) nx ny + half z (kind j) nx ny ≤ dotAt P nx ny j

structure ObliqueChain (P : Centers) (z : Axes) : Prop where
  a : Lead P z z.s (-z.c) 3 9
  b : Lead P z z.s (-z.c) 9 11
  c : Lead P z z.s (-z.c) 11 13
  d : Lead P z z.s (-z.c) 13 6
  e : Lead P z 0 1 4 6

structure LowerOrder (P : Centers) (z : Axes) : Prop where
  east01 : Lead P z 1 0 0 1
  north02 : Lead P z 0 1 0 2
  north28 : Lead P z 0 1 2 8
  dir89 : Lead P z z.c z.s 8 9
  dir914 : Lead P z z.c z.s 9 14
  dir210 : Lead P z z.c z.s 2 10
  dir1011 : Lead P z z.c z.s 10 11
  dir112 : Lead P z z.c z.s 1 12
  dir1213 : Lead P z z.c z.s 12 13
  dir1316 : Lead P z z.c z.s 13 16

structure RedHigh (P : Centers) (z : Axes) : Prop where
  left : Lead P z z.d (-z.e) 14 15
  right : Lead P z z.d (-z.e) 15 16

structure RedLow (P : Centers) (z : Axes) : Prop where
  right : Lead P z z.d (-z.e) 15 16
  top : Lead P z z.e z.d 15 7
  blue : Lead P z z.c z.s 11 15

private theorem to_before (P : Centers) (z : Axes) {i j : Fin 17} {s c : ℝ}
    (h : Lead P z s (-c) i j) :
    ProjectionObstruction.Before s c 0 (pose P z i) (pose P z j) := by
  simp only [Lead, half, dotAt, mul_neg, ← sub_eq_add_neg] at h
  simp only [ProjectionObstruction.Before, ProjectionObstruction.u,
    ProjectionObstruction.r, pose, add_zero]
  linarith only [h]

theorem small_necessary (P : Centers) (z : Axes) (L : ℝ) (walls : Walls P z L)
    (ord : ObliqueChain P z) : 3+z.c+2*(z.s+z.c) ≤ (z.s+z.c)*L := by
  have bc := ord.e
  norm_num [Lead,kind,half,vector,dotAt] at bc
  apply ProjectionObstruction.chain_exact (pose P z 3) (pose P z 9) (pose P z 11)
    (pose P z 13) (pose P z 6) (pose P z 4) z.s z.c L z.hs z.hc
    (by rw [add_comm, z.unit]) (walls 3) (walls 6) (walls 4).2.2.1
    (to_before P z ord.a) (to_before P z ord.b) (to_before P z ord.c) (to_before P z ord.d)
  norm_num [ProjectionObstruction.m,pose,kind,vector]
  linarith only [bc]

private theorem halfBlue (z : Axes) : half z .blue z.c z.s = 1/2 := by
  have h : z.c*z.c+z.s*z.s=1 := by simpa [pow_two] using z.unit
  have u : -(z.s*z.c)+z.c*z.s=0 := by ring
  simp [half,vector,h,u]

private theorem redSelf (z : Axes) : half z .red z.d (-z.e) = 1/2 := by
  have h : z.d*z.d+(-z.e)*(-z.e)=1 := by nlinarith only [z.redUnit]
  have u : -((-z.e)*z.d)+z.d*(-z.e)=0 := by ring
  simp only [half,vector,h,u,abs_one,abs_zero,add_zero]

private theorem redPerp (z : Axes) : half z .red z.e z.d = 1/2 := by
  have h : z.d*z.e+(-z.e)*z.d=0 := by ring
  have u : -((-z.e)*z.e)+z.d*z.d=1 := by nlinarith only [z.redUnit]
  simp only [half,vector,h,u,abs_one,abs_zero,zero_add]

private theorem whiteBlue (z : Axes) : half z .white z.c z.s = (z.c+z.s)/2 := by
  simp [half, vector, abs_of_nonneg z.hc, abs_of_nonneg z.hs]

private theorem whiteRed (z : Axes) : half z .white z.d (-z.e) = (z.d+z.e)/2 := by
  simp [half, vector, abs_of_nonneg z.hd, abs_of_nonneg z.he]

private theorem whitePerp (z : Axes) : half z .white z.e z.d = (z.d+z.e)/2 := by
  simp [half, vector, abs_of_nonneg z.hd, abs_of_nonneg z.he, add_comm]

private theorem redBlue (z : Axes) (hk : 0≤z.c*z.d-z.s*z.e) :
    half z .red z.c z.s = ((z.c*z.d-z.s*z.e)+(z.c*z.e+z.s*z.d))/2 := by
  have h : z.d*z.c+(-z.e)*z.s=z.c*z.d-z.s*z.e := by ring
  have u : -((-z.e)*z.c)+z.d*z.s=z.c*z.e+z.s*z.d := by ring
  have hn := add_nonneg (mul_nonneg z.hc z.he) (mul_nonneg z.hs z.hd)
  simp only [half,vector,h,u,abs_of_nonneg hk,abs_of_nonneg hn]

private theorem white_walls {P : Centers} {z : Axes} {L : ℝ} (walls : Walls P z L)
    (i : Fin 17) (k : kind i = .white) :
    1/2 ≤ (P i).1 ∧ (P i).1 ≤ L-1/2 ∧ 1/2 ≤ (P i).2 ∧ (P i).2 ≤ L-1/2 := by
  simpa [ProjectionObstruction.Fits,ProjectionObstruction.m,pose,k,vector] using walls i

private theorem blue_left {P : Centers} {z : Axes} {L : ℝ} (walls : Walls P z L)
    (i : Fin 17) (k : kind i = .blue) : (z.c+z.s)/2 ≤ (P i).1 := by
  simpa [ProjectionObstruction.m,pose,k,vector,abs_of_nonneg z.hc,abs_of_nonneg z.hs]
    using (walls i).1

theorem lower_chains (P : Centers) (z : Axes) (L : ℝ) (walls : Walls P z L)
    (ord : LowerOrder P z) : LowerChains P L z.c z.s := by
  have w0 := white_walls walls 0 rfl
  have w1 := white_walls walls 1 rfl
  have w2 := white_walls walls 2 rfl
  have w8 := blue_left walls 8 rfl
  have w14 := white_walls walls 14 rfl
  have w16 := white_walls walls 16 rfl
  obtain ⟨h01,h02,h28,h89,h914,h210,h1011,h112,h1213,h1316⟩ := ord
  change dotAt P 1 0 0+half z .white 1 0+half z .white 1 0 ≤ dotAt P 1 0 1 at h01
  change dotAt P 0 1 0+half z .white 0 1+half z .white 0 1 ≤ dotAt P 0 1 2 at h02
  change dotAt P 0 1 2+half z .white 0 1+half z .blue 0 1 ≤ dotAt P 0 1 8 at h28
  norm_num [half,vector,dotAt,abs_of_nonneg z.hc,abs_of_nonneg z.hs] at h01 h02 h28
  change dotAt P z.c z.s 8+half z .blue z.c z.s+half z .blue z.c z.s ≤ _ at h89
  change dotAt P z.c z.s 9+half z .blue z.c z.s+half z .white z.c z.s ≤ _ at h914
  change dotAt P z.c z.s 2+half z .white z.c z.s+half z .blue z.c z.s ≤ _ at h210
  change dotAt P z.c z.s 10+half z .blue z.c z.s+half z .blue z.c z.s ≤ _ at h1011
  change dotAt P z.c z.s 1+half z .white z.c z.s+half z .blue z.c z.s ≤ _ at h112
  change dotAt P z.c z.s 12+half z .blue z.c z.s+half z .blue z.c z.s ≤ _ at h1213
  change dotAt P z.c z.s 13+half z .blue z.c z.s+half z .white z.c z.s ≤ _ at h1316
  simp only [halfBlue,whiteBlue] at h89 h914 h210 h1011 h112 h1213 h1316
  refine ⟨w0.1,w0.2.2.1,w1.2.2.1,w2.1,w8,w14.2.2.2,w16.2.1,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem high_necessary (P : Centers) (z : Axes) (L : ℝ) (hc : 0<z.c) (hs : 0<z.s)
    (walls : Walls P z L) (ord : LowerOrder P z) (red : RedHigh P z) :
    0 ≤ residualA L z.c z.s z.d z.e := by
  obtain ⟨a,b⟩ := red
  change dotAt P z.d (-z.e) 14+half z .white z.d (-z.e)+half z .red z.d (-z.e) ≤ _ at a
  change dotAt P z.d (-z.e) 15+half z .red z.d (-z.e)+half z .white z.d (-z.e) ≤ _ at b
  simp only [whiteRed,redSelf] at a b
  apply rightA P L z.c z.s z.d z.e hc hs z.hd z.he z.unit (lower_chains P z L walls ord)
    <;> linarith

theorem low_necessary (P : Centers) (z : Axes) (L : ℝ) (hc : 0<z.c) (hs : 0<z.s)
    (hk : 0≤z.c*z.d-z.s*z.e) (walls : Walls P z L) (ord : LowerOrder P z) (red : RedLow P z) :
    0 ≤ residualB L z.c z.s z.d z.e := by
  obtain ⟨a,b,v⟩ := red
  change dotAt P z.d (-z.e) 15+half z .red z.d (-z.e)+half z .white z.d (-z.e) ≤ _ at a
  change dotAt P z.e z.d 15+half z .red z.e z.d+half z .white z.e z.d ≤ _ at b
  change dotAt P z.c z.s 11+half z .blue z.c z.s+half z .red z.c z.s ≤ _ at v
  simp only [whiteRed,redSelf] at a
  simp only [whitePerp,redPerp] at b
  simp only [halfBlue,redBlue z hk] at v
  have w7 := white_walls walls 7 rfl
  apply rightB P L z.c z.s z.d z.e hc hs z.hd z.he z.unit z.redUnit hk
    (lower_chains P z L walls ord) w7.2.1 w7.2.2.2 <;> linarith

end
end CornerLayout
