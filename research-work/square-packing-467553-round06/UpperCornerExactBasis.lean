import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Monotone Bernstein interpolation on the closed unit square. -/
namespace UpperCornerExactBasis
noncomputable section

def blend (x a b : ℝ) : ℝ := (1-x)*a+x*b
def casteljau (x : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0,f => f 0
  | n+1,f => blend x (casteljau x n f) (casteljau x n (fun i => f (i+1)))
def surface (n m : ℕ) (f : ℕ → ℕ → ℝ) (x y : ℝ) :=
  casteljau x n (fun i => casteljau y m (f i))

private theorem blend_le {x a b c d : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hac : a ≤ c) (hbd : b ≤ d) : blend x a b ≤ blend x c d :=
  add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr hx1))
    (mul_le_mul_of_nonneg_left hbd hx)

private theorem blend_inc {x y a b : ℝ} (hxy : x ≤ y) (hab : a ≤ b) :
    blend x a b ≤ blend y a b := by
  unfold blend
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hab)]

theorem cast_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (f g : ℕ → ℝ)
    (h : ∀ i ≤ n, f i ≤ g i) : casteljau x n f ≤ casteljau x n g := by
  induction n generalizing f g with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    apply blend_le hx hx1
    · exact ih f g (fun i hi => h i (Nat.le_trans hi (Nat.le_succ _)))
    · exact ih (fun i => f (i+1)) (fun i => g (i+1))
        (fun i hi => h (i+1) (Nat.succ_le_succ hi))

theorem cast_shift (n : ℕ) (x a : ℝ) (f : ℕ → ℝ) :
    casteljau x n (fun i => f i + a) = casteljau x n f + a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change blend x (casteljau x n (fun i => f i+a)) (casteljau x n (fun i => f (i+1)+a)) = _
    rw [ih f, ih (fun i => f (i+1))]
    simp only [casteljau, blend]
    ring

theorem cast_inc (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (f : ℕ → ℝ) (h : ∀ i < n, f i ≤ f (i+1)) : casteljau x n f ≤ casteljau y n f := by
  induction n generalizing f with
  | zero => exact le_refl _
  | succ n ih =>
    apply le_trans (blend_le hx (le_trans hxy hy)
      (ih f (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _))))
      (ih (fun i => f (i+1)) (fun i hi => h (i+1) (Nat.succ_lt_succ hi)))) ?_
    apply blend_inc hxy
    exact cast_bound n (le_trans hx hxy) hy f (fun i => f (i+1))
      (fun i hi => h i (Nat.lt_succ_of_le hi))

theorem surface_inc (n m : ℕ) (f : ℕ → ℕ → ℝ)
    (fi : ∀ i < n, ∀ j ≤ m, f i j ≤ f (i+1) j)
    (fj : ∀ i ≤ n, ∀ j < m, f i j ≤ f i (j+1))
    {x X y Y : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hX : X ≤ 1)
    (hy : 0 ≤ y) (hyY : y ≤ Y) (hY : Y ≤ 1) :
    surface n m f x y ≤ surface n m f X Y := by
  unfold surface
  apply le_trans (cast_inc n hx hxX hX _ ?_) ?_
  · intro i hi
    exact cast_bound m hy (le_trans hyY hY) (f i) (f (i+1)) (fi i hi)
  · apply cast_bound n (le_trans hx hxX) hX
    exact fun i hi => cast_inc m hy hyY hY (f i) (fj i hi)

theorem surface_gap (n m : ℕ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ i ≤ n, ∀ j ≤ m, f i j + 1 ≤ g i j)
    {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    surface n m f x y + 1 ≤ surface n m g x y := by
  unfold surface
  rw [← cast_shift n x 1]
  apply cast_bound n hx hx1
  intro i hi
  rw [← cast_shift m y 1]
  exact cast_bound m hy hy1 _ _ (h i hi)

def atZ (tbl : List (List ℤ)) (i j : ℕ) : ℤ := (tbl.getD i []).getD j 0
def atR (tbl : List (List ℤ)) (i j : ℕ) : ℝ := atZ tbl i j
def Ordered (n m : ℕ) (tbl : List (List ℤ)) : Prop :=
  (∀ i : Fin n, ∀ j : Fin (m+1), atZ tbl i j ≤ atZ tbl (i+1:ℕ) j) ∧
  (∀ i : Fin (n+1), ∀ j : Fin m, atZ tbl i j ≤ atZ tbl i (j+1:ℕ))
def Gap (n m : ℕ) (tbl other : List (List ℤ)) : Prop :=
  ∀ i : Fin (n+1), ∀ j : Fin (m+1), atZ tbl i j+1 ≤ atZ other i j

theorem ordered_surface (n m : ℕ) (tbl : List (List ℤ)) (h : Ordered n m tbl)
    {x X y Y : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hX : X ≤ 1)
    (hy : 0 ≤ y) (hyY : y ≤ Y) (hY : Y ≤ 1) :
    surface n m (atR tbl) x y ≤ surface n m (atR tbl) X Y := by
  apply surface_inc n m (atR tbl) ?_ ?_ hx hxX hX hy hyY hY
  · intro i hi j hj
    unfold atR
    exact_mod_cast h.1 ⟨i,hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩
  · intro i hi j hj
    unfold atR
    exact_mod_cast h.2 ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,hj⟩

theorem gap_surface (n m : ℕ) (tbl other : List (List ℤ)) (h : Gap n m tbl other)
    {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    surface n m (atR tbl) x y + 1 ≤ surface n m (atR other) x y := by
  apply surface_gap n m _ _ ?_ hx hx1 hy hy1
  intro i hi j hj
  change (atZ tbl i j : ℝ)+1 ≤ (atZ other i j : ℝ)
  exact_mod_cast h ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩

end
end UpperCornerExactBasis
