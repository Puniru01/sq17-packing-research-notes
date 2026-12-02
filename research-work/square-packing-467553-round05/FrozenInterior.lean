import Frozen24Cells
import DiagonalCover
import CentralGeometry

/-! Interior capacity for the 24-cell reduction at the exact frozen side.
All eight rational vertex lists are taken from the imported 24-cell theorem. -/

namespace SquarePackingFrozenInterior

private def inWindow (p : ℚ × ℚ) : Bool :=
  decide ((1411/1000 : ℚ) ≤ p.1 ∧ p.1 ≤ 3265/1000 ∧
          (1411/1000 : ℚ) ≤ p.2 ∧ p.2 ≤ 3265/1000)

private theorem checked_vertices : ∀ i : Fin 24, 16 ≤ i.val →
    (Sq17.ExactCells.vertices i).all inWindow = true := by decide +kernel

/-- The eight interior polygons are contained in the *closed* central square. -/
theorem interior_box {i : Fin 24} (hi : 16 ≤ i.val) {x y : ℝ}
    (h : (x, y) ∈ Sq17.ExactCells.cell i) :
    ((1411/1000 : ℝ) ≤ x ∧ x ≤ 3265/1000) ∧
    ((1411/1000 : ℝ) ≤ y ∧ y ≤ 3265/1000) := by
  let I : Set ℝ := Set.Icc (1411/1000) (3265/1000)
  have contained : Sq17.ExactCells.cell i ⊆ I ×ˢ I := by
    apply convexHull_min ?_ ((convex_Icc (𝕜 := ℝ) _ _).prod (convex_Icc _ _))
    rintro _ ⟨p, hp, rfl⟩
    have hp' := List.all_eq_true.mp (checked_vertices i hi) p hp
    have hv := of_decide_eq_true hp'
    rcases hv with ⟨a, b, c, d⟩
    change (((1411/1000 : ℝ) ≤ (p.1 : ℝ)) ∧ (p.1 : ℝ) ≤ 3265/1000) ∧
      (((1411/1000 : ℝ) ≤ (p.2 : ℝ)) ∧ (p.2 : ℝ) ≤ 3265/1000)
    exact ⟨⟨by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr a,
            by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr b⟩,
           ⟨by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr c,
            by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr d⟩⟩
  exact contained h

/-- Every assignment of true packing centers to these cells has at most six
indices assigned to cells 16 through 23. -/
theorem assigned_interior_card (x y : Fin 17 → ℝ) (assign : Fin 17 → Fin 24)
    (member : ∀ i, (x i, y i) ∈ Sq17.ExactCells.cell (assign i))
    (apart : ∀ i j, i ≠ j → 1 ≤ (x i-x j)^2+(y i-y j)^2) :
    (Finset.univ.filter (fun i => 16 ≤ (assign i).val)).card ≤ 6 := by
  apply CentralGeometry.card_le_six _ x y (1411/1000) (1411/1000)
  · intro i hi
    have p := interior_box (Finset.mem_filter.mp hi).2 (member i)
    norm_num at p ⊢
    exact p
  · exact fun i _ j _ ne => apart i j ne

/-- Direct strengthening of the frozen theorem, retaining the original center
coordinates. The bound now counts occupied labels, not only chosen indices. -/
theorem occupied_cells (x y a b : Fin 17 → ℝ)
    (bounds : ∀ i, a i^2+b i^2=1 ∧ |a i|+|b i| ≤ 2*x i ∧
      |a i|+|b i| ≤ 2*((467553/100000 : ℝ)-x i) ∧ |a i|+|b i| ≤ 2*y i ∧
      |a i|+|b i| ≤ 2*((467553/100000 : ℝ)-y i))
    (separated : ∀ i j, i ≠ j → ∀ X Y,
      |a i*(X-x i)+b i*(Y-y i)| < 1/2 ∧ |-b i*(X-x i)+a i*(Y-y i)| < 1/2 →
      ¬ (|a j*(X-x j)+b j*(Y-y j)| < 1/2 ∧ |-b j*(X-x j)+a j*(Y-y j)| < 1/2)) :
    ∃ occupied : Finset (Fin 24), occupied.card = 17 ∧
      (occupied.filter (fun i => 16 ≤ i.val)).card ≤ 6 ∧
      ∃ assign : Fin 17 → Fin 24, Function.Injective assign ∧
        ∀ i, assign i ∈ occupied ∧ (x i, y i) ∈ Sq17.ExactCells.cell (assign i) := by
  classical
  obtain ⟨_, _, assign, inj, hmem⟩ := SquarePackingFrozenCells.occupied_cells x y a b bounds separated
  let selected := Finset.univ.image assign
  let central := Finset.univ.filter (fun i => 16 ≤ (assign i).val)
  have exact_labels : selected.filter (fun j => 16 ≤ j.val) = central.image assign := by
    ext j
    constructor
    · intro h
      obtain ⟨hs, hl⟩ := Finset.mem_filter.mp h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hl⟩, rfl⟩
    · intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (Finset.mem_filter.mp hi).2⟩
  have sep (i j) (hij : i ≠ j) := SquarePackingDiagonal.center_spacing x y a b
    (fun t => (bounds t).1) separated hij
  refine ⟨selected, ?_, ?_, assign, inj, fun i => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (hmem i).2⟩⟩
  · simp [selected, Finset.card_image_of_injective _ inj]
  · rw [exact_labels, Finset.card_image_of_injective _ inj]
    exact assigned_interior_card x y assign (fun i => (hmem i).2) sep

#print axioms interior_box
#print axioms occupied_cells

end SquarePackingFrozenInterior
