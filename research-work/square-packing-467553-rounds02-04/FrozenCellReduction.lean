import DeskCellBridge
import Sq17Lean.PackingCellReduction

namespace SquarePackingFrozenCells

/-- Apply Fitzharding's 24-cell reduction directly to the frozen desk data.
The output records the original centers, with no change of their labels. -/
theorem occupied_cells (x y a b : Fin 17 → ℝ)
    (bounds : ∀ i, a i^2+b i^2=1 ∧ |a i|+|b i| ≤ 2*x i ∧
      |a i|+|b i| ≤ 2*((467553/100000 : ℝ)-x i) ∧ |a i|+|b i| ≤ 2*y i ∧
      |a i|+|b i| ≤ 2*((467553/100000 : ℝ)-y i))
    (separated : ∀ i j, i ≠ j → ∀ X Y,
      |a i*(X-x i)+b i*(Y-y i)| < 1/2 ∧ |-b i*(X-x i)+a i*(Y-y i)| < 1/2 →
      ¬ (|a j*(X-x j)+b j*(Y-y j)| < 1/2 ∧ |-b j*(X-x j)+a j*(Y-y j)| < 1/2)) :
    ∃ occupied : Finset (Fin 24), occupied.card = 17 ∧
      ∃ assign : Fin 17 → Fin 24, Function.Injective assign ∧
        ∀ i, assign i ∈ occupied ∧ (x i, y i) ∈ Sq17.ExactCells.cell (assign i) := by
  obtain ⟨unit, fit, dis⟩ :=
    DeskCellBridge.to_geometric_input (467553/100000) x y a b bounds separated
  exact Sq17.ExactCells.unit_packing_cell_subset (467553/100000) (by norm_num)
    (fun i => (x i, y i)) (fun i => (a i, b i)) unit fit dis

#print axioms occupied_cells

end SquarePackingFrozenCells
