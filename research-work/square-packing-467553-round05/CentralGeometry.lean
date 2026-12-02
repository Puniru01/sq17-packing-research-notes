import CentralGrid
import CentralCertificate

/-! Exclusion of seven unit-separated real points from any translated
closed square of side 1.854. The finite interval certificate covers all
choices of the two missing grid cells. -/

namespace CentralGeometry

private theorem impossible {a b : Fin 9} {x y : Fin 9 → ℝ}
    (hab : a ≠ b) (layout : CentralGrid.LayoutInCells a b x y) : False :=
  CentralCertificate.no_layout a b hab x y layout.1 layout.2

theorem no_seven (x y : Fin 7 → ℝ) (left bottom : ℝ)
    (box : ∀ i, (left ≤ x i ∧ x i ≤ left + 1854 / 1000) ∧
      (bottom ≤ y i ∧ y i ≤ bottom + 1854 / 1000))
    (apart : ∀ i j, i ≠ j → (1 : ℝ) ≤ (x i - x j)^2 + (y i - y j)^2) : False := by
  obtain ⟨a, b, hab, X, Y, layout⟩ := CentralGrid.scaled_layout x y left bottom box apart
  exact impossible hab layout

theorem card_le_six {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (left bottom : ℝ)
    (box : ∀ i ∈ s, (left ≤ x i ∧ x i ≤ left + 1854 / 1000) ∧
      (bottom ≤ y i ∧ y i ≤ bottom + 1854 / 1000))
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (1 : ℝ) ≤ (x i - x j)^2 + (y i - y j)^2) :
    s.card ≤ 6 := by
  by_contra! count
  obtain ⟨a, b, hab, X, Y, layout⟩ :=
    CentralGrid.scaled_layout_of_card s x y left bottom box apart count
  exact impossible hab layout

#print axioms no_seven
#print axioms card_le_six

end CentralGeometry
