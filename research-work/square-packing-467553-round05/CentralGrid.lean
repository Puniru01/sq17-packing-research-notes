import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Seven separated real points in a square of side 1854 produce a layout
in seven of its nine closed 618-square cells. The single-valued assignment
below takes a grid-line point into the lower-index adjacent strip. -/

namespace CentralGrid

def InCell (c : Fin 9) (x y : ℝ) : Prop :=
  (((c.val % 3) * 618 : ℕ) : ℝ) ≤ x ∧ x ≤ (((c.val % 3 + 1) * 618 : ℕ) : ℝ) ∧
  (((c.val / 3) * 618 : ℕ) : ℝ) ≤ y ∧ y ≤ (((c.val / 3 + 1) * 618 : ℕ) : ℝ)

def LayoutInCells (a b : Fin 9) (x y : Fin 9 → ℝ) : Prop :=
  (∀ i, i ≠ a → i ≠ b → InCell i (x i) (y i)) ∧
  (∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → i ≠ j →
    (1000000 : ℝ) ≤ (x i - x j)^2 + (y i - y j)^2)

private noncomputable def strip (t : ℝ) : Fin 3 :=
  if t ≤ 618 then 0 else if t ≤ 1236 then 1 else 2

private def cellId (col row : Fin 3) : Fin 9 :=
  ⟨row.val * 3 + col.val, by have := col.isLt; have := row.isLt; omega⟩

private theorem cell_col (col row : Fin 3) : (cellId col row).val % 3 = col.val := by
  change (row.val * 3 + col.val) % 3 = col.val
  have := col.isLt
  omega

private theorem cell_row (col row : Fin 3) : (cellId col row).val / 3 = row.val := by
  change (row.val * 3 + col.val) / 3 = row.val
  have := col.isLt
  omega

private theorem strip_bounds {t : ℝ} (hl : 0 ≤ t) (hr : t ≤ 1854) :
    ((((strip t).val * 618 : ℕ) : ℝ) ≤ t) ∧
    (t ≤ ((((strip t).val + 1) * 618 : ℕ) : ℝ)) := by
  by_cases h : t ≤ 618
  · simpa [strip, h] using And.intro hl h
  · by_cases k : t ≤ 1236
    · simpa [strip, h, k] using And.intro (le_of_not_ge h) k
    · simpa [strip, h, k] using And.intro (le_of_not_ge k) hr

private theorem cell_mem {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1854)
    (hy : 0 ≤ y ∧ y ≤ 1854) : InCell (cellId (strip x) (strip y)) x y := by
  unfold InCell
  rw [cell_col, cell_row]
  exact ⟨(strip_bounds hx.1 hx.2).1, (strip_bounds hx.1 hx.2).2, strip_bounds hy.1 hy.2⟩

private theorem strip_diameter {k : ℕ} {u v : ℝ}
    (hu : ((k * 618 : ℕ) : ℝ) ≤ u) (hu' : u ≤ (((k + 1) * 618 : ℕ) : ℝ))
    (hv : ((k * 618 : ℕ) : ℝ) ≤ v) (hv' : v ≤ (((k + 1) * 618 : ℕ) : ℝ)) :
    (u - v)^2 ≤ (618 : ℝ)^2 := by
  push_cast at *
  apply sq_le_sq' <;> linarith

private theorem cell_diameter {c : Fin 9} {x₁ y₁ x₂ y₂ : ℝ}
    (h₁ : InCell c x₁ y₁) (h₂ : InCell c x₂ y₂) :
    (x₁ - x₂)^2 + (y₁ - y₂)^2 < (1000000 : ℝ) := by
  obtain ⟨hx, hx', hy, hy'⟩ := h₁
  obtain ⟨ku, ku', kv, kv'⟩ := h₂
  linarith only [strip_diameter hx hx' ku ku', strip_diameter hy hy' kv kv']

/-- Reindex an arbitrary putative seven-point set by its seven distinct grid cells. -/
theorem exists_layout (x y : Fin 7 → ℝ)
    (box : ∀ i, (0 ≤ x i ∧ x i ≤ 1854) ∧ (0 ≤ y i ∧ y i ≤ 1854))
    (apart : ∀ i j, i ≠ j → (1000000 : ℝ) ≤ (x i - x j)^2 + (y i - y j)^2) :
    ∃ a b : Fin 9, a ≠ b ∧ ∃ X Y : Fin 9 → ℝ, LayoutInCells a b X Y := by
  classical
  let cell (i : Fin 7) := cellId (strip (x i)) (strip (y i))
  have hcell (i : Fin 7) : InCell (cell i) (x i) (y i) := cell_mem (box i).1 (box i).2
  have inj : Function.Injective cell := by
    intro i j he
    by_contra hij
    exact (not_lt_of_ge (apart i j hij)) (cell_diameter (hcell i) (he ▸ hcell j))
  let used := Finset.univ.image cell
  have count : used.card = 7 := by
    rw [show used = Finset.univ.image cell from rfl, Finset.card_image_of_injective _ inj]
    simp
  have holes : usedᶜ.card = 2 := by rw [Finset.card_compl, count]; decide
  obtain ⟨a, b, hab, missing⟩ := Finset.card_eq_two.mp holes
  let pick (c : Fin 9) : Fin 7 := if h : ∃ i, cell i = c then h.choose else 0
  have finds {c : Fin 9} (ha : c ≠ a) (hb : c ≠ b) : cell (pick c) = c := by
    have hu : c ∈ used := by
      by_contra hn
      have hc : c ∈ usedᶜ := Finset.mem_compl.mpr hn
      rw [missing] at hc
      simp [ha, hb] at hc
    have hpre : ∃ i, cell i = c := by simpa [used] using hu
    simpa [pick, hpre] using hpre.choose_spec
  refine ⟨a, b, hab, fun c => x (pick c), fun c => y (pick c), ?_, ?_⟩
  · intro c ha hb
    exact Eq.mp (congrArg (fun k => InCell k (x (pick c)) (y (pick c))) (finds ha hb))
      (hcell (pick c))
  · intro c d hca hcb hda hdb hne
    apply apart
    intro he
    exact hne ((finds hca hcb).symm.trans ((congrArg cell he).trans (finds hda hdb)))

/-- Scale a translated square of side 1.854 and unit separation to integral grid units. -/
theorem scaled_layout (x y : Fin 7 → ℝ) (left bottom : ℝ)
    (box : ∀ i, (left ≤ x i ∧ x i ≤ left + 1854 / 1000) ∧
      (bottom ≤ y i ∧ y i ≤ bottom + 1854 / 1000))
    (apart : ∀ i j, i ≠ j → (1 : ℝ) ≤ (x i - x j)^2 + (y i - y j)^2) :
    ∃ a b : Fin 9, a ≠ b ∧ ∃ X Y : Fin 9 → ℝ, LayoutInCells a b X Y := by
  apply exists_layout (fun i => 1000 * (x i - left)) (fun i => 1000 * (y i - bottom))
  · intro i
    obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := box i
    constructor <;> constructor <;> linarith
  · intro i j h
    calc
      (1000000 : ℝ) ≤ 1000000 * ((x i - x j)^2 + (y i - y j)^2) := by
        linarith only [apart i j h]
      _ = _ := by ring

/-- Pass to seven members of any finite collection of separated centers. -/
theorem scaled_layout_of_card {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (left bottom : ℝ)
    (box : ∀ i ∈ s, (left ≤ x i ∧ x i ≤ left + 1854 / 1000) ∧
      (bottom ≤ y i ∧ y i ≤ bottom + 1854 / 1000))
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (1 : ℝ) ≤ (x i - x j)^2 + (y i - y j)^2)
    (count : 7 ≤ s.card) :
    ∃ a b : Fin 9, a ≠ b ∧ ∃ X Y : Fin 9 → ℝ, LayoutInCells a b X Y := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 7) (s := s) (by simpa using count)
  have hmem (i : Fin 7) : f i ∈ s := hf ⟨i, rfl⟩
  apply scaled_layout (fun i => x (f i)) (fun i => y (f i)) left bottom
  · exact fun i => box (f i) (hmem i)
  · exact fun i j h => apart (f i) (hmem i) (f j) (hmem j) (f.injective.ne h)

end CentralGrid
