import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Checked interval witnesses for seven separated points in the central
1854-square. Integer endpoints bound continuous real coordinates. -/

namespace CentralCertificate

private abbrev I := Fin 9

private structure Band where
  lo : ℤ
  hi : ℤ

private abbrev State := I → Bool → Band
private abbrev Points := I → Bool → ℝ
private abbrev Live (a b i : I) := i ≠ a ∧ i ≠ b
private abbrev Within (B : Band) (t : ℝ) := (B.lo : ℝ) ≤ t ∧ t ≤ (B.hi : ℝ)
private abbrev Fits (a b : I) (p : Points) (S : State) :=
  ∀ i, Live a b i → ∀ d, Within (S i d) (p i d)
private abbrev Apart (a b : I) (p : Points) :=
  ∀ i j, Live a b i → Live a b j → i ≠ j → ∀ d,
    (1000000 : ℝ) ≤ (p j d - p i d)^2 + (p j (!d) - p i (!d))^2

private def diameter (A B : Band) : ℤ := max (B.hi - A.lo) (A.hi - B.lo)

private theorem delta_sq {A B : Band} {u v : ℝ} (ha : Within A u) (hb : Within B v) :
    (v - u)^2 ≤ (diameter A B : ℝ)^2 := by
  have h₁ : (B.hi : ℝ) - (A.lo : ℝ) ≤ (diameter A B : ℝ) := by
    exact_mod_cast (le_max_left (B.hi - A.lo) (A.hi - B.lo))
  have h₂ : (A.hi : ℝ) - (B.lo : ℝ) ≤ (diameter A B : ℝ) := by
    exact_mod_cast (le_max_right (B.hi - A.lo) (A.hi - B.lo))
  exact sq_le_sq' (by linarith [ha.2, hb.1]) (by linarith [ha.1, hb.2])

private def setHi (S : State) (i : I) (d : Bool) (t : ℤ) : State := fun k e =>
  if k = i ∧ e = d then ⟨(S k e).lo, t⟩ else S k e

private def setLo (S : State) (i : I) (d : Bool) (t : ℤ) : State := fun k e =>
  if k = i ∧ e = d then ⟨t, (S k e).hi⟩ else S k e

private theorem fits_hi {a b : I} {p : Points} {S : State} {i : I} {d : Bool} {t : ℤ}
    (h : Fits a b p S) (cut : p i d ≤ (t : ℝ)) : Fits a b p (setHi S i d t) := by
  intro k hk e
  by_cases heq : k = i ∧ e = d
  · obtain ⟨rfl, rfl⟩ := heq
    exact (by simpa [setHi] using And.intro (h k hk e).1 cut)
  · simpa [setHi, heq] using h k hk e

private theorem fits_lo {a b : I} {p : Points} {S : State} {i : I} {d : Bool} {t : ℤ}
    (h : Fits a b p S) (cut : (t : ℝ) ≤ p i d) : Fits a b p (setLo S i d t) := by
  intro k hk e
  by_cases heq : k = i ∧ e = d
  · obtain ⟨rfl, rfl⟩ := heq
    exact (by simpa [setLo] using And.intro cut (h k hk e).2)
  · simpa [setLo, heq] using h k hk e

private inductive Cert where
  | dead (i j : I)
  | move (i j : I) (d : Bool) (step upper lower : ℤ) (next : Cert)
  | fork (i : I) (d : Bool) (mid : ℤ) (low high : Cert)

private abbrev DeadOK (a b i j : I) (S : State) :=
  i ≠ j ∧ Live a b i ∧ Live a b j ∧
  (diameter (S i false) (S j false))^2 + (diameter (S i true) (S j true))^2 < (1000000 : ℤ)

private abbrev MoveOK (a b i j : I) (d : Bool) (s u v : ℤ) (S : State) :=
  let D := diameter (S i (!d)) (S j (!d))
  let B := (S i d).hi - (S j d).lo
  i ≠ j ∧ Live a b i ∧ Live a b j ∧ 0 ≤ s ∧
  (B < 0 ∨ B^2 + D^2 < (1000000 : ℤ)) ∧ s^2 + D^2 ≤ 1000000 ∧
  ((S i d).hi ≤ u ∨ (S j d).hi - s ≤ u) ∧
  (v ≤ (S j d).lo ∨ v ≤ (S i d).lo + s)

private theorem impossible {a b i j : I} {p : Points} {S : State} (h : DeadOK a b i j S)
    (hf : Fits a b p S) (ha : Apart a b p) : False := by
  obtain ⟨ij, li, lj, h⟩ := h
  have hr : (diameter (S i false) (S j false) : ℝ)^2 +
      (diameter (S i true) (S j true) : ℝ)^2 < 1000000 := by exact_mod_cast h
  have hsep := ha i j li lj ij false
  change (1000000 : ℝ) ≤ (p j false - p i false)^2 + (p j true - p i true)^2 at hsep
  linarith only [hsep, hr, delta_sq (hf i li false) (hf j lj false),
                           delta_sq (hf i li true) (hf j lj true)]

private theorem directed_gap {x y D B s : ℝ} (hsep : (1000000 : ℝ) ≤ x^2 + y^2)
    (hy : y^2 ≤ D^2) (hx : -x ≤ B)
    (reverseBlocked : B < 0 ∨ B^2 + D^2 < 1000000)
    (stride : s^2 + D^2 ≤ 1000000) : s ≤ x := by
  have hx0 : 0 ≤ x := by
    by_contra! hn
    rcases reverseBlocked with hb | hb
    · linarith
    · have hh : (-x)^2 ≤ B^2 := pow_le_pow_left₀ (by linarith) hx 2
      nlinarith only [hh, hsep, hy, hb]
  by_contra! bad
  have small : x^2 < s^2 := sq_lt_sq' (by linarith) bad
  linarith only [small, hy, hsep, stride]

private theorem move_fits {a b i j : I} {d : Bool} {s u v : ℤ} {p : Points} {S : State}
    (valid : MoveOK a b i j d s u v S) (hf : Fits a b p S) (ha : Apart a b p) :
    Fits a b p (setLo (setHi S i d u) j d v) := by
  obtain ⟨ij, li, lj, _, hb, hstride, newU, newV⟩ := valid
  let D := diameter (S i (!d)) (S j (!d))
  let B := (S i d).hi - (S j d).lo
  have hx : -(p j d - p i d) ≤ (B : ℝ) := by
    dsimp [B]
    push_cast
    linarith [(hf i li d).2, (hf j lj d).1]
  have blocked : (B : ℝ) < 0 ∨ (B : ℝ)^2 + (D : ℝ)^2 < 1000000 := by
    rcases hb with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have stride : (s : ℝ)^2 + (D : ℝ)^2 ≤ 1000000 := by exact_mod_cast hstride
  have sep := directed_gap (ha i j li lj ij d) (delta_sq (hf i li (!d)) (hf j lj (!d)))
                hx blocked stride
  apply fits_lo
  · apply fits_hi hf
    rcases newU with hi | hi
    · exact le_trans (hf i li d).2 (by exact_mod_cast hi)
    · have cut : ((S j d).hi : ℝ) - (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hi
      linarith only [cut, (hf j lj d).2, sep]
  · rcases newV with lo | lo
    · exact le_trans (by exact_mod_cast lo) (hf j lj d).1
    · have cut : (v : ℝ) ≤ ((S i d).lo : ℝ) + (s : ℝ) := by exact_mod_cast lo
      linarith only [cut, (hf i li d).1, sep]

private def check (a b : I) : Cert → State → Bool
  | .dead i j, S => decide (DeadOK a b i j S)
  | .move i j d s u v t, S =>
    decide (MoveOK a b i j d s u v S) && check a b t (setLo (setHi S i d u) j d v)
  | .fork i d m l r, S =>
    check a b l (setHi S i d m) && check a b r (setLo S i d m)

private theorem sound {a b : I} {p : Points} (ha : Apart a b p)
    (c : Cert) (S : State) (h : check a b c S = true) (hf : Fits a b p S) : False := by
  induction c generalizing S with
  | dead i j => exact impossible (of_decide_eq_true h) hf ha
  | move i j d s u v next ih =>
    obtain ⟨ok, rest⟩ := Bool.and_eq_true_iff.mp h
    exact ih _ rest (move_fits (of_decide_eq_true ok) hf ha)
  | fork i d m l r ihl ihr =>
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
    by_cases c : p i d ≤ (m : ℝ)
    · exact ihl _ left (fits_hi hf c)
    · exact ihr _ right (fits_lo hf (le_of_not_ge c))

private def initial : State := fun i d =>
  let k : ℕ := if d then i.val / 3 else i.val % 3
  ⟨Int.ofNat (k * 618), Int.ofNat ((k + 1) * 618)⟩

-- BEGIN GENERATED CERTIFICATES
private def witness (a b : Fin 9) : Cert :=
  match a.val, b.val with
  | 0, 1 => .move 2 5 true 786 450 786 (
    .move 3 4 false 786 450 786 (
    .move 3 6 true 786 1068 1404 (
    .move 4 5 false 786 1068 1572 (
    .move 4 7 true 893 961 1511 (
    .move 5 8 true 786 1068 1572 (
    .move 6 7 false 893 343 893 (
    .move 7 8 false 939 915 1832 (
    .move 2 5 true 786 282 786 (
    .move 3 4 false 893 175 893 (
    .move 3 6 true 939 915 1557 (
    .move 4 5 false 893 961 1786 (
    .move 4 5 true 276 792 894 (
    .move 4 7 true 997 792 1615 (.dead 5 8))))))))))))))
  | 0, 2 => .move 1 4 true 786 450 786 (
    .move 3 4 false 786 450 786 (
    .move 3 6 true 786 1068 1404 (
    .move 4 5 false 786 1068 1572 (
    .move 4 7 true 893 961 1679 (
    .move 5 8 true 786 1068 1404 (
    .move 6 7 false 893 343 893 (
    .move 7 8 false 893 961 1786 (
    .move 8 7 true 276 1578 1680 (
    .move 1 4 true 893 68 893 (
    .move 3 4 false 939 129 939 (
    .move 3 6 true 939 915 1557 (.dead 4 5))))))))))))
  | 0, 3 => .move 1 2 false 786 1068 1404 (
    .move 1 4 true 786 450 786 (
    .move 2 5 true 786 450 786 (
    .move 4 5 false 893 961 1511 (
    .move 4 7 true 786 1068 1572 (
    .move 5 8 true 786 1068 1572 (
    .move 6 7 false 786 450 786 (
    .move 7 8 false 959 895 1745 (
    .move 1 2 false 893 961 1511 (
    .move 1 4 true 939 129 939 (
    .move 2 5 true 939 129 939 (
    .move 4 5 false 991 863 1609 (
    .move 4 6 true 505 1068 1444 (.dead 4 7)))))))))))))
  | 0, 4 => .move 1 2 false 786 1068 1404 (
    .move 2 5 true 786 450 786 (
    .move 3 6 true 786 1068 1404 (
    .move 5 8 true 786 1068 1572 (
    .move 6 7 false 786 450 786 (
    .move 7 8 false 786 1068 1572 (
    .move 2 5 true 786 282 786 (
    .move 6 7 false 786 282 786 (
    .fork 1 true 309 (
    .move 1 2 false 951 903 1569 (
    .fork 3 false 309 (
    .move 3 6 true 951 903 1569 (
    .fork 5 false 1545 (
    .move 5 7 true 651 1068 1437 (
    .move 6 7 false 908 160 908 (
    .move 7 8 false 908 946 1816 (
    .move 7 8 true 324 1530 1761 (.dead 5 7))))) (
    .move 2 5 true 951 117 951 (.dead 5 8)))) (
    .move 1 3 true 804 264 804 (
    .move 3 5 false 959 618 1268 (
    .move 3 6 true 786 1068 1590 (
    .move 3 7 true 651 1068 1455 (
    .move 5 8 true 810 1044 1596 (
    .move 6 7 false 916 152 916 (
    .move 7 8 false 916 938 1832 (
    .move 7 8 true 346 1508 1801 (
    .move 1 2 false 959 895 1577 (
    .move 1 3 true 810 258 810 (
    .move 2 5 true 810 234 810 (
    .move 3 5 false 966 618 1275 (
    .move 3 6 true 786 1068 1596 (.dead 3 7)))))))))))))))) (
    .move 3 1 false 651 417 651 (
    .move 1 5 false 651 1068 1302 (
    .move 2 5 true 833 235 833 (
    .move 3 6 true 908 946 1526 (
    .move 5 8 true 833 1021 1666 (
    .move 1 2 false 786 1068 1437 (
    .move 3 1 false 770 298 770 (
    .move 1 5 false 702 1068 1472 (
    .move 1 7 true 954 618 1263 (
    .move 2 5 true 908 113 908 (
    .move 3 6 true 954 900 1572 (
    .move 5 8 false 324 1530 1796 (
    .move 5 8 true 924 930 1832 (
    .move 6 7 false 806 262 806 (
    .move 7 8 false 806 1048 1796 (
    .move 1 2 false 786 1068 1556 (
    .move 3 1 false 806 262 806 (.dead 1 5))))))))))))))))))))))))))
  | 0, 5 => .move 1 2 false 786 1068 1404 (
    .move 1 4 true 786 450 786 (
    .move 3 4 false 786 450 786 (
    .move 3 6 true 786 1068 1404 (
    .move 4 7 true 786 1068 1572 (
    .move 6 7 false 893 343 893 (
    .move 7 8 false 786 1068 1679 (
    .move 1 4 true 786 282 786 (
    .move 3 4 false 893 343 893 (
    .move 3 6 true 939 915 1557 (
    .move 4 7 true 939 915 1725 (
    .move 6 7 false 954 114 954 (
    .move 7 8 false 786 1068 1740 (
    .move 8 7 true 435 1419 1725 (
    .move 1 4 false 403 833 1021 (
    .move 1 4 true 786 129 786 (
    .move 4 2 false 403 1236 1424 (
    .move 2 4 true 553 362 786 (
    .move 3 4 false 954 282 1021 (
    .move 3 6 true 959 895 1577 (
    .move 4 7 true 959 895 1745 (
    .move 4 8 false 774 1080 1795 (
    .move 4 8 true 553 866 1339 (
    .move 6 7 false 960 108 960 (
    .move 7 8 false 857 997 1817 (
    .move 8 7 true 448 1406 1787 (
    .move 1 2 false 932 833 1550 (.dead 1 4)))))))))))))))))))))))))))
  | 0, 6 => .move 1 2 false 786 1068 1404 (
    .move 1 4 true 786 450 786 (
    .move 2 5 true 786 450 786 (
    .move 3 4 false 786 450 786 (
    .move 4 5 false 893 961 1679 (
    .move 4 7 true 893 961 1679 (
    .move 5 8 true 786 1068 1572 (
    .move 7 8 false 959 895 1577 (
    .move 1 2 false 893 961 1511 (
    .move 1 4 false 276 685 894 (
    .move 1 4 true 939 22 939 (
    .move 2 5 true 939 129 939 (
    .move 3 4 false 939 22 939 (.dead 4 5)))))))))))))
  | 0, 7 => .move 1 2 false 786 1068 1404 (
    .move 1 4 true 786 450 786 (
    .move 2 5 true 786 450 786 (
    .move 3 4 false 786 450 786 (
    .move 3 6 true 786 1068 1404 (
    .move 4 5 false 893 961 1679 (
    .move 5 8 true 786 1068 1572 (
    .move 1 2 false 893 961 1511 (
    .move 1 4 true 939 297 939 (
    .move 2 5 true 939 129 939 (
    .move 3 4 false 786 175 786 (
    .move 3 4 true 276 960 939 (
    .move 4 5 false 954 900 1740 (
    .move 6 4 false 403 497 786 (
    .move 8 5 false 403 1451 1740 (
    .move 5 8 true 786 1068 1725 (
    .move 1 2 false 954 900 1572 (
    .move 1 4 true 959 277 959 (
    .move 2 5 true 959 109 959 (
    .move 3 4 false 786 114 786 (
    .move 3 4 true 435 801 1053 (
    .move 3 6 true 867 801 1485 (
    .move 4 5 false 960 894 1746 (
    .move 6 4 false 598 296 786 (
    .move 4 6 true 448 1236 1501 (
    .move 4 8 false 598 853 1384 (
    .move 4 8 true 746 1108 1799 (
    .move 8 5 false 446 1408 1830 (
    .move 5 8 true 882 972 1841 (
    .move 1 2 false 960 894 1578 (
    .move 1 4 true 971 137 1053 (
    .move 2 5 false 234 1620 1830 (
    .move 2 5 true 961 11 961 (.dead 3 4)))))))))))))))))))))))))))))))))
  | 0, 8 => .move 1 2 false 786 1068 1404 (
    .move 1 4 true 786 450 786 (
    .move 2 5 true 786 450 786 (
    .move 3 4 false 786 450 786 (
    .move 3 6 true 786 1068 1404 (
    .move 4 5 false 893 961 1679 (
    .move 4 7 true 893 961 1679 (
    .move 6 7 false 893 343 893 (
    .move 1 2 false 893 961 1511 (
    .move 1 4 false 276 685 894 (
    .move 1 4 true 939 22 939 (
    .move 2 5 true 939 297 939 (
    .move 3 4 false 939 22 939 (
    .move 3 4 true 276 685 939 (
    .move 3 6 true 939 685 1557 (.dead 4 5)))))))))))))))
  | 1, 2 => .move 0 3 true 786 450 786 (
    .move 3 4 false 786 450 786 (
    .move 3 6 true 786 1068 1572 (
    .move 4 5 false 786 1068 1572 (
    .move 4 7 true 893 961 1511 (
    .move 5 8 true 786 1068 1404 (
    .move 6 7 false 939 297 939 (
    .move 7 8 false 893 961 1832 (
    .move 8 7 true 403 1451 1807 (
    .move 0 3 true 786 282 786 (
    .move 3 4 false 893 175 893 (
    .move 3 6 true 954 900 1740 (
    .move 4 5 false 893 961 1786 (
    .move 4 7 true 997 857 1807 (.dead 5 8))))))))))))))
  | 1, 3 => .move 2 5 true 786 450 786 (
    .move 4 5 false 786 1068 1404 (
    .move 4 7 true 786 1068 1404 (
    .move 5 8 true 786 1068 1572 (
    .move 6 7 false 786 450 786 (
    .move 7 8 false 893 961 1679 (
    .move 2 5 true 786 282 786 (
    .move 4 5 false 893 961 1511 (
    .move 4 7 true 939 915 1557 (
    .move 5 8 true 939 915 1725 (
    .move 6 7 false 786 175 786 (
    .move 7 8 false 954 900 1740 (
    .move 0 4 false 403 558 618 (
    .move 2 5 false 403 1451 1639 (
    .move 2 5 true 786 129 786 (
    .move 4 5 false 954 900 1639 (
    .move 4 7 true 959 895 1577 (
    .move 5 8 true 976 878 1762 (
    .move 6 7 false 786 114 786 (
    .move 6 7 true 435 1419 1671 (
    .move 7 8 false 983 871 1769 (
    .move 0 4 false 446 454 618 (
    .move 0 4 true 435 460 618 (
    .move 2 5 false 478 1376 1714 (
    .move 2 5 true 786 92 786 (
    .move 4 5 false 965 889 1714 (
    .move 4 7 true 967 887 1671 (
    .move 5 8 true 990 864 1776 (
    .move 6 7 false 786 85 786 (
    .move 6 7 true 491 1363 1727 (
    .move 7 8 false 991 863 1777 (
    .move 0 4 false 461 428 618 (
    .move 0 4 true 457 430 618 (
    .move 2 4 true 652 92 652 (
    .move 2 5 false 503 1351 1739 (
    .move 2 5 true 786 78 786 (
    .move 4 5 false 977 877 1739 (
    .move 6 4 false 703 85 703 (
    .move 4 6 true 480 883 1236 (
    .move 4 7 true 987 867 1727 (
    .move 5 8 true 993 861 1779 (
    .move 6 7 false 786 77 786 (
    .move 6 7 true 505 1349 1741 (
    .move 7 8 false 993 861 1779 (
    .move 0 4 false 498 379 703 (
    .move 0 4 true 480 387 652 (
    .move 4 2 false 498 853 1236 (
    .move 2 4 true 761 78 761 (
    .move 2 5 false 508 1346 1744 (
    .move 2 5 true 786 75 786 (
    .move 6 4 false 808 45 808 (
    .move 4 6 true 521 828 1282 (
    .move 4 7 true 997 828 1758 (
    .move 6 7 false 820 41 820 (
    .move 6 7 true 508 1346 1790 (
    .move 7 8 false 997 857 1817 (
    .move 0 4 false 560 293 808 (
    .move 0 4 true 521 307 761 (.dead 2 4))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  | 1, 4 => .move 0 3 true 786 450 786 (
    .move 2 5 true 786 450 786 (
    .move 3 6 true 786 1068 1572 (
    .move 5 8 true 786 1068 1572 (
    .move 6 7 false 786 450 786 (
    .move 7 8 false 786 1068 1572 (
    .move 0 3 true 786 282 786 (
    .move 2 5 true 786 282 786 (
    .move 6 7 false 786 282 786 (
    .fork 0 false 309 (
    .fork 2 false 1545 (
    .fork 3 false 309 (
    .move 0 3 true 951 117 951 (.dead 3 6)) (
    .move 3 5 false 959 618 1268 (
    .move 3 7 true 651 1068 1437 (
    .move 5 8 true 810 1044 1596 (
    .move 6 7 false 908 160 908 (
    .move 7 8 false 908 946 1816 (
    .move 7 8 true 324 1530 1761 (
    .move 2 5 true 786 258 786 (.dead 3 7))))))))) (
    .fork 3 false 309 (
    .move 0 3 true 951 117 951 (.dead 3 6)) (
    .move 3 5 false 959 618 1268 (
    .move 3 7 true 651 1068 1437 (
    .move 5 8 true 810 1044 1596 (
    .move 6 7 false 908 160 908 (
    .move 7 8 false 908 946 1816 (
    .move 7 8 true 324 1530 1761 (
    .move 2 5 true 810 234 810 (
    .move 3 5 false 966 618 1275 (.dead 3 7))))))))))) (
    .move 0 2 false 959 618 1268 (
    .fork 3 false 309 (
    .move 3 6 true 951 903 1737 (
    .move 3 0 false 429 189 429 (
    .move 0 3 true 786 117 786 (
    .move 3 6 true 959 895 1745 (
    .move 0 2 false 959 618 1388 (
    .move 3 0 false 446 172 446 (
    .move 0 3 true 786 109 786 (
    .move 0 2 false 959 618 1405 (
    .fork 5 false 1545 (
    .move 5 7 true 651 1068 1437 (
    .move 6 7 false 908 160 908 (
    .move 7 8 false 908 946 1816 (
    .move 7 8 true 324 1530 1761 (
    .move 3 6 true 985 869 1771 (.dead 5 7)))))) (
    .move 2 5 true 893 175 893 (
    .move 5 8 true 951 903 1844 (
    .move 0 2 false 984 618 1430 (.dead 2 5))))))))))))) (
    .move 0 3 true 951 117 951 (
    .move 3 5 false 959 618 1268 (
    .move 6 3 false 429 189 429 (
    .move 3 6 true 786 1068 1737 (
    .move 3 7 false 429 618 858 (
    .move 3 7 true 769 1068 1720 (
    .move 5 8 true 810 1044 1596 (
    .move 6 7 false 990 78 990 (.dead 7 8))))))))))))))))))))
  | 1, 5 => .move 0 3 true 786 450 786 (
    .move 3 4 false 786 450 786 (
    .move 3 6 true 786 1068 1572 (
    .move 4 7 true 786 1068 1404 (
    .move 6 7 false 893 343 893 (
    .move 7 8 false 786 1068 1679 (
    .move 0 3 true 786 282 786 (
    .move 3 4 false 893 343 893 (
    .move 3 6 true 939 915 1725 (
    .move 4 7 true 939 915 1557 (
    .move 6 7 false 954 114 954 (
    .move 7 8 false 786 1068 1740 (
    .move 8 7 true 435 1419 1671 (
    .move 3 0 false 403 215 403 (
    .move 0 3 true 786 129 786 (
    .move 4 2 false 403 1236 1296 (
    .move 2 8 true 829 590 1236 (
    .move 3 4 false 954 215 954 (
    .move 3 6 true 976 878 1762 (
    .move 4 7 true 959 895 1671 (
    .move 6 7 false 983 85 983 (
    .move 7 8 false 786 1068 1769 (
    .move 8 7 true 491 1363 1727 (
    .move 3 0 false 478 140 478 (
    .move 0 3 true 786 92 786 (
    .move 0 4 true 652 92 652 (
    .move 4 2 false 446 1236 1400 (
    .move 2 4 true 435 460 652 (
    .move 3 4 false 974 140 974 (
    .move 3 6 true 990 864 1776 (
    .move 4 7 true 967 887 1727 (
    .move 4 8 false 703 1151 1769 (
    .move 6 7 false 991 77 991 (
    .move 7 8 false 786 1068 1777 (
    .move 8 7 true 505 1349 1741 (
    .move 3 0 false 503 115 503 (
    .move 0 3 true 786 78 786 (
    .move 0 4 true 761 78 761 (
    .move 4 2 false 461 1151 1435 (
    .move 2 4 true 474 413 761 (
    .move 3 4 false 994 115 994 (
    .move 3 6 true 993 861 1779 (
    .move 4 7 true 987 867 1748 (
    .move 4 8 false 808 1046 1802 (
    .move 4 8 true 510 839 1271 (
    .move 6 7 false 994 74 994 (
    .move 7 8 false 812 1042 1806 (
    .move 8 7 true 510 1344 1781 (
    .move 3 0 false 508 110 508 (
    .move 0 3 true 786 75 786 (.dead 0 4))))))))))))))))))))))))))))))))))))))))))))))))))
  | 1, 6 => .move 0 3 true 786 450 786 (
    .move 2 5 true 786 450 786 (
    .move 3 4 false 786 450 786 (
    .move 4 5 false 786 1068 1572 (
    .move 4 7 true 893 961 1511 (
    .move 5 8 true 786 1068 1572 (
    .move 7 8 false 939 915 1557 (
    .move 2 5 true 786 282 786 (
    .move 3 4 false 786 282 786 (
    .move 4 5 false 893 961 1679 (
    .move 4 7 true 939 915 1557 (
    .move 5 8 true 954 900 1740 (
    .move 7 8 false 954 900 1572 (
    .move 0 4 false 403 558 786 (
    .move 2 5 false 435 1419 1679 (
    .move 2 5 true 786 114 786 (
    .move 3 4 false 786 175 786 (
    .move 4 3 true 276 915 894 (
    .move 4 5 false 959 895 1745 (
    .move 4 7 true 960 894 1578 (
    .move 5 8 true 959 895 1745 (
    .move 7 8 false 961 893 1579 (
    .move 0 2 false 893 526 1236 (
    .move 0 3 true 850 386 894 (
    .move 0 4 false 448 447 786 (
    .move 2 4 true 774 114 774 (
    .move 2 5 false 446 1408 1745 (
    .move 2 5 true 786 109 786 (
    .move 3 4 false 886 9 886 (
    .move 4 3 true 446 790 1220 (
    .move 3 7 false 773 9 773 (
    .move 3 7 true 450 1236 1670 (.dead 4 5))))))))))))))))))))))))))))))))
  | 1, 7 => .move 0 3 true 786 450 786 (
    .move 2 5 true 786 450 786 (
    .move 3 4 false 786 450 786 (
    .move 3 6 true 786 1068 1572 (
    .move 4 5 false 786 1068 1572 (
    .move 5 8 true 786 1068 1572 (
    .move 0 3 true 786 282 786 (
    .move 2 5 true 786 282 786 (
    .move 3 4 false 893 175 893 (
    .move 4 5 false 893 961 1786 (
    .move 3 4 false 893 68 893 (
    .fork 0 false 309 (
    .move 0 3 true 951 117 951 (
    .move 3 6 false 429 68 429 (
    .move 3 6 true 786 1068 1737 (
    .move 4 6 true 846 1008 1737 (
    .move 6 8 false 959 618 1388 (
    .move 4 3 true 276 792 951 (
    .move 4 5 true 276 792 894 (
    .move 8 5 false 280 1574 1786 (
    .move 5 8 true 884 970 1778 (
    .move 6 8 false 993 581 1422 (
    .move 4 2 false 610 961 1503 (
    .move 2 5 false 243 1611 1786 (
    .move 2 5 true 936 34 936 (
    .move 3 6 true 813 1041 1764 (
    .move 4 5 false 936 918 1829 (
    .move 4 5 true 276 694 936 (
    .move 8 5 false 396 1458 1829 (
    .move 5 8 true 901 953 1837 (
    .move 6 8 false 995 463 1424 (
    .move 0 3 true 951 90 951 (
    .move 0 4 false 719 199 893 (.dead 2 4)))))))))))))))))))))) (
    .move 0 2 false 959 618 1268 (
    .move 0 4 true 758 282 758 (
    .move 2 5 true 810 258 810 (
    .move 4 5 false 904 950 1797 (
    .move 5 8 true 786 1068 1596 (
    .move 0 4 true 767 282 767 (
    .move 3 4 false 893 57 893 (
    .move 3 4 true 312 924 1098 (
    .move 5 4 true 276 960 1098 (
    .move 6 4 false 654 296 893 (
    .move 4 8 false 654 950 1547 (
    .move 5 8 true 951 903 1761 (
    .move 3 0 false 382 57 382 (
    .move 0 3 true 786 138 786 (
    .move 2 5 false 429 1425 1797 (
    .move 2 5 true 810 93 810 (
    .move 3 6 true 955 899 1741 (
    .move 0 2 false 990 435 1372 (.dead 0 3))))))))))))))))))))))))))))))
  | 1, 8 => .move 0 3 true 786 450 786 (
    .move 2 5 true 786 450 786 (
    .move 3 4 false 786 450 786 (
    .move 3 6 true 786 1068 1572 (
    .move 4 5 false 786 1068 1572 (
    .move 4 7 true 893 961 1511 (
    .move 6 7 false 939 297 939 (
    .move 0 3 true 786 282 786 (
    .move 3 4 false 893 175 893 (
    .move 3 6 true 954 900 1740 (
    .move 4 5 false 786 1068 1679 (
    .move 4 5 true 276 960 894 (
    .move 4 7 true 939 915 1557 (
    .move 6 7 false 954 282 954 (
    .move 3 0 false 435 175 435 (
    .move 0 3 true 786 114 786 (
    .move 0 4 true 774 114 774 (
    .move 4 2 false 403 1068 1296 (
    .move 2 5 true 829 407 894 (
    .move 3 4 false 991 77 991 (
    .move 3 6 true 959 895 1745 (.dead 4 5)))))))))))))))))))))
  | 2, 3 => .move 0 1 false 786 450 786 (
    .move 1 4 true 786 450 786 (
    .move 4 5 false 786 1068 1404 (
    .move 4 7 true 786 1068 1572 (
    .move 5 8 true 786 1068 1404 (
    .move 6 7 false 786 450 786 (
    .move 7 8 false 893 961 1679 (
    .move 1 4 true 786 282 786 (
    .move 4 5 false 893 961 1511 (
    .move 4 7 true 939 915 1725 (
    .move 5 8 true 939 915 1557 (
    .move 6 7 false 786 175 786 (
    .move 6 7 true 276 1578 1725 (
    .move 7 8 false 954 900 1740 (
    .move 4 1 false 403 833 1021 (
    .move 1 4 true 786 129 786 (
    .move 4 5 false 954 833 1572 (
    .move 4 6 true 553 915 1339 (
    .move 4 7 true 959 895 1745 (
    .move 5 8 true 959 895 1577 (
    .move 6 7 false 857 43 857 (
    .move 6 7 true 435 1419 1774 (
    .move 7 8 false 960 894 1817 (
    .move 0 4 false 446 387 618 (
    .move 0 4 true 553 342 786 (
    .move 4 1 false 446 790 1064 (
    .move 1 4 true 786 109 786 (
    .move 4 5 false 960 790 1578 (
    .move 6 4 false 774 16 774 (
    .move 4 6 true 613 806 1399 (
    .move 4 7 true 992 806 1778 (
    .move 5 8 true 961 893 1579 (
    .move 6 7 false 890 4 890 (
    .move 6 7 true 448 1406 1847 (
    .move 7 8 false 961 893 1851 (
    .move 8 7 true 265 1589 1847 (
    .move 0 1 false 939 297 1064 (
    .move 0 4 false 591 199 774 (
    .move 0 4 true 613 193 786 (.dead 1 4)))))))))))))))))))))))))))))))))))))))
  | 2, 4 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 3 6 true 786 1068 1572 (
    .move 5 8 true 786 1068 1404 (
    .move 6 7 false 786 450 786 (
    .move 7 8 false 786 1068 1572 (
    .move 0 3 true 786 282 786 (
    .move 6 7 false 786 282 786 (
    .fork 1 true 309 (
    .move 0 1 false 951 285 951 (
    .fork 3 false 309 (
    .move 0 3 true 951 117 951 (.dead 3 6)) (
    .move 3 7 true 651 1068 1437 (
    .move 6 7 false 908 160 908 (
    .move 7 8 false 893 961 1801 (
    .move 3 7 true 758 1068 1544 (
    .move 6 7 false 950 11 950 (
    .move 7 8 false 893 961 1843 (
    .move 8 7 true 427 1427 1831 (
    .move 5 8 false 587 1267 1843 (
    .move 5 8 true 786 641 1404 (
    .move 6 7 false 959 2 959 (
    .move 6 7 true 276 1578 1848 (
    .move 7 8 false 893 961 1852 (
    .move 8 7 true 446 1408 1850 (.dead 1 5)))))))))))))))) (
    .move 3 1 false 651 585 786 (
    .move 1 5 false 651 1203 1437 (
    .move 3 6 true 811 1043 1597 (
    .move 5 8 true 908 946 1526 (
    .move 0 1 false 786 417 786 (
    .move 0 3 true 811 232 811 (
    .move 3 1 false 679 524 786 (
    .move 1 5 false 770 1084 1556 (
    .move 1 7 true 954 618 1263 (
    .move 3 6 true 851 1003 1662 (
    .move 5 8 true 954 900 1572 (
    .move 6 7 false 806 262 806 (
    .move 7 8 false 806 1048 1612 (
    .move 0 1 false 786 298 786 (
    .move 0 3 true 851 152 851 (
    .move 3 1 false 719 365 786 (
    .move 1 5 false 806 1048 1592 (
    .move 1 7 true 965 618 1274 (
    .move 3 6 true 931 923 1782 (
    .move 5 8 true 965 889 1583 (
    .move 6 7 false 814 234 814 (
    .move 7 8 false 814 1040 1628 (
    .move 0 1 false 786 262 786 (.dead 0 3))))))))))))))))))))))))))))))))
  | 2, 5 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 4 true 786 450 786 (
    .move 3 4 false 893 343 893 (
    .move 3 6 true 786 1068 1572 (
    .move 4 7 true 786 1068 1572 (
    .move 6 7 false 959 277 959 (
    .move 7 8 false 786 1068 1745 (
    .move 8 7 true 446 1408 1682 (
    .move 0 1 false 893 343 893 (
    .move 0 3 true 939 129 939 (
    .move 1 4 true 939 129 939 (
    .move 3 4 false 991 245 991 (.dead 3 6)))))))))))))
  | 2, 6 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 4 true 786 450 786 (
    .move 3 4 false 893 343 893 (
    .move 4 5 false 786 1068 1679 (
    .move 4 7 true 893 961 1679 (
    .move 5 8 true 786 1068 1404 (
    .move 7 8 false 893 961 1511 (
    .move 0 1 false 893 343 893 (
    .move 0 3 true 939 297 939 (
    .move 4 1 false 276 960 1169 (
    .move 1 4 true 939 22 939 (
    .move 1 5 true 728 22 728 (
    .move 3 4 false 954 6 954 (
    .move 4 3 true 280 956 1219 (
    .move 3 7 false 772 6 772 (.dead 4 5))))))))))))))))
  | 2, 7 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 4 true 786 450 786 (
    .move 3 4 false 893 343 893 (
    .move 3 6 true 786 1068 1572 (
    .move 4 5 false 786 1068 1679 (
    .move 5 8 true 786 1068 1404 (
    .move 0 1 false 893 343 893 (
    .move 0 3 true 939 129 939 (
    .move 1 4 true 939 297 939 (
    .move 3 4 false 954 114 954 (
    .move 3 6 false 403 114 403 (
    .move 3 6 true 786 1068 1725 (
    .move 4 5 false 786 1068 1740 (
    .move 5 4 true 435 801 1053 (
    .move 6 4 false 598 470 1001 (
    .move 4 6 true 746 1108 1799 (
    .move 4 8 false 598 1068 1599 (
    .move 4 8 true 521 1108 1574 (
    .move 5 8 true 966 801 1584 (
    .move 0 1 false 954 282 954 (
    .move 0 3 true 959 109 959 (
    .move 1 4 true 971 137 1053 (
    .move 3 4 false 988 80 1001 (
    .move 3 6 false 446 24 446 (
    .move 3 6 true 882 972 1841 (.dead 4 5))))))))))))))))))))))))))
  | 2, 8 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 4 true 786 450 786 (
    .move 3 4 false 893 343 893 (
    .move 3 6 true 786 1068 1572 (
    .move 4 5 false 786 1068 1679 (
    .move 4 7 true 893 961 1679 (
    .move 6 7 false 959 277 959 (
    .move 0 1 false 893 343 893 (
    .move 0 3 true 939 129 939 (
    .move 4 1 false 276 960 1169 (
    .move 1 4 true 939 22 939 (
    .move 1 5 true 728 22 728 (.dead 3 4)))))))))))))
  | 3, 4 => .move 0 1 false 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 2 5 true 786 450 786 (
    .move 5 8 true 786 1068 1572 (
    .move 6 7 false 786 450 786 (
    .move 7 8 false 786 1068 1572 (
    .move 0 1 false 786 282 786 (
    .move 2 5 true 786 282 786 (
    .move 6 7 false 786 282 786 (
    .fork 0 true 309 (
    .fork 1 true 309 (
    .move 0 1 false 951 117 951 (.dead 1 2)) (
    .move 1 5 false 651 1068 1437 (
    .move 1 7 true 959 618 1268 (
    .move 2 5 true 908 160 908 (
    .move 5 8 false 324 1530 1761 (
    .move 5 8 true 908 946 1816 (
    .move 7 8 false 810 1044 1761 (.dead 1 5)))))))) (
    .move 0 6 true 959 618 1268 (
    .fork 1 true 309 (
    .move 1 2 false 951 903 1737 (
    .move 0 1 false 786 117 786 (
    .move 1 0 true 429 189 429 (
    .move 0 6 true 959 618 1388 (
    .move 1 2 false 959 895 1745 (
    .move 0 1 false 786 109 786 (
    .move 1 0 true 446 172 446 (
    .move 0 6 true 959 618 1405 (
    .fork 5 false 1545 (
    .move 5 7 true 651 1068 1437 (
    .move 6 7 false 893 175 893 (
    .move 7 8 false 908 946 1801 (
    .move 0 6 true 984 618 1430 (
    .move 5 7 true 758 1068 1544 (
    .move 6 7 false 905 41 905 (
    .move 6 7 true 324 1530 1754 (.dead 7 8)))))))) (
    .move 2 5 true 951 117 951 (.dead 5 8))))))))))) (
    .move 0 1 false 951 117 951 (
    .move 1 2 false 786 1068 1737 (
    .move 2 1 true 429 189 429 (
    .move 1 5 false 769 1068 1720 (
    .move 1 5 true 429 618 858 (
    .move 1 7 true 959 618 1388 (
    .move 2 5 true 990 78 990 (.dead 5 8)))))))))))))))))))
  | 3, 5 => .move 0 1 false 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 1 4 true 893 343 893 (
    .move 4 7 true 786 1068 1679 (
    .move 6 7 false 786 450 786 (
    .move 7 8 false 786 1068 1572 (
    .move 0 1 false 786 282 786 (
    .move 1 4 true 893 175 893 (
    .move 4 7 true 893 961 1786 (
    .move 6 7 false 786 282 786 (
    .move 1 4 true 893 68 893 (
    .fork 0 true 309 (
    .move 0 1 false 951 117 951 (
    .move 1 2 false 786 1068 1737 (
    .move 1 2 true 429 68 429 (
    .move 4 2 false 846 1008 1737 (
    .move 2 8 true 959 618 1388 (
    .move 4 7 false 276 792 894 (
    .move 7 8 false 884 970 1778 (
    .move 8 7 true 280 1574 1786 (
    .move 2 8 true 993 581 1422 (
    .move 4 6 true 610 961 1503 (
    .move 4 7 false 276 694 894 (
    .move 4 7 true 936 918 1829 (
    .move 6 7 false 936 34 936 (
    .move 6 7 true 243 1611 1829 (
    .move 7 8 false 901 953 1837 (
    .move 8 7 true 396 1458 1829 (
    .move 0 4 true 719 199 893 (
    .move 1 2 false 813 1041 1764 (
    .move 4 1 false 396 645 1014 (
    .move 1 4 true 906 12 906 (
    .move 2 8 true 995 463 1424 (.dead 4 6)))))))))))))))))))))) (
    .move 0 4 false 758 282 758 (
    .move 0 6 true 959 618 1268 (
    .move 6 7 false 810 258 810 (
    .move 7 8 false 786 1068 1596 (
    .move 4 7 true 904 950 1797 (
    .move 0 4 false 767 282 767 (
    .move 1 4 false 312 924 1098 (
    .move 1 4 true 893 57 893 (
    .move 2 4 true 654 296 893 (
    .move 7 4 false 276 960 1098 (
    .move 4 8 true 654 950 1547 (
    .move 6 7 false 810 150 810 (
    .move 6 7 true 280 1574 1797 (
    .move 7 8 false 951 903 1761 (
    .move 0 1 false 786 138 786 (
    .move 1 0 true 382 57 382 (
    .move 0 6 true 988 586 1370 (
    .move 1 2 false 955 899 1741 (
    .move 6 7 false 875 28 875 (
    .move 6 7 true 429 1425 1799 (
    .move 7 8 false 951 903 1826 (
    .move 8 7 true 203 1651 1799 (
    .move 0 1 false 810 89 810 (
    .move 1 0 true 437 57 437 (.dead 0 6))))))))))))))))))))))))))))))))))))
  | 3, 6 => .move 0 1 false 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 1 4 true 893 343 893 (
    .move 2 5 true 786 450 786 (
    .move 4 5 false 893 961 1511 (
    .move 4 7 true 786 1068 1679 (
    .move 5 8 true 786 1068 1572 (
    .move 7 8 false 959 895 1577 (
    .move 0 1 false 786 282 786 (
    .move 1 2 false 893 961 1679 (
    .move 1 4 true 939 129 939 (
    .move 2 5 true 939 129 939 (
    .move 4 5 false 991 863 1609 (.dead 4 7)))))))))))))
  | 3, 7 => .move 0 1 false 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 1 4 true 893 343 893 (
    .move 2 5 true 786 450 786 (
    .move 4 5 false 893 961 1511 (
    .move 5 8 true 786 1068 1572 (
    .move 0 1 false 786 282 786 (
    .move 1 2 false 893 961 1679 (
    .move 1 4 true 939 297 939 (
    .move 2 5 true 939 129 939 (
    .move 4 5 false 954 900 1572 (
    .move 6 4 false 403 497 618 (
    .move 4 6 true 435 1236 1374 (
    .move 8 5 false 403 1451 1639 (
    .move 5 8 true 786 1068 1725 (
    .move 0 1 false 786 175 786 (
    .move 1 2 false 954 900 1740 (
    .move 1 4 true 959 277 959 (
    .move 2 5 true 976 92 976 (
    .move 4 5 false 965 889 1639 (
    .move 6 4 false 446 443 618 (
    .move 4 6 true 457 1236 1416 (
    .move 8 5 false 478 1376 1714 (
    .move 5 8 true 786 1068 1762 (
    .move 0 1 false 786 114 786 (
    .move 1 0 true 435 183 435 (
    .move 1 2 false 983 871 1769 (
    .move 1 4 true 967 183 967 (
    .move 2 5 true 990 78 990 (
    .move 4 5 false 969 885 1714 (
    .move 6 4 false 461 424 618 (
    .move 4 6 true 465 1236 1432 (
    .move 4 8 true 652 1202 1762 (
    .move 8 5 false 503 1351 1739 (
    .move 5 8 true 786 1068 1776 (
    .move 0 1 false 786 85 786 (
    .move 1 0 true 491 127 491 (
    .move 0 4 false 703 85 703 (
    .move 1 2 false 991 863 1777 (
    .move 1 4 true 987 127 987 (
    .move 2 5 true 993 75 993 (
    .move 4 5 false 977 877 1739 (
    .move 6 4 false 498 379 703 (
    .move 4 6 true 480 1202 1467 (
    .move 4 8 false 498 853 1236 (
    .move 4 8 true 761 1093 1776 (
    .move 8 5 false 508 1346 1744 (
    .move 5 8 true 786 1068 1779 (
    .move 0 1 false 786 77 786 (
    .move 1 0 true 505 113 505 (
    .move 0 4 false 808 45 808 (
    .move 0 4 true 521 572 1026 (
    .move 1 2 false 993 861 1779 (
    .move 1 4 true 997 96 1026 (
    .move 4 5 false 994 853 1802 (
    .move 6 4 false 560 293 808 (
    .move 4 6 true 521 1093 1547 (.dead 4 8)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  | 3, 8 => .move 0 1 false 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 1 4 true 893 343 893 (
    .move 2 5 true 786 450 786 (
    .move 4 5 false 893 961 1511 (
    .move 4 7 true 786 1068 1679 (
    .move 6 7 false 786 450 786 (
    .move 0 1 false 786 282 786 (
    .move 1 2 false 893 961 1679 (
    .move 1 4 true 939 129 939 (
    .move 2 5 true 939 297 939 (
    .move 4 5 false 954 900 1572 (
    .move 4 6 true 435 1068 1374 (
    .move 4 7 false 403 833 1021 (
    .move 4 7 true 786 1068 1725 (
    .move 6 7 false 877 359 1021 (
    .move 0 1 false 786 175 786 (
    .move 1 0 true 276 129 276 (
    .move 0 4 true 553 515 939 (
    .move 1 2 false 954 900 1740 (
    .move 1 4 true 959 109 959 (
    .move 2 5 true 959 277 959 (
    .move 4 5 false 960 833 1578 (
    .move 4 6 true 553 1068 1512 (
    .move 4 7 false 446 790 1064 (
    .move 4 7 true 786 1068 1745 (
    .move 6 7 false 939 297 1064 (
    .move 0 1 false 857 43 857 (
    .move 1 0 true 435 80 435 (
    .move 0 4 false 774 16 774 (
    .move 0 4 true 613 455 1048 (
    .move 1 2 false 960 894 1817 (
    .move 1 4 true 992 76 1048 (
    .move 2 5 true 961 275 961 (
    .move 4 5 false 982 790 1756 (
    .move 6 4 false 591 199 774 (
    .move 4 6 true 613 1068 1661 (.dead 4 7)))))))))))))))))))))))))))))))))))))
  | 4, 5 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 3 6 true 786 1068 1572 (
    .move 6 7 false 786 450 786 (
    .move 7 8 false 786 1068 1572 (
    .move 0 1 false 786 282 786 (
    .move 0 3 true 786 282 786 (
    .move 6 7 false 786 282 786 (
    .fork 1 true 309 (
    .move 0 1 false 951 117 951 (
    .move 1 2 false 786 1068 1737 (
    .move 1 2 true 429 189 429 (
    .move 2 8 true 959 618 1388 (
    .move 0 1 false 959 109 959 (
    .move 1 2 false 786 1068 1745 (
    .move 1 2 true 446 172 446 (
    .move 2 8 true 959 618 1405 (
    .fork 3 false 309 (
    .move 0 3 true 951 117 951 (.dead 3 6)) (
    .move 3 7 true 651 1068 1437 (
    .move 6 7 false 908 160 908 (
    .move 7 8 false 893 961 1801 (
    .move 2 8 true 994 618 1440 (
    .move 3 7 true 758 1068 1544 (
    .move 6 7 false 950 11 950 (.dead 7 8)))))))))))))))) (
    .move 3 1 false 651 417 786 (
    .move 1 7 true 959 618 1268 (
    .move 3 6 true 908 946 1694 (
    .move 6 7 false 810 258 810 (
    .move 7 8 false 786 1068 1596 (
    .move 0 3 false 324 93 324 (
    .move 0 3 true 908 38 908 (.dead 1 3)))))))))))))))))
  | 4, 6 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 2 5 true 786 450 786 (
    .move 5 8 true 786 1068 1572 (
    .move 7 8 false 786 1068 1404 (
    .move 0 1 false 786 282 786 (
    .move 2 5 true 786 282 786 (
    .fork 1 true 309 (
    .move 0 1 false 893 175 893 (
    .move 1 2 false 951 903 1844 (
    .move 0 1 false 893 10 893 (
    .move 1 0 true 429 21 429 (
    .move 0 3 false 590 10 590 (
    .move 0 3 true 786 450 1215 (
    .move 1 2 false 959 895 1852 (
    .move 1 2 true 276 6 276 (
    .move 5 2 false 610 1244 1852 (
    .move 2 5 true 786 282 1062 (.dead 3 5))))))))))) (
    .move 1 5 false 651 1068 1437 (
    .move 2 5 true 908 160 908 (
    .move 5 8 true 893 961 1801 (
    .move 1 5 false 758 1068 1544 (
    .move 2 5 true 950 11 950 (
    .move 8 5 false 427 1427 1831 (
    .move 5 8 true 893 961 1843 (
    .move 7 8 false 786 641 1404 (
    .move 7 8 true 587 1267 1843 (
    .move 7 1 false 286 641 904 (
    .move 1 7 true 893 374 1236 (
    .move 2 5 false 276 1578 1848 (
    .move 2 5 true 959 2 959 (.dead 3 7))))))))))))))))))))))
  | 4, 7 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 2 5 true 786 450 786 (
    .move 3 6 true 786 1068 1572 (
    .move 5 8 true 786 1068 1572 (
    .move 0 1 false 786 282 786 (
    .move 0 3 true 786 282 786 (
    .move 2 5 true 786 282 786 (
    .fork 1 true 309 (
    .move 0 1 false 951 117 951 (.dead 1 2)) (
    .move 3 1 false 651 417 786 (
    .move 1 5 false 651 1068 1437 (
    .move 2 5 true 908 160 908 (
    .move 5 8 true 786 1068 1694 (
    .move 0 3 true 908 160 908 (
    .move 3 6 true 786 1068 1694 (
    .fork 6 false 309 (
    .move 6 3 false 324 93 324 (
    .move 3 6 true 908 946 1816 (
    .move 0 3 false 324 93 324 (
    .move 0 3 true 908 38 908 (.dead 1 3))))) (
    .move 3 6 false 324 294 324 (
    .move 6 8 false 987 618 1311 (
    .move 0 3 true 955 113 955 (
    .move 3 6 false 437 181 437 (
    .move 3 6 true 786 1068 1741 (
    .move 5 8 true 839 1015 1747 (
    .move 6 8 false 993 618 1430 (
    .move 0 3 true 959 109 959 (
    .move 1 5 false 708 1068 1494 (
    .move 2 5 true 932 83 932 (
    .move 3 6 false 446 172 446 (
    .move 3 6 true 786 1068 1745 (
    .move 8 5 false 387 1467 1817 (
    .move 5 8 true 905 949 1837 (
    .move 6 8 false 994 473 1440 (.dead 2 5))))))))))))))))))))))))))))))))
  | 4, 8 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 2 5 true 786 450 786 (
    .move 3 6 true 786 1068 1572 (
    .move 6 7 false 786 450 786 (
    .move 0 1 false 786 282 786 (
    .move 0 3 true 786 282 786 (
    .fork 1 true 309 (
    .move 0 1 false 951 117 951 (
    .move 1 2 false 893 961 1844 (
    .move 1 2 true 429 21 429 (
    .move 5 2 false 590 1264 1844 (
    .move 2 5 true 786 450 1215 (
    .move 3 5 false 893 371 1236 (
    .move 3 6 true 893 961 1679 (.dead 5 7)))))))) (
    .move 3 1 false 651 417 786 (
    .move 3 6 true 893 961 1679 (
    .move 0 3 true 908 53 908 (
    .move 3 1 false 758 310 786 (
    .move 3 6 false 324 126 324 (
    .move 3 6 true 893 961 1801 (
    .move 6 7 false 786 450 1110 (
    .move 7 6 true 410 1444 1801 (
    .move 3 0 false 276 6 276 (
    .move 0 3 true 959 2 959 (
    .move 1 7 true 893 551 1236 (
    .move 3 6 false 446 4 446 (
    .move 3 6 true 893 961 1852 (.dead 5 7))))))))))))))))))))))
  | 5, 6 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 1 4 true 893 343 893 (
    .move 3 4 false 893 343 893 (
    .move 4 7 true 786 1068 1679 (
    .move 7 8 false 786 1068 1404 (
    .move 0 1 false 893 175 893 (
    .move 0 3 true 939 297 939 (
    .move 1 2 false 786 1068 1679 (
    .move 1 4 true 939 129 939 (
    .move 3 4 false 954 282 954 (
    .move 7 4 false 403 833 1021 (
    .move 4 7 true 786 1068 1725 (
    .move 4 8 false 403 1236 1424 (
    .move 4 8 true 553 1068 1492 (
    .move 7 8 false 932 833 1550 (
    .move 0 1 false 954 114 954 (
    .move 0 3 true 959 277 959 (
    .move 1 2 false 786 1068 1740 (
    .move 1 2 true 435 129 435 (
    .move 1 4 true 959 109 959 (
    .move 4 2 false 774 1080 1795 (
    .move 2 4 true 553 515 988 (
    .move 3 4 false 968 112 1021 (.dead 4 7)))))))))))))))))))))))))
  | 5, 7 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 1 4 true 893 343 893 (
    .move 3 4 false 893 343 893 (
    .move 3 6 true 786 1068 1572 (
    .move 0 1 false 893 175 893 (
    .move 0 3 true 939 129 939 (
    .move 1 2 false 786 1068 1679 (
    .move 1 4 true 939 297 939 (
    .move 3 4 false 954 282 954 (
    .move 3 6 false 403 215 403 (
    .move 3 6 true 786 1068 1725 (
    .move 4 8 false 403 1236 1357 (
    .move 4 8 true 435 1236 1374 (
    .move 0 1 false 954 114 954 (
    .move 0 3 true 976 92 976 (
    .move 1 2 false 786 1068 1740 (
    .move 1 2 true 435 183 435 (
    .move 1 4 true 959 183 959 (
    .move 3 4 false 965 215 965 (
    .move 3 6 false 478 140 478 (
    .move 3 6 true 786 1068 1762 (
    .move 4 6 true 652 1202 1762 (
    .move 4 8 false 446 1236 1411 (
    .move 4 8 true 457 1202 1416 (
    .move 0 1 false 983 85 983 (
    .move 0 3 true 990 78 990 (
    .move 1 2 false 786 1068 1769 (
    .move 1 2 true 491 127 491 (
    .move 1 4 true 967 127 967 (
    .move 4 2 false 703 1151 1769 (
    .move 3 4 false 977 140 977 (
    .move 3 6 false 503 115 503 (
    .move 3 6 true 786 1068 1776 (
    .move 4 6 true 761 1093 1776 (
    .move 4 8 false 461 1151 1438 (
    .move 4 8 true 480 1093 1447 (
    .move 0 1 false 991 77 991 (
    .move 0 3 true 993 75 993 (
    .move 1 2 false 786 1068 1777 (
    .move 1 2 true 505 113 505 (
    .move 1 4 true 987 106 987 (
    .move 4 2 false 808 1046 1785 (
    .move 2 4 true 480 613 987 (
    .move 3 4 false 994 52 994 (
    .move 3 6 false 508 52 508 (
    .move 3 6 true 786 1068 1779 (
    .move 6 4 false 498 548 1006 (
    .move 4 6 true 842 1012 1829 (
    .move 4 8 false 498 1046 1504 (
    .move 4 8 true 529 1012 1516 (
    .move 0 1 false 994 74 994 (
    .move 0 3 true 997 71 997 (
    .move 1 2 false 790 1064 1785 (
    .move 1 2 true 510 103 510 (
    .move 1 4 true 998 14 998 (.dead 2 4)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  | 5, 8 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 1 4 true 893 343 893 (
    .move 3 4 false 893 343 893 (
    .move 3 6 true 786 1068 1572 (
    .move 4 7 true 786 1068 1679 (
    .move 6 7 false 959 277 959 (
    .move 0 1 false 893 175 893 (
    .move 0 3 true 939 129 939 (
    .move 1 2 false 786 1068 1679 (
    .move 1 4 true 939 129 939 (
    .move 3 4 false 991 245 991 (.dead 3 6)))))))))))))
  | 6, 7 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 1 4 true 893 343 893 (
    .move 2 5 true 786 450 786 (
    .move 3 4 false 893 343 893 (
    .move 4 5 false 893 961 1786 (
    .move 5 8 true 786 1068 1572 (
    .move 0 1 false 893 175 893 (
    .move 0 3 true 939 297 939 (
    .move 1 2 false 893 961 1786 (
    .move 1 4 true 997 239 997 (
    .move 2 5 true 997 71 997 (
    .move 3 4 false 954 7 954 (
    .move 3 4 true 276 960 1215 (.dead 4 5)))))))))))))))
  | 6, 8 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 1 4 true 893 343 893 (
    .move 2 5 true 786 450 786 (
    .move 3 4 false 893 343 893 (
    .move 4 5 false 893 961 1786 (
    .move 4 7 true 939 915 1832 (
    .move 0 1 false 893 175 893 (
    .move 0 3 true 939 297 939 (
    .move 1 2 false 893 961 1786 (.dead 1 4)))))))))))
  | 7, 8 => .move 0 1 false 786 450 786 (
    .move 0 3 true 786 450 786 (
    .move 1 2 false 786 1068 1572 (
    .move 1 4 true 893 343 893 (
    .move 2 5 true 786 450 786 (
    .move 3 4 false 893 343 893 (
    .move 3 6 true 786 1068 1572 (
    .move 4 5 false 893 961 1786 (
    .move 0 1 false 893 175 893 (
    .move 0 3 true 939 129 939 (
    .move 1 2 false 893 961 1786 (
    .move 1 4 true 997 239 997 (
    .move 2 5 true 997 239 997 (
    .move 3 4 false 954 7 954 (
    .move 3 4 true 276 960 1215 (
    .move 3 6 false 403 7 403 (
    .move 3 6 true 786 960 1725 (.dead 4 5)))))))))))))))))
  | _, _ => .dead 0 0
-- END GENERATED CERTIFICATES

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem checked : ∀ a b : I, a < b → check a b (witness a b) initial = true := by
  decide +kernel

private theorem ordered (a b : I) (hOrder : a < b) (x y : I → ℝ)
    (box : ∀ i, i ≠ a → i ≠ b →
      (((i.val % 3) * 618 : ℕ) : ℝ) ≤ x i ∧ x i ≤ (((i.val % 3 + 1) * 618 : ℕ) : ℝ) ∧
      (((i.val / 3) * 618 : ℕ) : ℝ) ≤ y i ∧ y i ≤ (((i.val / 3 + 1) * 618 : ℕ) : ℝ))
    (apart : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → i ≠ j →
      (1000000 : ℝ) ≤ (x i - x j)^2 + (y i - y j)^2) : False := by
  let p : Points := fun i d => if d then y i else x i
  have fit : Fits a b p initial := by
    intro i hi d
    have r := box i hi.1 hi.2
    cases d
    · change ((↑(i.val % 3 * 618) : ℤ) : ℝ) ≤ x i ∧
        x i ≤ ((↑((i.val % 3 + 1) * 618) : ℤ) : ℝ)
      simpa only [Int.cast_natCast] using And.intro r.1 r.2.1
    · change ((↑(i.val / 3 * 618) : ℤ) : ℝ) ≤ y i ∧
        y i ≤ ((↑((i.val / 3 + 1) * 618) : ℤ) : ℝ)
      simpa only [Int.cast_natCast] using r.2.2
  have sep : Apart a b p := by
    intro i j li lj ij d
    have r := apart i j li.1 li.2 lj.1 lj.2 ij
    cases d <;> dsimp [p] <;> nlinarith only [r]
  exact sound sep (witness a b) initial (checked a b hOrder) fit

/-- The seven occupied 618-cells cannot contain seven points all separated by 1000. -/
theorem no_layout (a b : Fin 9) (hab : a ≠ b) (x y : Fin 9 → ℝ)
    (box : ∀ i, i ≠ a → i ≠ b →
      (((i.val % 3) * 618 : ℕ) : ℝ) ≤ x i ∧ x i ≤ (((i.val % 3 + 1) * 618 : ℕ) : ℝ) ∧
      (((i.val / 3) * 618 : ℕ) : ℝ) ≤ y i ∧ y i ≤ (((i.val / 3 + 1) * 618 : ℕ) : ℝ))
    (apart : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → i ≠ j →
      (1000000 : ℝ) ≤ (x i - x j)^2 + (y i - y j)^2) : False := by
  by_cases h : a.val < b.val
  · exact ordered a b h x y box apart
  · have ne : a.val ≠ b.val := fun eq => hab (Fin.ext eq)
    have hba : b.val < a.val := by omega
    exact ordered b a hba x y (fun i hb ha => box i ha hb)
      (fun i j hbi hai hbj haj ij => apart i j hai hbi haj hbj ij)

#print axioms no_layout

end CentralCertificate
