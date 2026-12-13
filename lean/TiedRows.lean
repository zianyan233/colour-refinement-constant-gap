import TiedBasic
namespace TiedTips
open Vtx
variable {h t : Nat}

theorem next_alikeA (hh : 2 ≤ h) (s : Slow h t) :
    ∀ j, 1 ≤ j → j ≤ h → (t+1) < 3*h+j → ∀ b d, cr (rail h) (t+1) (A j b) = cr (rail h) (t+1) (A j d) := by
  intro j lo hi cut b d
  refine atNext.mpr ⟨s.alikeA j lo hi (by omega) b d,?_⟩
  by_cases l : j = 1
  · subst j
    simp only [rail, ↓reduceIte, List.map_cons, List.map_nil]
    have wd (z : Bool) : cr (rail h) t (spoke b z) = cr (rail h) t (spoke d z) := by
      have bc := s.eqBC 1 (by omega) (by omega) (by omega) z
      cases b <;> cases d <;> first | rfl | exact bc | exact bc.symm
    apply List.Perm.of_eq
    rw [s.alikeA 2 (by omega) (by omega) (by omega) b d,wd false,wd true]
  · by_cases r : j = h
    · subst j
      simp only [rail, if_neg l, ↓reduceIte, List.map_cons, List.map_nil]
      apply List.Perm.of_eq
      rw [s.alikeA (h-1) (by omega) (by omega) (by omega) b d,
        s.alikeB h (by omega) (by omega) (by omega) b d]
    · simp only [rail, if_neg l, if_neg r, List.map_cons, List.map_nil]
      apply List.Perm.of_eq
      rw [s.alikeA (j-1) (by omega) (by omega) (by omega) b d,
        s.alikeA (j+1) (by omega) (by omega) (by omega) b d,
        s.alikeA j lo hi (by omega) (!b) (!d)]

theorem next_alikeB (hh : 2 ≤ h) (s : Slow h t) :
    ∀ j, 1 ≤ j → j ≤ h → (t+1)+j < 5*h+1 → ∀ b d, cr (rail h) (t+1) (B j b) = cr (rail h) (t+1) (B j d) := by
  intro j lo hi cut b d
  refine atNext.mpr ⟨s.alikeB j lo hi (by omega) b d,?_⟩
  by_cases l : j = 1
  · subst j
    simp only [rail, ↓reduceIte, List.map_cons, List.map_nil]
    apply List.Perm.of_eq
    rw [s.alikeB 2 (by omega) (by omega) (by omega) b d,
      s.alikeD (by omega) b d]
  · by_cases r : j = h
    · subst j
      simp only [rail, if_neg l, ↓reduceIte, List.map_cons, List.map_nil]
      apply List.Perm.of_eq
      rw [s.alikeB (h-1) (by omega) (by omega) (by omega) b d,
        s.alikeA h (by omega) (by omega) (by omega) b d]
    · simp only [rail, if_neg l, if_neg r, List.map_cons, List.map_nil]
      apply List.Perm.of_eq
      rw [s.alikeB (j-1) (by omega) (by omega) (by omega) b d,
        s.alikeB (j+1) (by omega) (by omega) (by omega) b d,
        s.alikeB j lo hi (by omega) (!b) (!d)]

theorem next_alikeC (hh : 2 ≤ h) (s : Slow h t) :
    ∀ j, 1 ≤ j → j ≤ h → (t+1) < 5*h+1+j → ∀ b d, cr (rail h) (t+1) (C j b) = cr (rail h) (t+1) (C j d) := by
  intro j lo hi cut b d
  refine atNext.mpr ⟨s.alikeC j lo hi (by omega) b d,?_⟩
  by_cases l : j = 1
  · subst j
    simp only [rail, ↓reduceIte, List.map_cons, List.map_nil]
    apply List.Perm.of_eq
    rw [s.alikeC 2 (by omega) (by omega) (by omega) b d,
      s.alikeD (by omega) b d]
  · by_cases r : j = h
    · subst j
      simp only [rail, if_neg l, ↓reduceIte, List.map_cons, List.map_nil]
      apply List.Perm.of_eq
      rw [s.alikeC (h-1) (by omega) (by omega) (by omega) b d,
        s.alikeC h lo hi (by omega) (!b) (!d)]
    · simp only [rail, if_neg l, if_neg r, List.map_cons, List.map_nil]
      apply List.Perm.of_eq
      rw [s.alikeC (j-1) (by omega) (by omega) (by omega) b d,
        s.alikeC (j+1) (by omega) (by omega) (by omega) b d,
        s.alikeC j lo hi (by omega) (!b) (!d)]

theorem next_alikeD (hh : 2 ≤ h) (s : Slow h t) :
    (t+1) < 5*h+1 → ∀ b d, cr (rail h) (t+1) (D b) = cr (rail h) (t+1) (D d) := by
  intro cut b d
  refine atNext.mpr ⟨s.alikeD (by omega) b d,?_⟩
  simp only [rail, List.map_cons, List.map_nil]
  apply List.Perm.of_eq
  rw [s.alikeB 1 (by omega) (by omega) (by omega) b d,
    s.alikeC 1 (by omega) (by omega) (by omega) b d,
    s.alikeD (by omega) (!b) (!d)]

end TiedTips
