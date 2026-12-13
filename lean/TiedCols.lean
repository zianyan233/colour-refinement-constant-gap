import TiedBasic

namespace TiedTips
open Vtx
variable {h t : Nat}

theorem Slow.spokeA (s : Slow h t) (hh : 2 ≤ h) (ht : t < h+1)
    (b d e : Bool) : cr (rail h) t (spoke b d) = cr (rail h) t (A 1 e) := by
  have aa := s.alikeA 1 (by omega) (by omega) (by omega) d e
  have ab := s.eqAB 1 (by omega) (by omega) (by omega) d
  have bc := s.eqBC 1 (by omega) (by omega) (by omega) d
  cases b
  · exact ab.symm.trans aa
  · exact bc.symm.trans (ab.symm.trans aa)

theorem Slow.toD (s : Slow h t) (hh : 2 ≤ h) (ht : t < h) (b : Bool) :
    cr (rail h) t (B 1 b) = cr (rail h) t (D b) ∧ cr (rail h) t (C 1 b) = cr (rail h) t (D b) := by
  have bd := (s.eqAB 1 (by omega) (by omega) (by omega) b).symm.trans
    (s.eqAD 1 (by omega) (by omega) (by omega) b)
  exact ⟨bd, (s.eqBC 1 (by omega) (by omega) (by omega) b).symm.trans bd⟩

theorem next_eqBC (hh : 2 ≤ h) (s : Slow h t) :
    ∀ j, 1 ≤ j → j ≤ h → (t+1)+j < 3*h+1 → ∀ b, cr (rail h) (t+1) (B j b) = cr (rail h) (t+1) (C j b) := by
  intro j lo hi cut b
  refine atNext.mpr ⟨s.eqBC j lo hi (by omega) b,?_⟩
  by_cases l : j = 1
  · subst j
    simp only [rail, ↓reduceIte, List.map_cons, List.map_nil]
    apply List.Perm.of_eq
    rw [s.eqBC 2 (by omega) (by omega) (by omega) b,
      s.alikeA 1 (by omega) (by omega) (by omega) false true]
  · by_cases r : j = h
    · subst j
      simp only [rail, if_neg l, ↓reduceIte, List.map_cons, List.map_nil]
      apply List.Perm.of_eq
      rw [s.eqBC (h-1) (by omega) (by omega) (by omega) b,
        s.eqAB h lo hi (by omega) b,s.eqBC h lo hi (by omega) b,
        s.alikeC h lo hi (by omega) b (!b)]
    · simp only [rail, if_neg l, if_neg r, List.map_cons, List.map_nil]
      apply List.Perm.of_eq
      rw [s.eqBC (j-1) (by omega) (by omega) (by omega) b,
        s.eqBC (j+1) (by omega) (by omega) (by omega) b,
        s.eqBC j lo hi (by omega) (!b)]

theorem next_eqAB (hh : 2 ≤ h) (s : Slow h t) :
    ∀ j, 1 ≤ j → j ≤ h → (t+1) < h+j → ∀ b, cr (rail h) (t+1) (A j b) = cr (rail h) (t+1) (B j b) := by
  intro j lo hi cut b
  refine atNext.mpr ⟨s.eqAB j lo hi (by omega) b,?_⟩
  by_cases l : j = 1
  · subst j
    simp only [rail, ↓reduceIte, List.map_cons, List.map_nil]
    apply List.Perm.of_eq
    rw [s.eqAB 2 (by omega) (by omega) (by omega) b,
      s.spokeA hh (by omega) b false b,s.spokeA hh (by omega) b true false,
      s.eqAD 1 (by omega) (by omega) (by omega) b]
  · by_cases r : j = h
    · subst j
      simp only [rail, if_neg l, ↓reduceIte, List.map_cons, List.map_nil]
      apply List.Perm.of_eq
      rw [s.eqAB (h-1) (by omega) (by omega) (by omega) b,
        s.eqAB h lo hi (by omega) b]
    · simp only [rail, if_neg l, if_neg r, List.map_cons, List.map_nil]
      apply List.Perm.of_eq
      rw [s.eqAB (j-1) (by omega) (by omega) (by omega) b,
        s.eqAB (j+1) (by omega) (by omega) (by omega) b,
        s.eqAB j lo hi (by omega) (!b)]

theorem next_eqAD (hh : 2 ≤ h) (s : Slow h t) :
    ∀ j, 1 ≤ j → j ≤ h → (t+1)+j ≤ h → ∀ b, cr (rail h) (t+1) (A j b) = cr (rail h) (t+1) (D b) := by
  intro j lo hi cut b
  refine atNext.mpr ⟨s.eqAD j lo hi (by omega) b,?_⟩
  have bd := s.toD hh (by omega) b
  have dd := s.alikeD (by omega) (!b) b
  by_cases l : j = 1
  · subst j
    simp only [rail, ↓reduceIte, List.map_cons, List.map_nil]
    apply List.Perm.of_eq
    rw [bd.1,bd.2,dd, s.eqAD 2 (by omega) (by omega) (by omega) b,
      s.spokeA hh (by omega) b false b,s.spokeA hh (by omega) b true b,
      s.eqAD 1 (by omega) (by omega) (by omega) b]
  · have r : j ≠ h := by omega
    simp only [rail, if_neg l, if_neg r, List.map_cons, List.map_nil]
    apply List.Perm.of_eq
    rw [bd.1,bd.2, s.eqAD (j-1) (by omega) (by omega) (by omega) b,
      s.eqAD (j+1) (by omega) (by omega) (by omega) b,
      s.eqAD j lo hi (by omega) (!b)]

end TiedTips
