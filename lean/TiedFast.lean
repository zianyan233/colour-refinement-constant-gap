import TiedStarts
namespace TiedTips
open Vtx
variable {h t j : Nat}

theorem diffA (hh : 2 ≤ h) (lo : 1 ≤ j) (hi : j ≤ h) (time : t = 3*h+j) :
    cr (rail h) t (A j false) ≠ cr (rail h) t (A j true) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    intro e
    have p := (atNext.mp e).2
    have s := slow hh t
    by_cases first : j = 1
    · subst j
      simp only [rail,↓reduceIte,List.map_cons,List.map_nil,spoke,Bool.false_eq_true] at p
      rw [s.alikeA 2 (by omega) (by omega) (by omega) false true,
        s.alikeB 1 lo hi (by omega) true false,
        s.alikeC 1 lo hi (by omega) true false] at p
      exact diffBC hh (j:=1) (t:=t) lo hi (by omega) (permDouble p.cons_inv)
    apply ih (j:=j-1) (by omega) (by omega) (by omega)
    by_cases last : j = h
    · subst j
      simp only [rail,if_neg first,↓reduceIte,List.map_cons,List.map_nil] at p
      rw [s.alikeB h lo hi (by omega) false true] at p
      exact permFirst p
    · simp only [rail,if_neg first,if_neg last,List.map_cons,List.map_nil] at p
      rw [s.alikeA (j+1) (by omega) (by omega) (by omega) false true,
        s.alikeA j lo hi (by omega) (!false) (!true)] at p
      exact permFirst p

theorem diffB (hh : 2 ≤ h) (lo : 1 ≤ j) (hi : j ≤ h) (time : t+j = 5*h+1) :
    cr (rail h) t (B j false) ≠ cr (rail h) t (B j true) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    intro e
    have p := (atNext.mp e).2
    have s := slow hh t
    by_cases first : j = 1
    · subst j
      simp only [rail,↓reduceIte,List.map_cons,List.map_nil] at p
      rw [s.alikeD (by omega) false true] at p
      exact ih (j:=2) (by omega) (by omega) (by omega) (permFirst p)
    by_cases last : j = h
    · subst j
      simp only [rail,if_neg first,↓reduceIte,List.map_cons,List.map_nil] at p
      rw [s.alikeB (h-1) (by omega) (by omega) (by omega) false true] at p
      exact diffA hh (j:=h) (t:=t) lo hi (by omega) (permFirst p.cons_inv)
    simp only [rail,if_neg first,if_neg last,List.map_cons,List.map_nil] at p
    rw [s.alikeB (j-1) (by omega) (by omega) (by omega) false true,
      s.alikeB j lo hi (by omega) (!false) (!true)] at p
    exact ih (j:=j+1) (by omega) (by omega) (by omega) (permFirst p.cons_inv)

theorem diffD (hh : 2 ≤ h) (time : t = 5*h+1) :
    cr (rail h) t (D false) ≠ cr (rail h) t (D true) := by
  subst t
  intro e
  have p := (atNext.mp e).2
  have s := slow hh (5*h)
  simp only [rail,List.map_cons,List.map_nil] at p
  rw [s.alikeD (by omega) (!false) (!true),
      s.alikeC 1 (by omega) (by omega) (by omega) false true] at p
  exact diffB hh (j:=1) (t:=5*h) (by omega) (by omega) (by omega) (permFirst p)

theorem diffC (hh : 2 ≤ h) (lo : 1 ≤ j) (hi : j ≤ h) (time : t = 5*h+1+j) :
    cr (rail h) t (C j false) ≠ cr (rail h) t (C j true) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    intro e
    have p := (atNext.mp e).2
    have s := slow hh t
    by_cases first : j = 1
    · subst j
      simp only [rail,↓reduceIte,List.map_cons,List.map_nil] at p
      rw [s.alikeC 2 (by omega) (by omega) (by omega) false true] at p
      exact diffD hh (t:=t) (by omega) (permFirst p.cons_inv)
    apply ih (j:=j-1) (by omega) (by omega) (by omega)
    by_cases last : j = h
    · subst j
      simp only [rail,if_neg first,↓reduceIte,List.map_cons,List.map_nil] at p
      rw [s.alikeC h lo hi (by omega) (!false) (!true)] at p
      exact permFirst p
    · simp only [rail,if_neg first,if_neg last,List.map_cons,List.map_nil] at p
      rw [s.alikeC (j+1) (by omega) (by omega) (by omega) false true,
        s.alikeC j lo hi (by omega) (!false) (!true)] at p
      exact permFirst p

theorem terminal (hh : 2 ≤ h) :
    (∀ t < 6*h+1, ∀ b d, cr (rail h) t (C h b) = cr (rail h) t (C h d)) ∧
      cr (rail h) (6*h+1) (C h false) ≠ cr (rail h) (6*h+1) (C h true) := by
  exact ⟨fun t ht => (slow hh t).alikeC h (by omega) (by omega) (by omega),
    diffC hh (by omega) (by omega) (by omega)⟩

end TiedTips
