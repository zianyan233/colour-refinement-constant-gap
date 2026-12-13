import TiedSlow

namespace TiedTips
open Vtx
variable {h t j : Nat}

theorem diffAD (hh : 2 ≤ h) (lo : 1 ≤ j) (hi : j ≤ h) (time : t+j = h+1) :
    cr (rail h) t (A j false) ≠ cr (rail h) t (D false) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    intro e
    by_cases last : j = h
    · subst j
      have a := oldDegree e
      simp [rail, show h ≠ 1 by omega] at a
    have p := (atNext.mp e).2
    have d := (slow hh t).toD hh (by omega) false
    have near : A (j+1) false ∈ rail h (A j false) := by
      by_cases first : j = 1
      · subst j; simp [rail]
      · simp [rail,first,last]
    have mem : cr (rail h) t (A (j+1) false) ∈ (rail h (D false)).map (cr (rail h) t) :=
      p.mem_iff.mp (List.mem_map_of_mem near)
    simp only [rail,List.map_cons,List.map_nil] at mem
    rw [d.1, d.2, (slow hh t).alikeD (by omega) (!false) false] at mem
    apply ih (j:=j+1) (by omega) (by omega) (by omega)
    simpa using mem

theorem diffAB (hh : 2 ≤ h) (lo : 1 ≤ j) (hi : j ≤ h) (time : t = h+j) :
    cr (rail h) t (A j false) ≠ cr (rail h) t (B j false) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    intro e
    have p := (atNext.mp e).2
    have s := slow hh t
    by_cases first : j = 1
    · subst j
      simp only [rail,↓reduceIte,List.map_cons,List.map_nil] at p
      rw [s.eqAB 2 (by omega) (by omega) (by omega) false,
        s.spokeA hh (by omega) false false false,s.spokeA hh (by omega) false true false] at p
      exact diffAD hh (j:=1) (t:=t) (by omega) (by omega) (by omega) (permFirst p.cons_inv)
    apply ih (j:=j-1) (by omega) (by omega) (by omega)
    by_cases last : j = h
    · subst j
      simp only [rail,if_neg first,↓reduceIte,List.map_cons,List.map_nil] at p
      rw [s.eqAB h lo hi (by omega) false] at p
      exact permFirst p
    · simp only [rail,if_neg first,if_neg last,List.map_cons,List.map_nil] at p
      rw [s.eqAB (j+1) (by omega) (by omega) (by omega) false,
        s.eqAB j lo hi (by omega) (!false)] at p
      exact permFirst p

theorem diffBC (hh : 2 ≤ h) (lo : 1 ≤ j) (hi : j ≤ h) (time : t+j = 3*h+1) :
    cr (rail h) t (B j false) ≠ cr (rail h) t (C j false) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    intro e
    have p := (atNext.mp e).2
    have s := slow hh t
    by_cases first : j = 1
    · subst j
      simp only [rail,↓reduceIte,List.map_cons,List.map_nil] at p
      rw [s.alikeA 1 lo hi (by omega) false true] at p
      exact ih (j:=2) (by omega) (by omega) (by omega) (permFirst p)
    by_cases last : j = h
    · subst j
      simp only [rail,if_neg first,↓reduceIte,List.map_cons,List.map_nil] at p
      rw [s.eqBC (h-1) (by omega) (by omega) (by omega) false,
        s.alikeC h lo hi (by omega) (!false) false,
        ← s.eqBC h lo hi (by omega) false] at p
      exact diffAB hh (j:=h) (t:=t) lo hi (by omega) (permFirst p.cons_inv)
    simp only [rail,if_neg first,if_neg last,List.map_cons,List.map_nil] at p
    rw [s.eqBC (j-1) (by omega) (by omega) (by omega) false,
      s.eqBC j lo hi (by omega) (!false)] at p
    exact ih (j:=j+1) (by omega) (by omega) (by omega) (permFirst p.cons_inv)

end TiedTips
