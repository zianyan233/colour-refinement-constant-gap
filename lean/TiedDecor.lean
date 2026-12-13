import TiedBasic

namespace TiedTips

inductive Site (V : Type) where
  | core (v : V)
  | arm (v : V) (b : Bool) (j : Nat)
  | pad (i : Nat)
  deriving DecidableEq
open Site

variable {V : Type} {N : V → List V} {L t j T : Nat} {x y : V} {b d : Bool}

def wire (N : V → List V) (L : Nat) (σ : V → V) : Site V → List (Site V)
  | core v =>
    if (N v).length = 2 then
      arm v false 1 :: arm v true 1 :: (N v).map core
    else (N v).map core
  | arm v a i =>
    [if i = 1 then core v else arm v a (i-1),
     if i = L then arm (σ v) (!a) i else arm v a (i+1)]
  | pad _ => []

theorem wireDeg (N : V → List V) (L : Nat) (x : V) :
    (wire N L id (core x)).length =
      if (N x).length = 2 then (N x).length + 2 else (N x).length := by
  by_cases a : (N x).length = 2 <;> simp [wire, a]

theorem shadow (e : cr (wire N L id) t (core x) = cr (wire N L id) t (core y)) :
    ∀ (j : Nat) (b d : Bool), cr (wire N L id) t (arm x b j) =
      cr (wire N L id) t (arm y d j) := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro j b d
    have o := prev e
    have eqs := ih o
    refine atNext.mpr ⟨eqs j b d, List.Perm.of_eq ?_⟩
    simp only [wire, List.map_cons, List.map_nil, id_eq]
    apply consEq
    · split
      · exact o
      · exact eqs _ _ _
    · refine consEq ?_ rfl
      split <;> exact eqs _ _ _

theorem wiredStep (deg : (N x).length = (N y).length)
    (e : cr (wire N L id) t (core x) = cr (wire N L id) t (core y)) :
    ((wire N L id (core x)).map (cr (wire N L id) t)).Perm
      ((wire N L id (core y)).map (cr (wire N L id) t)) ↔
    ((N x).map (cr (wire N L id) t ∘ core)).Perm
      ((N y).map (cr (wire N L id) t ∘ core)) := by
  by_cases a : (N y).length = 2
  · have a' := deg.trans a
    simp only [wire, if_pos a, if_pos a', List.map_cons, List.map_map]
    rw [shadow e 1 false false,shadow e 1 true true]
    exact ⟨fun p => p.cons_inv.cons_inv, fun p => .cons _ (.cons _ p)⟩
  · have a' : (N x).length ≠ 2 := fun he => a (deg.symm.trans he)
    simp only [wire, if_neg a, if_neg a', List.map_map]

theorem coreTransfer (bound : ∀ x, (N x).length ≤ 3) :
    cr (wire N L id) t (core x) = cr (wire N L id) t (core y) ↔
      cr N t x = cr N t y := by
  induction t generalizing x y with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ t ih =>
    constructor
    · intro e
      have d := oldDegree e
      rw [wireDeg,wireDeg] at d
      have hx := bound x
      have hy := bound y
      have same : (N x).length = (N y).length := by
        split at d <;> split at d <;> omega
      have p := (wiredStep same (prev e)).mp (atNext.mp e).2
      exact atNext.mpr ⟨(ih (x:=x) (y:=y)).mp (prev e),
        liftMap (cr (wire N L id) t ∘ core) (cr N t)
          (fun u v a => (ih (x:=u) (y:=v)).mp a) p⟩
    · intro e
      have o := (ih (x:=x) (y:=y)).mpr (prev e)
      exact atNext.mpr ⟨o,(wiredStep (oldDegree e) o).mpr
        (liftMap (cr N t) (cr (wire N L id) t ∘ core)
          (fun u v a => (ih (x:=u) (y:=v)).mpr a) (atNext.mp e).2)⟩

theorem armSlow (early : ∀ i < T, cr (wire N L id) i (core x) =
    cr (wire N L id) i (core y)) (lo : 1 ≤ j) (hi : j ≤ L) (cut : t < T+j) :
    ∀ b d, cr (wire N L id) t (arm x b j) = cr (wire N L id) t (arm y d j) := by
  induction t generalizing j with
  | zero => intros; rfl
  | succ t ih =>
    intro b d
    refine atNext.mpr ⟨ih lo hi (by omega) b d, List.Perm.of_eq ?_⟩
    simp only [wire, List.map_cons, List.map_nil, id_eq]
    apply consEq
    · split
      · exact early t (by omega)
      · exact ih (j:=j-1) (by omega) (by omega) (by omega) b d
    · refine consEq ?_ rfl
      split
      · exact ih lo hi (by omega) (!b) (!d)
      · exact ih (j:=j+1) (by omega) (by omega) (by omega) b d

theorem armFast (early : ∀ i < T, cr (wire N L id) i (core x) =
    cr (wire N L id) i (core y))
    (diff : cr (wire N L id) T (core x) ≠ cr (wire N L id) T (core y))
    (lo : 1 ≤ j) (hi : j ≤ L) (time : t = T+j) : ∀ b d,
    cr (wire N L id) t (arm x b j) ≠ cr (wire N L id) t (arm y d j) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    intro b d e
    have p := (atNext.mp e).2
    have out :
        cr (wire N L id) t (if j = L then arm x (!b) j else arm x b (j+1)) =
        cr (wire N L id) t (if j = L then arm y (!d) j else arm y d (j+1)) := by
      split
      · exact armSlow early lo hi (by omega) _ _
      · exact armSlow early (j:=j+1) (by omega) (by omega) (by omega) _ _
    simp only [wire, List.map_cons, List.map_nil, id_eq] at p
    rw [out] at p
    have old := permFirst p
    split at old
    · have tm : t = T := by omega
      subst t
      exact diff old
    · exact ih (j:=j-1) (by omega) (by omega) (by omega) b d old

end TiedTips
