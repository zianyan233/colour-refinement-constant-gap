import TiedDecor

namespace TiedTips
open Site

variable {V : Type} {N : V → List V} {L t T : Nat} {x y : V}

def unionAdj (F G : V → List V) : Bool × V → List (Bool × V)
  | (false,v) => (F v).map (Prod.mk false)
  | (true,v) => (G v).map (Prod.mk true)

def firstAt (F G : V → List V) (vs : List V) (s : Nat) : Prop :=
  (∀ t < s, hist (unionAdj F G) (vs.map (Prod.mk false)) t =
    hist (unionAdj F G) (vs.map (Prod.mk true)) t) ∧
  hist (unionAdj F G) (vs.map (Prod.mk false)) s ≠
    hist (unionAdj F G) (vs.map (Prod.mk true)) s

theorem embedCR {W : Type} {F : V → List V} {G : W → List W} (f : V → W)
    (h : ∀ v, G (f v) = (F v).map f) (t : Nat) :
    cr G t ∘ f = cr F t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    have old : cr G t (f x) = cr F t x := congrFun ih x
    change (cr G t (f x),bag ((G (f x)).map (cr G t))) =
        (cr F t x,bag ((F x).map (cr F t)))
    rw [h,List.map_map,ih,old]

theorem firstEq (F G : V → List V) (vs : List V) (s : Nat) :
    firstAt F G vs s ↔ (∀ t < s, hist F vs t = hist G vs t) ∧ hist F vs s ≠ hist G vs s := by
  have e0 := embedCR (F:=F) (G:=unionAdj F G) (Prod.mk false) (fun _ => rfl)
  have e1 := embedCR (F:=G) (G:=unionAdj F G) (Prod.mk true) (fun _ => rfl)
  simp only [firstAt,hist,List.map_map,e0,e1]

theorem dropWitness {W : Type} {f g : V → W} {vs : List V} (a : V)
    (mem : a ∈ vs) (drop : g a ≠ f a) (sub : ∀ z, g z = f a → f z = f a) :
    ¬ (vs.map f).Perm (vs.map g) := by
  classical
  intro p
  have mono (l : List V) : (l.map g).count (f a) ≤ (l.map f).count (f a) := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons z l ih =>
      by_cases gz : g z = f a
      · simp only [List.map_cons,gz,sub z gz,List.count_cons_self]; omega
      · by_cases fz : f z = f a
        · simp only [List.map_cons,List.count_cons_of_ne gz,fz,List.count_cons_self]; omega
        · simpa only [List.map_cons,List.count_cons_of_ne gz,List.count_cons_of_ne fz]
            using ih
  have take := List.perm_cons_erase mem
  have e := (((take.map f).symm.trans p).trans (take.map g)).count_eq (f a)
  simp only [List.map_cons,List.count_cons_self,List.count_cons_of_ne drop] at e
  have le := mono (vs.erase a)
  omega

variable [DecidableEq V]

def twist (x y v : V) := if v=x then y else if v=y then x else v

theorem sameThrough
    (early : ∀ i < T, cr (wire N L id) i (core x) = cr (wire N L id) i (core y))
    (pos : 1 ≤ L) (cut : t ≤ T+L) :
    cr (wire N L id) t = cr (wire N L (twist x y)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have tie := ih (by omega)
    funext z
    refine atNext.mpr ⟨congrFun tie z,List.Perm.of_eq ?_⟩
    rw [← tie]
    cases z with
    | core v => rfl
    | pad v => rfl
    | arm v b j =>
      by_cases tip : j = L
      · subst j
        simp only [wire,↓reduceIte,id_eq,List.map_cons,List.map_nil]
        have legs := armSlow early (j:=L) (t:=t) pos (by omega) (by omega) (!b) (!b)
        have eq : cr (wire N L id) t (arm v (!b) L) =
            cr (wire N L id) t (arm (twist x y v) (!b) L) := by
          unfold twist
          split
          · subst v; exact legs
          split
          · subst v; exact legs.symm
          · rfl
        rw [eq]
      · simp only [wire,if_neg tip]

theorem transfer (bound : ∀ v, (N v).length ≤ 3)
    (early : ∀ i < T, cr N i x = cr N i y)
    (diff : cr N T x ≠ cr N T y) (pos : 1 ≤ L) (vs : List (Site V))
    (mem : arm x false L ∈ vs) :
    firstAt (wire N L id) (wire N L (twist x y)) vs (T+L+1) := by
  have e0 (i : Nat) (hi : i < T) := (coreTransfer (L:=L) bound).mpr (early i hi)
  have e1 : cr (wire N L id) T (core x) ≠ cr (wire N L id) T (core y) :=
    fun p => diff ((coreTransfer bound).mp p)
  have gap := armFast e0 e1 (j:=L) (t:=T+L) pos (by omega) rfl
  have same := sameThrough e0 pos (t:=T+L) (by omega)
  have lack (b : Bool) : cr (wire N L (twist x y)) (T+L+1) (arm x b L) ≠
      cr (wire N L id) (T+L+1) (arm x b L) := by
    intro e
    have p := (atNext.mp e.symm).2
    rw [← same] at p
    simp only [wire,twist,id_eq,↓reduceIte,List.map_cons,List.map_nil] at p
    exact gap (!b) (!b) (permFirst p.cons_inv)
  apply (firstEq _ _ _ _).mpr
  constructor
  · intro t ht
    unfold hist
    rw [sameThrough e0 pos (t:=t) (by omega)]
  · unfold hist
    rw [Ne,bagEq]
    apply dropWitness (arm x false L) mem (lack false)
    intro z occurs
    have unaffected (a : wire N L id z = wire N L (twist x y) z) :
        cr (wire N L id) (T+L+1) z = cr (wire N L id) (T+L+1) (arm x false L) := by
      apply Eq.trans _ occurs
      refine atNext.mpr ⟨congrFun same z,List.Perm.of_eq ?_⟩
      rw [a,same]
    cases z with
    | core v => exact unaffected rfl
    | pad i => exact unaffected rfl
    | arm v b j =>
      by_cases tip : j = L
      · subst j
        by_cases vx : v = x
        · subst v
          exact shadow (x:=x) (y:=x) (N:=N) (L:=L) (t:=T+L+1) rfl L b false
        by_cases vy : v = y
        · subst v
          have old := prev occurs
          rw [← same] at old
          exact (gap false b old.symm).elim
        exact unaffected (by simp [wire,twist,vx,vy])
      · exact unaffected (by simp only [wire,if_neg tip])

end TiedTips
