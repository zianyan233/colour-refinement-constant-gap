import TiedPalette

/-! Canonical simultaneous colour refinement, and the undecorated rail graph. -/
namespace TiedTips

theorem bagEq {α : Type} {s d : List α} : bag s = bag d ↔ s.Perm d :=
  ⟨Quotient.exact (s:=List.isSetoid α) (a:=s) (b:=d),
   Quotient.sound (s:=List.isSetoid α) (a:=s) (b:=d)⟩

theorem consEq {α : Type} {u v : α} {xs ys : List α} (a : u = v) (b : xs = ys) :
    u :: xs = v :: ys := by rw [a,b]

variable {V : Type} {F G : V → List V} {x y : V} {t : Nat}

theorem atNext : cr F (t+1) x = cr G (t+1) y ↔
    cr F t x = cr G t y ∧ ((F x).map (cr F t)).Perm ((G y).map (cr G t)) := by
  change (cr F t x, (bag ((F x).map (cr F t)))) =
    (cr G t y, (bag ((G y).map (cr G t)))) ↔ _
  simp only [Prod.mk.injEq, bagEq]

theorem prev (e : cr F (t+1) x = cr G (t+1) y) : cr F t x = cr G t y :=
  (atNext.mp e).1

theorem oldDegree (e : cr F (t+1) x = cr G (t+1) y) :
    (F x).length = (G y).length := by
  simpa only [List.length_map] using (atNext.mp e).2.length_eq

theorem permFirst {W : Type} {u v : W} {l : List W}
    (e : (u::l).Perm (v::l)) : u = v := by
  have eq : [u].Perm [v] := (List.perm_append_right_iff l).mp e
  simpa using eq

theorem permDouble {W : Type} {u v : W} (e : [u,u].Perm [v,v]) : u = v := by
  have r : u ∈ [v,v] := e.mem_iff.mp (by simp)
  simpa using r

theorem liftMap {W U : Type} {s d : List V} (f : V → W) (g : V → U)
    (H : ∀ x y, f x = f y → g x = g y)
    (p : (s.map f).Perm (d.map f)) :
    (s.map g).Perm (d.map g) := by
  classical
  cases s with
  | nil =>
    have e := p.length_eq
    simp at e
    have hz := List.length_eq_zero_iff.mp e.symm
    subst d
    exact .rfl
  | cons a l =>
    let q (z : W) := if h : ∃ x, f x = z then g h.choose else g a
    have hq : ∀ x, q (f x) = g x := by
      intro x
      have hx : ∃ y, f y = f x := ⟨x,rfl⟩
      simp only [q, dif_pos hx]
      exact H _ _ hx.choose_spec
    have hfun : q ∘ f = g := funext hq
    simpa only [List.map_map, hfun] using p.map q

inductive Vtx where
  | A (j : Nat) (b : Bool)
  | B (j : Nat) (b : Bool)
  | C (j : Nat) (b : Bool)
  | D (b : Bool)
  deriving DecidableEq
open Vtx

def spoke (b : Bool) : Bool → Vtx := if b then C 1 else B 1

def rail (h : Nat) : Vtx → List Vtx
  | A j b =>
    if j = 1 then [A 2 b,spoke b false,spoke b true]
    else if j = h then [A (j-1) b,B h b]
    else [A (j-1) b,A (j+1) b,A j (!b)]
  | B j b =>
    if j = 1 then [B 2 b,D b,A 1 false]
    else if j = h then [B (j-1) b,A h b]
    else [B (j-1) b,B (j+1) b,B j (!b)]
  | C j b =>
    if j = 1 then [C 2 b,D b,A 1 true]
    else if j = h then [C (j-1) b,C h (!b)]
    else [C (j-1) b,C (j+1) b,C j (!b)]
  | D b => [B 1 b,C 1 b,D (!b)]

/-- A compact collection of lower-bound deadlines. -/
structure Slow (h t : Nat) : Prop where
  alikeA : ∀ j, 1 ≤ j → j ≤ h → t < 3*h+j → ∀ b d, cr (rail h) t (A j b) = cr (rail h) t (A j d)
  alikeB : ∀ j, 1 ≤ j → j ≤ h → t+j < 5*h+1 → ∀ b d, cr (rail h) t (B j b) = cr (rail h) t (B j d)
  alikeC : ∀ j, 1 ≤ j → j ≤ h → t < 5*h+1+j → ∀ b d, cr (rail h) t (C j b) = cr (rail h) t (C j d)
  alikeD : t < 5*h+1 → ∀ b d, cr (rail h) t (D b) = cr (rail h) t (D d)
  eqBC : ∀ j, 1 ≤ j → j ≤ h → t+j < 3*h+1 → ∀ b, cr (rail h) t (B j b) = cr (rail h) t (C j b)
  eqAB : ∀ j, 1 ≤ j → j ≤ h → t < h+j → ∀ b, cr (rail h) t (A j b) = cr (rail h) t (B j b)
  eqAD : ∀ j, 1 ≤ j → j ≤ h → t+j ≤ h → ∀ b, cr (rail h) t (A j b) = cr (rail h) t (D b)

end TiedTips
