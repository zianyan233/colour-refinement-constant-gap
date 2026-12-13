module

public import Init

@[expose] public section

namespace TiedTips

/-- The same quotient by permutation as the standard Mathlib multiset.
The final module identifies it by definitional equality. -/
def Bag (α : Type) : Type := Quotient (List.isSetoid α)
def bag {α : Type} (xs : List α) : Bag α := Quotient.mk _ xs

def Shade : Nat → Type
  | 0 => Unit
  | t+1 => Shade t × Bag (Shade t)

def cr {V : Type} (N : V → List V) : (t : Nat) → V → Shade t
  | 0, _ => ()
  | t+1, v => (cr N t v, (bag ((N v).map (cr N t))))

variable {V : Type}

def hist (f : V → List V) (vs : List V) (t : Nat) : Bag (Shade t) :=
  bag (vs.map (cr f t))

end TiedTips
