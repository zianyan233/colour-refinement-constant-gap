module

public import TiedPalette
public import Mathlib.Data.Multiset.Defs

public section

namespace TiedTips

theorem standardBag (α : Type) : Bag α = Multiset α := rfl

theorem standardRound {V : Type} (N : V → List V) (t : Nat) (x : V) :
    cr N (t+1) x =
      (cr N t x, ((N x).map (cr N t) : Multiset (Shade t))) := rfl

theorem standardHistogram {V : Type} (N : V → List V) (t : Nat) (vs : List V) :
    hist N vs t = (vs.map (cr N t) : Multiset (Shade t)) := rfl

end TiedTips

#print axioms TiedTips.standardBag
#print axioms TiedTips.standardRound
#print axioms TiedTips.standardHistogram
