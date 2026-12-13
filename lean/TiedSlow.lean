import TiedRows
import TiedCols
namespace TiedTips

theorem slow {h : Nat} (hh : 2 ≤ h) (t : Nat) : Slow h t := by
  induction t with
  | zero => constructor <;> intros <;> rfl
  | succ t s =>
    exact ⟨next_alikeA hh s, next_alikeB hh s, next_alikeC hh s, next_alikeD hh s,
      next_eqBC hh s, next_eqAB hh s, next_eqAD hh s⟩

end TiedTips
