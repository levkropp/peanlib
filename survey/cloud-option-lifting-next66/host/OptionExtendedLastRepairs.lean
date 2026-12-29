import OptionExtendedRepairs
namespace Peanlib.CloudExtendedLastRepairs
open Peanlib.CloudExtendedRelation Peanlib.CloudExtendedObservers
universe u
variable {α:Type u}
theorem botSomeLEFixed {b:α} [LE α] {x:Option α} :
    WithBot.LE x (some b) ↔ ∀ a:α,x=some a→a≤b :=
  botSomeLEIff

theorem topGetLEGetFixed [LE α] {x y:Option α} (hy:y≠none) (hx:x≠none) :
    getCF y hy≤getCF x hx ↔ WithBot.LE (α:=αᵒᵈ) x y :=
  topGetLEGet (x:=y) (y:=x) hy hx

theorem topGetLTGetFixed [LT α] {x y:Option α} (hy:y≠none) (hx:x≠none) :
    getCF y hy<getCF x hx ↔ WithBot.LT (α:=αᵒᵈ) x y :=
  topGetLTGet (x:=y) (y:=x) hy hx
end Peanlib.CloudExtendedLastRepairs
