
namespace ProjectionExtract
def fieldIndex (params i : Nat) : Nat := params+i
def fieldGuard (same : Bool) (params i args : Nat) : Bool := same && decide (fieldIndex params i < args)
def inductGuard (same : Bool) (ctors args params indices : Nat) : Bool :=
  same && decide (ctors=1) && decide (args=params+indices)
def priorGuard (uses isPropType fieldProp : Bool) : Bool :=
  !uses || !isPropType || fieldProp
def finalGuard (isPropType fieldProp : Bool) : Bool := !isPropType || fieldProp
end ProjectionExtract
