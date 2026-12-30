import IntCastTransportDraft
namespace Peanlib.CloudIntCastRingMap
universe u v w
theorem mapIntCastRing {F:Type u} {A:Type v} {B:Type w} [NonAssocRing A] [NonAssocRing B]
    [FunLike F A B] [RingHomClass F A B] (f:F) (n:Int) : f (n:A)=(n:B) :=
  Peanlib.CloudIntCastTransport.mapIntCastPrime f (map_one f) n
end Peanlib.CloudIntCastRingMap
