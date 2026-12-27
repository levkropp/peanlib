import GraphHost
namespace Peanlib.CloudRingBundleSupport
open Peanlib.Compare
theorem tail {P Q R : Prop} (h:nPair P (nPair Q R)) : nPair Q R := fun no=>h (fun _ q=>q no)
theorem takeL {P Q:Prop} (h:nPair P Q) (s: (¬¬P)→P) : P := s (fun no=>h (fun p _=>no p))
theorem takeR {P Q:Prop} (h:nPair P Q) (s: (¬¬Q)→Q) : Q := s (fun no=>h (fun _ q=>no q))
end Peanlib.CloudRingBundleSupport
