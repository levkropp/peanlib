import TranslationSupport
namespace Peanlib.QuadOrderTranslationRecoveredExact
open Peanlib.QuadOrderTranslationRecovered
theorem exactRight {d:Nat}(a b:Zsqrtd (Int.ofNat d))(h:qLe a b)(c:Zsqrtd (Int.ofNat d)) : qLe (qAdd a c) (qAdd b c) := Peanlib.QuadOrderTranslationRecovered.exactRight a b h c
theorem exactCancel {d:Nat}[dnsq:Zsqrtd.Nonsquare d](a b c:Zsqrtd (Int.ofNat d))(h:qLe (qAdd c a) (qAdd c b)) : qLe a b := Peanlib.QuadOrderTranslationRecovered.exactCancel a b c h
theorem exactStrict {d:Nat}[dnsq:Zsqrtd.Nonsquare d](a b:Zsqrtd (Int.ofNat d))(h:qLt a b)(c:Zsqrtd (Int.ofNat d)) : qLt (qAdd c a) (qAdd c b) := Peanlib.QuadOrderTranslationRecovered.exactStrict a b h c
theorem exactZero {d:Nat}{a:Zsqrtd (Int.ofNat d)} : Zsqrtd.Nonneg a↔qLe qZero a := Peanlib.QuadOrderTranslationRecovered.exactZero
end Peanlib.QuadOrderTranslationRecoveredExact
#print axioms Peanlib.QuadOrderTranslationRecoveredExact.exactRight
#print axioms Peanlib.QuadOrderTranslationRecoveredExact.exactCancel
#print axioms Peanlib.QuadOrderTranslationRecoveredExact.exactStrict
#print axioms Peanlib.QuadOrderTranslationRecoveredExact.exactZero
