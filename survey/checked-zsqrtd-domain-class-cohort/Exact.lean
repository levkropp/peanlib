import DomainSupport
namespace Peanlib.QuadDomainClass
theorem exactNoZeroDivisors {d:Nat} [dnsq:Zsqrtd.Nonsquare d] : NoZeroDivisors (Zsqrtd (Int.ofNat d)) := ⟨fun e => Peanlib.ZsqrtdDomainExact.exactDomain e⟩
end Peanlib.QuadDomainClass
#print axioms Peanlib.QuadDomainClass.exactNoZeroDivisors
