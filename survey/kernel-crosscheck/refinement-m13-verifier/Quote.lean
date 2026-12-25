import Data
namespace PAData
open Peanis

inductive Tree where
  | nat (n : Nat)
  | constant (t : Tag)
  | app (f a : Tree)
  deriving DecidableEq, Repr

def call (t : Tag) (args : List Tree) : Tree :=
  args.foldl Tree.app (.constant t)

def quoteTerm : Term → Tree
  | .var n => call .termVar [.nat n]
  | .zero => call .termZero []
  | .succ a => call .termSucc [quoteTerm a]
  | .add a b => call .termAdd [quoteTerm a,quoteTerm b]
  | .mul a b => call .termMul [quoteTerm a,quoteTerm b]
def quoteForm : Form → Tree
  | .bot => call .formBot []
  | .eq a b => call .formEq [quoteTerm a,quoteTerm b]
  | .mem a i => call .formMem [quoteTerm a,.nat i]
  | .imp a b => call .formImp [quoteForm a,quoteForm b]
  | .allN p => call .formAllN [quoteForm p]
  | .allS p => call .formAllS [quoteForm p]
def quoteLaw : Law → Tree
  | .refl a => call .lawRefl [quoteTerm a]
  | .injective a b => call .lawInjective [quoteTerm a,quoteTerm b]
  | .nonzero a => call .lawNonzero [quoteTerm a]
  | .addZero a => call .lawAddZero [quoteTerm a]
  | .addSucc a b => call .lawAddSucc [quoteTerm a,quoteTerm b]
  | .mulZero a => call .lawMulZero [quoteTerm a]
  | .mulSucc a b => call .lawMulSucc [quoteTerm a,quoteTerm b]
def quoteProof : Proof → Tree
  | .hole => call .proofHole []
  | .hyp => call .proofHyp []
  | .law l => call .proofLaw [quoteLaw l]
  | .intro d => call .proofIntro [quoteProof d]
  | .app a f x => call .proofApp [quoteForm a,quoteProof f,quoteProof x]
  | .dne d => call .proofDne [quoteProof d]
  | .genN d => call .proofGenN [quoteProof d]
  | .genS d => call .proofGenS [quoteProof d]
  | .specN p t d => call .proofSpecN [quoteForm p,quoteTerm t,quoteProof d]
  | .specS p i d => call .proofSpecS [quoteForm p,.nat i,quoteProof d]
  | .subst p a b e d => call .proofSubst [quoteForm p,quoteTerm a,quoteTerm b,quoteProof e,quoteProof d]
  | .ind p => call .proofInd [quoteForm p]
  | .comp p => call .proofComp [quoteForm p]

def quoteV : Value → Tree
  | .nat n => .nat n
  | .term t => quoteTerm t
  | .form p => quoteForm p
  | .law l => quoteLaw l
  | .proof d => quoteProof d
  | .pending t args => call t (args.map quoteV)

theorem construct_quote {t : Tag} {args : List Value} {v : Value}
    (h : construct t args = some v) :
    quoteV v = call t (args.map quoteV) := by
  fun_cases construct t args <;> simp_all [construct,quoteV,quoteTerm,quoteForm,quoteLaw,quoteProof] <;> subst v <;> simp [quoteV,quoteTerm,quoteForm,quoteLaw,quoteProof]

theorem const_quote (h : makeConst t = some v) :
    quoteV v = .constant t := by
  unfold makeConst at h
  split at h
  · simpa [call] using construct_quote h
  · have he : Value.pending t [] = v := Option.some.inj h
    subst v; simp [quoteV,call]

theorem call_append (t : Tag) (as : List Tree) (x : Tree) :
    call t (as ++ [x]) = .app (call t as) x := by
  simp [call,List.foldl_append]

theorem apply_quote (h : apply f a = some v) :
    quoteV v = .app (quoteV f) (quoteV a) := by
  cases f <;> simp [apply] at h
  case pending t args =>
    split at h
    · have hv := Option.some.inj h
      subst v
      simp [quoteV,List.map_append,call_append]
    · split at h
      · simpa [quoteV,List.map_append,call_append] using construct_quote h
      · contradiction

#print axioms construct_quote
#print axioms const_quote
#print axioms apply_quote
end PAData