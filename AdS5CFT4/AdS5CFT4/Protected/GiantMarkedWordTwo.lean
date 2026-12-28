import AdS5CFT4.Protected.GiantMarkedWordGram
import AdS5CFT4.Protected.NonextremalOneBridgeMerge

/-! Exact finite-N two-letter open word versus its factorized
one-letter mark times one closed trace. Both have the same two
independent-flavor fields and N−1 brane letters. The two Wick
contractions are independently obtained by the actual derivative
adjoint, including diagonal repeated-entry contributions. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_add_right)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma quadratic_pair(a b c d:Exterior.Edge N):
 Gaussian.inner (X a*X b:P N) (X c*X d)=
 (if a=c ∧ b=d then 1 else 0)+(if a=d ∧ b=c then 1 else 0):=by
 rw [actual_adjoint,pderiv_mul,Perturbative.BargmannTransport.inner_add_right]
 have Z(p:P N):Gaussian.inner p 0=0:=by simp [Gaussian.inner]
 by_cases H:a=c
 · subst c
   by_cases J:a=d
   · subst d;simp [pderiv_X,Pi.single_apply,OneBridge.coordinate_pair]
   · simp [pderiv_X,Pi.single_apply,J,Ne.symm J,OneBridge.coordinate_pair,Z]
 · by_cases J:a=d
   · subst d;simp [pderiv_X,Pi.single_apply,H,Ne.symm H,OneBridge.coordinate_pair,Z]
   · simp [pderiv_X,Pi.single_apply,H,Ne.symm H,J,Ne.symm J,OneBridge.coordinate_pair,Z]

inductive Wiring
| openChain
| factorized
deriving DecidableEq

def first(w:Wiring)(i j k:I N):Exterior.Edge N:=
 match w with
 | .openChain=>(i,k)
 | .factorized=>(i,j)
def second(w:Wiring)(i j k:I N):Exterior.Edge N:=
 match w with
 | .openChain=>(k,j)
 | .factorized=>(k,k)
def word(w:Wiring):Word N:=Matrix.of (fun i j=>∑k:I N,X (first w i j k)*X (second w i j k))

lemma open_word:word (N:=N) .openChain=(Exterior.entries N)^2:=by
 ext i j;simp [word,first,second,pow_two,Matrix.mul_apply,Exterior.entries]
lemma factorized_word:word (N:=N) .factorized=fun i j=>X (i,j)*(Exterior.entries N).trace:=by
 ext i j;simp [word,first,second,Matrix.trace,Exterior.entries,mul_sum]

def direct(w v:Wiring)(i j k l:I N):ℂ:=
 if first w i j k=first v i j l ∧ second w i j k=second v i j l then 1 else 0
def exchange(w v:Wiring)(i j k l:I N):ℂ:=
 if first w i j k=second v i j l ∧ second w i j k=first v i j l then 1 else 0

lemma direct_read(w v:Wiring)(i j k l:I N):
 direct w v i j k l=
 match w,v with
 | .openChain,.openChain=>(if k=l then 1 else 0)
 | .factorized,.factorized=>(if k=l then 1 else 0)
 | .openChain,.factorized=>(if k=j ∧ l=j then 1 else 0)
 | .factorized,.openChain=>(if k=j ∧ l=j then 1 else 0):=by
 cases w <;>cases v <;>simp only [direct,first,second,Prod.mk.injEq] <;>split_ifs <;>grind

lemma exchange_read(w v:Wiring)(i j k l:I N):
 exchange w v i j k l=
 match w,v with
 | .openChain,.openChain=>(if i=j ∧ k=i ∧ l=i then 1 else 0)
 | .factorized,.factorized=>(if i=j ∧ k=i ∧ l=i then 1 else 0)
 | .openChain,.factorized=>(if k=i ∧ l=i then 1 else 0)
 | .factorized,.openChain=>(if k=i ∧ l=i then 1 else 0):=by
 cases w <;>cases v <;>simp only [exchange,first,second,Prod.mk.injEq] <;>split_ifs <;>grind

lemma entry_inner(w v:Wiring)(i j:I N):
 Gaussian.inner (word w i j) (word v i j)=
 ∑k:I N,∑l:I N,(direct w v i j k l+exchange w v i j k l):=by
 change Gaussian.inner (∑k:I N,X (first w i j k)*X (second w i j k))
    (∑l:I N,X (first v i j l)*X (second v i j l))=_
 rw [inner_sums]
 simp_rw [quadratic_pair,direct,exchange]

theorem exact_entry(w v:Wiring)(i j:I N):
 Gaussian.inner (word w i j) (word v i j)=if w=v then (N:ℂ)+(if i=j then 1 else 0) else 2:=by
 rw [entry_inner]
 cases w <;>cases v <;>simp [direct_read,exchange_read,Finset.sum_add_distrib,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_const] <;>ring

theorem two_word_gram(n:ℕ)(w v:Wiring):
 jointInner (word (N:=n+1) w) (word v)=
 (n.factorial:ℂ)*(if w=v then ((n+1:ℕ):ℂ)^3+(n+1:ℕ) else 2*((n+1:ℕ):ℂ)^2):=by
 rw [whole_marked_inner]
 simp_rw [exact_entry]
 rw [Fintype.sum_prod_type]
 split_ifs with H
 · simp [H,Finset.sum_add_distrib] <;>ring <;>simp <;>simp
 · simp [H] <;>ring <;>simp

#print axioms quadratic_pair
#print axioms exact_entry
#print axioms two_word_gram
end AdS5CFT4.Protected.GiantCofactor
