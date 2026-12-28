import AdS5CFT4.Protected.MultiFlavorTraceFirstKernel
import AdS5CFT4.Protected.MultiFlavorTraceSingleton
/-! A genuine single-flavor center subtraction in the multilinear
all-distinct sector. Its correction is an original color sum with
one forced equality, not a formal deletion of the trace cycle. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open MvPolynomial Finset
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)
open scoped Classical
variable {F:Type*}[Fintype F]{n N:ℕ}

def centerOne(N:ℕ)(a:F):P F N→ₐ[ℂ]P F N:=
 aeval (fun e:Label F N=>X e-if e.1=a∧e.2.1=e.2.2 then
    C ((N:ℂ)⁻¹)*∑i:Fin N,X (a,(i,i)) else 0)
def restWord(f:Fin n→F)(a:Fin n)(s:TraceType n)(u:Coloring N n):P F N:=
 ∏i∈univ.erase a,X (edge f s u i)
def diagonalSum(N:ℕ)(a:F):P F N:=∑i:Fin N,X (a,(i,i))
def cutTerm(f:Fin n→F)(a:Fin n)(s:TraceType n)(u:Coloring N n):P F N:=
 if u a=u (s a) then restWord f a s u*diagonalSum N (f a) else 0

lemma centerOne_rest(f:Fin n→F)(I:Function.Injective f)(a:Fin n)(s:TraceType n)(u:Coloring N n):
 centerOne N (f a) (restWord f a s u)=restWord f a s u:=by
 unfold restWord
 rw [map_prod]
 apply prod_congr rfl
 intro i H
 have K:f i≠f a:=fun E=>(mem_erase.mp H).1 (I E)
 simp [centerOne,edge,K]

theorem actual_one_word(f:Fin n→F)(I:Function.Injective f)(a:Fin n)(s:TraceType n)(u:Coloring N n):
 centerOne N (f a) (word f s u)=word f s u-C ((N:ℂ)⁻¹)*cutTerm f a s u:=by
 have W:word f s u=restWord f a s u*X (edge f s u a):=by
   unfold word restWord
   exact (prod_erase_mul _ _ (mem_univ a)).symm
 rw [W,map_mul,centerOne_rest f I a s u,centerOne,aeval_X]
 by_cases H:u a=u (s a)
 · simp [edge,edgeWord,H,cutTerm,diagonalSum];ring
 · simp [edge,edgeWord,H,cutTerm]
 
theorem actual_one_trace(f:Fin n→F)(I:Function.Injective f)(a:Fin n)(s:TraceType n):
 centerOne N (f a) (trace f s)=trace f s-C ((N:ℂ)⁻¹)*∑u:Coloring N n,cutTerm f a s u:=by
 unfold trace
 rw [map_sum]
 simp_rw [actual_one_word f I a s,sum_sub_distrib,←mul_sum]

#print axioms actual_one_trace
end AdS5CFT4.Protected.MultiFlavorTrace
