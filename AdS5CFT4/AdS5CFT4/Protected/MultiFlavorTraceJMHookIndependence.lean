import AdS5CFT4.Protected.MultiFlavorTraceJMHook
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Equiv
open scoped Classical BigOperators
variable {n:ℕ}
def witnessA(a b:Fin n):P (n+1):=Equiv.swap a.succ b.succ
def witnessB(a b:Fin n):P (n+1):=witnessA a b*Equiv.swap a.succ 0
lemma witnessA_at(a b:Fin n):witnessA a b a.succ=b.succ:=by simp [witnessA]
lemma witnessA_zero(a b:Fin n):witnessA a b 0=0:=by
 exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm
lemma witnessB_at(a b:Fin n):witnessB a b a.succ=0:=by simp [witnessB,Equiv.Perm.mul_apply,witnessA_zero]
lemma witnessB_other(a b i:Fin n)(h:i≠a):witnessB a b i.succ=witnessA a b i.succ:=by
 simp only [witnessB,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective n).ne h) (Fin.succ_ne_zero i)]
/-- Literal two permutation rows isolate exactly one retained incidence coefficient. -/
theorem actual_hook_selector(a b i j:Fin n):hookWeight i.succ j.succ (witnessA a b)-hookWeight i.succ j.succ (witnessB a b)=if i=a∧j=b then 1 else 0:=by
 by_cases d:i=a
 · subst i
   simp only [hookWeight,witnessA_at,witnessB_at]
   by_cases e:j=b
   · subst j;simp [Ne.symm (Fin.succ_ne_zero b)] <;>ring
   · simp [e,Ne.symm e,Ne.symm (Fin.succ_ne_zero j),show b.succ≠j.succ from (Fin.succ_injective n).ne (Ne.symm e)]
 · simp [hookWeight,witnessB_other a b i d,d]
lemma selector_sum(c:Fin n→Fin n→ℂ)(a b:Fin n):(∑i:Fin n,∑j:Fin n,c i j*(if i=a∧j=b then 1 else 0))=c a b:=by
 have E(i:Fin n):(∑j:Fin n,c i j*(if i=a∧j=b then 1 else 0))=if i=a then c i b else 0:=by
   by_cases h:i=a
   · subst i;simp [mul_ite]
   · simp [h]
 simp_rw [E];simp
theorem hook_packet_independent(d:ℂ)(c:Fin n→Fin n→ℂ)(Z:∀s:P (n+1),d+∑i:Fin n,∑j:Fin n,c i j*hookWeight i.succ j.succ s=0):d=0∧∀i j,c i j=0:=by
 have H(a b:Fin n):c a b=0:=by
   have A:=Z (witnessA a b)
   have B:=Z (witnessB a b)
   have E:(∑i:Fin n,∑j:Fin n,c i j*(hookWeight i.succ j.succ (witnessA a b)-hookWeight i.succ j.succ (witnessB a b)))=0:=by
     simp only [mul_sub,sum_sub_distrib];linear_combination A-B
   simp_rw [actual_hook_selector] at E
   rwa [selector_sum] at E
 refine ⟨?_,H⟩
 simpa [H] using Z (1:P (n+1))
lemma sign_nonzero(s:P (n+1)):sgn s≠0:=by
 intro z
 have E:sgn s*sgn s⁻¹=1:=by rw [←sgn_mul,mul_inv_cancel];simp [sgn]
 rw [z,zero_mul] at E;norm_num at E
theorem signed_hook_packet_independent(d:ℂ)(c:Fin n→Fin n→ℂ)(Z:∀s:P (n+1),d*sgn s+∑i:Fin n,∑j:Fin n,c i j*signedHook i.succ j.succ s=0):d=0∧∀i j,c i j=0:=by
 apply hook_packet_independent d c
 intro s
 have E:sgn s*(d+∑i:Fin n,∑j:Fin n,c i j*hookWeight i.succ j.succ s)=0:=by
   calc _=d*sgn s+∑i:Fin n,∑j:Fin n,c i j*signedHook i.succ j.succ s:=by
          rw [mul_add,mul_comm (sgn s) d];congr 1
          simp only [mul_sum,signedHook];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
        _=0:=Z s
 exact (mul_eq_zero.mp E).resolve_left (sign_nonzero s)
#print axioms actual_hook_selector
#print axioms signed_hook_packet_independent
end AdS5CFT4.Protected.MultiFlavorJM
