import AdS5CFT4.Protected.MultiFlavorTraceJMIncidence
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Equiv
open scoped Classical BigOperators
variable {n:ℕ}
def hookWeight(a b:Fin (n+1))(p:P (n+1)):ℂ:=(if p a=b then 1 else 0)-1/((n:ℂ)+1)
def signedHook(a b:Fin (n+1))(p:P (n+1)):ℂ:=sgn p*hookWeight a b p
def actionW(w:P (n+1)→ℂ)(v:P (n+1)→ℂ)(s:P (n+1)):ℂ:=∑q:P (n+1),w q*v (q*s)
lemma hook_action(w:P (n+1)→ℂ)(a b:Fin (n+1))(s:P (n+1)):
 actionW w (hookWeight a b) s=incidence w (s a) b-(∑q:P (n+1),w q)/((n:ℂ)+1):=by
 unfold actionW hookWeight
 simp only [mul_sub,sum_sub_distrib,←sum_mul]
 have E:(∑q:P (n+1),w q*(if (q*s) a=b then 1 else 0))=incidence w (s a) b:=by
   unfold incidence;apply sum_congr rfl;intro q _
   by_cases h:q (s a)=b
   · have H:(q*s) a=b:=by simpa only [Equiv.Perm.mul_apply] using h
     rw [if_pos H,if_pos h,mul_one]
   · have H:(q*s) a≠b:=by simpa only [Equiv.Perm.mul_apply] using h
     rw [if_neg H,if_neg h,mul_zero]
 rw [E];ring
theorem actual_standard_hook(N:ℕ)(a b:Fin (n+1))(s:P (n+1)):
 G N (hookWeight a b) s=((N:ℂ)-1)*row N n*hookWeight a b s:=by
 change actionW (W N) (hookWeight a b) s=_
 rw [hook_action,actual_W_incidence]
 change (if s a=b then (N:ℂ)*row N n else row N n)-row N (n+1)/((n:ℂ)+1)=_
 rw [row_step,hookWeight]
 have hn:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
 by_cases h:s a=b <;> simp only [h,if_true,if_false] <;> field_simp [hn] <;> ring
lemma signed_action(N:ℕ)(a b:Fin (n+1))(s:P (n+1)):
 G N (signedHook a b) s=sgn s*actionW (fun q=>sgn q*W N q) (hookWeight a b) s:=by
 unfold G actionW
 rw [mul_sum];apply sum_congr rfl;intro q _
 simp only [signedHook,sgn_mul];ring
theorem actual_signed_hook(N:ℕ)(a b:Fin (n+1))(s:P (n+1)):
 G N (signedHook a b) s=((N:ℂ)+1)*signedRow N n*signedHook a b s:=by
 rw [signed_action,hook_action,actual_signed_incidence]
 change sgn s*((if s a=b then (N:ℂ)*signedRow N n else -signedRow N n)-signedRow N (n+1)/((n:ℂ)+1))=_
 rw [signed_step,signedHook,hookWeight]
 have hn:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
 by_cases h:s a=b <;> simp only [h,if_true,if_false] <;> field_simp [hn] <;> ring
/-- At length rank+2, the sign-standard hook lies in the actual marked Gram radical. -/
theorem actual_signed_hook_null(N:ℕ)(a b:Fin (N+2))(s:P (N+2)):G N (signedHook a b) s=0:=by
 rw [actual_signed_hook (n:=N+1)]
 have E:signedRow N (N+1)=0:=by
   rw [actual_signed_sum]
   exact Finset.prod_eq_zero (mem_range.mpr (Nat.lt_succ_self N)) (by simp)
 rw [E,mul_zero,zero_mul]
theorem actual_marked_hook_null{F:Type*}(N:ℕ)(f:Fin (N+2)→F)(I:Function.Injective f)(a b:Fin (N+2))(s:P (N+2)):
 (∑t:P (N+2),(marked N f s t:ℂ)*signedHook a b t)=0:=by
 rw [actual_G N f I (signedHook a b) s (fun s t=>(marked N f s t:ℂ)) (fun _ _=>rfl)]
 exact actual_signed_hook_null N a b s
#print axioms actual_standard_hook
#print axioms actual_signed_hook
#print axioms actual_marked_hook_null
end AdS5CFT4.Protected.MultiFlavorJM
