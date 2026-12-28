import AdS5CFT4.Protected.MultiFlavorTraceCenteredBasis
/-! The literal polarized fundamental trace identity at every N<n:
every original color assignment has a collision; exchanging those
two output colors preserves every labeled edge even for arbitrary
flavors, while the permutation sign reverses. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)
open scoped Classical
variable {F:Type*}[Fintype F]{n N:ℕ}

def signC(s:TraceType n):ℂ:=((Equiv.Perm.sign s:ℤˣ):ℤ)
lemma swap_sign(a b:Fin n)(H:a≠b)(s:TraceType n):
 signC (Equiv.swap a b*s)= -signC s:=by
 simp [signC,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap H]

lemma repeatedColor(h:N<n)(u:Coloring N n):∃a b:Fin n,a≠b∧u a=u b:=by
 by_contra H
 have I:Function.Injective u:=by
   intro a b E
   exact of_not_not (fun A=>H ⟨a,b,A,E⟩)
 have K:=Fintype.card_le_of_injective u I
 simp at K;omega

lemma same_color_swap(u:Coloring N n)(a b:Fin n)(H:u a=u b)(i:Fin n):
 u (Equiv.swap a b i)=u i:=by
 by_cases A:i=a
 · subst i;simp [H]
 · by_cases B:i=b
   · subst i;simp [H]
   · rw [Equiv.swap_apply_of_ne_of_ne A B]

lemma collided_word(f:Fin n→F)(s:TraceType n)(u:Coloring N n)(a b:Fin n)(H:u a=u b):
 word f (Equiv.swap a b*s) u=word f s u:=by
 unfold word
 apply prod_congr rfl
 intro i _
 simp [edge,edgeWord,Equiv.Perm.mul_apply,same_color_swap u a b H (s i)]

theorem color_antisym(h:N<n)(f:Fin n→F)(u:Coloring N n):
 (∑s:TraceType n,C (signC s)*word f s u)=0:=by
 obtain ⟨a,b,H,E⟩:=repeatedColor h u
 let T:TraceType n≃TraceType n:=Equiv.mulLeft (Equiv.swap a b)
 let A:=fun s:TraceType n=>C (signC s)*word f s u
 have K:(∑s:TraceType n,A s)= -(∑s:TraceType n,A s):=by
   calc
    _=∑s:TraceType n,A (T s):=(Equiv.sum_comp T A).symm
    _=-(∑s:TraceType n,A s):=by
      rw [←sum_neg_distrib]
      apply sum_congr rfl
      intro s _
      change C (signC (Equiv.swap a b*s))*word f (Equiv.swap a b*s) u= -(A s)
      simp [swap_sign a b H s,collided_word f s u a b E,A]
 change ∑s:TraceType n,A s=0
 have G:(2:P F N)*(∑s:TraceType n,A s)=0:=by linear_combination K
 exact (mul_eq_zero.mp G).resolve_left (by norm_num)

theorem actual_fundamental_trace_identity(h:N<n)(f:Fin n→F):
 (∑s:TraceType n,C (signC s)*trace (N:=N) f s)=0:=by
 unfold trace
 simp_rw [mul_sum]
 rw [sum_comm]
 exact sum_eq_zero (fun u _=>color_antisym h f u)

theorem centered_fundamental_trace_identity(h:N<n)(f:Fin n→F):
 (∑s:TraceType n,C (signC s)*centeredTrace (N:=N) f s)=0:=by
 have E:=congrArg (centerMap (F:=F) N) (actual_fundamental_trace_identity h f)
 simpa [centeredTrace,centerMap,map_sum,map_mul] using E

#print axioms actual_fundamental_trace_identity
#print axioms centered_fundamental_trace_identity
end AdS5CFT4.Protected.MultiFlavorTrace
