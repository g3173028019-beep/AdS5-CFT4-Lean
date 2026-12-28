import AdS5CFT4.Moduli.LLMComplexSlaterGram
/-! Genuine Slater determinant trace-power insertion. We need
no sorted Young label or new original matrix Gaussian isometry:
the arriving row can remain unsorted. Pauli collisions vanish
in the literal determinant, and distinct allowed raises are
orthogonal after taking the measured fermion Gram. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangleWinding
open Matrix Finset
open AdS5CFT4.Moduli.LLM.Ginibre
open scoped Classical ComplexConjugate
variable {N:ℕ}
def raised(u:Fin N→ℕ)(q:ℕ)(i:Fin N)(j:Fin N):ℕ:=if j=i then u j+q else u j
def levelTrace(q:ℕ)(z:Fin N→ℂ):ℂ:=∑j:Fin N,z j^q

lemma raised_term(u:Fin N→ℕ)(q:ℕ)(i:Fin N)(p:Equiv.Perm (Fin N))(z:Fin N→ℂ):
 (∏j:Fin N,z j^(raised u q i (p j)))=(∏j:Fin N,z j^(u (p j)))*z (p.symm i)^q:=by
 have A(j:Fin N):z j^(raised u q i (p j))=z j^(u (p j))*(if j=p.symm i then z j^q else 1):=by
   by_cases H:j=p.symm i
   · subst j;simp [raised,pow_add]
   · have J:p j≠i:=by intro E;apply H;rw [←E,p.symm_apply_apply]
     simp [raised,J,H]
 simp_rw [A,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]

theorem actual_trace_row_insertion(u:Fin N→ℕ)(q:ℕ)(z:Fin N→ℂ):
 levelTrace q z*slater u z=∑i:Fin N,slater (raised u q i) z:=by
 simp only [slater_expansion,raised_term]
 rw [sum_comm (s:=univ) (t:=univ),mul_sum]
 apply sum_congr rfl;intro p _
 unfold levelTrace
 rw [show (∑i:Fin N,epsilon p*((∏j:Fin N,z j^(u (p j)))*z (p.symm i)^q))=
   (epsilon p*(∏j:Fin N,z j^(u (p j))))*∑i:Fin N,z (p.symm i)^q by
     rw [mul_sum];apply sum_congr rfl;intro i _;ring]
 rw [Equiv.sum_comp p.symm (fun i:Fin N=>z i^q)]
 ring

def occupied(K:ℕ)(i:Fin N):ℕ:=K+i.val
def allowed(q:ℕ)(i:Fin N):Prop:=N ≤ i.val+q
lemma occupied_injective(K:ℕ):Function.Injective (@occupied N K):=by
 intro i j E;apply Fin.ext;unfold occupied at E;omega

theorem pauli_collision(K q:ℕ)(i:Fin N)(hq:0<q)(bad:¬allowed q i)(z:Fin N→ℂ):
 slater (raised (occupied K) q i) z=0:=by
 have H:i.val+q<N:=by unfold allowed at bad;omega
 let j:Fin N:=⟨i.val+q,H⟩
 have J:j≠i:=by intro E;have V:=congrArg Fin.val E;change i.val+q=i.val at V;omega
 have A:raised (occupied K) q i j=raised (occupied K) q i i:=by
   simp only [raised,J,ite_false,ite_true,occupied]
   change K+(i.val+q)=K+i.val+q;omega
 unfold slater
 apply Matrix.det_zero_of_row_eq J
 funext l
 change z l^(raised (occupied K) q i j)=z l^(raised (occupied K) q i i)
 rw [A]

theorem allowed_injective(K q:ℕ)(i:Fin N)(H:allowed q i):
 Function.Injective (raised (occupied K) q i):=by
 unfold allowed at H
 intro a b E
 by_cases A:a=i <;>by_cases B:b=i
 · exact A.trans B.symm
 · subst a;simp only [raised,B,ite_false,ite_true,occupied] at E
   omega
 · subst b;simp only [raised,A,ite_false,ite_true,occupied] at E
   omega
 · simp only [raised,A,B,ite_false,occupied] at E
   apply Fin.ext;omega

theorem distinct_allowed_ranges(K q:ℕ)(hq:0<q)(i j:Fin N)(ne:i≠j)(H:allowed q i):
 ∀b:Fin N,raised (occupied K) q i b≠raised (occupied K) q j i:=by
 unfold allowed at H
 intro b E
 by_cases B:b=i
 · subst b
   simp only [raised,ne,ite_false,ite_true,occupied] at E
   omega
 · simp only [raised,B,ne,ite_false,occupied] at E
   exact B (Fin.ext (by omega))

#print axioms actual_trace_row_insertion
#print axioms pauli_collision
#print axioms allowed_injective
#print axioms distinct_allowed_ranges
end AdS5CFT4.Protected.RectangleWinding
