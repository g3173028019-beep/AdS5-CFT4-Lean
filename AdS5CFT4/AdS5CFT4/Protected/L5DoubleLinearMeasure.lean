import AdS5CFT4.Protected.FiniteColorFtermLiteralLog
noncomputable section
namespace AdS5CFT4.Protected.L5Mixed
open Finset MvPolynomial
open AdS5CFT4.Protected.FiniteColorFtermLiteral (Pol Joint tag tag_diff)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint gaussian_rename_isometry inner_sum_left inner_sum_right)
open scoped Classical ComplexConjugate
variable {α:Type*}[Fintype α]
/-- Two independent single-letter slots with any spectator polynomial in flavor 0. -/
def mark(p:α×α)(F:Pol α):Joint α:=X (1,p.1)*(X (2,p.2)*tag 0 F)
lemma tag0_pair(F G:Pol α):Gaussian.inner (tag 0 F) (tag 0 G)=Gaussian.inner F G:=by
 exact gaussian_rename_isometry (⟨fun e=>(0,e),fun _ _ h=>congrArg Prod.snd h⟩:α↪Fin 3×α) F G
lemma first_mark_deriv(i:α)(q:α×α)(G:Pol α):
 pderiv (1,i) (mark q G)=if i=q.1 then X (2,q.2)*tag 0 G else 0:=by
 unfold mark
 simp only [pderiv_mul,pderiv_X,tag_diff 1 0 (by decide),mul_zero,add_zero,Pi.single_apply,Prod.mk.injEq]
 by_cases h:i=q.1
 · simp [h]
 · simp [h,Ne.symm h]
lemma second_mark_deriv(j k:α)(G:Pol α):
 pderiv (2,j) (X (2,k)*tag 0 G)=if j=k then tag 0 G else 0:=by
 simp only [pderiv_mul,pderiv_X,tag_diff 2 0 (by decide),mul_zero,add_zero,Pi.single_apply,Prod.mk.injEq]
 by_cases h:j=k
 · simp [h]
 · simp [h,Ne.symm h]
theorem actual_double_mark_pair(p q:α×α)(F G:Pol α):Gaussian.inner (mark p F) (mark q G)=if p=q then Gaussian.inner F G else 0:=by
 change Gaussian.inner (X (1,p.1)*(X (2,p.2)*tag 0 F)) (mark q G)=_
 rw [actual_adjoint,first_mark_deriv]
 by_cases h:p.1=q.1
 · rw [if_pos h,actual_adjoint,second_mark_deriv]
   by_cases k:p.2=q.2
   · rw [if_pos k,if_pos (Prod.ext h k),tag0_pair]
   · rw [if_neg k,if_neg (fun E=>k (congrArg Prod.snd E))];simp [Gaussian.inner_coeff]
 · rw [if_neg h,if_neg (fun E=>h (congrArg Prod.fst E))];simp [Gaussian.inner_coeff]
def packet(A:α×α→Pol α):Joint α:=∑p:α×α,mark p (A p)
/-- Actual full finite-color double-spectator norm and all mixed coefficients. -/
theorem actual_double_packet(A B:α×α→Pol α):Gaussian.inner (packet A) (packet B)=∑p:α×α,Gaussian.inner (A p) (B p):=by
 unfold packet
 rw [inner_sum_left]
 simp_rw [inner_sum_right,actual_double_mark_pair]
 apply sum_congr rfl;intro p _
 rw [sum_eq_single p]
 · simp
 · intro q _ h;simp [Ne.symm h]
 · simp
#print axioms first_mark_deriv
#print axioms actual_double_mark_pair
#print axioms actual_double_packet
end AdS5CFT4.Protected.L5Mixed
