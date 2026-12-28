import AdS5CFT4.SUSY.TwistorBarQWard
/-! First-order algebraic jet of the genuine rational NMHV
five-bracket. Product jets are the exact constant and linear
coefficients modulo a square-zero central parameter, including
the ordered noncommutative exterior product. This connects
the previously computed barQ cancellation to the requested
bosonic differentiation of the actual ratio. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwistorBarQ
open Finset AdS5CFT4.Perturbative.Twistor
variable {V:Type*}[AddCommGroup V][Module ℂ V]
def jm{A:Type*}[Ring A](x y:A×A):A×A:=(x.1*y.1,x.2*y.1+x.1*y.2)
def j4{A:Type*}[Ring A](x:Fin 4→A×A):A×A:=jm (jm (jm (x 0) (x 1)) (x 2)) (x 3)
def j5{A:Type*}[Ring A](x:Fin 5→A×A):A×A:=jm (jm (jm (jm (x 0) (x 1)) (x 2)) (x 3)) (x 4)
lemma wed_four(q:Fin 4→V):wed q=((odd (q 0)*odd (q 1))*odd (q 2))*odd (q 3):=by
 unfold wed odd
 rw [ExteriorAlgebra.ιMulti_apply]
 simp [List.ofFn_succ,mul_assoc]
lemma actual_q_affine(z:Five)(χ:Fin 5→Fin 4→V)(a:Fin 4)(j:Fin 5)(b:Fin 4)(t:ℂ):
 fiveQ (perturb z a j t) χ b=fiveQ z χ b+t • dq z χ a j b:=by
 unfold fiveQ dq
 simp_rw [actual_cofactor_direction,add_smul,mul_smul,sum_add_distrib,smul_sum]
lemma exact_numerator_jet(z:Five)(χ:Fin 5→Fin 4→V)(a:Fin 4)(j:Fin 5):
 j4 (fun b=>(odd (fiveQ z χ b),odd (dq z χ a j b)))=(fiveDelta z χ,dDelta z χ a j):=by
 apply Prod.ext
 · change ((odd (fiveQ z χ 0)*odd (fiveQ z χ 1))*odd (fiveQ z χ 2))*odd (fiveQ z χ 3)=wed (fiveQ z χ)
   rw [wed_four]
 · unfold j4 jm dDelta
   simp [Fin.sum_univ_four,wed_four,Function.update_apply,add_mul,mul_add,mul_assoc]
lemma exact_denominator_jet(z:Five)(a:Fin 4)(j:Fin 5)(P:∀i,cofactor z i≠0):
 j5 (fun i=>(cofactor z i,dc z a i j))=(fiveDenom z,fiveDenom z*denLog z a j):=by
 apply Prod.ext
 · simp [j5,jm,fiveDenom,Fin.prod_univ_succ,mul_assoc]
 · simp [j5,jm,fiveDenom,denLog,Fin.prod_univ_succ,Fin.sum_univ_succ]
   field_simp [P 0,P 1,P 2,P 3,P 4] <;>ring
def invJ(x:ℂ × ℂ):ℂ × ℂ:=(x.1⁻¹,-(x.1⁻¹)^2*x.2)
lemma actual_inverse_jet(x:ℂ × ℂ)(h:x.1≠0):jm x (invJ x)=(1,0):=by
 apply Prod.ext <;>simp [jm,invJ,h]
 field_simp [h] <;>ring
def scaleJ(s:ℂ × ℂ)(v:ExteriorAlgebra ℂ V × ExteriorAlgebra ℂ V):
 ExteriorAlgebra ℂ V × ExteriorAlgebra ℂ V:=(s.1 • v.1,s.1 • v.2+s.2 • v.1)
theorem actual_ratio_first_jet(z:Five)(χ:Fin 5→Fin 4→V)(a:Fin 4)(j:Fin 5)(P:∀i,cofactor z i≠0):
 scaleJ (invJ (j5 (fun i=>(cofactor z i,dc z a i j))))
  (j4 (fun b=>(odd (fiveQ z χ b),odd (dq z χ a j b))))=
  (fiveBracket z χ,dRatio z χ a j):=by
 rw [exact_denominator_jet z a j P,exact_numerator_jet]
 apply Prod.ext
 · rfl
 · have H:fiveDenom z≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>P i)
   change (fiveDenom z)⁻¹ • dDelta z χ a j+
     (-(fiveDenom z)⁻¹^2*(fiveDenom z*denLog z a j)) • fiveDelta z χ=_
   have E:-(fiveDenom z)⁻¹^2*(fiveDenom z*denLog z a j)=
       -((fiveDenom z)⁻¹*denLog z a j):=by field_simp [H] <;>ring
   rw [E,dRatio,smul_sub,smul_smul,sub_eq_add_neg,neg_smul]
#print axioms actual_q_affine
#print axioms exact_numerator_jet
#print axioms exact_denominator_jet
#print axioms actual_ratio_first_jet
end AdS5CFT4.SUSY.TwistorBarQ
