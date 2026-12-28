import AdS5CFT4.SUSY.TwistorBarQDerivative
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! The actual cofactor derivative rank-two identity. One
regular four-column pivot suffices. Its complementary row
gives the actual right-inverse vector, rather than positing
a factorization of the derivative. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwistorBarQ
open Matrix Finset AdS5CFT4.Perturbative.Twistor
def rightU(z:Five)(a:Fin 4)(i:Fin 5):ℂ:=dc z a 4 i/cofactor z 4
lemma U_last(z:Five)(a:Fin 4):rightU z a 4=0:=by simp [rightU,dc_diag]
lemma actual_U(z:Five)(a r:Fin 4)(P:cofactor z 4≠0):
 (∑i:Fin 5,rightU z a i*z i r)=if r=a then 1 else 0:=by
 calc
  _=∑i:Fin 5,-(dc z a i 4*z i r)*(cofactor z 4)⁻¹:=by
    apply sum_congr rfl;intro i _
    rw [rightU,dc_skew z a 4 i]
    ring
  _=-(∑i:Fin 5,dc z a i 4*z i r)/cofactor z 4:=by
    rw [←sum_mul,Finset.sum_neg_distrib,div_eq_mul_inv]
  _=_:=by rw [differentiated_relation,neg_neg];split_ifs <;>simp [P]
lemma actual_pivot(z:Five):cofactor z 4=(fiveMinor z 4).det:=by norm_num [cofactor]
lemma last_kernel_zero(z:Five)(P:cofactor z 4≠0)(w:Fin 5→ℂ)
 (H:∀r:Fin 4,∑i:Fin 5,w i*z i r=0)(h:w 4=0):w=0:=by
 let w₀:Fin 4→ℂ:=fun j=>w j.castSucc
 have E:(fiveMinor z 4)*ᵥw₀=0:=by
  ext r
  have T:=H r
  rw [Fin.sum_univ_castSucc] at T
  change (∑j:Fin 4,w j.castSucc*z j.castSucc r)+w 4*z 4 r=0 at T
  rw [h,zero_mul,add_zero] at T
  have S(j:Fin 4):(4:Fin 5).succAbove j=j.castSucc:=by fin_cases j <;>rfl
  simpa [Matrix.mulVec,dotProduct,fiveMinor,w₀,S,mul_comm] using T
 have Z:w₀=0:=by
  by_contra N
  apply P
  rw [actual_pivot]
  exact (Matrix.exists_mulVec_eq_zero_iff (M:=fiveMinor z 4)).mp ⟨w₀,N,E⟩
 ext i
 fin_cases i
 · exact congrFun Z 0
 · exact congrFun Z 1
 · exact congrFun Z 2
 · exact congrFun Z 3
 · exact h
theorem actual_dc_rank_two(z:Five)(a:Fin 4)(P:cofactor z 4≠0)(i j:Fin 5):
 dc z a i j=cofactor z i*rightU z a j-rightU z a i*cofactor z j:=by
 let w:Fin 5→ℂ:=fun k=>dc z a k j-(cofactor z k*rightU z a j-rightU z a k*cofactor z j)
 have H(r:Fin 4):∑k:Fin 5,w k*z k r=0:=by
  unfold w
  simp only [sub_mul,sum_sub_distrib]
  have C:(∑k:Fin 5,cofactor z k*rightU z a j*z k r)=0:=by
    calc
      _=rightU z a j*(∑k:Fin 5,cofactor z k*z k r):=by rw [mul_sum];apply sum_congr rfl;intro k _;ring
      _=0:=by rw [cofactor_relation_row,mul_zero]
  have U:(∑k:Fin 5,rightU z a k*cofactor z j*z k r)=
      cofactor z j*(if r=a then 1 else 0):=by
    calc
     _=cofactor z j*(∑k:Fin 5,rightU z a k*z k r):=by rw [mul_sum];apply sum_congr rfl;intro k _;ring
     _=_:=by rw [actual_U z a r P]
  rw [differentiated_relation,C,U]
  split_ifs <;>ring
 have H4:w 4=0:=by
  change dc z a 4 j-(cofactor z 4*rightU z a j-rightU z a 4*cofactor z j)=0
  rw [U_last,zero_mul,sub_zero,rightU]
  field_simp [P] <;>ring
 exact sub_eq_zero.mp (congrFun (last_kernel_zero z P w H H4) i)
#print axioms actual_U
#print axioms last_kernel_zero
#print axioms actual_dc_rank_two
end AdS5CFT4.SUSY.TwistorBarQ
