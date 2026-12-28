import AdS5CFT4.Gauge.SO6CSWords
/-! Local exterior derivative of the actual four-form
 Θ=Tr(A∧δA∧dA + A∧dA∧δA + 3/2 A∧A∧A∧δA).
P_ij=∂_i A_j, R_ij=∂_i δA_j, Q_ijk=∂_i∂_j A_k.
We retain all coordinate assignments; commuting ordinary mixed
derivatives removes d²A, not the non-Abelian curvature. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open Matrix
open scoped BigOperators

def move3:Perm:=Equiv.swap 0 1*Equiv.swap 1 2*Equiv.swap 2 3
theorem move3_values:move3 0=1∧move3 1=2∧move3 2=3∧move3 3=0∧move3 4=4:=by decide
theorem move3_sign:eps move3= -1:=by norm_num [move3,eps,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap]
theorem trAlt_swap(f g:Perm→Mat)(i j:Ix)(hne:i≠j)
    (h:∀σ,f (σ*Equiv.swap i j)=g σ):trAlt g= -trAlt f:=by
  rw [trace_reindex f g (Equiv.swap i j) (fun σ=>congrArg Matrix.trace (h σ)),
    show eps (Equiv.swap i j)= -1 by norm_num [eps,Equiv.Perm.sign_swap hne],neg_one_mul]

def thetaOne(A B:One)(P:Two)(i j k l:Ix):Mat:=A i*B j*P k l
def thetaTwo(A B:One)(P:Two)(i j k l:Ix):Mat:=A i*P j k*B l
def thetaThree(A B:One)(i j k l:Ix):Mat:=A i*A j*A k*B l

def dThetaOne(A B:One)(P R:Two)(Q:Three):ℂ:=
  trAlt (fun σ=>P (σ 0) (σ 1)*B (σ 2)*P (σ 3) (σ 4)
    +A (σ 1)*R (σ 0) (σ 2)*P (σ 3) (σ 4)
    +A (σ 1)*B (σ 2)*Q (σ 0) (σ 3) (σ 4))
def dThetaTwo(A B:One)(P R:Two)(Q:Three):ℂ:=
  trAlt (fun σ=>P (σ 0) (σ 1)*P (σ 2) (σ 3)*B (σ 4)
    +A (σ 1)*Q (σ 0) (σ 2) (σ 3)*B (σ 4)
    +A (σ 1)*P (σ 2) (σ 3)*R (σ 0) (σ 4))
def dThetaThree(A B:One)(P R:Two):ℂ:=
  trAlt (fun σ=>P (σ 0) (σ 1)*A (σ 2)*A (σ 3)*B (σ 4)
    +A (σ 1)*P (σ 0) (σ 2)*A (σ 3)*B (σ 4)
    +A (σ 1)*A (σ 2)*P (σ 0) (σ 3)*B (σ 4)
    +A (σ 1)*A (σ 2)*A (σ 3)*R (σ 0) (σ 4))
def dTheta(A B:One)(P R:Two)(Q:Three):ℂ:=
  dThetaOne A B P R Q+dThetaTwo A B P R Q+(3/2:ℂ)*dThetaThree A B P R

theorem dThetaOne_exact(A B:One)(P R:Two)(Q:Three)
    (sym:∀i j k,Q i j k=Q j i k):
    dThetaOne A B P R Q=w212 P B P-w122 A R P:=by
  let f:Perm→Mat:=fun σ=>A (σ 1)*B (σ 2)*Q (σ 0) (σ 3) (σ 4)
  have E:trAlt f= -trAlt f:=by
    apply trAlt_swap f f 0 3 (by decide)
    intro σ
    simp only [f,Equiv.Perm.mul_apply]
    -- Swapping the first two derivative slots changes the orientation.
    have h0:Equiv.swap (0:Ix) 3 0=3:=by decide
    have h1:Equiv.swap (0:Ix) 3 1=1:=by decide
    have h2:Equiv.swap (0:Ix) 3 2=2:=by decide
    have h3:Equiv.swap (0:Ix) 3 3=0:=by decide
    have h4:Equiv.swap (0:Ix) 3 4=4:=by decide
    rw [h0,h1,h2,h3,h4,sym (σ 3) (σ 0)]
  have Z:trAlt f=0:=by linear_combination (1/2:ℂ)*E
  have U:trAlt (fun σ=>A (σ 1)*R (σ 0) (σ 2)*P (σ 3) (σ 4))= -w122 A R P:=by
    unfold w122
    apply trAlt_swap _ _ 0 1 (by decide)
    intro σ
    simp only [Equiv.Perm.mul_apply]
    rfl
  unfold dThetaOne
  rw [trAlt_add,trAlt_add,U,show trAlt (fun σ=>A (σ 1)*B (σ 2)*Q (σ 0) (σ 3) (σ 4))=0 from Z,add_zero]
  unfold w212
  ring

theorem dThetaTwo_exact(A B:One)(P R:Two)(Q:Three)
    (sym:∀i j k,Q i j k=Q j i k):
    dThetaTwo A B P R Q=w221 P P B-w122 A P R:=by
  let f:Perm→Mat:=fun σ=>A (σ 1)*Q (σ 0) (σ 2) (σ 3)*B (σ 4)
  have E:trAlt f= -trAlt f:=by
    apply trAlt_swap f f 0 2 (by decide)
    intro σ
    simp only [f,Equiv.Perm.mul_apply]
    have h0:Equiv.swap (0:Ix) 2 0=2:=by decide
    have h1:Equiv.swap (0:Ix) 2 1=1:=by decide
    have h2:Equiv.swap (0:Ix) 2 2=0:=by decide
    have h3:Equiv.swap (0:Ix) 2 3=3:=by decide
    have h4:Equiv.swap (0:Ix) 2 4=4:=by decide
    rw [h0,h1,h2,h3,h4,sym (σ 2) (σ 0)]
  have Z:trAlt f=0:=by linear_combination (1/2:ℂ)*E
  have U:trAlt (fun σ=>A (σ 1)*P (σ 2) (σ 3)*R (σ 0) (σ 4))= -w122 A P R:=by
    unfold w122
    have H:=trace_reindex (fun σ=>A (σ 0)*P (σ 1) (σ 2)*R (σ 3) (σ 4))
      (fun σ=>A (σ 1)*P (σ 2) (σ 3)*R (σ 0) (σ 4)) move3 (by
        intro σ
        obtain ⟨c0,c1,c2,c3,c4⟩:=move3_values
        simp only [Equiv.Perm.mul_apply,c0,c1,c2,c3,c4])
    simpa only [move3_sign,neg_one_mul] using H
  unfold dThetaTwo
  rw [trAlt_add,trAlt_add,show trAlt (fun σ=>A (σ 1)*Q (σ 0) (σ 2) (σ 3)*B (σ 4))=0 from Z,U,add_zero]
  unfold w221
  ring

theorem dThetaThree_exact(A B:One)(P R:Two):
    dThetaThree A B P R=w2111 P A A B-w1211 A P A B+w1121 A A P B-w1112 A A A R:=by
  have X:trAlt (fun σ=>A (σ 1)*P (σ 0) (σ 2)*A (σ 3)*B (σ 4))= -w1211 A P A B:=by
    unfold w1211
    apply trAlt_swap _ _ 0 1 (by decide)
    intro σ
    simp only [Equiv.Perm.mul_apply]
    rfl
  have Y:trAlt (fun σ=>A (σ 1)*A (σ 2)*P (σ 0) (σ 3)*B (σ 4))=w1121 A A P B:=by
    unfold w1121
    apply trace_rotate _ _ cyc3 cyc3_sign
    intro σ
    obtain ⟨c0,c1,c2,c3,c4⟩:=cyc3_values
    simp only [Equiv.Perm.mul_apply,c0,c1,c2,c3,c4]
  have Z:trAlt (fun σ=>A (σ 1)*A (σ 2)*A (σ 3)*R (σ 0) (σ 4))= -w1112 A A A R:=by
    unfold w1112
    have H:=trace_reindex (fun σ=>A (σ 0)*A (σ 1)*A (σ 2)*R (σ 3) (σ 4))
      (fun σ=>A (σ 1)*A (σ 2)*A (σ 3)*R (σ 0) (σ 4)) move3 (by
        intro σ
        obtain ⟨c0,c1,c2,c3,c4⟩:=move3_values
        simp only [Equiv.Perm.mul_apply,c0,c1,c2,c3,c4])
    simpa only [move3_sign,neg_one_mul] using H
  unfold dThetaThree
  rw [trAlt_add,trAlt_add,trAlt_add,X,Y,Z]
  unfold w2111
  ring
#print axioms dThetaOne_exact
#print axioms dThetaTwo_exact
#print axioms dThetaThree_exact
end AdS5CFT4.Gauge.SO6CS
