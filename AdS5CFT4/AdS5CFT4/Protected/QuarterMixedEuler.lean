import AdS5CFT4.Protected.QuarterMixedDHessian
/-! Actual X-flavor Euler readout of the nonprotected polynomial
and its differentiated Euler identity. The complete crossed
Hessian sum is exactly twice its physical overlap with any
other polynomial, before imposing protected orthogonality. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterMixed
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative AdS5CFT4.Protected
open AdS5CFT4.Perturbative.BargmannTransport

def EulerX{N:ℕ}(F:P N):P N:=∑e:Edge N,X (false,e)*pderiv (false,e) F

lemma actual_word_insert{N:ℕ}(w:Word):
 (∑e:Edge N,X (false,e)*(word w:Mat (Fin N) (P N)) e.2 e.1)=obs (false::w):=by
 rw [Fintype.sum_prod_type]
 simp [obs,word,Matrix.trace,Matrix.mul_apply,letter]

theorem actual_D_euler(N:ℕ):EulerX (Dpoly N)=2*Dpoly N:=by
 unfold EulerX
 have H(e:Edge N):pderiv (false,e) (Dpoly N)=
   (word [false,true,true]:Mat (Fin N) (P N)) e.2 e.1+
   (word [true,true,false]:Mat (Fin N) (P N)) e.2 e.1-
    2*(word [true,false,true]:Mat (Fin N) (P N)) e.2 e.1:=first_D N e.2 e.1
 simp_rw [H,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,show ∀a b:P N,a*(2*b)=2*(a*b) from fun a b=>by ring,←mul_sum,actual_word_insert]
 rw [show (obs [false,true,true,false]:P N)=obs [false,false,true,true] from (obs_rotate [false] [false,true,true]).symm]
 unfold Dpoly blockFour alternatingFour
 ring

lemma true_euler_deriv{N:ℕ}(f:Edge N)(F:P N):
 pderiv (false,f) (EulerX F)=pderiv (false,f) F+∑e:Edge N,X (false,e)*Hx e f F:=by
 unfold EulerX Hx
 simp only [map_sum,pderiv_mul,pderiv_X,Pi.single_apply,sum_add_distrib]
 congr 1
 rw [sum_eq_single f]
 · simp
 · intro e _ H
   have Z:(false,f)≠(false,e):=by intro E;exact H (congrArg Prod.snd E).symm
   simp [H]
 · simp

lemma actual_D_reconstruction_one{N:ℕ}(f:Edge N):
 (∑e:Edge N,X (false,e)*Hx e f (Dpoly N))=pderiv (false,f) (Dpoly N):=by
 have E:=true_euler_deriv f (Dpoly N)
 rw [actual_D_euler,show (2:P N)=C (2:ℂ) by rw [map_ofNat],pderiv_C_mul,map_ofNat] at E
 linear_combination -E

theorem actual_D_reconstruction(N:ℕ):
 (∑e:Edge N,∑f:Edge N,X (false,e)*(X (false,f)*Hx e f (Dpoly N)))=2*Dpoly N:=by
 rw [sum_comm]
 calc
   _=∑f:Edge N,X (false,f)*(∑e:Edge N,X (false,e)*Hx e f (Dpoly N)):=by
     apply sum_congr rfl;intro f _
     rw [mul_sum]
     apply sum_congr rfl;intro e _;ring
   _=_:=by simp_rw [actual_D_reconstruction_one];exact actual_D_euler N

lemma two_adjoint{N:ℕ}(e f:Edge N)(F G:P N):
 Gaussian.inner (Hx e f F) G=Gaussian.inner F (X (false,e)*(X (false,f)*G)):=by
 unfold Hx
 rw [←inner_conj,←actual_adjoint,←actual_adjoint,inner_conj]

theorem true_crossed_hessian{N:ℕ}(F:P N):
 (∑e:Edge N,∑f:Edge N,Gaussian.inner (Hx e f F) (Hx e f (Dpoly N)))=
 2*Gaussian.inner F (Dpoly N):=by
 simp_rw [two_adjoint,←inner_sum_right]
 rw [actual_D_reconstruction,show (2:P N)=C (2:ℂ) by rw [map_ofNat],PPWave.gram_scalar_right]

#print axioms actual_D_euler
#print axioms actual_D_reconstruction
#print axioms true_crossed_hessian
end AdS5CFT4.Protected.QuarterMixed
