import AdS5CFT4.SUSY.TensorTorusSpinorReality
/-! The translational sector of the free six-dimensional (2,0)
super-Poincare algebra, in the explicit chiral basis above.
Physical input: the translation bracket of chiral USp(4)
supercharges is Ω_IJ P_AB; no independent extended-object
charges are turned on. This normalization takes the mixed
four-dimensional Q,Qbar bracket to the actual Pauli matrix,
i.e. the original Lorentz.lean convention. All reductions
below are contractions of that actual bracket, with the
symplectic Majorana conjugate ordinary dotted charge. -/
noncomputable section
open Matrix BigOperators Finset
namespace AdS5CFT4.SUSY.TensorSpin

def undot(a:Fin 2):Fin 4:=![0,1] a
def dot(a:Fin 2):Fin 4:=![2,3] a
def epsilon(a b:Fin 2):ℂ:=(!![0,1;-1,0]:Matrix (Fin 2) (Fin 2) ℂ) a b
def bracket6(p:Momentum6)(a b i j:Fin 4):ℂ:=J i j*z6 p a b
lemma skew_z(p:Momentum6)(a b:Fin 4):z6 p a b= -z6 p b a:=by
 fin_cases a <;>fin_cases b <;>simp [z6,skew]
theorem actual_bracket_symmetric(p:Momentum6)(a b i j:Fin 4):
 bracket6 p a b i j=bracket6 p b a j i:=by
 unfold bracket6
 have H:J i j= -J j i:=by
  have E:=congrArg (fun M:M4=>M j i) actual_J_skew
  exact E
 rw [H,skew_z p a b,neg_mul_neg]
lemma z_left(p:Momentum6)(a b:Fin 2):z6 p (undot a) (undot b)=epsilon a b*eta p:=by
 fin_cases a <;>fin_cases b <;>simp [z6,skew,undot,epsilon]
lemma z_right(p:Momentum6)(a b:Fin 2):z6 p (dot a) (dot b)=epsilon a b*etaBar p:=by
 fin_cases a <;>fin_cases b <;>simp [z6,skew,dot,epsilon]
lemma z_mixed(p:Momentum6)(a b:Fin 2):z6 p (undot a) (dot b)=pauli p.p a b:=by
 fin_cases a <;>fin_cases b <;>rfl

-- On a fixed SMW spinor the dotted ordinary conjugate
-- is J times the chiral lower block, since J*(-J)=1.
def qq(p:Momentum6)(a b:Fin 2)(i j:Fin 4):ℂ:=bracket6 p (undot a) (undot b) i j
def qqBar(p:Momentum6)(a b:Fin 2)(i j:Fin 4):ℂ:=
 ∑k:Fin 4,J j k*bracket6 p (undot a) (dot b) i k
def qBarqBar(p:Momentum6)(a b:Fin 2)(i j:Fin 4):ℂ:=
 ∑k:Fin 4,∑l:Fin 4,J i k*J j l*bracket6 p (dot a) (dot b) k l
theorem actual_left_central(p:Momentum6)(a b:Fin 2)(i j:Fin 4):
 qq p a b i j=epsilon a b*J i j*eta p:=by
 rw [qq,bracket6,z_left];ring
theorem actual_mixed_translation(p:Momentum6)(a b:Fin 2)(i j:Fin 4):
 qqBar p a b i j=(if i=j then pauli p.p a b else 0):=by
 unfold qqBar bracket6
 simp_rw [z_mixed,←mul_assoc]
 rw [←Finset.sum_mul]
 have E:∑ k:Fin 4,J j k*J i k=(1:M4) j i:=by
  exact congrArg (fun M:M4=>M j i) actual_J_orthogonal
 rw [E]
 simp [Matrix.one_apply,eq_comm]
lemma omega_congruence:J*J*Jᵀ=J:=by rw [Matrix.mul_assoc,actual_J_orthogonal,mul_one]
theorem actual_right_central(p:Momentum6)(a b:Fin 2)(i j:Fin 4):
 qBarqBar p a b i j=epsilon a b*J i j*etaBar p:=by
 unfold qBarqBar bracket6
 simp_rw [z_right]
 fin_cases i <;>fin_cases j <;>simp [J,Fin.sum_univ_four] <;>ring
theorem actual_zero_mode(p:Momentum6)(U:p.u=0)(V:p.v=0)(a b:Fin 2)(i j:Fin 4):
 qq p a b i j=0 ∧ qBarqBar p a b i j=0 ∧
 qqBar p a b i j=(if i=j then pauli p.p a b else 0):=by
 rw [actual_left_central,actual_right_central,actual_mixed_translation]
 simp [eta,etaBar,U,V]
theorem actual_central_norm(p:Momentum6):Complex.normSq (eta p)=p.u^2+p.v^2:=by
 simp [eta,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
theorem actual_null_central_mass(p:Momentum6)(H:sq6 p=0):
 p.p.square= -Complex.normSq (eta p):=by rw [actual_central_norm,actual_six_null_kk p H]
#print axioms actual_bracket_symmetric
#print axioms actual_zero_mode
#print axioms actual_left_central
#print axioms actual_right_central
#print axioms actual_null_central_mass
end AdS5CFT4.SUSY.TensorSpin
