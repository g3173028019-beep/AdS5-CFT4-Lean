import AdS5CFT4.SUSY.TwistSpatialQuotient
/-! Actual double-cover action of the half-angle factor used in the
spatial quotient. In the chosen conventions the product γ_i γ_j
rotates the vector plane through *minus* the full angle. The
other four coordinate axes are unchanged. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.SpatialTwist
open SphereSpin IIBSpin
lemma anti6(i j:Fin 6)(h:i≠j):γ i*γ j= -(γ j*γ i):=by
 have E:=cliff i j
 rw [if_neg h] at E
 exact eq_neg_of_add_eq_zero_left E
def biv(i j:Fin 6):Mat6:=γ i*γ j
lemma biv_square(i j:Fin 6)(h:i≠j):biv i j*biv i j= -(1:Mat6):=by
 unfold biv
 rw [show (γ i*γ j)*(γ i*γ j)=γ i*(γ j*γ i)*γ j by noncomm_ring,
     anti6 j i h.symm,mul_neg,←mul_assoc,square,one_mul,neg_mul,square]
lemma bi_left(i j:Fin 6)(h:i≠j):biv i j*γ i= -γ j:=by
 unfold biv;rw [mul_assoc,anti6 j i h.symm,mul_neg,←mul_assoc,square,one_mul]
lemma bi_right(i j:Fin 6):γ i*biv i j=γ j:=by rw [biv,←mul_assoc,square,one_mul]
lemma bj_left(i j:Fin 6):biv i j*γ j=γ i:=by rw [biv,mul_assoc,square,mul_one]
lemma bj_right(i j:Fin 6)(h:i≠j):γ j*biv i j= -γ i:=by
 unfold biv;rw [←mul_assoc,anti6 j i h.symm,neg_mul,mul_assoc,square,mul_one]
lemma other_comm(i j k:Fin 6)(hi:k≠i)(hj:k≠j):γ k*biv i j=biv i j*γ k:=by
 unfold biv
 rw [←mul_assoc,anti6 k i hi,neg_mul,mul_assoc,anti6 k j hj,mul_neg,neg_neg,←mul_assoc]
def fullRotor(a b:ℂ)(i j:Fin 6):Mat6:=a • (1:Mat6)+b • biv i j
theorem rotor_inv(a b:ℂ)(i j:Fin 6)(h:i≠j)(u:a*a+b*b=1):
 fullRotor a b i j*fullRotor a (-b) i j=1:=by
 calc
  _=(a*a) • (1:Mat6)+(a*(-b)+b*a) • biv i j+(b*(-b)) • (biv i j*biv i j):=by
   unfold fullRotor
   simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_add,smul_smul]
   module
  _=(a*a+b*b) • (1:Mat6):=by
   rw [biv_square i j h]
   module
  _=_:=by rw [u,one_smul]
theorem rotor_i(a b:ℂ)(i j:Fin 6)(h:i≠j):
 fullRotor a b i j*γ i*fullRotor a (-b) i j=
 (a*a-b*b) • γ i-(2*a*b) • γ j:=by
 unfold fullRotor
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,
   bi_left i j h,bi_right i j,bj_right i j h,neg_mul,mul_neg,smul_neg,smul_add]
 module
theorem rotor_j(a b:ℂ)(i j:Fin 6)(h:i≠j):
 fullRotor a b i j*γ j*fullRotor a (-b) i j=
 (a*a-b*b) • γ j+(2*a*b) • γ i:=by
 unfold fullRotor
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,
   bj_left i j,bj_right i j h,bi_right i j,neg_mul,mul_neg,smul_neg,smul_add]
 module
theorem rotor_other(a b:ℂ)(i j k:Fin 6)(h:i≠j)(hi:k≠i)(hj:k≠j)(u:a*a+b*b=1):
 fullRotor a b i j*γ k*fullRotor a (-b) i j=γ k:=by
 have E:γ k*fullRotor a (-b) i j=fullRotor a (-b) i j*γ k:=by
  unfold fullRotor;rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_one,one_mul,other_comm i j k hi hj]
 rw [mul_assoc,E,←mul_assoc,rotor_inv a b i j h u,one_mul]
def first(i:Fin 3):Fin 6:=![0,2,4] i
def second(i:Fin 3):Fin 6:=![1,3,5] i
lemma plane_ne(i:Fin 3):first i≠second i:=by fin_cases i<;>decide
theorem step_is_half_angle(i:Fin 3):
 aStep i=upper (fullRotor (1/2) (((Real.sqrt 3:ℝ):ℂ)/2) (first i) (second i)):=by
 rw [step_formula]
 unfold fullRotor biv
 have E(A B:Mat6):upper (A+B)=upper A+upper B:=rfl
 rw [E,upper_smul,upper_smul,upper_one]
 congr 1
 fin_cases i<;>rfl
lemma half_norm:(1/2:ℂ)*(1/2)+((Real.sqrt 3:ℝ):ℂ)/2*(((Real.sqrt 3:ℝ):ℂ)/2)=1:=by
 ring_nf
 rw [sqrt3C];ring
theorem actual_plane_i(i:Fin 3):
 fullRotor (1/2) (((Real.sqrt 3:ℝ):ℂ)/2) (first i) (second i)*γ (first i)*
 fullRotor (1/2) (-((Real.sqrt 3:ℝ):ℂ)/2) (first i) (second i)=
 (-1/2:ℂ) • γ (first i)-(((Real.sqrt 3:ℝ):ℂ)/2) • γ (second i):=by
 rw [show -((Real.sqrt 3:ℝ):ℂ)/2= -(((Real.sqrt 3:ℝ):ℂ)/2) by ring,rotor_i _ _ _ _ (plane_ne i)]
 have E:(1/2:ℂ)*(1/2)-(((Real.sqrt 3:ℝ):ℂ)/2)*(((Real.sqrt 3:ℝ):ℂ)/2)= -1/2:=by
  ring_nf;rw [sqrt3C];ring
 rw [E]
 module
#print axioms rotor_inv
#print axioms rotor_i
#print axioms rotor_j
#print axioms rotor_other
#print axioms step_is_half_angle
#print axioms actual_plane_i
end AdS5CFT4.SUSY.SpatialTwist
