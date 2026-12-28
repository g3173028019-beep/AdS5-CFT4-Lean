import AdS5CFT4.SUSY.D5WilsonCoefficient
/-! Source tangent reduction of the oriented D5 electric κ
numerator. Γ01 comes from the actual lower Lorentz pair
(−iσ₂)σ₁=−σ₃. Γ6789 acts by λ₃ on the actual S⁴ harmonic
chirality labels (physical input, source App.A.2,A.5).
τ₁ and iτ₂ are the physical IIB doublet matrices, not new
internal spacetime directions. We show their product gives
the reduced κ Eq.2.21 and same oriented F1 projection.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.D5Wilson

lemma lower_pair:
 ((-Complex.I) • standardPauli 2)*standardPauli 1= -(standardPauli 3):=by
 ext i j;fin_cases i<;>fin_cases j<;>
 norm_num [standardPauli,SchurKK.sig,pauli,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]

def mu3:V→ₗ[ℂ]V:=wOp ![3,0,0,0,0]
def lambda3:V→ₗ[ℂ]V:=wOp ![0,0,3,0,0]
def tau1:V→ₗ[ℂ]V:=wOp ![0,0,0,1,0]
def tau2:V→ₗ[ℂ]V:=wOp ![0,0,0,2,0]
def tau3:V→ₗ[ℂ]V:=wOp ![0,0,0,3,0]
def gamma01:V→ₗ[ℂ]V:= -mu3
def gammaS4:V→ₗ[ℂ]V:=lambda3
lemma mu3_eval(v:V)(m n l t g:Bool):mu3 v (bit5 m n l t g)=sign m*v (bit5 m n l t g):=by
 have F:flipWord ![3,0,0,0,0] (bit5 m n l t g)=bit5 m n l t g:=by ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 rw [mu3,wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5]
lemma lambda3_eval(v:V)(m n l t g:Bool):lambda3 v (bit5 m n l t g)=sign l*v (bit5 m n l t g):=by
 have F:flipWord ![0,0,3,0,0] (bit5 m n l t g)=bit5 m n l t g:=by ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 rw [lambda3,wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5]
lemma tau1_eval(v:V)(m n l t g:Bool):tau1 v (bit5 m n l t g)=v (bit5 m n l (!t) g):=by
 have F:flipWord ![0,0,0,1,0] (bit5 m n l t g)=bit5 m n l (!t) g:=by ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 rw [tau1,wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5]
lemma tau2_eval(v:V)(m n l t g:Bool):tau2 v (bit5 m n l t g)=yPhase t*v (bit5 m n l (!t) g):=by
 have F:flipWord ![0,0,0,2,0] (bit5 m n l t g)=bit5 m n l (!t) g:=by ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 rw [tau2,wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5]
lemma tau3_eval(v:V)(m n l t g:Bool):tau3 v (bit5 m n l t g)=sign t*v (bit5 m n l t g):=by
 have F:flipWord ![0,0,0,3,0] (bit5 m n l t g)=bit5 m n l t g:=by ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 rw [tau3,wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5]
lemma first_volume(v:V):gamma01 (gammaS4 (tau1 v))= -A v:=by
 ext b
 rw [←bit5_eta b]
 change -(mu3 (lambda3 (tau1 v)) (bit5 (b 0) (b 1) (b 2) (b 3) (b 4)))= -(A v (bit5 (b 0) (b 1) (b 2) (b 3) (b 4)))
 rw [mu3_eval,lambda3_eval,tau1_eval,A_eval,mul_assoc]
lemma flux_volume(v:V):gammaS4 (Complex.I • tau2 v)=B v:=by
 unfold gammaS4
 rw [map_smul]
 ext b;rw [←bit5_eta b]
 change Complex.I*lambda3 (tau2 v) (bit5 (b 0) (b 1) (b 2) (b 3) (b 4))=_
 rw [lambda3_eval,tau2_eval,B_eval]
 generalize b 3=t;generalize b 2=l
 cases t<;>cases l<;>simp [sign,yPhase]<;>ring_nf<;>simp [pow_two,Complex.I_mul_I]
def sourceRaw(β:ℝ)(v:V):V:=gamma01 (gammaS4 (tau1 v))-(β:ℂ) • gammaS4 (Complex.I • tau2 v)
theorem source_reduced(β:ℝ)(v:V):sourceRaw β v= -(A v+(β:ℂ) • B v):=by
 rw [sourceRaw,first_volume,flux_volume,neg_add,sub_eq_add_neg]
theorem actual_F1_gamma(v:V):gamma01 (tau3 v)= -Q v:=by
 ext b;rw [←bit5_eta b]
 change -(mu3 (tau3 v) (bit5 (b 0) (b 1) (b 2) (b 3) (b 4)))= -(Q v (bit5 (b 0) (b 1) (b 2) (b 3) (b 4)))
 rw [mu3_eval,tau3_eval,Q_eval,mul_assoc]
theorem F1_seed(v:V):gamma01 (tau3 v)= -v↔Q v=v:=by
 rw [actual_F1_gamma,neg_inj]

#print axioms lower_pair
#print axioms source_reduced
#print axioms F1_seed
end AdS5CFT4.SUSY.D5Wilson
