import AdS5CFT4.SUSY.D5WilsonPauliWord
/-! Actual reduced Pauli matrices in the source Killing-spinor
coefficients, with explicit sign and base-spinor actions.
Yamaguchi hep-th/0603208 equations 2.9–2.11, 2.21 and
Appendix A. No assumption that the source's projected seed
matrix has a particular rank; that is checked separately.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.D5Wilson

def A:V→ₗ[ℂ]V:=wOp ![3,0,3,1,0] -- μ3 λ3 τ1
def B:V→ₗ[ℂ]V:=Complex.I • wOp ![0,0,3,2,0] -- i λ3 τ2
def Q:V→ₗ[ℂ]V:=wOp ![3,0,0,3,0] -- μ3 τ3
def S1:V→ₗ[ℂ]V:=wOp ![2,0,3,2,1]
def S2:V→ₗ[ℂ]V:=wOp ![0,1,3,0,1]
def S3:V→ₗ[ℂ]V:=wOp ![0,0,1,0,2]
def Weyl:V→ₗ[ℂ]V:= -wOp ![3,3,3,0,3]

lemma A_eval(v:V)(m n l t g:Bool):
 A v (bit5 m n l t g)=sign m*sign l*v (bit5 m n l (!t) g):=by
 have F:flipWord ![3,0,3,1,0] (bit5 m n l t g)=bit5 m n l (!t) g:=by
  ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 rw [A,wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5]
lemma B_eval(v:V)(m n l t g:Bool):
 B v (bit5 m n l t g)=sign l*sign t*v (bit5 m n l (!t) g):=by
 have F:flipWord ![0,0,3,2,0] (bit5 m n l t g)=bit5 m n l (!t) g:=by
  ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 change Complex.I*(wOp ![0,0,3,2,0] v (bit5 m n l t g))=_
 rw [wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5]
 cases t<;>cases l<;>simp [yPhase,sign]<;>ring_nf<;>simp [pow_two,Complex.I_mul_I]
lemma Q_eval(v:V)(m n l t g:Bool):
 Q v (bit5 m n l t g)=sign m*sign t*v (bit5 m n l t g):=by
 have F:flipWord ![3,0,0,3,0] (bit5 m n l t g)=bit5 m n l t g:=by
  ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 rw [Q,wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5]
lemma S1_eval(v:V)(m n l t g:Bool):
 S1 v (bit5 m n l t g)=yPhase m*sign l*yPhase t*v (bit5 (!m) n l (!t) (!g)):=by
 have F:flipWord ![2,0,3,2,1] (bit5 m n l t g)=bit5 (!m) n l (!t) (!g):=by
  ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 rw [S1,wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5,mul_assoc]
lemma S2_eval(v:V)(m n l t g:Bool):
 S2 v (bit5 m n l t g)=sign l*v (bit5 m (!n) l t (!g)):=by
 have F:flipWord ![0,1,3,0,1] (bit5 m n l t g)=bit5 m (!n) l t (!g):=by
  ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 rw [S2,wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5]
lemma S3_eval(v:V)(m n l t g:Bool):
 S3 v (bit5 m n l t g)=yPhase g*v (bit5 m n (!l) t (!g)):=by
 have F:flipWord ![0,0,1,0,2] (bit5 m n l t g)=bit5 m n (!l) t (!g):=by
  ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 rw [S3,wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5]
lemma W_eval(v:V)(m n l t g:Bool):
 Weyl v (bit5 m n l t g)= -(sign m*sign n*sign l*sign g*v (bit5 m n l t g)):=by
 have F:flipWord ![3,3,3,0,3] (bit5 m n l t g)=bit5 m n l t g:=by
  ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 change -(wOp ![3,3,3,0,3] v (bit5 m n l t g))=_
 rw [wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5,mul_assoc]

def admissible(v:V):Prop:=S1 v=v ∧ S2 v=v ∧ S3 v=v ∧ Weyl v=v

lemma A2(v:V):A (A v)=v:=by
 ext b
 rw [←bit5_eta b,A_eval,A_eval]
 generalize b 0=m;generalize b 2=l;generalize b 3=t
 cases m<;>cases l<;>cases t<;>simp [sign]
lemma B2(v:V):B (B v)= -v:=by
 ext b
 rw [←bit5_eta b,B_eval,B_eval]
 generalize b 2=l;generalize b 3=t
 cases l<;>cases t<;>simp [sign]
lemma Q2(v:V):Q (Q v)=v:=by
 ext b
 rw [←bit5_eta b,Q_eval,Q_eval]
 generalize b 0=m;generalize b 3=t
 cases m<;>cases t<;>simp [sign]
theorem AB(v:V):A (B v)= -Q v:=by
 ext b
 rw [←bit5_eta b,A_eval,B_eval]
 change _= -(Q v (bit5 (b 0) (b 1) (b 2) (b 3) (b 4)))
 rw [Q_eval]
 generalize b 0=m;generalize b 2=l;generalize b 3=t
 cases m<;>cases l<;>cases t<;>simp [sign]
theorem BA(v:V):B (A v)=Q v:=by
 ext b
 rw [←bit5_eta b,B_eval,A_eval,Q_eval]
 generalize b 0=m;generalize b 2=l;generalize b 3=t
 cases m<;>cases l<;>cases t<;>simp [sign]
lemma S3A(v:V):S3 (A v)= -A (S3 v):=by
 ext b
 rw [←bit5_eta b,S3_eval,A_eval]
 change _= -(A (S3 v) (bit5 (b 0) (b 1) (b 2) (b 3) (b 4)))
 rw [A_eval,S3_eval]
 generalize b 0=m;generalize b 2=l;generalize b 4=g
 cases m<;>cases l<;>cases g<;>simp [sign,yPhase]<;>ring
lemma S3B(v:V):S3 (B v)= -B (S3 v):=by
 ext b
 rw [←bit5_eta b,S3_eval,B_eval]
 change _= -(B (S3 v) (bit5 (b 0) (b 1) (b 2) (b 3) (b 4)))
 rw [B_eval,S3_eval]
 generalize b 2=l;generalize b 3=t;generalize b 4=g
 cases l<;>cases t<;>cases g<;>simp [sign,yPhase]<;>ring
lemma S3Q(v:V):S3 (Q v)=Q (S3 v):=by
 ext b
 rw [←bit5_eta b,S3_eval,Q_eval,Q_eval,S3_eval];ring

#print axioms AB
#print axioms BA
#print axioms S3A
#print axioms S3B
#print axioms S3Q
end AdS5CFT4.SUSY.D5Wilson
