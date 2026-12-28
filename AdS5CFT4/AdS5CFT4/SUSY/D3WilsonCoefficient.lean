import AdS5CFT4.SUSY.D5WilsonCoefficient
/-! Symmetric Wilson D3 AdS2×S2 at the θ=0 pole, using the
same source reduced Pauli basis already verified for D5.
Source Eq.(2.16): κ numerator −C+αD with
C=μ3ν3τ2, D=iν3τ1. This is independent of the D3 DBI
energy and of the antisymmetric D5 numerator. The same
Q=μ3τ3 emerges from the actual product C D.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.D5Wilson

def C3:V→ₗ[ℂ]V:=wOp ![3,3,0,2,0]
def D3:V→ₗ[ℂ]V:=Complex.I • wOp ![0,3,0,1,0]
lemma C3_eval(v:V)(m n l t g:Bool):
 C3 v (bit5 m n l t g)=sign m*sign n*yPhase t*v (bit5 m n l (!t) g):=by
 have F:flipWord ![3,3,0,2,0] (bit5 m n l t g)=bit5 m n l (!t) g:=by
  ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 rw [C3,wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5,mul_assoc]
lemma D3_eval(v:V)(m n l t g:Bool):
 D3 v (bit5 m n l t g)=Complex.I*sign n*v (bit5 m n l (!t) g):=by
 have F:flipWord ![0,3,0,1,0] (bit5 m n l t g)=bit5 m n l (!t) g:=by
  ext i;fin_cases i<;>simp [flipWord,flipOf,bit5]
 change Complex.I*(wOp ![0,3,0,1,0] v (bit5 m n l t g))=_
 rw [wOp_apply,F]
 simp [phaseWord,Fin.prod_univ_succ,phaseOf,bit5,mul_assoc]
lemma C32(v:V):C3 (C3 v)=v:=by
 ext b;rw [←bit5_eta b,C3_eval,C3_eval]
 generalize b 0=m;generalize b 1=n;generalize b 3=t
 cases m<;>cases n<;>cases t<;>simp [sign,yPhase]<;>ring_nf<;>simp [pow_two,Complex.I_mul_I]
lemma D32(v:V):D3 (D3 v)= -v:=by
 ext b;rw [←bit5_eta b,D3_eval,D3_eval]
 generalize b 1=n;generalize b 3=t
 cases n<;>cases t<;>simp [sign]<;>ring_nf<;>simp [pow_two,Complex.I_mul_I]
theorem C3D3(v:V):C3 (D3 v)=Q v:=by
 ext b;rw [←bit5_eta b,C3_eval,D3_eval,Q_eval]
 generalize b 0=m;generalize b 1=n;generalize b 3=t
 cases m<;>cases n<;>cases t<;>simp [sign,yPhase]<;>ring_nf<;>simp [pow_two,Complex.I_mul_I]
theorem D3C3(v:V):D3 (C3 v)= -Q v:=by
 ext b;rw [←bit5_eta b,D3_eval,C3_eval]
 change _= -(Q v (bit5 (b 0) (b 1) (b 2) (b 3) (b 4)))
 rw [Q_eval]
 generalize b 0=m;generalize b 1=n;generalize b 3=t
 cases m<;>cases n<;>cases t<;>simp [sign,yPhase]<;>ring_nf<;>simp [pow_two,Complex.I_mul_I]
lemma C3Q(v:V):C3 (Q v)=D3 v:=by rw [←C3D3,C32]
lemma S1C3(v:V):S1 (C3 v)= -C3 (S1 v):=by
 ext b;rw [←bit5_eta b,S1_eval,C3_eval]
 change _= -(C3 (S1 v) (bit5 (b 0) (b 1) (b 2) (b 3) (b 4)))
 rw [C3_eval,S1_eval]
 generalize b 0=m;generalize b 1=n;generalize b 2=l;generalize b 3=t
 cases m<;>cases n<;>cases l<;>cases t<;>simp [sign,yPhase]<;>ring_nf<;>simp [pow_two,Complex.I_mul_I]
lemma S1D3(v:V):S1 (D3 v)= -D3 (S1 v):=by
 ext b;rw [←bit5_eta b,S1_eval,D3_eval]
 change _= -(D3 (S1 v) (bit5 (b 0) (b 1) (b 2) (b 3) (b 4)))
 rw [D3_eval,S1_eval]
 generalize b 0=m;generalize b 1=n;generalize b 2=l;generalize b 3=t
 cases m<;>cases n<;>cases l<;>cases t<;>simp [sign,yPhase]<;>ring_nf<;>simp [pow_two,Complex.I_mul_I]
lemma S1Q(v:V):S1 (Q v)=Q (S1 v):=by
 ext b;rw [←bit5_eta b,S1_eval,Q_eval,Q_eval,S1_eval]
 generalize b 0=m;generalize b 2=l;generalize b 3=t
 cases m<;>cases l<;>cases t<;>simp [sign,yPhase]<;>ring_nf<;>simp [pow_two,Complex.I_mul_I]

#print axioms C3D3
#print axioms D3C3
#print axioms S1C3
#print axioms S1D3
#print axioms S1Q
end AdS5CFT4.SUSY.D5Wilson
