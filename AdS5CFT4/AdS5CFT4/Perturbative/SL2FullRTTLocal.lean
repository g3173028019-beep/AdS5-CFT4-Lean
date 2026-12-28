import AdS5CFT4.Perturbative.SL2FullRTTGenerators

/-! True local fundamental auxiliary RTT in the genuine j=1/2
noncompact differential module (complex spectral convention).
All matrix entries are physical endomorphisms; no universal
R-matrix commutation is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open MvPolynomial Complex Matrix

def delta(a b:Fin 2):ℂ:=if a=b then 1 else 0
def J {n:ℕ}(i:Fin n)(a b:Fin 2):Op n:=
    if a=0 then if b=0 then j0 i else jm i else if b=0 then jp i else -j0 i
def Lax {n:ℕ}(i:Fin n)(u:ℂ):Matrix (Fin 2) (Fin 2) (Op n):=
    fun a b=> (u*delta a b) • (1:Op n)+(I:ℂ) • J i a b

theorem plus_zero_lie {n:ℕ}(i:Fin n):bracket (jp i) (j0 i)= -jp i:=by rw [bracket_swap (j0 i) (jp i),zero_plus_lie]
theorem minus_zero_lie {n:ℕ}(i:Fin n):bracket (jm i) (j0 i)=jm i:=by rw [bracket_swap (j0 i) (jm i),zero_minus_lie,neg_neg]
theorem minus_plus_lie {n:ℕ}(i:Fin n):bracket (jm i) (jp i)= -(j0 i+j0 i):=by
  rw [bracket_swap (jp i) (jm i),plus_minus_lie,two_smul]

theorem actual_J_lie {n:ℕ}(i:Fin n)(a b c d:Fin 2):
    bracket (J i a b) (J i c d)=delta a d • J i c b-delta c b • J i a d:=by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [J,delta,bracket_self,bracket_neg_l,bracket_neg_r,zero_plus_lie,zero_minus_lie,
      plus_zero_lie,minus_zero_lie,plus_minus_lie,minus_plus_lie,two_smul] <;> abel

theorem shifted_bracket {n:ℕ}(a b:ℂ)(x y:Op n):
    bracket (a • (1:Op n)+I • x) (b • (1:Op n)+I • y)= -bracket x y:=by
  simp only [bracket,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  simp only [smul_add,smul_smul,I_mul_I,neg_one_smul,neg_sub]
  module

private theorem cross_RTT {n:ℕ}(u v c d:ℂ)(x y:Op n):
    I • (((v*c) • (1:Op n)+I • x)*((u*d) • (1:Op n)+I • y)-
      ((u*c) • (1:Op n)+I • x)*((v*d) • (1:Op n)+I • y))=
        (u-v) • (c • y-d • x):=by
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  simp only [smul_add,smul_sub,smul_smul,I_mul_I,neg_one_smul]
  have E(z:ℂ):I*(z*I)= -z:=by rw [show z*I=I*z by ring,←mul_assoc,I_mul_I,neg_one_mul]
  have F(z:ℂ):I*(I*z)= -z:=by rw [←mul_assoc,I_mul_I,neg_one_mul]
  simp only [E,F]
  module

theorem local_RTT_component {n:ℕ}(i:Fin n)(u v:ℂ)(a b c d:Fin 2):
    (u-v) • bracket (Lax i u a b) (Lax i v c d)=
      I • (Lax i v c b*Lax i u a d-Lax i u c b*Lax i v a d):=by
  unfold Lax
  rw [shifted_bracket,actual_J_lie,cross_RTT]
  rw [neg_sub]

#print axioms actual_J_lie
#print axioms local_RTT_component
end AdS5CFT4.Perturbative.SL2.FullRTT
