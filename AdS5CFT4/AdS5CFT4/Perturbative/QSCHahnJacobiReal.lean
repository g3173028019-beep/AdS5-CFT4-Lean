import AdS5CFT4.Perturbative.QSCHahnJacobiCoefficients
/-! # Exact positive real Jacobi coefficients of the physical QSC polynomials
The three-term relation derived from the actual hypergeometric
coefficients fixes the monic real recurrence with
β_{n+1}=(n+1)^4/[4(2n+1)(2n+3)]>0. The normalization to actual
Q(u)=f(1/2−iu) is tracked by a nonzero complex scale at every spin. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial

def jacBeta(n:ℕ):ℝ:=((n:ℝ)+1)^4/(4*(2*(n:ℝ)+1)*(2*(n:ℝ)+3))
theorem jacBeta_pos(n:ℕ):0<jacBeta n:=by unfold jacBeta;positivity

def realHahn:ℕ→Polynomial ℝ
  | 0=>1
  | 1=>X
  | n+2=>X*realHahn (n+1)-C (jacBeta n)*realHahn n

theorem realHahn_degree_monic(n:ℕ):((realHahn n).natDegree=n∧(realHahn n).Monic)∧
    ((realHahn (n+1)).natDegree=n+1∧(realHahn (n+1)).Monic):=by
  induction n with
  | zero=>simp [realHahn]
  | succ n ih=>
    refine ⟨ih.2,?_⟩
    have M:(X*realHahn (n+1):Polynomial ℝ).Monic:=monic_X.mul ih.2.2
    have P:(X*realHahn (n+1):Polynomial ℝ).natDegree=n+2:=by rw [monic_X.natDegree_mul ih.2.2,natDegree_X,ih.2.1];omega
    have Q:(C (jacBeta n)*realHahn n).natDegree=n:=by rw [natDegree_C_mul (jacBeta_pos n).ne',ih.1.1]
    have L:(C (jacBeta n)*realHahn n).natDegree<(X*realHahn (n+1):Polynomial ℝ).natDegree:=by omega
    change ((X*realHahn (n+1)-C (jacBeta n)*realHahn n).natDegree=n+1+1)∧
      (X*realHahn (n+1)-C (jacBeta n)*realHahn n).Monic
    refine ⟨by rw [natDegree_sub_eq_left_of_natDegree_lt L,P],M.sub_of_left (degree_lt_degree L)⟩

def jacStep(n:ℕ):ℂ:=2*I*(2*(n:ℂ)+1)/((n:ℂ)+1)^2
def jacScale:ℕ→ℂ
  | 0=>1
  | n+1=>jacStep n*jacScale n

theorem jacStep_ne(n:ℕ):jacStep n≠0:=by
  have A:2*(n:ℂ)+1≠0:=by exact_mod_cast (show 2*n+1≠0 by omega)
  have B:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) A) (pow_ne_zero 2 B)

theorem jacScale_ne(n:ℕ):jacScale n≠0:=by
  induction n with
  | zero=>norm_num [jacScale]
  | succ n ih=>exact mul_ne_zero (jacStep_ne n) ih

theorem q_zero_spin(u:ℂ):q 0 u=1:=by simp [q,f,partialF,coefficient,rising]
theorem q_one_spin(u:ℂ):q 1 u=2*I*u:=by
  norm_num [q,f,partialF,coefficient,rising,Finset.sum_range_succ,rapidity]
  <;>ring

theorem physical_three_term(n:ℕ)(u:ℂ):
    q (n+2) u=jacStep (n+1)*u*q (n+1) u+
     (((n:ℂ)+1)^2/((n:ℂ)+2)^2)*q n u:=by
  have H:=true_three_term (S:=n+1) (by omega) (rapidity u)
  have B:((n:ℂ)+2)≠0:=by exact_mod_cast (show n+2≠0 by omega)
  have A:rapidity u-1/2= -I*u:=by unfold rapidity;ring
  rw [A] at H
  unfold jacStep q
  simp only [show n+1-1=n by omega,Nat.cast_succ] at H
  push_cast
  rw [show (n:ℂ)+1+1=(n:ℂ)+2 by ring]
  field_simp [B]
  linear_combination H

theorem scale_beta_relation(n:ℕ):
    (((n:ℂ)+1)^2/((n:ℂ)+2)^2)*jacScale n= -(jacBeta n:ℂ)*jacScale (n+2):=by
  let a:ℂ:=(n:ℂ)+1
  let b:ℂ:=2*(n:ℂ)+1
  let c:ℂ:=2*(n:ℂ)+3
  let d:ℂ:=(n:ℂ)+2
  have A:a≠0:=by dsimp [a];exact_mod_cast Nat.succ_ne_zero n
  have B:b≠0:=by dsimp [b];exact_mod_cast (show 2*n+1≠0 by omega)
  have C:c≠0:=by dsimp [c];exact_mod_cast (show 2*n+3≠0 by omega)
  have D:d≠0:=by dsimp [d];exact_mod_cast (show n+2≠0 by omega)
  have R: -(a^4/(4*b*c))*((2*I*c/d^2)*(2*I*b/a^2))=a^2/d^2:=by
    field_simp [A,B,C,D,mul_ne_zero (mul_ne_zero (by norm_num:(4:ℂ)≠0) B) C]
    ring_nf
    rw [I_sq]
    ring
  have E: -(jacBeta n:ℂ)*(jacStep (n+1)*jacStep n)=a^2/d^2:=by
    unfold jacBeta jacStep
    push_cast
    rw [show (n:ℂ)+1+1=(n:ℂ)+2 by ring,show 2*((n:ℂ)+1)+1=2*(n:ℂ)+3 by ring]
    exact R
  rw [show jacScale (n+2)=jacStep (n+1)*(jacStep n*jacScale n) by rfl]
  change a^2/d^2*jacScale n=_
  rw [←mul_assoc (jacStep (n+1)),←mul_assoc (-(jacBeta n:ℂ)),E]

def jacValue(n:ℕ)(u:ℂ):ℂ:=aeval u (realHahn n)
theorem jacValue_zero(u:ℂ):jacValue 0 u=1:=by simp [jacValue,realHahn]
theorem jacValue_one(u:ℂ):jacValue 1 u=u:=by simp [jacValue,realHahn]
theorem jacValue_rec(n:ℕ)(u:ℂ):
    jacValue (n+2) u=u*jacValue (n+1) u-(jacBeta n:ℂ)*jacValue n u:=by
  simp [jacValue,realHahn]

theorem q_jacobi_pair(n:ℕ)(u:ℂ):q n u=jacScale n*jacValue n u∧
    q (n+1) u=jacScale (n+1)*jacValue (n+1) u:=by
  induction n with
  | zero=>
    rw [q_zero_spin,q_one_spin,jacValue_zero,jacValue_one]
    norm_num [jacScale,jacStep]
    <;>ring
  | succ n ih=>
    refine ⟨ih.2,?_⟩
    rw [physical_three_term n,ih.1,ih.2,jacValue_rec]
    rw [show jacStep (n+1)*u*(jacScale (n+1)*jacValue (n+1) u)=
      jacScale (n+2)*u*jacValue (n+1) u by rw [show jacScale (n+2)=jacStep (n+1)*jacScale (n+1) by rfl];ring]
    rw [show (((n:ℂ)+1)^2/((n:ℂ)+2)^2)*(jacScale n*jacValue n u)=
      -(jacBeta n:ℂ)*jacScale (n+2)*jacValue n u by rw [←mul_assoc,scale_beta_relation]]
    ring

theorem q_jacobi(n:ℕ)(u:ℂ):q n u=jacScale n*jacValue n u:=(q_jacobi_pair n u).1

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.realHahn_degree_monic
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.q_jacobi
