import AdS5CFT4.Perturbative.QSCHahnGaudinRealProduct
/-! # Actual root factors of the two-site Gaudin normalization.
The physical Hahn normalization at u=−i/2 determines the exact product
of all bare rapidity factors, independently of any ABA scalar product. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset Real
open scoped BigOperators

def driveProduct(n:ℕ):ℝ:=∏i:Fin n,((rootOrder n i)^2+1/4)

theorem jacStep_norm(n:ℕ):‖jacStep n‖=2*(2*(n:ℝ)+1)/((n:ℝ)+1)^2:=by
  unfold jacStep
  rw [norm_div,norm_mul,norm_mul,Complex.norm_I,mul_one,norm_pow]
  have A:2*(n:ℂ)+1=((2*n+1:ℕ):ℂ):=by push_cast;ring
  have B:(n:ℂ)+1=((n+1:ℕ):ℂ):=by push_cast;ring
  rw [A,B,Complex.norm_natCast,Complex.norm_natCast]
  norm_num

theorem jacScale_norm(n:ℕ):‖jacScale n‖=((2*n).factorial:ℝ)/(n.factorial:ℝ)^3:=by
  induction n with
  | zero=>norm_num [jacScale]
  | succ n H=>
    rw [jacScale,norm_mul,jacStep_norm,H,show 2*(n+1)=2*n+2 by omega,
      Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    have N:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
    have A:(n:ℝ)+1≠0:=by positivity
    field_simp [N,A] <;> ring

theorem driveProduct_norm(n:ℕ):driveProduct n=‖mQ n (-I/2)‖^2:=by
  unfold driveProduct mQ
  rw [norm_prod,←prod_pow]
  refine prod_congr rfl fun i _=>?_
  have H:=norm_complex_shift (-(rootOrder n i:ℝ)) (-1/2)
  push_cast at H
  rw [show (I:ℂ)*(-1/2)= -I/2 by ring] at H
  have E:(-I/2:ℂ)-rootC n i=(-(rootOrder n i:ℝ):ℂ)+(-I/2):=by
    unfold rootC
    push_cast
    ring
  rw [E,H,Real.sq_sqrt (by positivity)]
  ring

theorem mQ_minus_norm(n:ℕ):‖mQ n (-I/2)‖=(n.factorial:ℝ)^3/((2*n).factorial:ℝ):=by
  have H:=q_ordered_product n (-I/2)
  change q n (-I/2)=jacScale n*mQ n (-I/2) at H
  rw [q_minus] at H
  have E:=congrArg norm H
  rw [norm_one,norm_mul,jacScale_norm] at E
  have N:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have D:((2*n).factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (2*n)
  rw [eq_div_iff D]
  field_simp [N] at E
  rw [show (-I/2:ℂ)= -(I/2) by ring]
  linear_combination -E

theorem driveProduct_closed(n:ℕ):driveProduct n=
    (n.factorial:ℝ)^6/((2*n).factorial:ℝ)^2:=by
  rw [driveProduct_norm,mQ_minus_norm,div_pow]
  ring

def barePairNum(n:ℕ):ℝ:=∏i:Fin n,∏j∈univ.erase i,|rootOrder n i-rootOrder n j|
def barePairDen(n:ℕ):ℝ:=∏i:Fin n,∏j:Fin n,Real.sqrt (1+(rootOrder n i-rootOrder n j)^2)
def actualNormFactor(n:ℕ):ℝ:=driveProduct n^2*barePairDen n/barePairNum n

theorem barePairNum_ne(n:ℕ):barePairNum n≠0:=by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j H
  exact abs_ne_zero.mpr (sub_ne_zero.mpr (fun E=>(ne_of_mem_erase H) ((rootOrder n).injective E).symm))

theorem barePairDen_ne(n:ℕ):barePairDen n≠0:=by
  apply prod_ne_zero_iff.mpr
  intro i _
  exact prod_ne_zero_iff.mpr fun j _=>(Real.sqrt_pos.2 (by positivity)).ne'

theorem driveProduct_ne(n:ℕ):driveProduct n≠0:=prod_ne_zero_iff.mpr fun _ _=>by positivity

theorem normalized_gaudin_closed(n:ℕ):
    (gaudinMatrix (rootOrder n)).det*actualNormFactor n=
      (n.factorial:ℝ)^6/((2*n).factorial:ℝ):=by
  have E: (gaudinMatrix (rootOrder n)).det=((2*n).factorial:ℝ)*barePairNum n/(driveProduct n*barePairDen n):=by
    rw [show 2*n=n+n by omega]
    exact real_gaudin_product n
  rw [E]
  unfold actualNormFactor
  calc
    _=((2*n).factorial:ℝ)*driveProduct n:=by
      field_simp [barePairNum_ne n,barePairDen_ne n,driveProduct_ne n] <;> ring
    _=_:=by
      rw [driveProduct_closed]
      have N:((2*n).factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (2*n)
      field_simp [N] <;> ring
end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.normalized_gaudin_closed
