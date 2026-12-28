import AdS5CFT4.Perturbative.SL2GeneralBetheGrid
/-! # Exact cyclic single-trace projection of the actual general real Bethe branches.
Pair phases cancel by genuine reciprocal scattering. The product of
all actual physical momentum factors is exp(−2πi·Q/L), where
Q is the sum of the integer offsets k_i+1. Thus the cyclic sector
requires exactly L∣Q, reducing to even S for physical twist two. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.General
open Complex Real Finset
open AdS5CFT4.Perturbative.XXX.Counting

def totalMomentum {n:ℕ}(r:Fin n→ℝ):ℂ:=∏i,factor (1/2) (r i)
def gridCharge {n L:ℕ}(k:Fin n→Fin (L-1)):ℕ:=∑i,((k i).val+1)

theorem phase_sum {n:ℕ}(L:ℕ)(r:Fin n→ℝ):
    ∑i,phase L r (r i)=(L:ℝ)*(∑i,arctan (2*r i)):=by
  have H:(∑i:Fin n,∑j:Fin n,arctan (r i-r j))=
      -(∑i:Fin n,∑j:Fin n,arctan (r i-r j)):=by
    calc
      _=∑i:Fin n,∑j:Fin n,arctan (r j-r i):=sum_comm
      _=_:=by
        rw [←sum_neg_distrib]
        refine sum_congr rfl fun i _=>?_
        rw [←sum_neg_distrib]
        exact sum_congr rfl fun j _=>by rw [show r j-r i= -(r i-r j) by ring,Real.arctan_neg]
  have Z:(∑i:Fin n,∑j:Fin n,arctan (r i-r j))=0:=by linarith
  unfold phase
  simp only [sum_add_distrib,←mul_sum,Z,add_zero]

theorem grid_target_sum {n L:ℕ}(k:Fin n→Fin (L-1)):
    ∑i,target (gridOffset k) i=π*((gridCharge k:ℝ)-(L:ℝ)*n/2):=by
  have H:(∑i:Fin n,∑j:Fin n,orderSign i j)= -(∑i:Fin n,∑j:Fin n,orderSign i j):=by
    calc
      _=∑i:Fin n,∑j:Fin n,orderSign j i:=sum_comm
      _=_:=by
        rw [←sum_neg_distrib]
        refine sum_congr rfl fun i _=>?_
        rw [←sum_neg_distrib]
        exact sum_congr rfl fun j _=>sign_anti j i
  have Z:(∑i:Fin n,∑j:Fin n,orderSign i j)=0:=by linarith
  unfold target baseTarget gridOffset gridCharge
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Z,mul_zero,zero_add]
  push_cast
  ring

theorem momentum_exp {n:ℕ}(r:Fin n→ℝ):
    totalMomentum r=(-1:ℂ)^n*Complex.exp (-(2*(∑i,arctan (2*r i)):ℝ)*I):=by
  unfold totalMomentum
  simp_rw [factor_phase (by norm_num:(0:ℝ)<1/2)]
  have E:(∏i:Fin n,-Complex.exp (-(theta (1/2) (r i):ℂ)*I))=
      ∏i:Fin n,(-1:ℂ)*Complex.exp (-(theta (1/2) (r i):ℂ)*I):=by
    exact prod_congr rfl fun i _=>(neg_one_mul _).symm
  rw [E,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←Complex.exp_sum]
  congr 2
  simp only [theta,show ∀x:ℝ,x/(1/2)=2*x by intro x;ring]
  push_cast
  simp only [←sum_mul,←mul_sum,sum_neg_distrib]

theorem actual_grid_momentum {n L:ℕ}(HL:2≤L)(k:Fin n→Fin (L-1))(r:Fin n→ℝ)
    (H:∀i,phase L r (r i)=target (gridOffset k) i):
    totalMomentum r=Complex.exp (-(2*π*I*(gridCharge k:ℂ)/(L:ℂ))):=by
  have S:(L:ℝ)*(∑i,arctan (2*r i))=π*((gridCharge k:ℝ)-(L:ℝ)*n/2):=by
    rw [←phase_sum]
    simp_rw [H]
    rw [grid_target_sum]
  have L0:(L:ℝ)≠0:=by exact_mod_cast (show L≠0 by omega)
  have B:(∑i,arctan (2*r i))=π*((gridCharge k:ℝ)/(L:ℝ)-n/2):=by
    apply mul_left_cancel₀ L0
    rw [S]
    field_simp [L0] <;> ring
  have E:-(2*(∑i,arctan (2*r i)):ℝ)*I=
      -(2*π*I*(gridCharge k:ℂ)/(L:ℂ))+(n:ℂ)*(π*I):=by
    rw [B]
    push_cast
    ring
  rw [momentum_exp,E,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  have T:((-1:ℂ)^n)^2=1:=by rw [←pow_mul,mul_comm n 2,pow_mul];norm_num
  linear_combination Complex.exp (-(2*π*I*(gridCharge k:ℂ)/(L:ℂ)))*T

theorem actual_cyclic_iff {n L:ℕ}(HL:2≤L)(k:Fin n→Fin (L-1))(r:Fin n→ℝ)
    (H:∀i,phase L r (r i)=target (gridOffset k) i):
    totalMomentum r=1↔L∣gridCharge k:=by
  rw [actual_grid_momentum HL k r H,Complex.exp_neg,inv_eq_one]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (show L≠0 by omega)

theorem physical_twist_two_projection {n:ℕ}(k:Fin n→Fin 1)(r:Fin n→ℝ)
    (H:∀i,phase 2 r (r i)=target (gridOffset (L:=2) k) i):
    totalMomentum r=1↔2∣n:=by
  rw [actual_cyclic_iff (by norm_num:2≤2) k r H]
  have E:gridCharge (L:=2) k=n:=by
    unfold gridCharge
    have H0:∀i,k i=0:=fun i=>Subsingleton.elim _ _
    simp [H0]
  rw [E]
end AdS5CFT4.Perturbative.SL2.General
#print axioms AdS5CFT4.Perturbative.SL2.General.actual_cyclic_iff
#print axioms AdS5CFT4.Perturbative.SL2.General.physical_twist_two_projection
