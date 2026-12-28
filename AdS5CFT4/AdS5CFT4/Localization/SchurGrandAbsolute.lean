import AdS5CFT4.Localization.SchurGrandChebyshev
/-! True absolute double summability of the Chebyshev expansion
of the Schur grand theta function. Use u=q^(1/4), 0<u<1, so
the mode Gaussian is u^(l²), without fractional real powers.
This is the actual entire Taylor expansion on |κ|≤1. -/
noncomputable section
open Polynomial Finset Filter Real
open scoped Topology
namespace AdS5CFT4.Localization.SchurGrand

def modePoly:ℕ→ℝ[X]
  | 0=>1
  | l+1=>P (l+1)

theorem P_excess(l j:ℕ)(H:l<j):(P l).coeff j=0:=by
  cases l with
  | zero=>simp [P,coeff_C,show j≠0 by omega]
  | succ l=>cases l with
    | zero=>simp [P,coeff_X,show j≠1 by omega]
    | succ l=>simp only [P,coeff_sub,U_bound (l+2) j H,U_bound l j (by omega),sub_zero]

theorem P_odd(k N:ℕ):(P (N+2*k+1)).coeff N=0:=by
  by_cases E:N+2*k=0
  · have N0:N=0:=by omega
    have K:k=0:=by omega
    subst N;subst k;norm_num [P]
  · obtain ⟨n,H⟩:=Nat.exists_eq_succ_of_ne_zero E
    rw [H,show n+1+1=n+2 by omega,P,coeff_sub,show n+2=N+2*k+1 by omega,U_odd]
    by_cases Z:k=0
    · subst k
      exact sub_eq_zero.mpr (U_bound n N (by omega)).symm
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero Z
      have A:n=N+2*j+1:=by omega
      rw [A,U_odd,sub_zero]

lemma mode_excess(l j:ℕ)(L:l<j):(modePoly l).coeff j=0:=by
  cases l with
  | zero=>simp [modePoly,coeff_one,show j≠0 by omega]
  | succ l=>exact P_excess _ _ L

theorem U_coeff_bound(l j:ℕ):|(U l).coeff j|≤(2:ℝ)^l:=by
  induction l using Nat.twoStepInduction generalizing j with
  | zero=>by_cases E:j=0 <;>simp [coeff_one,E,abs_of_nonneg] 
  | one=>by_cases E:j=1 <;>simp [coeff_X,E]
  | more l HL HR=>
    rw [U_step,coeff_sub]
    cases j with
    | zero=>
      rw [coeff_X_mul_zero,zero_sub,abs_neg]
      exact (HL 0).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    | succ j=>
      rw [coeff_X_mul]
      calc _≤|(U (l+1)).coeff j|+|(U l).coeff (j+1)|:=abs_sub _ _
           _≤2^(l+1)+2^l:=add_le_add (HR j) (HL (j+1))
           _≤_:=by norm_num [pow_add];nlinarith [pow_nonneg (by norm_num:0≤(2:ℝ)) l]

theorem mode_coeff_bound(l j:ℕ):|(modePoly l).coeff j|≤(2:ℝ)^(l+1):=by
  cases l with
  | zero=>by_cases E:j=0 <;> simp [modePoly,coeff_one,E]
  | succ l=>cases l with
    | zero=>by_cases E:j=1 <;> simp [modePoly,P,coeff_X,E]
    | succ l=>
      simp only [modePoly,P,coeff_sub]
      calc _≤|(U (l+2)).coeff j|+|(U l).coeff j|:=abs_sub _ _
           _≤2^(l+2)+2^l:=add_le_add (U_coeff_bound _ _) (U_coeff_bound _ _)
           _≤_:=by norm_num [pow_add];nlinarith [pow_nonneg (by norm_num:0≤(2:ℝ)) l]

def term(u κ:ℝ)(z:ℕ×ℕ):ℝ:=u^(z.1^2)*(modePoly z.1).coeff z.2*κ^z.2

theorem row_summable(u κ:ℝ)(l:ℕ):Summable (fun j:ℕ=>|term u κ (l,j)|):=by
  apply summable_of_ne_finset_zero (s:=range (l+1))
  intro j J
  have L:l<j:=by simp at J;omega
  simp [term,mode_excess _ _ L]

theorem row_bound{u κ:ℝ}(U:0<u)(K:|κ|≤1)(l:ℕ):
    (∑'j:ℕ,|term u κ (l,j)|)≤(l+1:ℝ)*2^(l+1)*u^(l^2):=by
  rw [tsum_eq_sum (s:=range (l+1)) (fun j J=>by
    have L:l<j:=by simp at J;omega
    simp [term,mode_excess _ _ L])]
  calc _≤∑j∈range (l+1),2^(l+1)*u^(l^2):=by
        apply sum_le_sum;intro j _
        simp only [term,abs_mul,abs_pow,abs_of_pos U,Prod.fst,Prod.snd]
        rw [mul_comm (u^(l^2)),mul_right_comm]
        calc _≤(2^(l+1)*1)*u^(l^2):=by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg U.le _)
              exact mul_le_mul (mode_coeff_bound l j) (pow_le_one₀ (abs_nonneg _) K) (pow_nonneg (abs_nonneg _) _) (by positivity)
             _=_:=by ring
       _=_:=by simp;ring

lemma linear_le_pow(l:ℕ):l+1≤2^l:=by
  induction l with
  | zero=>decide
  | succ l IH=>rw [pow_succ];omega

theorem gaussian_row_summable{u:ℝ}(U:0<u)(U1:u<1):
    Summable (fun l:ℕ=>(l+1:ℝ)*2^(l+1)*u^(l^2)):=by
  apply (summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_left 2 |>.of_norm_bounded_eventually_nat
  have L:=tendsto_pow_atTop_nhds_zero_of_lt_one U.le U1
  filter_upwards [L.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/8))] with l H
  have B:(l+1:ℝ)≤2^l:=by exact_mod_cast linear_le_pow l
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc _≤(2:ℝ)^l*2^(l+1)*u^(l^2):=by gcongr
       _=2*(4*u^l)^l:=by rw [pow_succ,pow_two,mul_pow,←pow_mul,show (4:ℝ)=2^2 by norm_num,←pow_mul];ring_nf
       _≤_:=by apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : 4*u^l≤1/2) l) (by norm_num)

theorem absolute_table{u κ:ℝ}(U:0<u)(U1:u<1)(K:|κ|≤1):
    Summable (fun z:ℕ×ℕ=>|term u κ z|):=by
  apply (summable_prod_of_nonneg (fun z=>abs_nonneg (term u κ z))).2
  exact ⟨row_summable u κ,Summable.of_nonneg_of_le (fun l=>tsum_nonneg (fun _=>abs_nonneg _))
      (row_bound U K) (gaussian_row_summable U U1)⟩

def thetaGrand(u κ:ℝ):ℝ:=∑'l:ℕ,u^(l^2)*(modePoly l).eval κ
def thetaCoeff(u:ℝ)(j:ℕ):ℝ:=∑'l:ℕ,u^(l^2)*(modePoly l).coeff j

theorem actual_theta_series{u κ:ℝ}(U:0<u)(U1:u<1)(K:|κ|≤1):
    thetaGrand u κ=∑'j:ℕ,thetaCoeff u j*κ^j:=by
  have S:Summable (term u κ):=Summable.of_norm (by simpa [Real.norm_eq_abs] using absolute_table U U1 K)
  have R(l:ℕ):(∑'j:ℕ,term u κ (l,j))=u^(l^2)*(modePoly l).eval κ:=by
    unfold term
    simp only
    simp_rw [mul_assoc]
    rw [tsum_mul_left]
    have E:(∑'j:ℕ,(modePoly l).coeff j*κ^j)= (modePoly l).eval κ:=by
      rw [tsum_eq_sum (s:=(modePoly l).support) (fun j J=>by rw [notMem_support_iff.mp J,zero_mul]),eval_eq_sum]
      rfl
    rw [E]
  unfold thetaGrand
  simp_rw [←R]
  rw [←S.tsum_prod]
  let E:ℕ×ℕ≃ℕ×ℕ:=Equiv.prodComm ℕ ℕ
  rw [←E.tsum_eq (term u κ)]
  change (∑'z:ℕ×ℕ,(term u κ ∘ E) z)=_
  rw [(S.comp_injective E.injective).tsum_prod]
  simp only [Function.comp_apply,E,Equiv.prodComm_apply,Prod.swap,Prod.fst,Prod.snd,term,tsum_mul_right,thetaCoeff]

#print axioms absolute_table
#print axioms actual_theta_series
end AdS5CFT4.Localization.SchurGrand
