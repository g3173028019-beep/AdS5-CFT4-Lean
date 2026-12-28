import AdS5CFT4.Perturbative.XXXABAPolynomial

/-! Actual constant/first spectral jets of the Baxter polynomial
equation. At regular roots (avoiding 0 and −1) and L≥2, the
dimensionless rational total momentum factor and logarithmic
transfer derivative are derived from the true original transfer
rather than assumed additive magnon energy. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.ABA
open Matrix Finset Polynomial

def rootLog(s:Finset ℂ)(δ:ℂ):ℂ:=∑v∈s,(δ-v)⁻¹
def invCharge(s:Finset ℂ):ℂ:=∑ v∈s,1/(v*(v+1))
def momentumFactor(s:Finset ℂ):ℂ:=baxterQ s (-1)/baxterQ s 0

theorem actual_Q0_ne(s:Finset ℂ)(H:∀v∈s,v≠0):baxterQ s 0≠0:=by
  unfold baxterQ
  exact Finset.prod_ne_zero_iff.mpr (fun v V=>sub_ne_zero.mpr (Ne.symm (H v V)))

theorem qPoly_derivative_zero(s:Finset ℂ)(δ:ℂ)(H:∀v∈s,δ≠v):
    (qPoly s δ).derivative.eval 0=baxterQ s δ*rootLog s δ:=by
  unfold qPoly rootLog
  rw [Polynomial.derivative_prod_finset,Polynomial.eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v V
  simp only [Polynomial.derivative_add,Polynomial.derivative_X,Polynomial.derivative_C,add_zero,
    mul_one,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,zero_add]
  have E:baxterQ s δ=(δ-v)*∏w∈s.erase v,(δ-w):=by
    unfold baxterQ
    exact (Finset.mul_prod_erase s (fun w=>δ-w) V).symm
  rw [E]
  field_simp [sub_ne_zero.mpr (H v V)]

theorem actual_log_difference(s:Finset ℂ)(H0:∀v∈s,v≠0)(H1:∀v∈s,v≠ -1):
    rootLog s (-1)-rootLog s 0=invCharge s:=by
  unfold rootLog invCharge
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v V
  have E:v+1≠0:=by intro N;apply H1 v V;linear_combination N
  field_simp [H0 v V,E,sub_ne_zero.mpr (Ne.symm (H1 v V))]
  <;>ring

theorem actual_momentum(n:ℕ)(N:0<n)(s:Finset ℂ)(H:BetheEq n s)(H0:∀v∈s,v≠0):
    transfer 0 n*ᵥbetheVec n s=momentumFactor s • betheVec n s:=by
  have E:=true_Baxter_all_spectral n s H 0
  have F:=actual_Q0_ne s H0
  funext x
  have W:=congrFun E x
  simp only [Pi.smul_apply,smul_eq_mul,zero_add,one_pow,zero_pow N.ne',zero_mul,add_zero,
    zero_sub] at W
  unfold momentumFactor
  change _=baxterQ s (-1)/baxterQ s 0 * betheVec n s x
  field_simp [F]
  linear_combination W

theorem actual_first_jet_eq(n:ℕ)(N:2≤n)(s:Finset ℂ)(H:BetheEq n s)(x:Row n):
    ((qPoly s 0).derivative.eval 0)*(transfer 0 n*ᵥbetheVec n s) x+
      baxterQ s 0*(transferDerivative ℂ n*ᵥbetheVec n s) x=
      ((n:ℂ)*baxterQ s (-1)+(qPoly s (-1)).derivative.eval 0)*betheVec n s x:=by
  have E:=congrArg (fun P:Polynomial ℂ=>P.derivative.eval 0) (actual_poly_TQ n s H x)
  have N0:n≠0:=by omega
  have N1:n-1≠0:=by omega
  simp [Polynomial.derivative_mul,Polynomial.derivative_add,Polynomial.derivative_pow,
    eval_qPoly,eval_tVec,derivative_tVec_zero,zero_pow N0,zero_pow N1] at E
  exact E

theorem actual_log_jet(n:ℕ)(N:2≤n)(s:Finset ℂ)(H:BetheEq n s)
    (H0:∀v∈s,v≠0)(H1:∀v∈s,v≠ -1):
    transferDerivative ℂ n*ᵥbetheVec n s=
      (momentumFactor s*((n:ℂ)+invCharge s)) • betheVec n s:=by
  funext x
  have F:=actual_Q0_ne s H0
  have E:=actual_first_jet_eq n N s H x
  rw [qPoly_derivative_zero s 0 (fun v V=>(H0 v V).symm),
    qPoly_derivative_zero s (-1) (fun v V=>(H1 v V).symm),
    actual_momentum n (by omega) s H H0] at E
  simp only [Pi.smul_apply,smul_eq_mul,momentumFactor] at E ⊢
  rw [←actual_log_difference s H0 H1]
  field_simp [F] at E ⊢
  linear_combination E

theorem actual_charge_difference(n:ℕ)(N:2≤n)(s:Finset ℂ)(H:BetheEq n s)
    (H0:∀v∈s,v≠0)(H1:∀v∈s,v≠ -1):
    (n:ℂ) • (transfer 0 n*ᵥbetheVec n s)-transferDerivative ℂ n*ᵥbetheVec n s=
      (-momentumFactor s*invCharge s) • betheVec n s:=by
  rw [actual_momentum n (by omega) s H H0,actual_log_jet n N s H H0 H1,smul_smul,←sub_smul]
  congr 1;ring

-- Real physical rapidity v=−1/2+i p in the dimensionless convention.
theorem physical_root_readout(p:ℝ):
    -1/(((-1/2:ℂ)+Complex.I*p)*(((-1/2:ℂ)+Complex.I*p)+1))=
       (1/(p^2+1/4):ℝ):=by
  have K:(((-1/2:ℂ)+Complex.I*p)*(((-1/2:ℂ)+Complex.I*p)+1))= -((p^2+1/4:ℝ):ℂ):=by
    push_cast;ring_nf;simp [Complex.I_sq];ring
  rw [K,neg_div_neg_eq,←Complex.ofReal_one,←Complex.ofReal_div]

#print axioms actual_momentum
#print axioms actual_log_jet
#print axioms actual_charge_difference
#print axioms physical_root_readout
end AdS5CFT4.Perturbative.XXX.ABA
