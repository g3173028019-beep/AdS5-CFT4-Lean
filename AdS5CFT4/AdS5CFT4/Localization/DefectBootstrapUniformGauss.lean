import AdS5CFT4.Localization.DefectBootstrapGauss
/-! A common endpoint bound for the actual Gauss function as the
long dimension approaches the unitarity threshold Δ=1. The parameter
and x→0 limits must not be silently exchanged. -/
noncomputable section
open Real Filter Polynomial Finset
open scoped Topology
namespace AdS5CFT4.Localization.DefectBootstrap

theorem hc_step{Δ:ℝ}(D:1<Δ)(n:ℕ):
    ((n:ℝ)+1)*(2*Δ+4+n)*hc Δ (n+1)=(Δ+1+n)*(Δ+2+n)*hc Δ n:=by
  have C:0<2*Δ+4:=by linarith
  have P:0<(ascPochhammer ℝ n).eval (2*Δ+4):=ascPochhammer_pos _ _ C
  have E:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have U:(n:ℝ)+1≠0:=by positivity
  have V:2*Δ+4+n≠0:=by positivity
  unfold hc ordinaryHypergeometricCoefficient
  rw [ascPochhammer_succ_eval,ascPochhammer_succ_eval,ascPochhammer_succ_eval,Nat.factorial_succ]
  push_cast
  field_simp [P.ne',E,U,V] <;>ring

def maj(k:ℕ):ℝ:=((k+2).choose 2:ℝ)
theorem maj_step(k:ℕ):((k:ℝ)+1)*maj (k+1)=((k:ℝ)+3)*maj k:=by
  have H:=Nat.choose_mul_succ_eq (k+2) 2
  have E:=congrArg (fun n:ℕ↦(n:ℝ)) H
  rw [show k+2+1-2=k+1 by omega,show k+2+1=k+1+2 by omega] at E
  push_cast at E
  unfold maj
  linear_combination -E

theorem coeff_maj{Δ:ℝ}(D:1<Δ)(U:Δ ≤ 2)(k:ℕ):hc Δ k ≤ maj k:=by
  induction k with
  |zero=>simp [coeff_zero,maj]
  |succ k ih=>
    have A:0<Δ+2+(k:ℝ):=by positivity
    have C:0<2*Δ+4+(k:ℝ):=by positivity
    have B:0<Δ+1+(k:ℝ):=by positivity
    have Q:0 ≤ hc Δ k:=(coeff_pos D k).le
    have E:=hc_step D k
    have H:((k:ℝ)+1)*hc Δ (k+1) ≤ ((k:ℝ)+3)*hc Δ k:=by
      apply (le_of_mul_le_mul_right ?_ C)
      calc
        _=(Δ+1+k)*(Δ+2+k)*hc Δ k:=by linear_combination E
        _ ≤ ((k:ℝ)+3)*(2*Δ+4+k)*hc Δ k:=by
          apply mul_le_mul_of_nonneg_right _ Q
          exact mul_le_mul (by linarith : Δ+1+k ≤ (k:ℝ)+3) (by linarith : Δ+2+k ≤ 2*Δ+4+k) A.le (by positivity)
        _=_:=by ring
    apply (le_of_mul_le_mul_left ?_ (by positivity:0<(k:ℝ)+1))
    calc
      _ ≤ _:=H
      _ ≤ ((k:ℝ)+3)*maj k:=mul_le_mul_of_nonneg_left ih (by positivity)
      _=_:=(maj_step k).symm

theorem H_half_uniform{Δ:ℝ}(D:1<Δ)(U:Δ ≤ 2):H Δ (1/2) ≤ 8:=by
  have M:HasSum (fun k:ℕ↦maj k*(1/2:ℝ)^k) (8:ℝ):=by
    have A:=hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=ℝ) 2 (r:=1/2) (by norm_num)
    norm_num [Real.norm_eq_abs,maj] at A ⊢
    exact A
  have B:=H_series D (x:=1/2) (by norm_num)
  rw [←B.tsum_eq,←M.tsum_eq]
  exact B.summable.tsum_le_tsum (fun k↦mul_le_mul_of_nonneg_right (coeff_maj D U k) (by positivity)) M.summable

theorem H_endpoint_uniform{Δ x:ℝ}(D:1<Δ)(U:Δ ≤ 2)(X:0 ≤ x)(Y:x ≤ 1/2):
    0 ≤ H Δ x-1 ∧ H Δ x-1 ≤ 14*x:=by
  have P:=H_half_bounds D X Y
  have A:=H_series D (x:=x) (by rw [abs_of_nonneg X];linarith)
  have B:=H_series D (x:=1/2) (by norm_num)
  have E:=A.summable.sum_add_tsum_nat_add 1
  have F:=B.summable.sum_add_tsum_nat_add 1
  rw [A.tsum_eq] at E
  rw [B.tsum_eq] at F
  simp only [sum_range_one,coeff_zero,pow_zero,mul_one] at E F
  have V(k:ℕ):hc Δ (k+1)*x^(k+1) ≤ (2*x)*(hc Δ (k+1)*(1/2:ℝ)^(k+1)):=by
    have K:x^k ≤ (1/2:ℝ)^k:=pow_le_pow_left₀ X Y k
    rw [pow_succ,pow_succ]
    have Z:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K (coeff_pos D (k+1)).le) X
    linarith only [Z]
  have S:=((summable_nat_add_iff 1).2 A.summable).tsum_le_tsum V
    (((summable_nat_add_iff 1).2 B.summable).mul_left (2*x))
  rw [tsum_mul_left] at S
  have W:=mul_le_mul_of_nonneg_left (H_half_uniform D U) (show 0 ≤ 2*x by positivity)
  constructor
  · linarith [P.1]
  · have J:(∑'i:ℕ,hc Δ (i+1)*(1/2:ℝ)^(i+1))=H Δ (1/2)-1:=by linarith only [F]
    rw [J] at S
    linarith only [S,E,W]

#print axioms coeff_maj
#print axioms H_endpoint_uniform
end AdS5CFT4.Localization.DefectBootstrap
