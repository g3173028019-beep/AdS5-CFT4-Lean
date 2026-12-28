import AdS5CFT4.Localization.MassWeakSeries
/-! The true weak kernel is the sum of its absolutely convergent
double expansion, not a formal exchange of weak expansion and
Matsubara sum. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.MassWeakSeries
open MassKernel MassLaplacianKernel

def maj(R:ℝ)(j k:ℕ):ℝ:=(A k*R^2*(R^2)^k)*(1/(p j)^3)
theorem maj_nonneg(R:ℝ)(j k:ℕ):0 ≤ maj R j k:=by
  unfold maj;have :=A_nonneg k;have :=p_pos j;positivity
theorem maj_summable{R:ℝ}(R0:0 ≤ R)(R1:R<1):
    Summable (fun a:ℕ×ℕ↦maj R a.1 a.2):=by
  apply (summable_prod_of_nonneg (fun a↦maj_nonneg R a.1 a.2)).2
  constructor
  · intro j
    change Summable (fun k:ℕ↦maj R j k)
    unfold maj
    exact (k_majorant R0 R1).mul_right (1/(p j)^3)
  · unfold maj
    simp_rw [tsum_mul_right]
    exact (sum_moment (by decide:1<3)).mul_left (∑'k,A k*R^2*(R^2)^k)
theorem double_absolute{x:ℝ}(X:|x|<1):
    Summable (fun a:ℕ×ℕ↦|coeff a.1 a.2 x|):=by
  apply (maj_summable (abs_nonneg x) X).of_nonneg_of_le (fun _↦abs_nonneg _)
  intro a;exact abs_bound a.1 a.2 le_rfl

def seriesTerm(k:ℕ)(x:ℝ):ℝ:=(-1)^k*A k*x^(2*(k+1))*MassKernel.moment (2*k+3)
theorem row_sum(k:ℕ)(x:ℝ):
    (∑'j,coeff j k x)=seriesTerm k x:=by
  unfold coeff seriesTerm MassKernel.moment
  simp_rw [div_eq_mul_inv]
  rw [tsum_mul_left];simp only [one_mul]
theorem actual_series{x:ℝ}(X:|x|<1):
    HasSum (fun k↦seriesTerm k x) (J x):=by
  have E:Summable (fun a:ℕ×ℕ↦coeff a.1 a.2 x):=
    .of_norm (by simpa only [Real.norm_eq_abs] using double_absolute X)
  have E2:Summable (fun a:ℕ×ℕ↦coeff a.2 a.1 x):=E.prod_symm
  have S:Summable (fun k↦∑'j,coeff j k x):=E2.prod
  have F:∀j,∑'k,coeff j k x=term j x:=fun j↦
    (term_series j (X.trans_le (p_ge_one j))).tsum_eq
  have H:∑'a:ℕ×ℕ,coeff a.1 a.2 x=J x:=by
    rw [E.tsum_prod];simp_rw [F];exact (as_sum x).tsum_eq
  have G:∑'k,seriesTerm k x=J x:=by
    calc 
      _=∑'k,∑'j,coeff j k x:=by simp_rw [row_sum]
      _=∑'a:ℕ×ℕ,coeff a.2 a.1 x:=E2.tsum_prod.symm
      _=∑'a:ℕ×ℕ,coeff a.1 a.2 x:=by simpa only [Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap] using (Equiv.prodComm ℕ ℕ).tsum_eq (fun a:ℕ×ℕ↦coeff a.1 a.2 x)
      _=_:=H
  have U:Summable (fun k↦seriesTerm k x):=by simpa only [row_sum] using S
  exact G ▸ U.hasSum
theorem moment_nonneg(s:ℕ):0 ≤ MassKernel.moment s:=
  tsum_nonneg (fun j↦by have :=p_pos j;positivity)
theorem moment_le(k:ℕ):MassKernel.moment (2*k+3)≤MassKernel.moment 3:=by
  unfold MassKernel.moment
  apply Summable.tsum_le_tsum _ (sum_moment (by omega)) (sum_moment (by decide))
  intro j
  exact div_le_div_of_nonneg_left (by norm_num) (by have :=p_pos j;positivity) (pow_le_pow_right₀ (p_ge_one j) (by omega))
theorem series_abs_bound(k:ℕ){x R:ℝ}(B:|x|≤R):
    |seriesTerm k x|≤(A k*R^2*(R^2)^k)*MassKernel.moment 3:=by
  unfold seriesTerm
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (A_nonneg k),abs_of_nonneg (moment_nonneg _)]
  have R0:0 ≤ R:=(abs_nonneg x).trans B
  calc
    _≤A k*R^(2*(k+1))*MassKernel.moment 3:=mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) B _) (A_nonneg _)) (moment_le _)
      (moment_nonneg _) (mul_nonneg (A_nonneg _) (pow_nonneg R0 _))
    _=_:=by rw [pow_mul,pow_succ];ring
#print axioms actual_series
#print axioms series_abs_bound
end AdS5CFT4.Localization.MassWeakSeries
