import AdS5CFT4.Localization.WilsonTripleMoments
/-! Direct and exchange kernels in actual Gaussian one-body orbital
matrix elements. Both selected diagonal and off-diagonal tests are
integrable before cancellation. -/
noncomputable section
open Real MeasureTheory Finset
namespace AdS5CFT4.Localization.WilsonTriple
open JointHermite JointHermite3 HermiteKernel

def A(N:ℕ)(t:ℝ):ℝ:=∫x:ℝ,e t x*kernel N x x ∂stdGaussian
def B(N:ℕ)(t u:ℝ):ℝ:=∫p:ℝ×ℝ,b t u p*exchangeKernel N p ∂plane
def entry{N:ℕ}(t:ℝ)(i j:Fin N):ℝ:=∫x,slot t i j x ∂stdGaussian
lemma diag_expand_exp(N:ℕ)(t x:ℝ):e t x*kernel N x x=∑i:Fin N,slot t i i x:=by
  rw [kernel_gram,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold slot
  ring
theorem A_int(N:ℕ)(t:ℝ):Integrable (fun x:ℝ↦e t x*kernel N x x) stdGaussian:=by
  simp_rw [diag_expand_exp]
  exact integrable_finsetSum _ (fun i _↦slot_int t i i)
theorem A_entry(N:ℕ)(t:ℝ):A N t=∑i:Fin N,entry t i i:=by
  unfold A entry
  simp_rw [diag_expand_exp]
  exact integral_finsetSum _ (fun i _↦slot_int t i i)
theorem B_int(N:ℕ)(t u:ℝ):Integrable (fun p:ℝ×ℝ↦b t u p*exchangeKernel N p) plane:=
  exchange_integrable N _ (b_admissible N t u)
theorem B_entry(N:ℕ)(t u:ℝ):
    B N t u=∑i:Fin N,∑j:Fin N,entry t i j*entry u j i:=by
  have E(p:ℝ×ℝ):b t u p*exchangeKernel N p=
    ∑i:Fin N,∑j:Fin N,slot t i j p.1*slot u j i p.2:=by
    unfold b exchangeKernel
    rw [kernel_gram,pow_two,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold slot
    ring
  unfold B entry
  simp_rw [E]
  rw [integral_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦
    (slot_int t i j).mul_prod (slot_int u j i)))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _↦(slot_int t i j).mul_prod (slot_int u j i))]
  apply sum_congr rfl
  intro j _
  exact integral_prod_mul (slot t i j) (slot u j i)
theorem direct_pair(N:ℕ)(t u:ℝ):
    (∫p:ℝ×ℝ,b t u p*directKernel N p ∂plane)=A N t*A N u:=by
  unfold A
  rw [←integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold b directKernel
  ring
theorem pair_AB(n:ℕ)(t u:ℝ):twoRead n t u=A (n+2) t*A (n+2) u-B (n+2) t u:=by
  rw [actual_pair_read]
  have E(p:ℝ×ℝ):b t u p*pairKernel (n+2) p.1 p.2=
      b t u p*directKernel (n+2) p-b t u p*exchangeKernel (n+2) p:=by
    unfold pairKernel directKernel exchangeKernel
    ring
  simp_rw [E]
  rw [integral_sub (direct_integrable _ _ (b_admissible _ _ _)) (B_int _ _ _),direct_pair,B]
theorem A_zero(N:ℕ):A N 0=N:=by simp [A,e,diag_mass]
theorem B_zero(N:ℕ)(t:ℝ):B N t 0=A N t:=by
  unfold B
  rw [integral_prod _ (B_int N t 0)]
  simp only [b,e,zero_mul,exp_zero,mul_one]
  simp_rw [projection_x]
  rfl
theorem observed_unused(n:ℕ)(t:ℝ):twoRead n t 0=(n+1:ℝ)*mean (n+2) t:=by
  unfold twoRead observed mean avg rawTrace
  simp only [b,e,zero_mul,exp_zero,mul_one,sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [←mul_sum]
  rw [integral_const_mul]
  push_cast
  ring
theorem actual_mean(n:ℕ)(t:ℝ):mean (n+2) t=A (n+2) t:=by
  have H:=pair_AB n t 0
  rw [observed_unused,A_zero,B_zero] at H
  have P:(n+1:ℝ)≠0:=by positivity
  apply mul_left_cancel₀ P
  push_cast at H
  linarith only [H]
theorem actual_second(n:ℕ)(t u:ℝ):
    mixed2 (n+2) t u=A (n+2) (t+u)+A (n+2) t*A (n+2) u-B (n+2) t u:=by
  rw [mixed2_read,actual_mean,pair_AB]
  ring
#print axioms B_entry
#print axioms actual_mean
#print axioms actual_second
end AdS5CFT4.Localization.WilsonTriple
