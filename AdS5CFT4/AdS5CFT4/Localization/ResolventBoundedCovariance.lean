import AdS5CFT4.Localization.ResolventBoundedMeasure
/-! True finite-rank connected covariance of arbitrary bounded real
linear statistics, controlled by the original Hermite projection.
This controls the resolvent fluctuations without polynomial degrees
or a fictitious eigenvalue compact support. -/
open Real MeasureTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.Resolvent.Bounded
open JointHermite HermiteKernel

def joint(n:ℕ)(f g:ℝ→ℝ):ℝ:=
  (∫x:cartan (n+2),traceTest (n+2) f x*traceTest (n+2) g x ∂weylMeasure (n+2))/partition (n+2)
def cov(n:ℕ)(f g:ℝ→ℝ):ℝ:=joint n f g-mean n f*mean n g

theorem product_bound(f g:ℝ→ℝ){C D:ℝ}(C0:0≤C)(D0:0≤D)(F:bounded f C)(G:bounded g D):
    bounded (fun x↦f x*g x) (C*D):=by
  intro x
  rw [abs_mul]
  exact mul_le_mul (F _) (G _) (abs_nonneg _) C0

theorem trace_prod_split(N:ℕ)(f g:ℝ→ℝ)(x:cartan (N+2)):
    traceTest (N+2) f x*traceTest (N+2) g x=
      traceTest (N+2) (fun y↦f y*g y) x+
      ∑j:Fin (N+2),∑l:Fin (N+1),f (x j)*g (x (j.succAbove l)):=by
  unfold traceTest
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [Fin.sum_univ_succAbove _ j]

theorem actual_cov(n:ℕ)(f g:ℝ→ℝ)(F:Measurable f)(G:Measurable g){C D:ℝ}
    (C0:0≤C)(D0:0≤D)(A:bounded f C)(B:bounded g D):
    cov n f g=diagMean (n+2) (fun y↦f y*g y)-
      ∫p:ℝ×ℝ,f p.1*g p.2*exchangeKernel (n+2) p ∂plane:=by
  let N:=n+2
  let M:ℝ×ℝ→ℝ:=fun p↦f p.1*g p.2
  have K:jointAdmissible N M:=joint_bounded _ _ ((F.comp measurable_fst).mul (G.comp measurable_snd))
    (mul_nonneg C0 D0) (fun p↦by dsimp only [M];rw [abs_mul];exact mul_le_mul (A _) (B _) (abs_nonneg _) C0)
  have J:joint n f g=mean n (fun y↦f y*g y)+observed n M:=by
    unfold joint mean observed
    simp_rw [trace_prod_split]
    change (∫x:cartan N,traceTest N (fun y↦f y*g y) x+∑j:Fin N,∑l:Fin (n+1),M (x j,x (j.succAbove l)) ∂weylMeasure N)/partition N=_
    have K1:Integrable (fun x:cartan N↦traceTest N (fun y↦f y*g y) x) (weylMeasure N):=
      trace_int n _ (F.mul G) (mul_nonneg C0 D0) (product_bound f g C0 D0 A B)
    have K2:Integrable (fun x:cartan N↦∑j:Fin N,∑l:Fin (n+1),M (x j,x (j.succAbove l))) (weylMeasure N):=
      integrable_finsetSum _ (fun j _↦integrable_finsetSum _ (fun l _↦marked_integrable n M K j l))
    rw [integral_add K1 K2,add_div]
  have Q:observed n M=diagMean N f*diagMean N g-(∫p:ℝ×ℝ,M p*exchangeKernel N p ∂plane):=by
    rw [actual_joint_observed n M K]
    have E(p:ℝ×ℝ):M p*pairKernel N p.1 p.2=M p*directKernel N p-M p*exchangeKernel N p:=by
      unfold pairKernel directKernel exchangeKernel;ring
    change (∫p:ℝ×ℝ,M p*pairKernel N p.1 p.2 ∂plane)=_
    simp_rw [E]
    rw [integral_sub (direct_integrable N M K) (exchange_integrable N M K)]
    congr 1
    rw [diagMean,diagMean,←integral_prod_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p↦by unfold M directKernel;ring)
  unfold cov
  have L:mean n (fun y↦f y*g y)=diagMean N (fun y↦f y*g y):=actual_one n _ (F.mul G) (mul_nonneg C0 D0) (product_bound f g C0 D0 A B)
  rw [J,Q,L,
    actual_one n f F C0 A,actual_one n g G D0 B]
  unfold M N
  ring

theorem exchange_mass(N:ℕ):(∫p:ℝ×ℝ,exchangeKernel N p ∂plane)=N:=by
  have I:Integrable (exchangeKernel N) plane:=by simpa using exchange_integrable N _ (unit_admissible N)
  rw [integral_prod _ I]
  have E(x:ℝ):(∫y:ℝ,exchangeKernel N (x,y) ∂stdGaussian)=kernel N x x:=by
    simpa using projection_x N x 1
  simp_rw [E,diag_mass]

theorem diag_abs_bound(N:ℕ)(f:ℝ→ℝ)(F:Measurable f){C:ℝ}(C0:0≤C)(A:bounded f C):
    |diagMean N f|≤C*(N:ℝ):=by
  unfold diagMean
  apply abs_integral_le_integral_abs.trans
  have I:Integrable (fun x:ℝ↦kernel N x x) stdGaussian:=by simpa using diag_power_integrable N 0 0
  have E(x:ℝ):‖f x*kernel N x x‖≤C*kernel N x x:=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (diag_nonnegative N x)]
    exact mul_le_mul_of_nonneg_right (A x) (diag_nonnegative N x)
  have B:=integral_mono (diag_int N f F C0 A).norm (I.const_mul C) E
  rw [integral_const_mul,diag_mass] at B
  simpa [Real.norm_eq_abs] using B

theorem exchange_abs_bound(n:ℕ)(f g:ℝ→ℝ)(F:Measurable f)(G:Measurable g){C D:ℝ}
    (C0:0≤C)(D0:0≤D)(A:bounded f C)(B:bounded g D):
    |∫p:ℝ×ℝ,f p.1*g p.2*exchangeKernel (n+2) p ∂plane|≤C*D*(n+2:ℝ):=by
  let N:=n+2
  let M:ℝ×ℝ→ℝ:=fun p↦f p.1*g p.2
  have K:jointAdmissible N M:=joint_bounded _ _ ((F.comp measurable_fst).mul (G.comp measurable_snd))
    (mul_nonneg C0 D0) (fun p↦by dsimp only [M];rw [abs_mul];exact mul_le_mul (A _) (B _) (abs_nonneg _) C0)
  have I:Integrable (exchangeKernel N) plane:=by simpa using exchange_integrable N _ (unit_admissible N)
  apply abs_integral_le_integral_abs.trans
  have E(p:ℝ×ℝ):‖M p*exchangeKernel N p‖≤C*D*exchangeKernel N p:=by
    dsimp only [M]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤exchangeKernel N p from sq_nonneg _),abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (A _) (B _) (abs_nonneg _) C0) (sq_nonneg _)
  have A0:=integral_mono (exchange_integrable N M K).norm (I.const_mul (C*D)) E
  rw [integral_const_mul,exchange_mass] at A0
  simpa [Real.norm_eq_abs,M,N] using A0

theorem cov_abs_bound(n:ℕ)(f g:ℝ→ℝ)(F:Measurable f)(G:Measurable g){C D:ℝ}
    (C0:0≤C)(D0:0≤D)(A:bounded f C)(B:bounded g D):
    |cov n f g|≤2*C*D*(n+2:ℝ):=by
  rw [actual_cov n f g F G C0 D0 A B]
  apply (abs_sub _ _).trans
  have P:=diag_abs_bound (n+2) (fun y↦f y*g y) (F.mul G) (mul_nonneg C0 D0) (product_bound f g C0 D0 A B)
  have Q:=exchange_abs_bound n f g F G C0 D0 A B
  push_cast at P
  linarith

#print axioms actual_cov
#print axioms cov_abs_bound
end AdS5CFT4.Localization.Resolvent.Bounded
