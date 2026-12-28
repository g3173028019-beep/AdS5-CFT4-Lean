import AdS5CFT4.Localization.DGWRankHeat
import AdS5CFT4.Localization.DGWRankExamples
/-! # Literal rank-kernel relations under the signed Laplace transform
The actual post-differentiation boundary primitive is
e^(−ut)[t f'(t)−f(t)+u t f(t)], f=t B_N. Its UV endpoint vanishes
algebraically and the exponential controls its IR endpoint. The
result is a true integration by parts for the first two nontrivial
rank transitions in the original kernels.
-/
open Real Polynomial MeasureTheory Set Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWRankRadialIBP
open DGWRankPolynomial DGWRankJet DGWRankHeat DGWRankLattice DGWRankExamples
def f(n:ℕ):ℝ→ℝ:=rat (X*Q n) (2*n+1)
def d(n:ℕ):ℝ→ℝ:=rat (jet (X*Q n) (2*n+1)) (2*n+2)
def dd(n:ℕ):ℝ→ℝ:=rat (jet (jet (X*Q n) (2*n+1)) (2*n+2)) (2*n+3)
theorem f_eq(n:ℕ)(t:ℝ):f n t=t*B n t:=by
  unfold f rat B;simp [div_eq_mul_inv];ring
theorem f_D(n:ℕ){t:ℝ}(T:0≤t):HasDerivAt (f n) (d n t) t:=
  rat_D _ _ (by positivity : 1+t≠0)
theorem d_D(n:ℕ){t:ℝ}(T:0≤t):HasDerivAt (d n) (dd n t) t:=
  rat_D _ _ (by positivity : 1+t≠0)
theorem dd_true(n:ℕ){t:ℝ}(T:0 < t):
    dd n t=deriv (deriv (fun t ↦t*B n t)) t:=by
  rw [show (fun t ↦t*B n t)=f n by funext t;rw [f_eq]]
  have E:deriv (f n)=ᶠ[𝓝 t] d n:=by
    filter_upwards [eventually_gt_nhds T] with v V
    exact (f_D n V.le).deriv
  rw [E.deriv_eq,(d_D n T.le).deriv]
def prim(n:ℕ)(u t:ℝ):ℝ:=exp (-u*t)*(t*d n t-f n t+u*t*f n t)
theorem prim_zero(n:ℕ)(u:ℝ):prim n u 0=0:=by simp [prim,f_eq]
theorem prim_D(n:ℕ)(u:ℝ){t:ℝ}(T:0≤t):
    HasDerivAt (prim n u) (exp (-u*t)*(t*dd n t+2*u*f n t-u^2*t*f n t)) t:=by
  have I:=hasDerivAt_id' t
  have A:=f_D n T
  have B:=d_D n T
  apply ((((I.const_mul (-u)).exp).mul (((I.mul B).sub A).add ((I.const_mul u).mul A)))).congr_deriv
  dsimp;ring
theorem exp_poly(p:ℝ[X]){u:ℝ}(U:0 < u):
    Tendsto (fun t ↦p.eval t*exp (-u*t)) atTop (𝓝 0):=by
  have H:Tendsto (fun t:ℝ ↦∑i∈range (p.natDegree+1),p.coeff i*(t^i*exp (-u*t))) atTop (𝓝 (∑i∈range (p.natDegree+1),(0:ℝ))):=by
    apply tendsto_finsetSum
    intro i I
    have E:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (i:ℝ) u U
    simpa only [rpow_natCast,mul_zero] using E.const_mul (p.coeff i)
  simp only [sum_const_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun t ↦by dsimp;rw [eval_eq_sum_range' (show p.natDegree < p.natDegree+1 by omega),sum_mul];apply sum_congr rfl;intro i I;ring)
theorem exp_rat(p:ℝ[X])(k:ℕ){u:ℝ}(U:0 < u):
    Tendsto (fun t ↦exp (-u*t)*rat p k t) atTop (𝓝 0):=by
  apply squeeze_zero_norm' _ (by simpa [Real.norm_eq_abs] using (exp_poly p U).abs)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t T
  unfold rat
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),abs_div,abs_of_pos (pow_pos (by positivity : 0<1+t) _)]
  rw [neg_mul,mul_comm |p.eval t|]
  exact mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith : 1≤1+t))) (exp_pos _).le
theorem decay(n:ℕ){u:ℝ}(U:0 < u):Tendsto (prim n u) atTop (𝓝 0):=by
  have A:=exp_rat (X*jet (X*Q n) (2*n+1)) (2*n+2) U
  have B:=exp_rat (X*Q n) (2*n+1) U
  have C:=(exp_rat (X*(X*Q n)) (2*n+1) U).const_mul u
  have H:=(A.sub B).add C
  simp only [sub_self,mul_zero,add_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun t ↦by unfold prim f d rat;simp only [eval_mul,eval_X];ring)
theorem relation_generic {n:ℕ}(N:2 ≤ n){u:ℝ}(U:0 < u){g:ℝ→ℝ}
    (G:∀t>0,t*dd n t=g t)(J:Integrable (fun t ↦exp (-u*t)*g t) mu):
    ∫t,exp (-u*t)*g t ∂mu=u^2*heat n 2 u+2*u*heat n 1 u:=by
  have E(t:ℝ)(T:0 < t):exp (-u*t)*(t*dd n t+2*u*f n t-u^2*t*f n t)=
      exp (-u*t)*g t-2*u*integrand n 1 u t-u^2*integrand n 2 u t:=by
    rw [G t T,f_eq];unfold integrand;ring
  let h:ℝ→ℝ:=fun t ↦exp (-u*t)*g t-2*u*integrand n 1 u t-u^2*integrand n 2 u t
  have H:Integrable h mu:=(J.sub ((heat_i N 1 U).const_mul _)).sub ((heat_i N 2 U).const_mul _)
  have D:=integral_Ioi_of_hasDerivAt_of_tendsto (a:=0)
    ((prim_D n u (t:=0) le_rfl).continuousAt.continuousWithinAt)
    (fun t T ↦(prim_D n u T.out.le).congr_deriv (E t T.out)) H (decay n U)
  rw [prim_zero,sub_self] at D
  change (∫t,((fun t ↦exp (-u*t)*g t)-(fun t ↦2*u*integrand n 1 u t)) t-u^2*integrand n 2 u t ∂mu)=0 at D
  rw [integral_sub (J.sub ((heat_i N 1 U).const_mul _)) ((heat_i N 2 U).const_mul _)] at D
  simp only [Pi.sub_apply] at D
  rw [integral_sub J ((heat_i N 1 U).const_mul _),integral_const_mul,integral_const_mul] at D
  unfold heat
  linarith only [D]
theorem rank23_cell {u:ℝ}(U:0 < u):
    u^2*heat 2 2 u+2*u*heat 2 1 u=2*rankCell 3 u-6*rankCell 2 u:=by
  have H:=relation_generic (n:=2) (by decide) U (g:=fun t ↦2*B 3 t-6*B 2 t)
    (fun t T ↦by rw [dd_true 2 T,rank23 T]) (by
      have A:=((rank_integrable (n:=3) (by decide) U).const_mul (2:ℝ))
      have B:=((rank_integrable (n:=2) (by decide) U).const_mul (6:ℝ))
      apply (A.sub B).congr;filter_upwards with t;simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply];ring)
  have E(t:ℝ):exp (-u*t)*(2*B 3 t-6*B 2 t)=2*(B 3 t*exp (-u*t))-6*(B 2 t*exp (-u*t)):=by ring
  simp_rw [E] at H
  rw [integral_sub ((rank_integrable (n:=3) (by decide) U).const_mul _) ((rank_integrable (n:=2) (by decide) U).const_mul _),integral_const_mul,integral_const_mul] at H
  unfold rankCell;simp only [if_neg U.ne'];exact H.symm
theorem rank34_cell {u:ℝ}(U:0 < u):
    u^2*heat 3 2 u+2*u*heat 3 1 u=6*rankCell 4 u-16*rankCell 3 u+12*rankCell 2 u:=by
  have A:=((rank_integrable (n:=4) (by decide) U).const_mul (6:ℝ))
  have I3:=((rank_integrable (n:=3) (by decide) U).const_mul (16:ℝ))
  have C:=((rank_integrable (n:=2) (by decide) U).const_mul (12:ℝ))
  have H:=relation_generic (n:=3) (by decide) U (g:=fun t ↦6*B 4 t-16*B 3 t+12*B 2 t)
    (fun t T ↦by rw [dd_true 3 T,rank34 T]) (by apply ((A.sub I3).add C).congr;filter_upwards with t;simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply];ring)
  have E(t:ℝ):exp (-u*t)*(6*B 4 t-16*B 3 t+12*B 2 t)=
      (6*(B 4 t*exp (-u*t))-16*(B 3 t*exp (-u*t)))+12*(B 2 t*exp (-u*t)):=by ring
  simp_rw [E] at H
  change (∫t,((fun t ↦6*(B 4 t*exp (-u*t)))-(fun t ↦16*(B 3 t*exp (-u*t)))) t+12*(B 2 t*exp (-u*t)) ∂mu)=_ at H
  rw [integral_add (A.sub I3) C] at H
  simp only [Pi.sub_apply] at H
  rw [integral_sub A I3,integral_const_mul,integral_const_mul,integral_const_mul] at H
  unfold rankCell;simp only [if_neg U.ne'];exact H.symm
#print axioms rank23_cell
#print axioms rank34_cell
end AdS5CFT4.Localization.DGWRankRadialIBP
