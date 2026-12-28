import AdS5CFT4.Moduli.D3EllipsoidJets
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Normalizable, source-free rank-2 asymptotics of the diagonal
scalar solution, including the true Cartesian (not ellipsoidal)
monopole subtraction. Common shift of all six axes changes no
leading physical scalar. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Finset Filter Set
open scoped BigOperators Topology
def avg (a:R6):ℝ:=(∑i:Fin 6,a i)/6
def logQ0 (a:R6)(v:ℝ):ℝ:=(∑i:Fin 6,log (1+a i*v))/6
def b0 (a:R6)(v:ℝ)(i:Fin 6):ℝ:=logQ0 a v-log (1+a i*v)
def avgAngle (a u:R6):ℝ:=∑i:Fin 6,a i*u i^2
def delta0 (a u:R6)(v:ℝ):ℝ:=∑i:Fin 6,exp (b0 a v i)*u i^2
def physicalMonopoleRatio (a u:R6)(v:ℝ):ℝ:=
    (1+v*avgAngle a u)^2/(exp (2*logQ0 a v)*delta0 a u v)
theorem logQ0_jet (a:R6):HasDerivAt (logQ0 a) (avg a) 0:=by
  unfold logQ0 avg
  have h(i:Fin 6):HasDerivAt (fun v:ℝ=>log (1+a i*v)) (a i) 0:=by
    have d:HasDerivAt (fun v:ℝ=>1+a i*v) (a i) 0:=by
      simpa using (((hasDerivAt_id (0:ℝ)).const_mul (a i)).const_add 1)
    simpa using d.log (by norm_num)
  exact (HasDerivAt.fun_sum (u:=(univ:Finset (Fin 6))) (fun i _=>h i)).div_const 6
theorem b0_jet (a:R6)(i:Fin 6):HasDerivAt (fun v=>b0 a v i) (avg a-a i) 0:=by
  unfold b0
  have d:HasDerivAt (fun v:ℝ=>1+a i*v) (a i) 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul (a i)).const_add 1)
  have h:HasDerivAt (fun v:ℝ=>log (1+a i*v)) (a i) 0:=by simpa using d.log (by norm_num)
  exact (logQ0_jet a).fun_sub h
theorem b0_zero(a:R6)(i:Fin 6):b0 a 0 i=0:=by simp [b0,logQ0]
theorem actual_b0 {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r)(i:Fin 6):
    b a r i=b0 a (r^2)⁻¹ i:=by
  have p(j:Fin 6):0<1+a j*(r^2)⁻¹:=by positivity [an j]
  have e(j:Fin 6):log (axis a r j)=log (r^2)+log (1+a j*(r^2)⁻¹):=by
    rw [←log_mul (by positivity : r^2≠0) (p j).ne']
    congr 1;unfold axis;field_simp [rp.ne'] <;>ring
  unfold b b0 logQ logQ0
  simp_rw [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring
theorem actual_normalizable_rate (a:R6)(i:Fin 6):
    Tendsto (fun v=>b0 a v i/v) (𝓝[>]0) (𝓝 (avg a-a i)):=by
  have h:=(b0_jet a i).tendsto_slope_zero_right
  apply h.congr'
  filter_upwards with v
  simp [b0_zero,div_eq_mul_inv,mul_comm]
theorem uv_tracefree (a:R6):(∑i:Fin 6,(avg a-a i))=0:=by
  unfold avg
  simp [sum_sub_distrib];ring
theorem uv_same_axes_mod_shift (a c:R6)(h:∀i,avg a-a i=avg c-c i):
    ∃d:ℝ,∀i,a i=c i+d:=by
  refine ⟨avg a-avg c,fun i=>?_⟩
  linarith [h i]
theorem delta0_jet (a u:R6)(un:Unit u):
    HasDerivAt (delta0 a u) (avg a-avgAngle a u) 0:=by
  unfold delta0
  have H:HasDerivAt (fun v=>∑i:Fin 6,exp (b0 a v i)*u i^2)
      (∑i:Fin 6,(avg a-a i)*u i^2) 0:=by
    apply HasDerivAt.fun_sum;intro i _
    simpa [b0_zero] using ((b0_jet a i).exp.mul_const (u i^2))
  apply H.congr_deriv
  unfold avgAngle
  simp only [sub_mul,sum_sub_distrib,←mul_sum]
  change (∑i:Fin 6,u i^2)=1 at un
  rw [un,mul_one]
theorem delta0_zero (a u:R6)(un:Unit u):delta0 a u 0=1:=by
  simpa [delta0,b0_zero,Unit] using un
theorem true_cartesian_ratio_jet (a u:R6)(un:Unit u):
    HasDerivAt (physicalMonopoleRatio a u) (3*(avgAngle a u-avg a)) 0:=by
  have H:HasDerivAt (fun v:ℝ=>(1+v*avgAngle a u)^2) (2*avgAngle a u) 0:=by
    have j:=((((hasDerivAt_id (0:ℝ)).mul_const (avgAngle a u)).const_add 1).pow 2)
    change HasDerivAt (fun v:ℝ=>(1+v*avgAngle a u)^2) _ 0 at j
    simpa using j
  have E:HasDerivAt (fun v=>exp (2*logQ0 a v)) (2*avg a) 0:=by
    simpa [logQ0] using ((logQ0_jet a).const_mul 2).exp
  unfold physicalMonopoleRatio
  apply (H.div (E.mul (delta0_jet a u un)) (by simp [logQ0,delta0_zero a u un])).congr_deriv
  simp [logQ0,delta0_zero a u un];ring
theorem actual_monopole_ratio {L r:ℝ}{a u:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(un:Unit u):
    (∑i:Fin 6,(coord a r u i)^2)^2*rawH L a r u/L^4=
      physicalMonopoleRatio a u (r^2)⁻¹:=by
  have p(j:Fin 6):0<1+a j*(r^2)⁻¹:=by positivity [an j]
  have e(j:Fin 6):log (axis a r j)=log (r^2)+log (1+a j*(r^2)⁻¹):=by
    rw [←log_mul (by positivity : r^2≠0) (p j).ne']
    congr 1;unfold axis;field_simp [rp.ne'] <;>ring
  have Q:q a r=r^2*exp (logQ0 a (r^2)⁻¹):=by
    unfold q logQ0
    simp_rw [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (6*log (r^2)+(∑i:Fin 6,log (1+a i*(r^2)⁻¹)))/6=
        log (r^2)+(∑i:Fin 6,log (1+a i*(r^2)⁻¹))/6 by ring,exp_add,exp_log (sq_pos_of_pos rp)]
  have d:delta a r u=delta0 a u (r^2)⁻¹:=by
    unfold delta delta0;simp_rw [←actual_b0 an rp,eig_exp an rp]
  have rad:(∑i:Fin 6,(coord a r u i)^2)=r^2+avgAngle a u:=by
    have h(i:Fin 6):(coord a r u i)^2=r^2*u i^2+a i*u i^2:=by
      unfold coord;rw [mul_pow,sq_sqrt (axis_pos an rp i).le,axis];ring
    simp_rw [h,sum_add_distrib,←mul_sum]
    change (∑i:Fin 6,u i^2)=1 at un
    rw [un,mul_one];rfl
  have HR:rawH L a r u=L^4/(q a r^2*delta a r u):=by
    have H:0≤rawH L a r u:=by
      unfold rawH
      exact div_nonneg (by positivity) (mul_nonneg (sqrt_nonneg _) (shape_pos an rp un).le)
    rw [←sq_sqrt H,rawH_sqrt lp an rp un,div_pow,mul_pow,sq_sqrt (delta_pos an rp un).le]
    ring
  rw [rad,HR,Q,d]
  unfold physicalMonopoleRatio
  rw [two_mul,exp_add]
  have D:0<delta0 a u (r^2)⁻¹:=d ▸ delta_pos an rp un
  field_simp [lp.ne',rp.ne',(exp_pos (logQ0 a (r^2)⁻¹)).ne',D.ne']<;>ring
#print axioms actual_b0
#print axioms actual_normalizable_rate
#print axioms uv_same_axes_mod_shift
#print axioms true_cartesian_ratio_jet
#print axioms actual_monopole_ratio
end AdS5CFT4.Moduli.Ellipsoid
