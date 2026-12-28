import AdS5CFT4.Gauge.ChaosCenterTransfer
import AdS5CFT4.Gauge.ChaosShootUV
/-! # Reconstructed UV source and finite trace of the actual centered shoots
The source coefficient and the subtracted u² coefficient are extracted
from the original logarithmic UV chart. They agree with the independent
globally regular star solutions only after the two traces are compared.
-/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Real Complex Set Filter Rad Euler
open AdS5CFT4.Gauge.BulkSound (extn ext_cont ext_val f)
open AdS5CFT4.Gauge.VectorShear (zero)
open scoped Topology
attribute [local irreducible] Star.wave Star.waveD Star.profile Star.response R.eval extn
set_option maxHeartbeats 300000 in
theorem uclosed (p:Param) (src:ℂ) (V:X):Continuous (Uwave p src V):=by
  have U:Continuous (fun u:ℝ=>(u:ℂ)):=Complex.continuous_ofReal
  have L:Continuous (fun u:ℝ=>((u*Real.log u:ℝ):ℂ)):=Complex.continuous_ofReal.comp Real.continuous_mul_log
  have E1:Continuous (fun u:ℝ=>extn V.1 (2*u)):=(ext_cont V.1).comp (continuous_const.mul continuous_id)
  have E2:Continuous (fun u:ℝ=>extn V.2 (2*u)):=(ext_cont V.2).comp (continuous_const.mul continuous_id)
  have P:Continuous (fun u:ℝ=>PY p u (Real.log u)):=by
    have E:(fun u:ℝ=>PY p u (Real.log u))=(fun u:ℝ=>1+R.eval p 0 uvA*(u:ℂ)+R.eval p 0 logY*((u:ℂ)*((u*Real.log u:ℝ):ℂ))) :=by
      funext u;unfold PY py;push_cast;ring
    rw [E];exact (continuous_const.add (continuous_const.mul U)).add (continuous_const.mul (U.mul L))
  have Z:Continuous (fun u:ℝ=>PZ p u (Real.log u)):=by
    have E:(fun u:ℝ=>PZ p u (Real.log u))=(fun u:ℝ=>R.eval p 0 uvC*((u*Real.log u:ℝ):ℂ)+R.eval p 0 logZ*((u:ℂ)*((u*Real.log u:ℝ):ℂ))) :=by
      funext u;unfold PZ pz;push_cast;ring
    rw [E];exact (continuous_const.mul L).add (continuous_const.mul (U.mul L))
  exact ((continuous_const.mul P).add ((U.pow 2).mul (E2.add ((continuous_const.mul E1).div_const 2)))).prodMk ((continuous_const.mul Z).add (U.mul E1))
theorem UV_center (r:ℂ):
    R.eval (0,r) 0 uvA=1/2 ∧ R.eval (0,r) 0 logY= -1/8:=by
  have h:(R.eval (0,r) 0 uvA)=1/2:=by
    rw [(uv_vals (0,r) 0).1,(center_coeff r 0).1]
    norm_num [S0,f]
  rw [(logarithm_from_matrix (0,r)).1,h];norm_num
theorem center_source (r src:ℂ) (V:X):
    Tendsto (fun u:ℝ=>(Uwave (0,r) src V u).1) (𝓝[>] 0) (𝓝 src):=by
  have e:(Uwave (0,r) src V 0).1=src:=by simp [Uwave,UY,PY,py]
  have c:Continuous (fun u:ℝ=>(Uwave (0,r) src V u).1):=(uclosed (0,r) src V).fst
  simpa only [e] using (c.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem true_trace {r src vev:ℂ} {V:X} (L:Law 1 (UG (0,r) src vev) V):
    Tendsto (fun u:ℝ=>((Uwave (0,r) src V u).1-src*(Star.regularSource u:ℂ))/(u:ℂ)^2) (𝓝[>] 0) (𝓝 vev):=by
  have t:=subtracted_limit (p:=(0,r)) (by norm_num) src vev L
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with u (h:0<u)
  have a:=UV_center r
  unfold Uwave UY PY py Star.regularSource;rw [a.1,a.2];push_cast
  field_simp [ofReal_ne_zero.mpr h.ne'] <;>ring
def coeffB (src vev:ℂ):=(vev-src*Star.response 1 0)/(Star.profile zero)
def refFor (src vev:ℂ):ℝ→CPair:=sumRef src (coeffB src vev)
theorem refFor_cont (src vev:ℂ):Continuous (refFor src vev):=sumRef_cont _ _
theorem UV_span {r src vev:ℂ} {V:X} (L:Law 1 (UG (0,r) src vev) V):
    EqOn (fun u=>liftC r u (Uwave (0,r) src V u)) (refFor src vev) (Icc 0 (1/2:ℝ)):=by
  obtain ⟨c,d,E⟩:=spans (a:=0) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
      (scalar_center (u_on_shell (by norm_num [Divs]) src vev L) (by norm_num) (by norm_num))
      (lift_cont r (by norm_num) (uclosed (0,r) src V).continuousOn)
  have s:∀ᶠ u:ℝ in 𝓝[>] 0,(Uwave (0,r) src V u).1=c*Star.wave 1 0 u+d*Star.wave 0 1 u:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1/2))] with u hu hb
    exact congrArg Prod.fst (E ⟨le_of_lt hu,hb.le⟩)
  have a:=((Star.source_value 1 0).const_mul c).add ((Star.source_value 0 1).const_mul d)
  simp only [mul_one,mul_zero,add_zero] at a
  have A:=tendsto_nhds_unique (center_source r src V) (a.congr' (s.mono (fun _ h=>h.symm)))
  subst c
  have b:∀ᶠ u:ℝ in 𝓝[>] 0,((Uwave (0,r) src V u).1-src*(Star.regularSource u:ℂ))/(u:ℂ)^2 =
      src*((Star.wave 1 0 u-(Star.regularSource u:ℂ))/(u:ℂ)^2)+d*(Star.wave 0 1 u/(u:ℂ)^2):=by
    filter_upwards [s] with u h;rw [h];ring
  have Q:=((Star.finite_value 1 0).const_mul src).add ((Star.finite_value 0 1).const_mul d)
  simp only [one_mul,zero_mul,sub_zero,Star.response_formula,zero_add,add_zero,mul_one] at Q
  have Lq:=tendsto_nhds_unique (true_trace L) (Q.congr' (b.mono (fun _ h=>h.symm)))
  have dd:d=coeffB src vev:=by unfold coeffB;rw [Star.response_formula];simp only [one_mul,zero_mul,add_zero];apply (eq_div_iff Star.nonzero_normal).mpr;linear_combination -Lq
  rw [dd] at E;exact E
theorem det_sumRef (a b c d:ℂ) (u:ℝ):
    det (sumRef a b u) (sumRef c d u)=(a*d-b*c)*det (basis0 u) (basis1 u):=by
  unfold sumRef det;simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
theorem lift_det (r:ℂ) (u:ℝ) (a b:CPair):
    det (liftC r u a) (liftC r u b)=f (u:ℂ)*det a b:=by unfold liftC det;ring
theorem UV_midpoint {r:ℂ} {n s:ℝ} (N:Law 1 (UG (0,r) 0 1) (sol 1 n (UG (0,r) 0 1)))
    (A:Law 1 (UG (0,r) 1 0) (sol 1 s (UG (0,r) 1 0))):
    det (boundary s 1 0 (0,r)) (boundary n 0 1 (0,r))=4/3:=by
  have ns:=UV_span N (show (1/2:ℝ)∈Icc (0:ℝ) (1/2) by norm_num)
  have as:=UV_span A (show (1/2:ℝ)∈Icc (0:ℝ) (1/2) by norm_num)
  change liftC r (1/2) (Uwave (0,r) 0 (sol 1 n _) (1/2))=refFor 0 1 (1/2) at ns
  change liftC r (1/2) (Uwave (0,r) 1 (sol 1 s _) (1/2))=refFor 1 0 (1/2) at as
  rw [umatch] at ns as
  change liftC r (1/2) (boundary n 0 1 (0,r))=refFor 0 1 (1/2) at ns
  change liftC r (1/2) (boundary s 1 0 (0,r))=refFor 1 0 (1/2) at as
  have e:=lift_det r (1/2) (boundary s 1 0 (0,r)) (boundary n 0 1 (0,r))
  change det (liftC r (1/2) (boundary s 1 0 (0,r))) (liftC r (1/2) (boundary n 0 1 (0,r)))=_ at e
  rw [as,ns] at e
  have m:det (refFor 1 0 (1/2)) (refFor 0 1 (1/2))=1:=by
    unfold refFor;rw [det_sumRef,basis_det (show (1/2:ℝ)∈Ioc 0 1 by norm_num)]
    unfold coeffB;norm_num;field_simp [Star.nonzero_normal] <;>ring
  rw [m] at e
  norm_num [f] at e
  linear_combination -(4/3)*e
#print axioms true_trace
#print axioms UV_span
#print axioms UV_midpoint
end AdS5CFT4.Gauge.Chaos.Detune.Code

