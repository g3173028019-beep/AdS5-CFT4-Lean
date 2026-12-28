import AdS5CFT4.Moduli.D3EllipsoidBallRadial
import AdS5CFT4.Moduli.D3EllipsoidUV
import Mathlib.Analysis.Calculus.LHopital
/-! The literal scalar warp's UV variance, not a first-order metric
perturbation assigned by hand. Tracelessness removes the linear
order in the physical area-coordinate radial factor. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Finset Filter Set
open scoped BigOperators Topology

def axisVariance(a:R6):ℝ:=(∑i:Fin 6,(avg a-a i)^2)/6
def W0(a:R6)(v:ℝ):ℝ:=∑i:Fin 6,exp (b0 a v i)
def rate0(a:R6)(v:ℝ)(i:Fin 6):ℝ:=
  (∑j:Fin 6,a j/(1+a j*v))/6-a i/(1+a i*v)
def W0D(a:R6)(v:ℝ):ℝ:=∑i:Fin 6,exp (b0 a v i)*rate0 a v i
def B0(a:R6)(v:ℝ):ℝ:=(6/W0 a v)^2

theorem rate0_sum (a:R6)(v:ℝ):(∑i:Fin 6,rate0 a v i)=0:=by
  simp [rate0,sum_sub_distrib]
  ring

theorem b0_general_jet {a:R6}(an:∀i,0≤a i){v:ℝ}(vp:0≤v)(i:Fin 6):
    HasDerivAt (fun y=>b0 a y i) (rate0 a v i) v:=by
  have h(j:Fin 6):HasDerivAt (fun y:ℝ=>log (1+a j*y)) (a j/(1+a j*v)) v:=by
    have D:HasDerivAt (fun y:ℝ=>1+a j*y) (a j) v:=by
      simpa using (((hasDerivAt_id' v).const_mul (a j)).const_add 1)
    exact D.log (by positivity [an j])
  exact ((HasDerivAt.fun_sum (u:=(univ:Finset (Fin 6))) (fun j _=>h j)).div_const 6).fun_sub (h i)

theorem W0_jet {a:R6}(an:∀i,0≤a i){v:ℝ}(vp:0≤v):
    HasDerivAt (W0 a) (W0D a v) v:=
  HasDerivAt.fun_sum (fun i _=>(b0_general_jet an vp i).exp)

theorem rate0_limit(a:R6)(i:Fin 6):
    Tendsto (fun v=>rate0 a v i) (𝓝[>]0) (𝓝 (avg a-a i)):=by
  have C:ContinuousAt (fun v=>rate0 a v i) 0:=by
    unfold rate0
    fun_prop (disch := norm_num)
  simpa [rate0,avg] using C.tendsto.mono_left nhdsWithin_le_nhds

theorem exp_b0_slope(a:R6)(i:Fin 6):
    Tendsto (fun v=>(exp (b0 a v i)-1)/v) (𝓝[>]0) (𝓝 (avg a-a i)):=by
  have D:= (b0_jet a i).exp
  have K:HasDerivAt (fun v=>exp (b0 a v i)) (avg a-a i) 0:=by simpa [b0_zero] using D
  have T:=K.tendsto_slope_zero_right
  apply T.congr'
  filter_upwards with v
  simp [b0_zero,div_eq_mul_inv,mul_comm]

theorem actual_W0D_slope(a:R6):
    Tendsto (fun v=>W0D a v/(2*v)) (𝓝[>]0) (𝓝 (3*axisVariance a)):=by
  have H(i:Fin 6):Tendsto (fun v=>((exp (b0 a v i)-1)/v)*rate0 a v i) (𝓝[>]0)
      (𝓝 ((avg a-a i)^2)):=by
    simpa [pow_two] using (exp_b0_slope a i).mul (rate0_limit a i)
  have T:=(tendsto_finsetSum (univ:Finset (Fin 6)) (fun i _=> H i)).div_const 2
  have E:(∑i:Fin 6,(avg a-a i)^2)/2=3*axisVariance a:=by unfold axisVariance;ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with v vp
  have p:0<v:=vp
  unfold W0D
  have K:(∑i:Fin 6,(exp (b0 a v i)-1)/v*rate0 a v i)=
      (∑i:Fin 6,exp (b0 a v i)*rate0 a v i)/v:=by
    calc
      _=(∑i:Fin 6,(exp (b0 a v i)*rate0 a v i-rate0 a v i))/v:=by
        rw [Finset.sum_div]
        apply sum_congr rfl
        intro i _
        ring
      _=_:=by rw [sum_sub_distrib,rate0_sum,sub_zero]
  rw [K]
  ring

theorem W0_zero(a:R6):W0 a 0=6:=by simp [W0,b0_zero]

theorem actual_trace_UV_second {a:R6}(an:∀i,0≤a i):
    Tendsto (fun v=>(W0 a v-6)/v^2) (𝓝[>]0) (𝓝 (3*axisVariance a)):=by
  have T: Tendsto (W0 a) (𝓝[>]0) (𝓝 6):=by
    simpa [W0_zero] using (W0_jet an (v:=0) le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=W0D a) (g':=fun v:ℝ=>2*v)
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with v vp
    exact (W0_jet an (show (0:ℝ)<v from vp).le).sub_const 6
  · filter_upwards with v
    simpa using hasDerivAt_pow 2 v
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with v vp
    exact mul_ne_zero (by norm_num) (show (0:ℝ)<v from vp).ne'
  · simpa using T.sub_const 6
  · have I:Tendsto (fun x:ℝ=>x) (𝓝[>]0) (𝓝 0):=continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa using I.pow 2
  · exact actual_W0D_slope a

theorem actual_B0_variance {a:R6}(an:∀i,0≤a i):
    Tendsto (fun v=>(B0 a v-1)/v^2) (𝓝[>]0) (𝓝 (-axisVariance a)):=by
  have T: Tendsto (W0 a) (𝓝[>]0) (𝓝 6):=by
    simpa [W0_zero] using (W0_jet an (v:=0) le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have A:=((actual_trace_UV_second an).neg.mul ((T.add_const 6).div (T.pow 2) (by norm_num)))
  convert A using 1
  · funext v
    have p:0<W0 a v:=by
      unfold W0
      exact sum_pos (fun i _=>exp_pos _) univ_nonempty
    unfold B0
    simp only [Pi.div_apply]
    field_simp [p.ne']
    ring
  · congr 1
    ring

#print axioms actual_W0D_slope
#print axioms actual_trace_UV_second
#print axioms actual_B0_variance
end AdS5CFT4.Moduli.Ellipsoid
