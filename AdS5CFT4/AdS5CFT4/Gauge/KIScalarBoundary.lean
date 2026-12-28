import AdS5CFT4.Gauge.KIScalarSource
import AdS5CFT4.Gauge.KIScalarCanonical
import AdS5CFT4.Gauge.MaxwellPhysicalBoundary
/-! Actual n=3 scalar-graviton physical endpoint work.
Metric zero source removes the logarithmic coefficient of
Φ=√u R using the preceding original KS/RWZ calculation
rather than Dirichlet of the vanishing master Φ. Regular
EF horizon jets in the genuine tortoise clock then give
the positive canonical integration argument for m>2 only. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIScalar
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral (black bpos)
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior UP)
open AdS5CFT4.Gauge.TensorMomentum (clock clock_d)
open AdS5CFT4.Gauge.MaxwellStatic (clock_inverse_decay black_horizon)
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped (workC)
open scoped Topology ComplexConjugate
def UVfield(m:ℝ)(R:ℝ→ℂ)(u:ℝ):ℂ:=(H m u:ℂ)*R u
def UVderiv(m:ℝ)(R DR:ℝ→ℂ)(u:ℝ):ℂ:=12*(u:ℂ)*R u+(H m u:ℂ)*DR u
theorem true_UV_jet {m u:ℝ}{R:ℝ→ℂ}{D:ℂ}(K:HasDerivAt R D u):
    HasDerivAt (UVfield m R) (12*(u:ℂ)*R u+(H m u:ℂ)*D) u:=by
  apply ((H_jet m u).ofReal_comp.fun_mul K).congr_deriv
  push_cast;ring
theorem actual_original_UV {m u:ℝ}(hm:0<m)(R:ℝ→ℂ):
    originalField m (UVfield m R) u=(Real.sqrt u:ℂ)*R u:=by
  unfold originalField lift UVfield
  push_cast
  field_simp [ofReal_ne_zero.mpr (H_pos (u:=u) hm).ne']
theorem UV_H {m:ℝ}:Tendsto (fun u:ℝ=>(H m u:ℂ)) (𝓝[>] 0) (𝓝 (m:ℂ)):=by
  have E:ContinuousAt (fun u:ℝ=>(H m u:ℂ)) 0:=by unfold H;fun_prop
  simpa [H] using E.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem UV_black:Tendsto (fun u:ℝ=>(black u:ℂ)) (𝓝[>] 0) (𝓝 1):=by
  have E:ContinuousAt (fun u:ℝ=>(black u:ℂ)) 0:=by unfold black;fun_prop
  simpa [black] using E.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem actual_UV_work {m:ℝ}(hm:0<m){R DR:ℝ→ℂ}{C:ℂ}
    (F:Tendsto R (𝓝[>] (0:ℝ)) (𝓝 C))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto (fun u=>workC (canon m (UVfield m R) (UVderiv m R DR) u)) (𝓝[>] 0) (𝓝 0):=by
  have A:Tendsto (UVfield m R) (𝓝[>] 0) (𝓝 ((m:ℂ)*C)):=UV_H.mul F
  have K:Tendsto (fun u:ℝ=>(u:ℂ)^2) (𝓝[>] 0) (𝓝 0):=by
    have E:ContinuousAt (fun u:ℝ=>(u:ℂ)^2) 0:=by fun_prop
    simpa using E.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have L:Tendsto (fun u:ℝ=>12*((u:ℂ)^2*R u)+(H m u:ℂ)*((u:ℂ)*DR u)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [zero_mul,mul_zero,add_zero] using ((K.mul F).const_mul 12).add (UV_H.mul D)
  have M:Tendsto (fun u:ℝ=>(black u:ℂ)/(H m u:ℂ)^2) (𝓝[>] 0) (𝓝 (1/(m:ℂ)^2)) :=
    UV_black.div (UV_H.pow 2) (pow_ne_zero _ (ofReal_ne_zero.mpr hm.ne'))
  have J:Tendsto (fun u=>(canon m (UVfield m R) (UVderiv m R DR) u).2) (𝓝[>] 0) (𝓝 0):=by
    have Z:=M.mul L
    simp only [mul_zero] at Z
    apply Z.congr
    intro u
    unfold canon UVderiv weight
    push_cast;ring
  have C1:=Complex.continuous_conj.continuousAt.tendsto.comp A
  simpa only [Function.comp_def,workC,canon,mul_zero] using C1.mul J
def EFfield(q:ℂ)(Q:ℝ→ℂ)(u:ℝ):ℂ:=clock q u*Q u
def EFderiv(m:ℝ)(q:ℂ)(U DU:ℝ→ℂ)(u:ℝ):ℂ:=
  clock q u*(DU u+q/(black u:ℂ)*U u)
theorem actual_EF_jet {m:ℝ}{q:ℂ}{U DU:ℝ→ℂ}{u:ℝ}(hu:u∈exterior)
    (D:HasDerivAt U (DU u) u):
    HasDerivAt (EFfield q U) (EFderiv m q U DU u) u:=by
  apply ((clock_d q hu).fun_mul D).congr_deriv
  unfold EFderiv;ring
theorem EF_canonical_momentum (m:ℝ)(q:ℂ)(U DU:ℝ→ℂ){u:ℝ}(hu:u∈exterior):
    clock q u*(canon m U DU u).2=
      (weight m u:ℂ)*((black u:ℂ)*EFderiv m q U DU u-q*EFfield q U u):=by
  unfold canon EFderiv EFfield
  push_cast
  field_simp [ofReal_ne_zero.mpr (bpos ⟨hu.1.le,hu.2⟩).ne'];ring
theorem actual_IR_work {m:ℝ}(hm:0<m){q:ℂ}(hq:0<q.re){U DU:ℝ→ℂ}{Qh Dh:ℂ}
    (Q:Tendsto (EFfield q U) (𝓝[<] 1) (𝓝 Qh))
    (D:Tendsto (EFderiv m q U DU) (𝓝[<] 1) (𝓝 Dh)):
    Tendsto (fun u=>workC (canon m U DU u)) (𝓝[<] 1) (𝓝 0):=by
  have C:=clock_inverse_decay hq
  have W:Tendsto (fun u:ℝ=>(weight m u:ℂ)) (𝓝[<] 1) (𝓝 (weight m 1:ℂ)):=by
    have E:=((weight_log_derivative hm (show (0:ℝ)<1 by norm_num)).ofReal_comp).continuousAt
    exact E.tendsto.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun u:ℝ=>(black u:ℂ)) (𝓝[<] 1) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp black_horizon
  have U0:Tendsto U (𝓝[<] 1) (𝓝 0):=by
    have E:=C.mul Q
    simp only [zero_mul] at E
    apply E.congr
    intro u
    unfold EFfield;rw [←mul_assoc,AdS5CFT4.Gauge.MaxwellStatic.clock_inverse,one_mul]
  have P:Tendsto (fun u=>clock (-q) u*((weight m u:ℂ)*((black u:ℂ)*EFderiv m q U DU u-q*EFfield q U u)))
    (𝓝[<] 1) (𝓝 0):=by simpa only [zero_mul] using C.mul (W.mul ((B.mul D).sub (Q.const_mul q)))
  have J:Tendsto (fun u=>(canon m U DU u).2) (𝓝[<] 1) (𝓝 0):=by
    apply P.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with u hx hu
    rw [←EF_canonical_momentum m q U DU ⟨hu,hx⟩,←mul_assoc,AdS5CFT4.Gauge.MaxwellStatic.clock_inverse,one_mul]
  have G:Tendsto (fun u=>conj (U u)) (𝓝[<] 1) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp U0
  simpa only [workC,canon,zero_mul] using G.mul J
#print axioms actual_UV_work
#print axioms actual_EF_jet
#print axioms actual_IR_work
end AdS5CFT4.Gauge.KIScalar
