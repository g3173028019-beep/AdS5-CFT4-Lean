import AdS5CFT4.Gauge.KIChargedScalarCanonical
import AdS5CFT4.Gauge.KIChargedScalarClock
/-! Actual UV no-log master branch and regular ingoing EF
branch. Cownden–Pantelidou–Zilhão JHEP05(2024)202 §4.2
Eqs.4.26–4.28 uses source-free Δ=2 for both scalar master
modes, i.e. original Schrödinger field √u times a finite
coefficient. The exact finite source/metric reconstruction is
the physical boundary-condition input; no new claim of deriving
the full Einstein–Maxwell constraint system. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged
open Real Complex Filter Set
open scoped Topology ComplexConjugate
theorem shape_UV_nonzero(P:Parameters)(j:Branch):0<shape P j 0:=by
  cases j
  · exact minus_H_pos P 0
  · norm_num [shape,a,e,H]
theorem shape_IR_nonzero(P:Parameters)(hA:A P≤5/3)(j:Branch):0<shape P j 1:=by
  cases j
  · exact minus_H_pos P 1
  · have T:=t_bound P (by linarith)
    simp only [shape,a,e,H,one_pow,mul_one]
    linarith
theorem black_limit(P:Parameters){l:Filter ℝ}{u:ℝ}(h:Tendsto id l (𝓝 u)):
    Tendsto (fun s=>(black P s:ℂ)) l (𝓝 (black P u:ℂ)):=by
  have E:Continuous (fun s:ℝ=>(black P s:ℂ)):=Complex.continuous_ofReal.comp (black_cont P)
  simpa [Function.comp_def] using E.continuousAt.tendsto.comp h
theorem shape_limit(P:Parameters)(j:Branch){l:Filter ℝ}{u:ℝ}(h:Tendsto id l (𝓝 u)):
    Tendsto (fun s=>(shape P j s:ℂ)) l (𝓝 (shape P j u:ℂ)):=by
  have E:Continuous (fun s:ℝ=>(shape P j s:ℂ)):=by
    unfold shape H;fun_prop
  simpa [Function.comp_def] using E.continuousAt.tendsto.comp h
theorem factor_limit(P:Parameters)(j:Branch){l:Filter ℝ}{u:ℝ}(h:Tendsto id l (𝓝 u)):
    Tendsto (fun s=>(factor P j s:ℂ)) l (𝓝 (factor P j u:ℂ)):=by
  have E:Continuous (fun s:ℝ=>(factor P j s:ℂ)):=by
    unfold factor v;fun_prop
  simpa [Function.comp_def] using E.continuousAt.tendsto.comp h
def weightRegular(P:Parameters)(j:Branch)(u:ℝ):ℝ:=factor P j u^2/shape P j u^2
theorem regular_limit(P:Parameters)(j:Branch){l:Filter ℝ}{u:ℝ}(h:Tendsto id l (𝓝 u))
    (N:shape P j u≠0):
    Tendsto (fun s=>(weightRegular P j s:ℂ)) l (𝓝 (weightRegular P j u:ℂ)):=by
  have E:=((factor_limit P j h).pow 2).div ((shape_limit P j h).pow 2)
    (pow_ne_zero _ (ofReal_ne_zero.mpr N))
  convert E using 1
  · funext s; simp [weightRegular]
  · simp [weightRegular]
theorem actual_UV_work(P:Parameters)(j:Branch){U DU:ℝ→ℂ}{A0:ℂ}
    (F:Tendsto U (𝓝[>] 0) (𝓝 A0))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DU u) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun u=>KIAll.workC (canon P j U DU u)) (𝓝[>] 0) (𝓝 0):=by
  have H0:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have B:=black_limit P H0
  have R:=regular_limit P j H0 (shape_UV_nonzero P j).ne'
  have E: Tendsto (fun u=>(canon P j U DU u).2) (𝓝[>] 0) (𝓝 0):=by
    have C:=(B.mul R).mul D
    simp only [mul_zero] at C
    apply C.congr
    intro u
    unfold canon weight weightRegular
    push_cast;ring
  have F0:=Complex.continuous_conj.continuousAt.tendsto.comp F
  simpa only [Function.comp_def,KIAll.workC,canon,mul_zero] using F0.mul E
theorem weight_IR(P:Parameters)(hA:A P≤5/3)(j:Branch):
    Tendsto (fun u=>(weight P j u:ℂ)) (𝓝[<] 1) (𝓝 (weight P j 1:ℂ)):=by
  have H0:Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have R:=regular_limit P j H0 (shape_IR_nonzero P hA j).ne'
  have U: Tendsto (fun s:ℝ=>(s:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 (1:ℂ)):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp H0
  simpa [weight,weightRegular,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,mul_div_assoc] using U.mul R
def EFfield(P:Parameters)(q:ℂ)(U:ℝ→ℂ)(u:ℝ):ℂ:=clock P q u*U u
def EFderiv(P:Parameters)(q:ℂ)(U DU:ℝ→ℂ)(u:ℝ):ℂ:=
  clock P q u*(DU u+q/(black P u:ℂ)*U u)
theorem EF_jet(P:Parameters)(hA:A P<2)(q:ℂ){U DU:ℝ→ℂ}{u:ℝ}(hu:u∈exterior)
    (D:HasDerivAt U (DU u) u):
    HasDerivAt (EFfield P q U) (EFderiv P q U DU u) u:=by
  apply ((clock_d P hA q hu).fun_mul D).congr_deriv
  unfold EFderiv;ring
theorem EF_momentum(P:Parameters)(hA:A P<2)(j:Branch)(q:ℂ)(U DU:ℝ→ℂ){u:ℝ}(hu:u∈exterior):
    clock P q u*(canon P j U DU u).2=
      (weight P j u:ℂ)*((black P u:ℂ)*EFderiv P q U DU u-q*EFfield P q U u):=by
  unfold canon EFderiv EFfield
  push_cast;field_simp [ofReal_ne_zero.mpr (black_pos P hA hu).ne'];ring
theorem actual_IR_work(P:Parameters)(hA:A P≤5/3)(j:Branch){q:ℂ}(hq:0<q.re)
    {U DU:ℝ→ℂ}{Qh Dh:ℂ}
    (Q:Tendsto (EFfield P q U) (𝓝[<] 1) (𝓝 Qh))
    (D:Tendsto (EFderiv P q U DU) (𝓝[<] 1) (𝓝 Dh)):
    Tendsto (fun u=>KIAll.workC (canon P j U DU u)) (𝓝[<] 1) (𝓝 0):=by
  have A2:A P<2:=by linarith
  have C:=clock_decay P A2 hq
  have W:=weight_IR P hA j
  have H0:Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have B:=black_limit P H0
  rw [black_one] at B
  simp only [Complex.ofReal_zero] at B
  have U0:Tendsto U (𝓝[<] 1) (𝓝 0):=by
    have E:=C.mul Q
    simp only [zero_mul] at E
    apply E.congr
    intro u;unfold EFfield;rw [←mul_assoc,clock_inverse,one_mul]
  have X:Tendsto (fun u=>clock P (-q) u*((weight P j u:ℂ)*
        ((black P u:ℂ)*EFderiv P q U DU u-q*EFfield P q U u))) (𝓝[<] 1) (𝓝 0):=by
    simpa only [zero_mul] using C.mul (W.mul ((B.mul D).sub (Q.const_mul q)))
  have J:Tendsto (fun u=>(canon P j U DU u).2) (𝓝[<] 1) (𝓝 0):=by
    apply X.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with u hx hu
    rw [←EF_momentum P A2 j q U DU ⟨hu,hx⟩,←mul_assoc,clock_inverse,one_mul]
  have G:Tendsto (fun u=>conj (U u)) (𝓝[<] 1) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp U0
  simpa only [KIAll.workC,canon,zero_mul] using G.mul J
theorem actual_static_IR(P:Parameters)(hA:A P≤5/3)(j:Branch){U DU:ℝ→ℂ}{Qh Dh:ℂ}
    (Q:Tendsto U (𝓝[<] 1) (𝓝 Qh))(D:Tendsto DU (𝓝[<] 1) (𝓝 Dh)):
    Tendsto (fun u=>KIAll.workC (canon P j U DU u)) (𝓝[<] 1) (𝓝 0):=by
  have H0:Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have B:=black_limit P H0
  rw [black_one] at B
  simp only [Complex.ofReal_zero] at B
  have W:=weight_IR P hA j
  have J:Tendsto (fun u=>(canon P j U DU u).2) (𝓝[<] 1) (𝓝 0):=by
    simpa only [canon,Complex.ofReal_mul,zero_mul] using (B.mul W).mul D
  have G:=Complex.continuous_conj.continuousAt.tendsto.comp Q
  simpa only [Function.comp_def,KIAll.workC,canon,mul_zero] using G.mul J
#print axioms actual_UV_work
#print axioms actual_IR_work
#print axioms actual_static_IR
end AdS5CFT4.Gauge.KICharged
