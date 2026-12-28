import AdS5CFT4.Gauge.KIScalarAllCanonical
import AdS5CFT4.Gauge.KIScalarAllSource
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! Original physical nonzero-k scalar graviton mode endpoints
in the actual black D3 tortoise coordinate. Historical exact
source/work algebra rechecked in a minimal dependency leaf,
not rebuilding 90 unrelated old dependencies. The new v
factor will preserve zero metric UV source and regular horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIAll
open Real Complex Set Filter
open scoped Topology ComplexConjugate
def T (s:ℝ):=(Real.log (1+s)-Real.log (1-s))/4+arctan s/2
@[simp] theorem T0:T 0=0:=by simp [T]
theorem dT {s:ℝ} (h:s∈Ioo (-1:ℝ) 1):HasDerivAt T (1/black s) s:=by
  have d:=hasDerivAt_id s
  have a:=((d.const_add 1).log (by dsimp;linarith [h.1]:1+id s≠0)).sub (((d.neg.const_add 1).log (by dsimp;linarith [h.2]:1+ -id s≠0)))
  have ss : s^2<1 := by nlinarith only [mul_pos (by linarith [h.1]:0<1+s) (by linarith [h.2]:0<1-s)]
  have den : 1-s^4≠0 := by nlinarith only [mul_pos (by linarith:0<1-s^2) (show 0<1+s^2 by positivity)]
  convert (a.div_const 4).add ((hasDerivAt_arctan s).div_const 2) using 1
  · funext y;change T y=((Real.log (1+y)-Real.log (1+ -y))/4+arctan y/2);simp [T,sub_eq_add_neg]
  · dsimp [black];field_simp [den,show 1+s≠0 by linarith [h.1],show 1-s≠0 by linarith [h.2],show 1+ -s≠0 by linarith [h.2],show 1+s^2≠0 by positivity];ring
theorem T_horizon : Tendsto T (𝓝[<] (1:ℝ)) atTop:=by
  have B:Tendsto (fun s:ℝ=>1-s) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have C:Continuous (fun s:ℝ=>1-s):=by fun_prop
      simpa using C.continuousAt (x:=(1:ℝ)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs:s<1)
      exact sub_pos.mpr hs
  have L: Tendsto (fun s:ℝ=>Real.log (1-s)) (𝓝[<] 1) atBot:=tendsto_log_nhdsGT_zero.comp B
  have C:ContinuousAt (fun s:ℝ=>Real.log (1+s)/4+arctan s/2) 1:=by
    apply ContinuousAt.add
    · have A:ContinuousAt (fun s:ℝ=>1+s) 1:=by fun_prop
      exact (A.log (by norm_num)).div_const 4
    · exact continuous_arctan.continuousAt.div_const 2
  have F:=L.const_mul_atBot_of_neg (show (-1/4:ℝ)<0 by norm_num)
  have A:=F.atTop_add (C.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds))
  convert A using 1
  funext s;unfold T;ring
def clock(q:ℂ)(s:ℝ):ℂ:=Complex.exp (q*(T s:ℂ))
theorem clock_d(q:ℂ){s:ℝ}(hs:s∈exterior):HasDerivAt (clock q) (q/(black s:ℂ)*clock q s) s:=by
  have D:=((dT ⟨by linarith [hs.1],hs.2⟩).ofReal_comp.const_mul q).cexp
  apply D.congr_deriv
  unfold clock;push_cast;ring
theorem clock_inverse(q:ℂ)(s:ℝ):clock (-q) s*clock q s=1:=by
  unfold clock
  rw [←Complex.exp_add,show (-q)*(T s:ℂ)+q*(T s:ℂ)=0 by ring,Complex.exp_zero]
theorem clock_inverse_decay {q:ℂ}(hq:0<q.re):Tendsto (clock (-q)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have A:=Real.tendsto_exp_atBot.comp (T_horizon.const_mul_atTop_of_neg (neg_lt_zero.mpr hq))
  apply A.congr
  intro s
  simp [clock,Complex.norm_exp,Complex.mul_re]
theorem black_horizon:Tendsto black (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:ContinuousAt black 1:=by unfold black;fun_prop
  simpa [black] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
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
    unfold EFfield;rw [←mul_assoc,clock_inverse,one_mul]
  have P:Tendsto (fun u=>clock (-q) u*((weight m u:ℂ)*((black u:ℂ)*EFderiv m q U DU u-q*EFfield q U u)))
    (𝓝[<] 1) (𝓝 0):=by simpa only [zero_mul] using C.mul (W.mul ((B.mul D).sub (Q.const_mul q)))
  have J:Tendsto (fun u=>(canon m U DU u).2) (𝓝[<] 1) (𝓝 0):=by
    apply P.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with u hx hu
    rw [←EF_canonical_momentum m q U DU ⟨hu,hx⟩,←mul_assoc,clock_inverse,one_mul]
  have G:Tendsto (fun u=>conj (U u)) (𝓝[<] 1) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp U0
  simpa only [workC,canon,zero_mul] using G.mul J
#print axioms actual_UV_work
#print axioms actual_IR_work
end AdS5CFT4.Gauge.KIAll
