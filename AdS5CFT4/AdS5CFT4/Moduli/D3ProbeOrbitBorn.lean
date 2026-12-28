import AdS5CFT4.Moduli.D3ProbeOrbitKinematics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Independent straight-trajectory first-order impulse of the
physical local v⁴/r⁴ interaction. The weak side uses the already
verified one-W Schwinger quartic and Coulomb mass/flux dictionary;
this is its classical Born force evaluation, not a proof of the
whole quantum two-body scattering problem. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeOrbit
open Real MeasureTheory Set Filter
open scoped Topology Interval

def localQuartic(K v x y:ℝ):ℝ:=K*v^4/(x^2+y^2)^2
def transverseForce(K v b t:ℝ):ℝ:= -4*K*v^4*b/((v*t)^2+b^2)^3
theorem actual_quartic_force {K v b t:ℝ}(bp:0<b):
    HasDerivAt (fun y=>localQuartic K v (v*t) y) (transverseForce K v b t) b:=by
  have h:0<(v*t)^2+b^2:=by positivity
  have D:= (hasDerivAt_const b ((v*t)^2)).add (hasDerivAt_pow 2 b)
  have J:=(hasDerivAt_const b (K*v^4)).div (D.pow 2) (pow_ne_zero _ h.ne')
  apply J.congr_deriv
  unfold transverseForce
  simp only [Pi.add_apply,Pi.pow_apply,id_eq]
  field_simp [h.ne'] <;>ring

def bornPrimitive(z:ℝ):ℝ:=
    z/(4*(1+z^2)^2)+3*z/(8*(1+z^2))+3/8*arctan z

theorem actual_primitive(z:ℝ):HasDerivAt bornPrimitive ((1+z^2)^3)⁻¹ z:=by
  have h:0<1+z^2:=by positivity
  have D:= (hasDerivAt_pow 2 z).const_add 1
  have H:=((hasDerivAt_id z).div ((D.pow 2).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ h.ne'))).add
    (((hasDerivAt_id z).const_mul 3).div (D.const_mul 8) (mul_ne_zero (by norm_num) h.ne'))
  have J:=H.add ((hasDerivAt_arctan z).const_mul (3/8))
  apply J.congr_deriv
  simp only [Pi.pow_apply,id_eq]
  field_simp [h.ne'] <;>ring

theorem finite_born_integral {K v b:ℝ}(vp:0<v)(bp:0<b)(R:ℝ):
    (∫t in -R..R,transverseForce K v b t)=
      -4*K*v^3/b^4*(bornPrimitive (v*R/b)-bornPrimitive (v*(-R)/b)):=by
  let c:ℝ:= -4*K*v^3/b^4
  have D(t:ℝ):HasDerivAt (fun s=>c*bornPrimitive (v*s/b)) (transverseForce K v b t) t:=by
    have H:=(((hasDerivAt_id t).const_mul v).div_const b)
    have J:=((actual_primitive (v*t/b)).comp t H).const_mul c
    apply J.congr_deriv
    have hp:0<(v*t)^2+b^2:=by positivity
    have hc:0<1+(v*t/b)^2:=by positivity
    unfold c transverseForce
    field_simp [bp.ne',hp.ne',hc.ne'] <;>ring
  have cf:Continuous (transverseForce K v b):=by
    unfold transverseForce
    have cD:Continuous (fun t:ℝ=>((v*t)^2+b^2)^3):=by fun_prop
    exact (continuous_const (y:=-4*K*v^4*b)).div cD (fun t=>pow_ne_zero _ (ne_of_gt (show 0<(v*t)^2+b^2 by positivity)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) (cf.intervalIntegrable _ _)]
  unfold c;ring

theorem bornPrimitive_odd(z:ℝ):bornPrimitive (-z)= -bornPrimitive z:=by
  unfold bornPrimitive
  rw [neg_sq,arctan_neg]
  ring

theorem bornPrimitive_limit:Tendsto bornPrimitive atTop (𝓝 (3*Real.pi/16)):=by
  let f:ℝ→ℝ:=fun s=>s^3/(4*(1+s^2)^2)+3*s/(8*(1+s^2))
  have hC:Continuous f:=by
    unfold f
    have d1:Continuous (fun s:ℝ=>4*(1+s^2)^2):=by fun_prop
    have d2:Continuous (fun s:ℝ=>8*(1+s^2)):=by fun_prop
    exact ((by fun_prop : Continuous (fun s:ℝ=>s^3)).div d1 (fun s=>ne_of_gt (show 0<4*(1+s^2)^2 by positivity))).add
      ((by fun_prop : Continuous (fun s:ℝ=>3*s)).div d2 (fun s=>ne_of_gt (show 0<8*(1+s^2) by positivity)))
  have z:f 0=0:=by norm_num [f]
  have H:Tendsto (fun z:ℝ=>f z⁻¹) atTop (𝓝 0):=by
    change Tendsto (f ∘ fun z:ℝ=>z⁻¹) atTop (𝓝 0)
    simpa only [z] using (hC.continuousAt (x:=0)).tendsto.comp (tendsto_inv_atTop_zero: Tendsto (fun z:ℝ=>z⁻¹) atTop (𝓝 0))
  have L:=H.add ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (3/8))
  have T:Tendsto (fun z:ℝ=>f z⁻¹+3/8*arctan z) atTop (𝓝 (3*Real.pi/16)):=by
    convert L using 1 <;>ring
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z zp
  have hp:0<1+z^2:=by positivity
  have hq:0<1+(z⁻¹)^2:=by positivity
  unfold f bornPrimitive
  field_simp [zp.ne',hp.ne',hq.ne'] <;>ring

theorem independent_impulse {K v b:ℝ}(vp:0<v)(bp:0<b):
    Tendsto (fun R=>∫t in -R..R,transverseForce K v b t) atTop
      (𝓝 (-3*Real.pi*K*v^3/(2*b^4))) :=by
  have H:Tendsto (fun R:ℝ=>v*R/b) atTop atTop:=by
    rw [show (fun R:ℝ=>v*R/b)=(fun R:ℝ=>v/b*id R) by funext R;simp [div_eq_mul_inv] <;>ring ]
    exact tendsto_id.const_mul_atTop' (div_pos vp bp)
  have J:=((bornPrimitive_limit.comp H).const_mul 2).const_mul (-4*K*v^3/b^4)
  have T:Tendsto (fun R:ℝ=> -4*K*v^3/b^4*(2*bornPrimitive (v*R/b))) atTop
      (𝓝 (-3*Real.pi*K*v^3/(2*b^4))):=by
    convert J using 1
    · funext R;simp only [Function.comp_apply]
    · ring
  apply T.congr'
  filter_upwards with R
  rw [finite_born_integral vp bp,show v*(-R)/b= -(v*R/b) by ring,bornPrimitive_odd];ring

/-- Original D3 v⁴/r⁴ coefficient K=T3 L⁴/8 includes the previously
checked W-loop/flux correspondence. The leading transverse impulse
divided by mechanical asymptotic momentum T3 v gives the angle
magnitude on the attractive branch, at this Born order only. -/
theorem born_deflection_coefficient {T v b L:ℝ}(Tp:0<T)(vp:0<v)(bp:0<b):
    Tendsto (fun R=> -(∫t in -R..R,transverseForce (T*L^4/8) v b t)/(T*v)) atTop
      (𝓝 (3*Real.pi*L^4*v^2/(16*b^4))):=by
  have H:=((independent_impulse (K:=T*L^4/8) vp bp).neg.div_const (T*v))
  convert H using 1
  field_simp [Tp.ne',vp.ne',bp.ne'];ring
#print axioms actual_quartic_force
#print axioms independent_impulse
#print axioms born_deflection_coefficient
end AdS5CFT4.Moduli.ProbeOrbit
