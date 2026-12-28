import AdS5CFT4.Gauge.LightconeGaussODE
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Actual lightlike Maxwell ingoing solution on 0≤u<1, including
Lorentzian powers at the future horizon and the regular Gauss series
with z=(1-u)/2. Derived intertwiners retain both derivatives, not merely
a named special-function ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.Lightcone
open Complex Filter Set
open scoped Topology

def leftExp(w:ℝ):ℂ:= -I*(w:ℂ)/2
def rightExp(w:ℝ):ℂ:= -(w:ℂ)/2
def prefactor(w u:ℝ):ℂ:=Complex.exp (leftExp w*(Real.log (1-u):ℂ)+rightExp w*(Real.log (1+u):ℂ))
def logD(w:ℝ)(u:ℂ):ℂ:= -leftExp w/(1-u)+rightExp w/(1+u)
def logDD(w:ℝ)(u:ℂ):ℂ:= -leftExp w/(1-u)^2-rightExp w/(1+u)^2
def zc(u:ℂ):ℂ:=(1-u)/2
def f(u:ℂ):ℂ:=1-u^2

theorem prefactor_jet(w:ℝ){u:ℝ}(p:-1<u)(q:u<1):
    HasDerivAt (prefactor w) (prefactor w u*logD w u) u:=by
  have A:0<1-u:=sub_pos.mpr q
  have B:0<1+u:=by linarith
  have U:=hasDerivAt_id' u
  have C:=((U.const_sub 1).log A.ne').ofReal_comp
  have D:=((U.const_add 1).log B.ne').ofReal_comp
  apply (((C.const_mul (leftExp w)).fun_add (D.const_mul (rightExp w))).cexp).congr_deriv
  unfold prefactor logD
  push_cast
  simp <;> ring

theorem logD_jet(w:ℝ){u:ℝ}(p:-1<u)(q:u<1):
    HasDerivAt (fun u:ℝ=>logD w u) (logDD w u) u:=by
  have X:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  have A:(1-(u:ℂ))≠0:=by exact_mod_cast (sub_pos.mpr q).ne'
  have B:(1+(u:ℂ))≠0:=by exact_mod_cast (show 0<1+u by linarith).ne'
  unfold logD logDD
  have C:=((hasDerivAt_const u (-leftExp w)).fun_div (X.const_sub 1) A)
  have D:=((hasDerivAt_const u (rightExp w)).fun_div (X.const_add 1) B)
  apply (C.fun_add D).congr_deriv
  simp;ring

theorem zc_jet(u:ℝ):HasDerivAt (fun u:ℝ=>zc u) (-1/2) u:=by
  unfold zc
  convert (((hasDerivAt_id' u).ofReal_comp.const_sub (1:ℂ)).div_const 2) using 1 <;>simp

theorem zc_inside {u:ℝ}(p:-1<u)(q:u<1):‖zc (u:ℂ)‖<1:=by
  unfold zc
  rw [show (1-(u:ℂ))/2=((1-u)/2:ℝ) by push_cast;ring,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith:0<(1-u)/2)]
  linarith

def mode(w u:ℝ):ℂ:=prefactor w u*gauss w (zc u)
def first(w u:ℝ):ℂ:=prefactor w u*(logD w u*gauss w (zc u)-gaussD w (zc u)/2)
def second(w u:ℝ):ℂ:=prefactor w u*((logD w u^2+logDD w u)*gauss w (zc u)-
  logD w u*gaussD w (zc u)+gaussDD w (zc u)/4)

theorem mode_jet {w u:ℝ}(wp:0<w)(p:-1<u)(q:u<1):
    HasDerivAt (mode w) (first w u) u ∧ HasDerivAt (first w) (second w u) u:=by
  obtain ⟨G,D,_⟩:=actual_gauss wp (zc_inside p q)
  have Y0:HasDerivAt (fun u:ℝ=>gauss w (zc u)) (gaussD w (zc u)*(-1/2)) u:=
    G.comp (h:=fun u:ℝ=>zc u) u (zc_jet u)
  have Y:=Y0.congr_deriv (show gaussD w (zc u)*(-1/2)= -gaussD w (zc u)/2 by ring)
  have E0:HasDerivAt (fun u:ℝ=>gaussD w (zc u)) (gaussDD w (zc u)*(-1/2)) u:=
    D.comp (h:=fun u:ℝ=>zc u) u (zc_jet u)
  have E:=E0.congr_deriv (show gaussDD w (zc u)*(-1/2)= -gaussDD w (zc u)/2 by ring)
  have P:=prefactor_jet w p q
  have L:=logD_jet w p q
  constructor
  · unfold mode first
    apply (P.fun_mul Y).congr_deriv
    ring
  · unfold first second
    apply (P.fun_mul ((L.fun_mul Y).fun_sub (E.div_const 2))).congr_deriv
    ring

theorem intertwiner(w:ℝ){u:ℂ}(hp:1-u≠0)(hq:1+u≠0)(Y D DD:ℂ):
    f u^2*((logD w u^2+logDD w u)*Y-logD w u*D+DD/4)-
      2*u*f u*(logD w u*Y-D/2)+(w:ℂ)^2*u*Y=
      f u*(zc u*(1-zc u)*DD+(c w-(a w+b w+1)*zc u)*D-a w*b w*Y):=by
  unfold f logD logDD zc a b c leftExp rightExp
  field_simp [hp,hq]
  ring_nf
  simp [Complex.I_sq] <;>ring

theorem original_lightlike_ode {w u:ℝ}(wp:0<w)(p:-1<u)(q:u<1):
    f (u:ℂ)^2*second w u-2*(u:ℂ)*f (u:ℂ)*first w u+(w:ℂ)^2*(u:ℂ)*mode w u=0:=by
  have A:(1-(u:ℂ))≠0:=by exact_mod_cast (sub_pos.mpr q).ne'
  have B:(1+(u:ℂ))≠0:=by exact_mod_cast (show 0<1+u by linarith).ne'
  obtain ⟨_,_,E⟩:=actual_gauss wp (zc_inside p q)
  unfold mode first second
  rw [show f (u:ℂ)^2*(prefactor w u*((logD w u^2+logDD w u)*gauss w (zc u)-
      logD w u*gaussD w (zc u)+gaussDD w (zc u)/4))-
    2*(u:ℂ)*f (u:ℂ)*(prefactor w u*(logD w u*gauss w (zc u)-gaussD w (zc u)/2))+
    (w:ℂ)^2*(u:ℂ)*(prefactor w u*gauss w (zc u))=
    prefactor w u*(f (u:ℂ)^2*((logD w u^2+logDD w u)*gauss w (zc u)-
      logD w u*gaussD w (zc u)+gaussDD w (zc u)/4)-
    2*(u:ℂ)*f (u:ℂ)*(logD w u*gauss w (zc u)-gaussD w (zc u)/2)+
    (w:ℂ)^2*(u:ℂ)*gauss w (zc u)) by ring,
    intertwiner w A B,E,mul_zero,mul_zero]

theorem prefactor_norm(w u:ℝ):Complex.normSq (prefactor w u)=Real.exp (-w*Real.log (1+u)):=by
  rw [←Complex.sq_norm,prefactor,Complex.norm_exp]
  rw [←Real.exp_natCast_mul]
  norm_num [leftExp,rightExp,Complex.mul_re,Complex.div_re,Complex.div_im]
  congr 1
  ring

theorem incoming_regular {w:ℝ}(wp:0<w):
    Tendsto (fun u:ℝ=>gauss w (zc u)) (𝓝[<] 1) (𝓝 1):=by
  have E:zc (1:ℂ)=0:=by norm_num [zc]
  have H:=((actual_gauss wp (show ‖(0:ℂ)‖<1 by norm_num)).1).continuousAt.tendsto
  have Z:Continuous (fun u:ℝ=>zc (u:ℂ)):=by unfold zc;fun_prop
  have V:Tendsto (fun u:ℝ=>zc (u:ℂ)) (𝓝[<] 1) (𝓝 (0:ℂ)):=by
    simpa only [Complex.ofReal_one,E] using (Z.tendsto 1).mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def,gauss_at_horizon] using H.comp V

#print axioms mode_jet
#print axioms original_lightlike_ode
#print axioms prefactor_norm
end AdS5CFT4.Gauge.Lightcone
