import AdS5CFT4.Moduli.D3DilatonWave
import Mathlib.Analysis.Complex.RealDeriv

/-! Exact scatterer inversion for the full 1+L⁴/r⁴ wave, not an overlap
identification of two approximate ODEs. The Kelvin image of an outer
outgoing wave is ingoing at the horizon and has reversed conserved flux. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb
open Complex Real Filter
open scoped Topology
def invRad(a x:ℝ):ℝ:=a^2/x
def amp(a x:ℝ):ℂ:=((a:ℂ)/(x:ℂ))^4
def kelvin(a:ℝ)(u:ℝ→ℂ)(x:ℝ):=amp a x*u (invRad a x)
def kSlope(a x:ℝ)(u v:ℂ):ℂ:=amp a x/(x:ℂ)*(-4*u-(invRad a x:ℂ)*v)
def kCurv(a x:ℝ)(u v w:ℂ):ℂ:=amp a x/(x:ℂ)^2*(20*u+
  10*(invRad a x:ℂ)*v+(invRad a x:ℂ)^2*w)
def W(x:ℝ)(u du v dv:ℂ):ℂ:=(x:ℂ)^5*(u*dv-du*v)

theorem inversion_residual {a x:ℝ}(ha:0<a)(hx:0<x)(u v w:ℂ):
    rhoRes a x (amp a x*u) (kSlope a x u v) (kCurv a x u v w)=
      amp a x*rhoRes a (invRad a x) u v w :=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  have na:(a:ℂ)≠0:=by exact_mod_cast ha.ne'
  simp only [rhoRes,kSlope,kCurv,amp,invRad,Complex.ofReal_div,Complex.ofReal_pow];field_simp <;>ring

theorem wronskian_inversion {a x:ℝ}(ha:0<a)(hx:0<x)(u du v dv:ℂ):
    W x (amp a x*u) (kSlope a x u du) (amp a x*v) (kSlope a x v dv)=
    -W (invRad a x) u du v dv :=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  simp only [W,kSlope,amp,invRad,Complex.ofReal_div,Complex.ofReal_pow];field_simp <;>ring

theorem inverse_jet {a x:ℝ}(hx:0<x):
    HasDerivAt (invRad a) (-invRad a x/x) x :=by
  have d:= (hasDerivAt_const x (a^2)).div (hasDerivAt_id x) hx.ne'
  change HasDerivAt (fun y:ℝ↦a^2/y) _ x
  convert d using 1 <;> first | rfl | (simp [invRad,Pi.div_apply];field_simp <;> ring)

theorem amp_jet {a x:ℝ}(hx:0<x):HasDerivAt (amp a) (-4*amp a x/(x:ℂ)) x :=by
  have d:=(((hasDerivAt_const x a).div (hasDerivAt_id x) hx.ne').fun_pow 4).ofReal_comp
  have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  convert d using 1
  · funext t;simp [amp,Pi.div_apply]
  · simp [amp,Pi.div_apply];field_simp <;>ring

theorem kelvin_jet {a x:ℝ}(hx:0<x)(f:ℝ→ℂ){v:ℂ}(h:HasDerivAt f v (invRad a x)):
    HasDerivAt (kelvin a f) (kSlope a x (f (invRad a x)) v) x :=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  have h':= h.scomp x (inverse_jet (a:=a) hx)
  convert (amp_jet (a:=a) hx).fun_mul h' using 1
  · rfl
  · simp only [kSlope,Function.comp_apply,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_neg];ring

theorem kelvin_second {a x:ℝ}(hx:0<x)(u v:ℝ→ℂ){w:ℂ}
    (h:HasDerivAt u (v (invRad a x)) (invRad a x))(j:HasDerivAt v w (invRad a x)):
    HasDerivAt (fun z↦kSlope a z (u (invRad a z)) (v (invRad a z)))
      (kCurv a x (u (invRad a x)) (v (invRad a x)) w) x :=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  have rad:=inverse_jet (a:=a) hx
  have U:=h.scomp x rad;have V:=j.scomp x rad
  have Xd:HasDerivAt (fun y:ℝ↦(y:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
  have iw:=Xd.inv nx
  have pref:=(amp_jet (a:=a) hx).fun_mul iw
  have inside:=(U.const_mul (-4:ℂ)).fun_sub (rad.ofReal_comp.fun_mul V)
  convert pref.fun_mul inside using 1
  · funext z;simp [kSlope,div_eq_mul_inv,Pi.inv_apply,Function.comp_def]
  · simp only [Pi.inv_apply,Function.comp_apply,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_neg]
    unfold kCurv;field_simp <;>ring

#print axioms wronskian_inversion
#print axioms inversion_residual
#print axioms kelvin_second
end AdS5CFT4.Moduli.Absorb
