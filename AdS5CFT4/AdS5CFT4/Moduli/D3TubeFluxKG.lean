import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.D3TubeFluxKG
open Finset Filter Set
open scoped Topology BigOperators
abbrev X:=Fin 4→ℝ
abbrev Field:=ℝ→X→ℝ
def spatial (f:X→ℝ)(i:Fin 4)(x:X):ℝ:=deriv (fun t=>f (Function.update x i t)) (x i)
def lap4 (f:X→ℝ)(x:X):ℝ:=∑i:Fin 4,spatial (spatial f i) i x
lemma spatial_scale(c:ℝ)(f:X→ℝ)(i:Fin 4):spatial (fun x=>c*f x) i=fun x=>c*spatial f i x:=by
  funext x;unfold spatial;rw [deriv_const_mul_field]
theorem actual_lap_scale(c:ℝ)(f:X→ℝ)(x:X):lap4 (fun y=>c*f y) x=c*lap4 f x:=by
  unfold lap4;simp_rw [spatial_scale,←mul_sum]
def dr(H:Field)(z:ℝ)(x:X):ℝ:=deriv (fun t=>H t x) z
abbrev drr(H:Field):Field:=dr (dr H)
def flatLap(H:Field)(z:ℝ)(x:X):ℝ:=drr H z x+dr H z x/z+lap4 (H z) x
def tube(H:Field)(z:ℝ)(x:X):ℝ:=-z*dr H z x
def phi(H:Field)(z:ℝ)(x:X):ℝ:= -(z^2)*dr H z x
theorem phi_actual_flux(H:Field)(z:ℝ)(x:X):phi H z x=z*tube H z x:=by unfold phi tube;ring
theorem actual_phi_jet(H:Field)(x:X)(z:ℝ)
    (hu:HasDerivAt (fun t=>dr H t x) (drr H z x) z):
    HasDerivAt (fun t=>phi H t x) (-2*z*dr H z x-z^2*drr H z x) z:=by
  unfold phi;apply (((hasDerivAt_pow 2 z).neg).mul hu).congr_deriv
  norm_num;ring
theorem actual_phi_second(H:Field)(x:X){z:ℝ}(zp:0<z)(w:ℝ)
    (hu:∀t:ℝ,0<t→HasDerivAt (fun r=>dr H r x) (drr H t x) t)
    (hv:HasDerivAt (fun r=>drr H r x) w z):
    HasDerivAt (fun r=>dr (phi H) r x) (-2*dr H z x-4*z*drr H z x-z^2*w) z:=by
  have E:(fun t=>dr (phi H) t x)=ᶠ[𝓝 z] fun t=>-2*t*dr H t x-t^2*drr H t x:=by
    filter_upwards [Ioi_mem_nhds zp] with t ht
    exact (actual_phi_jet H x t (hu t ht)).deriv
  have U:=((hasDerivAt_id' z).const_mul (-2)).mul (hu z zp)
  have V:=(hasDerivAt_pow 2 z).mul hv
  have K:HasDerivAt (fun t=>-2*t*dr H t x-t^2*drr H t x) (-2*dr H z x-4*z*drr H z x-z^2*w) z:=by
    convert U.sub V using 1 <;>first | (funext t;ring) | ring
  exact K.congr_of_eventuallyEq E
theorem actual_flat_jet(H:Field)(x:X){z:ℝ}(zp:0<z)(w:ℝ)
    (hu:HasDerivAt (fun t=>dr H t x) (drr H z x) z)
    (hv:HasDerivAt (fun t=>drr H t x) w z)
    (hl:HasDerivAt (fun t=>lap4 (H t) x) (lap4 (dr H z) x) z):
    HasDerivAt (fun t=>flatLap H t x) (w+drr H z x/z-dr H z x/z^2+lap4 (dr H z) x) z:=by
  unfold flatLap
  apply ((hv.add (hu.div (hasDerivAt_id' z) zp.ne')).add hl).congr_deriv
  field_simp [zp.ne'];ring
def kg(H:Field)(z:ℝ)(x:X):ℝ:=z^2*(drr H z x+lap4 (H z) x)-3*z*dr H z x+3*H z x
/-- Mixed commuting derivative and ordinary source-free flat6
cylindrical harmonic equation are explicit geometric inputs. -/
theorem actual_intertwiner(H:Field)(x:X){z:ℝ}(zp:0<z)(w:ℝ)
    (hu:∀t:ℝ,0<t→HasDerivAt (fun r=>dr H r x) (drr H t x) t)
    (hv:HasDerivAt (fun r=>drr H r x) w z)
    (hl:HasDerivAt (fun t=>lap4 (H t) x) (lap4 (dr H z) x) z):
    kg (phi H) z x= -z^4*dr (flatLap H) z x:=by
  have E:drr (phi H) z x= -2*dr H z x-4*z*drr H z x-z^2*w:=(actual_phi_second H x zp w hu hv).deriv
  have V:dr (phi H) z x= -2*z*dr H z x-z^2*drr H z x:=(actual_phi_jet H x z (hu z zp)).deriv
  have D:dr (flatLap H) z x=w+drr H z x/z-dr H z x/z^2+lap4 (dr H z) x:=(actual_flat_jet H x zp w (hu z zp) hv hl).deriv
  have S:lap4 (phi H z) x= -(z^2)*lap4 (dr H z) x:=actual_lap_scale _ _ _
  unfold kg;rw [E,V,D,S];unfold phi;field_simp [zp.ne'];ring
theorem physical_tube_KG(H:Field)(x:X){z:ℝ}(zp:0<z)(w:ℝ)
    (hu:∀t:ℝ,0<t→HasDerivAt (fun r=>dr H r x) (drr H t x) t)
    (hv:HasDerivAt (fun r=>drr H r x) w z)
    (hl:HasDerivAt (fun t=>lap4 (H t) x) (lap4 (dr H z) x) z)
    (harm:(fun t=>flatLap H t x)=ᶠ[𝓝 z] fun _=>0):kg (phi H) z x=0:=by
  rw [actual_intertwiner H x zp w hu hv hl]
  unfold dr;rw [harm.deriv_eq,deriv_const];ring
/-- Original auxiliary AdS5 Euclidean density L⁵/z⁵ and inverse
z²/L². a=Φ′, b=Φ″, c=Δ₄Φ; m²=−3/L². -/
theorem actual_metric_row{L z:ℝ}(Lp:0<L)(zp:0<z)(v a b c:ℝ):
    L^2*((z^5/L^5)*(L^3/z^3*(b+c)-3*L^3/z^4*a)+3/L^2*v)=z^2*(b+c)-3*z*a+3*v:=by
  field_simp [Lp.ne',zp.ne'] <;> ring
#print axioms actual_lap_scale
#print axioms actual_intertwiner
#print axioms physical_tube_KG
#print axioms actual_metric_row
end AdS5CFT4.Moduli.D3TubeFluxKG
