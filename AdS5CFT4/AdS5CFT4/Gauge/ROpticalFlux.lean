import AdS5CFT4.Gauge.ROpticalTransform
import AdS5CFT4.Gauge.RDiffusionPhysical

/-! # Original five-dimensional Maxwell current for compact EF optical fields
At k=0 the transverse equation is ∂r J^z=s√−gF^vz/g₅² with
J^z=−√−gF^rz/g₅². Derive it on the original black metric from the compact
EF equation, without a model for the boundary response or a membrane input. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics
open Complex Filter Set AdS5CFT4.Moduli.Black
open scoped Topology

def compactFlux (l x A B:ℂ):=((1-x^4)*B-l*A)/x
def spatialA (H:ℝ) (A:ℝ→ℂ) (r:ℝ):=A (H/r)
def canonical (L H g2:ℝ) (l:ℂ) (A:ℝ→ℂ) (r:ℝ) (i j:Ix):=
  RCurrent.density L g2 r (lapse L H r) 0 (deriv (spatialA H A) r) (RDiff.sDim L H l*spatialA H A r) i j
def opticalJ (L H g2:ℝ) (l:ℂ) (A:ℝ→ℂ) (r:ℝ):= -canonical L H g2 l A r .r (.x 0)
def scaleJ (L H g2:ℝ):ℂ:=(H:ℂ)^2/((L:ℂ)^3*(g2:ℂ))

private theorem xr (H:ℝ) {r:ℝ} (hp:0<r):HasDerivAt (fun t:ℝ=>H/t) (-H/r^2) r:=by
  apply ((hasDerivAt_const r H).fun_div (hasDerivAt_id' r) hp.ne').congr_deriv;ring

theorem canonical_values {L H g2 r:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) (hr:0<r) {A:ℝ→ℂ} {B l:ℂ}
    (d:HasDerivAt A B (H/r)):
    opticalJ L H g2 l A r=scaleJ L H g2*compactFlux l (H/r:ℝ) (A (H/r)) B ∧
    canonical L H g2 l A r .v (.x 0)= -((H:ℂ)/((r:ℂ)*L*g2))*B:=by
  let Z:=deriv (spatialA H A) r
  let e:=RDiff.sDim L H l*spatialA H A r
  have J:=RCurrent.maxwell_rows hL hr g2 (lapse L H r) 0 Z e
  change -RCurrent.density L g2 r _ 0 Z e .r (.x 0)=_ ∧ RCurrent.density L g2 r _ 0 Z e .v (.x 0)=_
  rw [J.2.1,J.2.2]
  have dz:Z=(-H/r^2)•B:=(d.scomp r (xr H hr)).deriv
  rw [dz];unfold e spatialA scaleJ compactFlux RDiff.sDim lapse;simp only [Complex.real_smul];push_cast
  constructor <;> field_simp [ofReal_ne_zero.mpr hr.ne',ofReal_ne_zero.mpr hH.ne',ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr hg.ne'] <;> ring

theorem compact_flux_der {l:ℂ} {x:ℝ} (nx:x≠0) {A B:ℝ→ℂ} {D:ℂ}
    (da:HasDerivAt A (B x) x) (db:HasDerivAt B D x) (eqn:ode l x (A x) (B x) D=0):
    HasDerivAt (fun t:ℝ=>compactFlux l t (A t) (B t)) (l*B x/(x:ℂ)) x := by
  have X:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 x:=(hasDerivAt_id' x).ofReal_comp
  apply (((((hasDerivAt_const x (1:ℂ)).sub (X.pow 4)).mul db).sub (da.const_mul l)).fun_div X (ofReal_ne_zero.mpr nx)).congr_deriv
  unfold ode at eqn;simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply];field_simp [ofReal_ne_zero.mpr nx];linear_combination eqn

theorem original_equation {L H g2 r:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) (hr:0<r) {l:ℂ} {A B D:ℝ→ℂ}
    (da:∀x:ℝ,0<x→HasDerivAt A (B x) x) (db:HasDerivAt B (D (H/r)) (H/r))
    (eqn:ode l (H/r:ℝ) (A (H/r)) (B (H/r)) (D (H/r))=0):
    HasDerivAt (opticalJ L H g2 l A) (RDiff.sDim L H l*canonical L H g2 l A r .v (.x 0)) r:=by
  have hx:=div_pos hH hr
  have ca:=canonical_values hL hH hg hr (da _ hx) (l:=l)
  have q:=compact_flux_der hx.ne' (da _ hx) db eqn
  have eq:opticalJ L H g2 l A =ᶠ[𝓝 r] fun u:ℝ=>scaleJ L H g2*compactFlux l (H/u:ℝ) (A (H/u)) (B (H/u)):=by
    filter_upwards [eventually_gt_nhds hr] with t ht;exact (canonical_values hL hH hg ht (da _ (div_pos hH ht))).1
  apply (((q.scomp r (xr H hr)).const_mul (scaleJ L H g2)).congr_of_eventuallyEq eq).congr_deriv
  rw [ca.2];unfold scaleJ RDiff.sDim;simp only [Complex.real_smul];push_cast
  field_simp [ofReal_ne_zero.mpr hr.ne',ofReal_ne_zero.mpr hH.ne',ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr hg.ne'] <;> ring
#print axioms original_equation
end AdS5CFT4.Gauge.ROptics
