import AdS5CFT4.Gauge.IIBShearGeometry
import AdS5CFT4.Gauge.IIBShearVariation
/-! # The actual generalized shear momentum, reduced at first string order
Order the derivatives before imposing the uncorrected ingoing solution.
V=H³/(r³f) is a solution, not a constant trial shear. The apparent
fourth-order terms generate a finite horizon contribution. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Localization BlackStringWeyl AdS5CFT4.Moduli.Black
def A2 (H r:ℝ):=2*H^8*(-7*H^8+7*H^4*r^4+8*r^8)/r^11
def B2 (H r:ℝ):=8*H^8*(r^4-H^4)*(2*r^4-H^4)/r^10
def C2 (H r:ℝ):=4*H^8*(r^4-H^4)^2/r^9
def kinetic (H r v d:ℝ):=A2 H r*v^2+B2 H r*v*d+C2 H r*d^2
theorem from_curvature {L H r:ℝ} (hL:L≠0) (hr:r≠0) (v d:ℝ):
  (r/L)^3*shear5 (X L H r) (P (lapse L H r) (lapseD L H r) r v d) (Q (lapseD L H r) v)
    (T (lapse L H r) r v) (U (lapse L H r) v)=kinetic H r v d/L^11:=by
  unfold X shear5 P Q T U lapse lapseD kinetic A2 B2 C2;field_simp [hL,hr] <;>ring
def row (f f' r v d:ℝ):=f*d+f'*v+3*f*v/r
theorem einstein_square (f f' r v d:ℝ):
    (P f f' r v d+Q f' v+T f r v)^2=(row f f' r v d)^2/4:=by unfold P Q T row;ring
def v0 (H r:ℝ):= H^3/(r*(r^4-H^4))
def v1 (H r:ℝ):= -H^3*(5*r^4-H^4)/(r^2*(r^4-H^4)^2)
def v2 (H r:ℝ):=2*H^3*(H^8+15*r^8)/(r^3*(r^4-H^4)^3)
def b1 (H r:ℝ):= -16*H^8*(5*H^8-9*H^4*r^4+2*r^8)/r^11
def c1 (H r:ℝ):= -4*H^8*(r^4-H^4)*(r^4-9*H^4)/r^10
theorem lapse_gap {H r:ℝ} (hH:0<H) (hr:H<r):0<r^4-H^4:=sub_pos.mpr (pow_lt_pow_left₀ hr hH.le (by decide))
theorem static_mode {L H r:ℝ} (hL:L≠0) (hH:0<H) (hr:H<r):
    r^3*lapse L H r*(L^2*v0 H r)=H^3 ∧ row (lapse L H r) (lapseD L H r) r (L^2*v0 H r) (L^2*v1 H r)=0:=by
  have a:=(hH.trans hr).ne';have b:=(lapse_gap hH hr).ne'
  constructor <;>simp only [row,lapse,lapseD,v0,v1] <;>field_simp [hL,a,b] <;>ring
def momentum (H r v d e:ℝ):=(2*A2 H r-b1 H r)*v-2*c1 H r*d-2*C2 H r*e
def reducedFlux (H r:ℝ):= -36*H^11*(6*r^4-H^4)/r^12
theorem evaluated {H r:ℝ} (hH:0<H) (hr:H<r):
    momentum H r (v0 H r) (v1 H r) (v2 H r)=reducedFlux H r:=by
  have a:=(hH.trans hr).ne';have b:=(lapse_gap hH hr).ne'
  unfold momentum A2 C2 b1 c1 v0 v1 v2 reducedFlux
  field_simp [a,b] <;>ring
theorem horizon_flux {H:ℝ} (hH:0<H):Filter.Tendsto (fun r=>momentum H r (v0 H r) (v1 H r) (v2 H r))
    (nhdsWithin H (Set.Ioi H)) (nhds (-180*H^3)):=by
  have E:reducedFlux H H= -180*H^3:=by unfold reducedFlux;field_simp [hH.ne'];ring
  rw [←E]
  have c:ContinuousAt (reducedFlux H) H:=by unfold reducedFlux;fun_prop (disch:=positivity)
  exact c.continuousWithinAt.tendsto.congr' (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi H,self_mem_nhdsWithin,fun r hr=>(evaluated hH hr).symm⟩)
#print axioms from_curvature
#print axioms evaluated
end AdS5CFT4.Gauge.IIBShear
