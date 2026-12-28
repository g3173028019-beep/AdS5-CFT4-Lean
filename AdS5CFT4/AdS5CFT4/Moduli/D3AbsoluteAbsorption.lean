import AdS5CFT4.Moduli.D3Transmission
import AdS5CFT4.Moduli.D3PlanePolarFrame
import AdS5CFT4.Moduli.D3DilatonPhaseSpace
import AdS5CFT4.Moduli.D3Flux

/-! The absolute, low-energy dilaton absorption cross section:
the actual ingoing s-wave current integrated on the transverse S⁵
divided by the incoming unit plane-wave current. No fitted optical
prefactor or Bessel matching coefficient. The weak U(N) two-gluon
density uses independent matrix/polarization counting. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb
open Complex Real Filter Set MeasureTheory
open scoped Topology
def current (u du:ℂ):ℂ:=(star u*du-star du*u)/(2*I)
def incident(ω r:ℝ):ℂ:=Outer.osc (ω*r)
theorem plane_current(ω r:ℝ):current (incident ω r) (deriv (incident ω) r)=ω:=by
  have rr:HasDerivAt (fun y:ℝ↦ω*y) ω r:=by simpa using (hasDerivAt_id r).const_mul ω
  have e:=(Outer.osc_der (ω*r)).scomp r rr
  have u:star (incident ω r)*incident ω r=1:=by
    change (starRingEnd ℂ) (Outer.osc (ω*r))*Outer.osc (ω*r)=1
    rw [mul_comm,Complex.mul_conj',Outer.osc_norm];norm_num
  change current (incident ω r) (deriv (Outer.osc ∘ (fun y:ℝ↦ω*y)) r)=ω
  rw [e.deriv,Complex.real_smul];change current (incident ω r) ((ω:ℂ)*(I*incident ω r))=ω
  unfold current;field_simp
  simp [star_mul',Complex.star_def] at *;linear_combination (norm:=ring_nf) 2*(ω:ℂ)*I*u
def radialFlux (a ω r:ℝ):ℂ:=(r:ℂ)^5*current (Outer.field a (ω*r))
    (deriv (fun y:ℝ↦Outer.field a (ω*y)) r)
theorem radial_current {r ω:ℝ}(hr:0<r)(hw:0<ω)(a:ℝ):radialFlux a ω r=1/(ω:ℂ)^4 :=by
  have z:(ω:ℂ)≠0:=by exact_mod_cast hw.ne'
  have y:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  have p:0<ω*r:=mul_pos hw hr
  have rr:HasDerivAt (fun y:ℝ↦ω*y) ω r:=by simpa using (hasDerivAt_id r).const_mul ω
  have e:=(Outer.physical_field a p).scomp r rr
  have flux:=Outer.absolute_current a p
  unfold radialFlux;rw [show (fun y:ℝ↦Outer.field a (ω*y))=Outer.field a ∘ (fun y:ℝ↦ω*y) from rfl,e.deriv,Complex.real_smul]
  simp only [current,W,Complex.ofReal_mul] at *;simp [star_mul',Complex.star_def] at *
  field_simp;linear_combination (norm:=ring_nf) flux

def cross (L r ω:ℝ):ℝ:=
  (∫_ : FiveSphere,(radialFlux (ω*L) ω r).re *
    ‖Near.scaledW Plane.projected Jost.freeData (ω*r)/(2*I)‖^2 * Outer.prob (ω*L) ∂sphereMeasure)/
    (current (incident ω r) (deriv (incident ω) r)).re

theorem true_cross {ω r:ℝ}(hw:0<ω)(hr:0<r)(L:ℝ):
    cross L r ω=32*π^2/ω^5*Outer.prob (ω*L) :=by
  rw [cross,plane_current,radial_current hr hw,Plane.plane_flux_weight (mul_pos hw hr)]
  simp only [integral_const,smul_eq_mul,fiveSphere_area,Complex.ofReal_re]
  have cast: (1/(ω:ℂ)^4).re=1/ω^4:=by rw [←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_div,Complex.ofReal_re]
  rw [cast];field_simp <;>ring

theorem classical_cross {L r:ℝ}(hL:0<L)(hr:0<r):
    Tendsto (fun ω:ℝ↦cross L r ω/ω^3) (𝓝[>] 0) (𝓝 (π^4*L^8/8)) :=by
  have rate:Tendsto (fun ω:ℝ↦ω*L) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_id.mul_const L : Tendsto _ (𝓝 (0:ℝ)) _).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with w hw using (mul_pos hw hL)
  have raw:=(Outer.absorption_probability.comp rate).const_mul (32*π^2*L^8)
  rw [show 32*π^2*L^8*(π^2/256)=π^4*L^8/8 by ring] at raw
  apply raw.congr'; filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with w hw
  change 32*π^2*L^8*(Outer.prob (w*L)/(w*L)^8)=cross L r w/w^3
  rw [true_cross hw hr];have nw:w≠0:=(show 0<w from hw).ne'
  field_simp <;>ring

theorem independent_match {L r gs α κ:ℝ}(N:ℕ)(hL:0<L)(hr:0<r)(hg:0<gs)
    (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:2*κ^2=(2*π)^7*gs^2*α^4):
    Tendsto (fun ω:ℝ↦cross L r ω/ω^3) (𝓝[>] 0) (𝓝 ((N:ℝ)^2*κ^2/(32*π))) :=by
  have q:=(quantized_flux_iff_charge hg hr 1 (L^4) N).mp quantized
  have coef:π^4*L^8/8=(N:ℝ)^2*κ^2/(32*π):=by
    have k:κ^2=64*π^7*gs^2*α^4:=by linear_combination (norm:=ring_nf) (1/2)*iib
    rw [show L^8=(L^4)^2 by ring,q,k];field_simp <;> ring
  rw [←coef];exact classical_cross hL hr

theorem two_gluon_vs_bulk {L r gs α κ a b:ℝ}(N:ℕ)(hL:0<L)(hr:0<r)(hg:0<gs)
    (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:2*κ^2=(2*π)^7*gs^2*α^4)(ha:0<a)(hab:a<b)(n:Space)(e:Fin 2→Space)
    (unit:sd n n=1)(perp:∀s,sd n (e s)=0)(gram:∀s t,sd (e s) (e t)=if s=t then 1 else 0):
    Tendsto (fun ω:ℝ↦(cross L r ω-
      1/(2*ω)*(1/2)*(bin a b/(b-a))*allPolarizations (N^2) κ ω n e)/ω^3) (𝓝[>] 0) (𝓝 0) :=by
  have h:=(independent_match N hL hr hg quantized iib).sub_const ((N:ℝ)^2*κ^2/(32*π))
  rw [sub_self] at h;apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with w hw
  rw [weak_cross_section ha hab hw (N^2) κ n e unit perp gram];push_cast
  have w0:w≠0:=(show 0<w from hw).ne'
  field_simp <;> ring

#print axioms classical_cross
#print axioms independent_match
#print axioms two_gluon_vs_bulk
end AdS5CFT4.Moduli.Absorb
