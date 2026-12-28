import AdS5CFT4.Gauge.ThermalInstantonShell
import Mathlib.Analysis.Complex.Basic
/-! Actual complex Euclidean IIB axion saddle in the sector
G3=0, fixed imaginary-selfdual Euclidean F5 and its unchanged
metric. Write H=e^φ>0 and C0=χ∞+i a, a=1/gs−1/H. The complex
Euclidean action uses the bilinear (NOT Hermitian) derivative
square, hence the effective real a derivative has minus sign.
No supersymmetry of the thermal state is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalInstanton
open Real Filter Set
open scoped Topology
def phi(h:ℝ):ℝ:=log h
def aVal(gs h:ℝ):ℝ:=1/gs-1/h
def axion(gs χ h:ℝ):ℂ:=(χ:ℂ)+Complex.I*(aVal gs h:ℂ)
theorem scalar_jets {h:ℝ→ℝ}{r u:ℝ}(D:HasDerivAt h u r)(hp:0<h r)(gs:ℝ):
    HasDerivAt (fun r=>phi (h r)) (u/h r) r ∧
    HasDerivAt (fun r=>aVal gs (h r)) (u/(h r)^2) r:=by
  constructor
  · exact D.log hp.ne'
  · have A:=(hasDerivAt_const r (1:ℝ)).div D hp.ne'
    have B:=A.const_sub (1/gs)
    convert B using 1
    · rfl
    · simp [neg_div]
theorem scalar_metric_stress {h:ℝ}(hp:0<h)(u v:ℝ):
    (u/h:ℂ)*(v/h:ℂ)+(exp (2*phi h):ℂ)*(Complex.I*(u/h^2:ℝ))*(Complex.I*(v/h^2:ℝ))=0:=by
  have E:exp (2*phi h)=h^2:=by rw [phi,show 2*log h=log h+log h by ring,exp_add,exp_log hp];ring
  rw [E]
  push_cast
  field_simp [show (h:ℂ)≠0 by exact_mod_cast hp.ne']
  linear_combination (u:ℂ)*(v:ℂ)*Complex.I_sq
theorem all_scalar_stress_rows {h:ℝ}(hp:0<h)(p:Fin 10→ℝ)(i j:Fin 10):
    (p i/h:ℂ)*(p j/h:ℂ)+(exp (2*phi h):ℂ)*(Complex.I*(p i/h^2:ℝ))*(Complex.I*(p j/h^2:ℝ))=0:=
  scalar_metric_stress hp _ _
theorem true_scalar_square {h:ℝ}(hp:0<h)(u weight:ℝ):
    weight/2*((u/h)^2-exp (2*phi h)*(u/h^2)^2)=0:=by
  have E:exp (2*phi h)=h^2:=by rw [phi,show 2*log h=log h+log h by ring,exp_add,exp_log hp];ring
  rw [E]
  field_simp [hp.ne']
  ring
theorem axion_flux_identity {h:ℝ}(hp:0<h)(u w:ℝ):
    w*exp (2*phi h)*(u/h^2)=w*u:=by
  have E:exp (2*phi h)=h^2:=by rw [phi,show 2*log h=log h+log h by ring,exp_add,exp_log hp];ring
  rw [E]
  field_simp [hp.ne']
theorem actual_source_action {gs h:ℝ}(hg:0<gs)(hp:0<h)(χ:ℝ):
    (2*π:ℂ)*(1/(h:ℂ)-Complex.I*axion gs χ h)=2*π/(gs:ℂ)-(2*π:ℂ)*Complex.I*χ:=by
  unfold axion aVal
  push_cast
  field_simp [show (h:ℂ)≠0 by exact_mod_cast hp.ne',show (gs:ℂ)≠0 by exact_mod_cast hg.ne']
  ring_nf
  rw [Complex.I_sq]
  ring
theorem reduced_divergence_jet {w h dh:ℝ→ℝ}{r u v w0 w1:ℝ}
    (W:HasDerivAt w w1 r)(hw:w r=w0)(D:HasDerivAt h u r)
    (U:HasDerivAt dh v r)(hu:dh r=u)(hp:0<h r):
    HasDerivAt (fun x=>w x*dh x/h x)
      ((w1*u+w0*v)/h r-w0*u^2/(h r)^2) r ∧
    HasDerivAt (fun x=>w x*dh x) (w1*u+w0*v) r:=by
  have A:=W.mul U
  rw [hw,hu] at A
  constructor
  · convert A.div D hp.ne' using 1
    change (w1*u+w0*v)/h r-w0*u^2/(h r)^2=((w1*u+w0*v)*h r-(w r*dh r)*u)/(h r)^2
    rw [hw,hu]
    field_simp [hp.ne']
  · exact A
theorem actual_phi_equation_jet {h:ℝ}(hp:0<h)(u v w w1:ℝ):
    ((w1*u+w*v)/h-w*u^2/h^2)+w*exp (2*phi h)*(u/h^2)^2=(w1*u+w*v)/h:=by
  have E:exp (2*phi h)=h^2:=by rw [phi,show 2*log h=log h+log h by ring,exp_add,exp_log hp];ring
  rw [E]
  field_simp [hp.ne']
  ring
#print axioms scalar_jets
#print axioms all_scalar_stress_rows
#print axioms reduced_divergence_jet
#print axioms actual_source_action
end AdS5CFT4.Gauge.ThermalInstanton
