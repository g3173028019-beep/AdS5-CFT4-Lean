import AdS5CFT4.Gauge.STULongPhysicalBackground
/-! Original five-dimensional boundary metric source reconstructed
from the true Einstein-frame 3D metric and breathing perturbation.
The off-diagonal source is normalized by the actual transverse
length R², not by an arbitrary dual metric source. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set
open scoped Topology
theorem external_metric_ratio_jet(u b:ℝ):
    HasDerivAt (fun ε:ℝ=>Real.exp (-4*ε*b)*(1+ε*u)) (u-4*b) 0:=by
  have E:=(((hasDerivAt_id' (0:ℝ)).const_mul (-4)).mul_const b).exp
  have U:=((hasDerivAt_id' (0:ℝ)).mul_const u).const_add 1
  apply (E.mul U).congr_deriv
  simp <;>ring
theorem transverse_metric_ratio_jet(b:ℝ):
    HasDerivAt (fun ε:ℝ=>Real.exp (2*ε*b)) (2*b) 0:=by
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const b).exp
theorem cross_metric_ratio_jet{R:ℝ}(rp:0<R)(b v:ℝ):
    HasDerivAt (fun ε:ℝ=>Real.exp (-4*(Real.log R+ε*b))*(ε*v)/R^2) (v/R^6) 0:=by
  have E:=((((hasDerivAt_id' (0:ℝ)).mul_const b).const_add (Real.log R)).const_mul (-4)).exp
  apply ((E.mul ((hasDerivAt_id' (0:ℝ)).mul_const v)).div_const (R^2)).congr_deriv
  simp
  rw [show -((4:ℝ)*Real.log R)= -Real.log (R^4) by rw [Real.log_pow];norm_num,Real.exp_neg,Real.exp_log (pow_pos rp 4)]
  field_simp [rp.ne'] <;>ring
def reconstructBoundary(u v w b:ℂ): ℂ × ℂ × ℂ × ℂ := (u-4*b,v,w-4*b,2*b)
theorem zero_metric_source(u v w b:ℂ):
    reconstructBoundary u v w b=(0,0,0,0)↔u=0∧v=0∧w=0∧b=0:=by
  unfold reconstructBoundary
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨A,V0,C,B⟩
    have B0:b=0:= (mul_eq_zero.mp B).resolve_left (by norm_num)
    exact ⟨by simpa [B0] using A,V0,by simpa [B0] using C,B0⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩;norm_num
theorem metric_limit_equivalence(u v w b:ℝ→ℂ):
    (Tendsto (fun r=>u r-4*b r) atTop (𝓝 0)∧
     Tendsto v atTop (𝓝 0)∧
     Tendsto (fun r=>w r-4*b r) atTop (𝓝 0)∧
     Tendsto (fun r=>2*b r) atTop (𝓝 0))↔
    Tendsto u atTop (𝓝 0)∧Tendsto v atTop (𝓝 0)∧Tendsto w atTop (𝓝 0)∧Tendsto b atTop (𝓝 0):=by
  constructor
  · rintro ⟨A,V0,C,B⟩
    have B0:Tendsto b atTop (𝓝 0):=by
      have H:=(tendsto_const_nhds : Tendsto (fun _:ℝ=>(1/2:ℂ)) atTop (𝓝 (1/2))).mul B
      simp only [mul_zero] at H
      apply H.congr'
      filter_upwards [] with r;ring
    have B4:Tendsto (fun r=>(4:ℂ)*b r) atTop (𝓝 0):=by simpa using (tendsto_const_nhds : Tendsto (fun _:ℝ=>(4:ℂ)) atTop (𝓝 4)).mul B0
    have T:Tendsto u atTop (𝓝 0):=by
      apply (show Tendsto (fun r=>(u r-4*b r)+4*b r) atTop (𝓝 0) by simpa using A.add B4).congr'
      filter_upwards [] with r;ring
    have W:Tendsto w atTop (𝓝 0):=by
      apply (show Tendsto (fun r=>(w r-4*b r)+4*b r) atTop (𝓝 0) by simpa using C.add B4).congr'
      filter_upwards [] with r;ring
    exact ⟨T,V0,W,B0⟩
  · rintro ⟨A,V0,C,B⟩
    have B4:Tendsto (fun r=>(4:ℂ)*b r) atTop (𝓝 0):=by simpa using (tendsto_const_nhds : Tendsto (fun _:ℝ=>(4:ℂ)) atTop (𝓝 4)).mul B
    exact ⟨by simpa using A.sub B4,V0,by simpa using C.sub B4,by simpa using (tendsto_const_nhds : Tendsto (fun _:ℝ=>(2:ℂ)) atTop (𝓝 2)).mul B⟩
#print axioms external_metric_ratio_jet
#print axioms cross_metric_ratio_jet
#print axioms metric_limit_equivalence
end AdS5CFT4.Gauge.STULongDual
