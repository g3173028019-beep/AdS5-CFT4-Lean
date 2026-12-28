import AdS5CFT4.Gauge.StrainBoundary
import AdS5CFT4.Gauge.DilatonRampHorizon
import AdS5CFT4.Gauge.HotShearAction
/-! Actual classical gravitational tensor response to a homogeneous
slow shear strain φ_0(v)=εv. The original HotShear diagonal metric
and fibre Einstein equations are reused, not a scalar assumption:
in this exact tensor ansatz the anisotropic Einstein difference is
the same divergence operator as the independently solved ramp.
The base Einstein quadratic term explicitly measures the necessity
of O(ε²) heating backreaction. -/
noncomputable section
namespace AdS5CFT4.Gauge.Strain
open Real Filter AdS5CFT4.Gauge AdS5CFT4.Moduli
open scoped Topology BigOperators
def rampJet(H ε v r:ℝ):HotShear.Jet:=
    ⟨r,1,Black.lapse 1 H r,Black.lapseD 1 H r,DilatonRamp.field H ε v r,ε,
      ε*DilatonRamp.V H r,0,ε*deriv (DilatonRamp.V H) r⟩
theorem actual_radial_deriv {H r:ℝ}(hp:0<H)(rp:0<r):DifferentiableAt ℝ (DilatonRamp.V H) r:=by
  unfold DilatonRamp.V
  fun_prop (disch:=positivity)
theorem actual_ramp_jet {H r:ℝ}(hp:0<H)(rp:0<r)(ε v:ℝ):
    (rampJet H ε v r).v1=deriv (fun t=>DilatonRamp.field H ε t r) v∧
    (rampJet H ε v r).r1=deriv (DilatonRamp.field H ε v) r∧
    (rampJet H ε v r).rr2=deriv (fun u=>deriv (DilatonRamp.field H ε v) u) r∧
    (rampJet H ε v r).vr2=deriv (fun t=>deriv (DilatonRamp.field H ε t) r) v:=by
  have D:∀u>0,deriv (DilatonRamp.field H ε v) u=ε*DilatonRamp.V H u:=
    fun u hu=>(DilatonRamp.actual_field_derivatives hp hu ε v).2.deriv
  have C:HasDerivAt (fun u=>deriv (DilatonRamp.field H ε v) u) (ε*deriv (DilatonRamp.V H) r) r:=by
    exact ((actual_radial_deriv hp rp).hasDerivAt.const_mul ε).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds rp] with u hu
      exact D u hu)
  have E:(fun t=>deriv (DilatonRamp.field H ε t) r)=(fun _=>ε*DilatonRamp.V H r):=
    funext (fun t=>(DilatonRamp.actual_field_derivatives hp rp ε t).2.deriv)
  unfold rampJet
  rw [(DilatonRamp.actual_field_derivatives hp rp ε v).1.deriv,D r rp,C.deriv,E,deriv_const]
  exact ⟨rfl,rfl,rfl,rfl⟩
theorem true_ramp_einstein_difference {H r:ℝ}(hp:0<H)(rp:0<r)(ε v:ℝ):
    HotShear.wave (rampJet H ε v r)=0∧
    HotShear.fibreRic (rampJet H ε v r) 0-HotShear.fibreRic (rampJet H ε v r) 1=0:=by
  have E:HasDerivAt (fun u=>u^3*(1+Black.lapse 1 H u*DilatonRamp.V H u))
      (3*r^2*(1+Black.lapse 1 H r*DilatonRamp.V H r)+r^3*(Black.lapseD 1 H r*DilatonRamp.V H r+
        Black.lapse 1 H r*deriv (DilatonRamp.V H) r)) r:=by
    have T:=((Black.lapse_derivative 1 H rp).fun_mul (actual_radial_deriv hp rp).hasDerivAt).const_add 1
    convert ((hasDerivAt_pow 3 r).fun_mul T) using 1 <;>norm_num
  have C:HasDerivAt (fun u=>u^3*(1+Black.lapse 1 H u*DilatonRamp.V H u)) 0 r:=by
    exact (hasDerivAt_const r (H^3)).congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds rp] with u hu; exact DilatonRamp.actual_flux_factor hp hu)
  have Q:=E.unique C
  have W:HotShear.wave (rampJet H ε v r)=0:=by
    have F:r^3*HotShear.wave (rampJet H ε v r)=ε*(3*r^2*(1+Black.lapse 1 H r*DilatonRamp.V H r)+r^3*(Black.lapseD 1 H r*DilatonRamp.V H r+Black.lapse 1 H r*deriv (DilatonRamp.V H) r)):=by
      unfold HotShear.wave rampJet
      field_simp [rp.ne'] <;>ring
    rw [Q,mul_zero] at F
    exact (mul_eq_zero.mp F).resolve_left (pow_ne_zero _ rp.ne')
  exact ⟨W,by rw [HotShear.fibre_anisotropy _ (by norm_num [rampJet]) rp,W,neg_zero]⟩
def canonical(H G ε v r:ℝ):ℝ:= -deriv (fun p=>HotShear.lorentzDensity G {rampJet H ε v r with r1:=p}) (ε*DilatonRamp.V H r)
theorem actual_tensor_momentum {H r G:ℝ}(hp:0<H)(rp:0<r)(ε v:ℝ):
    canonical H G ε v r=H^3*ε/(16*π*G):=by
  unfold canonical
  rw [HotShear.physical_momentum G _ (by norm_num [rampJet]) rp]
  norm_num [HotShear.area,rampJet]
  have Q:=DilatonRamp.actual_flux_factor hp rp
  calc
    _=ε*(r^3*(1+Black.lapse 1 H r*DilatonRamp.V H r))/(16*π*G):=by ring
    _=_:=by rw [show Black.lapse 1 H r=Vaidya.f 1 (H^4) r by rfl,Q];ring
theorem actual_tensor_response {H G:ℝ}(hp:0<H)(gp:0<G)(ε v:ℝ):
    Tendsto (fun r=> -canonical H G ε v r) atTop (𝓝 (-HotShear.viscosity 1 H G*ε)):=by
  rw [HotShear.viscosity_value (by norm_num :0<(1:ℝ)) hp gp]
  unfold HotShear.area
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  rw [actual_tensor_momentum hp rp]
  ring
theorem base_second_gradient_obstruction {H r:ℝ}(hp:0<H)(rp:0<r)(ε v:ℝ):
    -(HotShear.lastGamma (rampJet H ε v r) Black.Ix.v Black.Ix.v-
      HotShear.lastGamma (HotShear.unshape (rampJet H ε v r)) Black.Ix.v Black.Ix.v)= -ε^2/2:=by
  have E:=HotShear.base_quadratic (rampJet H ε v r) (by norm_num [rampJet]) rp 0 0
  simpa [HotShear.base,rampJet,pow_two] using E
theorem boundary_tensor_pairing(β ε E P η:ℝ):
    (∑i:Sp,stress β ε E P η i.succ i.succ*(σ i*spaceG β i))/2= -η*ε:=by
  unfold stress
  norm_num [spaceG,σ,HotShear.σ,Fin.sum_univ_succ]
  field_simp [exp_ne_zero]
  <;>ring
#print axioms actual_ramp_jet
#print axioms true_ramp_einstein_difference
#print axioms actual_tensor_momentum
#print axioms base_second_gradient_obstruction
end AdS5CFT4.Gauge.Strain
