import AdS5CFT4.Gauge.CoulombDiskJostSource
import AdS5CFT4.Gauge.CoulombDiskJostFlux
/-! Original complex Maxwell jet and actual inward flux for the
physical current variable. The Schrödinger and Maxwell fluxes
coincide as a consequence of the actual positive weight. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Complex Real Set Filter
open AdS5CFT4.Moduli.RGWall.Disk.CB (k kpos)
open AdS5CFT4.Gauge.CoulombDiskCurrent
open scoped Topology ComplexConjugate
def physicalD(L a q p z:ℝ):ℂ:=
    (rescale L a q z:ℂ)*(jostD (k L a) p z-(logW1 L a q z:ℂ)/2*jost (k L a) p z)
def physicalDD(L a q p z:ℝ):ℂ:=
    (rescale L a q z:ℂ)*(jostDD (k L a) p z-(logW1 L a q z:ℂ)*jostD (k L a) p z+
        ((logW1 L a q z:ℂ)^2/4-(logW2 L a q z:ℂ)/2)*jost (k L a) p z)
theorem actual_physical_jets {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(q p:ℝ):
    HasDerivAt (physicalJost L a q p) (physicalD L a q p z) z∧
    HasDerivAt (physicalD L a q p) (physicalDD L a q p z) z:=by
  have R:=(actual_rescale hl ha hz q).ofReal_comp
  have W:=((actual_logW1 hl ha hz q).ofReal_comp).div_const 2
  have J:=actual_jost_jets (kpos hl ha) hz p
  constructor
  · apply (R.fun_mul J.1).congr_deriv
    unfold physicalD
    push_cast;ring
  · apply (R.fun_mul (J.2.fun_sub (W.fun_mul J.1))).congr_deriv
    unfold physicalDD
    push_cast;ring
theorem actual_physical_operator {L a z ω:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(q p:ℝ)
    (hq:q=2∨q= -4)(M:ω^2=k L a^2*(1+4*p^2)):
    physicalDD L a q p z+(logW1 L a q z:ℂ)*physicalD L a q p z+(ω:ℂ)^2*physicalJost L a q p z=0:=by
  have V:schV L a q z=commonV L a z:=by rcases hq with rfl|rfl;exact (same_potential hl ha hz).1;exact (same_potential hl ha hz).2
  have E:=actual_jost_original_sch hl ha hz p M
  rw [←V] at E
  unfold schV at E
  push_cast at E
  unfold physicalDD physicalD physicalJost
  linear_combination (rescale L a q z:ℂ)*E
def physicalFlux(L a q p z:ℝ):ℝ:=W L a q z*(conj (physicalJost L a q p z)*physicalD L a q p z).im
theorem actual_physical_flux_identity(L a q p z:ℝ):
    physicalFlux L a q p z=schrFlux (k L a) p z:=by
  have N:=physical_norm L a q z 1
  simp at N
  unfold physicalFlux physicalJost physicalD schrFlux
  rw [show (logW1 L a q z:ℂ)/2=((logW1 L a q z/2:ℝ):ℂ) by push_cast;ring]
  generalize hU:jost (k L a) p z=u
  generalize hV:jostD (k L a) p z=v
  generalize hR:rescale L a q z=R at N ⊢
  generalize hW:W L a q z=w at N ⊢
  generalize logW1 L a q z/2=c
  simp only [map_mul,Complex.conj_ofReal,Complex.mul_im,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination (u.re*v.im-u.im*v.re)*N
theorem actual_physical_constant {L a z ω:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(q p:ℝ)
    (M:ω^2=k L a^2*(1+4*p^2)):
    physicalFlux L a q p z=2*k L a*p:=by
  rw [actual_physical_flux_identity,actual_flux_constant hl ha p M z hz]
#print axioms actual_physical_jets
#print axioms actual_physical_operator
#print axioms actual_physical_flux_identity
#print axioms actual_physical_constant
end AdS5CFT4.Gauge.CoulombDiskJost
