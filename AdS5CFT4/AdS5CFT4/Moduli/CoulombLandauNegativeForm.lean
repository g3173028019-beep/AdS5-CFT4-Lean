import AdS5CFT4.Moduli.CoulombLandauCompactFields
import AdS5CFT4.Moduli.CoulombLandauNorm
/-! Direct integrated original compact-real quadratic density on
our transverse LLL packet. This computes the original Q4, not
just a local operator after discarding a divergence. Both
longitudinal directions are Gaussian-localized, so finite negative
quadratic density is attained whenever B>M² by choosing ε small.
-/
noncomputable section
namespace AdS5CFT4.Moduli.LandauW
open Gauge Matrix Complex Real Set MeasureTheory Finset CoulombBlock
open scoped BigOperators

@[simp] theorem star_eC(ε:ℝ):star (eC ε)=eC ε:=by rw [eC,star_const];simp
@[simp] theorem star_packet(B ε:ℝ):star (packet B ε)=packet B ε:=by
  ext x;change star ((packet B ε).val x)=(packet B ε).val x
  rw [packet_value,Complex.star_def];exact Complex.conj_ofReal _

theorem upper_curvature_formula(B M ε:ℝ)(i j:Label):upperCurv B M ε i j=
    (polar j*pcoeff B M ε i-polar i*pcoeff B M ε j)*packet B ε:=by
  unfold upperCurv vectorPacket
  simp only [scalar_cov_mul,polar_deriv,zero_mul,zero_add,actual_cov_packet]
  ring

def measuredQ4(e:Fin 1⊕Fin 1≃Fin (1+1))(B M ε:ℝ)(x:Point):ℝ:=
    ((Q4 continuum (light e (physicalBlock B M) neutralBlock) (heavy e (rootMode B ε) (lowerMode B ε))).val x).re

set_option maxHeartbeats 600000 in
theorem actual_original_local_density(e:Fin 1⊕Fin 1≃Fin (1+1))(B M ε:ℝ):
    Q4 continuum (light e (physicalBlock B M) neutralBlock) (heavy e (rootMode B ε) (lowerMode B ε))=
      8*((mC M)^2-2*hB B+(eC ε)^2*(coord 0^2+coord 3^2))*packet B ε^2:=by
  rw [actual_original_Q4]
  simp_rw [actual_scalar_field,upper_curvature_formula]
  unfold vectorPacket
  simp [Fintype.sum_sum_type,Fin.sum_univ_succ,polar,pcoeff,fieldExpected,star_mul,star_sub,star_add]
  ring_nf
  rw [show iC^4=(iC^2)^2 by ring,iSquare]
  ring

theorem measured_original_local_density(e:Fin 1⊕Fin 1≃Fin (1+1))(B M ε:ℝ)(x:Point):
    measuredQ4 e B M ε x=8*(M^2-B+ε^2*(x 0^2+x 3^2))*rho B ε x:=by
  rw [measuredQ4,actual_original_local_density]
  change (ev x (8*((mC M)^2-2*hB B+(eC ε)^2*(coord 0^2+coord 3^2))*packet B ε^2)).re=_
  have hv(z:ℂ):ev x (const z)=z:=rfl
  have cv(j:Space):ev x (coord j)=(x j:ℂ):=rfl
  have pv:ev x (packet B ε)=(Real.exp (∑i:Space,-weights B ε i*(x i)^2/2):ℂ):=packet_value B ε x
  simp only [hB,mC,eC,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,hv,cv,pv]
  let s:=Real.exp (∑i:Space,-weights B ε i*(x i)^2/2)
  have norm:s^2=rho B ε x:=by
    rw [←actual_packet_normSq,packet_value,Complex.normSq_ofReal];unfold s;ring
  change (8*((M:ℂ)^2-2*(↑(B/2:ℝ):ℂ)+(ε:ℂ)^2*((x 0:ℂ)^2+(x 3:ℂ)^2))*(s:ℂ)^2).re=_
  rw [show (s:ℂ)^2=(rho B ε x:ℂ) by rw [←Complex.ofReal_pow,norm]]
  have E:8*((M:ℂ)^2-2*(↑(B/2:ℝ):ℂ)+(ε:ℂ)^2*((x 0:ℂ)^2+(x 3:ℂ)^2))*(rho B ε x:ℂ)=
      ((8*(M^2-B+ε^2*(x 0^2+x 3^2))*rho B ε x:ℝ):ℂ):=by push_cast;ring
  rw [E,Complex.ofReal_re]

theorem actual_integrated_hessian(e:Fin 1⊕Fin 1≃Fin (1+1)){B ε:ℝ}(bp:0<B)(ep:0<ε)(M:ℝ):
    (∫x:Point,measuredQ4 e B M ε x)=8*(M^2-B+ε)*rhoMass B ε:=by
  have h(x:Point):measuredQ4 e B M ε x=
      (8*(M^2-B))*rho B ε x+8*ε^2*weightedRho B ε 0 x+8*ε^2*weightedRho B ε 3 x:=by
    rw [measured_original_local_density,weightedRho,weightedRho];ring
  simp_rw [h]
  let f:=fun x:Point=>8*(M^2-B)*rho B ε x
  let g:=fun x:Point=>8*ε^2*weightedRho B ε 0 x
  let k:=fun x:Point=>8*ε^2*weightedRho B ε 3 x
  have F:Integrable f:=(actual_rho_integrable bp ep).const_mul _
  have G:Integrable g:=(weighted_rho_integrable bp ep 0).const_mul _
  have K:Integrable k:=(weighted_rho_integrable bp ep 3).const_mul _
  change (∫x:Point,(f+g) x+k x)=_
  rw [integral_add (F.add G) K]
  change ((∫x:Point,f x+g x)+(∫x:Point,k x))=_
  rw [integral_add F G]
  dsimp only [f,g,k]
  simp_rw [integral_const_mul,actual_four_dimensional_norm,actual_weighted_moment bp ep]
  norm_num [weights]
  field_simp [ep.ne'];ring

theorem actual_negative_mode(e:Fin 1⊕Fin 1≃Fin (1+1)){B M:ℝ}(bp:0<B)(gap:M^2<B):
    ∃ε:ℝ,0<ε ∧ Integrable (rho B ε) ∧ (∫x:Point,rho B ε x)>0 ∧ (∫x:Point,measuredQ4 e B M ε x)<0:=by
  let ε:=(B-M^2)/2
  have ep:0<ε:=by unfold ε;positivity
  refine ⟨ε,ep,actual_rho_integrable bp ep,?_,?_⟩
  · rw [actual_four_dimensional_norm];exact positive_rho_mass bp ep
  · rw [actual_integrated_hessian e bp ep]
    exact mul_neg_of_neg_of_pos (by unfold ε;linarith) (positive_rho_mass bp ep)
#print axioms actual_original_local_density
#print axioms actual_integrated_hessian
#print axioms actual_negative_mode
end AdS5CFT4.Moduli.LandauW
