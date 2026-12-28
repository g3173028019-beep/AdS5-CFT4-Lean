import AdS5CFT4.Protected.GravitinoKineticSphere
import AdS5CFT4.Protected.RS5AbsoluteResponse

/-! Canonical unit-radius external kinetic normalization. The original
fermion convention is the unsymmetrized first-order IIB term with
coefficient 1/(16πG10) after fixing the physical fermion field. With
physical external frame e=L e_unit, the dimensionless gravitino uses
ψ_phys=L^{-1/2}ψ, and its covariant derivative slot supplies another
L^{-1}. The true volume scale L⁵ then gives L³. This establishes k=1
for this explicitly normalized canonical source, not the normalization
of an independently defined interacting SYM Noether operator. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin AdS5CFT4.SUSY.SpinBilinear AdS5CFT4.Moduli Matrix MeasureTheory Real
lemma external_scaled_density(g:Metric5){L:ℝ}(hL:0<L):
    sqrt |((L^2) • g).det|=L^5*sqrt |g.det|:=by
  rw [Matrix.det_smul,Fintype.card_fin,abs_mul,abs_of_nonneg (by positivity : 0≤(L^2)^5),sqrt_mul (by positivity),show (L^2)^5=(L^5)^2 by ring,sqrt_sq (by positivity)]
lemma unit_frame_pair{L:ℝ}(hL:0<L)(α β:V4)(A:M):
    pair (((L^(-(1/2:ℝ)):ℝ):ℂ) • α) (((L^(-(1/2:ℝ))/L:ℝ):ℂ) • β) A=
    ((L^(-2:ℝ):ℝ):ℂ)*pair α β A:=by
  have T:star ((L^(-(1/2:ℝ)):ℝ):ℂ)=((L^(-(1/2:ℝ)):ℝ):ℂ):=by simp
  rw [pair_left_smul,pair_right_smul,T,←mul_assoc]
  have H:L^(-(1/2:ℝ))*(L^(-(1/2:ℝ))/L)=L^(-2:ℝ):=by
    calc _=(L^(-(1/2:ℝ))*L^(-(1/2:ℝ)))*(L^(-1:ℝ)):=by rw [rpow_neg_one];ring
         _=_:=by rw [←rpow_add hL,←rpow_add hL];norm_num
  exact congrArg (fun x:ℂ=>x*pair α β A) (by exact_mod_cast H)
def dimensionlessKinetic(L G10:ℝ)(u α β:V4)(a b c:I):ℂ:=
    (L^5:ℂ)*(∫s:FiveSphere,pointKineticDensity L G10 u u
         (((L^(-(1/2:ℝ)):ℝ):ℂ) • α) (((L^(-(1/2:ℝ))/L:ℝ):ℂ) • β) a b c s ∂sphereMeasure)
theorem dimensionless_unit_kinetic{L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)(eh:EHZeroModeMatches L G10 G5)
    (u α β:V4)(hu:pair u u (1:M)=1)(a b c:I):
    dimensionlessKinetic L G10 u α β a b c=((L^3/(16*π*G5):ℝ):ℂ)*pair α β (diracH*gamma3 a b c):=by
  unfold dimensionlessKinetic
  rw [unit_kinetic_EH hL h10 h5 eh u _ _ hu,unit_frame_pair hL]
  have E:L^5*L^(-2:ℝ)=L^3:=by rw [rpow_neg hL.le,Real.rpow_two];field_simp [hL.ne'] <;>ring
  have F:(L:ℂ)^5*((L^(-2:ℝ):ℝ):ℂ)=(L:ℂ)^3:=by exact_mod_cast E
  push_cast
  rw [show (L:ℂ)^5*(1/(16*(π:ℂ)*(G5:ℂ))*(↑(L^(-2:ℝ))*pair α β (diracH*gamma3 a b c)))=
      ((L:ℂ)^5*↑(L^(-2:ℝ)))/(16*(π:ℂ)*(G5:ℂ))*pair α β (diracH*gamma3 a b c) by ring,F]
/-- The canonical k=1 readout follows from flux and the actual reduced
kinetic coefficient; identifying the SYM supercurrent's source with
this convention is a separate Ward-normalization question. -/
theorem selected_unit_coefficient{gs α L G10 G5 r:ℝ}
   (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)
   (N:ℕ)
   (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
   (iib:16*π*G10=(2*π)^7*gs^2*α^4)(eh:EHZeroModeMatches L G10 G5):
   AdS5CFT4.Protected.RS5.responseCoefficient L G5 1=(N:ℝ)^2/π^4:=by
  simpa only [one_mul] using AdS5CFT4.Protected.RS5.quantized_canonical_response hg ha hL h10 h5 hr N 1 quantized iib eh
#print axioms external_scaled_density
#print axioms dimensionless_unit_kinetic
#print axioms selected_unit_coefficient
end AdS5CFT4.Protected.Gravitino
