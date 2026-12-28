import AdS5CFT4.Protected.TauKKQuarticReduction
import AdS5CFT4.Moduli.D3Newton
/-! True canonical complex AdS5 field for the nonzero scalar KK
mode. The selected fourth-order disk contact inherits its
original ten-dimensional normalization and the distinct
quartic gradient term. Other exchange/contact terms from the
metric and IIB fields are not folded into this sigma vertex. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
open Complex Real InternalTwo
open AdS5CFT4.Protected.Tau
open AdS5CFT4.Protected.Tau.Disk
open AdS5CFT4.Moduli

def canonScale(P:ℝ)(k:ℕ):ℝ:=(sqrt (2*P*externalAngularNorm k))⁻¹
def coupling(P:ℝ)(k:ℕ):ℝ:=angularFour k/(P*(externalAngularNorm k)^2)

lemma norm_pos(k:ℕ):0<externalAngularNorm k:=by rw [external_measured_norm];positivity

lemma canon_scale_sq{P:ℝ}(hP:0<P)(k:ℕ):
 (canonScale P k)^2=(2*P*externalAngularNorm k)⁻¹:=by
 unfold canonScale
 rw [inv_pow,sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hP.le) (norm_pos k).le)]

theorem actual_canonical_quadratic{n:ℕ}{P:ℝ}(hP:0<P)(L:ℝ)(g:Metric n)(k:ℕ)(f:ℂ)(v:Fin n→ℂ):
 reducedQuadratic P L g (k+1) ((canonScale P (k+1):ℂ)*f)
 (fun i=>(canonScale P (k+1):ℂ)*v i)=
 -(jetPair g v+((k:ℝ)+1)*((k:ℝ)+5)/L^2*normSq f):=by
 rw [actual_reduced_quadratic,pair_scaled,normSq_mul,normSq_ofReal,←pow_two (canonScale P (k+1)),canon_scale_sq hP]
 field_simp [hP.ne',(norm_pos (k+1)).ne']

theorem actual_canonical_quartic{n:ℕ}{P:ℝ}(hP:0<P)(L:ℝ)(g:Metric n)
 (hg:∀i j,g i j=g j i)(k:ℕ)(f:ℂ)(v:Fin n→ℂ):
 reducedQuartic P L g (k+1) ((canonScale P (k+1):ℂ)*f)
 (fun i=>(canonScale P (k+1):ℂ)*v i)=
 -coupling P (k+1)*normSq f*(jetPair g v+((k:ℝ)+1)*((k:ℝ)+3)/L^2*normSq f):=by
 rw [actual_reduced_quartic P L g hg,pair_scaled,normSq_mul,normSq_ofReal,←pow_two (canonScale P (k+1)),canon_scale_sq hP]
 unfold coupling
 field_simp [hP.ne',(norm_pos (k+1)).ne']
 ring

theorem actual_coupling(P:ℝ)(k:ℕ):
 coupling P k=(((k:ℝ)+1)^2*((k:ℝ)+2)^2/(2*π^3*(2*k+1)*(2*k+2)))/P:=by
 unfold coupling
 rw [mul_comm P,←div_div,quartic_normal_ratio]

def dimensionlessPref(L G10:ℝ):ℝ:=L^8/(16*π*G10)

theorem quantized_pref{gs α L G10 G5 r:ℝ}
 (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)
 (N:ℕ)
 (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (eh:EHZeroModeMatches L G10 G5):
 dimensionlessPref L G10=(N:ℝ)^2/(8*π^5):=by
 have H:=D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib eh
 have E:G5=G10/(π^3*L^5):=(EHZeroMode_iff_newton hL h10 h5).mp eh
 rw [E] at H
 have K:dimensionlessPref L G10=(π*L^3/(8*(G10/(π^3*L^5))))/(2*π^5):=by
  unfold dimensionlessPref
  field_simp [Real.pi_ne_zero,h10.ne',hL.ne']
  ring
 rw [K,H]
 ring

theorem fixed_flux_coupling{L G10:ℝ}{N:ℕ}(hN:0<N)(P:dimensionlessPref L G10=(N:ℝ)^2/(8*π^5))(k:ℕ):
 coupling (dimensionlessPref L G10) k=
 (8*π^2/(N:ℝ)^2)*(((k:ℝ)+1)*((k:ℝ)+2)^2/(4*(2*k+1))):=by
 rw [P,actual_coupling]
 have H:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 field_simp [H,Real.pi_ne_zero,show 2*(k:ℝ)+1≠0 by positivity,show 2*(k:ℝ)+2≠0 by positivity]
 ring

#print axioms actual_canonical_quadratic
#print axioms actual_canonical_quartic
#print axioms quantized_pref
#print axioms fixed_flux_coupling
end AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
