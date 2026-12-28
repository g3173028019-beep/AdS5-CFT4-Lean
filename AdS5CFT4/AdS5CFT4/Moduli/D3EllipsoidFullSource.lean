import AdS5CFT4.Moduli.D3EllipsoidRadialJacobian
import AdS5CFT4.Moduli.D3EllipsoidSourceProbe
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid.Source4
open Real Set Finset MeasureTheory RadialJacobian
open scoped BigOperators
def front (y:D3Transverse)(i:Fin 4):ℝ:=y (Fin.castAdd 2 i)
def tail (y:D3Transverse)(i:Fin 2):ℝ:=y (Fin.natAdd 4 i)
def shiftCenter (a:A4)(s:ℝ)(y:D3Transverse)(i:Fin 4):ℝ:=sqrt (a i)*front y i/(s+a i)
def cGap (a:A4)(s:ℝ)(y:D3Transverse):ℝ:=1-∑i:Fin 4,(shiftCenter a s y i)^2
theorem split_confocal (a:A4)(s:ℝ)(y:D3Transverse)(hc:confocal (axes a) s y=1):
    (∑i:Fin 4,(front y i)^2/(s+a i))+(∑j:Fin 2,(tail y j)^2/s)=1:=by
  unfold confocal p at hc; rw [Fin.sum_univ_add (a:=4) (b:=2)] at hc; simpa only [axes,Fin.append_left,Fin.append_right,add_zero,front,tail] using hc
theorem actual_gap (a:A4)(an:∀i,0≤a i){s:ℝ}(sp:0<s)(y:D3Transverse)(hc:confocal (axes a) s y=1):
    cGap a s y=s*crossD (axes a) s s y:=by
  have C:=split_confocal a s y hc
  have A:(∑i:Fin 4,(shiftCenter a s y i)^2)+s*(∑i:Fin 4,(front y i)^2/((s+a i)*(s+a i)))=
      ∑i:Fin 4,(front y i)^2/(s+a i):=by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _
    unfold shiftCenter
    rw [div_pow,mul_pow,sq_sqrt (an i)]
    field_simp [(add_pos_of_pos_of_nonneg sp (an i)).ne'];ring
  have B:s*(∑j:Fin 2,(tail y j)^2/(s*s))=∑j:Fin 2,(tail y j)^2/s:=by
    rw [mul_sum];apply sum_congr rfl;intro j _;field_simp [sp.ne']
  unfold cGap crossD
  rw [Fin.sum_univ_add (a:=4) (b:=2)]
  simp only [p,axes,Fin.append_left,Fin.append_right,add_zero,front,tail] at A B C ⊢
  rw [mul_add];linarith

theorem actual_completed_square (a:A4)(an:∀i,0≤a i){s:ℝ}(sp:0<s)(y:D3Transverse)
    (hc:confocal (axes a) s y=1)(u:S3):
    (∑i:Fin 6,(y i-source a u i)^2)=∑i:Fin 4,(s+a i)*(u.val i-shiftCenter a s y i)^2:=by
  have C:=split_confocal a s y hc
  have E(i:Fin 4):(front y i-sqrt (a i)*u.val i)^2=
      (s+a i)*(u.val i-shiftCenter a s y i)^2+s*((front y i)^2/(s+a i))-s*(u.val i)^2:=by
    unfold shiftCenter
    let b:=front y i
    let t:=u.val i
    let c:=sqrt (a i)
    let B:=s+a i
    change (b-c*t)^2=B*(t-c*b/B)^2+s*(b^2/B)-s*t^2
    calc
     _=B*(t-c*b/B)^2+s*(b^2/B)-s*t^2+(c^2-a i)*(t^2-b^2/B):=by
       have bn:B≠0:=(add_pos_of_pos_of_nonneg sp (an i)).ne'
       dsimp [B];field_simp [show s+a i≠0 from bn];ring
     _=_:=by rw [show c^2=a i from sq_sqrt (an i),sub_self,zero_mul,add_zero]
  have B:(∑j:Fin 2,(tail y j)^2)=s*(∑j:Fin 2,(tail y j)^2/s):=by
    rw [mul_sum];apply sum_congr rfl;intro j _;field_simp [sp.ne']
  rw [Fin.sum_univ_add (a:=4) (b:=2)]
  simp only [source,Fin.append_left,Fin.append_right,sub_zero]
  change (∑i:Fin 4,(front y i-sqrt (a i)*u.val i)^2)+(∑j:Fin 2,(tail y j)^2)=_
  simp_rw [E]
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sphere_unit,B]
  nlinarith [congrArg (fun t=>s*t) C]

def shiftedDot(a:A4)(s:ℝ)(y:D3Transverse)(u:S3):ℝ:=∑i:Fin 4,shiftCenter a s y i*u.val i
def shiftedDensity(a:A4)(s:ℝ)(y:D3Transverse)(sgn:ℝ)(u:S3):ℝ:=
    wgt (cGap a s y) (sgn*shiftedDot a s y u)*(quad (shifted a s) u.val)⁻¹^2
theorem exact_shifted_angular (a:A4)(an:∀i,0≤a i){s:ℝ}(sp:0<s)(y:D3Transverse)
    (hc:confocal (axes a) s y=1)
    (ip:Integrable (shiftedDensity a s y 1) weight)(im:Integrable (shiftedDensity a s y (-1)) weight)
    (anti:(∫u:S3,shiftedDensity a s y 1 u ∂weight)=∫u:S3,shiftedDensity a s y (-1) u ∂weight):
    (∫u:S3,shiftedDensity a s y 1 u ∂weight)=(cGap a s y)⁻¹*(rootProduct (shifted a s))⁻¹:=by
  have cp:0<cGap a s y:=by
    rw [actual_gap a an sp y hc]
    exact mul_pos sp (crossD_pos (axes_pos an) sp sp (exterior_nonzero ⟨s,sp,hc⟩))
  have P:(fun u:S3=>shiftedDensity a s y 1 u+shiftedDensity a s y (-1) u)=
      fun u:S3=>(2*(cGap a s y)⁻¹)*((quad (shifted a s) u.val)⁻¹^2):=by
    funext u;unfold shiftedDensity;rw [one_mul,neg_one_mul]
    have h:=actual_pair_weight (cGap a s y) (shiftedDot a s y u) cp
    calc _=(wgt (cGap a s y) (shiftedDot a s y u)+wgt (cGap a s y) (-shiftedDot a s y u))*((quad (shifted a s) u.val)⁻¹^2):=by ring
         _=_:=by congr 1;rw [←one_div];linarith
  have H:=integral_add ip im
  change (∫u:S3,shiftedDensity a s y 1 u+shiftedDensity a s y (-1) u ∂weight)=_ at H
  rw [P,integral_const_mul,angular_real (shifted_pos an sp)] at H
  rw [←anti] at H;linarith
/-- Full exterior-source read, conditional on actual smooth sphere radial
projection change of variables and antipodal invariance. The projection
Jacobian is independently computed in the preceding leaf. -/
theorem actual_full_source (a:A4)(an:∀i,0≤a i){s L:ℝ}(sp:0<s)(lp:0<L)(y:D3Transverse)
    (hc:confocal (axes a) s y=1)
    (ip:Integrable (shiftedDensity a s y 1) weight)(im:Integrable (shiftedDensity a s y (-1)) weight)
    (anti:(∫u:S3,shiftedDensity a s y 1 u ∂weight)=∫u:S3,shiftedDensity a s y (-1) u ∂weight)
    (cov:(∫u:S3,green (WithLp.ofLp y) (source a u) ∂weight)=∫u:S3,shiftedDensity a s y 1 u ∂weight):
    Hcart L (axes a) y=L^4*(∫x:R6,green (WithLp.ofLp y) x ∂sourceLaw a):=by
  have ex:Exterior (axes a) y:=⟨s,sp,hc⟩
  have B:sqrt (∏i:Fin 6,p (axes a) s i)=s*rootProduct (shifted a s):=by
    rw [Fin.prod_univ_add (a:=4) (b:=2)]
    simp only [p,axes,Fin.append_left,Fin.append_right,add_zero,prod_const,card_univ,Fintype.card_fin]
    change sqrt ((∏i:Fin 4,shifted a s i)*s^2)=_
    rw [←rootProduct_sq _ (shifted_pos an sp),show (rootProduct (shifted a s))^2*s^2=(s*rootProduct (shifted a s))^2 by ring,sqrt_sq (mul_nonneg sp.le (root_pos (shifted_pos an sp)).le)]
  rw [sourceLaw,integral_map (source_measurable a).aemeasurable (green_meas _).aestronglyMeasurable,cov,
      exact_shifted_angular a an sp y hc ip im anti,Hcart_literal lp (axes_pos an) ex,radius_unique (axes_pos an) sp hc,B,actual_gap a an sp y hc]
  unfold radD
  rw [radius_unique (axes_pos an) sp hc]
  ring
#print axioms actual_gap
#print axioms actual_completed_square
#print axioms exact_shifted_angular
#print axioms actual_full_source
end AdS5CFT4.Moduli.Ellipsoid.Source4
