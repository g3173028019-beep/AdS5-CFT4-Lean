import AdS5CFT4.Protected.TauKKGravitonWittenFubini
/-! Absolute non-extremal spin-two three-point integral. The
selected cross-plane tensor components are obtained by true signed
Fubini and the reflected centered moment, and the remaining positive
scalar/ray measures evaluate the exact beta/gamma coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauGraviton.WittenRead
open Real MeasureTheory Set Witten Witten.Contact EinsteinShear
open Witten.Contact.Second (weightT ray_weight beta_weight)

theorem marked_equation(k l:ℕ){a b:E4}(ab:a≠b){i j:Fin 4}(ij:i≠j):
 beta (markedData k l).b (markedData k l).a*(∫ Z,markedDensity k l a b i j Z ∂(halfSpace 4))=
 -(b i-a i)*(b j-a j)*frameScale (markedData k l) (dist a b)*
 beta ((markedData k l).q+1) ((markedData k l).r+1):=by
 let d:=markedData k l
 have F:=actual_signed_all k l ab i j
 have hsec:∀ᵐ t ∂rayMeasure,Integrable (markedJoint k l a b i j t) (halfSpace 4):=
  ((integrable_prod_iff F.aestronglyMeasurable).mp F).1
 calc _=∫Z,(∫t,markedJoint k l a b i j t Z ∂rayMeasure) ∂(halfSpace 4):=by
       rw [←integral_const_mul]
       apply integral_congr_ae
       have hz:∀ᵐ Z:Point 4 ∂(halfSpace 4),0<Z.1:=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
       filter_upwards [hz] with Z hZ
       exact (joint_fixed_section k l a b i j hZ Z.2).2.symm
      _=∫t,(∫Z,markedJoint k l a b i j t Z ∂(halfSpace 4)) ∂rayMeasure:=(integral_integral_swap F).symm
      _=∫t,-(b i-a i)*(b j-a j)*frameScale d (dist a b)*ray (d.q+1) (d.r+1) t ∂rayMeasure:=by
        apply integral_congr_ae
        filter_upwards [hsec,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht t0
        rw [integral_prod _ ht]
        have E:(fun z=>∫x:E4,markedJoint k l a b i j t (z,x))=ᵐ[rayMeasure]
          (fun z=>-(b i-a i)*(b j-a j)*weightT t*(∫x:E4,joint d a b t (z,x))) :=by
            filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
            exact actual_spatial_moment k l a b hz t0 ij
        rw [integral_congr_ae E,integral_const_mul,integrated_spatial d ab t0]
        rw [show -(b i-a i)*(b j-a j)*weightT t*(frameScale d (dist a b)*ray d.q d.r t)=
          -(b i-a i)*(b j-a j)*frameScale d (dist a b)*(weightT t*ray d.q d.r t) by ring,
          ray_weight _ _ t0]
      _=_:=by rw [integral_const_mul,beta_ray (by positivity [d.hq]) (by positivity [d.hr])]

lemma marked_value(k l:ℕ){a b:E4}(ab:a≠b){i j:Fin 4}(ij:i≠j):
 (∫Z,markedDensity k l a b i j Z ∂(halfSpace 4))=
 -(b i-a i)*(b j-a j)*contactCoefficient (markedData k l)*
 ((markedData k l).q*(markedData k l).r/
 (((markedData k l).q+(markedData k l).r)*((markedData k l).q+(markedData k l).r+1)))*
 (dist a b)^(-2*(markedData k l).p):=by
 let d:=markedData k l
 have E:=marked_equation k l ab ij
 change beta d.b d.a * _ = _ at E
 rw [beta_weight d.hq d.hr] at E
 have F:=frame_equation d ab
 rw [contact_at_infinity d ab] at F
 apply mul_left_cancel₀ (beta_pos d.hb d.ha).ne'
 calc _=-(b i-a i)*(b j-a j)*frameScale d (dist a b)*(d.q*d.r/((d.q+d.r)*(d.q+d.r+1))*beta d.q d.r):=E
      _=-(b i-a i)*(b j-a j)*(d.q*d.r/((d.q+d.r)*(d.q+d.r+1)))*(frameScale d (dist a b)*beta d.q d.r):=by ring
      _=_:=by rw [←F];ring

def rawCoeff(k l:ℕ):ℝ:=4*π^2/(((k:ℝ)+3)*(l+3)*(k+l+5))

lemma exact_marked_coeff(k l:ℕ):
 contactCoefficient (markedData k l)*
 ((markedData k l).q*(markedData k l).r/
 (((markedData k l).q+(markedData k l).r)*((markedData k l).q+(markedData k l).r+1)))=
 π^2/(((k:ℝ)+3)*(k+4)*(l+3)*(l+4)*(k+l+5)):=by
 let a:ℝ:=(k:ℝ)+2
 let b:ℝ:=(l:ℝ)+2
 have ha:0<a:=by unfold a;positivity
 have hb:0<b:=by unfold b;positivity
 have hA:0<a+1:=by positivity
 have hB:0<b+1:=by positivity
 have hAA:0<a+2:=by positivity
 have hBB:0<b+2:=by positivity
 have hc:0<a+b:=by positivity
 unfold contactCoefficient markedData Data.u Data.a Data.b Data.c
 norm_num
 change (π^2/2*(Gamma (3+b+a-2)*2*Gamma b*Gamma a)/(Gamma (3+a)*Gamma (3+b)*Gamma (b+a)))*
  (b*a/((b+a)*(b+a+1)))=_
 have RHS:π^2/(((k:ℝ)+3)*(k+4)*(l+3)*(l+4)*(k+l+5))=
   π^2/((a+1)*(a+2)*(b+1)*(b+2)*(a+b+1)):=by unfold a b;ring
 rw [RHS,show 3+b+a-2=(b+a)+1 by ring,Gamma_add_one (by positivity : b+a≠0),
  show 3+a=(a+2)+1 by ring,show 3+b=(b+2)+1 by ring,Gamma_add_one hAA.ne',Gamma_add_one hBB.ne',
  show a+2=(a+1)+1 by ring,show b+2=(b+1)+1 by ring,Gamma_add_one hA.ne',Gamma_add_one hB.ne',
  Gamma_add_one ha.ne',Gamma_add_one hb.ne']
 norm_num
 field_simp [ha.ne',hb.ne',hA.ne',hB.ne',hAA.ne',hBB.ne',(add_pos hb ha).ne',
  show b+a+1≠0 by positivity,(Gamma_pos_of_pos ha).ne',(Gamma_pos_of_pos hb).ne',
  (Gamma_pos_of_pos (add_pos hb ha)).ne']
 ring

theorem actual_absolute_three(k l:ℕ){a b:E4}(ab:a≠b){i j:Fin 4}(ij:i≠j):
 Integrable (physicalDensity k l a b i j) (halfSpace 4)∧
 (∫Z,physicalDensity k l a b i j Z ∂(halfSpace 4))=
 -rawCoeff k l*(b i-a i)*(b j-a j)/dist a b^6:=by
 have hz:∀ᵐ Z:Point 4 ∂(halfSpace 4),0<Z.1:=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 have E:physicalDensity k l a b i j=ᵐ[halfSpace 4]
  fun Z=>4*((k:ℝ)+4)*((l:ℝ)+4)*markedDensity k l a b i j Z:=by
   filter_upwards [hz] with Z hZ;exact actual_physical_density k l a b i j Z hZ
 refine ⟨((actual_marked_L1 k l ab i j).const_mul _).congr E.symm,?_⟩
 rw [integral_congr_ae E,integral_const_mul,marked_value k l ab ij]
 have H:=exact_marked_coeff k l
 rw [show (markedData k l).p=3 by rfl,show -2*(3:ℝ)= -(6:ℝ) by norm_num,rpow_neg dist_nonneg,rpow_ofNat]
 unfold rawCoeff
 calc _=4*((k:ℝ)+4)*((l:ℝ)+4)*(-(b i-a i)*(b j-a j))*
    (contactCoefficient (markedData k l)*((markedData k l).q*(markedData k l).r/
     (((markedData k l).q+(markedData k l).r)*((markedData k l).q+(markedData k l).r+1))))*(dist a b^6)⁻¹:=by ring
      _=_:=by rw [H];field_simp [show (k:ℝ)+3≠0 by positivity,show (k:ℝ)+4≠0 by positivity,
        show (l:ℝ)+3≠0 by positivity,show (l:ℝ)+4≠0 by positivity,show (k:ℝ)+l+5≠0 by positivity,
        (dist_pos.mpr ab).ne']

#print axioms actual_absolute_three
end AdS5CFT4.Protected.KK.ThreeForm.TauGraviton.WittenRead
