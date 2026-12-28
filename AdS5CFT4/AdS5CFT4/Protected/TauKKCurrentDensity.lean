import AdS5CFT4.Protected.TauKKCurrentContact
/-! Original equal-dimension scalar kernel and the actual flat boundary
directional derivative, contracted against the transverse massless
current leg at infinity. Radius-one Poincare metric density and
inverse spatial metric are z⁻⁵ and z², respectively. The previously
measured Maxwell inversion source z² is separate input. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.TauCurrent
open Real MeasureTheory Set Witten Witten.Contact

def direction(i:Fin 4):E 4:=EuclideanSpace.single i 1

def rawKernel(p:ℝ)(z:ℝ)(X a:E 4):ℝ:=(z/(z^2+dist X a^2))^p
def grad(p:ℝ)(z:ℝ)(X a:E 4)(i:Fin 4):ℝ:=
 deriv (fun t:ℝ=>rawKernel p z (X+t • direction i) a) 0

lemma direction_read(i j:Fin 4):direction i j=if j=i then 1 else 0:=by
 simp [direction,PiLp.single_apply,eq_comm]
lemma qline(z t:ℝ)(X a:E 4)(i:Fin 4):
 z^2+dist (X+t • direction i) a^2=z^2+dist X a^2+2*t*(X i-a i)+t^2:=by
 simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply,PiLp.add_apply,
   PiLp.smul_apply,smul_eq_mul,direction_read]
 rw [show (∑ j:Fin 4,(X j+t*(if j=i then 1 else 0)-a j)^2)=
   ∑ j:Fin 4,((X j-a j)^2+if j=i then 2*t*(X j-a j)+t^2 else 0) by
   apply Finset.sum_congr rfl;intro j _
   by_cases h:j=i <;> simp [h] <;>ring]
 rw [Finset.sum_add_distrib,Finset.sum_ite_eq'];simp;ring

theorem actual_derivative(p:ℝ){z:ℝ}(hz:0<z)(X a:E 4)(i:Fin 4):
 grad p z X a i= -2*p*(X i-a i)/(z^2+dist X a^2)*rawKernel p z X a:=by
 let Q:=z^2+dist X a^2
 have hQ:0<Q:=by unfold Q;positivity
 have h0:0<z/Q:=div_pos hz hQ
 have D:HasDerivAt (fun t:ℝ=>Q+2*t*(X i-a i)+t^2) (2*(X i-a i)) 0:=by
   convert (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (X i-a i)).add ((hasDerivAt_id 0).pow 2) |>.const_add Q using 1
   · funext t;simp [Pi.add_apply,Pi.pow_apply];ring
   · norm_num
 have H:HasDerivAt (fun t:ℝ=>z^2+dist (X+t • direction i) a^2) (2*(X i-a i)) 0:=by
   convert D using 1;funext t;exact qline z t X a i
 have E:=((hasDerivAt_const (0:ℝ) z).div H (by simpa using hQ.ne')).rpow_const
    (p:=p) (Or.inl (by simpa [Q] using h0.ne'))
 have T:HasDerivAt (fun t:ℝ=>(z/(z^2+dist (X+t • direction i) a^2))^p)
    ((-z*(2*(X i-a i))/Q^2)*p*(z/Q)^(p-1)) 0:=by
   simpa [Q,div_eq_mul_inv] using E
 unfold grad rawKernel
 rw [T.deriv,rpow_sub_one h0.ne']
 change (-z*(2*(X i-a i))/Q^2)*p*((z/Q)^p/(z/Q))=-2*p*(X i-a i)/Q*(z/Q)^p
 field_simp [hz.ne',hQ.ne'] <;>ring

def physicalDensity(p:ℝ)(a b:E 4)(i:Fin 4)(Z:Point 4):ℝ:=
 Z.1^(-(5:ℝ))*Z.1^2*Z.1^2*
 (rawKernel p Z.1 Z.2 a*grad p Z.1 Z.2 b i-
  rawKernel p Z.1 Z.2 b*grad p Z.1 Z.2 a i)

lemma density_read{p:ℝ}(hp:2<p)(a b:E 4)(i:Fin 4){Z:Point 4}(hz:0<Z.1):
 physicalDensity p a b i Z=signedDensity p hp a b i Z:=by
 rw [physicalDensity,actual_derivative p hz,actual_derivative p hz]
 unfold signedDensity mark
 rw [frame_factor _ _ _ _ hz,frame_factor _ _ _ _ hz]
 let z:=Z.1
 let A:=z^2+dist Z.2 a^2
 let B:=z^2+dist Z.2 b^2
 have hA:0<A:=by unfold A z;positivity
 have hB:0<B:=by unfold B z;positivity
 have hz':0<z:=hz
 unfold rawKernel
 change z^(-(5:ℝ))*z^2*z^2*((z/A)^p*(-2*p*(Z.2 i-b i)/B*(z/B)^p)-
   (z/B)^p*(-2*p*(Z.2 i-a i)/A*(z/A)^p))=_
 have power:z^(-(5:ℝ))*z^2*z^2*((z/A)^p*(z/B)^p)=z^(2*p-1)*(A^(-p)*B^(-p)):=by
   rw [div_rpow hz'.le hA.le,div_rpow hz'.le hB.le,rpow_neg hA.le,rpow_neg hB.le]
   have zp:z^(-(5:ℝ))*z^2*z^2*z^p*z^p=z^(2*p-1):=by
      simp only [←rpow_natCast]
      rw [←rpow_add hz',←rpow_add hz',←rpow_add hz',←rpow_add hz'];congr 1;ring
   linear_combination (A^p)⁻¹*(B^p)⁻¹*zp
 rw [show z^(-(5:ℝ))*z^2*z^2*((z/A)^p*(-2*p*(Z.2 i-b i)/B*(z/B)^p)-
   (z/B)^p*(-2*p*(Z.2 i-a i)/A*(z/A)^p))=
    (z^(-(5:ℝ))*z^2*z^2*((z/A)^p*(z/B)^p))*(2*p*(Z.2 i-a i)/A-2*p*(Z.2 i-b i)/B) by ring,power]
 have aeq:A^(-(p+1))=A^(-p)/A:=by rw [show -(p+1)= -p-1 by ring,rpow_sub_one hA.ne']
 have beq:B^(-(p+1))=B^(-p)/B:=by rw [show -(p+1)= -p-1 by ring,rpow_sub_one hB.ne']
 simp only [markData,Data.u,Data.a,Data.b]
 change _=2*p*((Z.2 i-a i)*(z^(2*(p-1+1+2-(4:ℝ)/2)-1)*(A^(-(p-1+2))*B^(-(p-1+1))))-
 (Z.2 i-b i)*(z^(2*(p-1+1+2-(4:ℝ)/2)-1)*(B^(-(p-1+2))*A^(-(p-1+1)))))
 rw [show p-1+1+2-(4:ℝ)/2=p by ring,show p-1+2=p+1 by ring,sub_add_cancel,aeq,beq]
 ring

theorem original_current {p:ℝ}(hp:2<p){a b:E 4}(ab:a≠b)(i:Fin 4):
 Integrable (physicalDensity p a b i) (halfSpace 4) ∧
 (∫ Z,physicalDensity p a b i Z ∂halfSpace 4)=
 π^2/(3*(p-1))*(b i-a i)*(dist a b)^(-2*(p-1)):=by
 obtain ⟨I,V⟩:=measured_current hp ab i
 have E:physicalDensity p a b i=ᵐ[halfSpace 4]signedDensity p hp a b i:=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))))).mono
    (fun _ hz=>density_read hp a b i hz)
 exact ⟨I.congr E.symm,(integral_congr_ae E).trans V⟩
#print axioms original_current
end AdS5CFT4.Protected.KK.TauCurrent
