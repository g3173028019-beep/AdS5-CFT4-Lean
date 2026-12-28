import AdS5CFT4.Protected.ContactMarkedRead
import AdS5CFT4.Protected.VectorExchangeBoundary
/-! For dimensions (2,p,p+1), p≥2, the transverse vector leg at
infinity has the z^p profile in the lower coordinate component.
The actual weighted scalar↔derivative current produces two finite
marked contact integrals even though the unmarked sum would diverge.
No differentiation of a divergent scalar integral is invoked. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.VectorVertex
open Real MeasureTheory Witten Witten.Contact
open Witten.VectorExchange
def firstData(p:ℝ)(hp:2≤p):Data 4:=
 ⟨1,p-1,2,by norm_num,by linarith,by norm_num,by norm_num;linarith⟩
def secondData(p:ℝ)(hp:2≤p):Data 4:=
 ⟨1,1,p,by norm_num,by norm_num,by linarith,by norm_num;linarith⟩
lemma first_coeff {p:ℝ}(hp:2≤p):
 ((firstData p hp).q/((firstData p hp).q+(firstData p hp).r))*contactCoefficient (firstData p hp)=π^2/(4*p*(p+1)):=by
 have a:0<p:=by linarith
 have b:0<p-1:=by linarith
 have c:0<p+1:=by linarith
 have G:=Gamma_add_one b.ne'
 rw [sub_add_cancel] at G
 unfold contactCoefficient firstData Data.a Data.b Data.c Data.u
 norm_num [Gamma_nat_eq_factorial]
 rw [show p-1+2=p+1 by ring,Gamma_add_one a.ne',G]
 field_simp [a.ne',b.ne',c.ne',(Gamma_pos_of_pos b).ne'] <;>ring
lemma second_coeff {p:ℝ}(hp:2≤p):
 ((secondData p hp).q/((secondData p hp).q+(secondData p hp).r))*contactCoefficient (secondData p hp)=π^2/(2*p^2*(p+1)):=by
 have a:0<p:=by linarith
 have b:0<p+1:=by linarith
 unfold contactCoefficient secondData Data.a Data.b Data.c Data.u
 norm_num [Gamma_nat_eq_factorial]
 rw [show 1+p=p+1 by ring,Gamma_add_one a.ne']
 field_simp [a.ne',b.ne',(Gamma_pos_of_pos a).ne'] <;>ring
def f₁(p:ℝ)(hp:2≤p)(a b:E4)(i:Fin 4)(Z:Point 4):ℝ:=(Z.2 i-a i)*frameDensity (firstData p hp) a b Z
def f₂(p:ℝ)(hp:2≤p)(a b:E4)(i:Fin 4)(Z:Point 4):ℝ:=(Z.2 i-b i)*frameDensity (secondData p hp) b a Z
theorem two_marks {p:ℝ}(hp:2≤p){a b:E4}(ab:a≠b)(i:Fin 4):
 Integrable (f₁ p hp a b i) (halfSpace 4) ∧ Integrable (f₂ p hp a b i) (halfSpace 4) ∧
 (∫ Z,f₁ p hp a b i Z ∂halfSpace 4)=π^2/(4*p*(p+1))*(b i-a i)/(dist a b)^2 ∧
 (∫ Z,f₂ p hp a b i Z ∂halfSpace 4)=π^2/(2*p^2*(p+1))*(a i-b i)/(dist a b)^2:=by
 refine ⟨Mark.markedFrameL1 _ (by norm_num [firstData]) ab i,Mark.markedFrameL1 _ (by norm_num [secondData]) ab.symm i,?_,?_⟩
 · simp only [f₁]
   rw [Mark.actual_mark _ (by norm_num [firstData]) ab i,
    mul_assoc (b i-a i),first_coeff hp]
   norm_num [firstData,rpow_neg (dist_nonneg),rpow_two];ring
 · simp only [f₂]
   rw [Mark.actual_mark _ (by norm_num [secondData]) ab.symm i,
    mul_assoc (a i-b i),second_coeff hp,dist_comm b a]
   norm_num [secondData,rpow_neg (dist_nonneg),rpow_two];ring

def actualK(p:ℝ)(a:P)(x:P):ℝ:=(VectorExchange.K x a)^p
lemma actual_grad {p:ℝ}{x a:P}(hz:0<x 0)(ha:a 0=0)(i:Fin 4):
 dir (actualK p a) x i.succ = -2*p*(x i.succ-a i.succ)/(Q x a)*(actualK p a x):=by
 have pos:0<VectorExchange.K x a:=by unfold VectorExchange.K;exact div_pos hz (qpos hz ha)
 have D:= (kD hz ha i.succ).rpow_const (p:=p) (Or.inl (by simpa only [seg0] using pos.ne'))
 unfold dir actualK
 rw [D.deriv];simp only [seg0]
 unfold v
 have e:del i.succ 0=0:=by simp [del]
 rw [e,zero_sub,rpow_sub_one pos.ne']
 field_simp [hz.ne',pos.ne',(qpos hz ha).ne'] <;>ring
/-- Actual vector insertion at infinity: z^p is the lower-index
    boundary profile, z² is the inverse metric and z⁻⁵ the volume. -/
def currentDensity(p:ℝ)(a b:E4)(i:Fin 4)(Z:Point 4):ℝ:=
 Z.1^(-(5:ℝ))*Z.1^2*Z.1^p*
 (Kraw 2 Z.1 Z.2 a*dir (actualK p (coord 0 b)) (coord Z.1 Z.2) i.succ -
  Kraw p Z.1 Z.2 b*dir (actualK 2 (coord 0 a)) (coord Z.1 Z.2) i.succ)
lemma density_read {p:ℝ}(hp:2≤p)(a b:E4)(i:Fin 4){Z:Point 4}(hz:0<Z.1):
 currentDensity p a b i Z=4*f₁ p hp a b i Z-2*p*f₂ p hp a b i Z:=by
 rw [currentDensity,actual_grad (by simpa [coord0] using hz) (coord0 0 b),actual_grad (by simpa [coord0] using hz) (coord0 0 a)]
 unfold actualK VectorExchange.K
 simp only [qcoord,sub_zero,coord0,coordS]
 unfold f₁ f₂
 rw [frame_factor _ _ _ _ hz,frame_factor _ _ _ _ hz]
 let z:=Z.1
 let A:=z^2+dist Z.2 a^2
 let B:=z^2+dist Z.2 b^2
 have hA:0<A:=by unfold A z;positivity
 have hB:0<B:=by unfold B z;positivity
 have hz':0<z:=hz
 have F:(Kraw 2 z Z.2 a)=(z/A)^(2:ℝ):=by unfold Kraw A;rw [add_comm]
 have G:(Kraw p z Z.2 b)=(z/B)^p:=by unfold Kraw B;rw [add_comm]
 rw [F,G]
 change z^(-(5:ℝ))*z^2*z^p*((z/A)^(2:ℝ)*(-2*p*(Z.2 i-b i)/B*(z/B)^p)-(z/B)^p*(-2*(2:ℝ)*(Z.2 i-a i)/A*(z/A)^(2:ℝ)))=_
 have power: z^(-(5:ℝ))*z^2*z^p*((z/A)^(2:ℝ)*(z/B)^p)=z^(2*p-1)*(A^(-(2:ℝ))*B^(-p)):=by
   rw [div_rpow hz'.le hA.le,div_rpow hz'.le hB.le,rpow_neg hA.le,rpow_neg hB.le]
   have zp:z^(-(5:ℝ))*z^2*z^p*z^(2:ℝ)*z^p=z^(2*p-1):=by
      nth_rw 1 [←rpow_natCast]
      rw [←rpow_add hz',←rpow_add hz',←rpow_add hz',←rpow_add hz'];congr 1;ring
   linear_combination (A^(2:ℝ))⁻¹*(B^p)⁻¹*zp
 rw [show z^(-(5:ℝ))*z^2*z^p*((z/A)^(2:ℝ)*(-2*p*(Z.2 i-b i)/B*(z/B)^p)-(z/B)^p*(-2*(2:ℝ)*(Z.2 i-a i)/A*(z/A)^(2:ℝ)))=
    (z^(-(5:ℝ))*z^2*z^p*((z/A)^(2:ℝ)*(z/B)^p))*(4*(Z.2 i-a i)/A-2*p*(Z.2 i-b i)/B) by ring,power]
 have aeq:A^(-(3:ℝ))=A^(-(2:ℝ))/A:=by rw [show -(3:ℝ)=-(2:ℝ)-1 by norm_num,rpow_sub_one hA.ne']
 have beq:B^(-(p+1))=B^(-p)/B:=by rw [show -(p+1)= -p-1 by ring,rpow_sub_one hB.ne']
 change z^(2*p-1)*(A^(-(2:ℝ))*B^(-p))*(4*(Z.2 i-a i)/A-2*p*(Z.2 i-b i)/B)=
 4*((Z.2 i-a i)*(z^(2*(firstData p hp).u-1)*(A^(-(firstData p hp).a)*B^(-(firstData p hp).b))))-
 2*p*((Z.2 i-b i)*(z^(2*(secondData p hp).u-1)*(B^(-(secondData p hp).a)*A^(-(secondData p hp).b))))
 have h (d:Data 4): d.u=d.p+d.q+d.r-2:=by norm_num [Data.u]
 simp only [h,firstData,secondData,Data.a,Data.b]
 rw [show 1+(p-1)+2-2=p by ring,show 1+1+p-2=p by ring,show 1+(p-1)=p by ring,show 1+p=p+1 by ring,show 1+2=(3:ℝ) by norm_num,show 1+1=(2:ℝ) by norm_num,aeq,beq]
 ring
theorem real_current{p:ℝ}(hp:2≤p){a b:E4}(ab:a≠b)(i:Fin 4):
 Integrable (currentDensity p a b i) (halfSpace 4) ∧
 (∫ Z,currentDensity p a b i Z ∂halfSpace 4)=
  2*π^2/(p*(p+1))*(b i-a i)/dist a b^2:=by
 obtain ⟨L1,L2,V1,V2⟩:=two_marks hp ab i
 have H:currentDensity p a b i=ᵐ[halfSpace 4] fun Z=>4*f₁ p hp a b i Z-2*p*f₂ p hp a b i Z:=
   (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))))).mono (fun _ hz=>density_read hp a b i hz)
 refine ⟨((L1.const_mul 4).sub (L2.const_mul _)).congr H.symm,?_⟩
 rw [integral_congr_ae H,integral_sub (L1.const_mul _) (L2.const_mul _),integral_const_mul,integral_const_mul,V1,V2]
 have a:0<p:=by linarith
 field_simp [a.ne',(dist_pos.mpr ab).ne'] <;>ring
end AdS5CFT4.Protected.MixedExchange.VectorVertex
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.real_current
