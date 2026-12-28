import AdS5CFT4.Moduli.SE5DynamicTenTauEuler
noncomputable section
namespace AdS5CFT4.Moduli.SE5DynamicTenThreeFormEuler
open Complex Finset
open AdS5CFT4.Moduli.SE5ChiralScalarClosure (s sJet U z grad lift_weights eR)
open AdS5CFT4.Moduli.SE5DynamicChiralEuler (PhiRow scaledAxionRow thetaRow actual_div_coefficient)
open AdS5CFT4.Moduli.SE5DynamicChiralMatter (M N Q)
open AdS5CFT4.Moduli.SE5DynamicTenTauEuler (H0 F0 ldot phaseQ)
open AdS5CFT4.Moduli.SE5DynamicTenTauContraction (E eSign)
open scoped BigOperators
/-- Original IIB 1003.5642v2 A.6,A.8,3.5,B.6,B.7. In adapted SE5 frame with
 *10(M1 Ω)=-s⁻¹ *5M1 Ωη_A and *10(M0 Ωη_A)=s⁻¹ M0 vol5 Ω,
 J∧Ω=0, *KE Ω=Ω, dΩ=3iη∧Ω are exterior/Hodge inputs.
 The RR/NS complex (5,3) rows after Einstein rescale and division
 by original nonzero phase/dilaton factors, K1=-4ρ²Q. -/
def S(r u P b:ℝ):ℂ:=u+I*((r*Q P b:ℝ):ℂ)
def Dh(r b c:ℝ):ℂ:=((r/2:ℝ):ℂ)*(c+I*b)
lemma actual_light_modes(r u P b c:ℝ):
 M r u 0 0 0 0 P b c 0=S r u P b+Dh r b c ∧
 N r u 0 0 0 0 P b c 0=S r u P b-Dh r b c:=by
 constructor <;>apply Complex.ext <;>
 simp [M,N,S,Dh,Q,AdS5CFT4.Moduli.SE5DynamicChiralMatter.dp,AdS5CFT4.Moduli.SE5DynamicChiralMatter.dm,AdS5CFT4.Moduli.SE5DynamicChiralMatter.xp,AdS5CFT4.Moduli.SE5DynamicChiralMatter.xm,AdS5CFT4.Moduli.SE5DynamicChiralMatter.dz,AdS5CFT4.Moduli.SE5DynamicChiralMatter.dw,AdS5CFT4.Moduli.SE5DynamicChiralMatter.z,AdS5CFT4.Moduli.SE5DynamicChiralMatter.w,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;>norm_num <;>ring
def rrKin(r u P b c A D:ℝ):ℂ:=A*(((c/2:ℝ):ℂ)+I*P)*N r u 0 0 0 0 P b c 0+I*((D*Q P b:ℝ):ℂ)*M r u 0 0 0 0 P b c 0
def nsKin(r u P b c A D:ℝ):ℂ:=A*(((-c/2:ℝ):ℂ)+I*P)*M r u 0 0 0 0 P b c 0-I*((A*b:ℝ):ℂ)*N r u 0 0 0 0 P b c 0+I*((D*Q P b:ℝ):ℂ)*N r u 0 0 0 0 P b c 0
def plusKin(r u P b c A D:ℝ):ℂ:=(nsKin r u P b c A D+rrKin r u P b c A D)*(1/2:ℂ)
def minusKin(r u P b c A D:ℝ):ℂ:=(nsKin r u P b c A D-rrKin r u P b c A D)*(1/2:ℂ)
lemma actual_connection_source(r u P b c A D:ℝ):
 (plusKin r u P b c A D).re= -(A+D)*r*(Q P b)^2-A*r*(c^2+b^2)/4 ∧
 (plusKin r u P b c A D).im=(A+D)*Q P b*u ∧
 (minusKin r u P b c A D).re= -A*(c*u+r*b^2)/2+D*r*Q P b*b/2 ∧
 (minusKin r u P b c A D).im= -A*(b*u-r*b*c)/2-D*r*Q P b*c/2:=by
 obtain ⟨hM,hN⟩:=actual_light_modes r u P b c
 refine ⟨?_,?_,?_,?_⟩ <;>simp only [plusKin,minusKin,rrKin,nsKin,hM,hN] <;>
 simp [S,Dh,Q,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im] <;>norm_num <;>ring
lemma actual_lorentz_source(r A D:ℝ)(u P b c:E→ℝ):
 (∑i:E,eSign i*(plusKin r (u i) (P i) (b i) (c i) A D).re)= -(A+D)*r*ldot (phaseQ P b) (phaseQ P b)-A*r*(ldot c c+ldot b b)/4 ∧
 (∑i:E,eSign i*(plusKin r (u i) (P i) (b i) (c i) A D).im)=(A+D)*ldot u (phaseQ P b) ∧
 (∑i:E,eSign i*(minusKin r (u i) (P i) (b i) (c i) A D).re)= -A*(ldot u c+r*ldot b b)/2+D*r*ldot (phaseQ P b) b/2 ∧
 (∑i:E,eSign i*(minusKin r (u i) (P i) (b i) (c i) A D).im)= -A*(ldot u b-r*ldot b c)/2-D*r*ldot (phaseQ P b) c/2:=by
 have H(i:E):=actual_connection_source r (u i) (P i) (b i) (c i) A D
 refine ⟨?_,?_,?_,?_⟩
 · simp_rw [fun i:E => (H i).1];simp [ldot,phaseQ,Fin.sum_univ_succ] <;>ring
 · simp_rw [fun i:E => (H i).2.1];simp [ldot,phaseQ,Fin.sum_univ_succ] <;>ring
 · simp_rw [fun i:E => (H i).2.2.1];simp [ldot,phaseQ,Fin.sum_univ_succ] <;>ring
 · simp_rw [fun i:E => (H i).2.2.2];simp [ldot,phaseQ,Fin.sum_univ_succ] <;>ring
def mass(r:ℝ):ℝ:=r*(-9/s r+12*z r/(s r)^2)
lemma actual_internal_source(r:ℝ):
 -I*(3*I*((1/s r:ℝ):ℂ)*F0 r+((4*z r/(s r)^2:ℝ):ℂ)*H0 r)=(mass r:ℂ) ∧
 3*I*((1/s r:ℝ):ℂ)*H0 r-((4*z r/(s r)^2:ℝ):ℂ)*F0 r=(mass r:ℂ):=by
 have E:4*z r/(s r)^2=4*(z r/(s r)^2):=by ring
 have M0:mass r=r*(-9*(1/s r)+12*(z r/(s r)^2)):=by unfold mass;ring
 rw [E,M0]
 generalize 1/s r = A
 generalize z r/(s r)^2 = B
 constructor <;>apply Complex.ext <;>simp [H0,F0,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;>ring
lemma actual_phase_coefficient(r:ℝ)(hs:0<s r):HasDerivAt (fun v=>v^2/(s v)^2) (2*r*(1+4*r^2)/(s r)^3) r:=by
 have E0:(fun v=>v^2/(s v)^2)=(fun v=>(v/s v)^2):=by funext v;rw [div_pow]
 rw [E0]
 apply ((actual_div_coefficient r hs).fun_pow 2).congr_deriv
 norm_num <;>field_simp [hs.ne'] <;>ring
lemma actual_inverse_s(r:ℝ)(hs:0<s r):HasDerivAt (fun v=>1/s v) (8*r/(s r)^2) r:=by
 apply (((hasDerivAt_const r (1:ℝ)).div (sJet r) hs.ne')).congr_deriv;ring
def plusRe(r X Y B H:ℝ):ℝ:=B/s r+8*r*X/(s r)^2-r*Y/s r-8*r^3*Y/(s r)^2-r*H/(4*s r)+mass r
def plusIm(r dQ uQ:ℝ):ℝ:=r/s r*dQ+(1+4*r^2)/(s r)^2*uQ+uQ/s r+8*r^2/(s r)^2*uQ
def minusRe(r Dc uc b2 Qb:ℝ):ℝ:=(r/s r*Dc+(1+4*r^2)/(s r)^2*uc)/2-uc/(2*s r)-r*b2/(2*s r)+4*r^3/(s r)^2*Qb
def minusIm(r Db ub bc Qc:ℝ):ℝ:=(r/s r*Db+(1+4*r^2)/(s r)^2*ub)/2-ub/(2*s r)+r*bc/(2*s r)-4*r^3/(s r)^2*Qc
def thetaDiv(r dQ uQ:ℝ):ℝ:=r^2/(s r)^2*dQ+2*r*(1+4*r^2)/(s r)^3*uQ
lemma actual_radial_potential(r:ℝ)(hs:0<s r):grad (U r) (-U r) r 0 0 1= -48*r*(1-12*r^2)/(s r)^2:=by
 obtain ⟨a,b,c,d⟩:=lift_weights r hs;unfold grad;rw [a,b,c,d];field_simp [hs.ne'];unfold s z;ring
theorem actual_original_rows(r X Y B H dQ uQ Dc uc b2 Qb Db ub bc Qc:ℝ)(hs:0<s r):
 16*plusRe r X Y B H=eR r X Y B-4*r/s r*H ∧
 16*r/s r*plusIm r dQ uQ=thetaRow (thetaDiv r dQ uQ) ∧
 minusRe r Dc uc b2 Qb=r/2*PhiRow r Dc uc b2 Qb ∧
 minusIm r Db ub bc Qc=r/2*(scaledAxionRow r Db ub bc Qc (thetaDiv r dQ uQ)+thetaRow (thetaDiv r dQ uQ)/2):=by
 refine ⟨?_,?_,?_,?_⟩
 · unfold plusRe mass eR;rw [actual_radial_potential r hs];field_simp [hs.ne'];unfold s z;ring
 · unfold plusIm thetaRow thetaDiv;field_simp [hs.ne'];unfold s;ring
 · unfold minusRe PhiRow;field_simp [hs.ne'];unfold s;ring
 · unfold minusIm scaledAxionRow thetaRow;field_simp [hs.ne'];unfold s;ring
#print axioms actual_light_modes
#print axioms actual_connection_source
#print axioms actual_lorentz_source
#print axioms actual_internal_source
#print axioms actual_phase_coefficient
#print axioms actual_inverse_s
#print axioms actual_original_rows
end AdS5CFT4.Moduli.SE5DynamicTenThreeFormEuler
