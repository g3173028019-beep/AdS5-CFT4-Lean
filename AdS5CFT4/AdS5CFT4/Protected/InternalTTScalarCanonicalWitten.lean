import AdS5CFT4.Protected.ContactAllPositions
import AdS5CFT4.Protected.RoundFiveMoments
noncomputable section
namespace AdS5CFT4.Protected.InternalTTCanonical
open Matrix Finset Complex Real MeasureTheory
open AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.RoundFive (S angular)
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev CM(ι:Type*):=Matrix ι ι ℂ
abbrev RM(ι:Type*):=Matrix ι ι ℝ
def wave(H:CM ι)(a:ℂ):RM ι:=fun i j=>2*(a*H i j).re
def angNorm(H:CM ι):ℝ:=∑i:ι,∑j:ι,normSq (H i j)
lemma wave_trace(H:CM ι)(a:ℂ)(ht:H.trace=0):(wave H a).trace=0:=by
 unfold wave Matrix.trace Matrix.diag at *
 rw [←Finset.mul_sum,←Complex.re_sum,←Finset.mul_sum,ht,mul_zero,Complex.zero_re,mul_zero]
lemma wave_squared_trace(H:CM ι)(a:ℂ)(hs:∀i j,H i j=H j i)(hz:(∑i:ι,∑j:ι,H i j*H i j)=0):
 ((wave H a)*(wave H a)).trace=2*normSq a*angNorm H:=by
 have XX:(∑i:ι,∑j:ι,(a*H i j)*(a*H i j))=0:=by
   have E(i j:ι):(a*H i j)*(a*H i j)=a^2*(H i j*H i j):=by ring
   simp_rw [E,←Finset.mul_sum];rw [hz,mul_zero]
 have XR:(∑i:ι,∑j:ι,((a*H i j)*(a*H i j)).re)=0:=by
   simpa [Complex.re_sum] using congrArg Complex.reAddGroupHom XX
 have Z(z:ℂ):(2*z.re)*(2*z.re)=2*normSq z+2*(z*z).re:=by simp [normSq_apply,Complex.mul_re];ring
 unfold Matrix.trace Matrix.diag angNorm
 simp only [Matrix.mul_apply,wave]
 simp_rw [show ∀i j,(2*(a*H i j).re)*(2*(a*H j i).re)=(2*(a*H i j).re)*(2*(a*H i j).re) by intro i j;rw [hs j i],Z,normSq_mul,Finset.sum_add_distrib,←Finset.mul_sum]
 rw [XR,mul_zero,add_zero];ring
/-- Original EH radial Gauss–Codazzi term, standard boundary
total derivative separated; selected spacelike external jet. -/
def metric(D:RM ι)(t:ℝ):RM ι:=1+t • D
def raisedK(D:RM ι)(t:ℝ):RM ι:=(1/2:ℝ) • ((metric D t)⁻¹*D)
def radDen(D:RM ι)(t:ℝ):ℝ:=sqrt |(metric D t).det| *((raisedK D t).trace^2-(raisedK D t*raisedK D t).trace)
theorem actual_EH_radial(H:CM ι)(a:ℂ)(ht:H.trace=0)(hs:∀i j,H i j=H j i)(hz:(∑i:ι,∑j:ι,H i j*H i j)=0):
 radDen (wave H a) 0= -(normSq a*angNorm H)/2:=by
 have E:raisedK (wave H a) 0=(1/2:ℝ) • wave H a:=by simp [raisedK,metric]
 unfold radDen;rw [E,trace_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,wave_trace H a ht,wave_squared_trace H a hs hz]
 simp [metric];ring
/-- Actual measured kinetic of higher TT physical packet; previously
verified actual angle conditions and Jt are explicitly supplied. -/
theorem actual_measured_EH(P:ℝ)(H:S→CM ι)(a:ℂ)(ht:∀s,(H s).trace=0)(hs:∀s i j,H s i j=H s j i)(hz:∀s,(∑i:ι,∑j:ι,H s i j*H s i j)=0):
 P*(∫s:S,radDen (wave (H s) a) 0 ∂angular)= -(P/2)*(∫s:S,angNorm (H s) ∂angular)*normSq a:=by
 simp_rw [actual_EH_radial _ _ (ht _) (hs _) (hz _)]
 simp_rw [show ∀x:ℝ, -(normSq a*x)/2=(-(normSq a)/2)*x by intro x;ring]
 rw [integral_const_mul];ring
def Jt(k:ℝ):ℝ:=8*π^3/((k-1)*(k+2))
def Jf(k:ℝ):ℝ:=2*π^3/((k+1)*(k+2))
def Gaunt(k:ℝ):ℝ:= -16*π^3/((k+1)*(k+2))
def tScale(P k:ℝ):ℝ:=(sqrt (P*Jt k/2))⁻¹
def fScale(P k:ℝ):ℝ:=(sqrt (2*P*Jf k))⁻¹
lemma jtpos(k:ℝ)(hk:2≤k):0<Jt k:=by
 unfold Jt
 have A:0<k-1:=by linarith
 have B:0<k+2:=by linarith
 positivity
lemma jfpos(k:ℝ)(hk:0≤k):0<Jf k:=by unfold Jf;positivity
lemma tsq(P k:ℝ)(hp:0<P)(hk:2≤k):tScale P k^2=(P*Jt k/2)⁻¹:=by
 unfold tScale;rw [inv_pow,sq_sqrt (div_nonneg (mul_nonneg hp.le (jtpos k hk).le) (by norm_num))]
lemma fsq(P k:ℝ)(hp:0<P)(hk:0≤k):fScale P k^2=(2*P*Jf k)⁻¹:=by
 unfold fScale;rw [inv_pow,sq_sqrt (mul_nonneg (by positivity) (jfpos k hk).le)]
theorem physical_kinetic_scale(P k:ℝ)(hp:0<P)(hk:2≤k)(H:S→CM ι)(a:ℂ)(ht:∀s,(H s).trace=0)(hs:∀s i j,H s i j=H s j i)(hz:∀s,(∑i:ι,∑j:ι,H s i j*H s i j)=0)(hJ:(∫s:S,angNorm (H s) ∂angular)=Jt k):
 P*(∫s:S,radDen (wave (H s) ((tScale P k:ℂ)*a)) 0 ∂angular)= -normSq a:=by
 rw [actual_measured_EH _ _ _ ht hs hz,hJ,normSq_mul,normSq_ofReal,←pow_two,tsq P k hp hk]
 field_simp [hp.ne',(jtpos k hk).ne'] <;>ring
/-- Actual prior oriented Cayley source 2P*Gaunt, canonical scalar
−2P Jf derivative coefficients and metric measured normalization. -/
def g(P k:ℝ):ℝ:=2*P*tScale P k*fScale P k*fScale P 2*Gaunt k
theorem absolute_g_square(P k:ℝ)(hp:0<P)(hk:2≤k):g P k^2=192*(k-1)/((k+1)*P*π^3):=by
 unfold g
 simp only [mul_pow,tsq P k hp hk,fsq P k hp (by linarith),fsq P 2 hp (by norm_num)]
 unfold Gaunt Jf Jt
 have A:k-1≠0:=by linarith
 have B:k+1≠0:=by linarith
 have D:k+2≠0:=by linarith
 field_simp [hp.ne',A,B,D,Real.pi_ne_zero];ring
def weights(d:ℝ)(hd:6≤d):Data 4:=⟨d-3,3,3,by linarith,by norm_num,by norm_num,by norm_num;linarith⟩
theorem actual_D_contact(d:ℝ)(hd:6≤d){a b c:AdS5CFT4.Protected.Witten.E 4}(hab:a≠b)(hbc:b≠c)(hac:a≠c):
 Integrable (fullDensity (weights d hd) a b c) (halfSpace 4) ∧
 fullIntegral (weights d hd) a b c=contactCoefficient (weights d hd)*(dist a b)^(-2*(d-3))*(dist b c)^(-(6:ℝ))*(dist a c)^(-(6:ℝ)):=by
 refine ⟨full_integrable _ hab hbc hac,?_⟩
 rw [contact_three _ hab hbc hac];norm_num [weights];ring
lemma coefficient(d:ℝ)(hd:6≤d):contactCoefficient (weights d hd)=π^2*d/(60*(d-1)*(d-2)*(d-3)):=by
 unfold contactCoefficient weights Data.a Data.b Data.c Data.u
 norm_num
 have A:0<d-3:=by linarith
 have B:0<d-2:=by linarith
 have E:0<d-1:=by linarith
 have F:0<d:=by linarith
 have G1:Real.Gamma d=(d-1)*Real.Gamma (d-1):=by rw [←Real.Gamma_add_one E.ne'];congr 1;ring
 have G2:Real.Gamma (d-1)=(d-2)*Real.Gamma (d-2):=by rw [←Real.Gamma_add_one B.ne'];congr 1;ring
 have G3:Real.Gamma (d-2)=(d-3)*Real.Gamma (d-3):=by rw [←Real.Gamma_add_one A.ne'];congr 1;ring
 rw [show d+3-(2:ℝ)=d+1 by ring,Real.Gamma_add_one F.ne']
 norm_num [Real.Gamma_nat_eq_factorial,G1,G2,G3]
 field_simp [A.ne',B.ne',E.ne',(Real.Gamma_pos_of_pos A).ne'];ring
def dirC(d:ℝ):ℝ:=(d-1)*(d-2)/π^2
def unitSq(P k:ℝ)(hk:2≤k):ℝ:=
 (g P k)^2*(contactCoefficient (weights (k+4) (by linarith))*(dirC (k+4))^2*dirC 6)^2/
 (((2*(k+4)-4)*dirC (k+4))^2*(8*dirC 6))
/-- Canonical projected selected complex three-point, standard external
Dirichlet normalization input; no other diagrams assumed zero. -/
theorem selected_unit_OPE(P k N:ℝ)(hk:2≤k)(hN:0<N)(hp:P=N^2/(8*π^5)):
 unitSq P k hk=4*(k-1)*(k+4)^2/(15*N^2*(k+1)^3*(k+2)^2):=by
 have hP:0<P:=by rw [hp];positivity
 unfold unitSq
 rw [absolute_g_square P k hP hk,coefficient (k+4) (by linarith),hp]
 unfold dirC
 have A:2*(k+4)-4≠0:=by linarith
 field_simp [hN.ne',Real.pi_ne_zero,show k+1≠0 by linarith,show k+2≠0 by linarith,show k+3≠0 by linarith,A]
 ring_nf
 have hk0:0≤k:=by linarith
 have KN:96+k*368+k^2*568+k^3*452+k^4*196+k^5*44+k^6*4≠0:=by positivity
 field_simp [KN] <;>ring
#print axioms actual_EH_radial
#print axioms physical_kinetic_scale
#print axioms actual_D_contact
#print axioms selected_unit_OPE
end AdS5CFT4.Protected.InternalTTCanonical
