import AdS5CFT4.Moduli.SE5DynamicMixedEinstein
import AdS5CFT4.Moduli.SE5DynamicTenThreeFormEuler
import AdS5CFT4.Moduli.SE5DynamicDiagonalThreeStress
noncomputable section
namespace AdS5CFT4.Moduli.SE5DynamicDiagonalEinstein
open Finset
open AdS5CFT4.Moduli.SE5DynamicTenTauContraction (E invI)
open AdS5CFT4.Moduli.RomansSE5 (I e two)
open AdS5CFT4.Moduli.SE5DynamicF5Bianchi (J topW actual_J2)
open AdS5CFT4.Moduli.SE5DynamicMixedEinstein (Jnorm actual_Jnorm)
open AdS5CFT4.Moduli.SE5ChiralScalarClosure (s z U boxU eR)
open AdS5CFT4.Moduli.SE5DynamicTenThreeFormEuler (actual_radial_potential)
open AdS5CFT4.Moduli.SE5DynamicChiralMatter (Q)
open AdS5CFT4.Moduli.SE5DynamicTenTauEuler (ldot phaseQ)
open scoped BigOperators
/-- Physical original 1003.5642v2 B.2/A.10 diagonal F5 stress.
 Adapted g10 = gE/w + w gKE + η_A²/w. Contraction of four remaining
 legs carries 4!/96=1/4. Lorentz identities ⟨*α,*β⟩=−⟨α,β⟩,
 ⟨ι_a*α,ι_b*α⟩=−g_ab⟨α,α⟩+⟨ι_aα,ι_bα⟩ and product-form orthogonal
 support rules are explicit geometric input. Original metric B.13
 plus Weyl transformations standard input; independent coefficient tests below. -/
def Janchor(w:ℝ)(i j:I):ℝ:=∑k:I,invI w k*J i k*J j k
lemma actual_Janchor(w:ℝ)(hw:0<w)(i j:I):Janchor w i j=if i=j∧i≠4 then 1/w else 0:=by
 fin_cases i <;>fin_cases j <;>norm_num [Janchor,invI,J,two,e,Fin.sum_univ_succ]
def fiveExt(w Z k l kn C f2 g:ℝ):ℝ:=(-(4*Z/w^4)^2*w^4*g+(topW J J)^2/w^4*k*l+(-2/w^4)^2*w^4*(k*l-g*kn)+w^2*Jnorm w*(C-g*f2)+w^2*Jnorm w*C)/4
def fiveKE(w Z kn f2:ℝ)(i:I):ℝ:=((2*Z)^2*(topW J J)^2/w^2+kn*(topW J J)^2/w^2+w^3*Janchor w i i*(-f2)+w^3*Janchor w i i*f2)/4
def fiveEta(w Z kn f2:ℝ):ℝ:=((2*Z)^2*(topW J J)^2/w^4+(-2/w^4)^2*w^4*(-kn)+w^2*Jnorm w*f2)/4
lemma actual_fiveExt(w Z k l kn C f2 g:ℝ)(hw:0<w):fiveExt w Z k l kn C f2 g= -4*Z^2/w^4*g+(2*k*l-g*kn)/w^4+C-g*f2/2:=by
 unfold fiveExt;rw [actual_J2,actual_Jnorm w hw];field_simp [hw.ne'] <;>ring
lemma actual_fiveKE(w Z kn f2:ℝ)(i:I)(hw:0<w)(hi:i≠4):fiveKE w Z kn f2 i=(4*Z^2+kn)/w^2:=by
 unfold fiveKE;rw [actual_J2];field_simp [hw.ne'] <;>ring
lemma actual_fiveEta(w Z kn f2:ℝ)(hw:0<w):fiveEta w Z kn f2=(4*Z^2-kn)/w^4+f2/2:=by
 unfold fiveEta;rw [actual_J2,actual_Jnorm w hw];field_simp [hw.ne'] <;>ring
lemma actual_external_Ricci_read(R Ub Up U2 box Fdot g:ℝ):
 (R+3*Ub+g*box+3*(Up-g*U2))-3*(Ub+2*Up-g*U2)-5*Up-Fdot/2=R+g*box-8*Up-Fdot/2:=by ring
lemma actual_internal_Ricci_read(w U2 box f2:ℝ)(hw:0<w):
 w*(6/w-2/w^3-w*(box-3*U2)-3*w*U2)=6-2/w^2-w^2*box ∧
 (1/w)*(4/w^3+w*(box-3*U2)+3*w*U2+w*f2/2)=4/w^4+box+f2/2:=by
 constructor <;>field_simp [hw.ne'] <;>ring
def traceD(r X Y H:ℝ):ℝ:=2*(X+r^2*Y)+r^2*H/2
def pairD(r u v q Q0 b B c C:ℝ):ℝ:=2*(u*v+r^2*q*Q0)+r^2*(b*B+c*C)/2
open AdS5CFT4.Moduli.SE5DynamicDiagonalThreeStress (HA FA modeTrace T actual_light_trace actual_light_pair actual_internal_pair actual_stress_ext actual_stress_int stress eta)
open AdS5CFT4.Moduli.SE5DynamicF5Bianchi (h0 f0 hm fm)
lemma actual_T_read(r:ℝ)(u P b c:E→ℝ):T (HA r u P b c) (FA r u P b c) (h0 r) (f0 r)=traceD r (ldot u u) (ldot (phaseQ P b) (phaseQ P b)) (ldot c c+ldot b b)+18*r^2:=by
 unfold T traceD;rw [actual_light_trace];have H:=actual_internal_pair r;linarith
lemma actual_threeExt(w r:ℝ)(hw:0<w)(u P b c:E→ℝ)(i j:E):
 stress w (HA r u P b c) (FA r u P b c) (h0 r) (f0 r) (.inl i) (.inl j)=
 (4*pairD r (u i) (u j) (Q (P i) (b i)) (Q (P j) (b j)) (b i) (b j) (c i) (c j)-eta i j*(traceD r (ldot u u) (ldot (phaseQ P b) (phaseQ P b)) (ldot c c+ldot b b)+18*r^2))/w^2:=by
 rw [actual_stress_ext w hw,actual_T_read];simp only [HA,FA];rw [actual_light_pair];unfold pairD;ring
lemma actual_threeKE(w r:ℝ)(hw:0<w)(u P b c:E→ℝ)(i:I)(hi:i≠4):
 stress w (HA r u P b c) (FA r u P b c) (h0 r) (f0 r) (.inr i) (.inr i)=traceD r (ldot u u) (ldot (phaseQ P b) (phaseQ P b)) (ldot c c+ldot b b)+18*r^2:=by
 rw [actual_stress_int w hw];simp [hi,actual_T_read]
lemma actual_threeEta(w r:ℝ)(hw:0<w)(u P b c:E→ℝ):
 stress w (HA r u P b c) (FA r u P b c) (h0 r) (f0 r) (.inr 4) (.inr 4)=(54*r^2-traceD r (ldot u u) (ldot (phaseQ P b) (phaseQ P b)) (ldot c c+ldot b b))/w^2:=by
 rw [actual_stress_int w hw];simp only [ite_true]
 have H:=actual_internal_pair r
 have L:=actual_light_trace r u P b c
 unfold traceD;rw [H];congr 1;linarith
def radial(r X Y B H:ℝ):ℝ:=eR r X Y B-4*r/s r*H
def keResidual(w r X Y B H f2:ℝ)(i:I):ℝ:=6-2/w^2-w^2*boxU r X B-(traceD r X Y H+18*r^2)-fiveKE w (z r) (16*r^4*Y) f2 i
def etaResidual(w r X Y B H f2:ℝ):ℝ:=4/w^4+boxU r X B+f2/2-(54*r^2-traceD r X Y H)/w^2-fiveEta w (z r) (16*r^4*Y) f2
theorem actual_internal_Einstein(w r X Y B H f2:ℝ)(hw:0<w)(hs:0<s r)(W:w^2=s r)(i:I)(hi:i≠4):
 keResidual w r X Y B H f2 i=r*s r/8*radial r X Y B H ∧
 etaResidual w r X Y B H f2= -r/8*radial r X Y B H:=by
 have W4:w^4=(s r)^2:=by rw [←W];ring
 constructor
 · unfold keResidual radial;rw [actual_fiveKE w (z r) (16*r^4*Y) f2 i hw hi,W];unfold traceD boxU eR;rw [actual_radial_potential r hs];field_simp [hs.ne'];unfold s z;ring
 · unfold etaResidual radial;rw [actual_fiveEta w (z r) (16*r^4*Y) f2 hw,W4,W];unfold traceD boxU eR;rw [actual_radial_potential r hs];field_simp [hs.ne'];unfold s z;ring
def extResidual(w r X Y B H R g u v q Q0 b b0 c c0 Fdot f2:ℝ):ℝ:=
 R+g*boxU r X B-8*((-2*r/s r)^2*u*v)-Fdot/2-(b*b0+c*c0)/2-(4*pairD r u v q Q0 b b0 c c0-g*(traceD r X Y H+18*r^2))/w^2-fiveExt w (z r) (-4*r^2*q) (-4*r^2*Q0) (16*r^4*Y) Fdot f2 g
def retainedRicci(r g u v q Q0 b b0 c c0 Fdot f2:ℝ):ℝ:=8/(s r)^2*(u*v+r^2*q*Q0)+(b*b0+c*c0)/(2*s r)+(3/2)*Fdot-g*(f2/2+4*z r/(s r)^2)
theorem actual_external_Einstein(w r X Y B H R g u v q Q0 b b0 c c0 Fdot f2:ℝ)(hw:0<w)(hs:0<s r)(W:w^2=s r)(i:I)(hi:i≠4):
 extResidual w r X Y B H R g u v q Q0 b b0 c c0 Fdot f2=R-retainedRicci r g u v q Q0 b b0 c c0 Fdot f2-g*keResidual w r X Y B H f2 i/s r:=by
 have W4:w^4=(s r)^2:=by rw [←W];ring
 unfold extResidual retainedRicci keResidual
 rw [actual_fiveExt w (z r) (-4*r^2*q) (-4*r^2*Q0) (16*r^4*Y) Fdot f2 g hw,actual_fiveKE w (z r) (16*r^4*Y) f2 i hw hi,W4,W]
 unfold pairD traceD;field_simp [hs.ne'];unfold s z;ring
#print axioms actual_Janchor
#print axioms actual_fiveExt
#print axioms actual_fiveKE
#print axioms actual_fiveEta
#print axioms actual_external_Ricci_read
#print axioms actual_internal_Ricci_read
#print axioms actual_T_read
#print axioms actual_threeExt
#print axioms actual_threeKE
#print axioms actual_threeEta
#print axioms actual_internal_Einstein
#print axioms actual_external_Einstein
end AdS5CFT4.Moduli.SE5DynamicDiagonalEinstein
