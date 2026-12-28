import AdS5CFT4.Moduli.SE5DynamicTenTauContraction
import AdS5CFT4.Moduli.SE5DynamicChiralEuler
noncomputable section
namespace AdS5CFT4.Moduli.SE5DynamicTenTauEuler
open Finset Complex Real AdS5CFT4.Moduli.SE5DynamicTenTauContraction
open AdS5CFT4.Moduli.SE5DynamicChiralMatter (M N mn k Q)
open AdS5CFT4.Moduli.SE5DynamicChiralEuler (PhiRow scaledAxionRow thetaRow)
open AdS5CFT4.Moduli.SE5ChiralScalarClosure (s)
open scoped BigOperators
def ldot(u v:E→ℝ):ℝ:=∑i:E,eSign i*u i*v i
def phaseQ(P b:E→ℝ):E→ℝ:=fun i=>Q (P i) (b i)
def Hmode(r:ℝ)(u P b c:E→ℝ):ExtMode:=fun i=>M r (u i) 0 0 0 0 (P i) (b i) (c i) 0
def Fmode(r:ℝ)(u P b c:E→ℝ):ExtMode:=fun i=>Complex.I*N r (u i) 0 0 0 0 (P i) (b i) (c i) 0
def H0(r:ℝ):ℂ:=3*Complex.I*r
def F0(r:ℝ):ℂ:= -3*r
lemma actual_internal_tau_null(r:ℝ):rePair (F0 r) (F0 r)=rePair (H0 r) (H0 r) ∧ rePair (H0 r) (F0 r)=0:=by
 constructor <;>simp [rePair,H0,F0,Complex.mul_re,Complex.mul_im] <;>ring
lemma actual_mixed_tau_difference(r:ℝ)(u P b c:E→ℝ)(i:E):
 rePair (Fmode r u P b c i) (Fmode r u P b c i)-rePair (Hmode r u P b c i) (Hmode r u P b c i)= -2*r*(u i*c i)-2*r^2*(Q (P i) (b i)*b i):=by
 unfold Hmode Fmode rePair M N Q AdS5CFT4.Moduli.SE5DynamicChiralMatter.dp AdS5CFT4.Moduli.SE5DynamicChiralMatter.dm AdS5CFT4.Moduli.SE5DynamicChiralMatter.xp AdS5CFT4.Moduli.SE5DynamicChiralMatter.xm AdS5CFT4.Moduli.SE5DynamicChiralMatter.dz AdS5CFT4.Moduli.SE5DynamicChiralMatter.dw AdS5CFT4.Moduli.SE5DynamicChiralMatter.z AdS5CFT4.Moduli.SE5DynamicChiralMatter.w
 simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im] <;>norm_num <;>ring
lemma actual_mixed_tau_cross(r:ℝ)(u P b c:E→ℝ)(i:E):
 rePair (Hmode r u P b c i) (Fmode r u P b c i)=r*(u i*b i)-r^2*(c i*Q (P i) (b i)):=by
 unfold Hmode Fmode rePair M N Q AdS5CFT4.Moduli.SE5DynamicChiralMatter.dp AdS5CFT4.Moduli.SE5DynamicChiralMatter.dm AdS5CFT4.Moduli.SE5DynamicChiralMatter.xp AdS5CFT4.Moduli.SE5DynamicChiralMatter.xm AdS5CFT4.Moduli.SE5DynamicChiralMatter.dz AdS5CFT4.Moduli.SE5DynamicChiralMatter.dw AdS5CFT4.Moduli.SE5DynamicChiralMatter.z AdS5CFT4.Moduli.SE5DynamicChiralMatter.w
 simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im] <;>norm_num <;>ring
lemma actual_dilaton_source(w r:ℝ)(hw:0<w)(u P b c:E→ℝ):
 raw w (Fmode r u P b c) (Fmode r u P b c) (F0 r) (F0 r)-raw w (Hmode r u P b c) (Hmode r u P b c) (H0 r) (H0 r)=48/w*(-2*r*ldot u c-2*r^2*ldot (phaseQ P b) b):=by
 rw [actual_full_pair w hw,actual_full_pair w hw,(actual_internal_tau_null r).1]
 have H:(∑i:E,eSign i*rePair (Fmode r u P b c i) (Fmode r u P b c i))-(∑i:E,eSign i*rePair (Hmode r u P b c i) (Hmode r u P b c i))= -2*r*ldot u c-2*r^2*ldot (phaseQ P b) b:=by
  rw [←sum_sub_distrib];unfold ldot phaseQ
  simp_rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro i _;rw [←mul_sub,actual_mixed_tau_difference];ring
 linear_combination (48/w)*H
lemma actual_axion_source(w r:ℝ)(hw:0<w)(u P b c:E→ℝ):
 raw w (Hmode r u P b c) (Fmode r u P b c) (H0 r) (F0 r)=48/w*(r*ldot u b-r^2*ldot c (phaseQ P b)):=by
 rw [actual_full_pair w hw,(actual_internal_tau_null r).2,add_zero]
 congr 1;unfold ldot phaseQ
 simp_rw [mul_sum,←sum_sub_distrib]
 apply sum_congr rfl;intro i _;rw [actual_mixed_tau_cross];ring
lemma actual_external_density(w d ρang J:ℝ)(hw:0<w):
 ρang*d*sqrt |(Matrix.diagonal (metG w)).det| *(w*J)=ρang*d*J:=by
 rw [actual_warp_volume w hw];field_simp [hw.ne'] <;>ring
lemma actual_external_flux_derivative(w d J:ℝ→ℝ)(ρang t:ℝ)(hw:∀x,0<w x):
 deriv (fun x=>ρang*d x*sqrt |(Matrix.diagonal (metG (w x))).det| *(w x*J x)) t=deriv (fun x=>ρang*d x*J x) t:=by
 congr 1;funext x;exact actual_external_density (w x) (d x) ρang (J x) (hw x)
lemma actual_divergence_read(w d ρang D:ℝ)(hw:0<w)(hd:0<d)(hρ:0<ρang):
 (ρang*D)/(ρang*d*sqrt |(Matrix.diagonal (metG w)).det|)=w*(D/d):=by
 rw [actual_warp_volume w hw];field_simp [hw.ne',hd.ne',hρ.ne'] <;>ring
def dil10(w r Dc:ℝ)(u P b c:E→ℝ):ℝ:=w*(Dc-ldot b b)+(raw w (Hmode r u P b c) (Hmode r u P b c) (H0 r) (H0 r)-raw w (Fmode r u P b c) (Fmode r u P b c) (F0 r) (F0 r))/12
def ax10(w r Db:ℝ)(u P b c:E→ℝ):ℝ:=w*(Db+ldot b c)+raw w (Hmode r u P b c) (Fmode r u P b c) (H0 r) (F0 r)/6
theorem actual_original_tau_eom(w r Dc Db T:ℝ)(hw:0<w)(hs:0<s r)(h:w^2=s r)(u P b c:E→ℝ):
 dil10 w r Dc u P b c=w*s r*PhiRow r Dc (ldot u c) (ldot b b) (ldot (phaseQ P b) b) ∧
 ax10 w r Db u P b c=w*s r*(scaledAxionRow r Db (ldot u b) (ldot b c) (ldot c (phaseQ P b)) T+thetaRow T/2):=by
 constructor
 · unfold dil10 PhiRow
   have E:=actual_dilaton_source w r hw u P b c
   have rev:raw w (Hmode r u P b c) (Hmode r u P b c) (H0 r) (H0 r)-raw w (Fmode r u P b c) (Fmode r u P b c) (F0 r) (F0 r)= -(48/w*(-2*r*ldot u c-2*r^2*ldot (phaseQ P b) b)):=by linarith
   rw [rev,←h];field_simp [hw.ne'];ring
 · unfold ax10 scaledAxionRow thetaRow
   rw [actual_axion_source w r hw,←h];field_simp [hw.ne'];ring
#print axioms actual_internal_tau_null
#print axioms actual_mixed_tau_difference
#print axioms actual_mixed_tau_cross
#print axioms actual_dilaton_source
#print axioms actual_axion_source
#print axioms actual_external_flux_derivative
#print axioms actual_divergence_read
#print axioms actual_original_tau_eom
end AdS5CFT4.Moduli.SE5DynamicTenTauEuler
