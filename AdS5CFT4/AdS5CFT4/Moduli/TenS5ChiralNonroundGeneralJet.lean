import AdS5CFT4.Moduli.TenS5ChiralNonroundKinetic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundGeneralJet
open Finset Matrix Real AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralNonroundKinetic (ThreeR dressed rawRad actual_diag_lower actual_diag_z actual_lower_weight zSq)
open scoped BigOperators Matrix
def dPath(d s:Vec)(t:ℝ)(i:Axis):ℝ:=d i*exp (s i*t)
def zPath(d s y:Vec)(t:ℝ)(i:Axis):ℝ:=dPath d s t i*y i
def z0(d y:Vec)(i:Axis):ℝ:=d i*y i
def Δ0(d y:Vec):ℝ:=∑i:Axis,z0 d y i^2
def Δpath(d s y:Vec)(t:ℝ):ℝ:=∑i:Axis,zPath d s y t i^2
def q(d s y:Vec):ℝ:=(∑i:Axis,s i*z0 d y i^2)/Δ0 d y
lemma actual_d0(d s:Vec)(i:Axis):dPath d s 0 i=d i:=by simp [dPath]
lemma actual_z0(d s y:Vec)(i:Axis):zPath d s y 0 i=z0 d y i:=by simp [zPath,z0,actual_d0]
lemma actual_Δ0(d s y:Vec):Δpath d s y 0=Δ0 d y:=by simp [Δpath,Δ0,actual_z0]
lemma actual_positive(d s:Vec)(hd:∀i,0<d i)(t:ℝ)(i:Axis):0<dPath d s t i:=by unfold dPath;exact mul_pos (hd i) (exp_pos _)
lemma actual_djet(d s:Vec)(i:Axis):HasDerivAt (fun t=>dPath d s t i) (s i*d i) 0:=by
  unfold dPath;simpa [mul_comm] using ((((hasDerivAt_id' (0:ℝ)).const_mul (s i)).exp).const_mul (d i))
lemma actual_zjet(d s y:Vec)(i:Axis):HasDerivAt (fun t=>zPath d s y t i) (s i*z0 d y i) 0:=by
  unfold zPath;simpa [z0,mul_assoc] using ((actual_djet d s i).mul_const (y i))
lemma actual_det_path(d s:Vec)(hd:∏i:Axis,d i=1)(hs:∑i:Axis,s i=0)(t:ℝ):∏i:Axis,dPath d s t i=1:=by
  unfold dPath;rw [prod_mul_distrib,hd,←exp_sum,←sum_mul,hs,zero_mul,exp_zero,mul_one]
lemma actual_Δjet(d s y:Vec)(hn:Δ0 d y≠0):HasDerivAt (Δpath d s y) (2*q d s y*Δ0 d y) 0:=by
  have E(i:Axis):HasDerivAt (fun t=>zPath d s y t i^2) (2*(s i*z0 d y i^2)) 0:=by
    apply ((actual_zjet d s y i).fun_pow 2).congr_deriv
    rw [actual_z0];norm_num <;>ring
  unfold Δpath
  apply (HasDerivAt.fun_sum (u:=univ) (fun i _=>E i)).congr_deriv
  unfold q;rw [←mul_sum];field_simp [hn] <;>ring
def rad(F:ThreeR)(z:Vec)(i j:Axis):ℝ:=∑c:Axis,z c*F c i j
def numer(F G:ThreeR)(d s y:Vec)(t:ℝ)(i j:Axis):ℝ:=∑c:Axis,zPath d s y t c*(F c i j+t*G c i j)
def den(d s y:Vec)(t:ℝ)(i j:Axis):ℝ:=Δpath d s y t*dPath d s t i*dPath d s t j
def den0(d y:Vec)(i j:Axis):ℝ:=Δ0 d y*d i*d j
def nd(F G:ThreeR)(d s y:Vec)(i j:Axis):ℝ:=rad G (z0 d y) i j+rad F (fun c=>s c*z0 d y c) i j
lemma actual_num0(F G:ThreeR)(d s y:Vec)(i j:Axis):numer F G d s y 0 i j=rad F (z0 d y) i j:=by simp [numer,rad,actual_z0]
lemma actual_den0(d s y:Vec)(i j:Axis):den d s y 0 i j=den0 d y i j:=by simp [den,den0,actual_Δ0,actual_d0]
lemma actual_numjet(F G:ThreeR)(d s y:Vec)(i j:Axis):HasDerivAt (fun t=>numer F G d s y t i j) (nd F G d s y i j) 0:=by
  have E(c:Axis):HasDerivAt (fun t=>zPath d s y t c*(F c i j+t*G c i j)) (z0 d y c*G c i j+(s c*z0 d y c)*F c i j) 0:=by
    apply ((actual_zjet d s y c).mul (((hasDerivAt_id' (0:ℝ)).mul_const (G c i j)).const_add (F c i j))).congr_deriv
    simp [actual_z0] <;>ring
  unfold numer nd rad
  apply (HasDerivAt.fun_sum (u:=univ) (fun c _=>E c)).congr_deriv
  rw [sum_add_distrib]
lemma actual_denjet(d s y:Vec)(hn:Δ0 d y≠0)(i j:Axis):HasDerivAt (fun t=>den d s y t i j) ((2*q d s y+s i+s j)*den0 d y i j) 0:=by
  unfold den den0
  apply (((actual_Δjet d s y hn).mul (actual_djet d s i)).mul (actual_djet d s j)).congr_deriv
  simp only [Pi.mul_apply,actual_Δ0,actual_d0];ring
def cPath(F G:ThreeR)(d s y:Vec)(t:ℝ)(i j:Axis):ℝ:=numer F G d s y t i j/den d s y t i j
lemma actual_cJet(F G:ThreeR)(d s y:Vec)(hn:Δ0 d y≠0)(hd:∀i,d i≠0)(i j:Axis):
 HasDerivAt (fun t=>cPath F G d s y t i j)
 ((nd F G d s y i j-(2*q d s y+s i+s j)*rad F (z0 d y) i j)/den0 d y i j) 0:=by
  have H:den d s y 0 i j≠0:=by rw [actual_den0];unfold den0;exact mul_ne_zero (mul_ne_zero hn (hd i)) (hd j)
  unfold cPath
  apply ((actual_numjet F G d s y i j).div (actual_denjet d s y hn i j) H).congr_deriv
  rw [actual_num0,actual_den0];unfold den0;field_simp [hn,hd i,hd j] <;>ring
/-- Actual original BHS lower-block profile, previous exact diagonal
inverse coset read, now for the entire physical path. -/
lemma actual_cPath_read(F G:ThreeR)(d s y:Vec)(hd:∀i,0<d i)(t:ℝ)(hp:Δpath d s y t≠0)(i j:Axis):
 cPath F G d s y t i j=dressed (diagonal (dPath d s t)) (rawRad (fun a b c=>F a b c+t*G a b c) ((diagonal (dPath d s t))*ᵥy)) ((diagonal (dPath d s t))*ᵥy) i j:=by
 rw [actual_diag_lower _ _ _ (actual_positive d s hd t)]
 simp_rw [actual_lower_weight (dPath d s t i) (dPath d s t j) _ (actual_positive d s hd t i) (actual_positive d s hd t j) (actual_positive d s hd t _)]
 have H:zSq ((diagonal (dPath d s t))*ᵥy)=Δpath d s y t:=by unfold zSq dotProduct Δpath zPath;simp_rw [actual_diag_z,pow_two]
 rw [H]
 have E:(∑c:Axis,dPath d s t c/(dPath d s t i*dPath d s t j)*y c*(F c i j+t*G c i j))=numer F G d s y t i j/(dPath d s t i*dPath d s t j):=by
   unfold numer zPath;rw [sum_div];apply sum_congr rfl;intro c _;ring
 rw [E];unfold cPath den;field_simp [hp,(actual_positive d s hd t i).ne',(actual_positive d s hd t j).ne'] <;>ring
/-- Actual normalized mixed form velocity with a²=Δ and z0=a n;
then m-frame D and physical inverse a factors give this derivative. -/
def response(F G:ThreeR)(s n:Vec)(q0:ℝ)(i j:Axis):ℝ:=rad G n i j+rad F (fun c=>s c*n c) i j-(2*q0+s i+s j)*rad F n i j
lemma actual_rad_scale(F:ThreeR)(n:Vec)(a:ℝ)(i j:Axis):rad F (fun c=>a*n c) i j=a*rad F n i j:=by unfold rad;rw [mul_sum];apply sum_congr rfl;intro c _;ring
theorem actual_normalized_jet(F G:ThreeR)(d s y n:Vec)(hd:∀i,d i≠0){a:ℝ}(an:a≠0)(ha:a^2=Δ0 d y)(z:∀i,z0 d y i=a*n i)(i j:Axis):
 a*d i*d j*deriv (fun t=>cPath F G d s y t i j) 0=response F G s n (q d s y) i j:=by
 have H:Δ0 d y≠0:=by rw [←ha];exact pow_ne_zero _ an
 rw [(actual_cJet F G d s y H hd i j).deriv]
 have R:z0 d y=fun c=>a*n c:=funext z
 have S:(fun c=>s c*z0 d y c)=fun c=>a*(s c*n c):=by funext c;rw [z];ring
 unfold nd den0 response
 rw [S,R,actual_rad_scale,actual_rad_scale,actual_rad_scale,←ha]
 field_simp [an,hd i,hd j] <;>ring
#print axioms actual_det_path
#print axioms actual_Δjet
#print axioms actual_cJet
#print axioms actual_cPath_read
#print axioms actual_normalized_jet
end AdS5CFT4.Moduli.ChiralNonroundGeneralJet
