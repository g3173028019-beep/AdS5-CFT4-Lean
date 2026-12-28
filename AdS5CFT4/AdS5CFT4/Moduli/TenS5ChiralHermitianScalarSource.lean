import AdS5CFT4.Moduli.TenS5ChiralHermitianGram
import AdS5CFT4.Moduli.TenS5ChiralBreathingPage
noncomputable section
namespace AdS5CFT4.Moduli.ChiralHermitianScalarSource
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralBreathingPage (Sphere yOf real_coord)
open AdS5CFT4.Protected.RoundFive (mean real6 mean_sum mean_smul)
open AdS5CFT4.Protected.HopfAmbient (coord_cont actual_real_second delta_sum real_unit)
open scoped BigOperators
/-- Actual radial contraction ι_yΩ of arbitrary chiral Ω=α−i*α;
standard outward tangent form identification, alternating extension and
Euclidean normal/tangent norm decomposition supplied as geometric input. -/
def rA(A:AData)(y:Vec)(j k:Axis):ℝ:=∑a:Axis,y a*alpha A a j k
def rB(A:AData)(y:Vec)(j k:Axis):ℝ:=∑a:Axis,y a*beta A a j k
def radialNorm(A:AData)(y:Vec):ℝ:=∑z∈pairs,((rA A y z.1 z.2)^2+(rB A y z.1 z.2)^2)
def term(A:AData)(y:Vec)(a b:Axis)(z:Axis×Axis):ℝ:=y a*y b*(alpha A a z.1 z.2*alpha A b z.1 z.2+beta A a z.1 z.2*beta A b z.1 z.2)
lemma actual_radial_expand(A:AData)(y:Vec)(z:Axis×Axis):
 (rA A y z.1 z.2)^2+(rB A y z.1 z.2)^2=∑a:Axis,∑b:Axis,term A y a b z:=by
 unfold rA rB term
 simp_rw [pow_two,sum_mul,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
theorem actual_radial_norm(A:AData)(y:Vec):radialNorm A y=mag2 A*(∑a:Axis,y a^2):=by
 unfold radialNorm;simp_rw [actual_radial_expand]
 calc _=∑a:Axis,∑z∈pairs,∑b:Axis,term A y a b z:=sum_comm
      _=∑a:Axis,∑b:Axis,∑z∈pairs,term A y a b z:=by
        apply sum_congr rfl;intro a _;exact sum_comm
      _=∑a:Axis,∑b:Axis,y a*y b*gram A a b:=by unfold term gram;simp_rw [mul_sum]
      _=∑a:Axis,mag2 A*(y a)^2:=by
        apply sum_congr rfl;intro a _
        simp_rw [actual_hermitian_gram,delta,mul_ite,mul_one,mul_zero]
        simp [pow_two,eq_comm,mul_comm,mul_left_comm,mul_assoc]
      _=_:=by rw [←mul_sum]
lemma actual_unit_radial(A:AData)(y:Vec)(hy:(∑a:Axis,y a^2)=1):radialNorm A y=mag2 A:=by rw [actual_radial_norm,hy,mul_one]
lemma actual_complement_norm(A:AData):mag2 (fun m=>A (63-m))=mag2 A:=by norm_num [mag2,masks] <;>ring
def tangentNorm(A:AData)(y:Vec):ℝ:=mag2 A+mag2 (fun m=>A (63-m))-radialNorm A y
lemma actual_tangent_norm(A:AData)(y:Vec)(hy:(∑a:Axis,y a^2)=1):tangentNorm A y=mag2 A:=by
 unfold tangentNorm;rw [actual_complement_norm,actual_unit_radial A y hy];ring
def cross(A B:AData)(y:Vec):ℝ:=(radialNorm (A+B) y-radialNorm A y-radialNorm B y)/2
def magCross(A B:AData):ℝ:=(mag2 (A+B)-mag2 A-mag2 B)/2
lemma actual_cross(A B:AData)(y:Vec)(hy:(∑a:Axis,y a^2)=1):cross A B y=magCross A B:=by unfold cross magCross;rw [actual_unit_radial (A+B) y hy,actual_unit_radial A y hy,actual_unit_radial B y hy]
/-- Original IIB G components at quadratic retained chiral order:
external-dφ contains ι_y Ω; internal dω=3Ω_tan. For arbitrary
Lorentz-signature diagonal external frame derivative data B and σ,
three mixed slots times 2!, internal 3! times 3². Polarization also
fixes all offdiagonal external derivative pair terms. -/
def raw3(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec):ℝ:=6*(∑a:Fin 5,sig a*radialNorm (B a) y)+54*tangentNorm A y
def sourceConst(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ):ℝ:=6*(∑a:Fin 5,sig a*mag2 (B a))+54*mag2 A
theorem actual_scalar_source(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec)(hy:(∑a:Axis,y a^2)=1):raw3 A B sig y=sourceConst A B sig:=by
 unfold raw3 sourceConst;rw [actual_tangent_norm A y hy];simp_rw [actual_unit_radial _ y hy]
lemma actual_measured_unit(s:Sphere):(∑a:Axis,yOf s a^2)=1:=by
 have E:=real_unit s
 have C:((∑a:Axis,yOf s a^2:ℝ):ℂ)=1:=by push_cast;simp_rw [pow_two,real_coord];exact E
 exact_mod_cast C
def quad(M:Axis→Axis→ℂ)(s:Sphere):ℂ:=∑a:Axis,∑b:Axis,M a b*(real6 s a*real6 s b)
lemma actual_quad_mean(M:Axis→Axis→ℂ):mean (quad M)=(1/6:ℂ)*(∑a:Axis,M a a):=by
 let f (a b:Axis)(s:Sphere):ℂ:=M a b*(real6 s a*real6 s b)
 have C (a b:Axis):Continuous (f a b):=continuous_const.mul ((coord_cont a).mul (coord_cont b))
 change mean (fun s=>∑a:Axis,∑b:Axis,f a b s)=_
 rw [mean_sum _ _ (fun a _=>continuous_finsetSum _ fun b _=>C a b)]
 have H (a:Axis):mean (fun s=>∑b:Axis,f a b s)=∑b:Axis,M a b*(if a=b then (1:ℂ)/6 else 0):=by
  rw [mean_sum _ _ (fun b _=>C a b)];unfold f;simp_rw [mean_smul,actual_real_second]
 simp_rw [H];exact delta_sum M
/-- No k=2 traceless scalar projection of the original raw3 norm.
External stress trace terms and all Hermitian derivative pair norms
are accordingly angle-constant. Internal Hessian tensor projection
is a separate statement, not inferred here. -/
theorem actual_scalar_20_zero(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(M:Axis→Axis→ℂ)(ht:(∑a:Axis,M a a)=0):
 mean (fun s=>(raw3 A B sig (yOf s):ℂ)*quad M s)=0:=by
 have E(s:Sphere):raw3 A B sig (yOf s)=sourceConst A B sig:=actual_scalar_source A B sig (yOf s) (actual_measured_unit s)
 simp_rw [E];rw [mean_smul,actual_quad_mean,ht];ring
#print axioms actual_radial_norm
#print axioms actual_tangent_norm
#print axioms actual_cross
#print axioms actual_scalar_source
#print axioms actual_measured_unit
#print axioms actual_quad_mean
#print axioms actual_scalar_20_zero
end AdS5CFT4.Moduli.ChiralHermitianScalarSource
