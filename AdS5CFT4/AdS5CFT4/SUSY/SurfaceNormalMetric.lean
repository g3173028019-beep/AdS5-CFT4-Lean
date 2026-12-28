import AdS5CFT4.SUSY.SurfaceNormalSphere
import AdS5CFT4.Moduli.D3ProbeGeneralDet
/-! Actual transverse S5 scalar DBI metric perturbation on the
original GW inclined D3. In a unit-radius orthonormal frame of
AdS3×S1 its already measured base metric is c η, c=cosh²u0.
The exterior AdS geometry is held fixed; subtract only the
old unit circle contribution and insert the true sphere chart
Gram. No other D3 worldvolume fluctuations are included. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.SurfaceNormal
open AdS5CFT4.Moduli.CoulombDilaton (η sign)
open AdS5CFT4.Moduli.ProbeGrad (Mat eta_double eta_det)
abbrev Jets:=Fin 4→X
def angle(i:Fin 4):ℝ:=if i=3 then -1 else 0
def A(x:X)(p:Jets):Mat:=fun i j=>dot (p i) (p j)-dot x x*angle i*angle j
def B(x:X)(p:Jets):Mat:=fun i j=>dot x (p i)*dot x (p j)
def actualMetric(c t φ:ℝ)(x:X)(p:Jets):Mat:=
 fun i j=>c*η i j-angle i*angle j+
   inner (vel (t • x) (t • p i) φ (angle i)) (vel (t • x) (t • p j) φ (angle j))
def metricS(c s:ℝ)(x:X)(p:Jets):Mat:=c • η+s • A x p+(s^2/(1-s*dot x x)) • B x p
lemma dot_scale(t:ℝ)(x y:X):dot (t • x) (t • y)=t^2*dot x y:=by
 unfold dot
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _;simp [Pi.smul_apply,smul_eq_mul];ring
theorem actual_read(c t φ:ℝ)(x:X)(p:Jets)(h:t^2*dot x x<1):
 actualMetric c t φ x p=metricS c (t^2) x p:=by
 ext i j
 unfold actualMetric
 rw [actual_gram (t • x) (t • p i) (t • p j) φ _ _ (by rwa [dot_scale])]
 simp only [dot_scale,metricS,A,B,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
 rw [show (t^2)^2=t^4 by ring]
 have nz:1-t^2*dot x x≠0:=(sub_pos.mpr h).ne'
 field_simp [nz];ring

def mixed(c s:ℝ)(x:X)(p:Jets):Mat:=c⁻¹ • (η*(A x p+(s/(1-s*dot x x)) • B x p))
lemma factor_metric {c:ℝ}(hc:c≠0)(s:ℝ)(x:X)(p:Jets):metricS c s x p=c • (η*(1+s • mixed c s x p)):=by
 unfold metricS mixed
 rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_smul,←mul_assoc,eta_double,one_mul]
 simp only [smul_add,smul_smul]
 have E:c*(s*c⁻¹)=s:=by field_simp
 rw [E]
 have K:c*(s*(c⁻¹*(s/(1-s*dot x x))))=s^2/(1-s*dot x x):=by
  calc _=(c*(s*c⁻¹))*(s/(1-s*dot x x)):=by ring
       _=_:=by rw [E];ring
 rw [K,add_assoc]
theorem det_read {c:ℝ}(hc:c≠0)(s:ℝ)(x:X)(p:Jets):
 -(metricS c s x p).det=c^4*(1+s • mixed c s x p :Mat).det:=by
 rw [factor_metric hc,Matrix.det_smul,Matrix.det_mul,eta_det,Fintype.card_fin]
 ring

def kinetic(x:X)(p:Jets):ℝ:=∑i:Fin 4,AdS5CFT4.Moduli.CoulombDilaton.sign i*dot (p i) (p i)-dot x x
lemma trace_read {c:ℝ}(hc:c≠0)(x:X)(p:Jets):
 (mixed c 0 x p).trace=c⁻¹*kinetic x p:=by
 unfold mixed
 simp only [zero_div,zero_smul,add_zero,Matrix.trace_smul,smul_eq_mul]
 congr 1
 unfold kinetic
 rw [η,Matrix.trace]
 simp only [Matrix.diag_apply,Matrix.diagonal_mul,A,mul_sub]
 rw [Finset.sum_sub_distrib]
 congr 1
 norm_num [Fin.sum_univ_four,angle,AdS5CFT4.Moduli.CoulombDilaton.sign]
#print axioms actual_read
#print axioms det_read
#print axioms trace_read
end AdS5CFT4.SUSY.SurfaceNormal
