import AdS5CFT4.Protected.InternalTTScalarChart
import AdS5CFT4.Protected.InternalTTFlux
/-! The metric inverse and determinant variation of the literal
IIB quadratic Cayley kinetic term on the internal sphere.
In ambient orthogonal coordinates the normal direction is held
fixed exactly; the two real polarizations of the complex TT
tensor annihilate it. A single radial auxiliary slot therefore
has no contribution to this physical tangent metric variation. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT.Cubic
open Complex Real Matrix Finset
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBLinear.GL (volumeDensity true_tracefree_volume_jet)
open InternalTwo
open AdS5CFT4.Protected.KK.ThreeForm

abbrev Metric6:=Matrix Axis Axis ℝ
def Hre(x:Chart6):Metric6:=fun i j=>(V x i*V x j).re
def Him(x:Chart6):Metric6:=fun i j=>(V x i*V x j).im

theorem trace_re(x:Chart6):(Hre x).trace=0:=by
 unfold Matrix.trace Matrix.diag Hre
 rw [←Complex.re_sum,null,Complex.zero_re]
theorem trace_im(x:Chart6):(Him x).trace=0:=by
 unfold Matrix.trace Matrix.diag Him
 rw [←Complex.im_sum,null,Complex.zero_im]

theorem tangent_re(x:Chart6)(i:Axis):(Hre x *ᵥ x) i=0:=by
 unfold Matrix.mulVec dotProduct Hre
 have E:(∑j:Axis,(V x i*V x j)*x j)=0:=by
   have Q(j:Axis):V x i*V x j*x j=V x i*((x j:ℂ)*V x j):=by ring
   simp_rw [Q,←mul_sum,tangent,mul_zero]
 have R:=congrArg Complex.re E
 simpa [Complex.re_sum,Complex.mul_re] using R

theorem tangent_im(x:Chart6)(i:Axis):(Him x *ᵥ x) i=0:=by
 unfold Matrix.mulVec dotProduct Him
 have E:(∑j:Axis,(V x i*V x j)*x j)=0:=by
   have Q(j:Axis):V x i*V x j*x j=V x i*((x j:ℂ)*V x j):=by ring
   simp_rw [Q,←mul_sum,tangent,mul_zero]
 have R:=congrArg Complex.im E
 simpa [Complex.im_sum,Complex.mul_im] using R

def sphereMetric(H:Metric6)(t:ℝ):Metric6:=1+t•H
theorem actual_normal_fixed_re(x:Chart6)(t:ℝ):sphereMetric (Hre x) t *ᵥ x=x:=by
 ext i
 rw [sphereMetric,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
 simp [tangent_re]
theorem actual_normal_fixed_im(x:Chart6)(t:ℝ):sphereMetric (Him x) t *ᵥ x=x:=by
 ext i
 rw [sphereMetric,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
 simp [tangent_im]

def pairR(H:Metric6)(v w:Axis→ℂ):ℝ:=∑i:Axis,∑j:Axis,H i j*(v i*w j).re

lemma original_inverse_pair_jet(H:Metric6)(v w:Axis→ℂ):
 HasDerivAt (fun t=>pairR (sphereMetric H t)⁻¹ v w) (-pairR H v w) 0:=by
 unfold pairR
 have J:=AdS5CFT4.Gauge.IIBLinear.actual_metric_jet (1:Metric6) H (by simp)
 have E(i j:Axis):HasDerivAt (fun t=>((sphereMetric H t)⁻¹ i j)*(v i*w j).re)
   (-H i j*(v i*w j).re) 0:=by
   simpa [sphereMetric] using (J i j).mul_const ((v i*w j).re)
 have S:=HasDerivAt.fun_sum (u:=univ) (fun i _=>HasDerivAt.fun_sum (u:=univ) (fun j _=>E i j))
 simpa only [neg_mul,sum_neg_distrib] using S

def originalDensity(P B D:ℝ)(H:Metric6)(v w:Axis→ℂ)(t:ℝ):ℝ:=
 -2*P*volumeDensity (sphereMetric H t)*(B*pairR (sphereMetric H t)⁻¹ v w+D)

theorem physical_metric_kinetic_jet(P B D:ℝ)(H:Metric6)(ht:H.trace=0)(v w:Axis→ℂ):
 HasDerivAt (originalDensity P B D H v w) (2*P*B*pairR H v w) 0:=by
 have S:=true_tracefree_volume_jet (1:Metric6) H (by simp) (by simpa using ht)
 have T:=((original_inverse_pair_jet H v w).const_mul B).add_const D
 have U:=(S.mul T).const_mul (-2*P)
 have Z:volumeDensity (sphereMetric H 0)=1:=by simp [sphereMetric,volumeDensity]
 convert U using 1
 · funext t;unfold originalDensity sphereMetric;simp only [Pi.mul_apply];ring
 · change _= -2*P*(0* (B*pairR (sphereMetric H 0)⁻¹ v w+D)+volumeDensity (sphereMetric H 0)*(B*(-pairR H v w)))
   rw [Z];ring

#print axioms actual_normal_fixed_re
#print axioms actual_normal_fixed_im
#print axioms physical_metric_kinetic_jet
end AdS5CFT4.Protected.KK.InternalTT.Cubic
