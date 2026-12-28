import AdS5CFT4.Protected.KKSpinTwoMode
/-! Physical chart selected by the original reciprocal two-fibre shear.
The remaining AdS indices are radial, time, and one longitudinal
coordinate; five round S5 base coordinates are θ, φ, χ and two
spectator circles. The product base determinant and its log
derivatives fix the trace of the base Levi-Civita connection. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Shear
open Real Matrix Finset
abbrev BaseMetric:=Matrix I I ℝ
def diagBase(z θ χ:ℝ):I→ℝ:=
 ![z⁻¹^2,-z⁻¹^2,z⁻¹^2,1,sin θ^2,cos θ^2,cos θ^2*sin χ^2,cos θ^2*cos χ^2]
def baseMetric(z θ χ:ℝ):BaseMetric:=diagonal (diagBase z θ χ)
def baseVol(z θ χ:ℝ):ℝ:=z⁻¹^3*sin θ*cos θ^3*sin χ*cos χ
theorem true_base_volume {z θ χ:ℝ}(hz:0<z)(hs:0<sin θ)(hc:0<cos θ)(hχ:0<sin χ)(hcχ:0<cos χ):
 sqrt |(baseMetric z θ χ).det|=baseVol z θ χ:=by
 have e:(baseMetric z θ χ).det= -(baseVol z θ χ)^2:=by
  unfold baseMetric baseVol;rw [det_diagonal]
  simp [diagBase,Fin.prod_univ_succ] <;>ring
 rw [e,abs_neg,abs_of_nonneg (sq_nonneg _),sqrt_sq]
 unfold baseVol;positivity
def baseGamma(g:I→ℝ)(dg:I→I→ℝ)(i j k:I):ℝ:=
 ((if i=k then dg j i else 0)+(if i=j then dg k i else 0)-(if j=k then dg i j else 0))/(2*g i)
theorem gamma_trace(g:I→ℝ)(dg:I→I→ℝ)(i:I):
 (∑j:I,baseGamma g dg j j i)=∑j:I,dg i j/(2*g j):=by
 apply sum_congr rfl;intro j _;by_cases h:j=i
 · subst j;simp [baseGamma]
 · simp [baseGamma,h]
lemma z_volume {z θ χ:ℝ}(hz:0<z):
 HasDerivAt (fun t=>baseVol t θ χ) (-3/z*baseVol z θ χ) z:=by
 have D:=(((hasDerivAt_id' z).inv hz.ne').pow 3)
 have R:=((((D.mul_const (sin θ)).mul_const (cos θ^3)).mul_const (sin χ)).mul_const (cos χ))
 convert R using 1
 · funext t;unfold baseVol;simp only [Pi.pow_apply] <;>rfl
 · unfold baseVol;simp only [Pi.pow_apply,Pi.inv_apply]; simp only [inv_pow];field_simp [hz.ne'] <;>ring
lemma theta_volume(z θ χ:ℝ)(hs:sin θ≠0)(hc:cos θ≠0):
 HasDerivAt (fun t=>baseVol z t χ) ((cos θ/sin θ-3*sin θ/cos θ)*baseVol z θ χ) θ:=by
 have R:=(((((hasDerivAt_sin θ).mul ((hasDerivAt_cos θ).pow 3)).const_mul (z⁻¹^3)).mul_const (sin χ)).mul_const (cos χ))
 convert R using 1
 · funext t;unfold baseVol;simp only [Pi.mul_apply,Pi.pow_apply];ring
 · unfold baseVol;simp only [Pi.pow_apply];field_simp [hs,hc] <;>ring
/-- This is the literal inverse metric and divergence at the three
directions carrying the selected field. A derivative in spectator
directions is zero, but their metric trace still supplies the
coefficient -3 tanθ in the θ divergence. -/
def physicalShearBox(z θ Hz Hzz Hθ Hθθ Hφφ:ℝ):ℝ:=
 (2*z*Hz+z^2*Hzz)+(-3/z+2*(-1/z))*(z^2*Hz)+
 Hθθ+(cos θ/sin θ-3*sin θ/cos θ)*Hθ+Hφφ/sin θ^2
theorem chart_reduce {z θ:ℝ}(hz:z≠0)(Hz Hzz Hθ Hθθ Hφφ:ℝ):
 physicalShearBox z θ Hz Hzz Hθ Hθθ Hφφ=
 z^2*Hzz-3*z*Hz+Hθθ+(cos θ/sin θ-3*sin θ/cos θ)*Hθ+Hφφ/sin θ^2:=by
 unfold physicalShearBox;field_simp [hz];ring
end AdS5CFT4.Protected.KK.Shear
#print axioms AdS5CFT4.Protected.KK.Shear.gamma_trace
#print axioms AdS5CFT4.Protected.KK.Shear.true_base_volume
#print axioms AdS5CFT4.Protected.KK.Shear.chart_reduce
