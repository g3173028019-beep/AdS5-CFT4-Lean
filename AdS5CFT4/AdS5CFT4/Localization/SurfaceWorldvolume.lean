import AdS5CFT4.Localization.SurfaceVertexBound
import AdS5CFT4.Localization.SurfaceParallelVolume
/-! # The original four-real-dimensional linear D3 coupling is absolutely integrable
w comes from the radial/azimuthal coordinates of the brane, and x from
the two parallel directions. The numerator is the actual maximal-charge
azimuth, with its radial Jacobian, not a prescribed answer on the surface. -/
open Real Complex Filter MeasureTheory
open scoped ComplexConjugate Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceWorldvolume
open SurfaceVertexBound SurfaceAngularResidue
def D (a b:ℝ) (w:ℂ):=‖w-(a:ℂ)‖^2+b
def vertex (n:ℕ) (a b:ℝ) (p:ℂ × ℂ):=weight (n+1) p.1*(SurfaceParallelVolume.kernel n (D a b p.1) p.2:ℂ)
theorem on_ray (n:ℕ) {r:ℝ} (R:0<r) (θ:ℝ):
    weight (n+1) (circleMap 0 r θ)=(r:ℂ)^n*(Complex.exp (-(θ:ℂ)*I))^(n+2) := by
  have E:Complex.exp (-(θ:ℂ)*I)=(Complex.exp (θ*I))⁻¹:=by rw [neg_mul,Complex.exp_neg]
  have N:conj (Complex.exp (θ*I))=(Complex.exp (θ*I))⁻¹:=by
    rw [←Complex.inv_eq_conj];simp [Complex.norm_exp_ofReal_mul_I]
  have R':(r:ℂ)≠0:=by exact_mod_cast R.ne'
  simp only [weight,circleMap_zero,map_mul,conj_ofReal,N,E,mul_pow,pow_succ,inv_pow]
  field_simp [R',Complex.exp_ne_zero] <;>ring
theorem P {a b:ℝ}(B:0<b)(w:ℂ):0<D a b w:=by unfold D;positivity
theorem rowL1(n:ℕ){a b:ℝ}(B:0<b)(w:ℂ):Integrable (fun x:ℂ ↦vertex n a b (w,x)):=by
  have K:Integrable (fun x:ℂ ↦(SurfaceParallelVolume.kernel n (D a b w) x:ℂ)):=Complex.ofRealCLM.integrable_comp (SurfaceParallelVolume.L1 n (P (a:=a) B w))
  exact K.const_mul (weight (n+1) w)
theorem origL1(n:ℕ){a b:ℝ}(A:0≤a)(B:0<b):Integrable (original n a b):=by
  have K:=(SurfaceVertexBound.L1 n A B).comp_sub_right (a:ℂ)
  convert K using 1;funext w;unfold original amp;simp
theorem rowNorm(n:ℕ){a b:ℝ}(B:0<b)(w:ℂ):
    (∫x:ℂ,‖vertex n a b (w,x)‖)=(π/((n:ℝ)+3))*‖original n a b w‖:=by
  have Q (x:ℂ):‖vertex n a b (w,x)‖=‖weight (n+1) w‖*SurfaceParallelVolume.kernel n (D a b w) x:=by
    rw [vertex,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by unfold SurfaceParallelVolume.kernel;have h:=P (a:=a) B w;positivity)]
  simp_rw [Q];rw [integral_const_mul,SurfaceParallelVolume.parallel n (P (a:=a) B w),
    original,norm_div,Complex.norm_real]
  have E:0≤(‖w-(a:ℂ)‖^2+b)^(n+3):=by unfold D at *;positivity
  rw [Real.norm_of_nonneg E];unfold D
  field_simp [show (n:ℝ)+3≠0 by positivity,show ‖w-(a:ℂ)‖^2+b≠0 by positivity]
theorem vertexMeas(n:ℕ)(a b:ℝ):Measurable (vertex n a b):=by unfold vertex weight SurfaceParallelVolume.kernel D;fun_prop
theorem totalL1(n:ℕ){a b:ℝ}(A:0≤a)(B:0<b):Integrable (vertex n a b):=by
  rw [Measure.volume_eq_prod,integrable_prod_iff (vertexMeas n a b).aestronglyMeasurable]
  refine ⟨Eventually.of_forall (rowL1 n B),?_⟩
  simp_rw [rowNorm n B];exact (origL1 n A B).norm.const_mul _
theorem rowIntegral(n:ℕ){a b:ℝ}(B:0<b)(w:ℂ):
    (∫x:ℂ,vertex n a b (w,x))=((π/((n:ℝ)+3):ℝ):ℂ)*original n a b w:=by
  change (∫x:ℂ,weight (n+1) w*(SurfaceParallelVolume.kernel n (D a b w) x:ℂ))=_
  rw [integral_const_mul,integral_complex_ofReal,SurfaceParallelVolume.parallel n (P (a:=a) B w)]
  unfold original D;push_cast
  have K:(‖w-(a:ℂ)‖^2+b:ℝ)≠0:=by positivity
  field_simp [show (n:ℂ)+3≠0 by exact_mod_cast (show 0<(n:ℝ)+3 by positivity).ne',show ((‖w-(a:ℂ)‖^2+b:ℝ):ℂ)≠0 by exact_mod_cast K]
theorem Fubini (n:ℕ) {a b:ℝ} (A:0≤a) (B:0<b):
    Integrable (vertex n a b) ∧
    (∫p:ℂ × ℂ,vertex n a b p)=((π/((n:ℝ)+3):ℝ):ℂ)*(∫w:ℂ,original n a b w) := by
  have V:=totalL1 n A B
  refine ⟨V,?_⟩
  rw [Measure.volume_eq_prod,integral_prod _ (by simpa only [←Measure.volume_eq_prod] using V)]
  simp_rw [rowIntegral n B];rw [integral_const_mul]
#print axioms Fubini
end AdS5CFT4.Localization.SurfaceWorldvolume
