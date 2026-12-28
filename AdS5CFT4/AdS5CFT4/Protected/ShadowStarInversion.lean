import AdS5CFT4.Protected.ShadowRieszConvolution
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian

/-! Genuine dimension-general Riesz inversion Jacobian and
star–triangle integrand cancellation for real weights summing
to the boundary dimension. Extends the archived fixed 3d/6d
kernels without importing those physical weights. -/
noncomputable section
namespace AdS5CFT4.Protected.Shadow
open Real MeasureTheory Set Filter EuclideanGeometry
open AdS5CFT4.Protected.Witten (E)
open scoped Topology
variable {n:ℕ}[Nonempty (Fin n)]
abbrev inv (p:E n):=inversion p 1
def distRiesz(a:ℝ)(p x:E n):ℝ:=(dist x p)^(-2*a)
lemma riesz_dist(a:ℝ)(p x:E n):riesz a p x=distRiesz a p x:=by
  unfold riesz distRiesz
  rw [←Real.rpow_two,←Real.rpow_mul dist_nonneg]
  congr 1;ring
def tripleRiesz(a b c:ℝ)(p q r x:E n):ℝ:=distRiesz a p x*distRiesz b q x*distRiesz c r x
theorem inversion_jac(p x:E n):
    |(fderiv ℝ (inv p) x).det|=1/(dist x p)^(2*n):=by
  rw [inv,fderiv_inversion]
  let U:Submodule ℝ (E n):=(ℝ ∙ (x-p))ᗮ
  change |LinearMap.det (((1:ℝ)/dist x p)^2 • U.reflection.toLinearMap)|=_
  simp only [LinearMap.det_smul,U.det_reflection,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
    abs_of_nonneg (by positivity : 0≤1/dist x p),show Module.finrank ℝ (E n)=n by simp [E]]
  rw [←pow_mul,one_div,inv_pow]
  exact (one_div _).symm
theorem inversion_puncture(p:E n):inv p '' ({p}ᶜ)=({p}ᶜ):=by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩;exact fun hh=>hy ((inversion_eq_center one_ne_zero).mp hh)
  · intro hx;exact ⟨inv p x,fun hh=>hx ((inversion_eq_center one_ne_zero).mp hh),
      inversion_involutive p one_ne_zero x⟩
theorem inversion_pull(p:E n)(f:E n→ℝ):
    (∫x,f x)=∫x,(1/dist x p^(2*n))*f (inv p x):=by
  have H:=integral_image_eq_integral_abs_det_fderiv_smul volume (s:=({p}ᶜ)) (f:=inv p)
    (f':=fun x=>fderiv ℝ (inv p) x) (measurableSet_singleton p).compl
    (fun x hx=>(hasFDerivAt_inversion (c:=p) (R:=1) (x:=x) hx).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (inversion_injective p one_ne_zero).injOn f
  simpa only [inversion_puncture,restrict_compl_singleton,inversion_jac,smul_eq_mul] using H
lemma distance_pull {p x q:E n}(hx:x≠p)(hq:q≠p):
    dist (inv p x) q=dist q p/dist x p*dist x (inv p q):=by
  have hq':inv p q≠p:=fun h=>hq ((inversion_eq_center one_ne_zero).mp h)
  have H:=dist_inversion_inversion hx hq' (1:ℝ)
  change dist (inv p x) (inv p (inv p q))=1^2/(dist x p*dist (inv p q) p)*dist x (inv p q) at H
  rw [show inv p (inv p q)=q from inversion_involutive p one_ne_zero q,
    show dist (inv p q) p=1^2/dist q p from dist_inversion_center _ _ _,one_pow] at H
  rw [H];field_simp [(dist_pos.mpr hx).ne',(dist_pos.mpr hq).ne']
lemma center_riesz(a:ℝ){p x:E n}(hx:x≠p):
    distRiesz a p (inv p x)=(dist x p)^(2*a):=by
  unfold distRiesz
  rw [dist_inversion_center,one_pow,one_div,Real.inv_rpow dist_nonneg,←Real.rpow_neg dist_nonneg]
  congr 1;ring
lemma external_riesz(a:ℝ){p x q:E n}(hx:x≠p)(hq:q≠p):
    distRiesz a q (inv p x)=(dist q p)^(-2*a)*(dist x p)^(2*a)*distRiesz a (inv p q) x:=by
  unfold distRiesz
  rw [distance_pull hx hq,Real.mul_rpow (by positivity) dist_nonneg,Real.div_rpow dist_nonneg dist_nonneg]
  rw [div_eq_mul_inv,←Real.rpow_neg dist_nonneg,show -(-2*a)=2*a by ring]
lemma inverted_triple(a b c:ℝ)(hs:a+b+c=(n:ℝ))(p q r x:E n)
    (hpq:p≠q)(hpr:p≠r)(hx:x≠p):
    (1/dist x p^(2*n))*tripleRiesz a b c p q r (inv p x)=
      ((dist q p)^(-2*b)*(dist r p)^(-2*c))*pairRiesz b c (inv p q) (inv p r) x:=by
  have H:=dist_pos.mpr hx
  rw [tripleRiesz,center_riesz a hx,external_riesz b hx hpq.symm,external_riesz c hx hpr.symm,pairRiesz,riesz_dist,riesz_dist]
  have J:1/(dist x p)^(2*n)=(dist x p)^(-2*(n:ℝ)):=by
    rw [show -2*(n:ℝ)=-((2*n:ℕ):ℝ) by push_cast;ring,Real.rpow_neg H.le,Real.rpow_natCast,one_div]
  rw [J]
  calc _=((dist x p)^(-2*(n:ℝ))*(dist x p)^(2*a)*(dist x p)^(2*b)*(dist x p)^(2*c))*
      (((dist q p)^(-2*b)*(dist r p)^(-2*c))* (distRiesz b (inv p q) x*distRiesz c (inv p r) x)):=by ring
       _=_:=by
         rw [←Real.rpow_add H,←Real.rpow_add H,←Real.rpow_add H,
           show -2*(n:ℝ)+2*a+2*b+2*c=0 by linarith,rpow_zero,one_mul]
#print axioms inversion_pull
#print axioms distance_pull
#print axioms inverted_triple
end AdS5CFT4.Protected.Shadow
