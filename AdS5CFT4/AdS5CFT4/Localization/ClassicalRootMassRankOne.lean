import AdS5CFT4.Localization.ClassicalRootMassPhysical
/-! # Exact exceptional SO(3) and USp(2) zero-instanton equality
Their root lengths differ in unit Gaussian Cartan coordinates, but the
physical coupling rescaling makes the actual mass determinant equal
pointwise at rank one, for all real masses and couplings. This check
does not depend on the small-coupling expansion or the perturbative
dual-Coxeter normalization. -/
open Finset MeasureTheory Real
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassLinear MassKernel MassCoupling MassModular
theorem single_root_sum(k:ℕ)(K:k≠0)(x:cartan 1)(f:ℝ→ℝ):
    (∑r∈roots 1 k,f (rootVal k x r))=f ((k:ℝ)*x 0):=by
  rw [root_sum]
  have E(i:Fin 1):Ioi i=∅:=by
    ext j
    have H:j=i:=Subsingleton.elim _ _
    subst j;simp
  simp [E,K,Fin.sum_univ_one]
theorem physical_root_scale(t:ℝ)(x:cartan 1):
    scale 1 1*t*x 0=scale 1 2*t*(2*x 0):=by
  have S:sqrt 2^2=2:=Real.sq_sqrt (by norm_num)
  have P:0<sqrt 2:=by positivity
  norm_num [scale]
  field_simp [P.ne'];rw [S];ring
theorem determinant_rank_one(t m:ℝ)(x:cartan 1):
    L 1 (scale 1 1*t) x m=L 2 (scale 1 2*t) x m:=by
  unfold L
  have E(k:ℕ)(s:ℝ)(K:k≠0):
    (∑r∈roots 1 k,(2*ell (s*rootVal k x r)-ell (s*rootVal k x r+m)-ell (s*rootVal k x r-m)))=
    2*ell (s*((k:ℝ)*x 0))-ell (s*((k:ℝ)*x 0)+m)-ell (s*((k:ℝ)*x 0)-m):=
    single_root_sum k K x (fun z↦2*ell (s*z)-ell (s*z+m)-ell (s*z-m))
  rw [E 1 _ (by decide),E 2 _ (by decide)]
  norm_num
  rw [physical_root_scale]
theorem partition_rank_one(t m:ℝ):Z 1 1 (scale 1 1*t) m=Z 1 2 (scale 1 2*t) m:=by
  unfold Z F
  change (∫x,exp (L 1 (scale 1 1*t) x m) ∂rootMeasure 1 1)=
    (∫x,exp (L 2 (scale 1 2*t) x m) ∂rootMeasure 1 1)
  simp_rw [determinant_rank_one]
theorem hessian_rank_one(t:ℝ):response 1 1 (scale 1 1*t)=response 1 2 (scale 1 2*t):=by
  rw [←log_mass_hessian 1 1 (by decide),←log_mass_hessian 1 2 (by decide)]
  simp_rw [partition_rank_one]
theorem operator_rank_one {y:ℝ}(hy:0<y):
    G 1 1 (scale 1 1*rho y)=G 1 2 (scale 1 2*rho y):=by
  rw [←physical_operator 1 1 (by decide) hy,←physical_operator 1 2 (by decide) hy]
  simp_rw [partition_rank_one]
#print axioms partition_rank_one
#print axioms operator_rank_one
end AdS5CFT4.Localization.ClassicalRootMass
