import AdS5CFT4.Localization.DGWThreeGapCoordinates
/-! # Actual weighted SU(3) gap marginal
Integrate the actual independent unweighted chart (z,c) only
after the squared Vandermonde is inserted. The c second/fourth
moments are 6 and 108. The normalized ordered-pair gap marginal
of the true rank-3 Weyl Gaussian is (z⁶−12z⁴+108z²)/192 times
the centered variance-2 Gaussian. All Fubini steps use explicit
integrability; no independent eigenvalue approximation.
-/
noncomputable section
open Real ProbabilityTheory MeasureTheory Finset
open scoped ProbabilityTheory NNReal
namespace AdS5CFT4.Localization.DGWThreeGap

theorem power_integrable(v:ℝ≥0)(d:ℕ):Integrable (fun x:ℝ↦x^d) (gaussianReal 0 v):=by
  have H:HasGaussianLaw (id:ℝ→ℝ) (gaussianReal 0 v):=IsGaussian.hasGaussianLaw_id
  have I:MemLp (id:ℝ→ℝ) d (gaussianReal 0 v):=H.memLp (by simp)
  apply I.integrable_norm_pow'.mono' (by fun_prop)
  exact Filter.Eventually.of_forall (fun x↦by simp [norm_pow])
theorem variance(v:ℝ≥0):∫z:ℝ,z^2 ∂gaussianReal 0 v=(v:ℝ):=by
  have J:=variance_fun_id_gaussianReal (μ:=0) (v:=v)
  erw [variance_eq_integral measurable_id.aemeasurable] at J
  simpa only [id_eq,integral_id_gaussianReal,sub_zero] using J
theorem fourth6:∫c:ℝ,c^4 ∂gaussianReal 0 6=108:=by
  have S:sqrt (6:ℝ)^2=6:=sq_sqrt (by norm_num)
  have M:stdGaussian.map (fun x:ℝ↦sqrt 6*x)=gaussianReal 0 6:=by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero,mul_one]
    congr 1
    apply NNReal.eq
    exact S
  have A:tiltedMoment 2 0=1:=by simpa using tiltedMoment_recurrence 0 0
  have B:tiltedMoment 4 0=3:=by simpa [A] using tiltedMoment_recurrence 2 0
  have C:(∫c:ℝ,c^4 ∂stdGaussian)=3:=by simpa [tiltedMoment] using B
  rw [←M,integral_map (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul,C,show sqrt (6:ℝ)^4=(sqrt (6:ℝ)^2)^2 by ring,S]
  · norm_num
  · fun_prop
def pairAverage(i j:Fin 3)(f:ℝ→ℝ):ℝ:=
  (∫x:cartan 3,f (gap i j x) ∂weylMeasure 3)/partition 3
theorem radial{i j:Fin 3}(H:i≠j)(f:ℝ→ℝ)(M:Measurable f)
    (I2:Integrable (fun z↦z^2*f z) (gaussianReal 0 2))
    (I4:Integrable (fun z↦z^4*f z) (gaussianReal 0 2))
    (I6:Integrable (fun z↦z^6*f z) (gaussianReal 0 2)):
    pairAverage i j f=
      (∫z:ℝ,(z^6-12*z^4+108*z^2)*f z ∂gaussianReal 0 2)/192:=by
  let chart:=fun x:cartan 3↦(gap i j x,other i j x)
  let F:=fun p:ℝ×ℝ↦p.1^2*(p.2^2-p.1^2)^2/16*f p.1
  have mf:Measurable F:=by unfold F;fun_prop
  have mc:Measurable chart:=by unfold chart gap other DGWGapGaussian.lin;fun_prop
  have E:(fun x:cartan 3↦weylWeight x*f (gap i j x))=F∘chart:=by
    funext x
    rw [actual_vandermonde H]
    rfl
  unfold pairAverage
  rw [integral_weylMeasure,E]
  change (∫x,F (chart x) ∂gaussianCartan 3)/partition 3=_
  rw [←integral_map mc.aemeasurable mf.aestronglyMeasurable]
  rw [show (gaussianCartan 3).map chart=(gaussianReal 0 2).prod (gaussianReal 0 6) from actual_joint H]
  let A:=fun p:ℝ×ℝ↦(p.1^2*f p.1)*p.2^4
  let B:=fun p:ℝ×ℝ↦(p.1^4*f p.1)*p.2^2
  let C:=fun p:ℝ×ℝ↦(p.1^6*f p.1)*(1:ℝ)
  let μ:Measure (ℝ×ℝ):=(gaussianReal 0 2).prod (gaussianReal 0 6)
  have IA:Integrable A μ:=I2.mul_prod (power_integrable 6 4)
  have IB:Integrable B μ:=I4.mul_prod (power_integrable 6 2)
  have IC:Integrable C μ:=I6.mul_prod (integrable_const 1)
  have EQ:F=(fun p↦(A p-2*B p+C p)/16):=by funext p;unfold F A B C;ring
  rw [EQ,integral_div]
  change (∫p,(A-(fun x↦2*B x)) p+C p ∂μ)/16/partition 3=_
  rw [integral_add (IA.sub (IB.const_mul 2)) IC]
  change ((∫p,A p-2*B p ∂μ)+(∫p,C p ∂μ))/16/partition 3=_
  rw [integral_sub IA (IB.const_mul 2),integral_const_mul]
  unfold A B C μ
  rw [integral_prod_mul (fun z:ℝ↦z^2*f z) (fun c:ℝ↦c^4),
    integral_prod_mul (fun z:ℝ↦z^4*f z) (fun c:ℝ↦c^2),
    integral_prod_mul (fun z:ℝ↦z^6*f z) (fun _:ℝ↦(1:ℝ)),
    fourth6,variance,integral_const]
  simp only [probReal_univ,one_smul]
  rw [partition3,show (fun z:ℝ↦(z^6-12*z^4+108*z^2)*f z)=(fun z↦z^6*f z-12*(z^4*f z)+108*(z^2*f z)) by funext z;ring]
  have K:=integral_add' (I6.sub (I4.const_mul 12)) (I2.const_mul 108)
  change (∫z,z^6*f z-12*(z^4*f z)+108*(z^2*f z) ∂gaussianReal 0 2)=
    (∫z,z^6*f z-12*(z^4*f z) ∂gaussianReal 0 2)+(∫z,108*(z^2*f z) ∂gaussianReal 0 2) at K
  have L:=integral_sub' I6 (I4.const_mul 12)
  change (∫z,z^6*f z-12*(z^4*f z) ∂gaussianReal 0 2)=
    (∫z,z^6*f z ∂gaussianReal 0 2)-(∫z,12*(z^4*f z) ∂gaussianReal 0 2) at L
  rw [K,L,integral_const_mul,integral_const_mul]
  norm_num
  ring
#print axioms fourth6
#print axioms radial
end AdS5CFT4.Localization.DGWThreeGap
