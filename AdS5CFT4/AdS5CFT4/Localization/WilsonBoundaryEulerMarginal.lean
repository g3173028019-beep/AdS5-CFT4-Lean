import AdS5CFT4.Localization.WilsonBoundaryEulerCells
/-! The actual finite integral of each Euler cell's Cauchy
logarithmic marginal, including the integrable x=0 endpoint.
This makes the following Fubini evaluation independent of
any infinite reordering or subtracted divergent integrals. -/
noncomputable section
open Real Complex Set MeasureTheory Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def logMarg(a x:ℝ):ℝ:=2*Real.log (1+a/x)
def logPrim(a x:ℝ):ℝ:=2*((x+a)*Real.log (x+a)-x*Real.log x)

lemma logPrim_cont(a:ℝ):Continuous (logPrim a):=
  continuous_const.mul ((Real.continuous_mul_log.comp (continuous_id.add continuous_const)).sub Real.continuous_mul_log)
lemma logPrim_D{a x:ℝ}(A:0<a)(X:0<x):HasDerivAt (logPrim a) (logMarg a x) x:=by
  have H:0<x+a:=by positivity
  have U:HasDerivAt (fun t:ℝ=>t+a) 1 x:=(hasDerivAt_id x).add_const a
  have D:=U.mul (U.log H.ne')
  have J:HasDerivAt (fun t:ℝ=>t*Real.log t) (1*Real.log x+x*x⁻¹) x:=(hasDerivAt_id x).mul (Real.hasDerivAt_log X.ne')
  unfold logPrim logMarg
  convert (D.sub J).const_mul 2 using 1
  rw [show 1+a/x=(x+a)/x by field_simp [X.ne'] <;> ring,Real.log_div H.ne' X.ne']
  field_simp [H.ne',X.ne']
  ring
lemma logMarg_nonneg{a x:ℝ}(A:0<a)(X:0<x):0≤logMarg a x:=by
  unfold logMarg
  exact mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

lemma logMarg_Ioc_int{a b:ℝ}(A:0<a)(B:0≤b):IntegrableOn (logMarg a) (Ioc 0 b):=
  intervalIntegral.integrableOn_deriv_of_nonneg (logPrim_cont a).continuousOn
    (fun x X=>logPrim_D A X.1) (fun x X=>logMarg_nonneg A X.1)
lemma logMarg_integral{a b:ℝ}(A:0<a)(B:0≤b):
    (∫x in Ioc 0 b,logMarg a x)=logPrim a b-logPrim a 0:=by
  rw [←intervalIntegral.integral_of_le B]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le B (logPrim_cont a).continuousOn
    (fun x X=>logPrim_D A X.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le B).mpr (logMarg_Ioc_int A B))

def logJoint(a:ℝ)(p:ℝ×ℝ):ℝ:=poleLog p.2 p.1*cauchyWeight a p.2
lemma logJoint_meas(a:ℝ):Measurable (logJoint a):=by unfold logJoint poleLog cauchyWeight;fun_prop
lemma logJoint_int{a b:ℝ}(A:0<a)(B:0≤b):
    Integrable (logJoint a) ((volume.restrict (Ioc 0 b)).prod (volume.restrict (Ioi 0))):=by
  apply (integrable_prod_iff (logJoint_meas a).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x X
    exact cauchyLog_integrable A X.1
  · apply (logMarg_Ioc_int A B).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x X
    unfold logMarg
    rw [←cauchyLog A X.1]
    apply integral_congr_ae
    exact ae_of_all _ (fun q=>by unfold logJoint;dsimp only;rw [Real.norm_of_nonneg (mul_nonneg (poleLog_nonneg q x) (cauchyWeight_nonneg A q))])

lemma logJoint_marginal_int{a b:ℝ}(A:0<a)(B:0≤b):
    IntegrableOn (fun q=>(∫x in Ioc 0 b,poleLog q x)*cauchyWeight a q) (Ioi 0):=by
  apply (logJoint_int A B).integral_prod_right.congr
  exact ae_of_all _ (fun q=>by unfold logJoint;dsimp only;rw [integral_mul_const])
lemma logJoint_marginal{a b:ℝ}(A:0<a)(B:0≤b):
    (∫q in Ioi (0:ℝ),(∫x in Ioc 0 b,poleLog q x)*cauchyWeight a q)=logPrim a b-logPrim a 0:=by
  have J:=logJoint_int A B
  have H:(∫q in Ioi (0:ℝ),(∫x in Ioc 0 b,poleLog q x)*cauchyWeight a q)=
      ∫p,logJoint a p ∂((volume.restrict (Ioc 0 b)).prod (volume.restrict (Ioi (0:ℝ)))):=by
    rw [integral_prod_symm _ J]
    apply integral_congr_ae
    exact ae_of_all _ (fun q=>by unfold logJoint;dsimp only;rw [integral_mul_const])
  rw [H,integral_prod _ J,←logMarg_integral A B]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x X
  exact cauchyLog A X.1

def gapAverage(a:ℝ)(N:ℕ):ℝ:=∫q in Ioi (0:ℝ),cellGap q N*cauchyWeight a q
lemma cellSum_int{a:ℝ}(A:0<a)(N:ℕ):
    IntegrableOn (fun q=>cellSum q N*cauchyWeight a q) (Ioi 0):=by
  unfold cellSum
  simp_rw [Finset.sum_mul]
  exact integrable_finsetSum _ (fun n _=>cauchyLog_integrable A (by positivity))
lemma cellSum_val{a:ℝ}(A:0<a)(N:ℕ):
    (∫q in Ioi (0:ℝ),cellSum q N*cauchyWeight a q)=∑n∈Finset.range N,logMarg a ((n+1:ℕ):ℝ):=by
  unfold cellSum logMarg
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun n _=>cauchyLog_integrable A (by positivity))]
  apply Finset.sum_congr rfl
  intro n _
  simpa only [Nat.cast_add,Nat.cast_one] using cauchyLog A (show 0<(n:ℝ)+1 by positivity)

theorem gapAverage_exact{a:ℝ}(A:0<a)(N:ℕ):
    gapAverage a N=logPrim a N-logPrim a 0-∑n∈Finset.range N,logMarg a ((n+1:ℕ):ℝ):=by
  have B:0≤(N:ℝ):=Nat.cast_nonneg _
  unfold gapAverage cellGap
  simp_rw [intervalIntegral.integral_of_le B,sub_mul]
  rw [integral_sub (logJoint_marginal_int A B) (cellSum_int A N),logJoint_marginal A B,cellSum_val A N]

#print axioms gapAverage_exact
end AdS5CFT4.Localization.BoundaryDressing
