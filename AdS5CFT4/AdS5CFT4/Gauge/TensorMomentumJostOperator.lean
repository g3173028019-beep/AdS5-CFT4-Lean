import AdS5CFT4.Gauge.TensorMomentumOptical
import AdS5CFT4.Gauge.ShearComplexHorizonHolomorphic
/-! Reuse the rigorously checked complex optical Jost tail operator on
a new physically derived density. Multiplication by the positive
density ratio is exact; its uniform bound controls the genuine
nonzero-momentum contraction on a sufficiently narrow horizon band. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn ext_val ext_cont)
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open AdS5CFT4.Gauge.Chaos.Euler (mulOp)
open scoped Topology ContDiff
theorem density_floor (B:Band) (t:ℝ):3*width B≤dens B t:=by
  have p:=rad_mem B t
  have r:0<rad B t:=lt_of_lt_of_le (by norm_num) p.1
  have z:(rad B t)^2≤1:=by simpa using pow_le_pow_left₀ r.le p.2 2
  unfold dens;rw [mul_comm 3 (width B)]
  apply mul_le_mul_of_nonneg_left _ (width_pos B).le
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg ((rad B t)^2)]
theorem density_strict (B:Band) (t:ℝ):0<dens B t:=(mul_pos (by norm_num) (width_pos B)).trans_le (density_floor B t)
def weightRatio (k:ℝ) (B:Band) (t:ℝ):ℝ:=tensorDensity k B t/dens B t
theorem weightRatio_cont (k:ℝ) (B:Band):Continuous (weightRatio k B):=
  ((density_cont B).add continuous_const).div (density_cont B) (fun t=>(density_strict B t).ne')
theorem weightRatio_bound (k:ℝ) (B:Band) (t:ℝ):0≤weightRatio k B t ∧ weightRatio k B t≤1+k^2/3:=by
  have f:=density_strict B t
  constructor
  · exact div_nonneg (tensor_density k B t).1 f.le
  · unfold weightRatio tensorDensity
    apply (div_le_iff₀ f).mpr
    have u:=mul_le_mul_of_nonneg_left (density_floor B t) (show 0≤k^2/3 by positivity)
    nlinarith
def weightMap (k:ℝ) (B:Band):S:=⟨fun t=>(weightRatio k B t:ℂ),
  (Complex.continuous_ofReal.comp (weightRatio_cont k B)).continuousOn.restrict⟩
theorem weightMap_norm (k:ℝ) (B:Band):‖weightMap k B‖≤1+k^2/3:=by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t;change ‖(weightRatio k B t:ℂ)‖≤_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weightRatio_bound k B t).1]
  exact (weightRatio_bound k B t).2
def tensorScatter (k:ℝ) (B:Band) (q:ℂ):Hop:=(scatterOperator B q).comp (mulOp (weightMap k B))
theorem tensor_scatter_bound {q:ℂ} (h:0<q.re) (k:ℝ) (B:Band):
    ‖tensorScatter k B q‖≤24*width B/‖q‖*(1+k^2/3):=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [(width_pos B).le])
  intro U
  change ‖scatterOperator B q (weightMap k B*U)‖≤_
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  calc _≤(24*width B/‖q‖)*(‖weightMap k B‖*‖U‖):=
        mul_le_mul (scatterOperator_bound h B) (norm_mul_le _ _) (norm_nonneg _) (by positivity [(width_pos B).le])
    _≤_:=by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weightMap_norm k B) (by positivity [(width_pos B).le])) (norm_nonneg _)
def narrowK (k:ℝ) (q:ℂ) (h:0<q.re):Band:=narrow (q.re/(1+k^2/3)) (by positivity)
theorem tensor_contraction {q:ℂ} (h:0<q.re) (k:ℝ):
    ‖tensorScatter k (narrowK k q h) q‖<1:=by
  have p:0<‖q‖:=norm_pos_iff.mpr (q_ne h)
  have f:0<1+k^2/3:=by positivity
  have W:width (narrowK k q h)≤(q.re/(1+k^2/3))/100:=narrow_bound (div_pos h f)
  refine (tensor_scatter_bound h k _).trans_lt ?_
  have a:width (narrowK k q h)*(1+k^2/3)≤q.re/100:=by
    have E:=mul_le_mul_of_nonneg_right W f.le
    have v:q.re/(1+k^2/3)/100*(1+k^2/3)=q.re/100:=by field_simp [f.ne'] <;>ring
    rw [v] at E;exact E
  calc _=24*(width (narrowK k q h)*(1+k^2/3))/‖q‖:=by ring
    _<1:=(div_lt_one p).mpr (by linarith [re_norm h])
def tensorMode (k:ℝ) (q:ℂ) (h:0<q.re):S:=
  Ring.inverse (1-tensorScatter k (narrowK k q h) q) (ContinuousMap.const _ 1)
theorem tensor_mode_law {q:ℂ} (h:0<q.re) (k:ℝ) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    extn (tensorMode k q h) t=1+scatterC q (narrowK k q h) (weightMap k (narrowK k q h)*tensorMode k q h) t:=by
  let B:=narrowK k q h
  let T:=tensorScatter k B q
  have p:‖T‖<1:=tensor_contraction h k
  have H:((1-T)*Ring.inverse (1-T):Hop)=1:=by rw [NormedRing.inverse_one_sub T p];exact (Units.oneSub T p).mul_inv
  have E:=congrArg (fun Z:Hop=>Z (ContinuousMap.const _ 1)) H
  have A:tensorMode k q h-T (tensorMode k q h)=ContinuousMap.const _ 1:=E
  have K:tensorMode k q h=ContinuousMap.const _ 1+T (tensorMode k q h):=sub_eq_iff_eq_add.mp A
  let x:Seg:=⟨t,ht⟩
  have v:=congrArg (fun f:S=>f x) K
  rw [show extn (tensorMode k q h) t=tensorMode k q h x from ext_val _ x]
  change _=1+scatterMapC q h B (weightMap k B*tensorMode k q h) x
  rw [←scatterOperator_map h];exact v
#print axioms tensor_contraction
#print axioms tensor_mode_law
end AdS5CFT4.Gauge.TensorMomentum

