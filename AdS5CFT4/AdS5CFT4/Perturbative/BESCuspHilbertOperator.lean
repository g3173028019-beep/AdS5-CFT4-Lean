import AdS5CFT4.Perturbative.BESCuspHilbertMeasure
import AdS5CFT4.Perturbative.BESCuspFredholm
/-! # Actual thermal Hilbert integral operators.
Every bounded continuous physical BES kernel sends L² of the finite
Bose measure into bounded continuous functions by Bochner integration.
The resulting actual continuous linear endomorphism of L² has the
specified integral as representative, not a postulated operator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped ENNReal BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false
def evenKernel(g:ℝ):Kernel:=⟨K0 g,1/2,by norm_num,continuous_K0 g,K0_bound g⟩
def oddKernel(g:ℝ):Kernel:=⟨K1 g,1/2,by norm_num,continuous_K1 g,K1_bound g⟩
def Happly(k:Kernel)(f:H)(t:ℝ):ℝ:=∫s,k.run t s*f s ∂thermalMeasure
theorem kernelRow_cont(k:Kernel)(t:ℝ):Continuous (k.run t):=k.continuous.comp (continuous_const.prodMk continuous_id)
theorem Happly_L1(k:Kernel)(f:H)(t:ℝ):Integrable (fun s=>k.run t s*f s) thermalMeasure:=by
  apply ((H_L1 f).norm.const_mul k.cap).mono'
    ((kernelRow_cont k t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  apply ae_of_all _
  intro s
  change ‖k.run t s*f s‖≤k.cap*‖f s‖
  rw [Real.norm_eq_abs,abs_mul,←Real.norm_eq_abs (f s)]
  exact mul_le_mul_of_nonneg_right (k.bound t s) (norm_nonneg _)
theorem Happly_bound(k:Kernel)(f:H)(t:ℝ):
    |Happly k f t|≤k.cap*massHalf*‖f‖:=by
  unfold Happly
  have E:∀ᵐ s ∂thermalMeasure,‖k.run t s*f s‖≤k.cap*‖f s‖:=by
    apply ae_of_all _
    intro s
    rw [Real.norm_eq_abs,abs_mul,←Real.norm_eq_abs (f s)]
    exact mul_le_mul_of_nonneg_right (k.bound t s) (norm_nonneg _)
  have D:=norm_integral_le_of_norm_le ((H_L1 f).norm.const_mul k.cap) E
  rw [Real.norm_eq_abs,integral_const_mul] at D
  exact D.trans ((mul_le_mul_of_nonneg_left (H_L1bound f) k.nonneg).trans_eq (by ring))
theorem Happly_cont(k:Kernel)(f:H):Continuous (Happly k f):=by
  unfold Happly
  apply MeasureTheory.continuous_of_dominated (bound:=fun s:ℝ=>k.cap*‖f s‖)
  · intro t;exact (Happly_L1 k f t).aestronglyMeasurable
  · intro t;apply ae_of_all _
    intro s
    rw [Real.norm_eq_abs,abs_mul,←Real.norm_eq_abs (f s)]
    exact mul_le_mul_of_nonneg_right (k.bound t s) (norm_nonneg _)
  · exact (H_L1 f).norm.const_mul k.cap
  · apply ae_of_all _
    intro s
    exact (k.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const
def HtoB(k:Kernel)(f:H):B:=bounded (Happly k f) (k.cap*massHalf*‖f‖) (Happly_cont k f) (Happly_bound k f)
theorem HtoB_norm(k:Kernel)(f:H):‖HtoB k f‖≤k.cap*massHalf*‖f‖:=
  bounded_norm _ _ (by positivity [k.nonneg,massHalf_nonneg]) _ _
def HtoBLin(k:Kernel):H→ₗ[ℝ]B where
  toFun:=HtoB k
  map_add' f h:=by
    ext t
    change Happly k (f+h) t=Happly k f t+Happly k h t
    unfold Happly
    rw [←integral_add (Happly_L1 k f t) (Happly_L1 k h t)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f h] with s S
    rw [S]
    change k.run t s*(f s+h s)=k.run t s*f s+k.run t s*h s
    ring
  map_smul' a f:=by
    ext t
    change Happly k (a • f) t=a*Happly k f t
    unfold Happly
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a f] with s S
    rw [S]
    change k.run t s*(a*f s)=a*(k.run t s*f s)
    ring
def HtoBOp(k:Kernel):H→L[ℝ]B:=(HtoBLin k).mkContinuous (k.cap*massHalf)
  (HtoB_norm k)
def BtoH:B→L[ℝ]H:=BoundedContinuousFunction.toLp 2 thermalMeasure ℝ
def HOp(k:Kernel):H→L[ℝ]H:=BtoH.comp (HtoBOp k)
theorem HOp_ae(k:Kernel)(f:H):HOp k f=ᵐ[thermalMeasure] Happly k f:=
  BoundedContinuousFunction.coeFn_toLp _ _ _ _
theorem Happly_BCF(k:Kernel)(f:B)(t:ℝ):Happly k (BtoH f) t=thermalApply k f t:=by
  unfold Happly thermalApply
  have E: (BtoH f)=ᵐ[thermalMeasure] f:=BoundedContinuousFunction.coeFn_toLp _ _ _ _
  rw [show (∫s,k.run t s*(BtoH f) s ∂thermalMeasure)=∫s,k.run t s*f s ∂thermalMeasure by
    apply integral_congr_ae;filter_upwards [E] with s S;rw [S]]
  exact thermal_measure_integral _
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.HOp_ae
#print axioms AdS5CFT4.Perturbative.BES.Cusp.Happly_BCF
