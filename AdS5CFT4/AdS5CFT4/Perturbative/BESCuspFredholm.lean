import AdS5CFT4.Perturbative.BESCuspDressingKernel
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.Units
/-! # Actual small-coupling Fredholm equation on bounded continuous functions.
Use the weight z(t) explicitly and the physical BES even+odd+doubled
dressing kernel. The same operator construction also applies to the
undressed main kernel for a clean comparison. A proved global norm
bound establishes a non-vacuous inverse in the Banach algebra of
continuous linear endomorphisms. The integral equation is the
specified physical high-spin BES input, not derived here from the full QFT. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option maxHeartbeats 800000
abbrev B:=ℝ→ᵇℝ
abbrev L:=B→L[ℝ]B
structure Kernel where
  run : ℝ→ℝ→ℝ
  cap : ℝ
  nonneg : 0≤cap
  continuous : Continuous (fun p:ℝ×ℝ=>run p.1 p.2)
  bound : ∀ t s,|run t s|≤cap
def mainKernel (g:ℝ):Kernel:=⟨Kmain g,1,by norm_num,continuous_Kmain g,Kmain_bound g⟩
def fullKernel (g:ℝ):Kernel:=⟨Kfull g,major g,by unfold major;positivity [ (moment_pos 1 (by decide)).le ],continuous_Kfull g,Kfull_bound g⟩
def bounded (f:ℝ→ℝ) (c:ℝ) (F:Continuous f) (H:∀t,|f t|≤c):B:=
  BoundedContinuousFunction.mkOfBound ⟨f,F⟩ (2*c) (fun x y=>by
    rw [Real.dist_eq];calc |f x-f y|≤|f x|+|f y|:=by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (f x) (-f y)
         _≤2*c:=by linarith [H x,H y])
theorem bounded_read (f:ℝ→ℝ) (c:ℝ) (F:Continuous f) (H:∀t,|f t|≤c) (t:ℝ):
    bounded f c F H t=f t:=rfl
theorem bounded_norm (f:ℝ→ℝ) (c:ℝ) (C:0≤c) (F:Continuous f) (H:∀t,|f t|≤c):
    ‖bounded f c F H‖≤c:=by
  apply (BoundedContinuousFunction.norm_le C).mpr;intro t
  simpa only [bounded_read,Real.norm_eq_abs] using H t
theorem potential_cont (k:Kernel):Continuous (fun t=>k.run t 0):=by
  have E:Continuous ((fun p:ℝ×ℝ=>k.run p.1 p.2) ∘ (fun t:ℝ=>(t,(0:ℝ)))):=
    k.continuous.comp (continuous_id.prodMk continuous_const)
  exact E
def potential (k:Kernel):B:=bounded (fun t=>k.run t 0) k.cap (potential_cont k) (fun t=>k.bound t 0)
theorem potential_eval (k:Kernel) (t:ℝ):potential k t=k.run t 0:=rfl
theorem potential_norm (k:Kernel):‖potential k‖≤k.cap:=bounded_norm _ _ k.nonneg _ _
def thermalApply (k:Kernel) (f:B) (t:ℝ):ℝ:=∫r in Ioi (0:ℝ),z r*(k.run t r*f r)
theorem apply_L1 (k:Kernel) (f:B) (t:ℝ):IntegrableOn (fun r=>z r*(k.run t r*f r)) (Ioi (0:ℝ)):=by
  have C:Continuous (fun r=>k.run t r*f r):=(k.continuous.comp (continuous_const.prodMk continuous_id : Continuous (fun r:ℝ=>(t,r)))).mul f.continuous
  exact thermal_L1 C.measurable (k.cap*‖f‖) (fun r=>by
    rw [abs_mul]
    exact mul_le_mul (k.bound t r) (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm r) (abs_nonneg _) k.nonneg)
theorem apply_bound (k:Kernel) (f:B) (t:ℝ):|thermalApply k f t|≤k.cap*moment 1*‖f‖:=by
  unfold thermalApply
  have E:=thermal_bound (f:=fun r=>k.run t r*f r) (k.cap*‖f‖) (fun r=>by
    rw [abs_mul];exact mul_le_mul (k.bound t r) (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm r) (abs_nonneg _) k.nonneg)
  convert E using 1 <;>ring
theorem continuous_apply (k:Kernel) (f:B):Continuous (thermalApply k f):=by
  unfold thermalApply
  apply MeasureTheory.continuous_of_dominated (bound:=fun r:ℝ=>(k.cap*‖f‖)*z r)
  · intro t;exact (apply_L1 k f t).aestronglyMeasurable
  · intro t
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (z_pos R),abs_mul]
    have K:=mul_le_mul (k.bound t r) (show |f r|≤‖f‖ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm r) (abs_nonneg _) k.nonneg
    calc _≤z r*(k.cap*‖f‖):=mul_le_mul_of_nonneg_left K (z_pos R)
         _=_:=by ring
  · exact z_L1.const_mul _
  · apply ae_of_all;intro r;exact continuous_const.mul ((k.continuous.comp (continuous_id.prodMk continuous_const : Continuous (fun t:ℝ=>(t,r)))).mul continuous_const)
def weightOp (k:Kernel) (f:B):B:=bounded (thermalApply k f) (k.cap*moment 1*‖f‖) (continuous_apply _ _) (apply_bound _ _)
theorem weightOp_eval (k:Kernel) (f:B) (t:ℝ):weightOp k f t=thermalApply k f t:=rfl
theorem weightOp_norm (k:Kernel) (f:B):‖weightOp k f‖≤k.cap*moment 1*‖f‖:=
  bounded_norm _ _ (mul_nonneg (mul_nonneg k.nonneg (moment_pos 1 (by decide)).le) (norm_nonneg _)) _ _
def weightLinear (k:Kernel):B→ₗ[ℝ]B where
  toFun:=weightOp k
  map_add' f h:=by
    ext t
    change thermalApply k (f+h) t=thermalApply k f t+thermalApply k h t
    unfold thermalApply
    rw [←integral_add (apply_L1 k f t) (apply_L1 k h t)]
    apply setIntegral_congr_fun measurableSet_Ioi;intro r _
    simp [BoundedContinuousFunction.add_apply];ring
  map_smul' a f:=by
    ext t
    change thermalApply k (a • f) t=a*thermalApply k f t
    unfold thermalApply;rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro r _
    simp [BoundedContinuousFunction.smul_apply,smul_eq_mul];ring
def thermalOp (k:Kernel):L:=(weightLinear k).mkContinuous (k.cap*moment 1) (weightOp_norm k)
theorem thermalOp_apply (k:Kernel) (f:B) (t:ℝ):thermalOp k f t=thermalApply k f t:=rfl
theorem thermalOp_norm (k:Kernel):‖thermalOp k‖≤k.cap*moment 1:=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg k.nonneg (moment_pos 1 (by decide)).le) _
def contraction (g:ℝ) (k:Kernel):ℝ:=4*g^2*k.cap*moment 1
def correction (g:ℝ) (k:Kernel):L:=(4*g^2) • thermalOp k
theorem correction_bound (g:ℝ) (k:Kernel):‖correction g k‖≤contraction g k:=by
  unfold correction contraction
  calc ‖(4*g^2) • thermalOp k‖ ≤ ‖4*g^2‖*‖thermalOp k‖:=ContinuousLinearMap.opNorm_smul_le (4*g^2) (thermalOp k)
       _ = (4*g^2)*‖thermalOp k‖:=by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
       _≤(4*g^2)*(k.cap*moment 1):=mul_le_mul_of_nonneg_left (thermalOp_norm k) (by positivity)
       _=_:=by ring
def inverseUnit (g:ℝ) (k:Kernel) (H:contraction g k<1):Lˣ:=
  Units.oneSub (-(correction g k)) (by simpa only [ContinuousLinearMap.opNorm_neg] using (correction_bound g k).trans_lt H)
theorem inverseUnit_val (g:ℝ) (k:Kernel) (H:contraction g k<1):
    (inverseUnit g k H:L)=1+correction g k:=by unfold inverseUnit;rw [Units.val_oneSub];exact sub_neg_eq_add (1:L) (correction g k)
def solve (g:ℝ) (k:Kernel) (H:contraction g k<1):B:=
  (((inverseUnit g k H)⁻¹:Lˣ):L) (potential k)
theorem solve_equation (g:ℝ) (k:Kernel) (H:contraction g k<1):
    solve g k H=potential k-correction g k (solve g k H):=by
  have E:(1+correction g k)*(((inverseUnit g k H)⁻¹:Lˣ):L)=1:=by
    rw [←inverseUnit_val g k H];exact (inverseUnit g k H).mul_inv
  have J:=congrArg (fun A:L=>A (potential k)) E
  simp only [mul_apply_eq_comp,add_apply,one_apply_eq_self] at J
  change solve g k H+correction g k (solve g k H)=potential k at J
  exact eq_sub_iff_add_eq.mpr J
theorem solve_integral_equation (g:ℝ) (k:Kernel) (H:contraction g k<1) (t:ℝ):
    solve g k H t=k.run t 0-4*g^2*thermalApply k (solve g k H) t:=by
  have E:=congrArg (fun f:B=>f t) (solve_equation g k H)
  simpa only [potential_eval,correction,smul_apply,sub_apply,smul_eq_mul,thermalOp_apply] using E
theorem solve_unique (g:ℝ) (k:Kernel) (H:contraction g k<1) (f:B)
    (F:f=potential k-correction g k f):f=solve g k H:=by
  have S:=solve_equation g k H
  have D:f-solve g k H= -(correction g k (f-solve g k H)):=by
    calc f-solve g k H=(potential k-correction g k f)-(potential k-correction g k (solve g k H)):=by rw [←F,←S]
         _=-(correction g k (f-solve g k H)):=by rw [map_sub];abel
  have N:‖f-solve g k H‖≤contraction g k*‖f-solve g k H‖:=by
    calc _=‖correction g k (f-solve g k H)‖:=by simpa only [norm_neg] using congrArg (fun p:B=>‖p‖) D
         _≤‖correction g k‖*‖f-solve g k H‖:=ContinuousLinearMap.le_opNorm _ _
         _≤_:=mul_le_mul_of_nonneg_right (correction_bound _ _) (norm_nonneg _)
  have Z:‖f-solve g k H‖=0:=by
    by_contra C
    have P:0<‖f-solve g k H‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm C)
    have W:=mul_lt_mul_of_pos_right H P
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp Z)
theorem solve_norm (g:ℝ) (k:Kernel) (H:contraction g k<1):
    ‖solve g k H‖≤k.cap/(1-contraction g k):=by
  have E:‖solve g k H‖≤k.cap+contraction g k*‖solve g k H‖:=by
    calc _=‖potential k-correction g k (solve g k H)‖:=congrArg norm (solve_equation g k H)
         _≤‖potential k‖+‖correction g k (solve g k H)‖:=norm_sub_le _ _
         _≤_:=add_le_add (potential_norm k) ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (correction_bound _ _) (norm_nonneg _)))
  apply (le_div_iff₀ (sub_pos.mpr H)).mpr;nlinarith
theorem small_full_neighborhood:∀ᶠ g:ℝ in 𝓝 0,contraction g (fullKernel g)<1:=by
  have C:Continuous (fun g:ℝ=>contraction g (fullKernel g)):=by unfold contraction fullKernel major;fun_prop
  have H:Tendsto (fun g:ℝ=>contraction g (fullKernel g)) (𝓝 0) (𝓝 0):=by
    have E:Tendsto (fun g:ℝ=>contraction g (fullKernel g)) (𝓝 0) (𝓝 (contraction 0 (fullKernel 0))):=C.continuousAt.tendsto
    simpa [contraction] using E
  exact H.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.solve_equation
#print axioms AdS5CFT4.Perturbative.BES.Cusp.solve_unique
