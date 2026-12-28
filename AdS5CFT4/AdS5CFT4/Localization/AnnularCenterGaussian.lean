import AdS5CFT4.Localization.DGWGapGaussian
import AdS5CFT4.Localization.Center
import Mathlib.Probability.Independence.Integration
/-! # Independent real center and all traceless Gaussian coordinates
This starts from the background product Gaussian and the actual joint
linear law. Independence is proved for the whole trace-free vector,
not individual coordinates merely pairwise. The Weyl density is then
restored, using its invariance under the common shift. -/
open MeasureTheory ProbabilityTheory Real Finset
open scoped ProbabilityTheory NNReal
noncomputable section
namespace AdS5CFT4.Localization.AnnularCenter
open DGWGapGaussian

def a (N:ℕ):cartan N:=fun _ ↦(sqrt N)⁻¹
def b {N:ℕ}(j:Fin N):cartan N:=fun i↦(if i=j then 1 else 0)-1/N

def center {N:ℕ}(x:cartan N):ℝ:=lin (a N) x

theorem center_read {N:ℕ}(x:cartan N):center x=(sqrt (N:ℝ))⁻¹*∑i,x i:=by
  simp [center,lin,a,mul_sum]
theorem traceless_read{N:ℕ}(j:Fin N)(x:cartan N):lin (b j) x=traceFree x j:=by
  unfold lin b traceFree
  simp_rw [sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,←mul_sum]
  ring
theorem orthogonal{N:ℕ}(H:0<N)(j:Fin N):∑i,a N i*b j i=0:=by
  have P:(N:ℝ)≠0:=by exact_mod_cast H.ne'
  simp only [a,b,mul_sub,sum_sub_distrib,←mul_sum,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  <;> ring

theorem center_map{N:ℕ}(H:0<N):(gaussianCartan N).map (center (N:=N))=stdGaussian:=by
  unfold center;rw [lin_map]
  congr 1
  apply NNReal.eq
  change (∑i:Fin N,(a N i)^2)=1
  simp only [a,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_pow,sq_sqrt (Nat.cast_nonneg N)]
  have P:(N:ℝ)≠0:=by exact_mod_cast H.ne'
  field_simp <;> norm_num

theorem actual_independent{N:ℕ}(H:0<N):IndepFun (center (N:=N)) traceFree (gaussianCartan N):=by
  let L:cartan N→L[ℝ](Fin 1→ℝ):=ContinuousLinearMap.pi (fun _↦linCLM (a N))
  let R:cartan N→L[ℝ]cartan N:=ContinuousLinearMap.pi (fun j↦linCLM (b j))
  have G:HasGaussianLaw (fun x:cartan N↦((fun _:Fin 1↦center x),traceFree x)) (gaussianCartan N):=by
    have E: (fun x:cartan N↦((fun _:Fin 1↦center x),traceFree x))=(fun x↦(L.prod R) x):=by
      funext x;apply Prod.ext
      · funext i;exact (lin_apply _ _).symm
      · funext j;exact ((lin_apply _ _).trans (traceless_read j x)).symm
    rw [E]
    simpa only [id_eq] using (cartan_gaussian N).map_fun (L.prod R)
  have I:=G.indepFun_of_covariance_eval (X:=fun (_:Fin 1)↦center (N:=N)) (Y:=fun j x↦traceFree x j)
    (fun i j↦by
      simp only [center,←funext (traceless_read j)] 
      exact (lin_cov (a N) (b j)).trans (orthogonal H j))
  simpa only [Function.comp_def,id_eq] using I.comp (φ:=fun x:Fin 1→ℝ↦x 0) (ψ:=id)
    (by fun_prop) measurable_id

theorem centered_weight {N:ℕ}(x:cartan N):weylWeight (traceFree x)=weylWeight x:=by
  unfold traceFree
  convert weylWeight_shift x (-(∑k,x k)/N) using 1
  congr 1
  funext i;ring

def moment(h:ℕ):ℝ:=∫z:ℝ,z^h ∂stdGaussian

@[simp] theorem moment_zero:moment 0=1:=by simp [moment]
@[simp] theorem moment_one:moment 1=0:=by simp [moment,integral_id_gaussianReal]
@[simp] theorem moment_two:moment 2=1:=by
  have H:=tiltedMoment_recurrence 0 0
  simpa [moment,tiltedMoment] using H

theorem actual_center_factor{N:ℕ}(H:0<N)(f:cartan N→ℝ)(F:Measurable f)(h:ℕ):
    (∫x:cartan N,(center x)^h*f (traceFree x) ∂weylMeasure N)=
      moment h*(∫x:cartan N,f (traceFree x) ∂weylMeasure N):=by
  have A:Measurable (center (N:=N)):=by unfold center lin;fun_prop
  have B:Measurable (traceFree (N:=N)):=by unfold traceFree;fun_prop
  have W:Measurable (weylWeight (N:=N)):=by
    simp_rw [show (weylWeight : cartan N→ℝ)=fun x↦(∏ i:Fin N,∏j∈Finset.Ioi i,(x j-x i))^2 from funext weylWeight_differences]
    fun_prop
  let g:=fun x:cartan N↦weylWeight x*f x
  have I:IndepFun (fun x:cartan N↦(center x)^h) (fun x:cartan N↦g (traceFree x)) (gaussianCartan N):=
    (actual_independent H).comp (φ:=fun z:ℝ↦z^h) (ψ:=g) (measurable_id.pow_const h) (W.mul F)
  have D:=I.integral_fun_mul_eq_mul_integral (A.pow_const h).aestronglyMeasurable ((W.mul F).comp B).aestronglyMeasurable
  have E:(∫x:cartan N,(center x)^h ∂gaussianCartan N)=moment h:=by
    rw [←integral_map (f:=fun z:ℝ↦z^h) A.aemeasurable (measurable_id.pow_const h).aestronglyMeasurable,center_map H,moment]
  rw [E] at D
  simp_rw [g,centered_weight] at D
  rw [integral_weylMeasure,integral_weylMeasure]
  simpa only [mul_comm, mul_left_comm,mul_assoc] using D
#print axioms actual_independent
#print axioms actual_center_factor
end AdS5CFT4.Localization.AnnularCenter
