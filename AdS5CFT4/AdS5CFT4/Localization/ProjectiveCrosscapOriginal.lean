import AdS5CFT4.Localization.ProjectiveCrosscapWeakMeasure
import AdS5CFT4.Localization.ProjectiveCrosscapCount
import AdS5CFT4.Localization.BoundaryNeumannFree
/-! Original real RP^4 sector, with exact labelled-Cartan width
and its physical eta sign. Its leading weak-coupling power follows
from the true equal-holonomy root count, not a saddle assumption. -/
open Real Finset MeasureTheory Filter Matrix
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ProjectiveCrosscap
open WallRootLimit (rootProd)
def sameCount {n:ℕ}(m:Fin n→Bool):ℕ:=
  ∑i,∑j∈univ.filter (i<·),if m j=m i then 1 else 0
theorem root_count (n:ℕ):∑i:Fin n,∑j∈univ.filter (i<·),(1:ℕ)=n.choose 2:=by
  induction n with
  |zero=>simp
  |succ n IH=>
    rw [Fin.sum_univ_succ]
    simp only [sum_filter,Fin.sum_univ_succ,lt_irrefl,Fin.not_lt_zero,↓reduceIte,Fin.succ_pos,Fin.succ_lt_succ_iff,zero_add]
    simp only [sum_filter] at IH
    rw [IH,Nat.choose_succ_succ,Nat.choose_one_right]
    simp [Nat.add_comm]
theorem same_cross {n:ℕ}(m:Fin n→Bool):sameCount m+crossCount m=n.choose 2:=by
  unfold sameCount crossCount
  rw [←sum_add_distrib]
  simp_rw [←sum_add_distrib]
  have E(i j:Fin n):(if m j=m i then (1:ℕ) else 0)+(if m j=m i then 0 else 1)=1:=by split <;>simp
  simp_rw [E,root_count]
theorem weakPower {n:ℕ}(m:Fin n→Bool):
    n+2*sameCount m=(ones m)^2+(zeros m)^2:=by
  have C:=counts m
  have D:=same_cross m
  rw [cross_exact] at D
  have E:((n.choose 2:ℕ):ℝ)=(n:ℝ)*((n:ℝ)-1)/2:=BoundaryNeumann.degree n
  have CR:(ones m:ℝ)+(zeros m:ℝ)=n:=by exact_mod_cast C
  have DR:(sameCount m:ℝ)+(ones m:ℝ)*(zeros m:ℝ)=(n.choose 2:ℝ):=by exact_mod_cast D
  rw [E] at DR
  exact_mod_cast (show (n:ℝ)+2*(sameCount m:ℝ)=(ones m:ℝ)^2+(zeros m:ℝ)^2 by nlinarith only [CR,DR,congrArg (fun z:ℝ↦z^2) CR])
def rawSector {n:ℕ}(σ:ℝ)(m:Fin n→Bool)(x:cartan n):ℝ:=
  exp (-(BoundaryNeumann.halfsq x)/σ^2)*qFactor x*lens x m
def cartanSector {n:ℕ}(σ:ℝ)(m:Fin n→Bool):ℝ:=∫x:cartan n,rawSector σ m x
def reducedPartition (n:ℕ)(σ:ℝ):ℝ:=
  (∑m:Fin n→Bool,phase m*cartanSector σ m)/(2^n*(n.factorial:ℝ))
theorem source_original {n:ℕ}(σ:ℝ)(m:Fin n→Bool)(x:cartan n)(X:Function.Injective x):
    (phase m*rawSector σ m x:ℂ)=
      ((exp (-(BoundaryNeumann.halfsq x)/σ^2):ℝ):ℂ)*
      ((Matrix.vandermonde x).det:ℂ)/(BoundaryNeumann.hyper (2*π) x:ℂ)*
      (hyperPlus x m)^2:=by
  rw [square_actual]
  unfold rawSector
  rw [q_ratio x X]
  push_cast;ring
theorem lens_scaling {σ:ℝ}(S:σ≠0)(d:ℝ)(e f:Bool):
    lensRoot (σ*d) e f=(if e=f then σ^2 else 1)*rootScaled σ d e f:=by
  unfold lensRoot rootScaled
  by_cases E:e=f
  · rw [if_pos E,if_pos E,if_pos E,same_at S]
    rw [show π*(σ*d)/2=π*σ*d/2 by ring]
    field_simp
  · simp [E,mul_assoc]
theorem lens_scaled {n:ℕ}{σ:ℝ}(S:σ≠0)(m:Fin n→Bool)(x:cartan n):
    lens (σ•x) m=σ^(2*sameCount m)*rootProd (fun i j↦rootScaled σ (x j-x i) (m j) (m i)):=by
  unfold lens
  simp_rw [Pi.smul_apply,smul_eq_mul,←mul_sub,lens_scaling S]
  rw [WallRootLimit.product]
  congr 1
  unfold rootProd sameCount
  have H(i j:Fin n):(if m j=m i then σ^2 else 1)=σ^(2*(if m j=m i then 1 else 0:ℕ)):=by split <;>simp
  simp_rw [H,pow_mul,Finset.prod_pow_eq_pow_sum]
theorem original_scaled {n:ℕ}{σ:ℝ}(S:σ≠0)(m:Fin n→Bool)(x:cartan n):
    rawSector σ m (σ•x)=σ^(2*sameCount m)*(BoundaryNeumann.gweight x*weakWeight σ m x):=by
  unfold rawSector BoundaryNeumann.gweight weakWeight
  rw [BoundaryNeumann.halfsq_scale,lens_scaled S]
  have E:-(σ^2*BoundaryNeumann.halfsq x)/σ^2=-(BoundaryNeumann.halfsq x):=by field_simp
  rw [E];ring
theorem original_weakI {n:ℕ}{σ:ℝ}(S:0<σ)(T:σ≤1)(m:Fin n→Bool):
    Integrable (rawSector σ m) volume:=by
  rw [←integrable_comp_smul_iff volume (rawSector σ m) S.ne']
  simp_rw [original_scaled S.ne']
  exact (BoundaryNeumann.volumeI _ (weakI S T m)).const_mul _
theorem partition_scaled {n:ℕ}{σ:ℝ}(S:0<σ)(m:Fin n→Bool):
    cartanSector σ m/σ^(n+2*sameCount m)=
      BoundaryNeumann.sqrtTwoPi^n*(∫x,weakWeight σ m x ∂gaussianCartan n):=by
  have V:=Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan n))
    (rawSector σ m) (inv_nonneg.mpr S.le)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_inv,smul_eq_mul] at V
  simp_rw [original_scaled S.ne',integral_const_mul] at V
  rw [BoundaryNeumann.volumeUnit,inv_pow] at V
  unfold cartanSector
  rw [pow_add]
  field_simp [S.ne'] at V ⊢
  linear_combination -V
theorem original_weak_limit {n:ℕ}(m:Fin n→Bool):
    Tendsto (fun σ:ℝ↦cartanSector σ m/σ^((ones m)^2+(zeros m)^2))
      (𝓝[>] (0:ℝ))
      (𝓝 (BoundaryNeumann.sqrtTwoPi^n*(∫x,weakWeight 0 m x ∂gaussianCartan n))):=by
  refine ((weak_limit m).const_mul (BoundaryNeumann.sqrtTwoPi^n)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ S
  rw [←weakPower]
  exact (partition_scaled S m).symm
#print axioms source_original
#print axioms original_weak_limit
end AdS5CFT4.Localization.ProjectiveCrosscap
