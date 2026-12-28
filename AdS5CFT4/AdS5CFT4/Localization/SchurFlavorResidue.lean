import AdS5CFT4.Localization.SchurFlavorRegular
import AdS5CFT4.Localization.SchurFlavorCollision
/-! # Genuine fixed-rank scalar-pole residue of the refined Schur contour
Use the positive paired form of Beccaria--Cabo-Bizet arXiv:2403.06509
Eq.(2.2), with z=q^(1/2)u. The actual Haar opposite-root pairs include
the n=0 Vandermonde over scalar denominator, while normalized regular
tails are the positive Pochhammer factors proved in this lane.
After removing (1−z)^(-N), dominated convergence on the original
angle measure gives residue 1/N!, not merely a formal letter count.
-/
noncomputable section
open MeasureTheory Filter Real Finset
open scoped Topology
namespace AdS5CFT4.Localization.SchurFlavor
open SchurGas
def pairs(N:ℕ):Finset (Fin N×Fin N):=univ.filter (fun e↦e.1<e.2)
def logWeight{N:ℕ}(q z:ℝ)(x:Fin N→ℝ):ℝ:=
    (N:ℝ)*regularLog q z 1+∑e∈pairs N,2*regularLog q z (rootAngle x e.1 e.2)
def normalizedIntegrand{N:ℕ}(q z:ℝ)(x:Fin N→ℝ):ℝ:=
    Real.exp (logWeight q z x)*∏e∈pairs N,rootRatio z (rootAngle x e.1 e.2)
def refinedU(N:ℕ)(q z:ℝ):ℝ:=((1-z)^N)⁻¹*((N.factorial:ℝ)⁻¹*∫x:Fin N→ℝ,normalizedIntegrand q z x ∂angles N)
theorem normalized_value{N:ℕ}(q:ℝ){z:ℝ}(Z:z<1):
    (1-z)^N*refinedU N q z=(N.factorial:ℝ)⁻¹*∫x:Fin N→ℝ,normalizedIntegrand q z x ∂angles N:=by
  unfold refinedU
  rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt Z))),one_mul]
theorem log_weight_meas{N:ℕ}(q z:ℝ):Measurable (logWeight (N:=N) q z):=by
  unfold logWeight regularLog
  apply Measurable.add (measurable_const)
  apply Finset.measurable_sum
  intro e _
  apply measurable_const.mul
  apply Measurable.tsum
  intro n
  unfold regularTerm logFactor
  fun_prop
theorem normalized_meas{N:ℕ}(q z:ℝ):Measurable (normalizedIntegrand (N:=N) q z):=by
  unfold normalizedIntegrand
  apply (Real.measurable_exp.comp (log_weight_meas q z)).mul
  apply Finset.measurable_prod
  intro e _
  unfold rootRatio
  fun_prop
def logUniform(N:ℕ)(q r:ℝ):ℝ:=((N:ℝ)+2*(pairs N).card)*(∑'n,regularBound q r n)
theorem log_weight_upper{N:ℕ}{q r z:ℝ}(Q:0<q)(R:q<r)(Z:r≤z)(Z1:z≤1)(x:Fin N→ℝ):
    logWeight q z x≤logUniform N q r:=by
  have H:(regularLog q z 1)≤∑'n,regularBound q r n:=
    (le_abs_self _).trans (regular_log_bound Q R Z Z1 (w:=1) norm_one)
  have J(e:Fin N×Fin N):regularLog q z (rootAngle x e.1 e.2)≤∑'n,regularBound q r n:=
    (le_abs_self _).trans (regular_log_bound Q R Z Z1 (root_unit x e.1 e.2))
  unfold logWeight logUniform
  have A:=mul_le_mul_of_nonneg_left H (show 0≤(N:ℝ) by positivity)
  have B:=sum_le_sum (s:=pairs N) (fun e _↦mul_le_mul_of_nonneg_left (J e) (by norm_num:0≤(2:ℝ)))
  simp [Finset.sum_const,nsmul_eq_mul] at B
  linarith
theorem normalized_bound{N:ℕ}{q r z:ℝ}(Q:0<q)(R:q<r)(Z:r≤z)(Z1:z<1)(x:Fin N→ℝ):
    ‖normalizedIntegrand q z x‖≤Real.exp (logUniform N q r)*(r⁻¹)^((pairs N).card):=by
  have R0:0<r:=Q.trans R
  have Z0:0<z:=R0.trans_le Z
  have A(e:Fin N×Fin N):0≤rootRatio z (rootAngle x e.1 e.2)∧
      rootRatio z (rootAngle x e.1 e.2)≤r⁻¹:=by
    obtain ⟨H,K⟩:=root_ratio_bound Z0 Z1 (root_unit x e.1 e.2)
    exact ⟨H,K.trans ((inv_le_inv₀ Z0 R0).mpr Z)⟩
  unfold normalizedIntegrand
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (prod_nonneg (fun e _↦(A e).1)))]
  refine mul_le_mul (Real.exp_le_exp.mpr (log_weight_upper Q R Z Z1.le x)) ?_
    (prod_nonneg (fun e _↦(A e).1)) (Real.exp_nonneg _)
  rw [←prod_const]
  exact Finset.prod_le_prod₀ (fun e _↦(A e).1) (fun e _↦(A e).2)
theorem log_weight_limit{N:ℕ}{q:ℝ}(Q:0<q)(Q1:q<1)(x:Fin N→ℝ):
    Tendsto (fun z:ℝ↦logWeight q z x) (𝓝[<] 1) (𝓝 0):=by
  unfold logWeight
  have H:=(regular_at_pole Q Q1 (w:=1) norm_one).const_mul (N:ℝ)
  have J:=tendsto_finsetSum (pairs N) (fun e _↦(regular_at_pole Q Q1 (root_unit x e.1 e.2)).const_mul (2:ℝ))
  simpa only [mul_zero,sum_const_zero,add_zero] using H.add J
theorem normalized_point_limit{N:ℕ}{q:ℝ}(Q:0<q)(Q1:q<1)(x:Fin N→ℝ)
    (A:∀e∈pairs N,rootAngle x e.1 e.2≠1):
    Tendsto (fun z:ℝ↦normalizedIntegrand q z x) (𝓝[<] 1) (𝓝 1):=by
  have L:= (Real.continuous_exp.continuousAt.tendsto.comp (log_weight_limit Q Q1 x))
  have H:=tendsto_finsetProd (pairs N) (fun e E↦root_ratio_limit (A e E))
  have J:=L.mul H
  simpa only [normalizedIntegrand,Real.exp_zero,prod_const_one,mul_one,Function.comp_apply] using J
theorem normalized_integral_limit{q:ℝ}(Q:0<q)(Q1:q<1)(N:ℕ):
    Tendsto (fun z:ℝ↦∫x:Fin N→ℝ,normalizedIntegrand q z x ∂angles N) (𝓝[<] 1) (𝓝 1):=by
  let r:ℝ:=(q+1)/2
  have R:q<r:=by unfold r;linarith
  have R1:r<1:=by unfold r;linarith
  have J:∀ᵐx:Fin N→ℝ ∂angles N,∀e∈pairs N,rootAngle x e.1 e.2≠1:=by
    have H:∀e:Fin N×Fin N,∀ᵐx:Fin N→ℝ ∂angles N,e∈pairs N→ rootAngle x e.1 e.2≠1:=by
      intro e
      by_cases E:e∈pairs N
      · exact (actual_root_noncollision _ _ (mem_filter.mp E).2.ne).mono (fun _ K _↦K)
      · exact Eventually.of_forall (fun _ H↦False.elim (E H))
    exact ae_all_iff.2 H
  have H:Tendsto (fun z:ℝ↦∫x:Fin N→ℝ,normalizedIntegrand q z x ∂angles N) (𝓝[<] 1) (𝓝 (∫_x:Fin N→ℝ,(1:ℝ) ∂angles N)):=by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall (fun z↦(normalized_meas q z).aestronglyMeasurable)
    · refine ⟨Real.exp (logUniform N q r)*(r⁻¹)^((pairs N).card),?_⟩
      filter_upwards [left_eventually R1,self_mem_nhdsWithin] with z Z Z1
      exact Eventually.of_forall (fun x↦normalized_bound Q R Z.1 Z1 x)
    · exact J.mono (normalized_point_limit Q Q1)
  simpa using H
theorem refinedU_residue{q:ℝ}(Q:0<q)(Q1:q<1)(N:ℕ):
    Tendsto (fun z:ℝ↦(1-z)^N*refinedU N q z) (𝓝[<] 1) (𝓝 ((N.factorial:ℝ)⁻¹)):=by
  have H:=(normalized_integral_limit Q Q1 N).const_mul ((N.factorial:ℝ)⁻¹)
  simp only [mul_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z Z
  exact (normalized_value q Z).symm
def abelianFactor(q z:ℝ):ℝ:=Real.exp (regularLog q z 1)/(1-z)
def refinedSU(N:ℕ)(q z:ℝ):ℝ:=refinedU N q z/abelianFactor q z
theorem abelian_actual{q z:ℝ}(Z:z<1):refinedU 1 q z=abelianFactor q z:=by
  have E:pairs 1=∅:=by decide
  unfold refinedU abelianFactor normalizedIntegrand logWeight
  simp [E,div_eq_mul_inv,mul_comm]
theorem su_normalized{N:ℕ}(N1:1≤N)(q:ℝ){z:ℝ}(Z:z<1):
    (1-z)^(N-1)*refinedSU N q z=((1-z)^N*refinedU N q z)/Real.exp (regularLog q z 1):=by
  unfold refinedSU abelianFactor
  have E:N=N-1+1:=by omega
  rw [show (1-z)^N=(1-z)^(N-1)*(1-z) by conv_lhs => rw [E]; rw [pow_succ]]
  field_simp
theorem refinedSU_residue{q:ℝ}(Q:0<q)(Q1:q<1){N:ℕ}(N1:1≤N):
    Tendsto (fun z:ℝ↦(1-z)^(N-1)*refinedSU N q z) (𝓝[<] 1) (𝓝 ((N.factorial:ℝ)⁻¹)):=by
  have A:=refinedU_residue Q Q1 N
  have B:=Real.continuous_exp.continuousAt.tendsto.comp (regular_at_pole Q Q1 (w:=1) norm_one)
  have H:=A.div B (by simp)
  have J:Tendsto (fun z:ℝ↦((1-z)^N*refinedU N q z)/Real.exp (regularLog q z 1)) (𝓝[<] 1)
    (𝓝 ((N.factorial:ℝ)⁻¹)):=by
      change Tendsto ((fun z:ℝ↦(1-z)^N*refinedU N q z)/(Real.exp ∘ fun z↦regularLog q z 1)) (𝓝[<] 1) (𝓝 ((N.factorial:ℝ)⁻¹))
      simpa only [Real.exp_zero,div_one] using H
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with z Z
  exact (su_normalized N1 q Z).symm
#print axioms normalized_integral_limit
#print axioms refinedU_residue
#print axioms refinedSU_residue
end AdS5CFT4.Localization.SchurFlavor
