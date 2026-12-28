import AdS5CFT4.Localization.SchurGasHotMidpoint
import AdS5CFT4.Localization.SchurGasDetailedBalance
import AdS5CFT4.Localization.SchurGasInfinite
/-! # Fixed-rank high temperature, actual Pauli exclusion estimate
The original injective integer assignments are split at the first
particle. The remaining one-body measure loses exactly the finite
set already occupied. It loses at most n/2 since λ_p≤1/2.
This supplies a direct canonical squeeze, not a grand-canonical
or unconstrained Boltzmann replacement. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
theorem half_bound{r:ℝ}(R:0<r)(p:ℤ):lambda r p≤1/2:=by
  unfold lambda
  rw [div_le_div_iff₀ (by positivity) (by norm_num : 0<(2:ℝ))]
  rw [Nat.mul_comm 2 (level p),pow_mul]
  nlinarith [sq_nonneg (r^(level p)-1)]
def usedModes{n:ℕ}(a:Fin n→ℤ):Finset ℤ:=univ.image a
theorem used_iff{n:ℕ}(a:Fin n→ℤ)(p:ℤ):p∈usedModes a↔p∈Set.range a:=by
  simp [usedModes,Set.mem_range]
def vacantWeight{n:ℕ}(r:ℝ)(a:Fin n→ℤ)(p:ℤ):ℝ:=
    if p∈usedModes a then 0 else lambda r p
def occupiedWeight{n:ℕ}(r:ℝ)(a:Fin n→ℤ)(p:ℤ):ℝ:=
    if p∈usedModes a then lambda r p else 0
theorem vacant_sum{n:ℕ}{r:ℝ}(R:0<r)(R1:r<1)(a:Fin n→ℤ):
    Summable (vacantWeight r a):=by
  apply Summable.of_nonneg_of_le _ _ (weight_summable R R1)
  · intro p;unfold vacantWeight;split_ifs <;>simp [(positive R p).le]
  · intro p;unfold vacantWeight;split_ifs <;>simp [(positive R p).le]
theorem occupied_sum{n:ℕ}{r:ℝ}(R:0<r)(R1:r<1)(a:Fin n→ℤ):
    Summable (occupiedWeight r a):=by
  apply Summable.of_nonneg_of_le _ _ (weight_summable R R1)
  · intro p;unfold occupiedWeight;split_ifs <;>simp [(positive R p).le]
  · intro p;unfold occupiedWeight;split_ifs <;>simp [(positive R p).le]
theorem occupied_read{n:ℕ}(r:ℝ)(a:Fin n→ℤ):
    (∑'p,occupiedWeight r a p)=∑p∈usedModes a,lambda r p:=by
  rw [tsum_eq_sum (s:=usedModes a) (fun p H↦by simp [occupiedWeight,H])]
  apply sum_congr rfl;intro p H;simp [occupiedWeight,H]
theorem vacant_read{n:ℕ}{r:ℝ}(R:0<r)(R1:r<1)(a:Fin n→ℤ):
    (∑'p,vacantWeight r a p)=total r-∑p∈usedModes a,lambda r p:=by
  have E:∀p:ℤ,vacantWeight r a p+occupiedWeight r a p=lambda r p:=by
    intro p;by_cases H:p∈usedModes a <;>simp [vacantWeight,occupiedWeight,H]
  have H:total r=(∑'p,vacantWeight r a p)+(∑'p,occupiedWeight r a p):=by
    rw [←Summable.tsum_add (vacant_sum R R1 a) (occupied_sum R R1 a)]
    simp_rw [E];rfl
  rw [occupied_read] at H
  linarith
theorem used_bound{n:ℕ}{r:ℝ}(R:0<r)(a:Fin n→ℤ):
    0≤∑p∈usedModes a,lambda r p ∧ (∑p∈usedModes a,lambda r p)≤(n:ℝ)/2:=by
  constructor
  · exact sum_nonneg (fun p _↦(positive R p).le)
  · calc _≤∑p∈usedModes a,(1/2:ℝ):=sum_le_sum (fun p _↦half_bound R p)
         _=(usedModes a).card/2:=by simp [nsmul_eq_mul,div_eq_mul_inv]
         _≤(n:ℝ)/2:=by
           apply div_le_div_of_nonneg_right _ (by norm_num)
           exact_mod_cast (show (usedModes a).card≤n by
             unfold usedModes;exact (card_image_le).trans_eq (Fintype.card_fin n))
theorem cons_read{n:ℕ}(r:ℝ)(a:Fin n→ℤ)(p:ℤ):
    occupation r (Fin.cons p a)=occupation r a*vacantWeight r a p:=by
  classical
  have E:Function.Injective (Fin.cons p a)↔p∉usedModes a ∧ Function.Injective a:=by
    rw [Fin.cons_injective_iff,used_iff]
  unfold occupation vacantWeight
  by_cases H:p∈usedModes a
  · have J:¬Function.Injective (Fin.cons p a):=fun K↦(E.mp K).1 H
    simp [H,J]
  · by_cases A:Function.Injective a
    · rw [if_neg H,if_pos A,if_pos (E.mpr ⟨H,A⟩)]
      unfold productWeight
      rw [Fin.prod_univ_succ]
      simp;ring
    · have J:¬Function.Injective (Fin.cons p a):=fun K↦A (E.mp K).2
      simp [A,J,H]
def splitAssign(n:ℕ):((Fin n→ℤ)×ℤ)≃(Fin (n+1)→ℤ):=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _:Fin (n+1)↦ℤ))
theorem split_apply(n:ℕ)(a:Fin n→ℤ)(p:ℤ):splitAssign n (a,p)=Fin.cons p a:=rfl
theorem pauli_recursion(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    rawPartition (n+1) r=∑'a:Fin n→ℤ,occupation r a*(total r-∑p∈usedModes a,lambda r p):=by
  let F:((Fin n→ℤ)×ℤ)→ℝ:=fun p↦occupation r (splitAssign n p)
  have S:Summable F:=(occupation_summable (n+1) R R1).comp_injective (splitAssign n).injective
  unfold rawPartition
  rw [←(splitAssign n).tsum_eq (occupation r)]
  change (∑'p,F p)=_
  rw [S.tsum_prod]
  have E(a:Fin n→ℤ):(∑'p:ℤ,F (a,p))=occupation r a*(total r-∑p∈usedModes a,lambda r p):=by
    simp_rw [F,split_apply,cons_read]
    rw [tsum_mul_left,vacant_read R R1]
  simp_rw [E]
theorem pauli_bounds(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    (total r-(n:ℝ)/2)*rawPartition n r≤rawPartition (n+1) r ∧
      rawPartition (n+1) r≤total r*rawPartition n r:=by
  have S:=occupation_summable n R R1
  let F:((Fin n→ℤ)×ℤ)→ℝ:=fun p↦occupation r (splitAssign n p)
  have U:Summable F:=(occupation_summable (n+1) R R1).comp_injective (splitAssign n).injective
  have J:Summable (fun a:Fin n→ℤ↦occupation r a*(total r-∑p∈usedModes a,lambda r p)):=by
    have E(a:Fin n→ℤ):(∑'p:ℤ,F (a,p))=occupation r a*(total r-∑p∈usedModes a,lambda r p):=by
      simp_rw [F,split_apply,cons_read]
      rw [tsum_mul_left,vacant_read R R1]
    simpa only [E] using U.prod
  rw [pauli_recursion n R R1]
  unfold rawPartition
  rw [←tsum_mul_left,←tsum_mul_left]
  constructor
  · apply (S.mul_left _).tsum_le_tsum _ J
    intro a
    rw [mul_comm (total r-(n:ℝ)/2)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (used_bound R a).2 _) (occupation_nonneg R a)
  · apply J.tsum_le_tsum _ (S.mul_left _)
    intro a
    rw [mul_comm (total r)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (used_bound R a).1) (occupation_nonneg R a)
theorem hot_raw_partition(n:ℕ):
    Tendsto (fun b:ℝ↦b^n*rawPartition n (exp (-b))) (𝓝[>] 0) (𝓝 ((π/4)^n)):=by
  induction n with
  | zero=>
    have E(b:ℝ):rawPartition 0 (exp (-b))=1:=by
      have H:∀a:Fin 0→ℤ,Function.Injective a:=fun a↦fun i↦Fin.elim0 i
      unfold rawPartition occupation productWeight
      simp [H]
    simpa [E] using (tendsto_const_nhds : Tendsto (fun _:ℝ↦(1:ℝ)) _ (𝓝 1))
  | succ n ih=>
    have b0:Tendsto (fun b:ℝ↦b) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    have A:=actual_hot_trace
    have L:Tendsto (fun b:ℝ↦(b*total (exp (-b))-b*((n:ℝ)/2))*(b^n*rawPartition n (exp (-b)))) (𝓝[>] 0) (𝓝 ((π/4)^(n+1))):=by
      have E:π/4*(π/4)^n=(π/4)^(n+1):=by rw [pow_succ];ring
      rw [←E]
      simpa using (A.sub (b0.mul_const ((n:ℝ)/2))).mul ih
    have U:Tendsto (fun b:ℝ↦(b*total (exp (-b)))*(b^n*rawPartition n (exp (-b)))) (𝓝[>] 0) (𝓝 ((π/4)^(n+1))):=by
      simpa [pow_succ,mul_comm] using A.mul ih
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L U
    · filter_upwards [self_mem_nhdsWithin] with b B
      have B':0<b:=B
      have H:=mul_le_mul_of_nonneg_left (pauli_bounds n (hot_r_pos b) (hot_r_lt B')).1 (pow_nonneg B'.le (n+1))
      convert H using 1 <;> rw [pow_succ] <;> ring
    · filter_upwards [self_mem_nhdsWithin] with b B
      have B':0<b:=B
      have H:=mul_le_mul_of_nonneg_left (pauli_bounds n (hot_r_pos b) (hot_r_lt B')).2 (pow_nonneg B'.le (n+1))
      convert H using 1 <;> rw [pow_succ] <;> ring
theorem hot_canonical(n:ℕ):
    Tendsto (fun b:ℝ↦b^n*spectralCanonical n (exp (-b))) (𝓝[>] 0) (𝓝 ((π/4)^n/n.factorial)):=by
  have H:=(hot_raw_partition n).div_const (n.factorial:ℝ)
  simpa only [spectralCanonical,rawPartition,mul_div_assoc] using H
/-- The actual originally integrated finite-rank determinant has
the same leading coefficient, via the earlier true Fourier Slater theorem. -/
theorem hot_measured(n:ℕ):
    Tendsto (fun b:ℝ↦(b:ℂ)^n*canonical n (exp (-b))) (𝓝[>] 0) (𝓝 (((π/4)^n/n.factorial:ℝ):ℂ)):=by
  have H:=Complex.continuous_ofReal.continuousAt.tendsto.comp (hot_canonical n)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with b B
  rw [actual_canonical n (hot_r_pos b) (hot_r_lt (show 0<b from B))]
  simp
#print axioms pauli_recursion
#print axioms pauli_bounds
#print axioms hot_canonical
#print axioms hot_measured
end AdS5CFT4.Localization.SchurGas
