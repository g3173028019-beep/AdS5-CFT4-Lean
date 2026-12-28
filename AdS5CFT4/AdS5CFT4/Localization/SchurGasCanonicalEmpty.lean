import AdS5CFT4.Localization.SchurGasCanonicalCounts
/-! # Fixed-mode occupancy tends to one in the true canonical gas
For a finite low-mode set s and N>|s| every injective N-occupation
contains some mode outside s. On the event a specified p is empty,
sum over such occupied modes and use the actual exchange detailed
balance. Therefore empty probability ≤ Σ_{k∉s} λ_k/λ_p,
uniformly for N>|s|. Absolute Fourier summability proves the
canonical rank→∞ limit without grand-canonical approximation.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def emptyEvent{n:ℕ}(r:ℝ)(a:Fin n→ℤ)(p:ℤ):ℝ:=if occupied a p then 0 else occupation r a
def emptyProb(n:ℕ)(r:ℝ)(p:ℤ):ℝ:=(∑'a:Fin n→ℤ,emptyEvent r a p)/rawPartition n r
theorem emptyEvent_bound{n:ℕ}{r:ℝ}(R:0<r)(a:Fin n→ℤ)(p:ℤ):
    0 ≤ emptyEvent r a p ∧ emptyEvent r a p≤ occupation r a:=by
  unfold emptyEvent;split_ifs <;>simp [occupation_nonneg R]
theorem emptyEvent_sum(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(p:ℤ):
    Summable (fun a:Fin n→ℤ↦emptyEvent r a p):=
  Summable.of_nonneg_of_le (fun a↦(emptyEvent_bound R a p).1) (fun a↦(emptyEvent_bound R a p).2) (occupation_summable n R R1)
theorem empty_nonneg(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(p:ℤ):0≤ emptyProb n r p:=
  div_nonneg (tsum_nonneg (fun a↦(emptyEvent_bound R a p).1)) (raw_pos n R R1).le
theorem empty_complement(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(p:ℤ):
    emptyProb n r p+occProb n r p=1:=by
  unfold emptyProb occProb
  rw [←add_div,←Summable.tsum_add (emptyEvent_sum n R R1 p) (occEvent_sum n R R1 p)]
  have E:∀a:Fin n→ℤ,emptyEvent r a p+occEvent r a p=occupation r a:=by
    intro a;by_cases H:occupied a p <;>simp [H,emptyEvent,occEvent]
  simp_rw [E]
  change rawPartition n r/rawPartition n r=1
  exact div_self (raw_pos n R R1).ne'
theorem edge_nonneg(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(p k:ℤ):0≤ edgeProb n r p k:=
  div_nonneg (tsum_nonneg (fun a↦(edgeEvent_bound R a p k).1)) (raw_pos n R R1).le
theorem edge_le_one(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(p k:ℤ):edgeProb n r p k≤ 1:=by
  apply (div_le_iff₀ (raw_pos n R R1)).mpr
  rw [one_mul]
  change (∑'a:Fin n→ℤ,edgeEvent r a p k)≤∑'a:Fin n→ℤ,occupation r a
  exact (edgeEvent_sum n R R1 p k).tsum_le_tsum (fun a↦(edgeEvent_bound R a p k).2) (occupation_summable n R R1)
theorem edge_le_empty(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(p k:ℤ):edgeProb n r p k≤ emptyProb n r k:=by
  apply div_le_div_of_nonneg_right _ (raw_pos n R R1).le
  apply (edgeEvent_sum n R R1 p k).tsum_le_tsum _ (emptyEvent_sum n R R1 k)
  intro a
  by_cases K:occupied a k <;>by_cases P:occupied a p <;>simp [edgeEvent,emptyEvent,K,P,occupation_nonneg R]
theorem edge_bound_ratio(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(p k:ℤ):
    edgeProb n r k p≤ lambda r k/lambda r p:=by
  have Z:=detailed_balance n R R1 p k
  apply (le_div_iff₀ (positive R p)).mpr
  rw [mul_comm,Z]
  exact mul_le_of_le_one_right (positive R k).le (edge_le_one n R R1 p k)

def tailEvent{n:ℕ}(r:ℝ)(s:Finset ℤ)(a:Fin n→ℤ)(k p:ℤ):ℝ:=
  if k∈s then 0 else edgeEvent r a k p
def tailWeight(r:ℝ)(s:Finset ℤ)(k:ℤ):ℝ:=if k∈s then 0 else lambda r k
theorem tailEvent_bound{n:ℕ}{r:ℝ}(R:0<r)(s:Finset ℤ)(a:Fin n→ℤ)(k p:ℤ):
    0 ≤ tailEvent r s a k p ∧ tailEvent r s a k p≤ occEvent r a k:=by
  by_cases K:k∈s <;> by_cases P:occupied a p <;> by_cases J:occupied a k <;>
    simp [tailEvent,edgeEvent,occEvent,K,P,J,occupation_nonneg R]
theorem tailEvent_per_assignment{n:ℕ}{r:ℝ}(R:0<r)(s:Finset ℤ)(a:Fin n→ℤ)(p:ℤ):
    Summable (fun k↦tailEvent r s a k p):=
  Summable.of_nonneg_of_le (fun k↦(tailEvent_bound R s a k p).1) (fun k↦(tailEvent_bound R s a k p).2) (occEvent_per_assignment r a)
theorem outside_occupied{n:ℕ}(a:Fin n→ℤ)(s:Finset ℤ)(N:s.card<n)(A:Function.Injective a):
    ∃k:ℤ,k∉s ∧ occupied a k:=by
  by_contra H
  have B:∀i:Fin n,a i∈s:=by
    intro i
    by_contra J
    exact H ⟨a i,J,self_occupied a i⟩
  let f:Fin n→s:=fun i↦⟨a i,B i⟩
  have F:Function.Injective f:=fun i j E↦A (congrArg Subtype.val E)
  have E:=Fintype.card_le_of_injective f F
  simp at E;omega
theorem pointwise_tail{n:ℕ}{r:ℝ}(R:0<r)(s:Finset ℤ)(N:s.card<n)(a:Fin n→ℤ)(p:ℤ):
    emptyEvent r a p≤∑'k:ℤ,tailEvent r s a k p:=by
  classical
  by_cases P:occupied a p
  · simp [emptyEvent,P,tsum_nonneg (fun k↦(tailEvent_bound R s a k p).1)]
  · by_cases A:Function.Injective a
    · obtain ⟨k,K,H⟩:=outside_occupied a s N A
      have E:= (tailEvent_per_assignment R s a p).sum_le_tsum {k} (fun b _↦(tailEvent_bound R s a b p).1)
      simpa [tailEvent,emptyEvent,edgeEvent,K,H,P] using E
    · simp [emptyEvent,P,occupation,A,tsum_nonneg (fun k↦(tailEvent_bound R s a k p).1)]
theorem tailEvent_pair_sum(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(s:Finset ℤ)(p:ℤ):
    Summable (fun z:(Fin n→ℤ)×ℤ↦tailEvent r s z.1 z.2 p):=
  Summable.of_nonneg_of_le (fun z↦(tailEvent_bound R s z.1 z.2 p).1) (fun z↦(tailEvent_bound R s z.1 z.2 p).2) (occEvent_pair_sum n R R1)
theorem tailWeight_sum{r:ℝ}(R:0<r)(R1:r<1)(s:Finset ℤ):Summable (tailWeight r s):=by
  refine Summable.of_nonneg_of_le ?_ ?_ (weight_summable R R1)
  · intro k;unfold tailWeight;split_ifs <;>simp [(positive R k).le]
  · intro k;unfold tailWeight;split_ifs <;>simp [(positive R k).le]

theorem empty_tail_bound(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(s:Finset ℤ)(N:s.card<n)(p:ℤ):
    emptyProb n r p≤(∑'k:ℤ,tailWeight r s k)/lambda r p:=by
  have A:=tailEvent_pair_sum n R R1 s p
  have H:=((summable_prod_of_nonneg (fun z:(Fin n→ℤ)×ℤ↦(tailEvent_bound R s z.1 z.2 p).1)).mp A).2
  have E: (∑'a:Fin n→ℤ,∑'k:ℤ,tailEvent r s a k p)=∑'k:ℤ,∑'a:Fin n→ℤ,tailEvent r s a k p:=
    A.tsum_comm.symm
  have F:∀k:ℤ,(∑'a:Fin n→ℤ,tailEvent r s a k p)=if k∈s then 0 else ∑'a:Fin n→ℤ,edgeEvent r a k p:=by
    intro k;by_cases K:k∈s <;>simp [tailEvent,K]
  have G:= (emptyEvent_sum n R R1 p).tsum_le_tsum (pointwise_tail R s N · p) H
  rw [E] at G
  simp_rw [F] at G
  have J:Summable (fun k:ℤ↦if k∈s then 0 else ∑'a:Fin n→ℤ,edgeEvent r a k p):=by
    have B:Summable (fun z:ℤ×(Fin n→ℤ)↦tailEvent r s z.2 z.1 p):=(Equiv.prodComm ℤ (Fin n→ℤ)).summable_iff.mpr A
    have T:=((summable_prod_of_nonneg (fun z:ℤ×(Fin n→ℤ)↦(tailEvent_bound R s z.2 z.1 p).1)).mp B).2
    simpa only [F] using T
  have K:Summable (fun k:ℤ↦(if k∈s then 0 else edgeProb n r k p)):=
    (J.mul_right (rawPartition n r)⁻¹).congr (fun k↦by
      by_cases B:k∈s <;>simp [B,edgeProb,div_eq_mul_inv])
  have B:∀k:ℤ,(if k∈s then 0 else edgeProb n r k p)≤ tailWeight r s k/lambda r p:=by
    intro k;by_cases Y:k∈s <;>simp [Y,tailWeight,edge_bound_ratio n R R1 p k]
  unfold emptyProb
  calc _≤(∑'k:ℤ,if k∈s then 0 else ∑'a:Fin n→ℤ,edgeEvent r a k p)/rawPartition n r:=div_le_div_of_nonneg_right G (raw_pos n R R1).le
       _=(∑'k:ℤ,if k∈s then 0 else edgeProb n r k p):=by
          rw [div_eq_mul_inv,←tsum_mul_right]
          apply tsum_congr;intro k;by_cases Y:k∈s <;>simp [Y,edgeProb,div_eq_mul_inv]
       _≤(∑'k:ℤ,tailWeight r s k/lambda r p):=K.tsum_le_tsum B ((tailWeight_sum R R1 s).div_const _)
       _=_:=by simp_rw [div_eq_mul_inv,tsum_mul_right]

theorem tailWeight_total{r:ℝ}(R:0<r)(R1:r<1)(s:Finset ℤ):
    (∑'k:ℤ,tailWeight r s k)=total r-∑k∈s,lambda r k:=by
  let f:ℤ→ℝ:=fun k↦if k∈s then lambda r k else 0
  have A:Summable f:=summable_of_ne_finset_zero (s:=s) (fun k H↦by simp [f,H])
  have E:∀k,tailWeight r s k+f k=lambda r k:=by intro k;by_cases H:k∈s <;>simp [f,tailWeight,H]
  have J:= (tailWeight_sum R R1 s).tsum_add A
  simp_rw [E] at J
  change total r=(∑'k:ℤ,tailWeight r s k)+(∑'k:ℤ,f k) at J
  have B:(∑'k:ℤ,f k)=∑k∈s,lambda r k:=by
    rw [tsum_eq_sum (s:=s) (fun k H↦by simp [f,H])]
    apply sum_congr rfl;intro k H;simp [f,H]
  rw [B] at J
  linarith

theorem fixed_mode_filled{r:ℝ}(R:0<r)(R1:r<1)(p:ℤ):
    Tendsto (fun n:ℕ↦emptyProb n r p) atTop (𝓝 0):=by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b B;exact Eventually.of_forall (fun n↦B.trans_le (empty_nonneg n R R1 p))
  · intro b B
    have H:Tendsto (fun s:Finset ℤ↦total r-∑k∈s,lambda r k) atTop (𝓝 0):=by
      have T:Tendsto (fun s:Finset ℤ↦∑k∈s,lambda r k) atTop (𝓝 (total r)):=(weight_summable R R1).hasSum
      simpa only [sub_self] using T.const_sub (total r)
    have E:∀ᶠs:Finset ℤ in atTop,total r-∑k∈s,lambda r k<b*lambda r p:=
      H.eventually (Iio_mem_nhds (mul_pos B (positive R p)))
    obtain ⟨s,S⟩:=E.exists
    filter_upwards [eventually_gt_atTop s.card] with n N
    apply (empty_tail_bound n R R1 s N p).trans_lt
    rw [div_lt_iff₀ (positive R p),tailWeight_total R R1 s]
    exact S
theorem fixed_occ_one{r:ℝ}(R:0<r)(R1:r<1)(p:ℤ):
    Tendsto (fun n:ℕ↦occProb n r p) atTop (𝓝 1):=by
  have H:= (fixed_mode_filled R R1 p).const_sub 1
  simp only [sub_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun n↦by linarith [empty_complement n R R1 p])
theorem fixed_edge_zero{r:ℝ}(R:0<r)(R1:r<1)(p k:ℤ):
    Tendsto (fun n:ℕ↦edgeProb n r p k) atTop (𝓝 0):=by
  apply squeeze_zero' (Eventually.of_forall (fun n↦edge_nonneg n R R1 p k))
    (Eventually.of_forall (fun n↦edge_le_empty n R R1 p k)) (fixed_mode_filled R R1 k)
#print axioms empty_tail_bound
#print axioms fixed_mode_filled
#print axioms fixed_edge_zero
end AdS5CFT4.Localization.SchurGas
