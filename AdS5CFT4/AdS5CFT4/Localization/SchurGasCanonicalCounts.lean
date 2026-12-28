import AdS5CFT4.Localization.SchurGasDetailedBalance
import AdS5CFT4.Localization.SchurGasDecoratedInfinite
/-! # Canonical occupation and edge counting: true Fubini
An injective assignment contains exactly N occupied modes, and
its fundamental pair numerator is exactly the number of occupied
modes with empty successor. These finite counts justify the
absolute two-index sums before taking the physical expectation.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
theorem occupied_iff_mem{n:ℕ}(a:Fin n→ℤ)(p:ℤ):
    occupied a p↔p∈univ.image a:=by simp [occupied]
theorem self_occupied{n:ℕ}(a:Fin n→ℤ)(i:Fin n):occupied a (a i):=⟨i,rfl⟩
theorem available_iff_empty{n:ℕ}(a:Fin n→ℤ)(i:Fin n):
    available a i↔¬occupied a (a i+1):=by
  constructor
  · intro H K
    obtain ⟨j,J⟩:=K
    by_cases E:j=i
    · subst j;omega
    · exact H j E J.symm
  · intro H j J E
    exact H ⟨j,E.symm⟩
theorem occEvent_per_assignment{n:ℕ}(r:ℝ)(a:Fin n→ℤ):Summable (occEvent r a):=by
  apply summable_of_ne_finset_zero (s:=univ.image a)
  intro p P
  have H:¬occupied a p:=fun O↦P ((occupied_iff_mem a p).mp O)
  simp [occEvent,H]
theorem edgeEvent_per_assignment{n:ℕ}(r:ℝ)(a:Fin n→ℤ)(k:ℤ):Summable (fun p↦edgeEvent r a p k):=by
  apply summable_of_ne_finset_zero (s:=univ.image a)
  intro p P
  have H:¬occupied a p:=fun O↦P ((occupied_iff_mem a p).mp O)
  simp [edgeEvent,H]
theorem adjacent_per_assignment{n:ℕ}(r:ℝ)(a:Fin n→ℤ):Summable (fun p↦edgeEvent r a p (p+1)):=by
  apply summable_of_ne_finset_zero (s:=univ.image a)
  intro p P
  have H:¬occupied a p:=fun O↦P ((occupied_iff_mem a p).mp O)
  simp [edgeEvent,H]
theorem occEvent_total{n:ℕ}(r:ℝ)(a:Fin n→ℤ):
    (∑'p:ℤ,occEvent r a p)=n*occupation r a:=by
  classical
  rw [tsum_eq_sum (s:=univ.image a) (fun p P↦by simp [occEvent,occupied_iff_mem,P])]
  have E:∀p∈univ.image a,occEvent r a p=occupation r a:=by
    intro p P;simp [occEvent,(occupied_iff_mem a p).mpr P]
  rw [sum_congr rfl E,sum_const,nsmul_eq_mul]
  by_cases A:Function.Injective a
  · simp [card_image_of_injective _ A]
  · simp [occupation,A]
theorem edgeEvent_total{n:ℕ}(r:ℝ)(a:Fin n→ℤ):
    (∑'p:ℤ,edgeEvent r a p (p+1))=decoratedOccupation r a:=by
  classical
  by_cases A:Function.Injective a
  · rw [tsum_eq_sum (s:=univ.image a) (fun p P↦by simp [edgeEvent,occupied_iff_mem,P])]
    rw [sum_image A.injOn]
    have E:∀i:Fin n,edgeEvent r a (a i) (a i+1)=if available a i then occupation r a else 0:=by
      intro i;simp [edgeEvent,self_occupied,available_iff_empty]
    simp_rw [E]
    rw [←sum_filter,sum_const,nsmul_eq_mul,decoratedOccupation,exits]
    ring
  · simp [edgeEvent,occupation,A,decoratedOccupation]
theorem occEvent_pair_sum(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Summable (fun x:(Fin n→ℤ)×ℤ↦occEvent r x.1 x.2):=by
  apply (summable_prod_of_nonneg (fun x↦(occEvent_bound R x.1 x.2).1)).mpr
  refine ⟨occEvent_per_assignment r,?_⟩
  simp_rw [occEvent_total]
  exact (occupation_summable n R R1).mul_left _
theorem edgeEvent_pair_sum(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Summable (fun x:(Fin n→ℤ)×ℤ↦edgeEvent r x.1 x.2 (x.2+1)):=by
  apply (summable_prod_of_nonneg (fun x↦(edgeEvent_bound R x.1 x.2 _).1)).mpr
  refine ⟨adjacent_per_assignment r,?_⟩
  simp_rw [edgeEvent_total]
  exact decorated_occ_sum n R R1
theorem occProb_sum(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):Summable (occProb n r):=by
  have A:Summable (fun x:ℤ×(Fin n→ℤ)↦occEvent r x.2 x.1):=
    (Equiv.prodComm ℤ (Fin n→ℤ)).summable_iff.mpr (occEvent_pair_sum n R R1)
  have B:=((summable_prod_of_nonneg (fun x:ℤ×(Fin n→ℤ)↦(occEvent_bound R x.2 x.1).1)).mp A).2
  unfold occProb
  simpa only [div_eq_mul_inv] using B.mul_right (rawPartition n r)⁻¹
theorem edgeProb_adjacent_sum(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Summable (fun p:ℤ↦edgeProb n r p (p+1)):=by
  have A:Summable (fun x:ℤ×(Fin n→ℤ)↦edgeEvent r x.2 x.1 (x.1+1)):=
    (Equiv.prodComm ℤ (Fin n→ℤ)).summable_iff.mpr (edgeEvent_pair_sum n R R1)
  have B:=((summable_prod_of_nonneg (fun x:ℤ×(Fin n→ℤ)↦(edgeEvent_bound R x.2 x.1 _).1)).mp A).2
  unfold edgeProb
  simpa only [div_eq_mul_inv] using B.mul_right (rawPartition n r)⁻¹
theorem occProb_total(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    (∑'p:ℤ,occProb n r p)=n:=by
  have A:=occEvent_pair_sum n R R1
  have E:(∑'p:ℤ,∑'a:Fin n→ℤ,occEvent r a p)=(∑'a:Fin n→ℤ,∑'p:ℤ,occEvent r a p):=
    A.tsum_comm
  unfold occProb
  simp_rw [div_eq_mul_inv,tsum_mul_right,E,occEvent_total,tsum_mul_left]
  change (n:ℝ)*rawPartition n r*(rawPartition n r)⁻¹=(n:ℝ)
  field_simp [(raw_pos n R R1).ne']
theorem mean_adjacent(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    (∑'p:ℤ,edgeProb n r p (p+1))=meanExits n r:=by
  have A:=edgeEvent_pair_sum n R R1
  have E:(∑'p:ℤ,∑'a:Fin n→ℤ,edgeEvent r a p (p+1))=(∑'a:Fin n→ℤ,∑'p:ℤ,edgeEvent r a p (p+1)):=
    A.tsum_comm
  unfold edgeProb meanExits rawPartition
  simp_rw [div_eq_mul_inv,tsum_mul_right,E,edgeEvent_total]
#print axioms occProb_total
#print axioms mean_adjacent
end AdS5CFT4.Localization.SchurGas
