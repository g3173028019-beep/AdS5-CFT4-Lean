import AdS5CFT4.Moduli.LLMFermionCell
import AdS4CFT3.D4FluxHalfBPSFermiSea
import AdS5CFT4.Moduli.D3Flux

/-! Ordered N distinct oscillator levels give an actual finite-area
black subset of the LLM plane. Only the *combinatorics* of increasing
levels/minimum sea are taken from the 4/3 library; the symplectic cell
volume, IIB D3 flux and 4d SYM Hamiltonian here are independent. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open AdS4CFT3.D4FluxHalfBPSFermiSea Real Set MeasureTheory Metric
open scoped Topology
def occupied {N:ℕ}(δ:ℝ)(u:Occupation N):Set ℂ:=⋃i,cell δ (u.1 i)
theorem occupied_meas {N:ℕ}(δ:ℝ)(u:Occupation N):MeasurableSet (occupied δ u):=
  MeasurableSet.iUnion (fun i↦annulus_meas _ _)
theorem occupied_integral {δ:ℝ}(hd:0<δ){N:ℕ}(u:Occupation N)(f:ℂ→ℝ)(hf:Continuous f):
    (∫z in occupied δ u,f z)=∑i,∫z in cell δ (u.1 i),f z:=by
  apply integral_iUnion_fintype (fun i↦annulus_meas _ _) (fun i j hij↦cell_disjoint hd (u.2.injective.ne hij))
  intro i;exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set (cell_bounded δ _)
theorem sea_real(N:ℕ):(staircase N:ℝ)*2+N=(N:ℝ)^2:=by
  change ((∑i:Fin N,i.val:ℕ):ℝ)*2+N=(N:ℝ)^2
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ↦i) N]
  have t:=Finset.sum_range_id_mul_two N
  cases N with
  | zero=>norm_num
  | succ n=>
    simp only [Nat.add_one_sub_one] at t
    have t':(((∑i∈Finset.range (n+1),i):ℕ):ℝ)*2=(n+1:ℕ)*((n:ℝ)):=by exact_mod_cast t
    push_cast at *;nlinarith only [t']
theorem occupied_area {δ:ℝ}(hd:0<δ){N:ℕ}(u:Occupation N):
    (∫_ in occupied δ u,(1:ℝ))=2*π*δ*N:=by
  rw [occupied_integral hd u _ continuous_const];simp [cell_mass hd,mul_comm]
theorem occupied_energy {δ:ℝ}(hd:0<δ){N:ℕ}(u:Occupation N):
    (∫z in occupied δ u,‖z‖^2/(2*δ))/(2*π*δ)-(N:ℝ)^2/2=
      (momentum u:ℝ)-(staircase N:ℝ):=by
  have c:Continuous (fun z:ℂ↦‖z‖^2/(2*δ)):=by fun_prop
  rw [occupied_integral hd u _ c]
  simp_rw [cell_moment hd,←Finset.mul_sum,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,momentum,Nat.cast_sum]
  field_simp;nlinarith only [sea_real N]
theorem tableau_geometry {δ:ℝ}(hd:0<δ){N:ℕ}(m:GNO N):
    (∫_ in occupied δ (fill m),(1:ℝ))/(2*π*δ)=N ∧
    (∫z in occupied δ (fill m),‖z‖^2/(2*δ))/(2*π*δ)-(N:ℝ)^2/2=boxes m:=by
  constructor
  · rw [occupied_area hd];field_simp
  · rw [occupied_energy hd,sum_occupied,Nat.cast_add];ring
theorem ground_disk {δ:ℝ}(hd:0<δ)(N:ℕ):
    occupied δ (ground N)=ball (0:ℂ) (edge δ N):=by
  have tiling(x:ℝ)(hx:0≤x)(k:ℕ):
      (∃i:ℕ,i<k ∧ edge δ i≤x ∧ x<edge δ (i+1)) ↔ x<edge δ k:=by
    induction k with
    | zero=>simp [edge,not_lt.mpr hx]
    | succ k ih=>
      constructor
      · rintro ⟨i,ik,_,hi⟩;exact hi.trans_le (edge_le hd (Nat.succ_le_of_lt ik))
      · intro z;by_cases c:x<edge δ k
        · obtain ⟨i,hi,l,r⟩:=ih.mpr c;exact ⟨i,Nat.lt_succ_of_lt hi,l,r⟩
        · exact ⟨k,Nat.lt_succ_self _,le_of_not_gt c,z⟩
  ext z;simp only [occupied,mem_iUnion,Metric.mem_ball,dist_zero_right]
  rw [←tiling ‖z‖ (norm_nonneg z) N]
  constructor
  · rintro ⟨i,hi⟩;exact ⟨i,i.isLt,hi⟩
  · rintro ⟨i,h,l,r⟩;exact ⟨⟨i,h⟩,l,r⟩

/-- The scale of the vacuum disk is fixed by the D3 five-form integral,
not by identifying a Hermitian S⁴ localization ensemble with the LLM plane. -/
theorem quantized_edge{gs α r:ℝ}(hg:0<gs)(ha:0<α)(hr:0<r)(h:ℝ)(N:ℕ)(L:ℝ)(hL:0≤L)
    (flux:magneticFiveFlux gs h (L^4) r=(2*π)^4*α^2*N):
    edge (2*π*gs*α^2) N=L^2:=by
  have e:=(quantized_flux_iff_charge hg hr h (L^4) N).mp flux
  have rad:2*(2*π*gs*α^2)*N=(L^2)^2:=by linear_combination (norm:=ring_nf) -e
  rw [edge,rad,sqrt_sq (sq_nonneg L)]
#print axioms occupied_energy
#print axioms tableau_geometry
#print axioms ground_disk
#print axioms quantized_edge
end AdS5CFT4.Moduli.LLM
