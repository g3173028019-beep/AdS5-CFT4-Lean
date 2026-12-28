import AdS5CFT4.Localization.BubbleRankTwoMeasure
/-! # Exact exterior subtraction for the symmetric character
The distinct ordered pair labels have an actual two-to-one map to
the unordered exterior weights. Therefore the normalized tensor square
cannot already be the symmetric character; subtracting the independently
localized minuscule exterior sector leaves one copy of every unordered
weight, including the diagonal doubled weights. This is a mathematical
operator combination; identifying an isolated singular irreducible
magnetic insertion with it is not derived here. -/
noncomputable section
open Finset MeasureTheory Real UpperHalfPlane
open scoped BigOperators UpperHalfPlane MatrixGroups
namespace AdS5CFT4.Localization.BubbleRankTwo
open ExteriorWilson MinusculeMagnet

def pairSet{N:ℕ}(z:Fin N×Fin N):Finset (Fin N):={z.1,z.2}

theorem electric_pair_set{N:ℕ}(a b:Fin N)(D:a≠b)(t:ℝ):
    pairElectric a b t=centeredSourceIntegral ({a,b}:Finset (Fin N)) t:=by
  unfold pairElectric centeredSourceIntegral
  apply integral_congr_ae
  filter_upwards with x
  rw [sum_insert (by simp [D]),sum_singleton,mul_add,Real.exp_add,mul_assoc]

theorem pair_maps(N:ℕ):
    ((univ:Finset (Fin N)).offDiag:Set (Fin N×Fin N)).MapsTo pairSet ((univ:Finset (Fin N)).powersetCard 2:Set (Finset (Fin N))):=by
  intro z Z
  have D:z.1≠z.2:=(mem_offDiag.mp Z).2.2
  apply mem_powersetCard.mpr
  exact ⟨subset_univ _,by simp [pairSet,D]⟩

theorem pair_set_fiber{N:ℕ}(a b:Fin N)(D:a≠b):
    ((univ:Finset (Fin N)).offDiag).filter (fun z↦pairSet z={a,b})={(a,b),(b,a)}:=by
  ext z
  constructor
  · intro Z
    have E:(pairSet z)={a,b}:=(mem_filter.mp Z).2
    have K:z.1≠z.2:=(mem_offDiag.mp (mem_filter.mp Z).1).2.2
    have A:z.1∈({a,b}:Finset (Fin N)):=by rw [←E];simp [pairSet]
    have B:z.2∈({a,b}:Finset (Fin N)):=by rw [←E];simp [pairSet]
    rw [mem_insert,mem_singleton] at A B
    rcases A with A|A <;>rcases B with B|B
    · exact (K (A.trans B.symm)).elim
    · simp [Prod.ext_iff,A,B]
    · simp [Prod.ext_iff,A,B]
    · exact (K (A.trans B.symm)).elim
  · intro Z
    rw [mem_insert,mem_singleton] at Z
    rcases Z with rfl|rfl
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,D⟩,rfl⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,D.symm⟩,by simp [pairSet,pair_comm]⟩

theorem exterior_offdiag(N:ℕ)(t:ℝ):
    (∑z∈(univ:Finset (Fin N)).offDiag,pairElectric z.1 z.2 t)=
      2*∑s∈(univ:Finset (Fin N)).powersetCard 2,centeredSourceIntegral s t:=by
  have E: (∑z∈(univ:Finset (Fin N)).offDiag,pairElectric z.1 z.2 t)=
      ∑s∈(univ:Finset (Fin N)).powersetCard 2,∑z∈((univ:Finset (Fin N)).offDiag).filter (fun z↦pairSet z=s),pairElectric z.1 z.2 t:=
    (sum_fiberwise_of_maps_to (pair_maps N) (fun z↦pairElectric z.1 z.2 t)).symm
  rw [E,mul_sum]
  apply sum_congr rfl
  intro s S
  obtain ⟨a,b,D,rfl⟩:=card_eq_two.mp (mem_powersetCard.mp S).2
  rw [pair_set_fiber a b D,sum_insert (by simp [Prod.ext_iff,D]),sum_singleton,
    electric_pair_set a b D,electric_pair_set b a D.symm,pair_comm]
  ring

def symmetricElectric(N:ℕ)(t:ℝ):ℝ:=
    ((∑a:Fin N,pairElectric a a t)+(∑s∈(univ:Finset (Fin N)).powersetCard 2,centeredSourceIntegral s t))/partition N

theorem actual_decomposition(N:ℕ)(t:ℝ):
    electricTensor N t=symmetricElectric N t+extSU N 2 t:=by
  unfold electricTensor symmetricElectric extSU
  rw [←pair_sum_measured,←sum_product (univ:Finset (Fin N)) (univ:Finset (Fin N))
    (fun z:Fin N×Fin N↦pairElectric z.1 z.2 t),←diag_union_offDiag,
    sum_union (disjoint_diag_offDiag _),sum_diag,exterior_offdiag]
  ring

def symmetricCombination(N:ℕ)(τ:ℍ):ℝ:=
    fusedOriginal N τ-(N.choose 2:ℝ)*MagneticUnshifted.original N 2 τ

theorem symmetric_measured(N:ℕ)(H:2≤N)(τ:ℍ):
    symmetricCombination N τ=symmetricElectric N (sqrt (π/(ModularGroup.S • τ).im)):=by
  unfold symmetricCombination
  rw [measured_fused,MagneticUnshifted.from_original,MinusculeMagnet.E,actual_decomposition]
  have C:(N.choose 2:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos H).ne'
  field_simp [C]
  ring

#print axioms actual_decomposition
#print axioms symmetric_measured
end AdS5CFT4.Localization.BubbleRankTwo
