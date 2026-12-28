import AdS5CFT4.Localization.SurfaceCPOTraceExpansion

/-! The full shifted-matrix fourth trace is integrated on the actual
Gaussian state. This proves both its integrability and exact
finite-color polynomial including the mixed β and quadratic coupling
terms. -/
noncomputable section
open MeasureTheory Matrix Finset Complex
namespace AdS5CFT4.Localization.SurfaceCPO
open AdS5CFT4.Protected.Gaussian
variable {I : Type*} [Fintype I] [LinearOrder I]
variable {L : Type*} [DecidableEq L]

theorem pair_i (b : I→L) (σ : ℂ) (i j : I) :
    Integrable (fun z ↦fluct b σ z i j*fluct b σ z j i) (ensemble (Edge I)) := by
  apply (masked_word_i b σ [(i,j),(j,i)]).congr
  exact Filter.Eventually.of_forall (fun z ↦by simp [maskedWord])

theorem pair_read (b : I→L) (σ : ℂ) (i j : I) :
    (∫z,fluct b σ z i j*fluct b σ z j i ∂ensemble (Edge I))=σ^2*off b i j := by
  rw [measured_covariance]
  simp only [true_and]
  by_cases H:b i=b j <;>simp [off,H]

theorem adjacent_i (b : I→L) (σ : ℂ) (β : I→ℂ) :
    Integrable (fun z ↦trace4 (classicalMatrix β) (classicalMatrix β)
      (fluctMatrix b σ z) (fluctMatrix b σ z)) (ensemble (Edge I)) := by
  simp_rw [trace4_adjacent,fluctMatrix,mul_assoc]
  exact integrable_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦(pair_i b σ i j).const_mul _))

theorem alternating_i (b : I→L) (σ : ℂ) (β : I→ℂ) :
    Integrable (fun z ↦trace4 (classicalMatrix β) (fluctMatrix b σ z)
      (classicalMatrix β) (fluctMatrix b σ z)) (ensemble (Edge I)) := by
  simp_rw [trace4_alternating,fluctMatrix,show ∀z:State I,∀i j: I,
    β i*β j*fluct b σ z i j*fluct b σ z j i=(β i*β j)*(fluct b σ z i j*fluct b σ z j i) by intro z i j;ring]
  exact integrable_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦(pair_i b σ i j).const_mul _))

theorem cubic_term (b : I→L) (σ : ℂ) (β : I→ℂ) (z : State I) :
    trace4 (classicalMatrix β) (fluctMatrix b σ z) (fluctMatrix b σ z) (fluctMatrix b σ z)=
      ∑i,∑j,∑k,β i*maskedWord b σ z [(i,j),(j,k),(k,i)] := by
  simp_rw [trace4_cubic,fluctMatrix,maskedWord]
  simp [mul_assoc]

theorem cubic_i (b : I→L) (σ : ℂ) (β : I→ℂ) :
    Integrable (fun z ↦trace4 (classicalMatrix β) (fluctMatrix b σ z)
      (fluctMatrix b σ z) (fluctMatrix b σ z)) (ensemble (Edge I)) := by
  simp_rw [cubic_term]
  exact integrable_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦integrable_finsetSum _
    (fun k _ ↦(masked_word_i b σ [(i,j),(j,k),(k,i)]).const_mul _)))

theorem adjacent_exact (b : I→L) (σ : ℂ) (β : I→ℂ) :
    (∫z,trace4 (classicalMatrix β) (classicalMatrix β) (fluctMatrix b σ z) (fluctMatrix b σ z)
        ∂ensemble (Edge I))=σ^2*(∑i,(β i)^2*offDegree b i) := by
  simp_rw [trace4_adjacent,fluctMatrix,mul_assoc]
  rw [integral_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦(pair_i b σ i j).const_mul _))]
  simp_rw [integral_finsetSum _ (fun j _ ↦(pair_i b σ _ j).const_mul _),integral_const_mul,pair_read]
  unfold offDegree
  simp_rw [mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

theorem alternating_exact (b : I→L) (σ : ℂ) (β : I→ℂ) :
    (∫z,trace4 (classicalMatrix β) (fluctMatrix b σ z) (classicalMatrix β) (fluctMatrix b σ z)
        ∂ensemble (Edge I))=σ^2*(∑i,∑j,β i*β j*off b i j) := by
  simp_rw [trace4_alternating,fluctMatrix,show ∀z:State I,∀i j: I,
    β i*β j*fluct b σ z i j*fluct b σ z j i=(β i*β j)*(fluct b σ z i j*fluct b σ z j i) by intro z i j;ring]
  rw [integral_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦(pair_i b σ i j).const_mul _))]
  simp_rw [integral_finsetSum _ (fun j _ ↦(pair_i b σ _ j).const_mul _),integral_const_mul,pair_read,mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

theorem cubic_exact (b : I→L) (σ : ℂ) (β : I→ℂ) :
    (∫z,trace4 (classicalMatrix β) (fluctMatrix b σ z) (fluctMatrix b σ z) (fluctMatrix b σ z)
        ∂ensemble (Edge I))=0 := by
  simp_rw [cubic_term]
  rw [integral_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦integrable_finsetSum _
    (fun k _ ↦(masked_word_i b σ [(i,j),(j,k),(k,i)]).const_mul _)))]
  apply sum_eq_zero
  intro i _
  rw [integral_finsetSum _ (fun j _ ↦integrable_finsetSum _
    (fun k _ ↦(masked_word_i b σ [(i,j),(j,k),(k,i)]).const_mul _))]
  apply sum_eq_zero
  intro j _
  rw [integral_finsetSum _ (fun k _ ↦(masked_word_i b σ [(i,j),(j,k),(k,i)]).const_mul _)]
  apply sum_eq_zero
  intro k _
  rw [integral_const_mul,masked_odd b σ [(i,j),(j,k),(k,i)] (by change Odd 3;decide),mul_zero]

theorem trace4_pure {X : Matrix I I ℂ} : trace4 X X X X=Matrix.trace (X^4) := by
  unfold trace4;rw [pow_succ,pow_succ,pow_succ,pow_succ,pow_zero,one_mul]

def shiftedQuartic (b : I→L) (σ : ℂ) (β : I→ℂ) (z : State I) : ℂ :=
  Matrix.trace ((classicalMatrix β+fluctMatrix b σ z)^4)

theorem shifted_expand (b : I→L) (σ : ℂ) (β : I→ℂ) (z : State I) :
    shiftedQuartic b σ β z=(∑i,(β i)^4) +
      4*trace4 (classicalMatrix β) (classicalMatrix β) (fluctMatrix b σ z) (fluctMatrix b σ z) +
      2*trace4 (classicalMatrix β) (fluctMatrix b σ z) (classicalMatrix β) (fluctMatrix b σ z) +
      4*trace4 (classicalMatrix β) (fluctMatrix b σ z) (fluctMatrix b σ z) (fluctMatrix b σ z) +
      Matrix.trace ((fluctMatrix b σ z)^4) := by
  rw [shiftedQuartic,trace4_expand,trace4_classical,trace4_linear β (fluctMatrix b σ z)
    (fun i ↦fluct_diag b σ z i),trace4_pure]
  ring

theorem shifted_i (b : I→L) (σ : ℂ) (β : I→ℂ) :
    Integrable (shiftedQuartic b σ β) (ensemble (Edge I)) := by
  change Integrable (fun z ↦shiftedQuartic b σ β z) _
  simp_rw [shifted_expand]
  exact ((((integrable_const _).add ((adjacent_i b σ β).const_mul 4)).add
    ((alternating_i b σ β).const_mul 2)).add ((cubic_i b σ β).const_mul 4)).add (trace_four_i b σ)

/-- All ranks, complex background and coupling. Pure quartic
crossing has already vanished by a genuine Gaussian calculation. -/
theorem shifted_exact (b : I→L) (σ : ℂ) (β : I→ℂ) :
    (∫z,shiftedQuartic b σ β z ∂ensemble (Edge I)) =
      (∑i,(β i)^4) + σ^2*(4*(∑i,(β i)^2*offDegree b i) +
        2*(∑i,∑j,β i*β j*off b i j))+2*σ^4*(∑i,(offDegree b i)^2) := by
  simp_rw [shifted_expand]
  have C0 : Integrable (fun _ : State I ↦∑i,β i^4) (ensemble (Edge I)):=integrable_const _
  have A:=(adjacent_i b σ β).const_mul 4
  have B:=(alternating_i b σ β).const_mul 2
  have C:=(cubic_i b σ β).const_mul 4
  have D:=trace_four_i b σ
  have E1:=integral_add C0 A
  have E2:=integral_add (C0.add A) B
  have E3:=integral_add ((C0.add A).add B) C
  have E4:=integral_add (((C0.add A).add B).add C) D
  simp only [Pi.add_apply] at E1 E2 E3 E4
  rw [E4,E3,E2,E1,
    integral_const_mul,integral_const_mul,integral_const_mul,
    adjacent_exact,alternating_exact,cubic_exact,trace_four_exact]
  simp only [integral_const,probReal_univ,one_smul]
  ring

#print axioms shifted_i
#print axioms shifted_exact
end AdS5CFT4.Localization.SurfaceCPO
