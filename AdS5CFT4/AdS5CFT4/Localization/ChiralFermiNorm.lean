import AdS5CFT4.Localization.ChiralFermiEdge
/-! # Actual norm and matrix-Wilson readout of the complete edge sum
Pauli blocking is pointwise, not an index truncation put in by hand.
The unnormalized U(N) trace has one additional centre compared with SU(N). -/
open MeasureTheory Finset Matrix Real
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.ChiralFermiNorm
open WilsonMultiplicative ChiralSlater ChiralExcitedGram ChiralFermiEdge

def rising (n J : ℕ) := ((n+J).factorial:ℝ)/n.factorial
def squareNorm (N J : ℕ) := ∑j∈occupiedEdge N J,rising j J

theorem collision {N} (x : cartan N) (Z : S (ground N) x=0) (f : Orbitals N) : S f x=0 := by
  rw [vacuum,Matrix.det_vandermonde_eq_zero_iff] at Z
  obtain ⟨i,j,eq,ne⟩ :=Z
  apply Matrix.det_zero_of_row_eq ne;funext k;change f k (x i)=f k (x j);rw [eq]

theorem density2 {N} (j k : Fin N) (J : ℕ) (x : cartan N) :
    weylWeight x*(particle j J x*particle k J x)=S (excited j J) x*S (excited k J) x := by
  rw [←mul_assoc,ChiralFermiEdge.density]
  by_cases Z : S (ground N) x=0
  · simp [Z,collision x Z (excited j J)]
  unfold particle;field_simp

theorem missing {N J : ℕ} (j : Fin N) (high : N≤j.val+J) (i : Fin N) : level j J i≠j.val := by
  by_cases eq : i=j
  · subst i;simp [level,show J≠0 by have:=j.isLt;omega]
  · simp [level,eq,Fin.val_ne_of_ne eq]

theorem distinct {N J : ℕ} (j : Fin N) (high : N≤j.val+J) : Function.Injective (level j J) := by
  intro i k eq
  by_cases ij : i=j <;> by_cases kj : k=j
  · exact ij.trans kj.symm
  · simp [level,ij,kj] at eq;omega
  · simp [level,ij,kj] at eq;omega
  · exact Fin.ext (by simpa [level,ij,kj] using eq)

theorem matrix_norm {N J : ℕ} (j k : Fin N) (high : N≤j.val+J) :
    (G (excited j J) (excited k J)).det=if j=k then normProduct N*rising j J else 0 := by
  by_cases eq : j=k
  · subst k;rw [if_pos rfl]
    have D : G (excited j J) (excited j J)=diagonal (fun i : Fin N ↦((level j J i).factorial:ℝ)) := by
      ext i l;rw [excited,hermite_G,Matrix.diagonal_apply]
      by_cases z : i=l
      · subst l;simp
      · have ne : level j J i≠level j J l := fun e ↦ z (distinct j high e)
        rw [if_neg ne,if_neg z]
    rw [D,Matrix.det_diagonal,normProduct,rising,
       ←prod_erase_mul univ (fun i : Fin N ↦((level j J i).factorial:ℝ)) (mem_univ j),
       ←prod_erase_mul univ (fun i : Fin N ↦(i.val.factorial:ℝ)) (mem_univ j)]
    have E : (∏i∈univ.erase j,((level j J i).factorial:ℝ))=∏i∈univ.erase j,(i.val.factorial:ℝ) := by
      apply prod_congr rfl;intro i hi;simp [level,(mem_erase.mp hi).1]
    rw [E];simp [level];field_simp
  · rw [if_neg eq];apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i;rw [excited,excited,hermite_G];simp only [level,if_neg eq] at *
    change (if level j J i=j.val then _ else 0)=0
    rw [if_neg (missing j high i)]

theorem measured_pair {N J : ℕ} (j k : Fin N) (high : N≤j.val+J) :
    (∫x,S (excited j J) x*S (excited k J) x ∂gaussianCartan N)/partition N=
      if j=k then rising j J else 0 := by
  rw [contract (excited j J) (excited k J) (fun i l ↦ orbit_int (level j J i) (level k J l)),matrix_norm j k high,partition_exact]
  split <;> field_simp [(normProduct_pos N).ne',Nat.factorial_ne_zero] <;> ring

theorem measured_norm (N J : ℕ) :
    (∫x,(powerPrimary N J x)^2 ∂weylMeasure N)/partition N=squareNorm N J := by
  let H : Fin N→Fin N→cartan N→ℝ := fun j k x ↦S (excited j J) x*S (excited k J) x
  have I (j k : Fin N) : Integrable (H j k) (gaussianCartan N) :=
    int_product _ _ (fun i l ↦orbit_int (level j J i) (level k J l))
  have E (x : cartan N) : weylWeight x*(powerPrimary N J x)^2=
    ∑j∈occupiedEdge N J,∑k∈occupiedEdge N J,H j k x := by
    simp only [powerPrimary,pow_two,Finset.sum_mul,Finset.mul_sum, H,density2]
    apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _;ring
  rw [integral_weylMeasure];simp_rw [E]
  rw [integral_finsetSum _ (fun j _ ↦integrable_finsetSum _ (fun k _ ↦I j k)),Finset.sum_div]
  apply sum_congr rfl;intro j hj
  rw [integral_finsetSum _ (fun k _ ↦I j k),Finset.sum_div]
  simp only [H,measured_pair j _ (mem_filter.mp hj).2,Finset.sum_ite_eq,if_pos hj]

theorem measured_primary (N J : ℕ) (t : ℝ) :
    (∫x,powerPrimary N J x*(∑i,exp (t*x i)) ∂weylMeasure N)/partition N=
      ∑j∈occupiedEdge N J,transfer j J t := by
  let A (j : Fin N) (x : cartan N) := ∑k,S (excited j J) x*S (marked (ground N) k (fun z ↦exp (t*z))) x
  have I (j : Fin N) : Integrable (A j) (gaussianCartan N) := integrable_finsetSum _ (fun k _ ↦
    int_product _ _ (fun i l ↦marked_int j J k i l t))
  have E (j : Fin N) (x : cartan N) : A j x=weylWeight x*(particle j J x*(∑i, exp (t*x i))) := by
    dsimp only [A];rw [←Finset.mul_sum,←one_body]
    linear_combination (norm:=ring_nf) -(∑i,exp (t*x i))*(ChiralFermiEdge.density (J:=J) j x)
  rw [integral_weylMeasure]
  have M (x : cartan N) : weylWeight x*(powerPrimary N J x*(∑i,exp (t*x i)))=∑j∈occupiedEdge N J,A j x := by
    rw [powerPrimary,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl;intro j _;exact (E j x).symm
  simp_rw [M]
  rw [integral_finsetSum _ (fun j _ ↦I j),Finset.sum_div]
  apply sum_congr rfl;intro j hj
  simpa only [E,←integral_weylMeasure] using measured_hole j (mem_filter.mp hj).2 t

#print axioms measured_norm
#print axioms measured_primary
end AdS5CFT4.Localization.ChiralFermiNorm



