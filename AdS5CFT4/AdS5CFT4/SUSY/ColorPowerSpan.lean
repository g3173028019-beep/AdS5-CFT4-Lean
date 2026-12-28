import AdS5CFT4.SUSY.ColorPowerPolynomial
/-! Commutant of all actual slot permutations equals the
linear span of arbitrary true matrix tensor powers, without
a stable rank assumption. Proven via actual monomial 
coefficients and annihilators over the infinite field ℂ. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset MvPolynomial
open scoped Classical BigOperators

def histRead {N m:ℕ} (T:ColorTensor N m) (d:(Fin N×Fin N)→₀ℕ) : ℂ :=
  if H:∃p:PairWord N m,histogram p=d then T H.choose.1 H.choose.2 else 0

lemma histogram_read {N m:ℕ} (T:ColorTensor N m) (H:permCommutant T) (p:PairWord N m) :
    histRead T (histogram p)=T p.1 p.2 := by
  unfold histRead
  have E:∃q:PairWord N m,histogram q=histogram p:=⟨p,rfl⟩
  rw [dif_pos E]
  exact commutant_histogram T H E.choose p E.choose_spec

theorem permutation_commutant_powerSpan {N m:ℕ} (T:ColorTensor N m) (H:permCommutant T) :
    T∈powerSpan N m := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ F
  have Z:=orbitPoly_zero φ F
  have R (d:(Fin N×Fin N)→₀ℕ):
      (∑p∈univ.filter (fun p:PairWord N m=>histogram p=d),φ (pairUnit p))=0 := by
    rw [←coeff_orbitPoly,Z];simp
  conv_lhs=>rw [tensor_expand T]
  simp only [map_sum,map_smul,smul_eq_mul,←histogram_read T H]
  symm
  calc
    0=∑d∈(univ:Finset (PairWord N m)).image histogram,histRead T d * 
        (∑p∈univ.filter (fun p:PairWord N m=>histogram p=d),φ (pairUnit p)) := by simp [R]
    _=∑d∈(univ:Finset (PairWord N m)).image histogram,
        ∑p∈univ.filter (fun p:PairWord N m=>histogram p=d),histRead T (histogram p)*φ (pairUnit p) := by
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _=_:=Finset.sum_fiberwise_of_maps_to (fun p hp=>mem_image_of_mem histogram hp) _

theorem powerSpan_commutes_permutation {N m:ℕ} (T:ColorTensor N m) (H:T∈powerSpan N m) :
    permCommutant T := by
  intro π
  induction H using Submodule.span_induction with
  | mem x hx=>obtain ⟨A,rfl⟩:=hx;exact ((permutation_centralizes π) A).symm
  | zero=>exact Commute.zero_left _
  | add x y _ _ hx hy=>exact hx.add_left hy
  | smul z x _ hx=>
    change (z • x)*permMatrix π=permMatrix π*(z • x)
    rw [Matrix.smul_mul,Matrix.mul_smul,hx.eq]

#print axioms permutation_commutant_powerSpan
#print axioms powerSpan_commutes_permutation
end AdS5CFT4.SUSY.StableColor
