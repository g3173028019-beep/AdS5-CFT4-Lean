import AdS5CFT4.Localization.WilsonBulkFtermColor
/-! Exact finite-color nonplanar bulk F-term acting on a matrix-valued
single-impurity word. The bulk normal-ordered interaction is input;
the differentiations and color contractions are literal. The full
Wilson defect endpoint Hamiltonian is not inferred from this vertex. -/
noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace AdS5CFT4.Localization.WilsonBulkFterm
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def first (W:M ι):M ι:=
  ∑i:ι,∑j:ι,∑k:ι,comm i j • d (1,k,j) (d (0,i,k) W)
def second (W:M ι):M ι:=
  ∑i:ι,∑j:ι,∑k:ι,comm i j • d (0,k,j) (d (1,i,k) W)
def bulkH (W:M ι):M ι:=first W-second W

theorem actual_vertex (W:M ι)(a b:ι):bulkH W a b=
    ∑i:ι,∑j:ι,comm i j *
      (∑k:ι,(pderiv (1,k,j) (pderiv (0,i,k) (W a b))-
             pderiv (0,k,j) (pderiv (1,i,k) (W a b)))) :=by
  simp only [bulkH,first,second,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,d,←Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]

/-- Finite color sums and the finite marked-site sum are rearranged
    before the two distinct trace contractions are evaluated. -/
theorem exchange_sites {s:ℕ}(f:ι→ι→ι→ℕ→M ι):
    (∑i:ι,∑j:ι,∑k:ι,∑l∈range s,f i j k l)=
      ∑l∈range s,∑i:ι,∑j:ι,∑k:ι,f i j k l:=by
  calc
    _ = ∑i:ι,∑j:ι,∑l∈range s,∑k:ι,f i j k l := by
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      rw [Finset.sum_comm]
    _ = ∑i:ι,∑l∈range s,∑j:ι,∑k:ι,f i j k l := by
      apply sum_congr rfl;intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem first_word(s:ℕ):first ((X:M ι)*Z^s)=0:=by
  unfold first
  calc
    _ = ∑i:ι,∑j:ι,∑k:ι,∑l∈range s,
      comm i j • ((E k j*Z^l*E i k)*Z^(s-1-l)):=by
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro k _
      rw [d_comm,mixed_word,Finset.smul_sum]
    _ = ∑l∈range s,(∑i:ι,∑j:ι,∑k:ι,
      comm i j • (E k j*Z^l*E i k))*Z^(s-1-l):=by
      rw [exchange_sites]
      apply sum_congr rfl;intro l _
      simp only [Finset.sum_mul,Matrix.smul_mul]
    _ = _ :=by
      simp only [left_contract,comm_trace,zero_smul,zero_mul,Finset.sum_const_zero]

theorem second_word(s:ℕ):second ((X:M ι)*Z^s)=
    ∑l∈range s,Matrix.trace ((Z:M ι)^l) • (comm*Z^(s-1-l)):=by
  unfold second
  calc
    _ = ∑i:ι,∑j:ι,∑k:ι,∑l∈range s,
      comm i j • ((E i k*Z^l*E k j)*Z^(s-1-l)):=by
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro k _
      rw [mixed_word,Finset.smul_sum]
    _ = ∑l∈range s,(∑i:ι,∑j:ι,∑k:ι,
      comm i j • (E i k*Z^l*E k j))*Z^(s-1-l):=by
      rw [exchange_sites]
      apply sum_congr rfl;intro l _
      simp only [Finset.sum_mul,Matrix.smul_mul]
    _ = _ :=by
      simp only [right_contract,Matrix.smul_mul]

theorem trace_splitting(s:ℕ):bulkH ((X:M ι)*Z^s)=
    -∑l∈range s,Matrix.trace ((Z:M ι)^l) • (comm*Z^(s-1-l)):=by
  rw [bulkH,first_word,second_word,zero_sub]

#print axioms actual_vertex
#print axioms trace_splitting
end AdS5CFT4.Localization.WilsonBulkFterm
