import AdS5CFT4.Localization.WilsonBulkFtermDeriv
/-! Genuine two-color-index contractions for the normal-ordered
bulk F-term acting on a matrix-valued open word. The two
differentiation orderings produce different *actual* trace
structures. In particular the color trace term is not inserted
by drawing a formal planar/nonplanar diagram. -/
noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace AdS5CFT4.Localization.WilsonBulkFterm
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable (C A:M ι)

theorem E_scale(c:Poly ι)(i j:ι):c • E i j=Matrix.single i j c:=by
  simp [E,Matrix.smul_single,smul_eq_mul]

theorem E_left(i j k:ι):E k j*A*E i k=(A j i) • E k k:=by
  rw [E_scale]
  unfold E
  simp only [Matrix.single_mul_mul_single,one_mul,mul_one]
theorem E_right(i j k:ι):E i k*A*E k j=(A k k) • E i j:=by
  rw [E_scale]
  unfold E
  simp only [Matrix.single_mul_mul_single,one_mul,mul_one]

theorem left_contract:
    (∑i:ι,∑j:ι,∑k:ι,C i j • (E k j*A*E i k))=
      Matrix.trace (C*A) • (1:M ι):=by
  calc
    _ = ∑i:ι,∑j:ι,(C i j*A j i) • (1:M ι) := by
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      simp only [E_left,smul_smul,smul_eq_mul,←Finset.smul_sum]
      rw [show (∑k:ι,E k k)=(1:M ι) by simpa only [E] using (Matrix.sum_single_one : (∑k:ι,Matrix.single k k (1:Poly ι))=1)]
    _ = _ := by
      unfold Matrix.trace
      simp only [Matrix.diag_apply,Matrix.mul_apply,Finset.sum_smul]

theorem right_contract:
    (∑i:ι,∑j:ι,∑k:ι,C i j • (E i k*A*E k j))=Matrix.trace A • C:=by
  calc
    _ = ∑i:ι,∑j:ι,(Matrix.trace A) • Matrix.single i j (C i j) := by
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      simp only [E_right,smul_smul,←Finset.sum_smul,←Finset.mul_sum]
      rw [←E_scale,smul_smul]
      rw [show (∑k:ι,A k k)=Matrix.trace A by rfl, mul_comm (C i j)]
    _ = _ := by
      simp only [←Finset.smul_sum]
      rw [Matrix.sum_sum_single C]
      rfl

def comm:M ι:=(Z:M ι)*X-X*Z

theorem comm_trace(s:ℕ):Matrix.trace ((comm:M ι)*Z^s)=0:=by
  unfold comm
  rw [sub_mul,Matrix.trace_sub]
  rw [sub_eq_zero]
  calc _=Matrix.trace ((Z:M ι)^s*Z*X):=Matrix.trace_mul_cycle _ _ _
       _=Matrix.trace ((Z:M ι)^(s+1)*X):=by rw [pow_succ]
       _=Matrix.trace (X*(Z:M ι)^(s+1)):=Matrix.trace_mul_comm _ _
       _=_:=by rw [pow_succ',Matrix.mul_assoc]

#print axioms left_contract
#print axioms right_contract
#print axioms comm_trace
end AdS5CFT4.Localization.WilsonBulkFterm
