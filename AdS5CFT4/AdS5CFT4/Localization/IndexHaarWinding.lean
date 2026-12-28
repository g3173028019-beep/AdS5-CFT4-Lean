import AdS5CFT4.Localization.SchurGasShift
/-! Actual arbitrary winding trace multiplication in the circle
Weyl Slater realization. Distinct shifted orbitals have orthogonal
matrix integrals; this is an exact finite-rank statement rather
than assuming independent Gaussian trace modes. -/
noncomputable section
open Complex Finset MeasureTheory
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.IndexHaar
open SchurGas
def holD {n:ℕ}(d:ℕ)(x:Fin n→ℝ):ℂ:=∑i,phase (x i)^d
def shiftD {n:ℕ}(d:ℕ)(a:Fin n→ℤ)(i:Fin n):Fin n→ℤ:=Function.update a i (a i+(d:ℤ))
def avail {n:ℕ}(d:ℕ)(a:Fin n→ℤ)(i:Fin n):Prop:=∀j:Fin n,j≠i→a i+(d:ℤ)≠a j
instance {n:ℕ}(d:ℕ)(a:Fin n→ℤ)(i:Fin n):Decidable (avail d a i):=by unfold avail;infer_instance
theorem winding_shift(d:ℕ)(p:ℤ)(x:ℝ):phase x^d*orbit p x=orbit (p+(d:ℤ)) x:=by
  induction d generalizing p with
  |zero=>simp
  |succ d IH=>
    rw [pow_succ',mul_assoc,IH,phase_shift]
    congr 1;push_cast;ring
theorem product_shift {n:ℕ}(d:ℕ)(a:Fin n→ℤ)(x:Fin n→ℝ)(s:Equiv.Perm (Fin n))(i:Fin n):
    (∏j,orbit (shiftD d a i j) (x (s j)))=phase (x (s i))^d*∏j,orbit (a j) (x (s j)):=by
  have E:∏j∈univ.erase i,orbit (shiftD d a i j) (x (s j))=
      ∏j∈univ.erase i,orbit (a j) (x (s j)):=by
    apply prod_congr rfl;intro j J
    simp [shiftD,ne_of_mem_erase J]
  rw [←mul_prod_erase univ (fun j↦orbit (shiftD d a i j) (x (s j))) (mem_univ i),
    ←mul_prod_erase univ (fun j↦orbit (a j) (x (s j))) (mem_univ i),E]
  simp only [shiftD,Function.update_self,←winding_shift]
  ring
theorem actual_shiftD {n:ℕ}(d:ℕ)(a:Fin n→ℤ)(x:Fin n→ℝ):
    holD d x*slater a x=∑i,slater (shiftD d a i) x:=by
  rw [slater_columns,mul_sum]
  calc
    _=∑s:Equiv.Perm (Fin n),∑i:Fin n,sign s*∏j,orbit (shiftD d a i j) (x (s j)):=by
      apply sum_congr rfl;intro s _
      have E:holD d x=∑i:Fin n,phase (x (s i))^d:=(Equiv.sum_comp s (fun i↦phase (x i)^d)).symm
      rw [E,sum_mul]
      apply sum_congr rfl;intro i _
      rw [product_shift];ring
    _=_:=by
      rw [sum_comm]
      apply sum_congr rfl;intro i _
      exact (slater_columns (shiftD d a i) x).symm
theorem shiftD_inj {n:ℕ}(d:ℕ){a:Fin n→ℤ}(A:Function.Injective a)(i:Fin n):
    Function.Injective (shiftD d a i)↔avail d a i:=by
  constructor
  · intro S j J E
    have H:shiftD d a i i=shiftD d a i j:=by simp [shiftD,J,E]
    exact J (S H).symm
  · intro H j k E
    by_cases J:j=i
    · subst j
      by_contra N
      have E':a i+(d:ℤ)=a k:=by simpa [shiftD,Ne.symm N] using E
      exact H k (Ne.symm N) E'
    · by_cases K:k=i
      · subst k
        have E':a i+(d:ℤ)=a j:=by simpa [shiftD,J] using E.symm
        exact (H j J E').elim
      · exact A (by simpa [shiftD,J,K] using E)
theorem mixed_shiftD_zero {n:ℕ}{d:ℕ}(D : 0 < d){a:Fin n→ℤ}(A:Function.Injective a){i j:Fin n}(E:i≠j):
    (∫x,slater (shiftD d a i) x*conj (slater (shiftD d a j) x) ∂angles n)=0:=by
  rw [actual_mixed]
  have H:∀k,shiftD d a i j≠shiftD d a j k:=by
    intro k
    rw [show shiftD d a i j=a j by simp [shiftD,E.symm]]
    by_cases K:k=j
    · subst k
      simp [shiftD,D.ne']
    · simp only [shiftD,Function.update_of_ne K]
      exact fun H↦K (A H).symm
  rw [missing_orbital _ _ j H,mul_zero]
theorem self_shiftD {n:ℕ}(d:ℕ){a:Fin n→ℤ}(A:Function.Injective a)(i:Fin n):
    (∫x,slater (shiftD d a i) x*conj (slater (shiftD d a i) x) ∂angles n)=
      if avail d a i then (n.factorial:ℂ) else 0:=by
  classical
  rw [actual_mixed,self_overlap]
  by_cases H:avail d a i
  · simp [H,(shiftD_inj d A i).mpr H]
  · have N:¬Function.Injective (shiftD d a i):=fun K↦H ((shiftD_inj d A i).mp K)
    simp [H,N]
theorem winding_expand {n:ℕ}(d:ℕ)(a:Fin n→ℤ)(x:Fin n→ℝ):
    (holD d x*slater a x)*conj (holD d x*slater a x)=
      ∑i:Fin n,∑j:Fin n,slater (shiftD d a i) x*conj (slater (shiftD d a j) x):=by
  rw [actual_shiftD,map_sum,sum_mul]
  simp_rw [mul_sum]
def exitsD {n:ℕ}(d:ℕ)(a:Fin n→ℤ):ℕ:=((univ:Finset (Fin n)).filter (avail d a)).card
theorem actual_winding {n:ℕ}{d:ℕ}(D : 0 < d){a:Fin n→ℤ}(A:Function.Injective a):
    (∫x,(holD d x*slater a x)*conj (holD d x*slater a x) ∂angles n)=
      (n.factorial:ℂ)*(exitsD d a:ℂ):=by
  classical
  simp_rw [winding_expand]
  rw [integral_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦mixed_i _ _))]
  simp_rw [integral_finsetSum _ (fun j _↦mixed_i _ _)]
  have E:∀i:Fin n,(∑j:Fin n,∫x,slater (shiftD d a i) x*conj (slater (shiftD d a j) x) ∂angles n)=
      if avail d a i then (n.factorial:ℂ) else 0:=by
    intro i;rw [sum_eq_single i]
    · exact self_shiftD d A i
    · intro j _ J;exact mixed_shiftD_zero D A J.symm
    · simp
  simp_rw [E]
  rw [←sum_filter]
  simp [exitsD,nsmul_eq_mul,mul_comm]
#print axioms actual_shiftD
#print axioms actual_winding
end AdS5CFT4.Localization.IndexHaar
