import AdS5CFT4.Localization.SchurGasSlater
/-! # Actual fundamental holonomy trace acting on Schur Slaters
The genuine circle insertion U=Σ_i exp(2πix_i) shifts one
anti-periodic mode by +1. This is an actual determinant identity,
not a newly assigned ladder operator. Pauli obstruction and
cross-term orthogonality give the measured norm exactly N! times
the number of occupied modes whose successor is empty.
-/
noncomputable section
open Complex Finset MeasureTheory
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.SchurGas
def phase(x:ℝ):ℂ:=Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
def hol{n:ℕ}(x:Fin n→ℝ):ℂ:=∑i,phase (x i)
def shift{n:ℕ}(a:Fin n→ℤ)(i:Fin n):Fin n→ℤ:=Function.update a i (a i+1)
def available{n:ℕ}(a:Fin n→ℤ)(i:Fin n):Prop:=∀j:Fin n,j≠i→a i+1≠a j
instance availableDecidable{n:ℕ}(a:Fin n→ℤ)(i:Fin n):Decidable (available a i):=by unfold available;infer_instance

theorem phase_shift(p:ℤ)(x:ℝ):phase x*orbit p x=orbit (p+1) x:=by
  unfold phase orbit
  rw [←Complex.exp_add]
  congr 1
  push_cast;ring
theorem shiftProduct{n:ℕ}(a:Fin n→ℤ)(x:Fin n→ℝ)(s:Equiv.Perm (Fin n))(i:Fin n):
    (∏j,orbit (shift a i j) (x (s j)))=phase (x (s i))*∏j,orbit (a j) (x (s j)):=by
  have E:∏j∈univ.erase i,orbit (shift a i j) (x (s j))=
      ∏j∈univ.erase i,orbit (a j) (x (s j)):=by
    apply prod_congr rfl;intro j J
    simp [shift,ne_of_mem_erase J]
  rw [←mul_prod_erase univ (fun j↦orbit (shift a i j) (x (s j))) (mem_univ i),
    ←mul_prod_erase univ (fun j↦orbit (a j) (x (s j))) (mem_univ i),E]
  simp only [shift,Function.update_self,←phase_shift]
  ring
theorem actual_shift{n:ℕ}(a:Fin n→ℤ)(x:Fin n→ℝ):
    hol x*slater a x=∑i,slater (shift a i) x:=by
  rw [slater_columns,mul_sum]
  calc
    _ = ∑s:Equiv.Perm (Fin n),∑i:Fin n,sign s*∏j,orbit (shift a i j) (x (s j)):=by
      apply sum_congr rfl;intro s _
      have E:hol x=∑i:Fin n,phase (x (s i)):=(Equiv.sum_comp s (fun i↦phase (x i))).symm
      rw [E,sum_mul]
      apply sum_congr rfl;intro i _
      rw [shiftProduct];ring
    _ = _:=by
      rw [sum_comm]
      apply sum_congr rfl;intro i _
      exact (slater_columns (shift a i) x).symm

theorem shift_inj{n:ℕ}{a:Fin n→ℤ}(A:Function.Injective a)(i:Fin n):
    Function.Injective (shift a i)↔available a i:=by
  constructor
  · intro S j J E
    have H:shift a i i=shift a i j:=by simp [shift,J,E]
    exact J (S H).symm
  · intro H j k E
    by_cases J:j=i
    · subst j
      by_contra N
      have E':a i+1=a k:=by simpa [shift,Ne.symm N] using E
      exact H k (Ne.symm N) E'
    · by_cases K:k=i
      · subst k
        have E':a i+1=a j:=by simpa [shift,J] using E.symm
        exact (H j J E').elim
      · exact A (by simpa [shift,J,K] using E)
theorem mixed_shift_zero{n:ℕ}{a:Fin n→ℤ}(A:Function.Injective a){i j:Fin n}(E:i≠j):
    (∫x,slater (shift a i) x*conj (slater (shift a j) x) ∂angles n)=0:=by
  rw [actual_mixed]
  have H:∀k,shift a i j≠shift a j k:=by
    intro k
    rw [show shift a i j=a j by simp [shift,E.symm]]
    by_cases K:k=j
    · subst k;simp [shift]
    · simp only [shift,Function.update_of_ne K]
      exact fun H↦K (A H).symm
  rw [missing_orbital _ _ j H,mul_zero]
theorem self_shift{n:ℕ}{a:Fin n→ℤ}(A:Function.Injective a)(i:Fin n):
    (∫x,slater (shift a i) x*conj (slater (shift a i) x) ∂angles n)=
      if available a i then (n.factorial:ℂ) else 0:=by
  classical
  rw [actual_mixed,self_overlap]
  by_cases H:available a i
  · simp [H,(shift_inj A i).mpr H]
  · have N:¬Function.Injective (shift a i):=fun K↦H ((shift_inj A i).mp K)
    simp [H,N]

theorem decorated_expand{n:ℕ}(a:Fin n→ℤ)(x:Fin n→ℝ):
    (hol x*slater a x)*conj (hol x*slater a x)=
      ∑i:Fin n,∑j:Fin n,slater (shift a i) x*conj (slater (shift a j) x):=by
  rw [actual_shift,map_sum,sum_mul]
  simp_rw [mul_sum]
theorem decorated_i{n:ℕ}(a:Fin n→ℤ):
    Integrable (fun x↦(hol x*slater a x)*conj (hol x*slater a x)) (angles n):=by
  simp_rw [decorated_expand]
  exact integrable_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦mixed_i _ _))
def exits{n:ℕ}(a:Fin n→ℤ):ℕ:=((univ:Finset (Fin n)).filter (available a)).card
theorem actual_decorated{n:ℕ}{a:Fin n→ℤ}(A:Function.Injective a):
    (∫x,(hol x*slater a x)*conj (hol x*slater a x) ∂angles n)=
      (n.factorial:ℂ)*(exits a:ℂ):=by
  classical
  simp_rw [decorated_expand]
  rw [integral_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦mixed_i _ _))]
  simp_rw [integral_finsetSum _ (fun j _↦mixed_i _ _)]
  have E:∀i:Fin n,(∑j:Fin n,∫x,slater (shift a i) x*conj (slater (shift a j) x) ∂angles n)=
      if available a i then (n.factorial:ℂ) else 0:=by
    intro i
    rw [sum_eq_single i]
    · exact self_shift A i
    · intro j _ J;exact mixed_shift_zero A J.symm
    · simp
  simp_rw [E]
  rw [←sum_filter]
  simp [exits,nsmul_eq_mul,mul_comm]
#print axioms phase_shift
#print axioms actual_shift
#print axioms actual_decorated
end AdS5CFT4.Localization.SchurGas
