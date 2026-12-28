import AdS5CFT4.Localization.TwoTensorQuarticNetwork
/-! Actual quadratic Casimir of the symmetric and exterior two-color
subspaces, from the same trace-dual generator basis as the measured
quartic tensor. No dimension or Casimir table is substituted. -/
noncomputable section
open Matrix Finset
open scoped Kronecker
namespace AdS5CFT4.Localization.TwoTensorRep
open AdS5CFT4.Perturbative.QuarticAdjoint
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

theorem fierz_entry (h:0<N)(B:TraceBasis N ι)(i j k l:Fin N):
    (∑a:ι,B.T a i k*B.T a j l)=((if i=l ∧ k=j then 1 else 0)-
      (1/(N:ℂ))*(if i=k ∧ j=l then 1 else 0))/2:=by
  have E:=congrArg (fun X:M N↦X i k) (basis_resolution h B (unit l j))
  simp only [project,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,unit_trace,delta,
    Matrix.one_apply] at E
  simp only [unit,Matrix.single_apply,Matrix.trace_mul_single,MulOpposite.op_one,one_smul] at E
  have S:(∑a:ι,2*B.T a j l*B.T a i k)=2*(∑a:ι,B.T a i k*B.T a j l):=by
    rw [mul_sum]
    apply sum_congr rfl;intro a _
    ring
  rw [S] at E
  have E1:(if l=i ∧ j=k then (1:ℂ) else 0)=(if i=l ∧ k=j then 1 else 0):=by
    apply ite_congr
    · exact propext ⟨fun H↦⟨H.1.symm,H.2.symm⟩,fun H↦⟨H.1.symm,H.2.symm⟩⟩
    · intro _;rfl
    · intro _;rfl
  have E2:((if l=j then (1:ℂ) else 0)/(N:ℂ))*(if i=k then 1 else 0)=
      (1/(N:ℂ))*(if i=k ∧ j=l then 1 else 0):=by
    by_cases I:i=k <;> by_cases J:j=l <;> simp [I,J,eq_comm]
  rw [E1,E2] at E
  linear_combination -E/2

theorem fierz_kron (h:0<N)(B:TraceBasis N ι):
    (∑a:ι,B.T a⊗ₖ B.T a)=(1/2:ℂ) • (swap N-(1/(N:ℂ)) • (1:K N)):=by
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  rw [fierz_entry h B i k j l]
  simp [swap,Matrix.one_apply,Prod.ext_iff,mul_comm,div_eq_mul_inv,eq_comm]

theorem fundamental_square (h:0<N)(B:TraceBasis N ι):
    (∑a:ι,B.T a*B.T a)=(((N:ℂ)^2-1)/(2*N)) • (1:M N):=by
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp_rw [fierz_entry h B i _ _ j]
  have H:(N:ℂ)≠0:=by exact_mod_cast h.ne'
  by_cases E:i=j
  · subst j
    simp only [true_and,Matrix.one_apply,if_true,and_comm]
    simp_rw [div_eq_mul_inv]
    rw [←sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
    have Z:(∑k:Fin N,(if i=k ∧ k=i then (1:ℂ) else 0))=1:=by simp [eq_comm]
    rw [Z];field_simp [H] <;>ring
  · have Z:∀k:Fin N,¬(i=k ∧ k=j):=fun k V↦E (V.1.trans V.2)
    simp [E,Z,Matrix.one_apply]

def rawCasimir(B:TraceBasis N ι):K N:=∑a:ι,gen (B.T a)*gen (B.T a)

theorem raw_casimir (h:0<N)(B:TraceBasis N ι):
    rawCasimir B=(((N:ℂ)-2/(N:ℂ)) • (1:K N))+swap N:=by
  have H:(N:ℂ)≠0:=by exact_mod_cast h.ne'
  have Q:∀a:ι,gen (B.T a)*gen (B.T a)=
        ((B.T a*B.T a)⊗ₖ(1:M N))+((1:M N)⊗ₖ(B.T a*B.T a))+2 • (B.T a⊗ₖ B.T a):=by
    intro a
    unfold gen
    simp only [Matrix.add_mul,Matrix.mul_add,←Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    abel
  unfold rawCasimir
  simp_rw [Q,sum_add_distrib,←smul_sum,fierz_kron h B]
  have L:(∑a:ι,(B.T a*B.T a)⊗ₖ(1:M N))=((∑a:ι,B.T a*B.T a)⊗ₖ(1:M N)):=by
    ext i j;simp [Matrix.sum_apply,Matrix.kronecker_apply,sum_mul]
  have R:(∑a:ι,(1:M N)⊗ₖ(B.T a*B.T a))=((1:M N)⊗ₖ(∑a:ι,B.T a*B.T a)):=by
    ext i j;simp [Matrix.sum_apply,Matrix.kronecker_apply,mul_sum]
  rw [L,R,fundamental_square h B]
  simp only [Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.one_kronecker_one,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  have S (a b:ℂ):((N:ℂ)^2-1)/(2*N)*a+((N:ℂ)^2-1)/(2*N)*a+
      2*(1/2*(b-(1/(N:ℂ))*a))=((N:ℂ)-2/(N:ℂ))*a+b:=by field_simp [H];ring
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using S ((1:K N) i j) (swap N i j)

theorem project_swap {e:ℂ}(E:e^2=1):
    proj (N:=N) e*swap N=e • proj e:=by
  unfold proj
  simp only [Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,swap_square,smul_add,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have H:e*(1/2*e)=1/2:=by calc _=e^2/2:=by ring
                              _=_:=by rw [E]
  rw [H]
  ring

theorem actual_casimir (h:0<N)(B:TraceBasis N ι){e:ℂ}(E:e^2=1):
    proj e*rawCasimir B=((N:ℂ)-2/(N:ℂ)+e) • proj e:=by
  rw [raw_casimir h B,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,project_swap E,add_smul]
#print axioms actual_casimir
end AdS5CFT4.Localization.TwoTensorRep
