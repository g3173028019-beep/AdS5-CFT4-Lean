import AdS5CFT4.Localization.RankJumpMPGram
import AdS5CFT4.Localization.RankJumpUndampedLimit
/-! Actual finite-color normalization of the undamped rank-jump
Weyl ensemble. Every determinant monomial is integrated over the
real Lebesgue Cartan, using only its independently derived Gram.
-/
noncomputable section
open Polynomial Finset Matrix MeasureTheory
open scoped Matrix BigOperators
namespace AdS5CFT4.Localization.RankJumpMP
open RankJumpShifted

def source(N:ℕ)(odd:Bool)(m:ℕ)(p:Fin N → ℝ[X]):ℝ:=
  ∫x:cartan N,weylWeight x*(∏i:Fin N,(p i).eval (x i))*matrixWeight odd m 1 x

theorem monic_det{N:ℕ}(d:ℕ)(x:cartan N):
    (Matrix.vandermonde x).det=∑p:Equiv.Perm (Fin N),eps p*∏i,(P d (p i)).eval (x i):=by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun j:Fin N=>P d j.val) (fun j=>degree d j.val) (fun j=>monic d j.val),
    ←Matrix.det_transpose,Matrix.det_apply']
  rfl

def term{N:ℕ}(odd:Bool)(m:ℕ)(p q:Equiv.Perm (Fin N))(f:Fin N → ℝ[X])(x:cartan N):ℝ:=
  eps p*eps q*∏i,((P (exponent odd m) (p i)).eval (x i)*
    (P (exponent odd m) (q i)).eval (x i)*(f i).eval (x i)*oneWeight odd m (x i))

theorem expand{N:ℕ}(odd:Bool)(m:ℕ)(f:Fin N → ℝ[X])(x:cartan N):
    weylWeight x*(∏i,(f i).eval (x i))*matrixWeight odd m 1 x=
      ∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),term odd m p q f x:=by
  unfold weylWeight matrixWeight term
  rw [pow_two,monic_det (exponent odd m)]
  simp_rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro p _
  simp_rw [sum_mul]
  apply sum_congr rfl
  intro q _
  simp only [one_mul,prod_mul_distrib]
  ring

theorem term_I{N:ℕ}(odd:Bool)(m:ℕ)(p q:Equiv.Perm (Fin N))(f:Fin N → ℝ[X]):
    Integrable (term odd m p q f):=by
  rw [volume_pi]
  unfold term
  apply Integrable.const_mul
  apply Integrable.fintype_prod (f:=fun i:Fin N=>fun z:ℝ=>
    (P (exponent odd m) (p i)).eval z*(P (exponent odd m) (q i)).eval z*(f i).eval z*oneWeight odd m z)
  intro i
  simpa only [eval_mul] using polynomial_I odd m (P (exponent odd m) (p i)*P (exponent odd m) (q i)*f i)

theorem actual_source(N:ℕ)(odd:Bool)(m:ℕ)(f:Fin N → ℝ[X]):
    source N odd m f=∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),eps p*eps q*
      ∏i,measured odd m (P (exponent odd m) (p i)*P (exponent odd m) (q i)*f i):=by
  unfold source
  simp_rw [expand]
  rw [integral_finsetSum _ (fun p _=>integrable_finsetSum _ (fun q _=>term_I odd m p q f))]
  apply sum_congr rfl;intro p _
  rw [integral_finsetSum _ (fun q _=>term_I odd m p q f)]
  apply sum_congr rfl;intro q _
  unfold term
  rw [integral_const_mul,volume_pi]
  congr 1
  simpa only [measured,eval_mul] using
    (integral_fin_nat_prod_eq_prod (μ:=fun _:Fin N=>(volume:Measure ℝ))
      (fun i:Fin N=>fun z:ℝ=>(P (exponent odd m) (p i)).eval z*
        (P (exponent odd m) (q i)).eval z*(f i).eval z*oneWeight odd m z))

def normProduct(N:ℕ)(odd:Bool)(m:ℕ):ℝ:=∏i:Fin N,norm odd m i.val

theorem normProduct_pos(N:ℕ)(odd:Bool)(m:ℕ):0<normProduct N odd m:=by
  apply prod_pos
  intro i _
  exact norm_pos odd m i

theorem eps_self{N:ℕ}(p:Equiv.Perm (Fin N)):eps p*eps p=1:=by
  exact_mod_cast Int.isUnit_mul_self p.sign.isUnit

theorem partition_exact(N:ℕ)(odd:Bool)(m:ℕ):
    source N odd m (fun _=>1)=(N.factorial:ℝ)*normProduct N odd m:=by
  rw [actual_source]
  have row(p:Equiv.Perm (Fin N)):
      (∑q:Equiv.Perm (Fin N),eps p*eps q*
        ∏i,measured odd m (P (exponent odd m) (p i)*P (exponent odd m) (q i)*1))=
        normProduct N odd m:=by
    rw [sum_eq_single p]
    · simp only [mul_one,gram_norm,eps_self,one_mul]
      exact Equiv.prod_comp p (fun i:Fin N=>norm odd m i)
    · intro q _ Q
      obtain ⟨i,I⟩:∃i,p i ≠ q i:=by by_contra! F;exact Q (Equiv.ext F).symm
      have E:(∏i,measured odd m (P (exponent odd m) (p i)*P (exponent odd m) (q i)*1))=0:=by
        apply prod_eq_zero (mem_univ i)
        simp [gram_zero odd m _ _ (Fin.val_ne_of_ne I)]
      rw [E,mul_zero]
    · simp
  simp only [row,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem actual_partition(N:ℕ)(odd:Bool)(m:ℕ):
    regulated (N:=N) odd m 1 0=(N.factorial:ℝ)*normProduct N odd m:=by
  rw [←partition_exact]
  unfold regulated raw regulator source
  simp

#print axioms actual_source
#print axioms actual_partition
end AdS5CFT4.Localization.RankJumpMP
