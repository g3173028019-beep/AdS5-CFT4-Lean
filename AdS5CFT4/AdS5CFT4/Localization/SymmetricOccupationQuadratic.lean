import AdS5CFT4.Localization.SymmetricOccupationMixed
/-! # Exact all-colour quadratic character contraction
The actual occupation moments of the finite Symᵏ alphabet give
a diagonal-plus-rank-one covariance, pointwise for arbitrary real
colour sources. On the physical tracefree Cartan it reduces to
the squared Euclidean radius times the independently counted
dimension coefficient k(N+k)/(N(N+1)). No Weyl-density or matrix
integration is used in this purely finite combinatorial step.
-/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.SymmetricOccupationQuadratic
open SymmetricCharacter SymmetricOccupationDiagonal SymmetricOccupationMixed

def A(N k:ℕ):ℝ:=dim (N+1) (k-1)
def B(N k:ℕ):ℝ:=dim (N+2) (k-2)

theorem binomial_two_identity(m:ℕ):m^2=m+2*m.choose 2:=by
  have H:=Nat.choose_succ_right_eq m 1
  simp only [Nat.choose_one_right] at H
  cases m with
  | zero=>norm_num
  | succ m=>
    simp only [Nat.succ_eq_add_one,show 1+1=2 by decide,Nat.add_sub_cancel] at H ⊢
    calc _=(m+1)+(m+1)*m:=by ring
         _=_:=by rw [←H,Nat.mul_comm 2]

theorem diagonal_real {N k:ℕ}(i:Fin N)(K:2≤k):
    (∑p:Sym (Fin N) k,(p.val.count i:ℝ)^2)=A N k+2*B N k:=by
  have H:(∑p:Sym (Fin N) k,(p.val.count i)^2)=dim (N+1) (k-1)+2*dim (N+2) (k-2):=by
    simp_rw [binomial_two_identity]
    rw [sum_add_distrib,←mul_sum,first_exact i (by omega),choose_exact i K]
  unfold A B
  exact_mod_cast H

theorem cross_real {N k:ℕ}(i j:Fin N)(J:i≠j)(K:2≤k):
    (∑p:Sym (Fin N) k,(p.val.count i:ℝ)*(p.val.count j:ℝ))=B N k:=by
  unfold B
  exact_mod_cast mixed_exact i j J K

theorem product_real {N k:ℕ}(i j:Fin N)(K:2≤k):
    (∑p:Sym (Fin N) k,(p.val.count i:ℝ)*(p.val.count j:ℝ))=
      B N k+(if i=j then A N k+B N k else 0):=by
  by_cases J:i=j
  · subst j
    rw [if_pos rfl]
    calc
      _=∑p:Sym (Fin N) k,(p.val.count i:ℝ)^2:=sum_congr rfl (fun _ _ ↦by ring)
      _=_:=by rw [diagonal_real i K];ring
  · rw [if_neg J,add_zero,cross_real i j J K]

def amplitude {N k:ℕ}(p:Sym (Fin N) k)(y:cartan N):ℝ:=
  ∑i:Fin N,(p.val.count i:ℝ)*y i

theorem first_amplitude {N k:ℕ}(K:2≤k)(y:cartan N):
    (∑p:Sym (Fin N) k,amplitude p y)=A N k*∑i,y i:=by
  unfold amplitude
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←sum_mul]
  have H:(∑p:Sym (Fin N) k,(p.val.count i:ℝ))=A N k:=by
    unfold A
    exact_mod_cast first_exact i (by omega)
  rw [H]

theorem amplitude_square_expand {N k:ℕ}(y:cartan N):
    (∑p:Sym (Fin N) k,(amplitude p y)^2)=
      ∑i:Fin N,∑j:Fin N,(y i*y j)*(∑p:Sym (Fin N) k,(p.val.count i:ℝ)*(p.val.count j:ℝ)):=by
  calc
    _=∑p:Sym (Fin N) k,∑i:Fin N,∑j:Fin N,
        (y i*y j)*((p.val.count i:ℝ)*(p.val.count j:ℝ)):=by
      apply sum_congr rfl
      intro p _
      unfold amplitude
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _=∑i:Fin N,∑j:Fin N,∑p:Sym (Fin N) k,(y i*y j)*((p.val.count i:ℝ)*(p.val.count j:ℝ)):=by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _=_:=by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [mul_sum]

theorem quadratic {N k:ℕ}(K:2≤k)(y:cartan N):
    (∑p:Sym (Fin N) k,(amplitude p y)^2)=
      B N k*(∑i,y i)^2+(A N k+B N k)*∑i,(y i)^2:=by
  rw [amplitude_square_expand]
  simp_rw [product_real _ _ K,mul_add,sum_add_distrib]
  have H:(∑i:Fin N,∑j:Fin N,y i*y j*B N k)=B N k*(∑i,y i)^2:=by
    calc
      _=∑i:Fin N,(y i*(∑j:Fin N,y j))*B N k:=by
        apply sum_congr rfl
        intro i _
        rw [←sum_mul,←mul_sum]
      _=_:=by rw [←sum_mul,←sum_mul,pow_two];ring
  have Q(i:Fin N):(∑j:Fin N,y i*y j*(if i=j then A N k+B N k else 0))=(A N k+B N k)*(y i)^2:=by
    rw [sum_eq_single i]
    · rw [if_pos rfl]
      ring
    · intro j _ J
      rw [if_neg (Ne.symm J),mul_zero]
    · simp
  simp_rw [Q]
  rw [H,←mul_sum]

theorem tracefree_quadratic {N k:ℕ}(K:2≤k)(y:cartan N)(Y:(∑i,y i)=0):
    (∑p:Sym (Fin N) k,(amplitude p y)^2)=
      (A N k+B N k)*∑i,(y i)^2:=by rw [quadratic K,Y,zero_pow (by decide : 2≠0),mul_zero,zero_add]

theorem normalized_coefficient {N k:ℕ}(N0:0<N)(K:2≤k):
    (A N k+B N k)/(dim N k:ℝ)=(k:ℝ)*((N:ℝ)+k)/(N*(N+1)):=by
  have P:0<(N:ℝ):=by positivity
  have M:0<(dim N k:ℝ):=by
    rw [dimension]
    exact_mod_cast Nat.choose_pos (by omega : k≤N+k-1)
  have F:(N:ℝ)*A N k=(k:ℝ)*(dim N k:ℝ):=by
    unfold A
    exact_mod_cast first_ratio N0 (by omega : 0<k)
  have S:((N:ℝ)+1)*B N k=((k:ℝ)-1)*A N k:=by
    unfold A B
    have H:=second_ratio N0 K
    have H1:((N:ℝ)+1)*(dim (N+2) (k-2):ℝ)=((k-1:ℕ):ℝ)*(dim (N+1) (k-1):ℝ):=by
      exact_mod_cast H
    rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one] at H1
    exact H1
  field_simp [P.ne',M.ne',show (N:ℝ)+1≠0 by positivity]
  linear_combination ((N:ℝ)+1)*F + (N:ℝ)*S + ((k:ℝ)-1)*F

#print axioms quadratic
#print axioms tracefree_quadratic
#print axioms normalized_coefficient
end AdS5CFT4.Localization.SymmetricOccupationQuadratic
