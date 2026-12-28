import AdS5CFT4.Perturbative.XYBilocalSites

/-! Explicit ordering effect of exchanging adjacent
positions in the actual finite chain. Every ordered
pair except the neighboring pair keeps its ordering,
which is the precise reason for cancellation of
all nonlocal terms in the level-one boundary
commutator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XYBilocal
open Finset Equiv Equiv.Perm
open scoped Classical
variable {n:ℕ}

private theorem adjacent_nat_order {l r i j:ℕ}(A:l+1=r)
    (D:¬(i=l ∧ j=r))(E:¬(i=r ∧ j=l)):
    (if i=l then r else if i=r then l else i) <
      (if j=l then r else if j=r then l else j)↔i<j:=by
  split_ifs <;>omega

private theorem swap_val_local (l r i:Fin n):
    (Equiv.swap l r i).val=if i.val=l.val then r.val else if i.val=r.val then l.val else i.val:=by
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;>rfl

theorem adjacent_order_same {l r:Fin n}(A:l.val+1=r.val)(i j:Fin n)
    (D:¬(i=l ∧ j=r))(E:¬(i=r ∧ j=l)):
    (Equiv.swap l r i<Equiv.swap l r j)↔i<j:=by
  simp only [Fin.lt_def,swap_val_local]
  apply adjacent_nat_order A
  · simpa only [←Fin.ext_iff] using D
  · simpa only [←Fin.ext_iff] using E

def Q(n:ℕ):Op n:=∑i:Fin n,∑j:Fin n,if i<j then B i j else 0

def transformedQ(l r:Fin n):Op n:=
  ∑i:Fin n,∑j:Fin n,if i<j then B (Equiv.swap l r i) (Equiv.swap l r j) else 0

theorem actual_Q_reindex(l r:Fin n):
    transformedQ l r=∑i:Fin n,∑j:Fin n,
      if Equiv.swap l r i<Equiv.swap l r j then B i j else 0:=by
  let p:=Equiv.swap l r
  let F(i j:Fin n):Op n:=if p i<p j then B i j else 0
  calc
    transformedQ l r=∑i:Fin n,∑j:Fin n,F (p i) (p j):=by
      unfold transformedQ
      simp [F,p]
    _=∑i:Fin n,∑j:Fin n,F i j:=by
      have E(i:Fin n):(∑j:Fin n,F (p i) (p j))=∑j:Fin n,F (p i) j:=
        Equiv.sum_comp p _
      simp_rw [E]
      exact Equiv.sum_comp p (fun i:Fin n=>∑j:Fin n,F i j)
    _=_:=rfl

theorem local_pair_difference {l r:Fin n}(A:l.val+1=r.val)(i j:Fin n):
    (if Equiv.swap l r i<Equiv.swap l r j then B i j else 0)-
      (if i<j then B i j else 0)=
      (if i=l ∧ j=r then -B l r else 0)+(if i=r ∧ j=l then B r l else 0):=by
  have H:l<r:=by change l.val<r.val;omega
  have K:r≠l:=ne_of_gt H
  by_cases E:i=l ∧ j=r
  · rcases E with ⟨E,F⟩
    subst i;subst j
    simp [Equiv.swap_apply_left,Equiv.swap_apply_right,H,not_lt_of_ge H.le,K,K.symm]
  · by_cases F:i=r ∧ j=l
    · rcases F with ⟨F,G⟩
      subst i;subst j
      simp [Equiv.swap_apply_left,Equiv.swap_apply_right,H,not_lt_of_ge H.le,K,K.symm]
    · have R:=adjacent_order_same A i j E F
      by_cases V:i<j
      · rw [if_pos V,if_pos (R.mpr V),if_neg E,if_neg F,sub_self,add_zero]
      · rw [if_neg V,if_neg (fun W=>V (R.mp W)),if_neg E,if_neg F,sub_zero,add_zero]

theorem adjacent_Q_transform {l r:Fin n}(A:l.val+1=r.val):
    transformedQ l r=Q n-(2:ℂ) • B l r:=by
  have H:transformedQ l r-Q n=-(2:ℂ) • B l r:=by
    rw [actual_Q_reindex,Q,←sum_sub_distrib]
    simp_rw [←sum_sub_distrib,local_pair_difference A,sum_add_distrib]
    simp only [ite_and,sum_ite_eq',mem_univ,if_true,sum_ite_irrel,sum_const_zero,
      B_anti l r]
    apply LinearMap.ext
    intro f
    funext w
    change -(B l r f w)+ -(B l r f w)=(-2:ℂ)*B l r f w
    ring
  calc
    _=(transformedQ l r-Q n)+Q n:=by abel
    _=_:=by
      rw [H]
      apply LinearMap.ext
      intro f
      funext w
      change (-2:ℂ)*B l r f w+Q n f w=Q n f w-2*B l r f w
      ring

theorem actual_PQ_transform(l r:Fin n):
    P l r*Q n=transformedQ l r*P l r:=by
  unfold Q transformedQ P
  simp_rw [mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul,perm_B]

theorem local_boundary {l r:Fin n}(A:l.val+1=r.val):
    (1-P l r)*Q n-Q n*(1-P l r)=Z l-Z r:=by
  calc
    _=Q n*P l r-P l r*Q n:=by rw [sub_mul,mul_sub,one_mul,mul_one];abel
    _=(2:ℂ) • (B l r*P l r):=by
      rw [actual_PQ_transform,adjacent_Q_transform A,sub_mul,smul_mul_assoc]
      abel
    _=_:=by rw [B_square_read,smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]

#print axioms adjacent_order_same
#print axioms local_boundary
end AdS5CFT4.Perturbative.XYBilocal
