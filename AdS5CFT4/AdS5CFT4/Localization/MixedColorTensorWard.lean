import AdS5CFT4.Localization.MixedColorCasimir
import Mathlib.LinearAlgebra.Multilinear.Basic
/-! # Two active color legs of arbitrary symmetric invariant trace tensors
Work with multilinear forms on actual complex color matrices. The
metric contractions use dual matrix units for 2 Tr, including the
literal center removal. The diagonal leg Casimir and total Ward
identity imply the all-charge pair coefficient, not a finite-rank fit.
-/
noncomputable section
open Complex Finset Matrix
namespace AdS5CFT4.Localization.MixedColor

abbrev Tensor(N:ℕ)(ι:Type*):=(ι→M N) →ₘₗ[ℂ] ℂ
def modify{N:ℕ}{ι:Type*}[DecidableEq ι](A:M N)(k:ι)(v:ι→M N):ι→M N:=
  Function.update v k (br A (v k))

structure Form(N:ℕ)(ι:Type*)[Fintype ι][DecidableEq ι] where
  read : Tensor N ι
  symm : ∀(e:Equiv.Perm ι)(v:ι→M N),read (v ∘ e)=read v
  gauge : ∀A:M N,∀v:ι→M N,(∑k:ι,read (modify A k v))=0
  neutral : ∀v:ι→M N,∀k:ι,read (Function.update v k 1)=0

variable{ι:Type*}[Fintype ι][DecidableEq ι]{N:ℕ}

def direct(v:ι→UnitIndex N):ι→M N:=fun k↦unit (v k)
def mirrored(v:ι→UnitIndex N):ι→M N:=fun k↦unit (dual (v k))

def paired(F G:Form N ι):ℂ:=∑v:ι→UnitIndex N,F.read (direct v)*G.read (mirrored v)
def pairColor(F G:Form N ι)(k l:ι):ℂ:=
  ∑g:UnitIndex N,∑v:ι→UnitIndex N,
    F.read (direct v)*G.read (modify (unit (dual g)) l (modify (unit g) k (mirrored v)))

theorem modify_comp(A:M N)(k:ι)(v:ι→M N)(e:Equiv.Perm ι):
    modify A k (v ∘ e)=(modify A (e k) v) ∘ e:=by
  funext j
  by_cases H:j=k
  · subst j
    simp [modify,Function.comp_def]
  · have J:e j≠e k:=fun h↦H (e.injective h)
    simp [modify,Function.comp_def,H,J]

theorem modify_twice(A B:M N)(k:ι)(v:ι→M N):
    modify B k (modify A k v)=Function.update v k (br B (br A (v k))) :=by
  simp [modify,Function.update_idem]

theorem diagonal_read(G:Form N ι)(v:ι→M N)(k:ι):
    ∑g:UnitIndex N,G.read (modify (unit (dual g)) k (modify (unit g) k v))=
      (2*(N:ℂ))*G.read v:=by
  simp_rw [modify_twice]
  rw [←G.read.map_update_sum univ k (fun g:UnitIndex N↦br (unit (dual g)) (br (unit g) (v k))) v,
    actual_reversed_double,G.read.map_update_sub,G.read.map_update_smul,G.read.map_update_smul,
    Function.update_eq_self,G.neutral,smul_eq_mul,smul_eq_mul,mul_zero,sub_zero,RingHom.id_apply]

theorem diagonal_pair(F G:Form N ι)(k:ι):
    pairColor F G k k=(2*(N:ℂ))*paired F G:=by
  unfold pairColor paired
  rw [sum_comm]
  simp_rw [←mul_sum,diagonal_read]
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  ring

theorem total_pair(F G:Form N ι)(k:ι):∑l:ι,pairColor F G k l=0:=by
  unfold pairColor
  rw [sum_comm]
  apply sum_eq_zero
  intro g _
  rw [sum_comm]
  apply sum_eq_zero
  intro v _
  rw [←mul_sum,G.gauge,mul_zero]

def reindex(e:Equiv.Perm ι):(ι→UnitIndex N)≃(ι→UnitIndex N) where
  toFun v:=v ∘ e
  invFun v:=v ∘ e.symm
  left_inv v:=funext (fun i↦by simp [Function.comp_def])
  right_inv v:=funext (fun i↦by simp [Function.comp_def])

theorem simultaneous_permute(F G:Form N ι)(k l:ι)(e:Equiv.Perm ι):
    pairColor F G k l=pairColor F G (e k) (e l):=by
  unfold pairColor
  apply sum_congr rfl
  intro g _
  rw [←Equiv.sum_comp (reindex e)
    (fun v:ι→UnitIndex N↦F.read (direct v)*G.read (modify (unit (dual g)) l (modify (unit g) k (mirrored v))))]
  apply sum_congr rfl
  intro v _
  change F.read (direct (v ∘ e))*G.read (modify (unit (dual g)) l (modify (unit g) k (mirrored (v ∘ e))))=_
  change F.read (direct v ∘ e)*G.read (modify (unit (dual g)) l (modify (unit g) k (mirrored v ∘ e)))=_
  rw [F.symm,modify_comp,modify_comp,G.symm]

theorem off_diagonal_equal(F G:Form N ι)(k l j:ι)(L:k≠l)(J:k≠j):
    pairColor F G k l=pairColor F G k j:=by
  have H:=simultaneous_permute F G k l (Equiv.swap l j)
  simpa [Equiv.swap_apply_of_ne_of_ne L J] using H

theorem raw_pair_identity(F G:Form N ι){k l:ι}(KL:k≠l):
    (((Fintype.card ι-1:ℕ):ℂ))*pairColor F G k l=-(2*(N:ℂ))*paired F G:=by
  have H:=total_pair F G k
  rw [←sum_erase_add univ (fun j↦pairColor F G k j) (mem_univ k),diagonal_pair] at H
  have E:(∑j∈univ.erase k,pairColor F G k j)=∑_j∈univ.erase k,pairColor F G k l:=by
    apply sum_congr rfl
    intro j J
    exact off_diagonal_equal F G k j l (mem_erase.mp J).1.symm KL
  rw [E,sum_const,card_erase_of_mem (mem_univ k),card_univ,nsmul_eq_mul] at H
  linear_combination H

/-- Dual matrix unit in each external color slot has coefficient 1/2.
The extra factor −1/2 is the active f-f contraction: i²=-1 from
Hermitian-generator commutators and another dual color metric. -/
def innerColor(F G:Form N ι):ℂ:=(1/2:ℂ)^(Fintype.card ι)*paired F G
def H1(F G:Form N ι)(k l:ι):ℂ:= -(1/2:ℂ)^((Fintype.card ι)+1)*pairColor F G k l

theorem original_pair_Casimir(F G:Form N ι){k l:ι}(KL:k≠l):
    (((Fintype.card ι-1:ℕ):ℂ))*H1 F G k l=(N:ℂ)*innerColor F G:=by
  unfold H1 innerColor
  rw [pow_succ]
  linear_combination (-(1/2:ℂ)^(Fintype.card ι)*(1/2:ℂ))*raw_pair_identity F G KL

#print axioms original_pair_Casimir
end AdS5CFT4.Localization.MixedColor
