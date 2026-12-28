import AdS5CFT4.Perturbative.DefectMPSQ3Local
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Group.Fin.Basic

/-! Global finite cyclic chain: match the literal
P operators acting on finite wavefunctions to the
three-site traced color products. Rotate across the
seam using a positive-length word, and obtain an
exact global zero by a finite cyclic reindexing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectMPS
open Matrix Equiv Equiv.Perm Finset XYBilocal
open AdS5CFT4.Localization.RankJumpNahm
open scoped BigOperators
variable {n:ℕ}

def mpsState(k n:ℕ):State (n+3):=fun f=>mps k (List.ofFn f)
def bondWord(k:ℕ):Word→ℂ
  | a::b::tail=>(insertion k a b*chainProduct k tail).trace
  | _=>0
def bondState(k n:ℕ):State (n+3):=fun f=>bondWord k (List.ofFn f)

theorem chain_append(k:ℕ)(u v:Word):
    chainProduct k (u++v)=chainProduct k u*chainProduct k v:=by
  simp [chainProduct,List.map_append,List.prod_append]

theorem rotate_word(f:Config (n+3)):
    List.ofFn (f∘finRotate (n+3))=List.ofFn (fun j:Fin (n+2)=>f j.succ)++[f 0]:=by
  rw [List.ofFn_succ']
  have R(j:Fin (n+2)):finRotate (n+3) j.castSucc=j.succ:=by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (by intro H;have A:=congrArg Fin.val H;simp at A;omega)]
    rfl
  simp_rw [Function.comp_apply,R,finRotate_last,List.concat_eq_append]

theorem mps_rotation(k:ℕ)(f:Config (n+3)):mpsState k n (f∘finRotate (n+3))=mpsState k n f:=by
  unfold mpsState mps
  have E:List.ofFn f=f 0::List.ofFn (fun j:Fin (n+2)=>f j.succ):=List.ofFn_succ
  rw [rotate_word,E,chain_append]
  change (chainProduct k (List.ofFn (fun j:Fin (n+2)=>f j.succ))*((generator k (f 0))*1)).trace=
     (generator k (f 0)*chainProduct k (List.ofFn (fun j:Fin (n+2)=>f j.succ))).trace
  rw [mul_one,Matrix.trace_mul_comm]

def tailWord(f:Config (n+3)):Word:=List.ofFn (fun j:Fin n=>f j.succ.succ.succ)
theorem word_three(f:Config (n+3)):
    List.ofFn f=f 0::f 1::f 2::tailWord f:=by
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ]
  rfl

theorem rotated_three(f:Config (n+3)):
    List.ofFn (f∘finRotate (n+3))=f 1::f 2::(tailWord f++[f 0]):=by
  rw [rotate_word,List.ofFn_succ,List.ofFn_succ]
  rfl

/-- Orientation of the conventional odd charge is
immaterial for its nullspace. Use [P₂₃,P₁₂]. -/
def local3(i j l:Fin (n+3)):Op (n+3):=P j l*P i j-P i j*P j l

theorem swapped_three(f:Config (n+3)):
    List.ofFn (f∘(Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin (n+3))))=
      f 2::f 0::f 1::tailWord f:=by
  rw [word_three]
  have K(k:Fin n): (k.succ.succ.succ:Fin (n+3))≠0 ∧
      (k.succ.succ.succ:Fin (n+3))≠1 ∧ (k.succ.succ.succ:Fin (n+3))≠2:=by
    have V:(2:Fin (n+3)).val=2:=Nat.mod_eq_of_lt (show 2<n+3 by omega)
    have U:(1:Fin (n+3)).val=1:=Nat.mod_eq_of_lt (show 1<n+3 by omega)
    simp only [ne_eq,Fin.ext_iff,Fin.val_succ,Fin.val_zero,U,V]
    omega
  have E:tailWord (f∘(Equiv.swap 1 2*Equiv.swap 0 1 : Equiv.Perm (Fin (n+3))))=tailWord f:=by
    unfold tailWord
    apply congrArg List.ofFn
    funext j
    rcases K j with ⟨A,B,C⟩
    simp [Function.comp_apply,Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne,A,B,C]
  rw [E]
  have V:(2:Fin (n+3)).val=2:=Nat.mod_eq_of_lt (show 2<n+3 by omega)
  have U:(1:Fin (n+3)).val=1:=Nat.mod_eq_of_lt (show 1<n+3 by omega)
  have A:(0:Fin (n+3))≠1:=by simp [Fin.ext_iff,U]
  have B:(0:Fin (n+3))≠2:=by
    intro h
    have H:=congrArg Fin.val h
    change 0=(2:Fin (n+3)).val at H
    rw [V] at H
    omega
  have C:(1:Fin (n+3))≠2:=by
    intro h
    have H:=congrArg Fin.val h
    rw [U,V] at H
    omega
  simp [Function.comp_apply,Perm.mul_apply,swap_apply_def,A,B,C,Ne.symm A,Ne.symm B,Ne.symm C]

theorem swapped_three_reverse(f:Config (n+3)):
    List.ofFn (f∘(Equiv.swap 0 1*Equiv.swap 1 2 : Equiv.Perm (Fin (n+3))))=
      f 1::f 2::f 0::tailWord f:=by
  rw [word_three]
  have K(k:Fin n): (k.succ.succ.succ:Fin (n+3))≠0 ∧
      (k.succ.succ.succ:Fin (n+3))≠1 ∧ (k.succ.succ.succ:Fin (n+3))≠2:=by
    have V:(2:Fin (n+3)).val=2:=Nat.mod_eq_of_lt (show 2<n+3 by omega)
    have U:(1:Fin (n+3)).val=1:=Nat.mod_eq_of_lt (show 1<n+3 by omega)
    simp only [ne_eq,Fin.ext_iff,Fin.val_succ,Fin.val_zero,U,V]
    omega
  have E:tailWord (f∘(Equiv.swap 0 1*Equiv.swap 1 2 : Equiv.Perm (Fin (n+3))))=tailWord f:=by
    unfold tailWord
    apply congrArg List.ofFn
    funext j
    rcases K j with ⟨A,B,C⟩
    simp [Function.comp_apply,Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne,A,B,C]
  rw [E]
  have V:(2:Fin (n+3)).val=2:=Nat.mod_eq_of_lt (show 2<n+3 by omega)
  have U:(1:Fin (n+3)).val=1:=Nat.mod_eq_of_lt (show 1<n+3 by omega)
  have A:(0:Fin (n+3))≠1:=by simp [Fin.ext_iff,U]
  have B:(0:Fin (n+3))≠2:=by
    intro h
    have H:=congrArg Fin.val h
    change 0=(2:Fin (n+3)).val at H
    rw [V] at H
    omega
  have C:(1:Fin (n+3))≠2:=by
    intro h
    have H:=congrArg Fin.val h
    rw [U,V] at H
    omega
  simp [Function.comp_apply,Perm.mul_apply,swap_apply_def,A,B,C,Ne.symm A,Ne.symm B,Ne.symm C]

theorem actual_local_zero_read(k:ℕ)(f:Config (n+3)):
    local3 0 1 2 (mpsState k n) f=bondState k n f-bondState k n (f∘finRotate (n+3)):=by
  unfold local3 P
  rw [permOp_mul,permOp_mul]
  change mps k (List.ofFn (f∘(Equiv.swap 1 2*Equiv.swap 0 1 : Equiv.Perm (Fin (n+3)))))-
    mps k (List.ofFn (f∘(Equiv.swap 0 1*Equiv.swap 1 2 : Equiv.Perm (Fin (n+3)))))=
    bondWord k (List.ofFn f)-bondWord k (List.ofFn (f∘finRotate (n+3)))
  rw [swapped_three,swapped_three_reverse,word_three,rotated_three,local_traced]
  simp [bondWord,chain_append,chainProduct,mul_assoc]

#print axioms mps_rotation
#print axioms actual_local_zero_read
end AdS5CFT4.Perturbative.DefectMPS
