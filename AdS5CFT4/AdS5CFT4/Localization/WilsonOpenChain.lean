import Mathlib
/-! The actual one-impurity flavor Hamiltonian of the transverse
SU(2) scalar insertions on the half-BPS Wilson line. The planar
one-loop coefficient λ/(8π²) and the cancellation of boundary
self-energy graphs are the physical inputs of Drukker–Kawamoto
hep-th/0604124 Eq.(3.6–15). The operator is the sum over genuine
adjacent permutations, not the path Laplace formula as a premise.
Length n+1, no cyclic trace seam. -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.WilsonOpen

def edge{n:ℕ}(b:Fin n):Equiv.Perm (Fin (n+1)):=Equiv.swap b.castSucc b.succ
def ham{n:ℕ}(v:Fin (n+1)→ℝ)(i:Fin (n+1)):ℝ:=∑ b:Fin n,(v i-v (edge b i))
def lift(n:ℕ)(w:ℤ→ℝ)(i:Fin (n+1)):ℝ:=w (i.val:ℤ)

theorem justEdge{n:ℕ}(w:ℤ→ℝ)(i:Fin (n+1))(b:Fin n):
    lift n w i-lift n w (edge b i)=
    (if b.val=i.val then w (i.val:ℤ)-w ((i.val:ℤ)+1) else 0)+
    (if b.val+1=i.val then w (i.val:ℤ)-w ((i.val:ℤ)-1) else 0):=by
  by_cases A:b.val=i.val
  · have E:i=b.castSucc:=Fin.ext A.symm
    have B:¬b.val+1=i.val:=by omega
    rw [if_pos A,if_neg B,add_zero,edge,E,Equiv.swap_apply_left]
    simp [lift]
  · by_cases B:b.val+1=i.val
    · have E:i=b.succ:=Fin.ext B.symm
      rw [if_neg A,if_pos B,zero_add,edge,E,Equiv.swap_apply_right]
      simp [lift]
    · have E:i≠b.castSucc:=fun e=>A (congrArg Fin.val e).symm
      have F:i≠b.succ:=fun e=>B (congrArg Fin.val e).symm
      rw [if_neg A,if_neg B,edge,Equiv.swap_apply_of_ne_of_ne E F]
      ring

theorem rightSum{n:ℕ}(w:ℤ→ℝ)(i:Fin (n+1)):
    (∑b:Fin n,if b.val=i.val then w (i.val:ℤ)-w ((i.val:ℤ)+1) else 0)=
    if i.val < n then w (i.val:ℤ)-w ((i.val:ℤ)+1) else 0:=by
  by_cases H:i.val < n
  · rw [if_pos H,Finset.sum_eq_single (⟨i.val,H⟩:Fin n)]
    · simp
    · intro b _ Neq
      have E:b.val≠i.val:=fun e=>Neq (Fin.ext e)
      simp [E]
    · simp
  · rw [if_neg H]
    apply Finset.sum_eq_zero
    intro b _
    have E:b.val≠i.val:=fun e=>H (e ▸ b.isLt)
    simp [E]

theorem leftSum{n:ℕ}(w:ℤ→ℝ)(i:Fin (n+1)):
    (∑b:Fin n,if b.val+1=i.val then w (i.val:ℤ)-w ((i.val:ℤ)-1) else 0)=
    if 0 < i.val then w (i.val:ℤ)-w ((i.val:ℤ)-1) else 0:=by
  by_cases H:0 < i.val
  · let b : Fin n:=⟨i.val-1,by have:=i.isLt;omega⟩
    have B:b.val+1=i.val:=by dsimp [b];omega
    rw [if_pos H,Finset.sum_eq_single b]
    · rw [if_pos B]
    · intro c _ Neq
      have E:c.val+1≠i.val:=fun e=>Neq (Fin.ext (by omega))
      simp [E]
    · simp
  · rw [if_neg H]
    apply Finset.sum_eq_zero
    intro b _
    have E:b.val+1≠i.val:=by omega
    simp [E]

theorem actual_path(n:ℕ)(w:ℤ→ℝ)(i:Fin (n+1)):
    ham (lift n w) i=
      (if i.val < n then w (i.val:ℤ)-w ((i.val:ℤ)+1) else 0)+
      (if 0 < i.val then w (i.val:ℤ)-w ((i.val:ℤ)-1) else 0):=by
  unfold ham
  simp_rw [justEdge,Finset.sum_add_distrib,rightSum,leftSum]

theorem right_boundary(n:ℕ)(w:ℤ→ℝ)(N:0<n):
    ham (lift n w) (Fin.last n)=w (n:ℤ)-w ((n:ℤ)-1):=by
  rw [actual_path]
  simp [N]
theorem left_boundary(n:ℕ)(w:ℤ→ℝ)(N:0<n):
    ham (lift n w) 0=w 0-w 1:=by
  rw [actual_path]
  simp [N]

/-- Pairing with the reverse word is the planar diagonal tree
Gram after stripping its positive common propagator. -/
def pair{n:ℕ}(v u:Fin (n+1)→ℝ):ℝ:=∑ i,(v i*u i)
theorem edge_symm{n:ℕ}(b:Fin n)(v u:Fin (n+1)→ℝ):
    (∑i,v (edge b i)*u i)=∑i,v i*u (edge b i):=by
  apply Fintype.sum_equiv (edge b) _ _
  intro i
  have H:edge b (edge b i)=i:=by unfold edge;simp
  rw [H]
theorem ham_symmetric{n:ℕ}(v u:Fin (n+1)→ℝ):
    pair (ham v) u=pair v (ham u):=by
  unfold pair ham
  simp_rw [sum_mul,mul_sum]
  calc
    _=(∑ b:Fin n,∑ i:Fin (n+1),(v i-v (edge b i))*u i):=Finset.sum_comm
    _=(∑ b:Fin n,∑ i:Fin (n+1),v i*(u i-u (edge b i))):=by
       apply Finset.sum_congr rfl
       intro b _
       simp_rw [sub_mul,mul_sub,sum_sub_distrib]
       rw [edge_symm]
    _=_:=Finset.sum_comm

#print axioms actual_path
#print axioms ham_symmetric
end AdS5CFT4.Localization.WilsonOpen
