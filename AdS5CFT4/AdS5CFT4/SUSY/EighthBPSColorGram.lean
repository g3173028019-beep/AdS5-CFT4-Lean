import AdS5CFT4.SUSY.MultiSymTraceDictionary
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Selected degree-six, three-complex-scalar trace determinant on
the reduced commuting SU(N) branch. The 3x3 holomorphic Gram is
bilinear (NOT Hermitian); it is literally Tr(Z_i Z_j). This rank
obstruction is not a statement on arbitrary noncommuting matrices. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.EighthBPS

abbrev Config(N:ℕ):Type:=Matrix (Fin N) (Fin 3) ℂ
def diagField{N:ℕ}(z:Config N)(j:Fin 3):Matrix (Fin N) (Fin N) ℂ:=Matrix.diagonal (fun i=>z i j)
def gram{N:ℕ}(z:Config N):Matrix (Fin 3) (Fin 3) ℂ:=zᵀ*z
def sixTrace{N:ℕ}(z:Config N):ℂ:=(gram z).det

theorem true_trace{N:ℕ}(z:Config N)(i j:Fin 3):
 gram z i j=(diagField z i*diagField z j).trace:=by
 simp [gram,diagField,Matrix.mul_apply,Matrix.trace,Matrix.diagonal_mul_diagonal]

def relativeRows{n:ℕ}(x:Config n):Config (n+1):=fun i j=>
 Fin.lastCases (-∑k:Fin n,x k j) (fun k=>x k j) i

def traceZero{N:ℕ}(z:Config N):Prop:=∀j:Fin 3,∑i:Fin N,z i j=0
theorem actual_traceless{n:ℕ}(x:Config n):traceZero (relativeRows x):=by
 intro j
 rw [Fin.sum_univ_castSucc]
 simp [relativeRows]

theorem all_relative{n:ℕ}(z:Config (n+1))(h:traceZero z):
 z=relativeRows (fun i:Fin n=>z i.castSucc):=by
 ext i j
 refine Fin.lastCases ?_ (fun k=>?_) i
 · have H:=h j
   rw [Fin.sum_univ_castSucc] at H
   simpa [relativeRows] using eq_neg_of_add_eq_zero_right H
 · simp [relativeRows]

def rowInsert(n:ℕ):Matrix (Fin (n+1)) (Fin n) ℂ:=fun i j=>
 Fin.lastCases (-1) (fun k=>if k=j then 1 else 0) i

theorem actual_factor{n:ℕ}(x:Config n):
 relativeRows x=rowInsert n*x:=by
 ext i j
 refine Fin.lastCases ?_ (fun k=>?_) i
 · simp [relativeRows,rowInsert,Matrix.mul_apply,Finset.sum_neg_distrib]
 · simp [relativeRows,rowInsert,Matrix.mul_apply]

theorem rank_bound{n:ℕ}(x:Config n):(gram (relativeRows x)).rank≤n:=by
 unfold gram
 rw [actual_factor]
 have H:=Matrix.rank_mul_le_right ((rowInsert n*x)ᵀ) (rowInsert n*x)
 have E:=Matrix.rank_mul_le_left (rowInsert n) x
 have J:=Matrix.rank_le_card_width (rowInsert n)
 exact H.trans (E.trans (by simpa using J))

theorem rank_null{n:ℕ}(hn:n<3)(z:Config (n+1))(h:traceZero z):sixTrace z=0:=by
 rw [all_relative z h]
 by_contra H
 have E:=Matrix.rank_of_det_ne_zero H
 have B:=rank_bound (fun i:Fin n=>z i.castSucc)
 rw [E,Fintype.card_fin] at B
 omega

theorem flavor_action{N:ℕ}(z:Config N)(g:Matrix (Fin 3) (Fin 3) ℂ):
 sixTrace (z*g)=g.det^2*sixTrace z:=by
 unfold sixTrace gram
 rw [Matrix.transpose_mul,Matrix.mul_assoc gᵀ zᵀ (z*g),←Matrix.mul_assoc zᵀ z g,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
 ring

#print axioms true_trace
#print axioms rank_null
#print axioms flavor_action
end AdS5CFT4.SUSY.EighthBPS
