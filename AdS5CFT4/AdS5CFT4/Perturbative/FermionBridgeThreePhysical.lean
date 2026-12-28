import AdS5CFT4.Perturbative.FermionBridgeTwoOrdered
import AdS5CFT4.Perturbative.FermionBridgePhysical

/-! Full two-block tree-level formula (Caetano–Fleury Eq.2.12–17):
three SU(1|1) trace operators with N2=N1+N3 fermions. The
central Wick wave is read at the actual two disjoint bridge
positions. Both outer waves have the actual reversed positions.
The central phase periodicity is essential for the second
geometric block; no guessed relative exponential phase. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionBridge
open Finset Matrix Function Equiv Equiv.Perm Complex
variable {n m l h:ℕ}

def firstRead(q:Fin n⊕Fin m→ℂ):Matrix (Fin n⊕Fin m) (Fin l) ℂ:=
  fun k j=>q k^((j:ℕ)+1)

def thirdRead(l:ℕ)(q:Fin n⊕Fin m→ℂ):Matrix (Fin n⊕Fin m) (Fin h) ℂ:=
  fun k j=>q k^(l+(j:ℕ)+1)

def fullWick(L:ℕ)(q1:Fin n→ℂ)(q2:Fin n⊕Fin m→ℂ)(q3:Fin m→ℂ):ℂ:=
  ∑ s:SiteSet n l,∑ t:SiteSet m h,
    det (bothRead (firstRead q2) (thirdRead l q2) (sorted s) (sorted t))*
    det ((readB (flipped L q1) (sorted s)).submatrix Fin.revPerm id)*
    det ((readB (flipped h q3) (sorted t)).submatrix Fin.revPerm id)

theorem full_wick_matrix(L:ℕ)(q1:Fin n→ℂ)(q2:Fin n⊕Fin m→ℂ)(q3:Fin m→ℂ):
    fullWick (l:=l) (h:=h) L q1 q2 q3=
      (-1:ℂ)^(n*(n-1)/2)*(-1:ℂ)^(m*(m-1)/2)*
        det (colJoin ((firstRead (l:=l) q2)*(flipped (l:=l) L q1))
          ((thirdRead (h:=h) l q2)*(flipped (l:=h) h q3))):=by
  rw [←both_ordered_det]
  unfold fullWick bothOrdered
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  rw [det_permute,det_permute]
  -- each exact sign written via independently proved reversal formula
  change det (bothRead (firstRead q2) (thirdRead l q2) (sorted s) (sorted t))*
      (signedCoeff Fin.revPerm*det (readB (flipped L q1) (sorted s)))*
      (signedCoeff Fin.revPerm*det (readB (flipped h q3) (sorted t)))=_
  rw [reversal_sign,reversal_sign]
  unfold gradedProduct
  ring

def firstBlock(q1:Fin n→ℂ)(q2:Fin n⊕Fin m→ℂ):Matrix (Fin n⊕Fin m) (Fin n) ℂ:=
  fun j k=>q2 j*∑ t:Fin l,(q2 j/q1 k)^(t:ℕ)
def thirdBlock(q2:Fin n⊕Fin m→ℂ)(q3:Fin m→ℂ):Matrix (Fin n⊕Fin m) (Fin m) ℂ:=
  fun j k=>q3 k*∑ t:Fin h,(q3 k/q2 j)^(t:ℕ)

theorem true_first_block(L:ℕ)(M:l≤L)(q1:Fin n→ℂ)(q2:Fin n⊕Fin m→ℂ)
    (Q:∀ k,q1 k^L=1):
    firstRead (l:=l) q2 * flipped (l:=l) L q1=firstBlock (l:=l) q1 q2:=by
  ext j k
  rw [Matrix.mul_apply]
  unfold firstBlock firstRead flipped
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [periodic_flip (q1 k) L (t:ℕ) (le_trans t.isLt.le M) (Q k),pow_succ',div_pow,div_eq_mul_inv]
  ring

theorem true_third_block(q2:Fin n⊕Fin m→ℂ)(q3:Fin m→ℂ)
    (Q:∀ j,q2 j^(l+h)=1):
    thirdRead (h:=h) l q2 * flipped (l:=h) h q3=thirdBlock (h:=h) q2 q3:=by
  ext j k
  rw [Matrix.mul_apply]
  unfold thirdBlock thirdRead flipped
  rw [mul_sum]
  apply Fintype.sum_equiv (Fin.revPerm:Perm (Fin h))
  intro t
  rw [Fin.revPerm_apply]
  have S:(t.rev:ℕ)+1=h-(t:ℕ):=by rw [Fin.val_rev];omega
  have T:l+(t:ℕ)+1=l+h-(t.rev:ℕ):=by rw [Fin.val_rev];omega
  rw [T,←S,periodic_flip (q2 j) (l+h) (t.rev:ℕ) (by have :=t.rev.isLt;omega) (Q j),
    pow_succ' (q3 k),div_pow,div_eq_mul_inv]
  ring

theorem true_first_quotient(q1:Fin n→ℂ)(q2:Fin n⊕Fin m→ℂ)(j:Fin n⊕Fin m)(k:Fin n)
    (A:q1 k≠0)(B:q2 j≠0)(D:q1 k≠q2 j):
    firstBlock (l:=l) q1 q2 j k=
      (1-(q2 j/q1 k)^l)/((q2 j)⁻¹-(q1 k)⁻¹):=by
  have H:q2 j/q1 k≠1:=by
    intro E
    have V:= (div_eq_iff A).mp E
    rw [one_mul] at V
    exact D V.symm
  unfold firstBlock
  rw [Fin.sum_univ_eq_sum_range,geom_sum_eq H]
  field_simp [A,B,D,Ne.symm D] <;> ring

theorem true_third_quotient(q2:Fin n⊕Fin m→ℂ)(q3:Fin m→ℂ)(j:Fin n⊕Fin m)(k:Fin m)
    (A:q3 k≠0)(B:q2 j≠0)(D:q3 k≠q2 j):
    thirdBlock (h:=h) q2 q3 j k=
      ((q3 k/q2 j)^h-1)/((q2 j)⁻¹-(q3 k)⁻¹):=by
  have H:q3 k/q2 j≠1:=by
    intro E
    have V:= (div_eq_iff B).mp E
    rw [one_mul] at V
    exact D V
  unfold thirdBlock
  rw [Fin.sum_univ_eq_sum_range,geom_sum_eq H]
  field_simp [A,B,D,Ne.symm D] <;> ring

theorem third_coincident(q2:Fin n⊕Fin m→ℂ)(q3:Fin m→ℂ)(j:Fin n⊕Fin m)(k:Fin m)
    (H:q2 j=q3 k)(A:q3 k≠0):
    thirdBlock (h:=h) q2 q3 j k=(h:ℂ)*q3 k:=by
  unfold thirdBlock;rw [H];simp [A,mul_comm]

theorem actual_three_nonBPS(L:ℕ)(M:l≤L)(q1:Fin n→ℂ)(q2:Fin n⊕Fin m→ℂ)(q3:Fin m→ℂ)
    (P:∀ k,q1 k^L=1)(Q:∀ j,q2 j^(l+h)=1):
    fullWick (l:=l) (h:=h) L q1 q2 q3=
      (-1:ℂ)^(n*(n-1)/2)*(-1:ℂ)^(m*(m-1)/2)*
        det (colJoin (firstBlock (l:=l) q1 q2) (thirdBlock (h:=h) q2 q3)):=by
  rw [full_wick_matrix,true_first_block L M q1 q2 P,true_third_block q2 q3 Q]

#print axioms actual_three_nonBPS
#print axioms true_third_quotient
end AdS5CFT4.Perturbative.FermionBridge
