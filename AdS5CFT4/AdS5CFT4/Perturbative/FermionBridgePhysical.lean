import AdS5CFT4.Perturbative.FermionBridgeOrdered
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

/-! Caetano–Fleury 1607.02542 Eq.(2.10)–(2.17), one BPS leg,
two nonprotected SU(1|1) states with n fermions. The actual trace
color/polarization prefactor and leading planar Wick bridge
selection (Eq.2.12–13) are physical source inputs. Here the
original fermion position reversal, ordered finite Slater
product, and geometric-sum matrix are derived, including the
finite value at coincident momenta. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionBridge
open Finset Matrix Equiv Equiv.Perm Complex

def wave{n l:ℕ}(q:Fin n→ℂ):Matrix (Fin n) (Fin l) ℂ:=
  fun k j=>q k^((j:ℕ)+1)

def flipped{n l:ℕ}(L:ℕ)(q:Fin n→ℂ):Matrix (Fin l) (Fin n) ℂ:=
  fun j k=>q k^(L-(j:ℕ))

-- Original reversed positions of leg 1, ascending positions of leg 2.
def wickSum{n l:ℕ}(L:ℕ)(q1 q2:Fin n→ℂ):ℂ:=
  ∑ s:SiteSet n l,
     det (readA (wave q2) (sorted s))*
     det ((readB (flipped L q1) (sorted s)).submatrix Fin.revPerm id)

theorem actual_wick_bridge{n l:ℕ}(L:ℕ)(q1 q2:Fin n→ℂ):
    wickSum (l:=l) L q1 q2=
      signedCoeff (Fin.revPerm:Perm (Fin n))*det ((wave (l:=l) q2)*(flipped (l:=l) L q1)):=by
  unfold wickSum
  simp_rw [det_permute]
  change (∑ s:SiteSet n l,det (readA (wave q2) (sorted s))*
    (signedCoeff Fin.revPerm*det (readB (flipped L q1) (sorted s))))=_
  rw [←actual_ordered_det]
  unfold orderedOverlap
  rw [mul_sum]
  apply sum_congr rfl;intro s _;ring

theorem reversal_sign(n:ℕ):
    signedCoeff (Fin.revPerm:Perm (Fin n))=(-1:ℂ)^(n*(n-1)/2):=by
  have H:(Fin.revPerm:Perm (Fin n)).sign=(-1:ℤˣ)^(n*(n-1)/2):=by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio]
    have E(j:Fin n):(∏ i∈Iio j,if Fin.revPerm i<Fin.revPerm j then (1:ℤˣ) else -1)=
        (-1:ℤˣ)^(j:ℕ):=by
      rw [show (∏ i∈Iio j,if Fin.revPerm i<Fin.revPerm j then (1:ℤˣ) else -1)=
          ∏ _i∈Iio j,(-1:ℤˣ) by
        apply prod_congr rfl
        intro i K
        rw [if_neg (by simpa [Fin.revPerm_apply,Fin.rev_lt_rev] using
          (not_lt_of_ge (le_of_lt (mem_Iio.mp K))))]
        ,prod_const,Fin.card_Iio]
    simp_rw [E]
    rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i:ℕ=>i),sum_range_id]
  unfold signedCoeff
  rw [H]
  simp

theorem periodic_flip(q:ℂ)(L m:ℕ)(M:m≤L)(Q:q^L=1):
    q^(L-m)=(q^m)⁻¹:=by
  have H:q^m≠0:=by
    intro h
    have E:q^(L-m)*q^m=1:=by rw [←pow_add,Nat.sub_add_cancel M,Q]
    rw [h,mul_zero] at E
    norm_num at E
  calc
    _=q^(L-m)*q^m*(q^m)⁻¹:=by rw [mul_assoc,mul_inv_cancel₀ H,mul_one]
    _=_:=by rw [←pow_add,Nat.sub_add_cancel M,Q,one_mul]

def physicalMatrix{n l:ℕ}(q1 q2:Fin n→ℂ):Matrix (Fin n) (Fin n) ℂ:=
  fun j k=>q2 j*∑ t:Fin l,(q2 j/q1 k)^(t:ℕ)

theorem actual_geometric_matrix{n l:ℕ}(L:ℕ)(M:l≤L)(q1 q2:Fin n→ℂ)
    (Q:∀ k,q1 k^L=1):
    wave (l:=l) q2 * flipped (l:=l) L q1=physicalMatrix (l:=l) q1 q2:=by
  ext j k
  rw [Matrix.mul_apply]
  unfold physicalMatrix wave flipped
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [periodic_flip (q1 k) L (t:ℕ) (le_trans t.isLt.le M) (Q k),pow_succ',div_pow,div_eq_mul_inv]
  ring

theorem actual_noncoincident_entry{n l:ℕ}(q1 q2:Fin n→ℂ)(j k:Fin n)
    (A:q1 k≠0)(B:q2 j≠0)(D:q1 k≠q2 j):
    physicalMatrix (l:=l) q1 q2 j k=
      (1-(q2 j/q1 k)^l)/((q2 j)⁻¹-(q1 k)⁻¹):=by
  have H:q2 j/q1 k≠1:=by
    intro E
    have V:= (div_eq_iff A).mp E
    rw [one_mul] at V
    exact D V.symm
  unfold physicalMatrix
  rw [Fin.sum_univ_eq_sum_range]
  rw [geom_sum_eq H]
  field_simp [A,B,D,Ne.symm D]
  <;> ring

theorem actual_coincident_entry{n l:ℕ}(q1 q2:Fin n→ℂ)(j k:Fin n)
    (E:q1 k=q2 j)(A:q1 k≠0):
    physicalMatrix (l:=l) q1 q2 j k=(l:ℂ)*q2 j:=by
  unfold physicalMatrix
  rw [←E]
  simp [A,mul_comm]

theorem actual_oneBPS{n l:ℕ}(L:ℕ)(M:l≤L)(q1 q2:Fin n→ℂ)
    (Q:∀ k,q1 k^L=1):
    wickSum (l:=l) L q1 q2=(-1:ℂ)^(n*(n-1)/2)*
      det (physicalMatrix (l:=l) q1 q2):=by
  rw [actual_wick_bridge,actual_geometric_matrix L M q1 q2 Q,reversal_sign]

#print axioms actual_oneBPS
#print axioms actual_noncoincident_entry
#print axioms actual_coincident_entry
end AdS5CFT4.Perturbative.FermionBridge
