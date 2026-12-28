import AdS5CFT4.SUSY.FullMixedDoubleCut
import AdS5CFT4.SUSY.FullMixedColorCutSew
import AdS5CFT4.SUSY.FullMixedGaussWord
/-! Complete ordered cut-and-sew readout of the actual mixed
finite-color H₂ on arbitrary creator words. The spin density h
is the established source input in the normalized letter basis;
no planar limit, commuting odd words or independent trace basis. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Matrix Finset
open SL2Finite (Ix color)
open scoped Classical BigOperators

def sewCreate {K L N : ℕ} (u : LPair K L) (p q : Ix N) : Op K L N :=
  ∑r:Ix N,∑s:Ix N,color r s p q • (create (u.1,r)*create (u.2,s))

theorem sew_create_read {K L N : ℕ} (u : LPair K L) (i j k l : Fin N) :
    sewCreate u (i,j) (k,l)=
      create (u.1,k,j)*create (u.2,i,l)+create (u.1,i,l)*create (u.2,k,j)-
      (if i=l then ∑ x:Fin N,create (u.1,x,j)*create (u.2,k,x) else 0)-
      (if k=j then ∑ x:Fin N,create (u.1,i,x)*create (u.2,x,l) else 0) :=
  measured_color_cut (fun r s=>create (u.1,r)*create (u.2,s)) i j k l

theorem actual_sew_word {K L N : ℕ} (u : LPair K L) (i j k l : Fin N)
    (w : Word K L N) :
    sewCreate u (i,j) (k,l) (wordState w)=
      wordState ((u.1,k,j)::(u.2,i,l)::w)+wordState ((u.1,i,l)::(u.2,k,j)::w)-
      (if i=l then ∑ x:Fin N,wordState ((u.1,x,j)::(u.2,k,x)::w) else 0)-
      (if k=j then ∑ x:Fin N,wordState ((u.1,i,x)::(u.2,x,l)::w) else 0) := by
  rw [sew_create_read]
  by_cases H:i=l <;> by_cases J:k=j <;>
    simp only [H,J,if_pos,if_neg,ite_false,ite_true,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sum_apply,
      LinearMap.zero_apply,Module.End.mul_apply,wordState]

private theorem sum_four_rotate {I W : Type*} [Fintype I] [AddCommMonoid W]
    (f : I→I→I→I→W) :
    (∑ r,∑ s,∑ p,∑ q,f r s p q) = ∑ p,∑ q,∑ r,∑ s,f r s p q := by
  calc
    _=∑ rs:I×I,∑ pq:I×I,f rs.1 rs.2 pq.1 pq.2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
    _=∑ pq:I×I,∑ rs:I×I,f rs.1 rs.2 pq.1 pq.2 := sum_comm
    _=_:=by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]

lemma contract_cutSew {K L N : ℕ} (u v : LPair K L) :
    contract color (Cmat u.1) (Cmat u.2) (Amat v.1) (Amat v.2) =
      ∑ p:Ix N,∑ q:Ix N,sewCreate u p q*remove (v.2,q)*remove (v.1,p) := by
  unfold contract
  rw [sum_four_rotate]
  apply LinearMap.ext
  intro w
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Cmat,Amat,Module.End.mul_apply,sewCreate]

theorem actual_H_cutSew {K L N : ℕ} (h : LPair K L→LPair K L→ℂ) (w : Word K L N) :
    H h (wordState w) =
      ∑u : LPair K L,∑v : LPair K L,((-1/(2*(N:ℂ)))*h u v) •
        (∑ p : Ix N,∑q : Ix N,sewCreate u p q
          (cutState (cutTwice (v.1,p) (v.2,q) w))) := by
  rw [by_letters]
  simp only [contract_cutSew,LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,actual_double_cut]

/-- An actual multi-trace permutation word: color loops of π 
with fixed input slot order (which also fixes all fermionic
signs). This definition permits collisions and multiple traces,
without treating their polynomials as independent. -/
def permTrace {K L N m : ℕ} (a : Fin m→Label K L) (π : Equiv.Perm (Fin m)) : Mix K L N :=
  ∑ c : Fin m→Fin N,wordState (List.ofFn (fun i=>(a i,c i,c (π i))))

theorem actual_H_permTrace {K L N m : ℕ} (h : LPair K L→LPair K L→ℂ)
    (a : Fin m→Label K L) (π : Equiv.Perm (Fin m)) :
    H h (permTrace (N:=N) a π) =
      ∑ c : Fin m→Fin N,∑u : LPair K L,∑v : LPair K L,((-1/(2*(N:ℂ)))*h u v) •
        (∑ p : Ix N,∑q : Ix N,sewCreate u p q
          (cutState (cutTwice (v.1,p) (v.2,q) (List.ofFn (fun i=>(a i,c i,c (π i))))))) := by
  unfold permTrace
  simp only [map_sum,actual_H_cutSew]

#print axioms sew_create_read
#print axioms actual_H_cutSew
#print axioms actual_H_permTrace
end AdS5CFT4.SUSY.FullMixed
