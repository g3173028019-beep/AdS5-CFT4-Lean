import AdS5CFT4.Protected.FlavorCyclicTrace
import AdS5CFT4.Protected.ColorLoops
/-! Actual rectangular complex Gaussian Wishart trace, retaining every
color collision and every Wick permutation. This is the two-Levi
off-diagonal block model; no independent eigenvalues or planar Wick
postulate is used. -/
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.SurfaceWishart
open AdS5CFT4.Protected FlavorWick Gaussian ColorLoops
abbrev State(m n:ℕ):=Fin m×Fin n→ℂ
def X{m n:ℕ}(z:State m n):Matrix (Fin m) (Fin n) ℂ:=fun i j↦z (i,j)
def A{m n:ℕ}(z:State m n):Matrix (Fin m) (Fin m) ℂ:=X z*(X z)ᴴ

def leftWord{m n k:ℕ}(u:Fin k→Fin m)(v:Fin k→Fin n)(i:Fin k):Fin m×Fin n:=(u i,v i)
def rightWord{m n k:ℕ}(u:Fin k→Fin m)(v:Fin k→Fin n)(i:Fin k):Fin m×Fin n:=(u (finRotate k i),v i)
def integrand{m n k:ℕ}(u:Fin k→Fin m)(v:Fin k→Fin n)(z:State m n):ℂ:=
  conj (∏i:Fin k,z (rightWord u v i))*(∏i:Fin k,z (leftWord u v i))

theorem trace_expand{m n k:ℕ}(K:0<k)(z:State m n):
    Matrix.trace ((A z)^k)=∑u:Fin k→Fin m,∑v:Fin k→Fin n,integrand u v z:=by
  have E:productMatrices (fun _ :Fin k↦A z)=(A z)^k:=by simp [productMatrices,List.ofFn_const,List.prod_replicate]
  rw [←E,actual_cyclic_trace K]
  apply sum_congr rfl
  intro u _
  unfold A
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,X]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro v _
  unfold integrand leftWord rightWord
  rw [map_prod,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp [mul_comm]
theorem trace_L1{m n k:ℕ}(K:0<k):
    Integrable (fun z:State m n↦Matrix.trace ((A z)^k)) (ensemble (Fin m×Fin n)):=by
  simp_rw [trace_expand K]
  exact integrable_finsetSum _ (fun u _↦integrable_finsetSum _ (fun v _↦actual_L1 (leftWord u v) (rightWord u v)))

def moment(m n k:ℕ):ℂ:=∫z:State m n,Matrix.trace ((A z)^k) ∂ensemble (Fin m×Fin n)
theorem raw_moment{m n k:ℕ}(K:0<k):
    moment m n k=∑u:Fin k→Fin m,∑v:Fin k→Fin n,(sew (leftWord u v) (rightWord u v):ℂ):=by
  unfold moment
  simp_rw [trace_expand K,integrand]
  rw [integral_finsetSum _ (fun u _↦integrable_finsetSum _ (fun v _↦actual_L1 (leftWord u v) (rightWord u v)))]
  simp_rw [integral_finsetSum _ (fun v _↦actual_L1 (leftWord _ v) (rightWord _ v)),actual_sewing]

def rowPerm(k:ℕ)(p:Equiv.Perm (Fin k)):Equiv.Perm (Fin k):=p*(finRotate k)⁻¹
lemma matching{m n k:ℕ}(p:Equiv.Perm (Fin k))(u:Fin k→Fin m)(v:Fin k→Fin n):
    leftWord u v∘p=rightWord u v↔consistent (rowPerm k p) u∧consistent p v:=by
  constructor
  · intro H
    have U(i:Fin k):u (p i)=u (finRotate k i):=congrArg Prod.fst (congrFun H i)
    have V(i:Fin k):v (p i)=v i:=congrArg Prod.snd (congrFun H i)
    refine ⟨fun j↦?_,V⟩
    change u (p ((finRotate k).symm j))=u j
    have Q:=U ((finRotate k).symm j)
    rw [Equiv.apply_symm_apply] at Q
    exact Q
  · rintro ⟨U,V⟩
    funext i
    apply Prod.ext
    · have Q:=U (finRotate k i)
      change u (p ((finRotate k).symm (finRotate k i)))=u (finRotate k i) at Q
      rw [Equiv.symm_apply_apply] at Q
      exact Q
    · exact V i
lemma color_count(m n k:ℕ)(p:Equiv.Perm (Fin k)):
    (∑u:Fin k→Fin m,∑v:Fin k→Fin n,if leftWord u v∘p=rightWord u v then (1:ℕ) else 0)=
      m^cycles (rowPerm k p)*n^cycles p:=by
  simp_rw [matching]
  have E(u:Fin k→Fin m)(v:Fin k→Fin n):
      (if consistent (rowPerm k p) u∧consistent p v then (1:ℕ) else 0)=
        (if consistent (rowPerm k p) u then 1 else 0)*(if consistent p v then 1 else 0):=by
    split_ifs <;>simp_all
  simp_rw [E,←mul_sum,←sum_mul,coloring_count]
theorem finite_exact{m n k:ℕ}(K:0<k):
    moment m n k=∑p:Equiv.Perm (Fin k),(m:ℂ)^cycles (rowPerm k p)*(n:ℂ)^cycles p:=by
  rw [raw_moment K]
  unfold sew
  push_cast
  have E:(∑u:Fin k→Fin m,∑v:Fin k→Fin n,∑p:Equiv.Perm (Fin k),((if leftWord u v∘p=rightWord u v then (1:ℕ) else 0):ℂ))=
      ∑u:Fin k→Fin m,∑p:Equiv.Perm (Fin k),∑v:Fin k→Fin n,((if leftWord u v∘p=rightWord u v then (1:ℕ) else 0):ℂ):=by
    apply sum_congr rfl;intro u _;rw [sum_comm]
  -- re-associate the three finite sums before the exact color count
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at E ⊢
  rw [E,sum_comm]
  apply sum_congr rfl;intro p _
  exact_mod_cast color_count m n k p

#print axioms trace_expand
#print axioms finite_exact
end AdS5CFT4.Localization.SurfaceWishart
