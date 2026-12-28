import Mathlib
/-! Minimal pure matrix path sum extraction from the previously
checked FlavorCyclicTrace.actual_open_path; no physical trace
or Wick closure. Actual open paths are used separately below. -/
noncomputable section
namespace AdS5CFT4.Localization.WilsonOpenPath
open Matrix Finset
open scoped Classical
abbrev Mat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def productMatrices{N m:ℕ}(A:Fin m→Mat N):Mat N:=(List.ofFn A).prod

lemma product_head{N m:ℕ}(A:Fin (m+1)→Mat N):
 productMatrices A=A 0*productMatrices (fun i:Fin m=>A i.succ):=by
 simp [productMatrices,List.ofFn_succ]

def pathTerm{N m:ℕ}(A:Fin (m+1)→Mat N)(x y:Fin N)(u:Fin m→Fin N):ℂ:=
 ∏i:Fin (m+1),A i (@Fin.cons m (fun _=>Fin N) x u i) (@Fin.snoc m (fun _=>Fin N) u y i)

lemma snoc_cons_succ{N m:ℕ}(z y:Fin N)(u:Fin m→Fin N)(i:Fin (m+1)):
 @Fin.snoc (m+1) (fun _=>Fin N) (Fin.cons z u) y i.succ=@Fin.snoc m (fun _=>Fin N) u y i:=by
 induction i using Fin.lastCases with
 | last=>simp [Fin.succ_last]
 | cast j=>
  rw [show j.castSucc.succ=j.succ.castSucc by rfl,Fin.snoc_castSucc,Fin.snoc_castSucc,Fin.cons_succ]
lemma path_split{N m:ℕ}(A:Fin (m+2)→Mat N)(x y z:Fin N)(u:Fin m→Fin N):
 pathTerm A x y (Fin.cons z u)=A 0 x z*pathTerm (fun i:Fin (m+1)=>A i.succ) z y u:=by
 unfold pathTerm
 rw [Fin.prod_univ_succ,Fin.cons_zero,Fin.snoc_apply_zero,Fin.cons_zero]
 congr 1
 apply prod_congr rfl;intro i hi
 rw [Fin.cons_succ,snoc_cons_succ]

theorem actual_open_path{N m:ℕ}(A:Fin (m+1)→Mat N)(x y:Fin N):
 productMatrices A x y=∑u:Fin m→Fin N,pathTerm A x y u:=by
 induction m generalizing x with
 | zero=>
  rw [product_head]
  simp [productMatrices,pathTerm]
  have E:(0:Fin 1)=Fin.last 0:=rfl
  rw [E,Fin.snoc_last]
 | succ m IH=>
  rw [product_head,Matrix.mul_apply]
  simp_rw [IH]
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (m+1)=>Fin N)),Fintype.sum_prod_type]
  apply sum_congr rfl;intro z hz
  rw [mul_sum]
  apply sum_congr rfl;intro u hu
  exact (path_split A x y z u).symm

#print axioms actual_open_path
end AdS5CFT4.Localization.WilsonOpenPath
