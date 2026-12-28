import AdS5CFT4.Protected.FlavorSewnTrace

/-! Every finite ordered flavor word's cyclic color expression
is the literal ordered matrix product trace. The proof expands
the open matrix-product entry on an actual finite path and closes
it using Fin.snoc_eq_cons_rotate. This removes any physical
trace-product identification premise from the general flavored
Gaussian sewing identity. -/
noncomputable section
namespace AdS5CFT4.Protected.FlavorWick
open Matrix MvPolynomial Finset
open AdS4CFT3.M2AllRankTraceGram (edgeWord Coloring)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (EdgeColor)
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

theorem actual_cyclic_trace{N n:ℕ}(hn:0<n)(A:Fin n→Mat N):
 Matrix.trace (productMatrices A)=∑u:Coloring N n,∏i:Fin n,A i (u i) (u (finRotate n i)):=by
 obtain ⟨m,rfl⟩:∃m,n=m+1:=⟨n-1,by omega⟩
 unfold Matrix.trace
 simp only [Matrix.diag_apply,actual_open_path]
 rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (m+1)=>Fin N)),Fintype.sum_prod_type]
 apply sum_congr rfl;intro x hx
 apply sum_congr rfl;intro u hu
 unfold pathTerm
 simp only [Fin.consEquiv_apply,Fin.snoc_eq_cons_rotate]

def matFlavor{κ:Type*}{N:ℕ}(X:κ×EdgeColor N→ℂ)(k:κ):Mat N:=
 fun i j=>X (k,i,j)

theorem eval_flavored_matrix{κ:Type*}[Fintype κ]{N n:ℕ}(hn:0<n)(f:Fin n→κ)(X:κ×EdgeColor N→ℂ):
 eval X (flavoredTrace f (finRotate n))=Matrix.trace (productMatrices (fun i=>matFlavor X (f i))) :=by
 rw [eval_flavored,actual_cyclic_trace hn]
 rfl

def twoLetters(r q:ℕ):Fin (r+q)→Bool:=Fin.append (fun _:Fin r=>false) (fun _:Fin q=>true)

theorem merged_flavor_trace{N r q:ℕ}(h:0<r+q)(X:Bool×EdgeColor N→ℂ):
 eval X (flavoredTrace (twoLetters r q) (finRotate (r+q)))=
 Matrix.trace (matFlavor X false^r*matFlavor X true^q):=by
 rw [eval_flavored_matrix h]
 unfold productMatrices twoLetters
 have E:(fun i:Fin (r+q)=>matFlavor X (Fin.append (fun _:Fin r=>false) (fun _:Fin q=>true) i))=
    Fin.append (fun _:Fin r=>matFlavor X false) (fun _:Fin q=>matFlavor X true):=by
  funext i;induction i using Fin.addCases with
  | left i=>simp
  | right i=>simp
 rw [E,List.ofFn_fin_append,List.prod_append,List.ofFn_const,List.ofFn_const,List.prod_replicate,List.prod_replicate]

#print axioms actual_open_path
#print axioms actual_cyclic_trace
#print axioms merged_flavor_trace
end AdS5CFT4.Protected.FlavorWick
