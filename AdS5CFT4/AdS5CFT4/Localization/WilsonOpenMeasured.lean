import AdS5CFT4.Localization.WilsonOpenWick
import AdS5CFT4.Localization.WilsonOpenPathCore
/-! Actual weak Wilson defect open word: independently
measured free complex ordered-color Gaussian. The physical
tree-level protected insertion contraction fixes the
opposite-null covariance and excludes self contractions;
this literal matrix norm is the corresponding model, not
the closed single-trace two-point function. -/
noncomputable section
open Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.WilsonOpenPath
open AdS5CFT4.Protected Gaussian WilsonOpenWick

abbrev State(N:ℕ):=Fin N×Fin N→ℂ
abbrev Path(N m:ℕ):=Fin (m+2)→Fin N
def X{N:ℕ}(z:State N):Mat N:=fun i j↦z (i,j)
def pathColor{N m:ℕ}(a b:Fin N)(u:Fin m→Fin N):Path N m:=Fin.snoc (Fin.cons a u) b
def openEdge{N m:ℕ}(U:Path N m)(i:Fin (m+1)):Fin N×Fin N:=(U i.castSucc,U i.succ)
def openWord{N m:ℕ}(U:Path N m)(z:State N):ℂ:=∏i,z (openEdge U i)
def endpoints{N m:ℕ}(U V:Path N m):Prop:=U 0=V 0 ∧ U (Fin.last (m+1))=V (Fin.last (m+1))
def pair{N m:ℕ}(U V:Path N m)(z:State N):ℂ:=conj (openWord V z)*openWord U z
def openTrace{N:ℕ}(m:ℕ)(z:State N):ℂ:=Matrix.trace ((X z)^(m+1)*((X z)^(m+1))ᴴ)
def endpointRead{N:ℕ}(m:ℕ)(z:State N):ℂ:=
  ∑U:Path N m,∑V:Path N m,if endpoints U V then pair U V z else 0
lemma path_start{N m:ℕ}(a b:Fin N)(u:Fin m→Fin N):pathColor a b u 0=a:=by
  unfold pathColor
  rw [show (0:Fin (m+2))=(0:Fin (m+1)).castSucc by rfl,Fin.snoc_castSucc,Fin.cons_zero]
lemma path_end{N m:ℕ}(a b:Fin N)(u:Fin m→Fin N):pathColor a b u (Fin.last (m+1))=b:=by
  simp [pathColor]
lemma path_mid{N m:ℕ}(a b:Fin N)(u:Fin m→Fin N)(i:Fin m):
    pathColor a b u i.succ.castSucc=u i:=by unfold pathColor;rw [Fin.snoc_castSucc,Fin.cons_succ]
def fullPathEquiv(N m:ℕ):(Fin N×Fin N×(Fin m→Fin N))≃Path N m where
  toFun p:=pathColor p.1 p.2.1 p.2.2
  invFun U:=(U 0,U (Fin.last (m+1)),fun i↦U i.succ.castSucc)
  left_inv p:=by
    rcases p with ⟨a,b,u⟩
    simp only [path_start,path_end,path_mid]
  right_inv U:=by
    funext i
    induction i using Fin.lastCases with
    | last=>simp [pathColor]
    | cast i=>
      induction i using Fin.cases with
      | zero=>exact path_start _ _ _
      | succ i=>exact path_mid _ _ _ i
lemma openWord_path{N m:ℕ}(z:State N)(a b:Fin N)(u:Fin m→Fin N):
    pathTerm (fun _:Fin (m+1)↦X z) a b u=openWord (pathColor a b u) z:=by
  unfold pathTerm openWord openEdge pathColor X
  apply prod_congr rfl
  intro i _
  rw [Fin.snoc_castSucc,snoc_cons_succ]
theorem actual_matrix_entry{N m:ℕ}(z:State N)(a b:Fin N):
    ((X z)^(m+1)) a b=∑u:Fin m→Fin N,openWord (pathColor a b u) z:=by
  have E:productMatrices (fun _:Fin (m+1)↦X z)=(X z)^(m+1):=by
    simp [productMatrices,List.ofFn_const,List.prod_replicate,pow_succ']
  rw [←E,actual_open_path]
  apply sum_congr rfl
  intro u _
  exact openWord_path z a b u
theorem actual_openTrace{N m:ℕ}(z:State N):openTrace m z=
    ∑a:Fin N,∑b:Fin N,∑u:Fin m→Fin N,∑v:Fin m→Fin N,
      pair (pathColor a b u) (pathColor a b v) z:=by
  change (∑a:Fin N,∑b:Fin N,((X z)^(m+1)) a b*conj (((X z)^(m+1)) a b))=_
  simp_rw [actual_matrix_entry,map_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold pair
  ring
theorem endpoint_readout{N m:ℕ}(z:State N):endpointRead m z=openTrace m z:=by
  unfold endpointRead
  rw [←Equiv.sum_comp (fullPathEquiv N m)]
  simp_rw [←Equiv.sum_comp (fullPathEquiv N m),Fintype.sum_prod_type]
  simp only [fullPathEquiv,Equiv.coe_fn_mk,endpoints,path_start,path_end]
  rw [actual_openTrace]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro u _
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · simp
    · intro b' _ NE
      simp [NE.symm]
    · simp
  · intro a' _ NE
    simp [NE.symm]
  · simp
lemma pair_L1{N m:ℕ}(U V:Path N m):Integrable (pair U V) (ensemble (Fin N×Fin N)):=actual_L1 _ _
theorem measured_endpoint{N m:ℕ}:
    ∫z,openTrace m z ∂ensemble (Fin N×Fin N)=
    ∑U:Path N m,∑V:Path N m,if endpoints U V then (sew (openEdge U) (openEdge V):ℂ) else 0:=by
  simp_rw [←endpoint_readout]
  unfold endpointRead
  have I(U V:Path N m):Integrable (fun z↦if endpoints U V then pair U V z else 0) (ensemble (Fin N×Fin N)):=by
    by_cases H:endpoints U V <;> simp [H,pair_L1]
  rw [integral_finsetSum _ (fun U _↦integrable_finsetSum _ (fun V _↦I U V))]
  simp_rw [integral_finsetSum _ (fun V _↦I _ V)]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro V _
  by_cases H:endpoints U V
  · simp only [if_pos H]
    unfold pair openWord
    exact actual_sewing _ _
  · simp [H]
#print axioms actual_matrix_entry
#print axioms endpoint_readout
#print axioms measured_endpoint
end AdS5CFT4.Localization.WilsonOpenPath
