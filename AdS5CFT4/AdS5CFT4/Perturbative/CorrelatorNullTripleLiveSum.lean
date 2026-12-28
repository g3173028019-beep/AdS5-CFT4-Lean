import AdS5CFT4.Perturbative.CorrelatorNullTripleLiveKeys

/-! Actual evaluation of the symmetric three-loop numerator at a null
quadrilateral. The certified key matching acts on monomials of any
symmetric physical distance matrix, not just a numerical sample. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNullTriple
open Finset
set_option backward.isDefEq.respectTransparency false

def evalEdges(W:Fin 7→Fin 7→ℂ)(E:List Edge):ℂ:=(E.map (fun e=>W e.1 e.2)).prod

theorem sorted_eval(W:Fin 7→Fin 7→ℂ)(S:∀i j,W i j=W j i)(a b:Fin 7):
    W (sortedEdge a b).1 (sortedEdge a b).2=W a b:=by
  obtain H|H:=le_total a b
  · simp [sortedEdge,min_eq_left H,max_eq_right H]
  · simp only [sortedEdge,min_eq_right H,max_eq_left H]
    exact S b a

theorem rep_evaluation(W:Fin 7→Fin 7→ℂ)(S:∀i j,W i j=W j i)(a:Fin 21)(b:Fin 12):
    evalEdges W (repEdges a b)=repNumer W a b:=by
  unfold evalEdges repEdges repNumer cycleProduct
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,sorted_eval W S]
  ring

theorem eval_zero(W:Fin 7→Fin 7→ℂ)(E:List Edge)(e:Edge)(H:e∈E)(Z:W e.1 e.2=0):
    evalEdges W E=0:=by
  induction E with
  | nil=>simp at H
  | cons x xs IH=>
    rcases List.mem_cons.mp H with R|R
    · subst x;unfold evalEdges;simp [Z]
    · unfold evalEdges at IH ⊢
      simp only [List.map_cons,List.prod_cons, IH R,mul_zero]

theorem dead_rep_zero(W:Fin 7→Fin 7→ℂ)(S:∀i j,W i j=W j i)
    (Z:∀e∈nullEdges,W e.1 e.2=0)(a:Fin 21)(b:Fin 12)(H:dead a b=true):
    repNumer W a b=0:=by
  unfold dead at H
  obtain ⟨e,A,B⟩:=List.any_eq_true.mp H
  rw [←rep_evaluation W S]
  exact eval_zero W _ e A (Z e (of_decide_eq_true B))

theorem source_representative(W:Fin 7→Fin 7→ℂ)(S:∀i j,W i j=W j i)(t:Fin 8)(p:Fin 6):
    repNumer W (sourceIndexRow t p).1 (sourceIndexRow t p).2=evalEdges W (sourceEdges t p):=by
  rw [←rep_evaluation W S]
  unfold evalEdges
  have E:=source_match t p
  have F:=E.map (fun e=>W e.1 e.2)
  exact List.Perm.prod_eq F

theorem actual_null_numerator(W:Fin 7→Fin 7→ℂ)(S:∀i j,W i j=W j i)
    (Z:∀e∈nullEdges,W e.1 e.2=0):
    literalOrbit W=∑t:Fin 8,∑p:Fin 6,evalEdges W (sourceEdges t p):=by
  classical
  rw [actual_orbit W S]
  let f(p:Fin 21×Fin 12):ℂ:=repNumer W p.1 p.2
  change (∑a:Fin 21,∑b:Fin 12,f (a,b))=_
  rw [←Fintype.sum_prod_type f]
  have A(p:Fin 21×Fin 12)(H:p∉liveSet):f p=0:=by
    have E:dead p.1 p.2=true:=by
      have B:dead p.1 p.2≠false:=by
        intro h;apply H;simp [liveSet,h]
      exact Bool.eq_true_of_not_eq_false B
    exact dead_rep_zero W S Z _ _ E
  rw [←sum_subset (s₁:=liveSet) (s₂:=univ) (by simp) (fun p _ h=>A p h),actual_live_set,
    sum_image (fun _ _ _ _ H=>sourceIndex_inj H),Fintype.sum_prod_type]
  apply sum_congr rfl;intro t _
  apply sum_congr rfl;intro p _
  exact source_representative W S t p

#print axioms actual_null_numerator
end AdS5CFT4.Perturbative.CorrelatorNullTriple
