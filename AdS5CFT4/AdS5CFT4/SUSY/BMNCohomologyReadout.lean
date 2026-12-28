import AdS5CFT4.SUSY.BMNCohomologyThresholdNonzero
/-! Actual coefficient readout for a finite sparse nonexactness
certificate. All signs below refer to genuine exterior contraction
operators, not a numerical approximation. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology
abbrev Slot:=Fin 9
def lab(j:Slot):Label:=![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)] j
def idx(j:Label):Slot:=⟨3*j.1.val+j.2.val,by have := j.1.isLt;have := j.2.isLt;omega⟩
lemma lab_idx:∀ j:Label,lab (idx j)=j:=by decide
lemma idx_lab:∀ j:Slot,idx (lab j)=j:=by decide
lemma lab_injective:Function.Injective lab:=Function.LeftInverse.injective idx_lab
def readL : List Slot→E→ₗ[R]R
 | []=>aug.toLinearMap
 | j::l=>(readL l).comp (pick (lab j))
def push (i:Slot):List Slot→ℤ×List Slot
 | []=>(1,[i])
 | j::l=>if i=j then (0,[]) else if i<j then (1,i::j::l) else
   let p:=push i l;(-p.1,j::p.2)
lemma pick_anti(i j:Label)(e:E):pick i (pick j e)= -pick j (pick i e):=
 CliffordAlgebra.contractLeft_comm _ _ _
lemma pick_square(i:Label)(e:E):pick i (pick i e)=0:=CliffordAlgebra.contractLeft_contractLeft _ _
/-- A concrete sorting sign for the actual contraction composition. -/
theorem read_push(i:Slot)(l:List Slot)(e:E):
 readL (i::l) e=(push i l).1 * readL (push i l).2 e:=by
 induction l generalizing e with
 | nil=>simp [push]
 | cons j l ih=>
  by_cases h:i=j
  · subst j
    simp only [push,if_true,Int.cast_zero,zero_mul]
    change readL l (pick (lab i) (pick (lab i) e))=0
    rw [pick_square,map_zero]
  · by_cases hlt:i<j
    · simp [push,h,hlt]
    · simp only [push,if_neg h,if_neg hlt,Int.cast_neg]
      change readL l (pick (lab j) (pick (lab i) e))=
        -(↑(push i l).1:R)*readL (push i l).2 (pick (lab j) e)
      rw [pick_anti (lab j) (lab i),map_neg,←show readL (i::l) (pick (lab j) e)=
        readL l (pick (lab i) (pick (lab j) e)) by rfl,ih,neg_mul]

structure Removal where
 sign:ℤ
 j:Slot
 rest:List Slot
deriving DecidableEq

def removals : List Slot→List Removal
 | []=>[]
 | i::l=>⟨1,i,l⟩::(removals l).map (fun r=>⟨-r.sign,r.j,i::r.rest⟩)
lemma pick_W(c:I)(j:Slot)(e:E):
 pick (lab j) (wedge c e)=fvec c (lab j) • e-wedge c (pick (lab j) e):=
 CliffordAlgebra.contractLeft_ι_mul _ _ _
lemma sum_neg_map {X:Type*}(g:X→R)(l:List X):(l.map (fun x=> -g x)).sum= -(l.map g).sum:=by
 induction l <;>simp [*,neg_add,add_comm]
theorem read_wedge(c:I)(l:List Slot)(e:E):
 readL l (wedge c e)=((removals l).map (fun r=>(r.sign:R)*fvec c (lab r.j)*readL r.rest e)).sum:=by
 induction l generalizing e with
 | nil=>change aug (ExteriorAlgebra.ι R (fvec c)*e)=0;rw [map_mul,aug_ι,zero_mul]
 | cons i l ih=>
  change readL l (pick (lab i) (wedge c e))=_
  rw [pick_W,map_sub,map_smul,ih]
  simp only [removals,List.map_cons,List.sum_cons,List.map_map,Int.cast_one,one_mul,Int.cast_neg,
    Function.comp_apply,neg_mul,smul_eq_mul]
  change fvec c (lab i)*readL l e-((removals l).map (fun r=> (r.sign:R)*fvec c (lab r.j)*readL r.rest (pick (lab i) e))).sum=_
  have H:∀r:Removal,readL (i::r.rest) e=readL r.rest (pick (lab i) e):=fun r=>rfl
  simp only [Function.comp_def,H,Int.cast_neg,neg_mul,sum_neg_map,sub_eq_add_neg]

def pows : List Slot→Label→₀ℕ
 | []=>0
 | j::l=>Finsupp.single (lab j) 1+pows l
lemma pows_erase(j:Slot)(l:List Slot)(h:j∈l):
 pows l=Finsupp.single (lab j) 1+pows (l.erase j):=by
 induction l with
 | nil=>simp at h
 | cons i l ih=>
  by_cases H:j=i
  · subst i;simp [pows]
  · have M:j∈l:=by simpa [H] using h
    simp only [pows,List.erase_cons_tail (not_beq_of_ne (Ne.symm H))]
    rw [ih M]
    abel
lemma pows_absent(j:Slot)(l:List Slot)(h:j∉l):pows l (lab j)=0:=by
 induction l with
 | nil=>rfl
 | cons i l ih=>
  have hi:j≠i:=by intro H;apply h;simp [H]
  have hl:j∉l:=by intro H;apply h;simp [H]
  simp [pows,Finsupp.single_eq_of_ne (show lab j≠lab i from fun H=>hi (lab_injective H)),ih hl]
def strip(j:Slot)(l:List Slot):Option (List Slot):=if j∈l then some (l.erase j) else none
def Phi(j:Slot):R:=MvPolynomial.X (lab j)
theorem coeff_strip(j:Slot)(l:List Slot)(p:R):
 (Phi j*p).coeff (pows l)=
 (strip j l).elim 0 (fun t=>p.coeff (pows t)):=by
 by_cases h:j∈l
 · rw [pows_erase j l h]
   simp [Phi,strip,h]
 · rw [Phi,MvPolynomial.coeff_X_mul']
   simp [strip,h,Finsupp.mem_support_iff,pows_absent j l h]
lemma phi_idx(m c:I):Phi (idx (m,c))=phi m c:=by simp [Phi,phi,lab_idx]
lemma qval_cyclic(m c:I):qval m c=phi (m+1) (c+1)*phi (m+2) (c+2)-phi (m+1) (c+2)*phi (m+2) (c+1):=by
 fin_cases c <;>simp [qval,cross,eps,Fin.sum_univ_three] <;>ring
lemma qcov_sum:qcov=∑j:Slot,qval (lab j).1 (lab j).2 • (LinearMap.proj (lab j):Module.Dual R Odd):=by
 apply LinearMap.ext
 intro v
 simp [qcov,Fintype.sum_prod_type,Fin.sum_univ_three,Fin.sum_univ_succ,lab,LinearMap.sum_apply] <;>abel
theorem K_sum(e:E):Koszul e=∑j:Slot,qval (lab j).1 (lab j).2 • pick (lab j) e:=by
 rw [Koszul,qcov_sum]
 simp [pick,map_sum,LinearMap.sum_apply]
#print axioms read_push
#print axioms read_wedge
#print axioms coeff_strip
#print axioms K_sum
end AdS5CFT4.SUSY.BMNCohomology
