import AdS5CFT4.SUSY.FullMixedOddPurePush
import AdS5CFT4.SUSY.FermionTraceCyclePaths
/-! The actual U-color quintic word is identical to its genuine
SU centered version: bind both literal color cycles to the
independently checked original exterior matrix identity through
the actual single-odd creation intertwiner. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FullMixed
open Protected.FermionTrace
set_option backward.isDefEq.respectTransparency false

def liftColorList{N:ℕ}(ps:List (Protected.FermionTrace.Color N)):Word 0 1 N:=ps.map (fun p=>(singleOddLabel,p))
def centeredWordList{N:ℕ}(ps:List (Protected.FermionTrace.Color N)):Fock N:=(ps.map fun p=>centered N p.1 p.2).prod

lemma actual_purePush_word{N:ℕ}(ps:List (Protected.FermionTrace.Color N)):
    purePush N (FermionD2.oddWordList ps)=wordState (liftColorList ps):=by
  induction ps with
  | nil=>exact purePush_one N
  | cons p ps ih=>
    rcases p with ⟨i,j⟩
    rw [FermionD2.oddWordList_cons,actual_purePush_create,ih]
    rfl
lemma actual_purePush_centered_word{N:ℕ}(ps:List (Protected.FermionTrace.Color N)):
    purePush N (centeredWordList ps)=suWordState (liftColorList ps):=by
  induction ps with
  | nil=>exact purePush_one N
  | cons p ps ih=>
    rcases p with ⟨i,j⟩
    change purePush N (centered N i j*centeredWordList ps)=_
    rw [actual_purePush_centered_create,ih]
    rfl

lemma centered_trace5_paths(N:ℕ):Matrix.trace (centered N^5)=
    ∑i:Fin N,∑j:Fin N,∑k:Fin N,∑l:Fin N,∑m:Fin N,centeredWordList (FermionD2.cycle5 i j k l m):=by
  have E:centered N^5=centered N*(centered N*(centered N*(centered N*centered N))):=by
    rw [show (centered N)^5=centered N*(centered N)^4 from pow_succ' _ 4,
      show (centered N)^4=centered N*(centered N)^3 from pow_succ' _ 3,
      show (centered N)^3=centered N*(centered N)^2 from pow_succ' _ 2,pow_two]
  rw [E]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.mul_sum,FermionD2.cycle5,
    centeredWordList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]

lemma sum_fin_function_succ{T A:Type*}[Fintype T][AddCommMonoid A](n:ℕ)(f:(Fin (n+1)→T)→A):
    (∑u:Fin (n+1)→T,f u)=∑a:T,∑v:Fin n→T,f (Fin.cons a v):=by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1)=>T)),Fintype.sum_prod_type]
  rfl

lemma sum_fin_function5{T A:Type*}[Fintype T][AddCommMonoid A](f:(Fin 5→T)→A):
    (∑u:Fin 5→T,f u)=∑i:T,∑j:T,∑k:T,∑l:T,∑m:T,f ![i,j,k,l,m]:=by
  simp only [sum_fin_function_succ]
  simp
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro l _
  apply Finset.sum_congr rfl;intro m _
  apply congrArg f
  funext q
  fin_cases q <;>rfl
lemma quintic_colorWord_read{N:ℕ}(i j k l m:Fin N):
    List.ofFn (colorWord (fun _:Fin 5=>singleOddLabel) quinticCycle (![i,j,k,l,m]:Fin 5→Fin N))=
      liftColorList (FermionD2.cycle5 i j k l m):=by
  rfl

lemma actual_raw_quintic_push(N:ℕ):purePush N (traceWord N 5)=quinticState N:=by
  rw [FermionD2.trace5_paths]
  simp only [map_sum,actual_purePush_word]
  unfold quinticState permTrace
  rw [sum_fin_function5]
  change _=∑i:Fin N,∑j:Fin N,∑k:Fin N,∑l:Fin N,∑m:Fin N,
      wordState (List.ofFn (colorWord (fun _:Fin 5=>singleOddLabel) quinticCycle ![i,j,k,l,m]))
  simp only [quintic_colorWord_read]

lemma actual_centered_quintic_push(N:ℕ):purePush N (Matrix.trace (centered N^5))=
    suPermTrace (N:=N) (fun _:Fin 5=>singleOddLabel) quinticCycle:=by
  rw [centered_trace5_paths]
  simp only [map_sum,actual_purePush_centered_word]
  change _=∑u:Fin 5→Fin N,suWordState (List.ofFn (colorWord (fun _:Fin 5=>singleOddLabel) quinticCycle u))
  rw [sum_fin_function5]
  simp only [quintic_colorWord_read]

theorem actual_SU_quintic_word(N:ℕ):
    suPermTrace (N:=N) (fun _:Fin 5=>singleOddLabel) quinticCycle=quinticState N:=by
  rw [←actual_centered_quintic_push,←actual_raw_quintic_push,
    show Matrix.trace (centered N^5)=traceWord N 5 from all_higher_odd_center_independent N 1]

theorem actual_SU_quintic_norm(N:ℕ):
    gram (suPermTrace (N:=N) (fun _:Fin 5=>singleOddLabel) quinticCycle)
         (suPermTrace (N:=N) (fun _:Fin 5=>singleOddLabel) quinticCycle)=
        5*(N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2-4):=by
  rw [actual_SU_quintic_word,actual_quintic_free_norm]

#print axioms actual_raw_quintic_push
#print axioms actual_centered_quintic_push
#print axioms actual_SU_quintic_word
#print axioms actual_SU_quintic_norm
end AdS5CFT4.SUSY.FullMixed
