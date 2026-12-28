import AdS5CFT4.SUSY.CompactMixedTopHarmonic
import AdS5CFT4.SUSY.CompactMixedOddTraceCharge
/-! The true NF measurement survives harmonic projection because
NF commutes with H and preserves the actual relation span. Thus the
nonzero top Cartan class has its literal scalar/fermion grading. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma topIndices_length(n:ℕ):(topIndices n).length=n:=by simp [topIndices]
lemma oddListLength_append(l m:List ℕ):oddListLength (l++m)=oddListLength l+oddListLength m:=by
  induction l with
  | nil=>simp [oddListLength]
  | cons k l ih=>simp [oddListLength,ih,Nat.add_assoc]
lemma topIndices_succ(n:ℕ):topIndices (n+1)=topIndices n++[n+1]:=by
  unfold topIndices
  rw [List.ofFn_succ']
  simp only [Fin.val_castSucc,Fin.val_last,List.concat_eq_append]
theorem actual_topLength(n:ℕ):2*oddListLength (topIndices n)=n*(n+3):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [topIndices_succ,oddListLength_append,show oddListLength [n+1]=n+2 by simp [oddListLength]]
    calc
      _=2*oddListLength (topIndices n)+2*(n+2):=by ring
      _=_:=by rw [ih];ring

theorem actual_topTrace_harmonic_graded(n:ℕ):
    ∃q:physicalCut (n+1) (oddListLength (topIndices n)),
      q≠0∧physicalH (n+1) (oddListLength (topIndices n)) q=0∧
      NF (n+1) (q:Mix (n+1))=(n:ℂ) • (q:Mix (n+1))∧
      flavorD0 (n+1) (q:Mix (n+1))=((oddListLength (topIndices n):ℂ)+(n:ℂ)/2) • (q:Mix (n+1))∧
      topTraceSource n-(q:Mix (n+1))∈relationSpan (n+1):=by
  obtain ⟨q,hq,hH,hrel⟩:=actual_topTrace_harmonic n
  have hHq:H (n+1) (q:Mix (n+1))=0:=congrArg Subtype.val hH
  have E:=actual_oddTraceList_NF (n+1) (topIndices n)
  change NF (n+1) (topTraceSource n)=((topIndices n).length:ℂ) • topTraceSource n at E
  rw [topIndices_length] at E
  have A:=actual_NF_relation_stable hrel
  rw [map_sub,E] at A
  have B: NF (n+1) (q:Mix (n+1))-(n:ℂ) • (q:Mix (n+1))∈relationSpan (n+1):=by
    have C:=(relationSpan (n+1)).sub_mem ((relationSpan (n+1)).smul_mem (n:ℂ) hrel) A
    rw [smul_sub] at C
    convert C using 1 <;>abel
  have J:=LinearMap.congr_fun (comm_zero.mp (actual_NF_conserved (n+1))) (q:Mix (n+1))
  change NF (n+1) (H (n+1) (q:Mix (n+1)))=H (n+1) (NF (n+1) (q:Mix (n+1))) at J
  rw [hHq,map_zero] at J
  have K:H (n+1) (NF (n+1) (q:Mix (n+1))-(n:ℂ) • (q:Mix (n+1)))=0:=by
    rw [map_sub,map_smul,hHq,←J,smul_zero,sub_zero]
  have hn:=sub_eq_zero.mp (actual_relation_no_harmonic (by omega) K B)
  have hl:flavorLength (n+1) (q:Mix (n+1))=(oddListLength (topIndices n):ℂ) • (q:Mix (n+1)):=
    (physicalCut_mem.mp q.property).1
  refine ⟨q,hq,hH,hn,?_,hrel⟩
  have L:=LinearMap.congr_fun (actual_D0_shifted_fermion (n+1)) (q:Mix (n+1))
  change flavorD0 (n+1) (q:Mix (n+1))-(1/2:ℂ) • NF (n+1) (q:Mix (n+1))=flavorLength (n+1) (q:Mix (n+1)) at L
  rw [hn,hl,smul_smul] at L
  rw [add_smul]
  have M:=sub_eq_iff_eq_add.mp L
  convert M using 2 <;>ring

#print axioms actual_topLength
#print axioms actual_topTrace_harmonic_graded
end AdS5CFT4.SUSY.CompactMixed
