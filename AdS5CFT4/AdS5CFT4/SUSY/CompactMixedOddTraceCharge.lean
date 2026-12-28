import AdS5CFT4.SUSY.CompactMixedOddTraceFamily
import AdS5CFT4.SUSY.CompactMixedThermalCharge
/-! The original fermion number measures one unit on each one-odd
trace, for every scalar degree, and preserves the actual relation
span. This is a genuine source charge, not trace-word counting. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma NF_TB(N:ℕ):comm (NF N) (TB N)=0:=by simp [TB,comm_sumR,actual_NF_BC]
lemma NF_TF(N:ℕ):comm (NF N) (TF N)=TF N:=by simp [TF,comm_sumR,actual_NF_FC]
lemma NF_cartBC{N:ℕ}(i j:Fin N):comm (NF N) (cartBC i j)=0:=by
  unfold cartBC
  rw [comm_subR,actual_NF_BC]
  by_cases E:i=j
  · rw [if_pos E,comm_smulR,NF_TB,smul_zero];apply LinearMap.ext;intro v;simp
  · rw [if_neg E];apply LinearMap.ext;intro v;simp [comm]
lemma NF_cartFC{N:ℕ}(i j:Fin N):comm (NF N) (cartFC i j)=cartFC i j:=by
  unfold cartFC
  rw [comm_subR,actual_NF_FC]
  by_cases E:i=j
  · rw [if_pos E,comm_smulR,NF_TF]
  · rw [if_neg E];apply LinearMap.ext;intro v;simp [comm]
lemma NF_oddMat(N k:ℕ)(i j:Fin N):comm (NF N) (traceOddMat N k i j)=traceOddMat N k i j:=by
  induction k generalizing i j with
  | zero=>exact NF_cartFC i j
  | succ k ih=>simp [traceOddMat,matProduct,comm_sumR,comm_mulR,NF_cartBC,ih]
lemma NF_traceOdd(N k:ℕ):comm (NF N) (traceOdd N k)=traceOdd N k:=by
  simp [traceOdd,opTrace,comm_sumR,NF_oddMat]
lemma NF_empty(N:ℕ):NF N (noZ 1)=0:=by
  simp [NF,FA_noZ,DerivativeFermion.A_vac,LinearMap.sum_apply,Module.End.mul_apply]
theorem actual_oddTraceList_NF(N:ℕ)(l:List ℕ):
    NF N (traceOddList N l)=(l.length:ℂ) • traceOddList N l:=by
  induction l with
  | nil=>simpa [traceOddList] using NF_empty N
  | cons k l ih=>
    have E:=LinearMap.congr_fun (NF_traceOdd N k) (traceOddList N l)
    change NF N (traceOdd N k (traceOddList N l))-
      traceOdd N k (NF N (traceOddList N l))=traceOdd N k (traceOddList N l) at E
    rw [ih,map_smul] at E
    change NF N (traceOdd N k (traceOddList N l))=
      ((l.length+1:ℕ):ℂ) • traceOdd N k (traceOddList N l)
    rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    exact sub_eq_iff_eq_add.mp E |>.trans (add_comm _ _)

lemma NF_Bplus_apply{N:ℕ}(i j:Fin N)(w:Mix N):
    NF N (Bplus i j w)=Bplus i j w+Bplus i j (NF N w):=
  sub_eq_iff_eq_add.mp (LinearMap.congr_fun (NF_Bplus i j) w)
lemma NF_Fplus_apply{N:ℕ}(i j:Fin N)(w:Mix N):
    NF N (Fplus i j w)=(2:ℂ) • Fplus i j w+Fplus i j (NF N w):=
  sub_eq_iff_eq_add.mp (LinearMap.congr_fun (NF_Fplus i j) w)

theorem actual_NF_relation_stable{N:ℕ}{w:Mix N}(hw:w∈relationSpan N):NF N w∈relationSpan N:=by
  induction hw using Submodule.span_induction with
  | mem x hx=>
    rcases hx with ⟨i,j,w,hx|hx⟩
    · subst x;rw [NF_Bplus_apply];exact (relationSpan N).add_mem (Bplus_relation _ _ _) (Bplus_relation _ _ _)
    · subst x;rw [NF_Fplus_apply];exact (relationSpan N).add_mem
        ((relationSpan N).smul_mem _ (Fplus_relation _ _ _)) (Fplus_relation _ _ _)
  | zero=>simp
  | add x y hx hy ih jh=>rw [map_add];exact (relationSpan N).add_mem ih jh
  | smul z x hx ih=>rw [map_smul];exact (relationSpan N).smul_mem _ ih

#print axioms actual_oddTraceList_NF
#print axioms actual_NF_relation_stable
end AdS5CFT4.SUSY.CompactMixed
