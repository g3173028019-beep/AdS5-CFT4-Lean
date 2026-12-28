import AdS5CFT4.SUSY.CompactMixedCenteredMatrixRelations
/-! Actual arbitrary-length centered matrix words modulo the
literal F-term creation span. Every trace with two or more
copies of the chosen odd matrix is a relation; the surviving
single trace forms are Tr Z^b and Tr Z^b Ψ. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def relWord(N:ℕ):List Bool→OpMat N
  | []=>1
  | b::w=>(if b then relF N else relZ N)*relWord N w

lemma relF_Zpow(N b:ℕ):matEqRel (relF N*relZ N^b) (relZ N^b*relF N):=by
  induction b with
  | zero=>simpa using matEqRel_refl (relF N)
  | succ b ih=>
    have E:=matEqRel_mul_right ih (relZ N)
    have F:=matEqRel_mul_left (actual_centered_mixed_relation N) (matStable_pow (relZ_stable N) b)
    have G:matEqRel ((relF N*relZ N^b)*relZ N) (relZ N^b*(relZ N*relF N)):=
      matEqRel_trans E (by simpa only [←mul_assoc] using F)
    simpa only [mul_assoc,pow_succ] using G

theorem actual_relWord_normal(N:ℕ)(w:List Bool):
    matEqRel (relWord N w)
      (relZ N^(w.count false)*relF N^(w.count true)):=by
  induction w with
  | nil=>simpa [relWord] using matEqRel_refl (1:OpMat N)
  | cons q w ih=>
    cases q
    · have E:=matEqRel_mul_left ih (relZ_stable N)
      simpa [relWord,List.count_cons,pow_succ',mul_assoc] using E
    · have E:=matEqRel_mul_left ih (relF_stable N)
      have F:=matEqRel_mul_right (relF_Zpow N (w.count false)) (relF N^(w.count true))
      have G:=matEqRel_trans E (by simpa only [mul_assoc] using F)
      simpa [relWord,List.count_cons,pow_succ',mul_assoc] using G

lemma rel_normal_multiodd_zero(N b f:ℕ)(h:2≤f):
    matEqRel (relZ N^b*relF N^f) 0:=by
  have E:=matEqRel_mul_right (actual_centered_odd_relation N) (relF N^(f-2))
  have A:matEqRel (relF N^f) 0:=by
    have J:2+(f-2)=f:=by omega
    simpa only [←pow_add,J,zero_mul] using E
  simpa only [mul_zero] using matEqRel_mul_left A (matStable_pow (relZ_stable N) b)

theorem actual_relWord_multiodd(N:ℕ)(w:List Bool)(h:2≤w.count true):
    matEqRel (relWord N w) 0:=
  matEqRel_trans (actual_relWord_normal N w) (rel_normal_multiodd_zero N _ _ h)

theorem actual_multiodd_trace_relation(N:ℕ)(w:List Bool)(h:2≤w.count true)(v:Mix N):
    Matrix.trace (relWord N w) v∈relationSpan N:=by
  have E:=matEqRel_trace (actual_relWord_multiodd N w h) v
  simpa only [Matrix.trace_zero,LinearMap.zero_apply,sub_zero] using E

theorem actual_oneodd_trace_normal(N:ℕ)(w:List Bool)(h:w.count true=1)(v:Mix N):
    Matrix.trace (relWord N w) v-Matrix.trace (relZ N^(w.count false)*relF N) v∈relationSpan N:=by
  have E:=matEqRel_trace (actual_relWord_normal N w) v
  rwa [h,pow_one] at E

theorem actual_noodd_trace_normal(N:ℕ)(w:List Bool)(h:w.count true=0)(v:Mix N):
    Matrix.trace (relWord N w) v-Matrix.trace (relZ N^(w.count false)) v∈relationSpan N:=by
  have E:=matEqRel_trace (actual_relWord_normal N w) v
  rwa [h,pow_zero,mul_one] at E

#print axioms actual_relWord_normal
#print axioms actual_multiodd_trace_relation
#print axioms actual_oneodd_trace_normal
end AdS5CFT4.SUSY.CompactMixed
