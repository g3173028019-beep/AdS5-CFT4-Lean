import AdS5CFT4.SUSY.SU2TwoLoopTraceVertex
import Mathlib.Data.Fin.Tuple.Basic
/-! Arbitrary-length actual adjoint scalar word derivative.
Three symbolic mark labels are separate from their color
matrix-unit indices, so the full ordered derivative sum is
independent of possible repeated flavors and repeated slots.
Existing physical SU projection and BKS matrix source are reused. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
abbrev MarkToken (K:ℕ):=Fin K⊕Fin 3
def tokenMat {K N:ℕ}(x:Fin 3→Ix N):MarkToken K→Mat N (Poly K N)
  | .inl a=>S a
  | .inr t=>PE (ic K N) (x t)
def cutCoeff {K:ℕ}(a:Fin K):MarkToken K→ℂ
  | .inl b=>δ a b
  | .inr _=>0
def markedProduct {K N n:ℕ}(x:Fin 3→Ix N)(w:Fin n→MarkToken K):Mat N (Poly K N):=
  (List.ofFn (fun i=>tokenMat x (w i))).prod
def markedTrace {K N n:ℕ}(x:Fin 3→Ix N)(w:Fin n→MarkToken K):Poly K N:=
  trace (markedProduct x w)
def fieldSlots {K n:ℕ}(w:Fin n→Fin K):Fin n→MarkToken K:=Sum.inl ∘ w
def wordTrace {K N n:ℕ}(w:Fin n→Fin K):Poly K N:=
  trace ((List.ofFn (fun i=>S (N:=N) (w i))).prod)
def mark {K n:ℕ}(w:Fin n→MarkToken K)(i:Fin n)(t:Fin 3):Fin n→MarkToken K:=
  Function.update w i (Sum.inr t)

lemma token_dm {K N:ℕ}(a:Fin K)(x:Fin 3→Ix N)(k:Fin 3)(t:MarkToken K):
    dm a (x k) (tokenMat x t)=cutCoeff a t • tokenMat x (Sum.inr k):=by
  cases t <;>simp [tokenMat,cutCoeff,dm_S,dm_PE]
lemma product_cons {K N n:ℕ}(x:Fin 3→Ix N)(a:MarkToken K)(w:Fin n→MarkToken K):
    markedProduct x (Fin.cons a w)=tokenMat x a*markedProduct x w:=by
  simp [markedProduct,List.ofFn_succ]
lemma dm_one {K N:ℕ}(a:Fin K)(p:Ix N):dm a p (1:Mat N (Poly K N))=0:=by
  ext i j
  by_cases E:i=j <;>simp [dm,Matrix.one_apply,E]
theorem actual_marked_dm {K N n:ℕ}(a:Fin K)(x:Fin 3→Ix N)(k:Fin 3)(w:Fin n→MarkToken K):
    dm a (x k) (markedProduct x w)=∑i:Fin n,cutCoeff a (w i) • markedProduct x (mark w i k) :=by
  induction n with
  | zero=>simp [markedProduct,dm_one]
  | succ n IH=>
    rw [←Fin.cons_self_tail w,product_cons,dm_mul,token_dm,IH,Fin.sum_univ_succ]
    simp only [mark,Fin.cons_zero,Fin.cons_succ,Fin.update_cons_zero,←Fin.cons_update,product_cons,
      smul_mul_assoc,Finset.mul_sum,mul_smul_comm]

theorem actual_marked_derivative {K N n:ℕ}(a:Fin K)(x:Fin 3→Ix N)(k:Fin 3)(w:Fin n→MarkToken K):
    pderiv (a,x k) (markedTrace x w)=∑i:Fin n,cutCoeff a (w i) • markedTrace x (mark w i k) :=by
  unfold markedTrace
  rw [dm_trace,actual_marked_dm,Matrix.trace_sum]
  simp [Matrix.trace_smul]

lemma word_as_marked {K N n:ℕ}(x:Fin 3→Ix N)(w:Fin n→Fin K):
    markedTrace x (fieldSlots w)=wordTrace (N:=N) w:=rfl

def tripleMarked {K n:ℕ}(w:Fin n→Fin K)(i j k:Fin n):Fin n→MarkToken K:=
  mark (mark (mark (fieldSlots w) i 0) j 1) k 2
def tripleWeight {K n:ℕ}(a b c:Fin K)(w:Fin n→Fin K)(i j k:Fin n):ℂ:=
  cutCoeff a (fieldSlots w i)*cutCoeff b ((mark (fieldSlots w) i 0) j)*
    cutCoeff c ((mark (mark (fieldSlots w) i 0) j 1) k)

theorem actual_triple_marked {K N n:ℕ}(a b c:Fin K)(x:Fin 3→Ix N)(w:Fin n→Fin K):
    pderiv (c,x 2) (pderiv (b,x 1) (pderiv (a,x 0) (wordTrace (N:=N) w)))=
      ∑i:Fin n,∑j:Fin n,∑k:Fin n,tripleWeight a b c w i j k • markedTrace x (tripleMarked w i j k) :=by
  rw [←word_as_marked x w]
  simp only [actual_marked_derivative,map_sum,pd_smul,Finset.smul_sum,smul_smul,mul_assoc,tripleWeight,tripleMarked]

theorem triple_weight_exact {K n:ℕ}(a b c:Fin K)(w:Fin n→Fin K)(i j k:Fin n):
    tripleWeight a b c w i j k=
    if i≠j∧i≠k∧j≠k then δ a (w i)*δ b (w j)*δ c (w k) else 0:=by
  unfold tripleWeight mark
  by_cases I:i=j
  · subst j;simp [cutCoeff]
  · by_cases J:i=k
    · subst k;simp [Function.update_of_ne I,cutCoeff,I]
    · by_cases L:j=k
      · subst k;simp [cutCoeff,I]
      · simp [Function.update_of_ne (Ne.symm I),Function.update_of_ne (Ne.symm J),
          Function.update_of_ne (Ne.symm L),fieldSlots,cutCoeff,I,J,L]

#print axioms actual_marked_dm
#print axioms actual_triple_marked
#print axioms triple_weight_exact
end AdS5CFT4.SUSY.SU2TwoLoop
