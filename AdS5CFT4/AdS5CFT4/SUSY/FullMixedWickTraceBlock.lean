import AdS5CFT4.SUSY.FullMixedWickHistoryValidity

/-! Real-matrix (or complex field with chosen creation and
annihilation amplitudes) normal-ordered trace insertions.
At entry ij an annihilator is the adjoint of the creator ji,
NOT ij. This gives the true trace-contraction color metric.
Normal-ordering swaps only crossed odd letters; its
sign is the literal product over those crossings. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Matrix BigOperators
open SL2Finite (Ix PE E)
open scoped Classical

def transposeMode {K L N:ℕ}(q:MMode K L N):MMode K L N:=
  (q.1,q.2.2,q.2.1)

theorem trace_color_covariance {K L N:ℕ}(a b:Label K L)
    (i j k l:Fin N):
    suDelta (transposeMode (N:=N) (a,i,j)) (b,k,l)=
      if a=b then (if i=l∧j=k then 1 else 0)-
        (if i=j∧k=l then 1/(N:ℂ) else 0) else 0:=by
  rw [suDelta_read]
  by_cases H:a=b
  · subst b
    simp only [transposeMode,if_pos rfl]
    have T:trace (E (k,l):Matrix (Fin N) (Fin N) ℂ)=if k=l then 1 else 0:=by
      by_cases D:k=l
      · subst l;simp [E]
      · simp [E,Matrix.trace_single_eq_of_ne _ _ _ D,D]
    simp only [PE,Matrix.sub_apply,Matrix.smul_apply,T]
    by_cases A:i=l <;> by_cases B:j=k <;> by_cases C:i=j <;> by_cases D:k=l <;>
      simp [E,Matrix.single,Matrix.one_apply,A,B,C,D,
        eq_comm,and_comm]
  · simp [transposeMode,H]

def normalTokens {K L N:ℕ}(w:List (WickToken K L N)):List (WickToken K L N):=
  w.filter Prod.fst ++ w.filter (fun x=>!x.1)

def normalSign {K L N:ℕ}:List (WickToken K L N)→ℂ
  | []=>1
  | x::xs=>if x.1 then normalSign xs else
      (((xs.filter Prod.fst).map (fun y=>koszul x.2.2.1 y.2.2.1)).prod)*normalSign xs

/-- Actual fully normal-ordered single trace sum or product
of cycles. Each slot's creator/remover amplitudes encode
the specified external normalized mode wavefunctions. -/
structure WickTraceInsertion (K L:ℕ) where
  size : ℕ
  flavor : Fin size→Label K L
  graph : Equiv.Perm (Fin size)
  amp : Fin size→Bool→ℂ

abbrev WickChoice {K L:ℕ}(N:ℕ)(b:WickTraceInsertion K L):=
  Colors N b.size × (Fin b.size→Bool)

def traceRawTokens {K L N:ℕ}(tag:ℕ)(b:WickTraceInsertion K L)
    (u:WickChoice N b):List (WickToken K L N):=
  List.ofFn (fun i=>(u.2 i,tag,if u.2 i then colorWord b.flavor b.graph u.1 i
    else transposeMode (colorWord b.flavor b.graph u.1 i)))

def traceTermWeight {K L N:ℕ}(tag:ℕ)(b:WickTraceInsertion K L)(u:WickChoice N b):ℂ:=
  (∏i:Fin b.size,b.amp i (u.2 i))*normalSign (traceRawTokens tag b u)

def traceWickInsertion {K L N:ℕ}(tag:ℕ)(b:WickTraceInsertion K L):Op K L N:=
  ∑u:WickChoice N b,traceTermWeight tag b u • wickWord (normalTokens (traceRawTokens tag b u))

lemma normalTokens_from {K L N:ℕ}(w:List (WickToken K L N))(x:WickToken K L N)
    (h:x∈normalTokens w):x∈w:=by
  unfold normalTokens at h
  rcases List.mem_append.mp h with H|H
  · exact (List.mem_filter.mp H).1
  · exact (List.mem_filter.mp H).1

lemma pairwise_of_all_mem {α:Type*}(R:α→α→Prop)(l:List α)
    (h:∀x∈l,∀y∈l,R x y):l.Pairwise R:=by
  induction l with
  | nil=>simp
  | cons x xs IH=>
    rw [List.pairwise_cons]
    exact ⟨fun y hy=>h x (by simp) y (by simp [hy]),
      IH (fun a ha b hb=>h a (by simp [ha]) b (by simp [hb]))⟩

lemma normal_order_pairwise {K L N:ℕ}(w:List (WickToken K L N)):
    validOrder (fun x y=>x<y) (normalTokens w):=by
  unfold validOrder normalTokens
  rw [List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · apply pairwise_of_all_mem
    intro x hx y hy X Y
    have A: x.1=true:=(List.mem_filter.mp hx).2
    rw [A] at X
    contradiction
  · apply pairwise_of_all_mem
    intro x hx y hy X Y
    have A: (!y.1)=true:=(List.mem_filter.mp hy).2
    simp [Y] at A
  · intro x hx y hy X Y
    have A:x.1=true:=(List.mem_filter.mp hx).2
    rw [A] at X
    contradiction

lemma trace_token_tag {K L N:ℕ}(tag:ℕ)(b:WickTraceInsertion K L)(u:WickChoice N b)
    (x:WickToken K L N)(h:x∈normalTokens (traceRawTokens tag b u)):
    x.2.1=tag:=by
  have H:=normalTokens_from _ _ h
  unfold traceRawTokens at H
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp H
  rfl

#print axioms trace_color_covariance
#print axioms normal_order_pairwise
#print axioms trace_token_tag
end AdS5CFT4.SUSY.FullMixed
