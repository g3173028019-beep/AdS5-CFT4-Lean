import AdS5CFT4.SUSY.BMNMatrixPhysicalFields
import AdS5CFT4.SUSY.BMNMatrixParityProduct
/-! Actual polynomial matrix words with constant COMPLEX
coefficients, not arbitrary scalar-coordinate coefficients
(which need not be gauge invariant). Their traces and products
of traces make a genuine Q/grade stable multitrace sector of
the selected classical BMN complex. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Matrix Finset
open scoped Classical BigOperators

inductive WordAlg (N:ℕ):PMat N→Prop
  | zero : WordAlg N 0
  | one : WordAlg N 1
  | letter (l:Letter):WordAlg N (field N l)
  | add {X Y}:WordAlg N X→WordAlg N Y→WordAlg N (X+Y)
  | mul {X Y}:WordAlg N X→WordAlg N Y→WordAlg N (X*Y)
  | smul (z:ℂ) {X}:WordAlg N X→WordAlg N (algebraMap ℂ (R N) z • X)

lemma wordAlg_neg {N:ℕ} {X:PMat N} (H:WordAlg N X):WordAlg N (-X):=by
  simpa using WordAlg.smul (-1) H
lemma wordAlg_sub {N:ℕ} {X Y:PMat N} (H:WordAlg N X) (J:WordAlg N Y):WordAlg N (X-Y):=by
  rw [sub_eq_add_neg]
  exact WordAlg.add H (wordAlg_neg J)
lemma wordAlg_sum {N:ℕ} {I:Type*} (s:Finset I) (f:I→PMat N)
    (H:∀i∈s,WordAlg N (f i)):WordAlg N (∑i∈s,f i):=by
  induction s using Finset.induction_on with
  | empty=>simpa using WordAlg.zero (N:=N)
  | insert i s h IH=>
    rw [sum_insert h]
    exact WordAlg.add (H i (mem_insert_self _ _)) (IH (fun j hj=>H j (mem_insert_of_mem hj)))

theorem Q_field_word (N:ℕ) (l:Letter):WordAlg N (matQ N (field N l)):=by
  rcases l with (m|m)|u
  · change WordAlg N (matQ N (φP N m))
    rw [mat_Q_phi]
    exact WordAlg.zero
  · change WordAlg N (matQ N (ψP N m))
    rw [mat_Q_psi,br]
    exact wordAlg_sub
      (WordAlg.mul (WordAlg.letter (.inl (.inl (m+1)))) (WordAlg.letter (.inl (.inl (m+2)))))
      (WordAlg.mul (WordAlg.letter (.inl (.inl (m+2)))) (WordAlg.letter (.inl (.inl (m+1)))))
  · change WordAlg N (matQ N (fP N))
    rw [mat_Q_f]
    apply wordAlg_sum
    intro m _
    unfold br
    exact wordAlg_sub
      (WordAlg.mul (WordAlg.letter (.inl (.inl m))) (WordAlg.letter (.inl (.inr m))))
      (WordAlg.mul (WordAlg.letter (.inl (.inr m))) (WordAlg.letter (.inl (.inl m))))

theorem wordAlg_stable {N:ℕ} {X:PMat N} (H:WordAlg N X):
    WordAlg N (matQ N X)∧WordAlg N (matParity N X) := by
  induction H with
  | zero=>simp only [map_zero];exact ⟨WordAlg.zero,WordAlg.zero⟩
  | one=>
    have E:=matQ_scalar N 1
    have F:=matParity_scalar N 1
    simp only [map_one] at E F
    rw [E,F]
    exact ⟨WordAlg.zero,WordAlg.one⟩
  | letter l=>
    refine ⟨Q_field_word N l,?_⟩
    rw [actual_field_parity]
    rcases l with (m|m)|u
    · simpa [letterParity] using WordAlg.letter (N:=N) (.inl (.inl m))
    · simpa [letterParity] using wordAlg_neg (WordAlg.letter (N:=N) (.inl (.inr m)))
    · simpa [letterParity] using WordAlg.letter (N:=N) (.inr u)
  | add HX HY ihx ihy =>
    simp only [map_add]
    exact ⟨WordAlg.add ihx.1 ihy.1,WordAlg.add ihx.2 ihy.2⟩
  | mul HX HY ihx ihy =>
    rw [mat_Q_prod,matParity_mul]
    exact ⟨WordAlg.add (WordAlg.mul ihx.1 HY) (WordAlg.mul ihx.2 ihy.1),WordAlg.mul ihx.2 ihy.2⟩
  | smul z HX ih =>
    simp only [map_smul]
    exact ⟨WordAlg.smul z ih.1,WordAlg.smul z ih.2⟩

inductive TraceAlg (N:ℕ):Poly N→Prop
  | zero : TraceAlg N 0
  | one : TraceAlg N 1
  | trace {X}:WordAlg N X→TraceAlg N (trace X)
  | add {a b}:TraceAlg N a→TraceAlg N b→TraceAlg N (a+b)
  | mul {a b}:TraceAlg N a→TraceAlg N b→TraceAlg N (a*b)
  | smul (z:ℂ) {a}:TraceAlg N a→TraceAlg N (algebraMap ℂ (R N) z • a)

theorem traceAlg_stable {N:ℕ} {a:Poly N} (H:TraceAlg N a):
    TraceAlg N (polyQ N a)∧TraceAlg N (polyParity N a):=by
  induction H with
  | zero=>simp only [map_zero];exact ⟨TraceAlg.zero,TraceAlg.zero⟩
  | one=>
    have E:=polyQ_scalar N 1
    have F:=polyParity_scalar N 1
    simp only [map_one] at E F
    rw [E,F]
    exact ⟨TraceAlg.zero,TraceAlg.one⟩
  | trace HX=>
    rw [Q_trace,parity_trace]
    exact ⟨TraceAlg.trace (wordAlg_stable HX).1,TraceAlg.trace (wordAlg_stable HX).2⟩
  | add Ha Hb iha ihb =>
    simp only [map_add]
    exact ⟨TraceAlg.add iha.1 ihb.1,TraceAlg.add iha.2 ihb.2⟩
  | mul Ha Hb iha ihb =>
    rw [poly_Q_prod,polyParity_mul]
    exact ⟨TraceAlg.add (TraceAlg.mul iha.1 Hb) (TraceAlg.mul iha.2 ihb.1),TraceAlg.mul iha.2 ihb.2⟩
  | smul z Ha ih=>
    simp only [map_smul]
    exact ⟨TraceAlg.smul z ih.1,TraceAlg.smul z ih.2⟩

#print axioms Q_field_word
#print axioms wordAlg_stable
#print axioms traceAlg_stable
end AdS5CFT4.SUSY.BMNMatrix
