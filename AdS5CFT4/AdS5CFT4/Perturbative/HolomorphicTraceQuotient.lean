import AdS5CFT4.Perturbative.HolomorphicGaugeInvariant
/-! # Actual trace/multitrace operators in the holomorphic F quotient

Arbitrary word length and flavor charge, no formal permutation algebra.
Gauge-invariance holds for literal color matrix words. Adjacent
noncommuting letter swaps differ by an actual member of the commutator
ideal, hence have the same unique one-loop harmonic representative.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicFterm
open Matrix MvPolynomial Finset
variable {F ι : Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]

def word : List F → Matrix ι ι (Poly F ι)
  | []=>1
  | a::w=>letter a*word w

def obs (w : List F) : Poly F ι := (word w : Matrix ι ι (Poly F ι)).trace

theorem word_append (u v : List F) :
    word (u++v)=(word u : Matrix ι ι (Poly F ι))*word v := by
  induction u with
  | nil => simp [word]
  | cons a u ih => simp [word,ih,Matrix.mul_assoc]

theorem gauge_word (U : Matrix ι ι ℂ) (h : colorUnit U) (w : List F) :
    (word w : Matrix ι ι (Poly F ι)).map (gauge U)=constM U*word w*constM Uᴴ := by
  have C:=constM_inv (F:=F) U h
  induction w with
  | nil =>
    simp only [word,Matrix.mul_one,C.1]
    exact Matrix.map_one (gauge U : Poly F ι→ₐ[ℂ] Poly F ι) (map_zero _) (map_one _)
  | cons a w ih =>
    rw [word,Matrix.map_mul,actual_letter_change,ih]
    calc
      _ = (constM U : Matrix ι ι (Poly F ι))*letter a*(constM Uᴴ*constM U)*word w*constM Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [C.2,Matrix.mul_one];simp only [Matrix.mul_assoc]

theorem actual_trace_invariant (w : List F) : invariant (obs w : Poly F ι) := by
  intro U hU
  unfold obs
  rw [AddMonoidHom.map_trace,gauge_word U hU,Matrix.trace_mul_comm,
    ←Matrix.mul_assoc,(constM_inv (F:=F) U hU).2,Matrix.one_mul]

theorem invariant_mul (p r : Poly F ι) (hp : invariant p) (hr : invariant r) : invariant (p*r) := by
  intro U hU
  rw [map_mul,hp U hU,hr U hU]

private theorem comm_entry_mem (a b : F) (i j : ι) :
    ((letter a*letter b-letter b*letter a) : Matrix ι ι (Poly F ι)) i j∈Fideal := by
  rcases lt_trichotomy a b with h|h|h
  · rw [←actual_gen (⟨(a,b),h⟩,i,j)]
    exact gen_mem _
  · subst b
    simp
  · have E := gen_mem (F:=F) (ι:=ι) (⟨(b,a),h⟩,i,j)
    rw [actual_gen,Matrix.sub_apply] at E
    rw [Matrix.sub_apply,←neg_sub]
    exact Submodule.neg_mem _ E

theorem swap_in_ideal (u v : List F) (a b : F) :
    (obs (u++a::b::v) : Poly F ι)-obs (u++b::a::v)∈Fideal := by
  unfold obs
  rw [word_append,word_append,←Matrix.trace_sub]
  simp only [word,←Matrix.mul_assoc]
  rw [show (word u*letter a*letter b*word v-word u*letter b*letter a*word v :
      Matrix ι ι (Poly F ι))=word u*(letter a*letter b-letter b*letter a)*word v by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro k _
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (comm_entry_mem a b k j))

/-- Exact representative exists in physical color invariants for every
word, and swapping adjacent letters does not change it. This is modulo
the algebraic F-term ideal only and does not assert a reduced scheme. -/
theorem actual_swap_representative (u v : List F) (a b : F) :
    ∃! p : Poly F ι,invariant p ∧ H p=0 ∧
       (obs (u++a::b::v)-p∈Fideal) ∧ (obs (u++b::a::v)-p∈Fideal) := by
  obtain ⟨p,hp,uniq⟩:=physical_representative (obs (ι:=ι) (u++a::b::v)) (actual_trace_invariant (ι:=ι) _)
  have E := Ideal.sub_mem Fideal hp.2.2 (swap_in_ideal u v a b)
  have h : (obs (u++a::b::v)-p)-(obs (u++a::b::v)-obs (u++b::a::v))=
      (obs (u++b::a::v):Poly F ι)-p := by ring
  rw [h] at E
  exact ⟨p,⟨hp.1,hp.2.1,hp.2.2,E⟩,fun r hr=>uniq r ⟨hr.1,hr.2.1,hr.2.2.1⟩⟩

#print axioms actual_trace_invariant
#print axioms swap_in_ideal
#print axioms actual_swap_representative
end AdS5CFT4.Perturbative.HolomorphicFterm
