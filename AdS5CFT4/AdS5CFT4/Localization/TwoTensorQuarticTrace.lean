import AdS5CFT4.Localization.TwoTensorRep
/-! Exact symmetrized quartic trace of the two-fundamental color
representation. Both swap and ordinary matrix-product traces are
expanded, independently of character formulas or Casimir tables. -/
noncomputable section
open Matrix
open scoped Kronecker
namespace AdS5CFT4.Localization.TwoTensorRep
def trace4 {N:ℕ}(A B C D:M N):ℂ:=(A*B*C*D).trace
theorem trace4_eq {N:ℕ}(A B C D:M N):trace4 A B C D=(A*B*C*D).trace:=rfl
def fund4 {N:ℕ}(A B C D:M N):ℂ:=
  (trace4 A B C D+trace4 A B D C+trace4 A C B D+trace4 A C D B+trace4 A D B C+trace4 A D C B)/6
def pair4 {N:ℕ}(A B C D:M N):ℂ:=((A*B).trace*(C*D).trace+
  (A*C).trace*(B*D).trace+(A*D).trace*(B*C).trace)/3
def word {N:ℕ}(A B C D:M N):K N:=gen A*gen B*gen C*gen D
def projWord {N:ℕ}(e:ℂ)(A B C D:M N):ℂ:=(proj e*word A B C D).trace
def rep4 {N:ℕ}(e:ℂ)(A B C D:M N):ℂ:=
  (projWord e A B C D+projWord e A B D C+projWord e A C B D+
   projWord e A C D B+projWord e A D B C+projWord e A D C B)/6

theorem rotate4 {N:ℕ}(A B C D:M N):trace4 A B C D=trace4 B C D A:=by
  unfold trace4
  rw [show A*B*C*D=A*(B*C*D) by simp only [Matrix.mul_assoc],Matrix.trace_mul_comm]
theorem rotate4_2 {N:ℕ}(A B C D:M N):trace4 A B C D=trace4 C D A B:=
  (rotate4 A B C D).trans (rotate4 B C D A)
theorem rotate4_3 {N:ℕ}(A B C D:M N):trace4 A B C D=trace4 D A B C:=
  (rotate4 A B C D).trans (rotate4_2 B C D A)

theorem ordinary_word{N:ℕ}(A B C D:M N)(A0:A.trace=0)(B0:B.trace=0)(C0:C.trace=0)(D0:D.trace=0):
    (word A B C D).trace=2*N*trace4 A B C D+6*pair4 A B C D:=by
  unfold word gen trace4 pair4
  simp only [Matrix.add_mul,Matrix.mul_add,←Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.trace_add,Matrix.trace_kronecker,Matrix.trace_one,Fintype.card_fin,
    A0,B0,C0,D0,zero_mul,mul_zero,zero_add,add_zero]
  ring

theorem swapped_word{N:ℕ}(A B C D:M N):
    ((swap N)*word A B C D).trace=
      8*trace4 A B C D+2*(trace4 A B D C+trace4 A C B D+trace4 A C D B+trace4 A D B C):=by
  unfold word gen
  simp only [Matrix.add_mul,Matrix.mul_add,←Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.trace_add,swap_trace_kronecker,←Matrix.mul_assoc]
  change _=_
  -- Align literal products with their cyclic trace representatives.
  simp only [←trace4_eq]
  simp only [rotate4 B A C D,
    rotate4 B A D C,
    rotate4_2 B C A D,
    rotate4_3 B C D A,
    rotate4_2 B D A C,
    rotate4_3 B D C A,
    rotate4 C A B D,
    rotate4 C A D B,
    rotate4_2 C B A D,
    rotate4_3 C B D A,
    rotate4_2 C D A B,
    rotate4_3 C D B A,
    rotate4 D A B C,
    rotate4 D A C B,
    rotate4_2 D B A C,
    rotate4_3 D B C A,
    rotate4_2 D C A B,
    rotate4_3 D C B A]
  ring

theorem pair4_reorder{N:ℕ}(A B C D:M N):
    pair4 A B D C=pair4 A B C D ∧ pair4 A C B D=pair4 A B C D ∧
      pair4 A C D B=pair4 A B C D ∧ pair4 A D B C=pair4 A B C D ∧ pair4 A D C B=pair4 A B C D:=by
  have CB:=Matrix.trace_mul_comm C B
  have DC:=Matrix.trace_mul_comm D C
  have DB:=Matrix.trace_mul_comm D B
  unfold pair4
  simp only [CB,DC,DB]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>ring

theorem actual_rep4 {N:ℕ}(e:ℂ)(A B C D:M N)(A0:A.trace=0)(B0:B.trace=0)(C0:C.trace=0)(D0:D.trace=0):
    rep4 e A B C D=((N:ℂ)+8*e)*fund4 A B C D+3*pair4 A B C D:=by
  unfold rep4 projWord
  simp only [actual_projected_trace,ordinary_word _ _ _ _ A0 B0 C0 D0,ordinary_word _ _ _ _ A0 B0 D0 C0,
    ordinary_word _ _ _ _ A0 C0 B0 D0,ordinary_word _ _ _ _ A0 C0 D0 B0,ordinary_word _ _ _ _ A0 D0 B0 C0,
    ordinary_word _ _ _ _ A0 D0 C0 B0,swapped_word]
  obtain ⟨H1,H2,H3,H4,H5⟩:=pair4_reorder A B C D
  rw [H1,H2,H3,H4,H5]
  unfold fund4
  ring
#print axioms actual_rep4
end AdS5CFT4.Localization.TwoTensorRep
