import AdS5CFT4.Protected.Mixed2244CrossedNormalization

/-! Evaluation of the actual tagged/spread polynomials is literally
the four external field insertions in the selected Gaussian
three-flavor sector; this readout connects the algebraic Gram to
the original complex coordinate integral. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial MeasureTheory
open scoped ComplexConjugate
variable {N:ℕ}

lemma eval_tag(a:Fin 3)(F:P N)(z:Fin 3×Edge N→ℂ):
 eval z (tag a F)=eval (fun e=>z (a,e)) F:=by
 unfold tag;rw [eval_rename];rfl
lemma eval_spread(a:Fin 3)(F:P N)(z:Fin 3×Edge N→ℂ):
 eval z (spread a F)=eval (fun e=>z (a,e)+z (2,e)) F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [spread]
 | add p q hp hq=>simp [map_add,hp,hq]
 | mul_X p e hp=>simp [map_mul,hp,spread_X]

/-- The two spectator sums are actual matrix coordinate sums, and
the three complex matrices are in their original product Gaussian
on all three N²-entry label sets. -/
theorem literal_crossed(F:P N):
 crossed2244 F=∫z:Fin 3×Edge N→ℂ,
  conj (eval (fun e=>z (0,e)) (tTrace N 2)*eval (fun e=>z (1,e)+z (2,e)) F)*
  (eval (fun e=>z (1,e)) (tTrace N 2)*eval (fun e=>z (0,e)+z (2,e)) F) ∂Gaussian.ensemble (Fin 3×Edge N):=by
 unfold crossed2244 Gaussian.inner
 simp_rw [map_mul,eval_tag,eval_spread]

#print axioms literal_crossed
end AdS5CFT4.Protected.OneBridge
