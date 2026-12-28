import AdS5CFT4.Perturbative.QSCComplexLineSeeds
import AdS5CFT4.Perturbative.QSCActualTransferExistence

/-! Every entry of the actual iterated mixed-Q
finite-height matrix is polynomial in the complex
Laurent source parameter. This includes the exact
finite seed and physical factors at every rapidity,
not just one formal normalized step. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Polynomial

theorem paramPoly_fix {F:ℂ→ℂ→ℂ}(H:ParamPolynomial F)(z:ℂ):
    ParamPolynomial (fun u _=>F u z):=
  paramPoly_comp_right H (fun _=>z)

theorem paramPoly_eval_at {F:ℂ→ℂ→ℂ}(H:ParamPolynomial F)(z:ℂ):
    ∃P:Polynomial ℂ,∀u,F u z=P.eval u:=by
  obtain ⟨k,K⟩:=H
  obtain ⟨P,_,E⟩:=K z
  exact ⟨P,E⟩

theorem paramPoly_matrix_mul (A B:ℂ→Mat4)
    (P:∀a j,ParamPolynomial (fun u _=>A u a j))(Q:∀a j,ParamPolynomial (fun u _=>B u a j))
    (a j:Fin 4):ParamPolynomial (fun u _=>(A u*B u) a j):=by
  change ParamPolynomial (fun u _=>∑b:Fin 4,A u a b*B u b j)
  apply paramPoly_sum
  intro b _
  exact paramPoly_mul (P a b) (Q b j)

theorem LaurentLine.transferPoly(T:LaurentLine)(z:ℂ)(a j:Fin 4):
    ParamPolynomial (fun u _=>zTransfer (T.P u) (T.R u) z a j):=by
  change ParamPolynomial (fun u _=>(1:Mat4) a j+T.P u (z+I/2) a*T.R u (z+I/2) j)
  exact paramPoly_add (paramPoly_const (fun _=>(1:Mat4) a j))
    (paramPoly_mul (paramPoly_fix (T.PPoly a) _) (paramPoly_fix (T.RPoly j) _))

theorem LaurentLine.chainPoly(T:LaurentLine)(z:ℂ)(n:ℕ):
    ∀a j,ParamPolynomial (fun u _=>zChain (T.P u) (T.R u) z n a j):=by
  induction n with
  | zero => intro a j;exact paramPoly_const (fun _=>(1:Mat4) a j)
  | succ n ih =>
    intro a j
    exact paramPoly_matrix_mul _ _ ih (T.transferPoly (rising z n)) a j

theorem ComplexLineSeeds.fullPoly {T:LaurentLine}{k:ℕ}(S:ComplexLineSeeds T k)(z:ℂ)(Z:z≠0)(a j:Fin 4):
    ParamPolynomial (fun u _=>(S.at u).full z a j):=by
  have E(u:ℂ):(S.at u).full z a j=z^(kinH T.d j-kinM a)*((S j).seed u).B z⁻¹ a:=by
    rw [KinMatrixSeed.full_entry _ _ Z,S.matrix_entry]
  simp_rw [E]
  exact paramPoly_mul (paramPoly_const (fun _=>z^(kinH T.d j-kinM a)))
    (paramPoly_fix ((S j).poly a) z⁻¹)

def ComplexLineSeeds.finite {T:LaurentLine}{k:ℕ}(S:ComplexLineSeeds T k)(z:ℂ)(n:ℕ)(u:ℂ):Mat4:=
  zChain (T.P u) (T.R u) z n*(S.at u).full (rising z n)

theorem ComplexLineSeeds.finitePoly {T:LaurentLine}{k:ℕ}(S:ComplexLineSeeds T k)
    (z:ℂ)(Z:0<z.im)(n:ℕ)(a j:Fin 4):
    ∃P:Polynomial ℂ,∀u,S.finite z n u a j=P.eval u:=by
  have N:rising z n≠0:=upper_nonzero _ (by rw [rising_im];exact add_pos_of_pos_of_nonneg Z (Nat.cast_nonneg n))
  exact paramPoly_eval_at
    (paramPoly_matrix_mul _ _ (T.chainPoly z n) (S.fullPoly _ N) a j) 0

theorem ComplexLineSeeds.finiteDiff {T:LaurentLine}{k:ℕ}(S:ComplexLineSeeds T k)
    (z:ℂ)(Z:0<z.im)(n:ℕ)(a j:Fin 4):
    Differentiable ℂ (fun u=>S.finite z n u a j):=by
  obtain ⟨P,E⟩:=S.finitePoly z Z n a j
  simp_rw [E]
  exact P.differentiable

#print axioms ComplexLineSeeds.finitePoly
#print axioms ComplexLineSeeds.finiteDiff
end AdS5CFT4.Perturbative.QSC.MixedQ
