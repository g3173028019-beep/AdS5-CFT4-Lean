import AdS5CFT4.Perturbative.SL2FiniteDirectScatteringJet

/-! Strict derivative of one true finite-spin counting row, expressed
for arbitrary coordinate maps. The finite sum and its positive
noncompact scattering weights are explicit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real Finset

variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]

theorem drive_strict_jet {x:X}{f:X→ℝ}{d:X→L[ℝ]ℝ}(F:HasStrictFDerivAt f d x)(L:ℝ):
    HasStrictFDerivAt (fun z=>L*Real.arctan (2*f z)) (L • ((1/(1+(2*f x)^2)) • ((2:ℝ) • d))) x:=by
  exact (((F.const_mul 2).arctan).const_mul L)

theorem countingRow_jet {n:ℕ}{x:X}{g:X→ℝ}{dg:X→L[ℝ]ℝ}
    {r:Fin n→X→ℝ}{d:Fin n→X→L[ℝ]ℝ}(G:HasStrictFDerivAt g dg x)(G0:g x=0)
    (R:∀j,HasStrictFDerivAt (r j) (d j) x)(L:ℝ)(i:Fin n):
    HasStrictFDerivAt (fun z=>L*Real.arctan (2*r i z)+∑j,scatterLog (g z) (r i z) (r j z))
      (L • ((1/(1+(2*r i x)^2)) • ((2:ℝ) • d i))+
        ∑j,(1/(1+(r i x-r j x)^2)) • (d i-d j)) x:=by
  have A:=drive_strict_jet (R i) L
  have B (j:Fin n):HasStrictFDerivAt (fun z=>scatterLog (g z) (r i z) (r j z))
      ((1/(1+(r i x-r j x)^2)) • (d i-d j)) x:=scatter_strict_jet G G0 (R i) (R j)
  have S:=HasStrictFDerivAt.fun_sum (u:=univ) (fun j _=>B j)
  exact A.fun_add S

#print axioms countingRow_jet
end AdS5CFT4.Perturbative.SL2.Finite
