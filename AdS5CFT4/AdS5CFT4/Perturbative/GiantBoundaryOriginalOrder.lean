import AdS5CFT4.Perturbative.GiantBoundaryPhysicalRE

/-! The actual source S normalization depends only on rapidity
difference, with the complete factor 1/(1+(u−v)²). This resolves
the order/sign conversion from the check-R reflection identity
to the momentum-reversal ordering of source Eq.3.40, on arbitrary
four-flavor two-impurity amplitudes. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantBoundary
open Complex

theorem sScale_diff(u v:ℝ):
    sScale u v=1/((((u-v:ℝ):ℂ))^2+1):=by
  let a:=Inum (mom u) (mom v)
  let d:ℂ:=((u-v:ℝ):ℂ)
  have P:Pnum (mom u) (mom v)=a*(d/I):=rapidity_ratio u v
  have D:den (mom u) (mom v)=a*d/I-a:=by
    have J:=num_D (mom u) (mom v)
    change a=Pnum (mom u) (mom v)-den (mom u) (mom v) at J
    rw [P] at J
    linear_combination J
  have E:den (mom v) (mom u)= -(a+a*d/I):=by
    have J:=num_sum (mom u) (mom v)
    change a+Pnum (mom u) (mom v)= -den (mom v) (mom u) at J
    rw [P] at J
    linear_combination J
  have N:a≠0:=Inum_ne u v
  have Q:d^2+1≠0:=by
    intro H
    have Z:=congrArg Complex.re H
    change (((u-v:ℝ):ℂ)^2+1).re=0 at Z
    simp [pow_two,Complex.mul_re] at Z
    nlinarith [sq_nonneg (u-v)]
  have J:-(den (mom u) (mom v)*den (mom v) (mom u))=
      (a/I)^2*(d^2+1):=by
    rw [D,E]
    field_simp [I_ne_zero]
    ring_nf
    rw [I_sq]
    ring
  unfold sScale
  change (a/I)^2/(-(den (mom u) (mom v)*den (mom v) (mom u)))=1/(d^2+1)
  rw [J]
  field_simp [N,I_ne_zero,Q]

theorem literalS_difference(u v s t:ℝ)(H:u-v=s-t)(f:PairWave):
    literalS u v f=literalS s t f:=by
  rw [literalS_bind,literalS_bind,sScale_diff,sScale_diff,H]
  unfold polynomialS
  rw [H]

/-- Source Eq.3.40, with the actual same input/output order of the
successive scattering processes. In the checked operator convention
the first event acts at the right; the two K's act at the reflecting
slot. -/
theorem source_left_order(u v:ℝ)(f:PairWave):
    actualK u (literalS v (-u) (actualK v (literalS (-u) (-v) f)))=
      literalS v u (actualK v (literalS u (-v) (actualK u f))):=by
  have A:literalS (-u) (-v) f=literalS v u f:=
    literalS_difference _ _ _ _ (by ring) f
  have B(g:PairWave):literalS u (-v) g=literalS v (-u) g:=
    literalS_difference _ _ _ _ (by ring) g
  rw [A,B]
  exact (source_boundary_Yang_Baxter v u f).symm

#print axioms sScale_diff
#print axioms source_left_order
end AdS5CFT4.Perturbative.GiantBoundary
