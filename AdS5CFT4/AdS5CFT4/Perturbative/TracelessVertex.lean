import AdS5CFT4.Perturbative.TraceProduct

/-! # The trace U(1) drops out of the one-loop vertex

Two different projections must be addressed: the output fields are traceless
matrices and the two input matrix derivatives are traceless tangent derivatives.
The second statement is not the scalar identity Tr[A,B]=0: its entries are
noncommutative *endomorphisms under composition*. We prove it using commutation
of the actual matrix-coordinate partial derivatives on every polynomial.
This does not project the free Gaussian covariance for SU(N). -/
namespace AdS5CFT4.Perturbative
open Matrix
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem scalar_commutes_entries {S : Type*} [Ring S] (a : S) (A : Mat ι S)
    (h : ∀ i j, a * A i j = A i j * a) :
    Matrix.scalar ι a * A = A * Matrix.scalar ι a := by
  apply Matrix.ext
  intro i j
  simpa only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] using h i j

theorem bracket_sub_scalar {S : Type*} [Ring S] (A B : Mat ι S) (a b : S)
    (hA : ∀ i j, a * B i j = B i j * a) (hB : ∀ i j, b * A i j = A i j * b)
    (hab : a*b = b*a) :
    (A-Matrix.scalar ι a)*(B-Matrix.scalar ι b) -
      (B-Matrix.scalar ι b)*(A-Matrix.scalar ι a) = A*B-B*A := by
  have q : Matrix.scalar ι a * Matrix.scalar ι b = Matrix.scalar ι b * Matrix.scalar ι a := by
    rw [←map_mul,←map_mul,hab]
  simp only [sub_mul,mul_sub,scalar_commutes_entries a B hA,scalar_commutes_entries b A hB,q]
  abel

abbrev EndP (ι R : Type*) [CommRing R] := Module.End R (Pol ι R)
noncomputable def diffMat (f : Bool) : Mat ι (EndP ι R) :=
  fun i j => (MvPolynomial.pderiv (f,j,i)).toLinearMap

noncomputable def diffCenter (c : R) (f : Bool) : EndP ι R :=
  c • (diffMat f : Mat ι (EndP ι R)).trace

noncomputable def projectedDiff (c : R) (f : Bool) : Mat ι (EndP ι R) :=
  diffMat f - Matrix.scalar ι (diffCenter c f)

noncomputable def projectedLetter (c : R) (f : Bool) : Mat ι (Pol ι R) :=
  letter f - Matrix.scalar ι (MvPolynomial.C c * (letter f : Mat ι (Pol ι R)).trace)

theorem diff_commutes (f g : Bool) (i j k l : ι) :
    (diffMat f : Mat ι (EndP ι R)) i j * diffMat g k l =
      diffMat g k l * diffMat f i j := by
  apply LinearMap.ext
  intro p
  exact MvPolynomial.pderiv_comm _ _ p

theorem center_commutes (c : R) (f g : Bool) (i j : ι) :
    diffCenter c f * (diffMat g : Mat ι (EndP ι R)) i j =
      diffMat g i j * diffCenter c f := by
  simp only [diffCenter,smul_mul_assoc,mul_smul_comm,Matrix.trace,Matrix.diag_apply,
    Finset.sum_mul,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => diff_commutes f g a a i j)

theorem center_center (c d : R) (f g : Bool) :
    (diffCenter c f : EndP ι R) * diffCenter d g = diffCenter d g * diffCenter c f := by
  change diffCenter c f * (d • (diffMat g : Mat ι (EndP ι R)).trace) =
    (d • (diffMat g : Mat ι (EndP ι R)).trace) * diffCenter c f
  simp only [smul_mul_assoc,mul_smul_comm,Matrix.trace,Matrix.diag_apply,Finset.sum_mul,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => center_commutes c f g a a)

theorem projected_derivatives_commutator (c : R) :
    (projectedDiff c false : Mat ι (EndP ι R)) * projectedDiff c true -
      projectedDiff c true * projectedDiff c false = diffMat false*diffMat true-diffMat true*diffMat false := by
  exact bracket_sub_scalar _ _ _ _ (center_commutes c false true) (center_commutes c true false)
    (center_center c c false true)

theorem projected_fields_commutator (c : R) :
    comm (projectedLetter c false : Mat ι (Pol ι R)) (projectedLetter c true) =
      comm (letter false) (letter true) := by
  exact bracket_sub_scalar _ _ _ _ (fun i j => mul_comm _ _) (fun i j => mul_comm _ _) (mul_comm _ _)

noncomputable def applyOp (M : Mat ι (EndP ι R)) (p : Pol ι R) : Mat ι (Pol ι R) :=
  fun i j => M i j p

theorem diff_bracket_apply (p : Pol ι R) :
    applyOp (diffMat false*diffMat true - diffMat true*diffMat false) p = derivativeComm p := by
  apply Matrix.ext
  intro i k
  simp only [applyOp, Matrix.sub_apply, Matrix.mul_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    mul_apply_eq_comp, diffMat, Derivation.coeFn_coe, derivativeComm,part,Finset.sum_sub_distrib]

noncomputable def projectedLoop (c : R) (p : Pol ι R) : Pol ι R :=
  -(comm (projectedLetter c false) (projectedLetter c true) *
    applyOp (projectedDiff c false * projectedDiff c true -
      projectedDiff c true * projectedDiff c false) p).trace

/-- The physical traceless projection is c=1/N. In fact the commutators kill an
arbitrary multiple of the central fields and derivative; applies to every p. -/
theorem projectedLoop_eq (c : R) (p : Pol ι R) : projectedLoop c p = oneLoop p := by
  rw [projectedLoop,projected_fields_commutator,projected_derivatives_commutator,diff_bracket_apply,oneLoop]

theorem traceless_fields [Nonempty ι] (f : Bool) :
    (projectedLetter (1 / (Fintype.card ι : ℂ)) f : Mat ι (Pol ι ℂ)).trace = 0 := by
  have hn : (Fintype.card ι : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ((Fintype.card ι : ℕ) : Pol ι ℂ)*MvPolynomial.C ((1:ℂ)/(Fintype.card ι)) = 1 := by
    rw [←map_natCast (MvPolynomial.C : ℂ →+* Pol ι ℂ),←map_mul,mul_one_div_cancel hn,map_one]
  simp only [projectedLetter,Matrix.trace_sub,Matrix.scalar_apply,Matrix.trace_diagonal,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,h,one_mul,sub_self]

theorem traceless_derivatives [Nonempty ι] (f : Bool) :
    (projectedDiff (1 / (Fintype.card ι : ℂ)) f : Mat ι (EndP ι ℂ)).trace = 0 := by
  have hn : (Fintype.card ι : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [projectedDiff,diffCenter,Matrix.trace_sub,Matrix.scalar_apply,Matrix.trace_diagonal,
    Finset.sum_const,Finset.card_univ]
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul,mul_one_div_cancel hn,one_smul,sub_self]

/-- Multiplying by the trace letter commutes with the genuine quantum operator.
Here the trace is that of a flavor field, not an assumed central superselection rule. -/
theorem trace_factor (f : Bool) (p : Pol ι R) :
    oneLoop (p*obs [f]) = oneLoop p * obs [f] := by
  rw [oneLoop_product,oneLoop_channels]
  cases f <;>
    simp [channel,cuts,grad_obs,word,comm,mul_comm (oneLoop p)]

noncomputable def traceIdeal : Ideal (Pol ι R) :=
  Ideal.span ({obs [false],obs [true]} : Set (Pol ι R))

theorem traceIdeal_preserved (p : Pol ι R) (hp : p ∈ traceIdeal) : oneLoop p ∈ traceIdeal := by
  obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp hp
  rw [←h,oneLoop_add,trace_factor,trace_factor]
  exact Ideal.mem_span_pair.mpr ⟨oneLoop a,oneLoop b,rfl⟩

theorem quotient_congr (p q : Pol ι R)
    (h : Ideal.Quotient.mk traceIdeal p = Ideal.Quotient.mk traceIdeal q) :
    Ideal.Quotient.mk traceIdeal (oneLoop p) = Ideal.Quotient.mk traceIdeal (oneLoop q) := by
  apply Ideal.Quotient.eq.mpr
  rw [←oneLoop_sub]
  exact traceIdeal_preserved _ (Ideal.Quotient.eq.mp h)

/-- Well-defined reduced-coordinate operator: choice of polynomial extension off
the trace-free slice has no effect. -/
noncomputable def tracelessLoop (q : (Pol ι R) ⧸ traceIdeal) : (Pol ι R) ⧸ traceIdeal :=
  Ideal.Quotient.mk traceIdeal (oneLoop (Classical.choose (Ideal.Quotient.mk_surjective q)))

theorem tracelessLoop_on_representative (p : Pol ι R) :
    tracelessLoop (Ideal.Quotient.mk traceIdeal p) = Ideal.Quotient.mk traceIdeal (oneLoop p) :=
  quotient_congr _ _ (Classical.choose_spec (Ideal.Quotient.mk_surjective _))

end AdS5CFT4.Perturbative
#print axioms AdS5CFT4.Perturbative.projectedLoop_eq
#print axioms AdS5CFT4.Perturbative.traceless_fields

#print axioms AdS5CFT4.Perturbative.tracelessLoop_on_representative
