import AdS5CFT4.Perturbative.HolomorphicTracelessQuotient
/-! # Gauge invariance in the genuine SU(N) F-term quotient

Trace-free orthogonal projection is compatible with actual unitary
color conjugation. In particular, a determinant-one unitary preserves
the physical domain, metric and H kernel. Uniqueness now descends to
every polynomial invariant under the *actual SU(N)* HolomorphicFterm.gauge group.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicTraceless
open MvPolynomial Matrix Finset
open HolomorphicFterm
variable {F ι : Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem gauge_trace (U : Matrix ι ι ℂ) (hU : colorUnit U) (a : F) :
    HolomorphicFterm.gauge U (tr (ι:=ι) a)=tr a := by
  change HolomorphicFterm.gauge U (Matrix.trace (HolomorphicFterm.letter (ι:=ι) a))=_
  rw [AddMonoidHom.map_trace,actual_letter_change,Matrix.trace_mul_comm,←Matrix.mul_assoc,
    (constM_inv (F:=F) U hU).2,Matrix.one_mul]
  rfl

private theorem P_constM (U : Matrix ι ι ℂ) :
    ((constM U : Matrix ι ι (Poly F ι))).map P=constM U := by
  apply Matrix.ext
  intro i j
  simp [constM,P,HolomorphicUnitary.T_C]

theorem gauge_projection (U : Matrix ι ι ℂ) (hU : colorUnit U) (p : Poly F ι) :
    P (HolomorphicFterm.gauge U p)=HolomorphicFterm.gauge U (P p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [P,HolomorphicFterm.gauge,HolomorphicUnitary.T_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p x hp =>
    rcases x with ⟨a,i,j⟩
    have E :
      ((HolomorphicFterm.letter (ι:=ι) a).map (HolomorphicFterm.gauge U)).map P =
      ((HolomorphicFterm.letter (ι:=ι) a).map P).map (HolomorphicFterm.gauge U) := by
      rw [actual_letter_change,Matrix.map_mul,Matrix.map_mul,P_constM,P_constM,
        proj_letter,Matrix.map_sub,actual_letter_change,Matrix.mul_sub,
        Matrix.sub_mul]
      have J : (Matrix.scalar ι (C (c ι)*tr a) : Matrix ι ι (Poly F ι)).map (HolomorphicFterm.gauge U) =
          Matrix.scalar ι (C (c ι)*tr a) := by
        apply Matrix.ext
        intro r s
        by_cases hh : r=s
        · subst s
          rw [Matrix.map_apply,Matrix.scalar_apply,Matrix.diagonal_apply_eq]
          rw [map_mul,gauge_trace U hU]
          simp [HolomorphicFterm.gauge]
        · simp [Matrix.scalar_apply,hh]
      rw [J]
      rw [←AdS5CFT4.Perturbative.scalar_commutes_entries _ (constM U) (fun i j=>mul_comm _ _)]
      simp only [Matrix.mul_assoc,(constM_inv (F:=F) U hU).1,Matrix.mul_one]
      intro v w
      exact map_sub _ _ _
    rw [map_mul,map_mul,hp,map_mul,map_mul]
    exact congrArg (fun v : Poly F ι=>HolomorphicFterm.gauge U (P p)*v)
      (congrArg (fun A : Matrix ι ι (Poly F ι)=>A i j) E)

def SUInvariant (p : Slice F ι) : Prop :=
  ∀ U : Matrix ι ι ℂ, colorUnit U→U.det=1→HolomorphicFterm.gauge U p.val=p.val

theorem physical_SU_representative (p : Slice F ι) (hp : SUInvariant p) :
    ∃! q : Slice F ι,SUInvariant q ∧ HSU q=0 ∧ p-q∈FidealSU := by
  obtain ⟨q,hq,hu⟩ := actual_SU_representatives p
  have hfix : SUInvariant q := by
    intro U hU hdet
    have E := gauge_ideal U hU _ (FidealSU_val _ hq.2)
    change HolomorphicFterm.gauge U (p.val-q.val)∈Fideal at E
    rw [map_sub,hp U hU hdet] at E
    exact unique_representative _ _ (gauge_preserves_kernel U hU _ (congrArg Subtype.val hq.1))
      (congrArg Subtype.val hq.1) ((Ideal.Quotient.eq.mpr E).symm.trans
      (Ideal.Quotient.eq.mpr (FidealSU_val _ hq.2)))
  exact ⟨q,⟨hfix,hq⟩,fun r hr=>hu r hr.2⟩

#print axioms gauge_projection
#print axioms physical_SU_representative
end AdS5CFT4.Perturbative.HolomorphicTraceless
