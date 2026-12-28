import AdS5CFT4.Perturbative.HolomorphicColorGauge
/-! # The actual gauge-invariant one-loop F-term quotient

Literal U(N) color conjugation preserves both the independently
measured Wick metric and the ideal of all commutator entries. The unique
harmonic representative of each invariant polynomial's F-term class
is itself invariant. Thus the unprojected algebraic result descends to
the physical holomorphic scalar gauge-invariant ring at one loop,
without falsely identifying the ordinary polynomial multiplication
of two harmonic representatives with the quotient product.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicFterm
open Matrix Finset MvPolynomial
open AdS5CFT4.Protected.Gaussian (inner)
variable {F ι : Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]

private theorem conj_prod {R : Type*} [Ring R] (A B X Y : Matrix ι ι R) (h : B*A=1) :
    (A*X*B)*(A*Y*B)=A*(X*Y)*B := by
  calc
    _=A*X*(B*A)*Y*B := by simp only [Matrix.mul_assoc]
    _=_ := by rw [h,Matrix.mul_one];simp only [Matrix.mul_assoc]

theorem gauge_gen (U : Matrix ι ι ℂ) (hU : colorUnit U) (e : Gen F ι) :
    gauge U (gen e)=((constM U*
      ((letter e.1.val.1)*letter e.1.val.2-letter e.1.val.2*letter e.1.val.1)*
      constM Uᴴ) : Matrix ι ι (Poly F ι)) e.2.1 e.2.2 := by
  rw [actual_gen]
  change (((letter e.1.val.1 : Matrix ι ι (Poly F ι))*letter e.1.val.2-
    letter e.1.val.2*letter e.1.val.1).map (gauge U)) e.2.1 e.2.2=_
  rw [Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,actual_letter_change,actual_letter_change,
    conj_prod _ _ _ _ (constM_inv U hU).2,conj_prod _ _ _ _ (constM_inv U hU).2,
    Matrix.mul_sub,Matrix.sub_mul]
  intro a b
  exact map_sub _ _ _

theorem gauge_gen_mem (U : Matrix ι ι ℂ) (hU : colorUnit U) (e : Gen F ι) :
    gauge U (gen e)∈Fideal := by
  rw [gauge_gen U hU]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro i _
  have E : (((letter e.1.val.1)*letter e.1.val.2-
    letter e.1.val.2*letter e.1.val.1) : Matrix ι ι (Poly F ι)) i j∈Fideal := by
    rw [←actual_gen (e.1,i,j)]
    exact gen_mem _
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ E)

theorem gauge_ideal (U : Matrix ι ι ℂ) (hU : colorUnit U) (p : Poly F ι) (hp : p∈Fideal) :
    gauge U p∈Fideal := by
  change p∈Submodule.span (Poly F ι) (Set.range (gen : Gen F ι→Poly F ι)) at hp
  induction hp using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨e,rfl⟩:=ha
    exact gauge_gen_mem U hU e
  | zero => simp
  | add a b _ _ ha hb => rw [map_add];exact Ideal.add_mem _ ha hb
  | smul c a _ ha =>
    change gauge U (c*a)∈Fideal
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ ha

private theorem constM_change (U V : Matrix ι ι ℂ) :
    (constM U : Matrix ι ι (Poly F ι)).map (gauge V)=constM U := by
  ext i j
  simp [constM,gauge,HolomorphicUnitary.T_C]

theorem gauge_inverse_X (U : Matrix ι ι ℂ) (hU : colorUnit U) (a : F) (i j : ι) :
    gauge U (gauge Uᴴ (X (a,i,j)))=X (a,i,j) := by
  have E : ((letter (ι:=ι) a).map (gauge Uᴴ)).map (gauge U)=letter a := by
    rw [actual_letter_change,Matrix.map_mul,Matrix.map_mul,constM_change,constM_change,actual_letter_change]
    have C := constM_inv (F:=F) U hU
    -- U†·(U Φ U†)·U
    rw [conjTranspose_conjTranspose]
    calc
      _ = (constM Uᴴ*constM U : Matrix ι ι (Poly F ι))*letter a*(constM Uᴴ*constM U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [C.2,Matrix.one_mul,Matrix.mul_one]
  exact congrArg (fun M : Matrix ι ι (Poly F ι)=>M i j) E

theorem gauge_inverse (U : Matrix ι ι ℂ) (hU : colorUnit U) (p : Poly F ι) :
    gauge U (gauge Uᴴ p)=p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [gauge,HolomorphicUnitary.T_C]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rcases i with ⟨a,i,j⟩
    rw [map_mul,map_mul,hp,gauge_inverse_X U hU]

theorem gauge_preserves_kernel (U : Matrix ι ι ℂ) (hU : colorUnit U)
    (p : Poly F ι) (hp : H p=0) : H (gauge U p)=0 := by
  rw [kernel_orthogonal]
  intro r hr
  calc
    _ = inner (gauge U (gauge Uᴴ r)) (gauge U p) := by rw [gauge_inverse U hU]
    _ = inner (gauge Uᴴ r) p := actual_gauge_isometry U hU _ _
    _ = 0 := (kernel_orthogonal p).mp hp _ (gauge_ideal Uᴴ (colorUnit_inv U hU) r hr)

def invariant (p : Poly F ι) : Prop := ∀ U : Matrix ι ι ℂ,colorUnit U→gauge U p=p

/-- Every actual invariant scalar polynomial has a unique invariant
harmonic representative in its class modulo the literal F-term ideal. -/
theorem physical_representative (p : Poly F ι) (hp : invariant p) :
    ∃! q : Poly F ι,invariant q ∧ H q=0 ∧ p-q∈Fideal := by
  obtain ⟨q,hq,hI⟩:=all_representatives p
  have hfix : invariant q := by
    intro U hU
    have E := gauge_ideal U hU _ hI
    rw [map_sub,hp U hU] at E
    exact unique_representative (gauge U q) q (gauge_preserves_kernel U hU q hq) hq
      ((Ideal.Quotient.eq.mpr E).symm.trans (Ideal.Quotient.eq.mpr hI))
  refine ⟨q,⟨hfix,hq,hI⟩,?_⟩
  intro r hr
  exact unique_representative r q hr.2.1 hq
    ((Ideal.Quotient.eq.mpr hr.2.2).symm.trans (Ideal.Quotient.eq.mpr hI))

#print axioms gauge_gen_mem
#print axioms gauge_inverse
#print axioms gauge_preserves_kernel
#print axioms physical_representative
end AdS5CFT4.Perturbative.HolomorphicFterm
