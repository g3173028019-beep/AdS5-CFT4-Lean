import AdS5CFT4.SUSY.SuperTranslations
/-! A surface normal SO(2) rotation, and the simultaneous internal
SO(2) rotation. In the null twistor basis choose the spatial normal
plane so the Weyl rotation is diagonal; both weight eigenspaces have
signature (1,1) since H pairs the undotted and dotted rows of equal
weight. In the internal SU4 basis each of the two spinorial weights
has two components. The two diagonal matrices are twice the
Hermitian spin weights; the Lie-algebra rotation is i/2 times them.
This is a real supertwistor subalgebra, not a construction of the
interacting defect Hilbert space. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.Super.Surface

def tWeight : T4 → ℂ := Sum.elim ![1,-1] ![1,-1]
def fWeight (a:F4):ℂ:=if a.val<2 then 1 else -1
def JT:TMat:=diagonal tWeight
def JF:FMat:=diagonal fWeight

lemma weight_t_real(i:T4):star (tWeight i)=tWeight i:=by
 rcases i with i|i <;>fin_cases i <;>simp [tWeight]
lemma weight_f_real(i:F4):star (fWeight i)=fWeight i:=by
 fin_cases i <;> norm_num [fWeight]
lemma jt_star:JTᴴ=JT:=by
 ext i j;by_cases E:i=j
 · subst j;simp [JT,weight_t_real]
 · simp [JT,Matrix.diagonal_apply,E,Ne.symm E]
lemma jf_star:JFᴴ=JF:=by
 ext i j;by_cases E:i=j
 · subst j;simp [JF,weight_f_real]
 · simp [JF,Matrix.diagonal_apply,E,Ne.symm E]
lemma jt_H:JT*H=H*JT:=by
 ext i j
 simp only [JT,Matrix.diagonal_mul,Matrix.mul_diagonal]
 rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [tWeight,H,Matrix.one_apply]
lemma jt_trace:JT.trace=0:=by
 norm_num [JT,Matrix.trace, tWeight,Fintype.sum_sum_type,Fin.sum_univ_two]
lemma jf_trace:JF.trace=0:=by
 norm_num [JF,Matrix.trace,fWeight,Fin.sum_univ_succ]

def rotation:RawEven where
 a:=(Complex.I/2) • JT
 d:=(Complex.I/2) • JF
 real':=by
  constructor
  · rw [Matrix.conjTranspose_smul,jt_star,Matrix.smul_mul,Matrix.mul_smul,jt_H,
      show star (Complex.I/2) = -(Complex.I/2) by simp [Complex.star_def,neg_div],neg_smul,neg_add_cancel]
  constructor
  · rw [Matrix.conjTranspose_smul,jf_star,
      show star (Complex.I/2) = -(Complex.I/2) by simp [Complex.star_def,neg_div],neg_smul,neg_add_cancel]
  · simp [Matrix.trace_smul,jt_trace,jf_trace]

def chargedOdd (B:SpinFlavor):Prop:=JT*B=B*JF
theorem neutral_components (B:SpinFlavor):chargedOdd B ↔
 ∀ i j,tWeight i≠fWeight j→B i j=0:=by
 constructor
 · intro h i j E
   have h':tWeight i*B i j=B i j*fWeight j:=by
    simpa [JT,JF,Matrix.diagonal_mul,Matrix.mul_diagonal] using congrArg (fun M:SpinFlavor=>M i j) h
   have H:(tWeight i-fWeight j)*B i j=0:=by rw [sub_mul,mul_comm (fWeight j),h',sub_self]
   exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr E)
 · intro h
   ext i j
   simp only [chargedOdd,JT,JF,Matrix.diagonal_mul,Matrix.mul_diagonal]
   by_cases E:tWeight i=fWeight j
   · rw [E,mul_comm]
   · simp [h i j E]
theorem centralizer_odd (B:SpinFlavor):evenAction (proj rotation) B=0 ↔ chargedOdd B:=by
 rw [unchanged_odd_action]
 change ((Complex.I/2) • JT)*B-B*((Complex.I/2) • JF)=0 ↔ _
 rw [Matrix.smul_mul,Matrix.mul_smul,←smul_sub,smul_eq_zero]
 simp [chargedOdd,sub_eq_zero,Complex.I_ne_zero]

lemma charged_conj (B:SpinFlavor)(h:chargedOdd B):JF*Bᴴ=Bᴴ*JT:=by
 have Q:=congrArg Matrix.conjTranspose h
 rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,jt_star,jf_star] at Q
 exact Q.symm
lemma charged_lower(B:SpinFlavor)(h:chargedOdd B):JF*(Bᴴ*H)=(Bᴴ*H)*JT:=by
 rw [←Matrix.mul_assoc,charged_conj B h,Matrix.mul_assoc,jt_H,←Matrix.mul_assoc]
#print axioms rotation
#print axioms neutral_components
#print axioms centralizer_odd
#print axioms charged_lower
end AdS5CFT4.SUSY.Super.Surface
