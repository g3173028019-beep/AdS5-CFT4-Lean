import Mathlib
/-! # Actual SU(2) lifts for lens-space holonomies
The unit real quaternion model is proved equivalent to the actual
2×2 complex determinant-one unitary matrices, including the converse.
This supports classifying almost-commuting holonomies without
assuming a diagonal representative. Razamat--Willett 1307.4381v2
§§2.3–2.4 and §3. -/
noncomputable section
open Matrix Complex
open scoped Quaternion
namespace AdS5CFT4.Localization.LensHolonomy
abbrev Q:=ℍ[ℝ]
abbrev Mat:=Matrix (Fin 2) (Fin 2) ℂ
def qMat(q:Q):Mat:=
    !![⟨q.re,q.imI⟩,⟨q.imJ,q.imK⟩;⟨-q.imJ,q.imK⟩,⟨q.re,-q.imI⟩]
def SU2Like(A:Mat):Prop:=Aᴴ*A=1∧A.det=1
theorem qMat_injective:Function.Injective qMat:=by
  intro q r H
  have A:=congrArg (fun A:Mat↦A 0 0) H
  have B:=congrArg (fun A:Mat↦A 0 1) H
  apply Quaternion.ext
  · exact congrArg Complex.re A
  · exact congrArg Complex.im A
  · exact congrArg Complex.re B
  · exact congrArg Complex.im B
theorem qMat_one:qMat 1=1:=by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [qMat,Matrix.one_apply]
theorem qMat_neg(q:Q):qMat (-q)= -qMat q:=by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [qMat]
theorem qMat_mul(q r:Q):qMat (q*r)=qMat q*qMat r:=by
  ext i j
  fin_cases i <;>fin_cases j <;>apply Complex.ext <;>
    simp [qMat,Matrix.mul_apply,Fin.sum_univ_two,Quaternion.re_mul,Quaternion.imI_mul,
      Quaternion.imJ_mul,Quaternion.imK_mul,Complex.mul_re,Complex.mul_im] <;> ring
theorem qMat_star(q:Q):qMat (star q)=(qMat q)ᴴ:=by
  ext i j
  fin_cases i <;>fin_cases j <;>apply Complex.ext <;>
    simp [qMat,Matrix.conjTranspose_apply,Complex.star_def]
theorem qMat_det(q:Q):(qMat q).det=((Quaternion.normSq q:ℝ):ℂ):=by
  rw [Matrix.det_fin_two,Quaternion.normSq_def']
  apply Complex.ext <;>
    simp [qMat,pow_two,Complex.mul_re,Complex.mul_im] <;>ring
theorem qMat_pow(q:Q)(r:ℕ):qMat (q^r)=(qMat q)^r:=by
  induction r with
  | zero=>simp [qMat_one]
  | succ r ih=>rw [pow_succ,qMat_mul,ih,pow_succ]
theorem qMat_unit(q:Q)(H:Quaternion.normSq q=1):SU2Like (qMat q):=by
  constructor
  · rw [←qMat_star,←qMat_mul,Quaternion.star_mul_self,H]
    simpa using qMat_one
  · simp [qMat_det,H]
def adj2(A:Mat):Mat:=!![A 1 1,-A 0 1;-A 1 0,A 0 0]
theorem adj2_right(A:Mat):A*adj2 A=A.det•(1:Mat):=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [adj2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two,Matrix.one_apply] <;>ring
theorem unitary_adj(A:Mat)(H:SU2Like A):Aᴴ=adj2 A:=by
  have E:A*adj2 A=1:=by rw [adj2_right,H.2,one_smul]
  calc Aᴴ=Aᴴ*(A*adj2 A):=by rw [E,mul_one]
      _=(Aᴴ*A)*adj2 A:=by rw [Matrix.mul_assoc]
      _=adj2 A:=by rw [H.1,one_mul]
def readQ(A:Mat):Q:=⟨(A 0 0).re,(A 0 0).im,(A 0 1).re,(A 0 1).im⟩
theorem matrix_read(A:Mat)(H:SU2Like A):qMat (readQ A)=A:=by
  have E:=unitary_adj A H
  have X:star (A 0 0)=A 1 1:=by
    have J:=congrArg (fun M:Mat↦M 0 0) E
    simpa [adj2,Matrix.conjTranspose_apply] using J
  have Y:star (A 0 1)= -A 1 0:=by
    have J:=congrArg (fun M:Mat↦M 1 0) E
    simpa [adj2,Matrix.conjTranspose_apply] using J
  ext i j
  fin_cases i <;>fin_cases j <;>apply Complex.ext <;>
    simp [qMat,readQ]
  · have K:=congrArg Complex.re Y
    simp [Complex.star_def] at K;linarith
  · have K:=congrArg Complex.im Y
    simp [Complex.star_def] at K;linarith
  · have K:=congrArg Complex.re X
    simpa [Complex.star_def] using K
  · have K:=congrArg Complex.im X
    simpa [Complex.star_def] using K
theorem read_unit(A:Mat)(H:SU2Like A):Quaternion.normSq (readQ A)=1:=by
  have E:=qMat_det (readQ A)
  rw [matrix_read A H,H.2] at E
  exact_mod_cast E.symm
theorem actual_SU2(A:Mat):SU2Like A↔∃q:Q,Quaternion.normSq q=1∧qMat q=A:=by
  constructor
  · intro H;exact ⟨readQ A,read_unit A H,matrix_read A H⟩
  · rintro ⟨q,Q,H⟩
    rw [←H];exact qMat_unit q Q
#print axioms qMat_mul
#print axioms qMat_det
#print axioms actual_SU2
end AdS5CFT4.Localization.LensHolonomy
