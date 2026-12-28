import AdS5CFT4.Perturbative.QSCHahnGaudinDeterminant
import AdS5CFT4.Perturbative.QSCHahnGaudinNonsingular
import Mathlib.LinearAlgebra.Matrix.PosDef
/-! # Actual positive Gaudin determinant, explicit real roots only.
The sign is independently fixed by the measured positive physical
Hessian. Taking norms of the exactly derived complex determinant
factorization yields the real ordered-pair expression. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Real Finset Matrix
open scoped BigOperators

theorem gaudin_posDef {n:ℕ}(r:Fin n→ℝ):(gaudinMatrix r).PosDef:=by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change (gaudinMatrix r).conjTranspose=gaudinMatrix r
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial]
    exact congrArg (fun M:Matrix (Fin n) (Fin n) ℝ=>M i j) (gaudin_symmetric r)
  · intro v H
    simpa only [star_trivial,dotProduct] using gaudin_positive r v H

theorem gaudin_det_positive {n:ℕ}(r:Fin n→ℝ):0 < (gaudinMatrix r).det:=(gaudin_posDef r).det_pos

theorem norm_complex_shift(x a:ℝ):‖(x:ℂ)+I*(a:ℂ)‖=Real.sqrt (x^2+a^2):=by
  simp [Complex.norm_def,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,pow_two]

theorem rootW_norm(n:ℕ)(i:Fin n):
    ‖rootW n i‖=∏j∈univ.erase i,|rootOrder n i-rootOrder n j|:=by
  unfold rootW omitQ
  rw [norm_prod]
  refine prod_congr rfl fun j _=>?_
  simp only [rootC,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem rootA_norm(n:ℕ)(i:Fin n):
    ‖I*rootA n i‖=((rootOrder n i)^2+1/4)*
      ∏j:Fin n,Real.sqrt (1+(rootOrder n i-rootOrder n j)^2):=by
  unfold rootA mQ
  rw [norm_mul,Complex.norm_I,one_mul,norm_mul,norm_pow,norm_prod]
  congr 1
  · have H:=norm_complex_shift (rootOrder n i) (1/2)
    unfold rootC
    push_cast at H
    rw [show (I:ℂ)*(1/2)=I/2 by ring] at H
    rw [H,Real.sq_sqrt (by positivity)]
    norm_num
  · refine prod_congr rfl fun j _=>?_
    have H:=norm_complex_shift (rootOrder n i-rootOrder n j) 1
    push_cast at H
    simp only [ofReal_one,mul_one,one_pow] at H
    rw [add_comm 1] 
    convert H using 2
    unfold rootC
    push_cast
    ring

theorem real_gaudin_product(n:ℕ):
    (gaudinMatrix (rootOrder n)).det=
      ((n+n).factorial:ℝ)*(∏i:Fin n,∏j∈univ.erase i,|rootOrder n i-rootOrder n j|)/
      ((∏i:Fin n,((rootOrder n i)^2+1/4))*
        ∏i:Fin n,∏j:Fin n,Real.sqrt (1+(rootOrder n i-rootOrder n j)^2)):=by
  have H:=congrArg norm (exact_gaudin_determinant n)
  simp only [Complex.norm_real,Real.norm_of_nonneg (gaudin_det_positive (rootOrder n)).le,
    norm_div,norm_mul,Complex.norm_natCast] at H
  rw [norm_prod,norm_prod] at H
  simp_rw [rootW_norm,rootA_norm] at H
  rw [prod_mul_distrib] at H
  exact H
end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.real_gaudin_product
