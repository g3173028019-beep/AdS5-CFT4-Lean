import AdS5CFT4.Gauge.DilatinoPoleOperator
/-! Two actual helicity-resolved regular EF radial spinors.
The two-component ODE is derived by acting with the original
four-by-four physical matrices, not imported as a scalar proxy. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoPole
open Matrix Complex AdS5CFT4.SUSY.SchurKK
open RNDirac (gamma)
def eig (e:ℂ):Fin 2→ℂ:=![1,e]
def seedP(e:ℂ):Spin→ℂ:=Sum.elim (eig e) (eig e)
def seedM(e:ℂ):Spin→ℂ:=Sum.elim (eig e) (-eig e)
def polar(e p q:ℂ):Spin→ℂ:=p • seedP e+q • seedM e
theorem radial_P(e:ℂ):gamma 0*ᵥseedP e=seedM e:=by
  ext j
  rcases j with j|j <;>fin_cases j <;>
    norm_num [RNDirac.gamma,RNDirac.gammaScale,Γ,radial,seedP,seedM,eig,
      Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.fromBlocks,Matrix.one_apply,Matrix.zero_apply,Matrix.vecHead,Matrix.vecTail]
theorem radial_M(e:ℂ):gamma 0*ᵥseedM e=seedP e:=by
  ext j
  rcases j with j|j <;>fin_cases j <;>
    norm_num [RNDirac.gamma,RNDirac.gammaScale,Γ,radial,seedP,seedM,eig,
      Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.fromBlocks,Matrix.one_apply,Matrix.zero_apply,Matrix.vecHead,Matrix.vecTail]
theorem time_P(e:ℂ):gamma 4*ᵥseedP e=seedM e:=by
  ext j
  rcases j with j|j <;>fin_cases j <;>
    norm_num [RNDirac.gamma,RNDirac.gammaScale,Γ,AdS5CFT4.SUSY.SchurKK.fourth,
      seedP,seedM,eig,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
      Fin.sum_univ_two,Matrix.fromBlocks,Matrix.one_apply,Matrix.zero_apply,Matrix.vecHead,Matrix.vecTail,Complex.I_mul_I] <;> rw [←mul_assoc,Complex.I_mul_I] <;> ring
theorem time_M(e:ℂ):gamma 4*ᵥseedM e= -seedP e:=by
  ext j
  rcases j with j|j <;>fin_cases j <;>
    norm_num [RNDirac.gamma,RNDirac.gammaScale,Γ,AdS5CFT4.SUSY.SchurKK.fourth,
      seedP,seedM,eig,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
      Fin.sum_univ_two,Matrix.fromBlocks,Matrix.one_apply,Matrix.zero_apply,Matrix.vecHead,Matrix.vecTail,Complex.I_mul_I] <;> rw [←mul_assoc,Complex.I_mul_I] <;> ring
theorem space_P {e:ℂ}(he:e^2=1):gamma 1*ᵥseedP e=e • seedP e:=by
  ext j
  rcases j with j|j <;>fin_cases j <;>
    norm_num [RNDirac.gamma,RNDirac.gammaScale,Γ,off,sig,AdS5CFT4.SUSY.pauli,
      seedP,eig,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.fromBlocks,Matrix.one_apply,Matrix.zero_apply,Matrix.vecHead,Matrix.vecTail] <;>
    first | linear_combination he | linear_combination -he
theorem space_M {e:ℂ}(he:e^2=1):gamma 1*ᵥseedM e= -e • seedM e:=by
  ext j
  rcases j with j|j <;>fin_cases j <;>
    norm_num [RNDirac.gamma,RNDirac.gammaScale,Γ,off,sig,AdS5CFT4.SUSY.pauli,
      seedM,eig,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.fromBlocks,Matrix.one_apply,Matrix.zero_apply,Matrix.vecHead,Matrix.vecTail] <;>
    first | linear_combination he | linear_combination -he
theorem polar_injective(e:ℂ):Function.Injective (fun (v : ℂ × ℂ) => polar e v.1 v.2):=by
  intro v w E
  have A:=congrFun E (Sum.inl (0:Fin 2))
  have B:=congrFun E (Sum.inr (0:Fin 2))
  simp [polar,seedP,seedM,eig,Pi.add_apply,Pi.smul_apply] at A B
  exact Prod.ext (by linear_combination (A+B)/2) (by linear_combination (A-B)/2)
theorem polar_zero(e p q:ℂ):polar e p q=0↔p=0∧q=0:=by
  constructor
  · intro H
    have E:polar e p q=polar e 0 0:=by simpa [polar]
    exact Prod.mk.inj (polar_injective e (a₁:=(p,q)) (a₂:=(0,0)) E)
  · rintro ⟨rfl,rfl⟩;simp [polar]
def rowP(L r m:ℝ)(k e p dq:ℂ):ℂ:=dq+(I*e*k*(L:ℂ)/(r:ℂ)-(m:ℂ))*p
def rowM(L f r D m:ℝ)(ω k e p q dp:ℂ):ℂ:=
    (f:ℂ)*dp+((D:ℂ)/2-2*I*ω)*p+(-I*e*k*(L:ℂ)/(r:ℂ)-(m:ℂ))*q
theorem actual_polar_reduced (L f r D m:ℝ)(ω k p q dp dq:ℂ)
    {e:ℂ}(he:e^2=1):
    reduced L f r D m ω k (polar e p q) (polar e dp dq)=
      polar e (rowP L r m k e p dq) (rowM L f r D m ω k e p q dp):=by
  unfold reduced Γv Γr polar rowP rowM a b
  simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,
    radial_P,radial_M,time_P,time_M,space_P he,space_M he,
    smul_add,smul_sub,smul_smul,smul_neg,neg_smul]
  push_cast
  module
theorem actual_equations_iff (L f r D m:ℝ)(ω k p q dp dq:ℂ){e:ℂ}(he:e^2=1):
    reduced L f r D m ω k (polar e p q) (polar e dp dq)=0↔
      rowP L r m k e p dq=0 ∧ rowM L f r D m ω k e p q dp=0:=by
  rw [actual_polar_reduced L f r D m ω k p q dp dq he,polar_zero]
#print axioms polar_injective
#print axioms actual_polar_reduced
#print axioms actual_equations_iff
end AdS5CFT4.Gauge.DilatinoPole
