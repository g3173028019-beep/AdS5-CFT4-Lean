import AdS5CFT4.Localization.DefectSU2MomentMeasure
import AdS5CFT4.Localization.DefectTopGram
/-! Arbitrary finite scalar degree in the selected SU(2) localized
single-letter moment sector. The functional is the actual positive
measure, never a truncated Taylor ansatz. General multitrace
operator identification at finite color is not supplied. -/
noncomputable section
open Real MeasureTheory Polynomial
namespace AdS5CFT4.Localization.DefectSU2Measure
open DefectTopFunctional DefectFiniteLoop

def scaled(z:ℝ)(p:ℝ[X]):ℝ[X]:=p.comp (C (scale z)*X)
theorem scaled_eval(z:ℝ)(p:ℝ[X])(x:ℝ):(scaled z p).eval x=p.eval (scale z*x):=by simp [scaled,eval_comp]
theorem scaled_ne{z:ℝ}(Z:0<z){p:ℝ[X]}(P:p≠0):scaled z p≠0:=by
  intro H
  have S:0<scale z:=by unfold scale;positivity
  have T:=congrArg (fun q:ℝ[X]↦q.comp (C (scale z)⁻¹*X)) H
  unfold scaled at T
  rw [comp_assoc,zero_comp] at T
  have E:(C (scale z)*X).comp (C (scale z)⁻¹*X)=X:=by
    rw [mul_comp,C_comp,X_comp,←mul_assoc,←C_mul,mul_inv_cancel₀ S.ne',C_1,one_mul]
  rw [E,comp_X] at T
  exact P T

def read(z:ℝ)(p:ℝ[X]):ℝ:=((z/2)*gaussian (scaled z p)+gaussian (X^2*scaled z p))/(1+z/2)
def F(z:ℝ):Functional where
  toFun:=read z
  map_add':=fun p q↦by
    unfold read scaled
    rw [add_comp,mul_add,map_add,map_add];ring
  map_smul':=fun r p↦by
    simp only [read,scaled,Polynomial.smul_eq_C_mul,mul_comp,C_comp]
    rw [show X^2*(C r*p.comp (C (scale z)*X))=C r*(X^2*p.comp (C (scale z)*X)) by ring]
    simp only [←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,RingHom.id_apply]
    ring
theorem physical_read(z:ℝ)(p:ℝ[X]):F z p=∫x:ℝ,p.eval (scale z*x)*weight z x ∂stdGaussian:=by
  change read z p=_
  unfold read
  have A:Integrable (fun x:ℝ↦(scaled z p).eval x) stdGaussian:=by simpa only [zero_mul,exp_zero,mul_one] using integrable_gaussianPoly (scaled z p) 0
  have B:Integrable (fun x:ℝ↦(X^2*scaled z p).eval x) stdGaussian:=by simpa only [zero_mul,exp_zero,mul_one] using integrable_gaussianPoly (X^2*scaled z p) 0
  have E(x:ℝ):p.eval (scale z*x)*weight z x=((z/2)*(scaled z p).eval x+(X^2*scaled z p).eval x)/(1+z/2):=by
    rw [scaled_eval]
    simp [weight,scaled_eval];ring
  simp_rw [E,integral_div,integral_add (A.const_mul _) B,integral_const_mul]
  simp [gaussian,gaussianPoly]

theorem F_positive{z:ℝ}(Z:0<z):Positive (F z):=by
  intro p P
  change 0<read z (p^2)
  have V:scaled z p≠0:=scaled_ne Z P
  have A:0<gaussian ((scaled z p)^2):=gaussian_positive V
  have B:0≤gaussian ((X*scaled z p)^2):=by
    by_cases E:X*scaled z p=0
    · simp [E]
    · exact (gaussian_positive E).le
  unfold read
  rw [show scaled z (p^2)=(scaled z p)^2 by simp [scaled,pow_comp],←mul_pow]
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (by positivity) A) B) (by positivity)

theorem all_gram{z:ℝ}(Z:0<z)(n:ℕ):(gram (F z) n).PosDef:=gram_pos _ (F_positive Z) n
theorem all_monics{z:ℝ}(Z:0<z)(n:ℕ):
    (primary (F z) n).natDegree=n ∧
    (∀p:ℝ[X],p.natDegree<n→F z (p*primary (F z) n)=0) ∧ 0<norm (F z) n:=
  ⟨primary_degree _ n,fun _ H↦orthogonal_to_lower _ (F_positive Z) _ H,norm_pos _ (F_positive Z) _⟩

theorem actual_gram_moments{z:ℝ}(Z:0<z)(n:ℕ)(i j:Fin n):
    gram (F z) n i j=iteratedDeriv (i.val+j.val) (fun t↦W 2 0 (z*(1+t^2))/W 2 0 z) 0:=by
  rw [measured_all_jets Z]
  unfold gram
  rw [physical_read]
  simp

#print axioms physical_read
#print axioms all_gram
#print axioms all_monics
#print axioms actual_gram_moments
end AdS5CFT4.Localization.DefectSU2Measure
