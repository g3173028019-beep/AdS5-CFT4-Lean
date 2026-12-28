import AdS5CFT4.Localization.DefectUAreaMeasure
/-! Strictly positive arbitrary finite U(N) area-source Gram matrices
and unique orthogonal monic operators at every fixed charge.
The actual scalar moment functional is independently identified with
all source derivatives. The complete finite-N multitrace selection
and SU(N) center removal remain separate physical issues. -/
noncomputable section
open Real Polynomial MeasureTheory Finset ProbabilityTheory
namespace AdS5CFT4.Localization.DefectUArea
open AdS5CFT4.Localization DefectTopFunctional

def scaled(z:ℝ)(p:ℝ[X]):ℝ[X]:=p.comp (C (sqrt z)*X)
theorem scaled_eval(z:ℝ)(p:ℝ[X])(x:ℝ):(scaled z p).eval x=p.eval (ins z x):=by simp [scaled,ins,eval_comp]
theorem scaled_ne{z:ℝ}(Z:0<z){p:ℝ[X]}(P:p≠0):scaled z p≠0:=by
  intro H
  have S:0<sqrt z:=sqrt_pos.mpr Z
  have T:=congrArg (fun q:ℝ[X]↦q.comp (C (sqrt z)⁻¹*X)) H
  unfold scaled at T
  rw [comp_assoc,zero_comp] at T
  have E:(C (sqrt z)*X).comp (C (sqrt z)⁻¹*X)=X:=by
    rw [mul_comp,C_comp,X_comp,←mul_assoc,←C_mul,mul_inv_cancel₀ S.ne',C_1,one_mul]
  rw [E,comp_X] at T
  exact P T

def read(n:ℕ)(z:ℝ)(p:ℝ[X]):ℝ:=gaussian (weightPoly n z*scaled z p)
def F(n:ℕ)(z:ℝ):Functional where
  toFun:=read n z
  map_add':=fun p q↦by unfold read scaled;rw [add_comp,mul_add,map_add]
  map_smul':=fun r p↦by
    unfold read scaled
    simp only [Polynomial.smul_eq_C_mul,mul_comp,C_comp]
    rw [show weightPoly n z*(C r*p.comp (C (sqrt z)*X))=
      C r*(weightPoly n z*p.comp (C (sqrt z)*X)) by ring]
    simp only [←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,RingHom.id_apply]

theorem physical_read(n:ℕ){z:ℝ}(Z:0≤z)(p:ℝ[X]):
    F n z p=∫x,p.eval (ins z x) ∂law n z:=by
  change gaussianPoly (weightPoly n z*scaled z p) 0=_
  unfold gaussianPoly law
  rw [integral_withDensity_eq_integral_toReal_smul (f:=fun x:ℝ↦ENNReal.ofReal (w n z x))
    (ENNReal.measurable_ofReal.comp (show Continuous (w n z) by unfold w;fun_prop).measurable) (by simp)]
  simp_rw [ENNReal.toReal_ofReal (w_pos n Z _).le,smul_eq_mul,eval_mul,scaled_eval]
  simp [w]

theorem F_positive(n:ℕ){z:ℝ}(Z:0<z):Positive (F n z):=by
  intro p P
  change 0<read n z (p^2)
  unfold read
  rw [show scaled z (p^2)=(scaled z p)^2 by simp [scaled,pow_comp],weightPoly,sum_mul,map_sum]
  apply sum_pos _ ⟨0,mem_range.mpr (by omega)⟩
  intro m _
  rw [show C (amp n m z)*(hermiteR m)^2*(scaled z p)^2=
      amp n m z • ((hermiteR m*scaled z p)^2) by rw [Polynomial.smul_eq_C_mul,mul_pow];ring,map_smul]
  simp only [smul_eq_mul]
  exact mul_pos (amp_pos n m Z.le) (gaussian_positive (mul_ne_zero (hermiteR_monic m).ne_zero (scaled_ne Z P)))

theorem arbitrary_gram(n:ℕ){z:ℝ}(Z:0<z)(k:ℕ):(gram (F n z) k).PosDef:=gram_pos _ (F_positive n Z) k
theorem arbitrary_monic(n:ℕ){z:ℝ}(Z:0<z)(k:ℕ):
    (primary (F n z) k).natDegree=k∧
    (∀p:ℝ[X],p.natDegree<k→F n z (p*primary (F n z) k)=0)∧0<norm (F n z) k:=
  ⟨primary_degree _ k,fun p H↦orthogonal_to_lower _ (F_positive n Z) _ H,norm_pos _ (F_positive n Z) _⟩

theorem measured_gram(n:ℕ){z:ℝ}(Z:0<z)(k:ℕ)(i j:Fin k):
    gram (F n z) k i j=iteratedDeriv (i.val+j.val) (areaSource n z) 0:=by
  rw [all_source_jets n Z.le]
  unfold gram
  rw [physical_read n Z.le]
  simp

#print axioms F_positive
#print axioms arbitrary_gram
#print axioms arbitrary_monic
#print axioms measured_gram
end AdS5CFT4.Localization.DefectUArea
