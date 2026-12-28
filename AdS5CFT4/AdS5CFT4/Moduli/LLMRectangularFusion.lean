import AdS5CFT4.Moduli.LLMRectangularTwoPoint

/-! Multiplication by a determinant adds a whole Young column, or one
unit of the independent central-hole RR cycle, without changing the
black D3 charge. The extremal three-point coefficient is computed in
the original Gaussian fields; including normalization gives a different
answer from an overlap of casually identified normalized labels. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Ginibre
open AdS5CFT4.Moduli.LLM.Flux (detPower)
open AdS5CFT4.Protected.Gaussian (ensemble)
open Matrix MeasureTheory Real
open scoped ComplexConjugate BigOperators
def rectNorm(N K:ℕ):ℝ:=∏i:Fin N,(((K+i.val).factorial:ℝ)/i.val.factorial)
theorem rectNorm_positive(N K:ℕ):0<rectNorm N K:=Finset.prod_pos (fun _ _↦by positivity)
theorem field_fusion(N K L:ℕ):detPower N K*detPower N L=detPower N (K+L):=by unfold detPower;rw [pow_add]

theorem phase_space_fusion {N:ℕ}(u:Fin N→ℕ)(L:ℕ)(x:Fin N→ℂ):
    slater (fun i↦L+u i) x=(∏j,x j)^L*slater u x:=by
  unfold slater;rw [←Finset.prod_pow,←Matrix.det_mul_row (fun j↦x j^L)]
  congr 1;apply Matrix.ext;intro i j;change x j^(L+u i)=x j^L*x j^u i;rw [pow_add]

theorem extremal_three(N K L:ℕ):
    AdS5CFT4.Protected.Gaussian.inner (detPower N (K+L)) (detPower N K*detPower N L)=
      slaterRatio N (K+L):=by rw [field_fusion,full_ginibre,rectangular_slater]

theorem normalized_three(N K L:ℕ):
    let f:=rectNorm N
    (AdS5CFT4.Protected.Gaussian.inner (detPower N (K+L)) (detPower N K*detPower N L)).re/
      (sqrt (f K)*sqrt (f L)*sqrt (f (K+L)))=sqrt (f (K+L)/(f K*f L)):=by
  dsimp only;rw [field_fusion,full_ginibre]
  have eq:(∏i:Fin N,(((K+L+i.val).factorial:ℂ)/i.val.factorial))=(rectNorm N (K+L):ℂ):=by simp [rectNorm]
  rw [eq,Complex.ofReal_re,Real.sqrt_div (rectNorm_positive _ _).le,Real.sqrt_mul (rectNorm_positive _ _).le]
  have p:=rectNorm_positive N (K+L)
  have nz:0<sqrt (rectNorm N (K+L)):=sqrt_pos.mpr p
  have nK:=sqrt_pos.mpr (rectNorm_positive N K)
  have nL:=sqrt_pos.mpr (rectNorm_positive N L)
  field_simp;rw [Real.sq_sqrt p.le]
#print axioms phase_space_fusion
#print axioms normalized_three
end AdS5CFT4.Moduli.LLM.Ginibre
