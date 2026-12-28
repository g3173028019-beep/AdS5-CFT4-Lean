import AdS5CFT4.Localization.SchurGasSpectrum
/-! # Genuine infinite Fourier Schur fermion kernel
Absolute summability gives a continuous bounded two-point kernel.
The eigenmode statement is an actual one-angle integral with
summable integral norms; no interchange of conditionally convergent
Fourier series. The supplied elliptic cn identity is not inferred
from the spectral calculation.
-/
noncomputable section
open Complex MeasureTheory Filter Finset
open scoped ComplexConjugate Topology
namespace AdS5CFT4.Localization.SchurGas
def fourierTerm(r:ℝ)(p:ℤ)(x y:ℝ):ℂ:=
  (lambda r p:ℂ)*orbit p x*conj (orbit p y)
def rho(r x y:ℝ):ℂ:=∑'p:ℤ,fourierTerm r p x y
def total(r:ℝ):ℝ:=∑'p:ℤ,lambda r p
theorem term_norm{r:ℝ}(R:0<r)(p:ℤ)(x y:ℝ):‖fourierTerm r p x y‖=lambda r p:=by
  simp only [fourierTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (positive R _),orbit_norm,Complex.norm_conj,mul_one]
theorem term_sum{r:ℝ}(R:0<r)(R1:r<1)(x y:ℝ):Summable (fun p↦fourierTerm r p x y):=
  (weight_summable R R1).of_norm_bounded (fun p↦(term_norm R p x y).le)
theorem total_nonneg{r:ℝ}(R:0<r):0≤total r:=tsum_nonneg (fun p↦(positive R p).le)
theorem rho_bound{r:ℝ}(R:0<r)(R1:r<1)(x y:ℝ):‖rho r x y‖≤total r:=
  tsum_of_norm_bounded (weight_summable R R1).hasSum (fun p↦(term_norm R p x y).le)
theorem rho_cont{r:ℝ}(R:0<r)(R1:r<1):Continuous (fun x:ℝ×ℝ↦rho r x.1 x.2):=by
  unfold rho
  apply continuous_tsum (fun p↦by unfold fourierTerm orbit;fun_prop) (weight_summable R R1)
  intro p x;exact (term_norm R p x.1 x.2).le
theorem rho_diag{r:ℝ}(R:0<r)(R1:r<1)(x:ℝ):rho r x x=(total r:ℂ):=by
  have E:∀p:ℤ,fourierTerm r p x x=(lambda r p:ℂ):=by
    intro p;unfold fourierTerm
    rw [mul_assoc,orbit_mixed]
    simp
  simp only [rho,E,total]
  rw [Complex.ofReal_tsum]
theorem mode_measured{r:ℝ}(R:0<r)(R1:r<1)(x:ℝ)(k:ℤ):
    (∫y,rho r x y*orbit k y ∂circle)=(lambda r k:ℂ)*orbit k x:=by
  let F:ℤ→ℝ→ℂ:=fun p y↦fourierTerm r p x y*orbit k y
  have S:∀p:ℤ,Integrable (F p) circle:=by
    intro p
    have E:F p=fun y↦((lambda r p:ℂ)*orbit p x)*(orbit k y*conj (orbit p y)):=by
      funext y;unfold F fourierTerm;ring
    rw [E];exact (orbit_mix_i k p).const_mul _
  have A:Summable (fun p:ℤ↦∫y,‖F p y‖ ∂circle):=by
    have H:∀p:ℤ,(∫y,‖F p y‖ ∂circle)=lambda r p:=by
      intro p
      have E:∀y,‖F p y‖=lambda r p:=by
        intro y;change ‖fourierTerm r p x y*orbit k y‖=_
        rw [norm_mul,term_norm R,orbit_norm,mul_one]
      simp only [E,integral_const,measureReal_def,circle_mass,ENNReal.toReal_one,one_smul]
    simpa only [H] using weight_summable R R1
  have J:∀y,rho r x y*orbit k y=∑'p:ℤ,F p y:=by
    intro y;unfold rho F;rw [tsum_mul_right]
  simp_rw [J]
  rw [←integral_tsum_of_summable_integral_norm S A]
  have E:∀p:ℤ,(∫y,F p y ∂circle)=if p=k then (lambda r k:ℂ)*orbit k x else 0:=by
    intro p
    have E:F p=fun y↦((lambda r p:ℂ)*orbit p x)*(orbit k y*conj (orbit p y)):=by
      funext y;unfold F fourierTerm;ring
    rw [E,integral_const_mul,orthogonality]
    by_cases H:p=k
    · subst p;simp
    · simp [H,Ne.symm H]
  simp_rw [E]
  exact tsum_ite_eq k _
theorem cut_bound{r:ℝ}(R:0<r)(R1:r<1)(s:Finset ℤ)(x y:ℝ):
    ‖∑p∈s,fourierTerm r p x y‖≤total r:=by
  apply (norm_sum_le _ _).trans
  simp_rw [term_norm R]
  exact (weight_summable R R1).sum_le_tsum s (fun p _↦(positive R p).le)
#print axioms rho_bound
#print axioms mode_measured
#print axioms cut_bound
end AdS5CFT4.Localization.SchurGas
