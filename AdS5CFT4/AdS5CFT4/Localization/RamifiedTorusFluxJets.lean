import AdS5CFT4.Localization.RamifiedTorusPoisson
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # Actual surface-parameter jets of every harmonic flux term
The eta and alpha readouts are the original tangent and shifted normal
fluxes, respectively. The row Fourier representation also supplies
strict positivity of the actual complete normalization. -/
noncomputable section
open Real Complex
namespace AdS5CFT4.Localization.RamifiedTorus
def alphaCoeff (d x y a : ℝ) (p : Pair) : ℂ :=
  ((2*π*y*d*((p.1:ℝ)-a):ℝ):ℂ)-2*π*Complex.I*(x:ℂ)*(p.2:ℂ)
def etaCoeff (p : Pair) : ℂ := -2*π*Complex.I*(p.2:ℂ)
def alphaJet (d x y a e : ℝ) (p : Pair) : ℂ :=
  weight d x y a e p.1 p.2*alphaCoeff d x y a p
def etaJet (d x y a e : ℝ) (p : Pair) : ℂ :=
  weight d x y a e p.1 p.2*etaCoeff p
theorem alpha_deriv_term (d x y a e : ℝ) (p : Pair) :
    HasDerivAt (fun s:ℝ ↦ weight d x y s e p.1 p.2) (alphaJet d x y a e p) a := by
  have A := (hasDerivAt_const a (p.1:ℝ)).sub (hasDerivAt_id a)
  have B := (((A.pow 2).const_mul d).add_const (d⁻¹*(p.2:ℝ)^2)).const_mul (-π*y)
  have C := ((((A.const_mul x).sub_const e).mul_const (p.2:ℝ)).ofReal_comp).const_mul (2*π*Complex.I)
  have H := (B.ofReal_comp.add C).cexp
  convert H using 1
  · funext s;unfold weight;rfl
  · unfold alphaJet alphaCoeff weight
    simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq,zero_add,zero_sub,one_mul,Nat.reduceSub,pow_one]
    push_cast;ring
theorem eta_deriv_term (d x y a e : ℝ) (p : Pair) :
    HasDerivAt (fun s:ℝ ↦ weight d x y a s p.1 p.2) (etaJet d x y a e p) e := by
  have A := (hasDerivAt_const e (x*((p.1:ℝ)-a))).sub (hasDerivAt_id e)
  have B := (A.mul_const (p.2:ℝ)).ofReal_comp.const_mul (2*π*Complex.I)
  have H := ((hasDerivAt_const e (((-π*y*(d*((p.1:ℝ)-a)^2+d⁻¹*(p.2:ℝ)^2):ℝ):ℂ))).add B).cexp
  convert H using 1
  · funext s;unfold weight;rfl
  · unfold etaJet etaCoeff weight
    simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq,zero_add,zero_sub,one_mul,Nat.reduceSub,pow_one]
    push_cast;ring
theorem dual_positive {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    0<dualTheta d x y a e :=
  (dual_summable hd hy x a e).tsum_pos (fun _ ↦ Real.exp_nonneg _) ((0,0):Pair) (Real.exp_pos _)
theorem theta_positive_real {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    ∃z : ℝ,0<z ∧ theta d x y a e=(z:ℂ) := by
  refine ⟨(Real.sqrt (y/d))⁻¹*dualTheta d x y a e,
    mul_pos (inv_pos.mpr (sqrt_pos.2 (div_pos hy hd))) (dual_positive hd hy x a e),?_⟩
  rw [poisson_theta hd hy];push_cast;rfl
theorem theta_ne {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    theta d x y a e≠0 := by
  obtain ⟨z,Z,H⟩:=theta_positive_real hd hy x a e
  rw [H];exact_mod_cast Z.ne'
#print axioms alpha_deriv_term
#print axioms eta_deriv_term
#print axioms theta_positive_real
end AdS5CFT4.Localization.RamifiedTorus
