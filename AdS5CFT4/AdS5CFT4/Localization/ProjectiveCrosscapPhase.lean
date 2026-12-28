import AdS5CFT4.Localization.WallRootLimit
/-! # Spacetime RP^4, not the internal RP^5 orientifold
The original discrete U(N) Z₂ holonomy sectors of Wang,
arXiv:2005.07197 (3.21),(3.30),(3.31). The two half-shifted complex
hyperbolic Weyl products are evaluated at the actual shifted
Cartan; the lens product is positive, while its relation to the
RP² Weyl square contains a phase that must not be dropped. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.ProjectiveCrosscap
open WallRootLimit (rootProd)
def bit : Bool→ℝ|false=>0|true=>1
def shiftPlus (d:ℝ)(e f:Bool):ℂ:=
  2*Complex.sinh (((π:ℝ):ℂ)*((d:ℂ)+Complex.I*((bit e-bit f:ℝ):ℂ))/2)
def shiftMinus (d:ℝ)(e f:Bool):ℂ:=
  2*Complex.sinh (((π:ℝ):ℂ)*((d:ℂ)-Complex.I*((bit e-bit f:ℝ):ℂ))/2)
def lensRoot (d:ℝ)(e f:Bool):ℝ:=
  if e=f then (2*sinh (π*d/2))^2 else (2*cosh (π*d/2))^2
def rootSign(e f:Bool):ℝ:=if e=f then 1 else -1
theorem sinh_plus(d:ℝ):
    Complex.sinh (((π*d/2:ℝ):ℂ)+((π/2:ℝ):ℂ)*Complex.I)=
      Complex.I*(cosh (π*d/2):ℝ):=by
  rw [Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
  simp [mul_comm]
theorem sinh_minus(d:ℝ):
    Complex.sinh (((π*d/2:ℝ):ℂ)-((π/2:ℝ):ℂ)*Complex.I)=
      -Complex.I*(cosh (π*d/2):ℝ):=by
  rw [sub_eq_add_neg,Complex.sinh_add,Complex.cosh_neg,Complex.sinh_neg,Complex.cosh_mul_I,Complex.sinh_mul_I]
  simp [mul_comm]
theorem reduce(d:ℝ):
    shiftPlus d true false=2*Complex.I*(cosh (π*d/2):ℝ) ∧
    shiftPlus d false true= -2*Complex.I*(cosh (π*d/2):ℝ) ∧
    shiftMinus d true false= -2*Complex.I*(cosh (π*d/2):ℝ) ∧
    shiftMinus d false true=2*Complex.I*(cosh (π*d/2):ℝ):=by
  have A:((π:ℝ):ℂ)*((d:ℂ)+Complex.I)/2=((π*d/2:ℝ):ℂ)+((π/2:ℝ):ℂ)*Complex.I:=by push_cast;ring
  have B:((π:ℝ):ℂ)*((d:ℂ)-Complex.I)/2=((π*d/2:ℝ):ℂ)-((π/2:ℝ):ℂ)*Complex.I:=by push_cast;ring
  refine ⟨?_,?_,?_,?_⟩
  · simp only [shiftPlus,bit,sub_zero,Complex.ofReal_one,mul_one]
    rw [A,sinh_plus];ring
  · simp only [shiftPlus,bit,zero_sub,Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,←sub_eq_add_neg]
    rw [B,sinh_minus];ring
  · simp only [shiftMinus,bit,sub_zero,Complex.ofReal_one,mul_one]
    rw [B,sinh_minus];ring
  · simp only [shiftMinus,bit,zero_sub,Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,sub_neg_eq_add]
    rw [A,sinh_plus];ring
theorem equal_roots (d:ℝ)(e:Bool):
    shiftPlus d e e=(2*sinh (π*d/2):ℝ) ∧ shiftMinus d e e=(2*sinh (π*d/2):ℝ):=by
  simp only [shiftPlus,shiftMinus,sub_self,Complex.ofReal_zero,mul_zero,add_zero,sub_zero]
  push_cast
  simp
theorem lens_factor (d:ℝ)(e f:Bool):
    shiftPlus d e f*shiftMinus d e f=(lensRoot d e f:ℂ):=by
  have R:=reduce d
  cases e <;> cases f
  · rw [(equal_roots d false).1,(equal_roots d false).2]
    norm_num [lensRoot] <;> ring
  · rw [R.2.1,R.2.2.2]
    norm_num [lensRoot]
    linear_combination -4*(Complex.cosh (↑π*↑d/2))^2*Complex.I_sq
  · rw [R.1,R.2.2.1]
    norm_num [lensRoot]
    linear_combination -4*(Complex.cosh (↑π*↑d/2))^2*Complex.I_sq
  · rw [(equal_roots d true).1,(equal_roots d true).2]
    norm_num [lensRoot] <;> ring
theorem square_factor(d:ℝ)(e f:Bool):
    (shiftPlus d e f)^2=(rootSign e f*lensRoot d e f:ℝ):=by
  have R:=reduce d
  cases e <;> cases f
  · rw [(equal_roots d false).1]
    norm_num [rootSign,lensRoot]
  · rw [R.2.1]
    norm_num [rootSign,lensRoot]
    linear_combination 4*(Complex.cosh (↑π*↑d/2))^2*Complex.I_sq
  · rw [R.1]
    norm_num [rootSign,lensRoot]
    linear_combination 4*(Complex.cosh (↑π*↑d/2))^2*Complex.I_sq
  · rw [(equal_roots d true).1]
    norm_num [rootSign,lensRoot]
def lens {n:ℕ}(a:Fin n→ℝ)(m:Fin n→Bool):ℝ:=
  rootProd (fun i j↦lensRoot (a j-a i) (m j) (m i))
def phase {n:ℕ}(m:Fin n→Bool):ℝ:=rootProd (fun i j↦rootSign (m j) (m i))
def hyperPlus {n:ℕ}(a:Fin n→ℝ)(m:Fin n→Bool):ℂ:=
  rootProd (fun i j↦shiftPlus (a j-a i) (m j) (m i))
def hyperMinus {n:ℕ}(a:Fin n→ℝ)(m:Fin n→Bool):ℂ:=
  rootProd (fun i j↦shiftMinus (a j-a i) (m j) (m i))
theorem lens_actual {n:ℕ}(a:Fin n→ℝ)(m:Fin n→Bool):
    hyperPlus a m*hyperMinus a m=(lens a m:ℂ):=by
  unfold hyperPlus hyperMinus lens
  rw [←WallRootLimit.product]
  simp_rw [lens_factor]
  unfold rootProd
  push_cast;rfl
theorem square_actual {n:ℕ}(a:Fin n→ℝ)(m:Fin n→Bool):
    hyperPlus a m^2=(phase m*lens a m:ℝ):=by
  unfold hyperPlus phase lens
  rw [pow_two,←WallRootLimit.product]
  simp_rw [←pow_two,square_factor]
  unfold rootProd
  push_cast
  simp [prod_mul_distrib]
theorem lens_nonneg {n:ℕ}(a:Fin n→ℝ)(m:Fin n→Bool):0≤lens a m:=by
  unfold lens rootProd;apply prod_nonneg;intro i _;apply prod_nonneg;intro j _
  change 0≤lensRoot _ _ _
  unfold lensRoot;split <;> positivity
#print axioms lens_actual
#print axioms square_actual
end AdS5CFT4.Localization.ProjectiveCrosscap
