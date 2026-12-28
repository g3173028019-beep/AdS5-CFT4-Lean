import AdS5CFT4.Localization.SphereYMHeatProduct
/-! Polynomial Gaussian lattice moments for the round S5 scalar
heat trace. Actual Fourier integrals, positive real rescaling,
and Poisson summation; no formal differentiation of theta. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Heat
open MeasureTheory Real Complex Polynomial
open AdS5CFT4.Localization.SphereYMHeat
open scoped SchwartzMap FourierTransform
def base(k:ℕ):𝓢(ℝ,ℂ):=complexSchwartz (a:=1) (by norm_num) (Polynomial.X^k)
def scaled(k:ℕ)(h:ℝ)(H:0<h):𝓢(ℝ,ℂ):=
 complexSchwartz (a:=h^2) (by positivity) (Polynomial.C (h^k)*Polynomial.X^k)

lemma base_apply(k:ℕ)(x:ℝ):base k x=((x^k*Real.exp (-x^2):ℝ):ℂ):=by
 simp [base,polyHeat]
lemma scaled_apply(k:ℕ)(h:ℝ)(H:0<h)(x:ℝ):scaled k h H x=base k (h*x):=by
 rw [base_apply]
 simp only [scaled,complex_apply,polyHeat,eval_mul,eval_C,eval_pow,eval_X]
 congr 1
 rw [mul_pow,mul_pow]
 ring_nf

theorem actual_fourier_dilation(k:ℕ)(h:ℝ)(H:0<h)(y:ℝ):
 𝓕 (scaled k h H) y=(h:ℂ)⁻¹*𝓕 (base k) (y/h):=by
 simp only [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
 let g:ℝ→ℂ:=fun x=>Complex.exp ((↑(-2*Real.pi*x*(y/h)):ℂ)*Complex.I) • base k x
 have E:(fun x:ℝ=>Complex.exp ((↑(-2*Real.pi*x*y):ℂ)*Complex.I) • scaled k h H x)=
    (fun x:ℝ=>g (h*x)):=by
   funext x
   rw [scaled_apply]
   unfold g
   congr 2
   field_simp [H.ne']

 rw [E,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr H)]
 simp only [Complex.real_smul,Complex.ofReal_inv]
 congr 1

def lattice(k:ℕ)(h:ℝ):ℂ:=(h:ℂ)*∑' n:ℤ,base k (h*n)

theorem actual_lattice_poisson(k:ℕ)(h:ℝ)(H:0<h):
 lattice k h=∑' n:ℤ,𝓕 (base k) ((n:ℝ)/h):=by
 have P:=SchwartzMap.tsum_eq_tsum_fourier (scaled k h H) 0
 have C0:((0:ℝ):UnitAddCircle)=0:=by simp
 simp only [zero_add,C0,AddCircle.fourier_eval_zero,mul_one] at P
 unfold lattice
 simp_rw [scaled_apply] at P
 rw [P]
 simp_rw [actual_fourier_dilation k h H]
 rw [tsum_mul_left]
 rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast H.ne'),one_mul]

#print axioms actual_fourier_dilation
#print axioms actual_lattice_poisson
end AdS5CFT4.Protected.S5Heat
