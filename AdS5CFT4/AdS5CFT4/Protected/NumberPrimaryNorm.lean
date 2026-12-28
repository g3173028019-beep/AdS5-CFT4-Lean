import AdS5CFT4.Protected.NumberPrimary

/-! The free quadratic 20′ component has the variance of a difference
of independent, identically distributed radial color norms. -/
noncomputable section
namespace AdS5CFT4.Protected.NumberPrimary
open MeasureTheory
open scoped Classical ComplexConjugate
private theorem independent_sq {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
 (f:Ω→ℂ) (h1:Integrable f μ) (h2:Integrable (fun z=>f z^2) μ):
 (∫z:Ω×Ω,(f z.1-f z.2)^2 ∂μ.prod μ)=2*((∫x,f x^2 ∂μ)-(∫x,f x ∂μ)^2):=by
 have h0:Integrable (fun _:Ω=>(1:ℂ)) μ:=integrable_const _
 have a:=h2.mul_prod h0
 have b:Integrable (fun z:Ω×Ω=>(2*f z.1)*f z.2) (μ.prod μ):=(h1.const_mul 2).mul_prod h1
 have c:=h0.mul_prod h2
 have ab:Integrable (fun z:Ω×Ω=>f z.1^2*1-(2*f z.1)*f z.2) (μ.prod μ):=a.sub b
 have eq (z:Ω×Ω):(f z.1-f z.2)^2=(f z.1^2*1-(2*f z.1)*f z.2)+1*f z.2^2:=by ring
 simp_rw [eq]
 rw [integral_add ab c,integral_sub a b,integral_prod_mul (fun z=>f z^2) (fun _=>1),
  integral_prod_mul (fun x=>2*f x) f,integral_prod_mul (fun _=>1) (fun x=>f x^2),integral_const_mul]
 simp;ring
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem measured_norm:(∫zw,(H zw)^2 ∂pairLaw ι)=2*(Fintype.card ι:ℂ):=by
 have e:=independent_sq (Gaussian.ensemble ι) (density (ι:=ι)) density_integrable square_integrable
 unfold H pairLaw
 rw [e,square_mean,expectation_density];ring
def normalized (F:P ι):ℝ:=
 (∫zw,H zw*obs F F zw.1 ∂pairLaw ι).re/
 (Real.sqrt (∫zw,(H zw)^2 ∂pairLaw ι).re*(Gaussian.inner F F).re)
theorem unit_insertion {k:ℕ} (F:P ι) (h:F.IsHomogeneous k) (hn:F≠0):
 normalized F=(k:ℝ)/Real.sqrt (2*(Fintype.card ι:ℝ)):=by
 unfold normalized
 rw [measured_insertion F F h,measured_norm]
 simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,show (2:ℂ).re=2 from rfl,
  show (2:ℂ).im=0 from rfl,zero_mul,mul_zero,sub_zero]
 have p:(Gaussian.inner F F).re≠0:=(Gaussian.self_pos F hn).ne'
 field_simp [p] <;> ring
end AdS5CFT4.Protected.NumberPrimary
#print axioms AdS5CFT4.Protected.NumberPrimary.measured_norm
#print axioms AdS5CFT4.Protected.NumberPrimary.unit_insertion
