import AdS5CFT4.Perturbative.TorusGreenFiniteQuartic
/-! The actual cubic integral of every finite Fourier polynomial.
The zero-momentum selection rule is derived by integration. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex MeasureTheory Filter Finset
open TorusQuartic
open scoped ENNReal

def tripleWeight(a:Labels→ℝ)(z:Triple Labels):ℝ:=
  if z.1+z.2.1+z.2.2=0 then a z.1*a z.2.1*a z.2.2 else 0

def tripleCut(s:Finset Labels):Finset (Triple Labels):=s.product (s.product s)

def cubicMode(a:Labels→ℝ)(z:Triple Labels)(x:ℝ×ℝ):ℂ:=
  ((a z.1*a z.2.1*a z.2.2:ℝ):ℂ)*wave (z.1+z.2.1+z.2.2) x

theorem cubicMode_integrable(a:Labels→ℝ)(z:Triple Labels):
    Integrable (cubicMode a z) cell:=
  (wave_integrable _).const_mul _

theorem cubicMode_integral(a:Labels→ℝ)(z:Triple Labels):
    (∫ x,cubicMode a z x ∂cell)=(tripleWeight a z:ℂ):=by
  unfold cubicMode tripleWeight
  rw [integral_const_mul,wave_integral]
  split_ifs <;> simp

theorem tripleCut_sum{G:Type*}(s:Finset G)(f:Triple G→ℂ):
    (∑ z∈s.product (s.product s),f z)=∑ p∈s,∑ q∈s,∑ r∈s,f (p,q,r):=by
  calc
    _=(∑ p∈s,∑ z∈s.product s,f (p,z)):=Finset.sum_product s _ f
    _=_:=by
      apply sum_congr rfl
      intro p hp
      exact Finset.sum_product s s _

theorem cubic_partial_point(a:Labels→ℝ)(s:Finset Labels)(x:ℝ×ℝ):
    (∑ k∈s,(a k:ℂ)*wave k x)^3=∑ z∈tripleCut s,cubicMode a z x:=by
  unfold tripleCut
  rw [tripleCut_sum,pow_succ,pow_two]
  simp_rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  rw [sum_mul]
  apply sum_congr rfl
  intro r hr
  simp only [cubicMode,wave_add,Complex.ofReal_mul]
  ring

theorem actual_finite_cube(a:Labels→ℝ)(s:Finset Labels):
    (∫ x,(partialAt 4 a s x)^3 ∂cell)=((∑ z∈tripleCut s,tripleWeight a z:ℝ):ℂ):=by
  have H:(fun x=>(partialAt 4 a s x)^3)=ᵐ[cell]
      fun x=>∑ z∈tripleCut s,cubicMode a z x:=by
    filter_upwards [partialAt_ae 4 a s] with x hx
    rw [hx,cubic_partial_point]
  rw [integral_congr_ae H,integral_finsetSum _ (fun z _=>cubicMode_integrable a z)]
  simp_rw [cubicMode_integral]
  push_cast
  rfl

#print axioms actual_finite_cube
end AdS5CFT4.Perturbative.Torus
