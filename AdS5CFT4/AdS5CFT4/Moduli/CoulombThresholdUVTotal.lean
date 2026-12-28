import AdS5CFT4.Moduli.CoulombThresholdUV
import AdS5CFT4.Moduli.CoulombThresholdCenter
/-! Compose the exact two large-invariant-mass coefficients of
the actual selected pair observables with the independent physical
centered distance moment. Finite sums only. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Filter Set Finset
open scoped Topology BigOperators
lemma finite_uv_limit{ι:Type*}(I:Finset ι)(f:ι→ℝ→ℝ)(a:ι→ℝ)
 (J:∀i∈I,Tendsto (f i) (𝓝[>]0) (𝓝 (a i))):
 Tendsto (fun v:ℝ=>∑i∈I,f i v) (𝓝[>]0) (𝓝 (∑i∈I,a i)):=by
 classical
 induction I using Finset.induction_on with
 | empty=>simp
 | @insert i I h IH=>
   simp only [sum_insert h]
   exact (J i (mem_insert_self _ _)).add (IH (fun j hj=>J j (mem_insert_of_mem hj)))
def uvConstant{ι:Type*}[Fintype ι](m:ι→ℝ)(c:ℝ):ℝ:=c+(Fintype.card ι:ℝ)/normCoefficient
def uvFirst{ι:Type*}[Fintype ι](m:ι→ℝ):ℝ:=∑r,coef1 (m r)
def uvSecond{ι:Type*}[Fintype ι](m:ι→ℝ):ℝ:=∑r,coef2 (m r)
theorem actual_finite_uv_constant{ι:Type*}[Fintype ι](m:ι→ℝ)(c:ℝ):
 Tendsto (fun v=>spectrum m c v⁻¹) (𝓝[>]0) (𝓝 (uvConstant m c)):=by
 have A:=finite_uv_limit (univ:Finset ι) (fun r v=>threshold (m r) v⁻¹)
   (fun _=>1/normCoefficient) (fun r _=>actual_uv_constant (m r))
 have H:=A.const_add c
 unfold spectrum uvConstant
 simpa [nsmul_eq_mul,div_eq_mul_inv] using H
theorem actual_finite_uv_first{ι:Type*}[Fintype ι](m:ι→ℝ)(c:ℝ):
 Tendsto (fun v=>(spectrum m c v⁻¹-uvConstant m c)/v) (𝓝[>]0) (𝓝 (uvFirst m)):=by
 have A:=finite_uv_limit (univ:Finset ι) (fun r v=>(threshold (m r) v⁻¹-1/normCoefficient)/v)
   (fun r=>coef1 (m r)) (fun r _=>actual_uv_first (m r))
 unfold uvFirst
 apply A.congr
 intro v
 rw [←sum_div,sum_sub_distrib]
 unfold spectrum uvConstant
 simp [nsmul_eq_mul]
 ring
theorem actual_finite_uv_second{ι:Type*}[Fintype ι](m:ι→ℝ)(c:ℝ):
 Tendsto (fun v=>(spectrum m c v⁻¹-uvConstant m c-uvFirst m*v)/v^2) (𝓝[>]0) (𝓝 (uvSecond m)):=by
 have A:=finite_uv_limit (univ:Finset ι)
   (fun r v=>(threshold (m r) v⁻¹-1/normCoefficient-coef1 (m r)*v)/v^2)
   (fun r=>coef2 (m r)) (fun r _=>actual_uv_second (m r))
 unfold uvSecond
 apply A.congr
 intro v
 rw [←sum_div]
 simp_rw [sum_sub_distrib,←sum_mul]
 unfold spectrum uvConstant uvFirst
 simp [nsmul_eq_mul]
 ring
theorem first_mass_power{ι:Type*}[Fintype ι](m:ι→ℝ):uvFirst m= -(∑r,m r^2)/(8*π^2):=by
 unfold uvFirst coef1
 rw [←sum_div,←sum_neg_distrib]
theorem second_mass_power{ι:Type*}[Fintype ι](m:ι→ℝ):uvSecond m= -(∑r,m r^4)/(8*π^2):=by
 unfold uvSecond coef2
 rw [←sum_div,←sum_neg_distrib]
theorem actual_center_spectral_first{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N)(c:ℝ):
 Tendsto (fun v=>(actualPairSpectrum g x c v⁻¹-uvConstant (rootMass g x) c)/v)
  (𝓝[>]0) (𝓝 (-(g^2*centeredMoment x)/(8*π^2))):=by
 simp_rw [actual_spectral_color_read]
 have A:=actual_finite_uv_first (rootMass g x) c
 rw [first_mass_power,actual_W_mass_moment gp] at A
 exact A
theorem actual_center_spectral_second{N:ℕ}(g:ℝ)(x:Positions N)(c:ℝ):
 Tendsto (fun v=>(actualPairSpectrum g x c v⁻¹-uvConstant (rootMass g x) c-uvFirst (rootMass g x)*v)/v^2)
  (𝓝[>]0) (𝓝 (-(∑r,(rootMass g x r)^4)/(8*π^2))):=by
 simp_rw [actual_spectral_color_read]
 have A:=actual_finite_uv_second (rootMass g x) c
 rw [second_mass_power] at A
 exact A
#print axioms actual_center_spectral_first
#print axioms actual_center_spectral_second
end AdS5CFT4.Moduli.CoulombThreshold
