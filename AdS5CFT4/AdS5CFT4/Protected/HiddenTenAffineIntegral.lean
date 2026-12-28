import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! Actual first Taylor differentiation of a positive-distance
Schwinger kernel under the integral. The relative direction r=P/Q
is uniformly bounded on the original positive cone; hence small
real perturbations of the distance coefficients cannot create
a new singularity, and the original integrable density dominates
the derivative. This is the analytic ingredient for a position
rather than only formal Mellin charge lift. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open MeasureTheory Filter Set Real
open scoped Topology

def affineKernel(n:ℕ)(b r s:ℝ):ℝ:=b/(1-s*r)^(n+1)
def affineVariation(n:ℕ)(b r s:ℝ):ℝ:=((n:ℝ)+1)*b*r/(1-s*r)^(n+2)

lemma affine_lower{C r s:ℝ}(H:0<C)(R:|r|≤C)(S:s∈Ioo (-1/(2*C)) (1/(2*C))):
 (1:ℝ)/2≤1-s*r:=by
 have A:|s|≤1/(2*C):=abs_le.mpr ⟨by rw [←neg_div];exact S.1.le,S.2.le⟩
 have B:|s*r|≤1/2:=by
  rw [abs_mul]
  calc _≤(1/(2*C))*C:=mul_le_mul A R (abs_nonneg _) (by positivity)
       _=1/2:=by field_simp [H.ne']
 linarith [le_abs_self (s*r)]

lemma actual_affine_derivative(n:ℕ)(b r s:ℝ)(D:1-s*r≠0):
 HasDerivAt (fun t=>affineKernel n b r t) (affineVariation n b r s) s:=by
 have F:HasDerivAt (fun t:ℝ=>1-t*r) (-r) s:=by
  simpa using ((hasDerivAt_id s).mul_const r).const_sub 1
 have G:HasDerivAt (fun t:ℝ=>(1-t*r)^(n+1)) ((↑(n+1):ℝ)*(1-s*r)^n*(-r)) s:=by
  convert F.pow (n+1) using 1 <;>simp
 have J:HasDerivAt (fun t:ℝ=>b*((1-t*r)^(n+1))⁻¹)
    (b*(-((↑(n+1):ℝ)*(1-s*r)^n*(-r))/((1-s*r)^(n+1))^2)) s:=
  (G.inv (pow_ne_zero _ D)).const_mul b
 convert J using 1
 · funext t;unfold affineKernel;ring
 · unfold affineVariation
   rw [pow_succ' (1-s*r) (n+1),pow_succ (1-s*r) n,Nat.cast_add,Nat.cast_one]
   field_simp [D,pow_ne_zero n D]
   <;>ring

lemma variation_bound(n:ℕ)(b r s C:ℝ)(H:0<C)(R:|r|≤C)
 (S:s∈Ioo (-1/(2*C)) (1/(2*C))):
 ‖affineVariation n b r s‖≤(((n:ℝ)+1)*C*2^(n+2))*‖b‖:=by
 have A:=affine_lower H R S
 have P:0<1-s*r:=lt_of_lt_of_le (by norm_num) A
 have N:0≤(n:ℝ)+1:=by positivity
 unfold affineVariation
 rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_mul,abs_mul,abs_of_nonneg N,
   abs_of_nonneg (pow_nonneg P.le _)]
 calc _≤(((n:ℝ)+1)* |b| *C)/((1/2:ℝ)^(n+2)):=by
        apply div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ (by positivity) A _)
        exact mul_le_mul_of_nonneg_left R (by positivity)
      _=_:=by rw [one_div,inv_pow,div_inv_eq_mul];ring

variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}

theorem measured_affine_derivative(n:ℕ)(b r:Ω→ℝ)(C:ℝ)(H:0<C)
 (Mb:Measurable b)(Mr:Measurable r)(I:Integrable b μ)
 (R:∀ᵐ x ∂μ,|r x|≤C):
 Integrable (fun x=>affineVariation n (b x) (r x) 0) μ ∧
 HasDerivAt (fun s=>∫x,affineKernel n (b x) (r x) s ∂μ)
  (∫x,affineVariation n (b x) (r x) 0 ∂μ) 0:=by
 apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (x₀:=(0:ℝ))
  (F:=fun s x=>affineKernel n (b x) (r x) s) (F':=fun s x=>affineVariation n (b x) (r x) s)
  (s:=Ioo (-1/(2*C)) (1/(2*C)))
  (bound:=fun x=>(((n:ℝ)+1)*C*2^(n+2))*‖b x‖)
  (Ioo_mem_nhds (by
     have P:0<1/(2*C):=by positivity
     rw [neg_div]
     linarith) (by positivity))
 · exact Eventually.of_forall (fun s=>by apply Measurable.aestronglyMeasurable;unfold affineKernel;fun_prop)
 · simpa [affineKernel] using I
 · apply Measurable.aestronglyMeasurable;unfold affineVariation;fun_prop
 · filter_upwards [R] with x Rx
   intro s hs
   exact variation_bound n (b x) (r x) s C H Rx hs
 · exact (I.norm).const_mul _
 · filter_upwards [R] with x Rx
   intro s hs
   exact actual_affine_derivative n (b x) (r x) s (ne_of_gt (lt_of_lt_of_le (by norm_num) (affine_lower H Rx hs)))

theorem measured_at_zero(n:ℕ)(b r:Ω→ℝ)(C:ℝ)(H:0<C)
 (Mb:Measurable b)(Mr:Measurable r)(I:Integrable b μ)
 (R:∀ᵐ x ∂μ,|r x|≤C):
 Integrable (fun x=>b x*r x) μ ∧
 HasDerivAt (fun s=>∫x,affineKernel n (b x) (r x) s ∂μ)
  (((n:ℝ)+1)*(∫x,b x*r x ∂μ)) 0:=by
 have Q:=measured_affine_derivative n b r C H Mb Mr I R
 have K:0<((n:ℝ)+1):=by positivity
 have E:(fun x=>affineVariation n (b x) (r x) 0)=(fun x=>((n:ℝ)+1)*(b x*r x)):=by
  funext x;simp [affineVariation];ring
 rw [E] at Q
 refine ⟨?_,?_⟩
 · have L:=Q.1.const_mul (((n:ℝ)+1)⁻¹)
   apply L.congr
   exact Eventually.of_forall (fun x=>by field_simp [K.ne'])
 · rw [integral_const_mul] at Q
   exact Q.2

#print axioms actual_affine_derivative
#print axioms measured_at_zero
end AdS5CFT4.Protected.HiddenTen
