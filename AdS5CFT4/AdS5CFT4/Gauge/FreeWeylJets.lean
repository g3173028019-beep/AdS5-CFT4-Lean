import AdS5CFT4.Gauge.FreeMaxwellShear

/-! # Separated-point Weyl propagator jets for the shear channel

Coefficients of S(r)=c γ·r/|r|⁴ are functions on R⁴; differentiation is with
the same literal coordinate shifts as for the free photon. Only the transverse
first/second derivatives needed by T₁₂ are evaluated. -/
namespace AdS5CFT4.Gauge.FreeWeyl
noncomputable section
open FreeVector FreeScalar

def kernel (c : ℝ) (α : Space) (r : Point) := c*r α/(rSquare r)^2

theorem kernel_first (c : ℝ) (α : Space) (r : Point) (hr : rSquare r ≠ 0) (ν : Space) :
    part ν (kernel c α) r = c*(delta ν α : ℝ)/(rSquare r)^2 -
      4*c*r α*r ν/(rSquare r)^3 := by
  have z : rSquare (axisShift r ν 0) = rSquare r := by simp [rSquare_shift]
  have a : axisShift r ν 0 α = r α := by simp [axisShift]
  have h := (((comp_deriv r ν α).const_mul c).fun_div ((dR r ν).pow 2)
    (pow_ne_zero 2 (by simpa only [z] using hr))).deriv
  simp only [Pi.pow_apply] at h
  change deriv (fun u => c*axisShift r ν u α / rSquare (axisShift r ν u)^2) 0 = _
  rw [h]; simp only [z,a,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [hr]
  ring

theorem axis_value (c t : ℝ) (ht : t ≠ 0) (α : Space) :
    kernel c α (axis t) = (delta α 0:ℝ)*c/t^3 := by
  rw [kernel,axis_rSquare]; by_cases e : α=0 <;> simp [axis,delta,e] <;> field_simp [ht] <;> ring

theorem axis_first (c t : ℝ) (ht : t ≠ 0) (ν α : Space) (hn : ν ≠ 0) :
    part ν (kernel c α) (axis t) = (delta ν α : ℝ)*c/t^4 := by
  rw [kernel_first _ _ _ (by rw [axis_rSquare]; exact pow_ne_zero _ ht),axis_rSquare]
  simp only [axis,hn,↓reduceIte,mul_zero,zero_div,sub_zero]; ring

theorem axis_second (c t : ℝ) (ht : t ≠ 0) (μ ν α : Space) (hm : μ ≠ 0) (hn : ν ≠ 0) :
    part μ (part ν (kernel c α)) (axis t) =
      -4*c*(delta μ ν : ℝ)*(delta α 0 : ℝ)/t^5 := by
  have pos : 0<t^2 := by positivity
  have z (u : ℝ) : rSquare (axisShift (axis t) μ u) = t^2+u^2 := by
    rw [rSquare_shift,axis_rSquare]; simp [axis,hm]
  have eq : (fun u => part ν (kernel c α) (axisShift (axis t) μ u)) =
      fun u => radial (c*delta ν α) (t^2) 2 u -
        (axisShift (axis t) μ u α * axisShift (axis t) μ u ν) * radial (4*c) (t^2) 3 u := by
    funext u
    rw [kernel_first _ _ _ (by rw [z]; positivity),z]
    unfold radial; ring
  unfold part
  change deriv (fun u => part ν (kernel c α) (axisShift (axis t) μ u)) 0 = _
  rw [eq]
  have first := radial_hasDeriv (c*delta ν α) (t^2) pos 1 0
  have second := ((comp_deriv (axis t) μ α).mul (comp_deriv (axis t) μ ν)).mul
    (radial_hasDeriv (4*c) (t^2) pos 2 0)
  have l := (first.sub second).deriv
  change deriv (fun u => radial (c*delta ν α) (t^2) 2 u -
    (axisShift (axis t) μ u α * axisShift (axis t) μ u ν) * radial (4*c) (t^2) 3 u) 0 = _ at l
  rw [l]
  simp only [Pi.mul_apply,axisShift,ite_self,add_zero,axis,hn,↓reduceIte,mul_zero,zero_mul,
    zero_add,zero_sub,sub_zero,radial,zero_pow (by decide : 2≠0),add_zero,delta]
  by_cases ea : α=0 <;> by_cases em : μ=ν <;> simp [ea,em] <;> field_simp [ht] <;> ring

#print axioms axis_second
end
end AdS5CFT4.Gauge.FreeWeyl
