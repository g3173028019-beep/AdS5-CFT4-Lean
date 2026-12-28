import AdS5CFT4.Moduli.GlobalKGEquation
/-! Standard source-free regular Jacobi boundary behavior and true
positive-frequency KG temporal current. A polynomial finite at x=1
uses the log-free branch, particularly at the BF value Δ=2. This
does not assert classification of all boundary conditions. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG
open Real Filter Set Polynomial Complex
open scoped Topology Polynomial
open AdS4CFT3.GlobalSpectrum (prefactor)
theorem interior_reduced_origin(Δ:ℝ)(l n:ℕ){x:ℝ}(xp:0<x):
    mode Δ l n x / x^((l:ℝ)/2)=(1-x)^(Δ/2)*(poly Δ l n).eval x:=by
  unfold mode prefactor
  field_simp [(Real.rpow_pos_of_pos xp _).ne']
theorem interior_reduced_boundary(Δ:ℝ)(l n:ℕ){x:ℝ}(xh:x<1):
    mode Δ l n x / (1-x)^(Δ/2)=x^((l:ℝ)/2)*(poly Δ l n).eval x:=by
  unfold mode prefactor
  field_simp [(Real.rpow_pos_of_pos (sub_pos.mpr xh) _).ne']

theorem regular_origin(Δ:ℝ)(l n:ℕ):
    Tendsto (fun x=>mode Δ l n x / x^((l:ℝ)/2)) (nhdsWithin 0 (Ioi 0)) (𝓝 1):=by
  have c:ContinuousAt (fun x:ℝ=>(1-x)^(Δ/2)*(poly Δ l n).eval x) 0:=by
    apply ContinuousAt.mul
    · have A:ContinuousAt (fun x:ℝ=>1-x) 0:=by fun_prop
      exact A.rpow_const (Or.inl (show (1:ℝ)-0≠0 by norm_num))
    · exact (poly Δ l n).differentiable.continuous.continuousAt
  have h:=c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [sub_zero,one_rpow,one_mul,←Polynomial.coeff_zero_eq_eval_zero,normalized_mode] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (interior_reduced_origin Δ l n hx).symm

theorem regular_UV(Δ:ℝ)(l n:ℕ):
    Tendsto (fun x=>mode Δ l n x / (1-x)^(Δ/2)) (nhdsWithin 1 (Iio 1))
      (𝓝 ((poly Δ l n).eval 1)):=by
  have c:ContinuousAt (fun x:ℝ=>x^((l:ℝ)/2)*(poly Δ l n).eval x) 1:=by
    apply ContinuousAt.mul
    · exact continuousAt_id.rpow_const (Or.inl one_ne_zero)
    · exact (poly Δ l n).differentiable.continuous.continuousAt
  have h:=c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simp only [one_rpow,one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (interior_reduced_boundary Δ l n hx).symm

def temporal(w:ℝ)(t:ℝ):ℂ:=(Real.cos (w*t):ℂ)-Complex.I*(Real.sin (w*t):ℂ)
theorem temporal_first(w t:ℝ):HasDerivAt (temporal w) (-Complex.I*(w:ℂ)*temporal w t) t:=by
  have a:=((hasDerivAt_id t).const_mul w).cos.ofReal_comp
  have b:=((hasDerivAt_id t).const_mul w).sin.ofReal_comp
  convert a.sub (b.const_mul Complex.I) using 1
  · rfl
  · unfold temporal
    push_cast
    ring_nf <;>simp [Complex.I_sq] <;>ring
theorem actual_positive_KG_current(w t:ℝ):
    Complex.I*(star (temporal w t)*deriv (temporal w) t-
      star (deriv (temporal w) t)*temporal w t)=(2*w:ℂ):=by
  rw [(temporal_first w t).deriv]
  unfold temporal
  simp only [star_mul,star_sub,star_neg,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
  have h:=Complex.sin_sq_add_cos_sq ((w:ℂ)*(t:ℂ))
  ring_nf
  simp [Complex.I_sq]
  linear_combination (2*(w:ℂ))*h
#print axioms regular_origin
#print axioms regular_UV
#print axioms actual_positive_KG_current
end AdS5CFT4.Moduli.GlobalKG
