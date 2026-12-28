import AdS5CFT4.Perturbative.NestedGluonWeakField

/-! Actual angular Bessel coefficients in the energy readout:
global remainder estimates control the unbounded integration. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NestedGluon
open Real MeasureTheory Set Filter BES BES.Cusp AF
open scoped Topology Interval

theorem bessel0_second(x:ℝ):|bessel0 x-(1-x^2)|≤(2/3)*x^4:=by
  have M:mass 0=π:=by simp [mass,angWeight]
  have J:cosMoment 0=π/2:=by rw [cosMoment_eval,M,mass_read1];ring
  have A:=mul_le_mul_of_nonneg_left (raw_second 0 x) (show 0≤1/π by positivity)
  rw [M,J] at A
  have E:bessel0 x-(1-x^2)=(1/π)*(rawJ 0 x-(π-2*x^2*(π/2))):=by
    unfold bessel0 rawJ
    simp only [mul_zero,pow_zero,one_mul,Nat.mul_zero]
    field_simp [pi_ne_zero]
    <;> ring
  rw [E,abs_mul,abs_of_nonneg (by positivity)]
  convert A using 1
  field_simp [pi_ne_zero]
  <;> ring

theorem normalized_second {f:ℝ→ℝ}(c A:ℝ)(H:∀x,|f x-(1+c*x^2)|≤A*x^4)(t:ℝ):
    Tendsto (fun g:ℝ=>(f (g*t)-1)/g^2) (𝓝[>] 0) (𝓝 (c*t^2)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (g:=fun g:ℝ=>A*g^2*t^4) (Eventually.of_forall (fun g=>abs_nonneg _))
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with g G
    have P:0<g:=G
    have E:(f (g*t)-1)/g^2-c*t^2=(f (g*t)-(1+c*(g*t)^2))/g^2:=by
      field_simp [P.ne']
      <;> ring
    rw [E,abs_div,abs_of_pos (sq_pos_of_pos P)]
    apply (div_le_iff₀ (sq_pos_of_pos P)).mpr
    calc _≤A*(g*t)^4:=H _
         _=_:=by ring
  · have E:Continuous (fun g:ℝ=>A*g^2*t^4):=by fun_prop
    simpa using (E.tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)

def energyBessel(g t:ℝ):ℝ:=(j1Scaled (g*t)*bessel0 (g*t)-1)/g^2

theorem j1_zero:j1Scaled 0=1:=by
  have J:=j1_deficit 0
  norm_num at J
  exact sub_eq_zero.mp J

theorem j1_weak(t:ℝ):Tendsto (fun g:ℝ=>j1Scaled (g*t)) (𝓝[>] 0) (𝓝 1):=by
  have C:Continuous (fun g:ℝ=>j1Scaled (g*t)):=continuous_j1.comp (continuous_id.mul continuous_const)
  simpa [j1_zero] using (C.tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)

theorem energy_bessel_limit(t:ℝ):Tendsto (fun g:ℝ=>energyBessel g t) (𝓝[>] 0) (𝓝 (-(3/2)*t^2)):=by
  have A:=normalized_second (-1) (2/3) (fun x=>by simpa [sub_eq_add_neg] using bessel0_second x) t
  have B:=normalized_second (-(1/2)) (2/3) (fun x=>by simpa [sub_eq_add_neg,mul_comm,div_eq_mul_inv] using j1_second x) t
  have J:= (j1_weak t).mul A |>.add B
  convert J using 1
  · funext g;unfold energyBessel;ring
  · ring

theorem energy_bessel_bound(g t:ℝ):|energyBessel g t|≤4*t^2:=by
  by_cases G:g=0
  · simp [G,energyBessel];positivity
  have P:0<g^2:=sq_pos_of_ne_zero G
  unfold energyBessel
  rw [abs_div,abs_of_pos P]
  apply (div_le_iff₀ P).mpr
  rw [show j1Scaled (g*t)*bessel0 (g*t)-1=j1Scaled (g*t)*(bessel0 (g*t)-1)+(j1Scaled (g*t)-1) by ring]
  calc _≤|j1Scaled (g*t)*(bessel0 (g*t)-1)|+|j1Scaled (g*t)-1|:=abs_add_le _ _
       _≤1*(2*(g*t)^2)+2*(g*t)^2:=by
         rw [abs_mul]
         exact add_le_add (mul_le_mul (j1_bound _) (bessel0_deficit _) (abs_nonneg _) (by norm_num)) (j1_deficit _)
       _=_:=by ring

#print axioms energy_bessel_limit
#print axioms energy_bessel_bound
end AdS5CFT4.Perturbative.NestedGluon
