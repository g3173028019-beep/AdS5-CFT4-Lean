import AdS5CFT4.Perturbative.InclusiveBPSFiniteParts

/-! # Actual inclusive one-loop timelike half-BPS correction vanishes

The two physical cut channels have separate singular integrals. This
result keeps their exact common scale and both finite terms, and does
not invoke nonrenormalization of the two-point function as a premise.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InclusiveBPS
open Real Set Filter
open scoped Topology

theorem phase2_e2 {a Q : ℝ} (ha : 0<a) (hQ : 0<Q) :
    phase2 a Q=Q^a/(4*(16*π)^(1/2+a)*Gamma (3/2+a)) := by
  have P : 0<4*π := by positivity
  have B : 0<Gamma (3/2+a) := Gamma_pos_of_pos (by positivity)
  have C : 0<Gamma (2+2*a) := Gamma_pos_of_pos (by positivity)
  have D := Gamma_mul_Gamma_add_half (1+a)
  rw [show 1+a+1/2=3/2+a by ring,show 2*(1+a)=2+2*a by ring,
    show 1-(2+2*a)= -1-2*a by ring] at D
  have R : (16*π)^(1/2+a)*(2:ℝ)^(-1-2*a)*sqrt π =
      (4*π)^(1+a)/2 := by
    have E : (4:ℝ)^(1/2+a)=(2:ℝ)^(1+2*a) := by
      rw [show (4:ℝ)=(2:ℝ)^(2:ℝ) by norm_num,←Real.rpow_mul (by norm_num)]
      congr 1
      ring
    have S : (4*π)^(1/2:ℝ)=2*sqrt π := by
      rw [←Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num)]
      norm_num
    rw [show 16*π=4*(4*π) by ring,Real.mul_rpow (by norm_num) P.le,E]
    calc
      _ = ((2:ℝ)^(1+2*a)*(2:ℝ)^(-1-2*a))*((4*π)^(1/2+a)*sqrt π) := by ring
      _ = (4*π)^(1+a)/2 := by
        rw [←Real.rpow_add (by norm_num : 0<(2:ℝ)),show 1+2*a+(-1-2*a)=0 by ring,
          Real.rpow_zero,one_mul,Real.rpow_add P, S,Real.rpow_add P,Real.rpow_one]
        rw [show 2*sqrt π*(4*π)^a*sqrt π=2*(sqrt π)^2*(4*π)^a by ring,
          Real.sq_sqrt Real.pi_pos.le]
        ring
  have E : Gamma (1+a)*Gamma (3/2+a)*(16*π)^(1/2+a) =
      Gamma (2+2*a)*((4*π)^(1+a)/2) := by
    rw [D,←R]
    ring
  unfold phase2
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  calc
    _ = 4*Q^a*(Gamma (1+a)*Gamma (3/2+a)*(16*π)^(1/2+a)) := by ring
    _ = _ := by rw [E];ring

theorem right_sub_punct : 𝓝[>] (0:ℝ) ≤ punct :=
  nhdsWithin_mono _ (fun _ h=>ne_of_gt h)

theorem scale_pos {a Q M : ℝ} (hQ : 0<Q) (hM : 0<M) : 0<scale a Q M :=
  rpow_pos_of_pos (div_pos hQ hM) _

theorem scale_lim {Q M : ℝ} (hQ : 0<Q) (hM : 0<M) :
    Tendsto (fun a=>scale a Q M) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have H : Tendsto (fun a : ℝ=>(Q/M)^a) (𝓝 0) (𝓝 ((Q/M)^(0:ℝ))) :=
    (Real.continuous_const_rpow (a:=Q/M) (div_pos hQ hM).ne').continuousAt.tendsto
  simpa [scale] using H.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem real_physical_finite {Q M : ℝ} (hQ : 0<Q) (hM : 0<M) :
    Tendsto (fun a=>realRate a Q M/scale a Q M-4/a^2)
      (𝓝[>] (0:ℝ)) (𝓝 (-7*π^2/3)) := by
  have T := (real_norm_lim.const_mul 4).mono_left right_sub_punct
  rw [show 4*(-7*π^2/12)= -7*π^2/3 by ring] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have A : 0<a := ha
  rw [real_rate_exact A hQ hM]
  field_simp [(scale_pos (a:=a) hQ hM).ne',A.ne'] <;>ring

theorem virtual_physical_finite {Q M : ℝ} (hQ : 0<Q) (hM : 0<M) :
    Tendsto (fun a=>virtualRate a Q M/scale a Q M+4/a^2)
      (𝓝[>] (0:ℝ)) (𝓝 (7*π^2/3)) := by
  have T := (virt_timelike_lim.const_mul (-4)).mono_left right_sub_punct
  rw [show -4*(-7*π^2/12)=7*π^2/3 by ring] at T
  have H0 : ∀ᶠ a:ℝ in 𝓝 0,a<1 := Iio_mem_nhds (by norm_num)
  have H : ∀ᶠ a:ℝ in 𝓝[>] 0,a<1 := H0.filter_mono nhdsWithin_le_nhds
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,H] with a ha h1
  have A : 0<a:=ha
  rw [virtual_rate_exact A h1 hQ hM]
  field_simp [(scale_pos (a:=a) hQ hM).ne',A.ne'] <;>ring

theorem actual_KLN {Q M : ℝ} (hQ : 0<Q) (hM : 0<M) :
    Tendsto (fun a=>realRate a Q M+virtualRate a Q M)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have T := (real_physical_finite hQ hM).add (virtual_physical_finite hQ hM)
  rw [show -7*π^2/3+7*π^2/3=0 by ring] at T
  have H := (scale_lim hQ hM).mul T
  simp only [mul_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun a=>by
    change scale a Q M*((realRate a Q M/scale a Q M-4/a^2)+
      (virtualRate a Q M/scale a Q M+4/a^2))=_
    calc
      _ = scale a Q M*(realRate a Q M/scale a Q M+virtualRate a Q M/scale a Q M) := by ring
      _ = _ := by field_simp [(scale_pos (a:=a) hQ hM).ne'])

#print axioms real_physical_finite
#print axioms virtual_physical_finite
#print axioms actual_KLN
end AdS5CFT4.Perturbative.InclusiveBPS
