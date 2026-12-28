import AdS5CFT4.Perturbative.TextureCircle

/-! # Large-spin equality of the classical energy and projected texture expectation

At fixed winding m and planar topology, the independently computed string and
one-loop SYM coefficients both tend to m²/2 in units λ/J. This is a
large-spin variational/coherent-state energy comparison. It does not
diagonalize a finite-length state or interchange large-N and large-J limits. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Texture
open Filter Real
open scoped Topology
set_option linter.unusedSimpArgs false
def gaugeFast (k : ℕ) (m : ℤ) : ℝ := (L k:ℝ)*(avg k m).re/(8*π^2)
def stringFast (T : ℝ) (k : ℕ) (m : ℤ) : ℝ := (m:ℝ)^2/(1+Real.sqrt (1+(T/(L k:ℝ))^2*(m:ℝ)^2))

theorem gauge_factor (k : ℕ) (m : ℤ) :
    gaugeFast k m = (1+1/((L k:ℝ)-1)) *((m:ℝ)^2/2)*Real.sinc (θ k m)^2 := by
  have h (x : ℝ) : Real.sin x=x*Real.sinc x := by
    by_cases z : x=0
    · simp [z]
    · rw [Real.sinc_of_ne_zero z];field_simp
  have id (J x z : ℝ) (p : J≠0) (q : J-1≠0) :
      J*(J^2/(J-1)*((2*π*x/J)*z)^2)/(8*π^2)=(1+1/(J-1))*(x^2/2)*z^2 := by
    field_simp [p,q,Real.pi_ne_zero];ring
  have P : (L k:ℝ)≠0 := by exact_mod_cast (show L k≠0 by unfold L;omega)
  have Q : (L k:ℝ)-1≠0:=sub_ne_zero.mpr (by exact_mod_cast (show L k≠1 by unfold L;omega))
  have e : θ k m=2*π*m/(L k:ℝ) := by
    have a : (k:ℝ)+1≠0 := by positivity
    unfold θ
    field_simp [P,a];push_cast [L];ring
  rw [gaugeFast,measured_texture,Complex.ofReal_re,h]
  convert id (L k) m (Real.sinc (θ k m)) P Q using 1
  rw [e]

theorem inv_fast : Tendsto (fun k : ℕ=>1/((L k:ℝ)-1)) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ=>1/(L k:ℝ)) atTop (𝓝 0) := by
  have A : Tendsto (fun k : ℕ=>2*(k:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (f:=fun k : ℕ=>(k:ℝ)) (fun k=>by linarith [Nat.cast_nonneg (α:=ℝ) k]) tendsto_natCast_atTop_atTop
  have B : Tendsto (fun k : ℕ=>2*(k:ℝ)+2-1) atTop atTop :=
    tendsto_atTop_mono (f:=fun k : ℕ=>(k:ℝ)) (fun k=>by linarith [Nat.cast_nonneg (α:=ℝ) k]) tendsto_natCast_atTop_atTop
  constructor
  · simpa [L,one_div,sub_eq_add_neg,Function.comp_def] using (tendsto_inv_atTop_zero.comp B)
  · simpa [L,one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp A)

theorem gauge_limit (m : ℤ) : Tendsto (fun k=>gaugeFast k m) atTop (𝓝 ((m:ℝ)^2/2)) := by
  have d : Tendsto (fun k : ℕ=>1/((k:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have e : Tendsto (fun k=>θ k m) atTop (𝓝 0) := by simpa [θ,div_eq_mul_inv] using d.const_mul (π*m)
  have S := (Real.continuous_sinc.tendsto 0).comp e
  simp_rw [gauge_factor]
  simpa [Function.comp_def] using (((tendsto_const_nhds (x:=(1:ℝ))).add inv_fast.1).mul_const ((m:ℝ)^2/2)).mul (S.pow 2)

theorem string_limit (T : ℝ) (m : ℤ) :
    Tendsto (fun k=>stringFast T k m) atTop (𝓝 ((m:ℝ)^2/2)) := by
  have a : Tendsto (fun k : ℕ=>T/(L k:ℝ)) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using inv_fast.2.const_mul T
  have c : ContinuousAt (fun v : ℝ=>(m:ℝ)^2/(1+Real.sqrt (1+v^2*(m:ℝ)^2))) 0 := by fun_prop (disch:=norm_num)
  simpa [stringFast,Function.comp_def,show (1:ℝ)+1=2 by norm_num] using c.tendsto.comp a

theorem on_shell_value {T κ ω t : ℝ} {m : ℤ} (k : ℕ) (hT : 0<T)
    (hE : 0≤CircularString.Echarge T κ t)
    (hJ : CircularString.Jtotal T ω m t=(L k:ℝ))
    (vir : CircularString.pullback κ ω m t 0 1 0 1 0+
       CircularString.pullback κ ω m t 0 0 1 0 1=0) :
    (L k:ℝ)*(CircularString.Echarge T κ t-L k)/T^2=stringFast T k m := by
  have eq:=CircularString.string_dispersion (T:=T) vir
  rw [hJ] at eq
  have pos : (0:ℝ)<L k:=by unfold L;exact_mod_cast (show 0<2*k+2 by omega)
  rw [CircularString.fast_spin_energy pos hE eq,stringFast]
  have z : 1+Real.sqrt (1+(T/(L k:ℝ))^2*(m:ℝ)^2)≠0:=by positivity
  field_simp [z,pos.ne',hT.ne']

end AdS5CFT4.Perturbative.Texture
#print axioms AdS5CFT4.Perturbative.Texture.gauge_limit
#print axioms AdS5CFT4.Perturbative.Texture.string_limit
