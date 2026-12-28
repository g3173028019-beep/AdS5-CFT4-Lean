import AdS5CFT4.Gauge.SoundHydrodynamics

/-! The two sound poles below are poles of the actual forced linear Landau
response, not just roots of its determinant; neither residue vanishes.
A scalar-channel bulk Green function beyond hydrodynamics is not identified. -/
noncomputable section
namespace AdS5CFT4.Gauge.Sound
open Complex Real Filter Set
open scoped Topology

theorem sound_simple_poles {D k : ℝ} (hk : 0<k) (u : 0<1/3-(atten D*k)^2) :
    let a := rootS D k 1; let b := rootS D k (-1)
    Tendsto (fun s=> (s-a)*forcedEnergy D k s) (𝓝[≠] a) (𝓝 (-I*k/(a-b))) ∧
    Tendsto (fun s=> (s-b)*forcedEnergy D k s) (𝓝[≠] b) (𝓝 (-I*k/(b-a))) ∧
    -I*k/(a-b)≠0 ∧ -I*k/(b-a)≠0 := by
  let a := rootS D k 1; let b := rootS D k (-1)
  have n : a≠b:=sound_distinct hk u
  have t (a b : ℂ) (ne : a≠b) (f : ∀s,denomS D k s=(s-a)*(s-b)) :
      Tendsto (fun s=>(s-a)*forcedEnergy D k s) (𝓝[≠] a) (𝓝 (-I*k/(a-b))) := by
    have e : ContinuousAt (fun s : ℂ=> -I*k/(s-b)) a := by fun_prop (disch:=exact sub_ne_zero.mpr ne)
    apply e.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx; change x≠a at hx
    rw [forcedEnergy,f,div_mul_eq_div_div]; field_simp [sub_ne_zero.mpr hx]
  have z {c : ℂ} (hc : c≠0) : -I*k/c≠0 := div_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (ofReal_ne_zero.mpr hk.ne')) hc
  exact ⟨t a b n (sound_factor u.le),t b a n.symm (fun s=> (sound_factor u.le s).trans (mul_comm _ _)),
    z (sub_ne_zero.mpr n),z (sub_ne_zero.mpr n.symm)⟩

#print axioms sound_simple_poles
end AdS5CFT4.Gauge.Sound
