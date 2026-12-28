import AdS5CFT4.Perturbative.GKPFermionDiscriminant

/-! Bind the previous actual frequency-jet readout to the physical
period transfer in its measured F0(0) basis. The derivative of the
discriminant with respect to h=Ω² is strictly positive; under the
source periodic determinant convention the zero mode is a simple
zero in h. No full determinant normalization or spectral sum inferred. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def monodromyCoordinates(p:Modulus)(s h:ℝ)(e:Pair):Pair:=
  let z:=transported p s h e (2*π)
  (z.1+primitive p s (2*π)*z.2,z.2)

theorem physical_initial(p:Modulus)(s h:ℝ)(e:Pair):
    physicalOrbit p s h e 0=physicalPair p s 0 e:=by
  unfold physicalOrbit
  rw [transported_zero]

theorem physical_final(p:Modulus)(s h:ℝ)(e:Pair):
    physicalOrbit p s h e (2*π)=physicalPair p s 0 (monodromyCoordinates p s h e):=by
  unfold physicalOrbit physicalPair monodromyCoordinates
  have U:=zero_wave_period p s 0
  have V:=zero_velocity_period p s 0
  rw [zero_add] at U V
  rw [U,V,(actual_monodromy p s).1,(actual_monodromy p s).2]
  ext <;>simp <;>ring

theorem physical_basis_injective(p:Modulus)(s:ℝ):Function.Injective (physicalPair p s 0):=by
  intro a b H
  have F:=congrArg Prod.fst H
  have S:=congrArg Prod.snd H
  change zeroWave p s 0*a.1+secondWave p s 0*a.2=zeroWave p s 0*b.1+secondWave p s 0*b.2 at F
  rw [second_wave_zero,zero_mul,add_zero,zero_mul,add_zero] at F
  have A: a.1=b.1:=mul_left_cancel₀ (zero_wave_pos p s 0).ne' F
  change zeroVelocity p s 0*a.1+secondVelocity p s 0*a.2=zeroVelocity p s 0*b.1+secondVelocity p s 0*b.2 at S
  rw [A,second_velocity_zero] at S
  have B:=mul_left_cancel₀ (zero_wave_pos p (-s) 0).ne' (add_left_cancel S)
  exact Prod.ext A B

theorem trace_actual(p:Modulus)(s h:ℝ):
    traceRead p s h=(monodromyCoordinates p s h (1,0)).1+
      (monodromyCoordinates p s h (0,1)).2:=by unfold traceRead monodromyCoordinates;ring

theorem trace_zero(p:Modulus)(s:ℝ):traceRead p s 0=2:=by
  rw [trace_actual]
  unfold monodromyCoordinates transported
  rw [scaled_T_zero,scaled_T_zero]
  norm_num

theorem trace_jet_positive(p:Modulus)(s:ℝ):
    0<primitive p s (2*π)*∫x in 0..2*π,zeroWave p s x^2:=
  mul_pos (monodromy_entry_pos p s) (zero_wave_positive_norm p s)

theorem physical_discriminant_linear(p:Modulus)(s:ℝ):
    Tendsto (fun h:ℝ=>(traceRead p s h-2)/h) (𝓝[>] 0)
      (𝓝 (primitive p s (2*π)*∫x in 0..2*π,zeroWave p s x^2)):=by
  have D: Tendsto (fun h:ℝ=>slope (traceRead p s) 0 h) (𝓝[≠] 0)
      (𝓝 (primitive p s (2*π)*∫x in 0..2*π,zeroWave p s x^2)):=
    (readout_first p s).tendsto_slope
  apply (D.mono_left (nhdsWithin_mono _ (fun h H=>ne_of_gt H))).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h H
  rw [slope_def_field,trace_zero,sub_zero]

#print axioms physical_final
#print axioms physical_basis_injective
#print axioms trace_jet_positive
#print axioms physical_discriminant_linear
end AdS5CFT4.Perturbative.GKP.Lame
