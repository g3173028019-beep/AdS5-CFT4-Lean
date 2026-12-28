import AdS5CFT4.Perturbative.BESCuspAllCouplingHilbert

/-! Actual BES physical forcing at its zero source column is in
the image of D=I+2B acting on the even source. This is stronger
than an arbitrary Hilbert forcing and is the key to a positive
variational readout at t=0. No commutation of even and odd operators. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped InnerProductSpace BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

def evenForcing(g:ℝ):H:=BtoH (potential (evenKernel g))

theorem odd_zero_source(g t:ℝ):K1 g t 0=0:=by simp [K1,bessel1_zero]
theorem full_zero_row(g t:ℝ):Kfull g 0 t=K0 g 0 t:=by
  simp [Kfull,Kmain,Kd_zero_left,K1_zero_left]

theorem even_symm(g t s:ℝ):K0 g t s=K0 g s t:=by
  unfold K0
  apply intervalIntegral.integral_congr
  intro r _
  ring

theorem source_BCF(g:ℝ):
    potential (fullKernel g)=potential (evenKernel g)+(8*g^2)•HtoB (oddKernel g) (evenForcing g):=by
  ext t
  change Kfull g t 0=K0 g t 0+8*g^2*Happly (oddKernel g) (evenForcing g) t
  rw [evenForcing,Happly_BCF]
  unfold Kfull Kmain Kd thermalApply
  rw [odd_zero_source,add_zero]
  congr 2

theorem actual_source_factor(g:ℝ):
    weightedForcing g=DEquiv (opOdd g) (odd_positive g) (evenForcing g):=by
  rw [D_apply]
  have E:=congrArg BtoH (source_BCF g)
  rw [map_add,map_smul] at E
  change weightedForcing g=evenForcing g+(8*g^2)•HOp (oddKernel g) (evenForcing g) at E
  unfold opOdd
  rw [E]
  change evenForcing g+(8*g^2)•HOp (oddKernel g) (evenForcing g)=
    evenForcing g+(2:ℝ)•((4*g^2)•HOp (oddKernel g) (evenForcing g))
  rw [smul_smul]
  congr 2
  ring

theorem actual_middle_equation(g:ℝ)(f:H)
    (F:f+(4*g^2)•HOp (fullKernel g) f=weightedForcing g):
    middle (opEven g) (opOdd g) (odd_positive g) f=(2:ℝ)•evenForcing g:=by
  apply (DEquiv (opOdd g) (odd_positive g)).injective
  rw [factor_eval,exact_full_operator,F,actual_source_factor,map_smul]

theorem readout_inner(g:ℝ)(f:H):
    ⟪evenForcing g,f⟫_ℝ=Happly (evenKernel g) f 0:=by
  rw [MeasureTheory.L2.inner_def]
  unfold Happly
  apply integral_congr_ae
  have E:(evenForcing g)=ᵐ[thermalMeasure] potential (evenKernel g):=
    BoundedContinuousFunction.coeFn_toLp _ _ _ _
  filter_upwards [E] with t T
  rw [T,Real.inner_apply]
  change K0 g t 0*f t=K0 g 0 t*f t
  rw [even_symm]

theorem actual_zero_readout(g:ℝ)(f:H):
    pointRep g f 0=1/2-4*g^2*⟪evenForcing g,f⟫_ℝ:=by
  unfold pointRep
  change Kfull g 0 0-4*g^2*Happly (fullKernel g) f 0=_
  rw [Kfull_zero_zero,readout_inner]
  unfold Happly
  congr 2
  apply integral_congr_ae
  apply ae_of_all _
  intro s
  change Kfull g 0 s*f s=K0 g 0 s*f s
  rw [full_zero_row]

#print axioms actual_source_factor
#print axioms actual_middle_equation
#print axioms actual_zero_readout
end AdS5CFT4.Perturbative.BES.Cusp
