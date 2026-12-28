import AdS5CFT4.Gauge.TwistedIRVectorMass
/-! Actual radial massive Cartan mode of each mass eigenvector,
including a true original gauge potential and its ordinary
derivative jets. Selected UV-decaying representatives on local
AdS3 Poincare product, not a complete mode spectrum or a global
regular mode at the other Poincare end. The unit-source spin-one
dimension readout uses Δ−1=(abs μ)ℓ for the AdS3 vector branch. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
open Real Filter Set
open scoped Topology
def temporal(μ:ℝ)(x:Three)(r:ℝ)(i:Fin 3):ℝ:=x i*exp (-(abs μ)*r)
def spatial(μ:ℝ)(x:Three)(r:ℝ)(i:Fin 3):ℝ:=μ/(abs μ)*temporal μ x r i
def electricU(μ:ℝ)(x:Three)(r:ℝ)(i:Fin 3):ℝ:= -(abs μ)*temporal μ x r i
def electricV(μ:ℝ)(x:Three)(r:ℝ)(i:Fin 3):ℝ:=μ/(abs μ)*electricU μ x r i
theorem actual_temporal_jet(μ:ℝ)(x:Three)(r:ℝ)(i:Fin 3):
    HasDerivAt (fun t=>temporal μ x t i) (electricU μ x r i) r:=by
  unfold electricU temporal
  apply ((((hasDerivAt_id' r).const_mul (-(abs μ))).exp).const_mul (x i)).congr_deriv
  ring
theorem actual_spatial_jet(μ:ℝ)(x:Three)(r:ℝ)(i:Fin 3):
    HasDerivAt (fun t=>spatial μ x t i) (electricV μ x r i) r:=
  (actual_temporal_jet μ x r i).const_mul (μ/(abs μ))
theorem actual_Ujet(μ:ℝ)(x:Three)(r:ℝ)(i:Fin 3):
    HasDerivAt (fun t=>electricU μ x t i) (-(abs μ)*electricU μ x r i) r:=
  (actual_temporal_jet μ x r i).const_mul (-(abs μ))
theorem actual_Vjet(μ:ℝ)(x:Three)(r:ℝ)(i:Fin 3):
    HasDerivAt (fun t=>electricV μ x t i) (-(abs μ)*electricV μ x r i) r:=by
  apply ((actual_Ujet μ x r i).const_mul (μ/(abs μ))).congr_deriv
  unfold electricV;ring
theorem actual_eigen_scaling(L μ c:ℝ)(x:Three)(eigen:∀i,massApply L x i=μ*x i)(i:Fin 3):
    massApply L (fun j=>c*x j) i=μ*(c*x i):=by
  rw [actual_mass_sum,←Finset.mul_sum,show (c*(∑j:Fin 3,x j)-c*x i)/L=c*(((∑j:Fin 3,x j)-x i)/L) by ring,
    ←actual_mass_sum,eigen]
  ring
theorem actual_eigen_modes {L μ y:ℝ}(hl:0<L)(hy:0<y)(hn:μ≠0)(x:Three)
    (eigen:∀i,massApply L x i=μ*x i)(r:ℝ):
    allRows L (electricU μ x) (electricV μ x) r y:=by
  apply (actual_rows_iff hl hy _ _ _ _ (actual_Ujet μ x r) (actual_Vjet μ x r)).2
  have X(i:Fin 3):massApply L (electricU μ x r) i=μ*electricU μ x r i:=by
    have E:(electricU μ x r)=(fun j=>(-(abs μ)*exp (-(abs μ)*r))*x j):=by funext j;unfold electricU temporal;ring
    rw [E,actual_eigen_scaling L μ _ x eigen]
  have Y(i:Fin 3):massApply L (electricV μ x r) i=μ*electricV μ x r i:=by
    have E:(electricV μ x r)=(fun j=>(μ/(abs μ)*(-(abs μ)*exp (-(abs μ)*r)))*x j):=by funext j;unfold electricV electricU temporal;ring
    rw [E,actual_eigen_scaling L μ _ x eigen]
  intro i
  rw [X,Y]
  have P:0<(abs μ):=abs_pos.mpr hn
  have E:(abs μ)^2=μ^2:=sq_abs μ
  constructor
  · unfold electricV
    field_simp [P.ne'] <;>ring
  · unfold electricV
    field_simp [P.ne']
    linear_combination -electricU μ x r i*E
theorem actual_mode_field {L μ y:ℝ}(hy:0<y)(x:Three)(r:ℝ)(q:Fin 3)(i j:Ix):
    rawF L (1/3) (fun t=>temporal μ x t q) (fun t=>spatial μ x t q) r y i j=
      field (electricU μ x r q) (electricV μ x r q) (-L*(1/3)/y^2) i j:=
  actual_field hy (actual_temporal_jet μ x r q) (actual_spatial_jet μ x r q) L (1/3) i j
theorem actual_mode_UV {μ:ℝ}(hn:μ≠0)(x:Three)(i:Fin 3):
    Tendsto (fun r=>temporal μ x r i) atTop (𝓝 0)∧
    Tendsto (fun r=>spatial μ x r i) atTop (𝓝 0):=by
  have D:Tendsto (fun r:ℝ=>(abs μ)*r) atTop atTop:=(tendsto_const_mul_atTop_of_pos (abs_pos.mpr hn)).mpr tendsto_id
  have E:=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp D)
  have H: Tendsto (fun r=>temporal μ x r i) atTop (𝓝 0):=by
    simpa [temporal,Function.comp_def,neg_mul] using E.const_mul (x i)
  exact ⟨H,by simpa [spatial] using H.const_mul (μ/(abs μ))⟩
theorem actual_FG_power {L:ℝ}(hl:0<L)(μ:ℝ)(x:Three)(i:Fin 3)(r:ℝ):
    temporal μ x r i=x i*(exp (-r/ell L))^((abs μ)*ell L):=by
  have E:0<ell L:=by unfold ell;positivity
  rw [Real.rpow_def_of_pos (exp_pos _),log_exp]
  unfold temporal
  congr 1
  apply congrArg Real.exp
  field_simp [E.ne'] <;>ring
#print axioms actual_eigen_modes
#print axioms actual_mode_field
#print axioms actual_mode_UV
#print axioms actual_FG_power
end AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
