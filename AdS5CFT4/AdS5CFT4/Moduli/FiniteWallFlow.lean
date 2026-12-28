import AdS5CFT4.Moduli.FiniteWallHamiltonian
/-! Boundary-dimension-four conformal rescaling at finite wall
and exact square-root energy readout. This is a fixed classical
Brown–York subtraction scheme, not the full quantum deformation. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteWall
open Matrix Black Real
open scoped BigOperators

theorem actual_matrix_trace {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r):
    (blackExtrinsic L H r).trace=Btrace L H r:=by
  obtain ⟨ht,hx⟩:=proper_shape Lp Hp hr
  rw [proper_trace Lp Hp hr]
  unfold blackExtrinsic
  simp [trace_diagonal,Fin.sum_univ_four,ht,hx]
  ring

theorem actual_matrix_wall_stress {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    physicalStress L G (blackExtrinsic L H r)=
      diagonal (fun j=>if j=0 then -energy L G (wcut H r) else pressure L G (wcut H r)):=by
  have wp:=wcut_pos Hp hr
  obtain ⟨ht,hx⟩:=proper_shape Lp Hp hr
  rw [physicalStress,subtracted,actual_matrix_trace Lp Hp hr,proper_trace Lp Hp hr]
  ext i j
  by_cases h:i=j
  · subst j
    by_cases hi:i=0
    · subst i
      simp [blackExtrinsic,ht,energy]
      field_simp [Lp.ne',Gp.ne',wp.ne',Real.pi_ne_zero] <;>ring
    · simp [blackExtrinsic,hi,hx,pressure]
      field_simp [Lp.ne',Gp.ne',wp.ne',Real.pi_ne_zero] <;>ring
  · simp [blackExtrinsic,h,Matrix.one_apply]

def wallScale(L r:ℝ):ℝ:=(r/L)^4
def flowCoupling(L G r:ℝ):ℝ:=4*π*G*L^5/r^4
def boundaryEnergy(L H G:ℝ):ℝ:=3*H^4/(16*π*G*L^5)

theorem actual_scaled_flow {L G r:ℝ}(Lp:0<L)(Gp:0<G)(rp:0<r)(K:Mat)
    (gauss:K.trace^2-(K*K).trace=12/L^2):
    (wallScale L r • physicalStress L G K).trace=
      flowCoupling L G r*quadratic (wallScale L r • physicalStress L G K):=by
  let S:=physicalStress L G K
  have H: S.trace=4*π*G*L*quadratic S:=flat_wall_trace_flow Lp Gp K gauss
  have P:(wallScale L r • S).trace=wallScale L r*S.trace:=by simp [trace_smul,smul_eq_mul]
  have Q:quadratic (wallScale L r • S)=(wallScale L r)^2*quadratic S:=by
    unfold quadratic
    simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul]
    ring
  change (wallScale L r • S).trace=_
  rw [P,Q,H]
  unfold wallScale flowCoupling
  field_simp [Lp.ne',rp.ne'] <;>ring

theorem actual_square_root_energy {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    wallScale L r*energy L G (wcut H r)=
      3/(2*flowCoupling L G r)*(1-Real.sqrt (1-4*flowCoupling L G r*boundaryEnergy L H G/3)):=by
  have rp:=Hp.trans hr
  have H1:4*flowCoupling L G r*boundaryEnergy L H G/3=(H/r)^4:=by
    unfold flowCoupling boundaryEnergy
    field_simp [Lp.ne',Gp.ne',rp.ne',Real.pi_ne_zero] <;>ring
  rw [H1,←wcut]
  unfold wallScale energy flowCoupling
  field_simp [Lp.ne',Gp.ne',rp.ne',Real.pi_ne_zero] <;>ring

theorem exact_energy_inversion {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    let E:=wallScale L r*energy L G (wcut H r)
    boundaryEnergy L H G=E-flowCoupling L G r*E^2/3:=by
  obtain ⟨h4,_,_,_⟩:=black_cutoff_jet Lp Hp hr
  have rp:=Hp.trans hr
  dsimp
  unfold boundaryEnergy wallScale energy flowCoupling
  rw [h4]
  field_simp [Lp.ne',Gp.ne',rp.ne',Real.pi_ne_zero] <;>ring

#print axioms actual_matrix_wall_stress
#print axioms actual_scaled_flow
#print axioms actual_square_root_energy
#print axioms exact_energy_inversion
end AdS5CFT4.Moduli.FiniteWall
