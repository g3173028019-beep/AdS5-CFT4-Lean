import AdS5CFT4.Moduli.SphereSTUOneHorizon
/-! Electric potential and original flux in the one-charge spherical
STU solution, with the genuine X_1^(−2) coupling. F^rt = −H^(1/3)F_rt,
sqrt(−det g) = H^(1/3)r³, and their product with X_1^(−2)
recovers the conserved spherical electric charge. The other two
Cartan fields are exactly zero, hence the STU Chern–Simons source zero. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real MeasureTheory Filter Set
open scoped Topology

def reciprocal(q r:ℝ):ℝ:=(r^2+q)⁻¹
def phi(L q h r:ℝ):ℝ:=aAt L q h*(reciprocal q h-reciprocal q r)
def Efield(L q h r:ℝ):ℝ:=2*r*aAt L q h/(r^2+q)^2
def potential(L h q:ℝ):ℝ:=aAt L q h/(h^2+q)
def chemR(L h q:ℝ):ℝ:=potential L h q/L
def charge(G L h q:ℝ):ℝ:=Real.pi*aAt L q h/(4*G)
def chargeR(G L h q:ℝ):ℝ:=L*charge G L h q

theorem denom_pos{q r:ℝ}(qp:0≤q)(rp:0<r):0<r^2+q:=by positivity
theorem reciprocal_jet{q r:ℝ}(qp:0≤q)(rp:0<r):
    HasDerivAt (reciprocal q) (-2*r/(r^2+q)^2) r:=by
  apply (((hasDerivAt_pow 2 r).add_const q).inv (denom_pos qp rp).ne').congr_deriv
  norm_num
theorem actual_phi_jet{q r:ℝ}(qp:0≤q)(rp:0<r)(L h:ℝ):
    HasDerivAt (phi L q h) (Efield L q h r) r:=by
  apply (((reciprocal_jet qp rp).const_sub (reciprocal q h)).const_mul _).congr_deriv
  unfold Efield
  ring

theorem horizon_gauge(L q h:ℝ):phi L q h h=0:=by unfold phi;ring

theorem physical_source(L h q:ℝ):
    Tendsto (phi L q h) atTop (𝓝 (potential L h q)):=by
  have D:Tendsto (fun r:ℝ=>r^2+q) atTop atTop:=
    tendsto_atTop_add_const_right atTop q (tendsto_pow_atTop (by decide:2≠0) : Tendsto (fun r:ℝ=>r^2) atTop atTop)
  have V:=tendsto_inv_atTop_zero.comp D
  convert (V.const_sub (reciprocal q h)).const_mul (aAt L q h) using 1
  · rfl
  · unfold potential reciprocal;ring

def raisedRT(L q h r:ℝ):ℝ:=-R q r^2*Efield L q h r
theorem actual_raising{L q h r:ℝ}(F:f L (mAt L q h) q r≠0):
    (radialCoeff L (mAt L q h) q r)⁻¹*(timeCoeff L (mAt L q h) q r)⁻¹*
       Efield L q h r=raisedRT L q h r:=by
  unfold radialCoeff timeCoeff raisedRT
  field_simp [F,(R_pos q r).ne'] <;>ring

def electricFlux(L q h r:ℝ):ℝ:=R q r^2*r^3*(X q r 0)⁻¹^2*raisedRT L q h r
theorem actual_flux{q r:ℝ}(qp:0≤q)(rp:0<r)(L h:ℝ):electricFlux L q h r= -2*aAt L q h:=by
  unfold electricFlux X raisedRT Efield
  simp
  have E:R q r^12=((r^2+q)/r^2)^2:=by
    rw [show (12:ℕ)=6*2 by decide,pow_mul,R_six qp rp]
    unfold H
    congr 1
    field_simp [rp.ne'] <;>ring
  calc
    _=R q r^12*r^3*(2*r*aAt L q h/(r^2+q)^2):=by ring
    _=_:=by
      rw [E]
      field_simp [rp.ne',(denom_pos qp rp).ne'] <;>ring

theorem source_free_Maxwell{q r:ℝ}(qp:0≤q)(rp:0<r)(L h:ℝ):
    deriv (electricFlux L q h) r=0:=by
  have E:(electricFlux L q h)=ᶠ[𝓝 r](fun _=> -2*aAt L q h):=
    (eventually_gt_nhds rp).mono (fun s sp=>actual_flux qp sp L h)
  rw [E.deriv_eq,deriv_const]

theorem actual_charge{q r G:ℝ}(qp:0≤q)(rp:0<r)(Gp:0<G)(L h:ℝ):
    ∫ _:Global.S3,-electricFlux L q h r/(16*Real.pi*G) ∂Global.area3=charge G L h q:=by
  rw [actual_flux qp rp L h]
  simp [Global.unit3_area,smul_eq_mul,charge]
  field_simp [pi_ne_zero,Gp.ne'] <;>ring

theorem actual_R_ensemble(G h q:ℝ){L:ℝ}(Lp:0<L):
    chemR L h q*chargeR G L h q=potential L h q*charge G L h q:=by
  unfold chemR chargeR
  field_simp [Lp.ne'] <;>ring

#print axioms actual_phi_jet
#print axioms source_free_Maxwell
#print axioms actual_charge
end AdS5CFT4.Moduli.SphereSTUOne
