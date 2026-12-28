import AdS5CFT4.Gauge.CartanVorticalForms
import AdS5CFT4.Moduli.D3Newton
/-! The selected absent Cartan's leading response in weak chemical
potentials and linear vorticity. Its O(μν ω) Maxwell principal
operator is the neutral brane in its local rest frame. Both
source potentials are normalizable and no boundary magnetic
source is imposed. Original inverse and determinant normalize
the radial flux (no fitted hydrodynamic coefficient). -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanVortical
open Real Matrix Filter Set
open scoped Topology
open AdS5CFT4.Gauge.CartanChiral
open AdS5CFT4.Moduli.Black (lapse lapseD)
def restMatrix (L H ω r:ℝ):Matrix Idx Idx ℝ:=metric L H ω (rest r)
theorem rest_det (L H ω r:ℝ):(restMatrix L H ω r).det= -(r/L)^6:=by
  let A:=restMatrix L H ω r
  have M:A.submatrix (1:Idx).succAbove Fin.succ=
      Matrix.diagonal (![1,(r/L)^2,(r/L)^2,(r/L)^2]:Fin 4→ℝ):=by
    ext i j
    change metric L H ω (rest r) ((1:Idx).succAbove i) (Fin.succ j)=_
    rw [rest_metric]
    fin_cases i <;>fin_cases j <;>norm_num [Matrix.diagonal_apply,Fin.succAbove]
  change A.det=_
  rw [Matrix.det_succ_row A 1]
  simp_rw [show ∀i j,A i j=metric L H ω (rest r) i j from fun _ _=>rfl,rest_metric]
  norm_num [Fin.sum_univ_succ]
  rw [M,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]
  ring
theorem actual_rest_volume {L H ω r:ℝ}(lp:0<L)(rp:0<r):
    sqrt (-(restMatrix L H ω r).det)=(r/L)^3:=by
  rw [rest_det,neg_neg,show (r/L)^6=((r/L)^3)^2 by ring,sqrt_sq (by positivity)]
def raisedResponse (L H ω r p:ℝ)(i j:Idx):ℝ:=
  ∑a:Idx,∑b:Idx,inverse L H ω (rest r) i a*inverse L H ω (rest r) j b*(responseForm p 0 a b)
theorem raised_radial_z (L H ω r p:ℝ):raisedResponse L H ω r p 1 4=lapse L H r*(L/r)^2*p:=by
  unfold raisedResponse
  simp_rw [rest_inverse]
  norm_num [Fin.sum_univ_succ,responseForm,ePair] <;>ring
def radialFlux (L H ω r p:ℝ):ℝ:=sqrt (-(restMatrix L H ω r).det)*raisedResponse L H ω r p 1 4
theorem actual_radial_flux {L H ω r p:ℝ}(lp:0<L)(rp:0<r):
    radialFlux L H ω r p=r/L*lapse L H r*p:=by
  rw [radialFlux,actual_rest_volume lp rp,raised_radial_z]
  field_simp [lp.ne',rp.ne'] <;>ring
def responsePotential (L ω μ ν r:ℝ):ℝ:=ω*μ*ν*L^3/r^2
theorem response_jet {L ω μ ν r:ℝ}(rp:0<r):
    HasDerivAt (responsePotential L ω μ ν) (-2*ω*μ*ν*L^3/r^3) r:=by
  unfold responsePotential
  apply ((hasDerivAt_const r (ω*μ*ν*L^3)).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 rp.ne')).congr_deriv
  field_simp [rp.ne'] <;>ring
def physicalFlux (L H ω μ ν r:ℝ):ℝ:=radialFlux L H ω r (deriv (responsePotential L ω μ ν) r)
theorem integrated_flux {L H ω μ ν r:ℝ}(lp:0<L)(rp:0<r):
    physicalFlux L H ω μ ν r=2*ω*(phi H μ r*phi H ν r-μ*ν):=by
  unfold physicalFlux
  rw [actual_radial_flux lp rp,(response_jet rp).deriv]
  unfold lapse phi
  field_simp [lp.ne',rp.ne'] <;>ring
theorem horizon_regular {L H ω μ ν:ℝ}(lp:0<L)(hp:0<H):
    physicalFlux L H ω μ ν H=0 ∧
    ContinuousAt (responsePotential L ω μ ν) H:=by
  rw [integrated_flux lp hp,phi_horizon hp,phi_horizon hp]
  exact ⟨by ring,(response_jet hp).continuousAt⟩
theorem actual_radial_equation {L H ω μ ν r:ℝ}(lp:0<L)(rp:0<r):
    -deriv (physicalFlux L H ω μ ν) r+
      wedgeSlots (exterior (electricA ω H μ) (rest r)) (exterior (electricA ω H ν) (rest r)) 4=0:=by
  have E:physicalFlux L H ω μ ν =ᶠ[𝓝 r] (fun t=>2*ω*(phi H μ t*phi H ν t-μ*ν)):=by
    filter_upwards [eventually_gt_nhds rp] with t ht
    exact integrated_flux lp ht
  rw [E.deriv_eq,actual_CS_product rp]
  have J:HasDerivAt (fun t=>2*ω*(phi H μ t*phi H ν t-μ*ν))
      (2*ω*(phiD H μ r*phi H ν r+phi H μ r*phiD H ν r)) r:=
    (((phi_jet (H:=H) (μ:=μ) rp).fun_mul (phi_jet (H:=H) (μ:=ν) rp)).sub_const (μ*ν)).const_mul (2*ω)
  rw [J.deriv,((phi_jet (H:=H) (μ:=μ) rp).fun_mul (phi_jet (H:=H) (μ:=ν) rp)).deriv]
  norm_num
def covariantCurrent (L H G ω m n r:ℝ):ℝ:= -L/(16*Real.pi*G)*physicalFlux L H ω (L*m) (L*n) r
theorem actual_flux_uv {L H ω μ ν:ℝ}(lp:0<L):
    Tendsto (physicalFlux L H ω μ ν) atTop (𝓝 (-2*ω*μ*ν)):=by
  have A:=(((phi_uv H μ).mul (phi_uv H ν)).sub (tendsto_const_nhds (x:=μ*ν))).const_mul (2*ω)
  have E:2*ω*((0:ℝ)*0-μ*ν)= -2*ω*μ*ν:=by ring
  rw [E] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (integrated_flux lp hr).symm
theorem covariant_vortical {L H G ω m n:ℝ}(lp:0<L)(gp:0<G):
    Tendsto (covariantCurrent L H G ω m n) atTop
      (𝓝 (L^3/(8*Real.pi*G)*ω*m*n)):=by
  unfold covariantCurrent
  have A:=(actual_flux_uv (H:=H) (ω:=ω) (μ:=L*m) (ν:=L*n) lp).const_mul (-L/(16*Real.pi*G))
  have E: -L/(16*Real.pi*G)*(-2*ω*(L*m)*(L*n))=L^3/(8*Real.pi*G)*ω*m*n:=by
    field_simp [gp.ne',Real.pi_ne_zero] <;>ring
  rw [E] at A
  exact A
theorem D3_vortical {gs α L G10 G r H ω m n:ℝ}(hg:0<gs)(ha:0<α)
    (lp:0<L)(ht:0<G10)(gp:0<G)(hr:0<r)(N:ℕ)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)
    (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    Tendsto (covariantCurrent L H G ω m n) atTop
      (𝓝 ((N:ℝ)^2/(4*Real.pi^2)*ω*m*n)):=by
  have A:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha lp ht gp hr N flux iib red
  have E:L^3/(8*Real.pi*G)=(N:ℝ)^2/(4*Real.pi^2):=by
    calc _=(Real.pi*L^3/(8*G))/(Real.pi^2):=by field_simp [gp.ne',Real.pi_ne_zero] <;>ring
         _=_:=by rw [A];ring
  rw [←E]
  exact covariant_vortical lp gp
#print axioms actual_radial_equation
#print axioms D3_vortical
#print axioms horizon_regular
end AdS5CFT4.Gauge.CartanVortical
