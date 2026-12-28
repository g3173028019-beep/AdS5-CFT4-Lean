import AdS5CFT4.Gauge.CartanVorticalMetric
import AdS5CFT4.Gauge.CartanChiralHodge
/-! The regular EF potential A=φ(r)u for each weak Cartan
chemical potential, with φ=μ H²/r² and no imposed boundary gauge
field. Actual derivatives at rest include radial electric field
and induced vorticity magnetic components proportional to φ,
which vanish at the boundary. The full CS source of the third
Cartan is the true derivative of the product of the two potentials. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanVortical
open Real Filter Set
open scoped Topology
open AdS5CFT4.Gauge.CartanChiral
def phi (H μ r:ℝ):ℝ:=μ*H^2/r^2
def phiD (H μ r:ℝ):ℝ:=-2*μ*H^2/r^3
theorem phi_jet {H μ r:ℝ}(rp:0<r):HasDerivAt (phi H μ) (phiD H μ r) r:=by
  unfold phi phiD
  apply ((hasDerivAt_const r (μ*H^2)).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 rp.ne')).congr_deriv
  field_simp [rp.ne'] <;>ring
theorem phi_horizon {H μ:ℝ}(hp:0<H):phi H μ H=μ:=by
  unfold phi;field_simp [hp.ne']
theorem phi_uv (H μ:ℝ):Tendsto (phi H μ) atTop (𝓝 0):=by
  unfold phi
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n:=2) (by decide))
def electricA (ω H μ:ℝ)(P:Pnt)(i:Idx):ℝ:=phi H μ (P 1)*velocity ω P i
theorem rest_potential (ω H μ r:ℝ)(i:Idx):
    electricA ω H μ (rest r) i= -phi H μ r*δ i 0:=by
  unfold electricA
  rw [rest_velocity]
  fin_cases i <;>norm_num [rest,δ]
theorem electricA_jet {H μ r:ℝ}(rp:0<r)(ω:ℝ)(k i:Idx):
    spaceD (fun P=>electricA ω H μ P i) (rest r) k=
      -phiD H μ r*δ k 1*δ i 0+
      phi H μ r*(-ω*δ i 2*δ k 3+ω*δ i 3*δ k 2):=by
  have J:∀k:Idx,HasDerivAt (fun s=>phi H μ ((Function.update (rest r) k s) 1))
      (phiD H μ r*δ k 1) ((rest r) k):=by
    intro k
    fin_cases k <;>norm_num [Function.update_apply,rest,δ]
    all_goals first | exact phi_jet rp | exact hasDerivAt_const _ _
  have V:∀k i:Idx,DifferentiableAt ℝ (fun s=>velocity ω (Function.update (rest r) k s) i) ((rest r) k):=by
    intro k i
    fin_cases i
    · unfold velocity speedNorm
      fin_cases k <;>norm_num [Function.update_apply,rest] <;>fun_prop (disch:=positivity)
    all_goals fin_cases k <;>norm_num [Function.update_apply,rest,velocity] <;>fun_prop
  have E:HasDerivAt (fun s=>velocity ω (Function.update (rest r) k s) i)
      (-ω*δ i 2*δ k 3+ω*δ i 3*δ k 2) ((rest r) k):=by
    apply (V k i).hasDerivAt.congr_deriv
    exact original_velocity_jet ω r k i
  have A:=((J k).fun_mul E).deriv
  unfold spaceD electricA
  rw [A,Function.update_eq_self,rest_velocity]
  have K:((![-1,0,0,0,0]:One) i)= -δ i 0:=by fin_cases i <;>norm_num [δ]
  rw [K]
  rw [show rest r 1=r from rfl]
  ring
def physicalForm (φ p ω:ℝ):Two:=fun i j=>electricForm (-p) i j+magneticForm (2*ω*φ) i j
theorem actual_F {H μ r:ℝ}(rp:0<r)(ω:ℝ)(i j:Idx):
    exterior (electricA ω H μ) (rest r) i j=physicalForm (phi H μ r) (phiD H μ r) ω i j:=by
  unfold exterior
  rw [electricA_jet rp,electricA_jet rp]
  fin_cases i <;>fin_cases j <;>norm_num [physicalForm,electricForm,magneticForm,ePair,δ] <;>ring
theorem actual_CS_slots {H μ ν r:ℝ}(rp:0<r)(ω:ℝ)(i:Idx):
    wedgeSlots (exterior (electricA ω H μ) (rest r)) (exterior (electricA ω H ν) (rest r)) i=
      if i=4 then 2*ω*(phiD H μ r*phi H ν r+phi H μ r*phiD H ν r) else 0:=by
  have A:exterior (electricA ω H μ) (rest r)=physicalForm (phi H μ r) (phiD H μ r) ω:=by
    funext i j;exact actual_F rp ω i j
  have B:exterior (electricA ω H ν) (rest r)=physicalForm (phi H ν r) (phiD H ν r) ω:=by
    funext i j;exact actual_F rp ω i j
  rw [A,B]
  fin_cases i <;>norm_num [wedgeSlots,wedge4,physicalForm,electricForm,magneticForm,ePair] <;>ring
theorem actual_CS_product {H μ ν r:ℝ}(rp:0<r)(ω:ℝ)(i:Idx):
    wedgeSlots (exterior (electricA ω H μ) (rest r)) (exterior (electricA ω H ν) (rest r)) i=
      if i=4 then 2*ω*deriv (fun u=>phi H μ u*phi H ν u) r else 0:=by
  rw [actual_CS_slots rp,((phi_jet (H:=H) (μ:=μ) rp).fun_mul (phi_jet (H:=H) (μ:=ν) rp)).deriv]
theorem no_external_source (ω H μ:ℝ)(i:Idx):
    Tendsto (fun r=>electricA ω H μ (rest r) i) atTop (𝓝 0):=by
  simp_rw [rest_potential]
  simpa using ((phi_uv H μ).neg.mul_const (δ i 0))
#print axioms actual_F
#print axioms actual_CS_product
#print axioms no_external_source
end AdS5CFT4.Gauge.CartanVortical
