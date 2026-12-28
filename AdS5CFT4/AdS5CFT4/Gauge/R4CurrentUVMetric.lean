import AdS5CFT4.Gauge.R4CurrentLowRows
/-! Actual Einstein-frame exterior metric principal Maxwell term in the
coordinate u=(H/r)². The remaining corrected UV canonical prescription
is physics input (original coupled action). This calculates the
H² prefactor independently of the low-frequency corrected equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Current
open Real Matrix Filter Set
open AdS5CFT4.Gauge.R4Trailing
open scoped BigOperators Topology

abbrev Ix:=Fin 5
def warpRad (L γ u:ℝ):ℝ:=L^2/(4*u^2*f u)*exp (2*γ*b (u^2))
def warpS (L H u:ℝ):ℝ:=H^2/(L^2*u)
def warpT (L H γ u:ℝ):ℝ:=warpS L H u*f u*exp (2*γ*k (u^2))
def metric (L H γ u:ℝ):Matrix Ix Ix ℝ:=diagonal fun i=>
  if i=0 then warpRad L γ u else if i=4 then -warpT L H γ u else warpS L H u
def inverse (L H γ u:ℝ):Matrix Ix Ix ℝ:=diagonal fun i=>
  if i=0 then (warpRad L γ u)⁻¹ else if i=4 then -(warpT L H γ u)⁻¹ else (warpS L H u)⁻¹
theorem actual_inverse {L H γ u:ℝ}(hL:0<L)(hH:0<H)(hu:u∈Ioo (0:ℝ) 1):
    metric L H γ u*inverse L H γ u=1:=by
  have F:0<f u:=interior_f hu
  have R:0<warpRad L γ u:=by unfold warpRad;have U:=hu.1;positivity
  have S:0<warpS L H u:=by unfold warpS;have :=hu.1;positivity
  have T:0<warpT L H γ u:=by unfold warpT;positivity
  rw [metric,inverse,diagonal_mul_diagonal]
  ext i j
  by_cases E:i=j
  · subst j
    fin_cases i <;>norm_num [Matrix.one_apply,R.ne',S.ne',T.ne']
  · simp [diagonal_apply,Matrix.one_apply,E]

def volume (L H γ u:ℝ):ℝ:=sqrt (-(metric L H γ u).det)
theorem actual_volume {L H γ u:ℝ}(hL:0<L)(hH:0<H)(hu:u∈Ioo (0:ℝ) 1):
    volume L H γ u=H^4/(2*L^3*u^3)*exp (γ*(b (u^2)+k (u^2))):=by
  have F:0<f u:=interior_f hu
  have U:0<u:=hu.1
  have E:-(metric L H γ u).det=(H^4/(2*L^3*u^3)*exp (γ*(b (u^2)+k (u^2))))^2:=by
    rw [metric,det_diagonal]
    norm_num [Fin.prod_univ_succ,warpRad,warpS,warpT]
    rw [mul_pow,pow_two (exp _),←exp_add,
      show γ*(b (u^2)+k (u^2))+γ*(b (u^2)+k (u^2))=
        2*γ*b (u^2)+2*γ*k (u^2) by ring,exp_add]
    field_simp [hL.ne',F.ne',U.ne'] <;>ring
  rw [volume,E,sqrt_sq (by positivity)]
def momentumWeight (L H g2 γ u:ℝ):ℝ:=
  volume L H γ u*inverse L H γ u 0 0*inverse L H γ u 1 1/g2
def extendedWeight (L H g2 γ u:ℝ):ℝ:=
  2*H^2/(L^3*g2)*f u*exp (γ*(k (u^2)-b (u^2)))
theorem actual_weight {L H g2 γ u:ℝ}(hL:0<L)(hH:0<H)(hg:0<g2)(hu:u∈Ioo (0:ℝ) 1):
    momentumWeight L H g2 γ u=extendedWeight L H g2 γ u:=by
  rw [momentumWeight,actual_volume hL hH hu]
  norm_num [inverse,warpRad,warpS,extendedWeight]
  rw [show γ*(b (u^2)+k (u^2))=2*γ*b (u^2)+γ*(k (u^2)-b (u^2)) by ring,exp_add]
  field_simp [hL.ne',hH.ne',hg.ne',hu.1.ne',(interior_f hu).ne',(exp_pos _).ne'] <;>ring

/-- Canonical UV kinetic momentum: derivative with respect to the
real Maxwell transverse radial slope. The two antisymmetric rows in
F_{μν}F^{μν} turn the usual 1/4 into 1/2. -/
def radialDensity (L H g2 γ u p:ℝ):ℝ:=momentumWeight L H g2 γ u*p^2/2
theorem actual_radial_variation {L H g2 γ u:ℝ}(hL:0<L)(hH:0<H)(hg:0<g2)
    (hu:u∈Ioo (0:ℝ) 1)(p:ℝ):
    HasDerivAt (radialDensity L H g2 γ u) (extendedWeight L H g2 γ u*p) p:=by
  have J:=(((hasDerivAt_pow 2 p).const_mul (momentumWeight L H g2 γ u)).div_const 2)
  convert J using 1
  · rfl
  · rw [actual_weight hL hH hg hu];ring
theorem actual_weight_uv {L H g2 γ:ℝ}(hL:0<L)(hH:0<H)(hg:0<g2):
    Tendsto (momentumWeight L H g2 γ) (𝓝[>] 0) (𝓝 (2*H^2/(L^3*g2))) :=by
  have C:Continuous (extendedWeight L H g2 γ):=by
    unfold extendedWeight f k a b;fun_prop
  have E:extendedWeight L H g2 γ 0=2*H^2/(L^3*g2):=by
    norm_num [extendedWeight,f,k,a,b]
  have Z:=C.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi 0)
  change Tendsto (extendedWeight L H g2 γ) (𝓝[>] 0) (𝓝 (extendedWeight L H g2 γ 0)) at Z
  rw [E] at Z
  apply Z.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht h1
  exact (actual_weight hL hH hg ⟨ht,h1⟩).symm
#print axioms actual_inverse
#print axioms actual_volume
#print axioms actual_radial_variation
#print axioms actual_weight_uv
end AdS5CFT4.Gauge.R4Current
