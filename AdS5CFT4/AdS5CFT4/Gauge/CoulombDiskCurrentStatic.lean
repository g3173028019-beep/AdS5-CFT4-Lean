import AdS5CFT4.Gauge.CoulombDiskCurrentEquation
/-! Same Schrödinger potential does not force the same current
response under different original kinetic/source variables.
Two exact zero-boundary-momentum unit-source solutions, selected
with bounded A_y and decaying weighted field amplitude in the
interior. No claim of a Goldstone singularity, complete
normalizability, or zero-frequency continuation of the Green's
function from this local static result alone. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskCurrent
open Real Filter Set
open AdS5CFT4.Moduli.RGWall.Disk.CB
open scoped Topology

theorem explicit_weights {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    W L a 2 z=(a/L)/(sinh (k L a*z)*cosh (k L a*z)) ∧
    W L a (-4) z=(a/L)*(cosh (k L a*z))^3/sinh (k L a*z):=by
  have cp:=cosh_pos (k L a*z)
  have sp:=sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  have E:logW L a 2 z=log (a/L)-log (sinh (k L a*z))-log (cosh (k L a*z)):=by
    unfold logW AC xc
    rw [log_exp]
    ring
  have J:logW L a (-4) z=log (a/L)+3*log (cosh (k L a*z))-log (sinh (k L a*z)):=by
    unfold logW AC xc
    rw [log_exp]
    ring
  unfold W
  rw [E,J,exp_sub,exp_sub,exp_log cp,exp_log sp,exp_log (by positivity :0<a/L)]
  constructor
  · ring
  · rw [exp_sub,exp_add,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,exp_nat_mul,
       exp_log cp,exp_log sp,exp_log (by positivity :0<a/L)]

def Q4(_:ℝ):ℝ:=1
def Q2(L a z:ℝ):ℝ:=1/cosh (k L a*z)^2
def Q2D(L a z:ℝ):ℝ:= -2*k L a*sinh (k L a*z)/cosh (k L a*z)^3

theorem Q2_jet(L a z:ℝ):HasDerivAt (Q2 L a) (Q2D L a z) z:=by
  unfold Q2 Q2D
  simp only [one_div]
  have c:=cosh_pos (k L a*z)
  apply ((((hasDerivAt_id' z).const_mul (k L a)).cosh.pow 2).inv
    (sq_pos_of_pos c).ne').congr_deriv
  simp only [id_eq,Pi.pow_apply]
  field_simp [c.ne'] <;>ring

theorem static_fluxes {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    W L a 2 z*deriv Q4 z=0 ∧
    W L a (-4) z*deriv (Q2 L a) z= -2*k L a*a/L:=by
  have H:deriv Q4 z=0:=(hasDerivAt_const z (1:ℝ)).deriv
  rw [H,(Q2_jet L a z).deriv,(explicit_weights hl ha hz).2]
  constructor
  · ring
  · unfold Q2D
    field_simp [(cosh_pos (k L a*z)).ne',(sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)).ne',hl.ne'] <;>ring

theorem actual_static_equations {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    HasDerivAt (fun t=>W L a 2 t*deriv Q4 t) 0 z ∧
    HasDerivAt (fun t=>W L a (-4) t*deriv (Q2 L a) t) 0 z:=by
  have E:(fun t=>W L a 2 t*deriv Q4 t)=ᶠ[𝓝 z] fun _=>0:=
    (eventually_gt_nhds hz).mono fun t ht=>(static_fluxes hl ha ht).1
  have F:(fun t=>W L a (-4) t*deriv (Q2 L a) t)=ᶠ[𝓝 z] fun _=> -2*k L a*a/L:=
    (eventually_gt_nhds hz).mono fun t ht=>(static_fluxes hl ha ht).2
  exact ⟨(hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq E,
    (hasDerivAt_const z (-2*k L a*a/L)).congr_of_eventuallyEq F⟩

theorem true_sources(L a:ℝ):
    Tendsto Q4 (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    Tendsto (Q2 L a) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  constructor
  · unfold Q4;exact tendsto_const_nhds
  · have C:Continuous (Q2 L a):=continuous_iff_continuousAt.mpr fun z=>(Q2_jet L a z).continuousAt
    have E:Q2 L a 0=1:=by simp [Q2]
    rw [←E]
    exact C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem weighted_IR_density {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    W L a 2 z*Q4 z^2=(a/L)/(sinh (k L a*z)*cosh (k L a*z)) ∧
    W L a (-4) z*Q2 L a z^2=(a/L)/(sinh (k L a*z)*cosh (k L a*z)):=by
  rw [(explicit_weights hl ha hz).1,(explicit_weights hl ha hz).2]
  unfold Q4 Q2
  constructor <;>field_simp [(cosh_pos (k L a*z)).ne',
    (sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)).ne',hl.ne'] <;>ring

theorem UV_flux {L a:ℝ}(hl:0<L)(ha:0<a):
    Tendsto (fun z=>W L a 2 z*deriv Q4 z) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun z=>W L a (-4) z*deriv (Q2 L a) z) (𝓝[>] (0:ℝ)) (𝓝 (-2*k L a*a/L)):=by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z (hz:0<z)
    exact (static_fluxes hl ha hz).1.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z (hz:0<z)
    exact (static_fluxes hl ha hz).2.symm

theorem genuine_IR {L a:ℝ}(hl:0<L)(ha:0<a):
    Tendsto (Q2 L a) atTop (𝓝 0) ∧
    Tendsto (fun z=>W L a 2 z*Q4 z^2) atTop (𝓝 0) ∧
    Tendsto (fun z=>W L a (-4) z*Q2 L a z^2) atTop (𝓝 0):=by
  have t:Tendsto (fun z:ℝ=>k L a*z) atTop atTop:=(tendsto_const_mul_atTop_of_pos (kpos hl ha)).mpr tendsto_id
  have en:Tendsto (fun z:ℝ=>exp (-(k L a*z))) atTop (𝓝 0):=tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)
  have ep:=tendsto_exp_atTop.comp t
  have S:Tendsto (fun z:ℝ=>sinh (k L a*z)) atTop atTop:=by
    have h:=(ep.atTop_add en.neg).atTop_mul_const (show 0<(1:ℝ)/2 by norm_num)
    simpa [sinh_eq,sub_eq_add_neg,div_eq_mul_inv,mul_comm,Function.comp_def] using h
  have C:Tendsto (fun z:ℝ=>cosh (k L a*z)) atTop atTop:=by
    have h:=(ep.atTop_add en).atTop_mul_const (show 0<(1:ℝ)/2 by norm_num)
    simpa [cosh_eq,div_eq_mul_inv,mul_comm,Function.comp_def] using h
  have si:=tendsto_inv_atTop_zero.comp S
  have ci:=tendsto_inv_atTop_zero.comp C
  have H:Tendsto (Q2 L a) atTop (𝓝 0):=by
    change Tendsto (fun z=>1/cosh (k L a*z)^2) atTop (𝓝 0)
    simpa [one_div,inv_pow,Function.comp_def] using ci.pow 2
  have G:Tendsto (fun z=>(a/L)/(sinh (k L a*z)*cosh (k L a*z))) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,mul_inv_rev,Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using
      (si.mul ci).const_mul (a/L)
  refine ⟨H,?_,?_⟩
  · apply G.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact (weighted_IR_density hl ha hz).1.symm
  · apply G.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact (weighted_IR_density hl ha hz).2.symm

#print axioms genuine_IR
#print axioms explicit_weights
#print axioms Q2_jet
#print axioms actual_static_equations
#print axioms true_sources
#print axioms weighted_IR_density
#print axioms UV_flux
end AdS5CFT4.Gauge.CoulombDiskCurrent
