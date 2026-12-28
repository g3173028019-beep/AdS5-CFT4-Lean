import AdS5CFT4.Moduli.D3ProbeQuartic
/-! The actual extremal flat-ended D3 probe with position moving
in a Cartesian transverse two-plane, expressed in polar variables.
The other four transverse coordinates are held fixed at zero.
Use the original classical string-frame D3 harmonic metric and
static WZ subtraction as already checked; no test-geodesic or
thermal black-brane ansatz replaces the D3 DBI. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeOrbit
open Real Matrix Filter
open scoped Matrix

def warp(L r:ℝ):ℝ:=1+L^4/r^4
theorem warp_pos(L r:ℝ):0<warp L r:=by unfold warp;positivity

def cartVelocity(r θ u w:ℝ):Fin 2→ℝ:=![u*cos θ-r*w*sin θ,u*sin θ+r*w*cos θ]
theorem measured_polar_speed(r θ u w:ℝ):cartVelocity r θ u w 0^2+cartVelocity r θ u w 1^2=u^2+r^2*w^2:=by
  norm_num [cartVelocity]
  linear_combination (u^2+r^2*w^2)*cos_sq_add_sin_sq θ

theorem polar_curve_jets {r θ:ℝ→ℝ}{t u w:ℝ}(hr:HasDerivAt r u t)(hθ:HasDerivAt θ w t):
    HasDerivAt (fun s=>r s*cos (θ s)) (cartVelocity (r t) (θ t) u w 0) t ∧
    HasDerivAt (fun s=>r s*sin (θ s)) (cartVelocity (r t) (θ t) u w 1) t:=by
  constructor
  · apply (hr.mul hθ.cos).congr_deriv;simp [cartVelocity] <;>ring
  · apply (hr.mul hθ.sin).congr_deriv;simp [cartVelocity] <;>ring

def speedSq(r u w:ℝ):ℝ:=u^2+r^2*w^2
def branch(L r u w:ℝ):ℝ:=1-warp L r*speedSq r u w

def orbitMatrix(L r u w:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  let c:=(sqrt (warp L r))⁻¹
  diagonal ![-c+sqrt (warp L r)*speedSq r u w,c,c,c]

theorem original_orbit_det(L r u w:ℝ):-(orbitMatrix L r u w).det=branch L r u w/(warp L r)^2:=by
  have sp:0≤speedSq r u w:=by unfold speedSq;positivity
  have A:orbitMatrix L r u w=Probe4.movingBlock (warp L r) (sqrt (speedSq r u w)):=by
    unfold orbitMatrix Probe4.movingBlock
    rw [sq_sqrt sp]
  rw [A,(Probe4.actual_DBIs (warp_pos L r) _).2,sq_sqrt sp]
  rfl

def originalLag(T L r u w:ℝ):ℝ:=T*((warp L r)⁻¹-sqrt (-(orbitMatrix L r u w).det))
def orbitLag(L r u w:ℝ):ℝ:=(1-sqrt (branch L r u w))/warp L r

theorem actual_normalized_lag(T L r u w:ℝ):originalLag T L r u w=T*orbitLag L r u w:=by
  rw [originalLag,original_orbit_det,sqrt_div' _ (sq_nonneg _),sqrt_sq (warp_pos L r).le]
  unfold orbitLag;ring

def gamma(L r u w:ℝ):ℝ:=(sqrt (branch L r u w))⁻¹
def radialP(L r u w:ℝ):ℝ:=gamma L r u w*u
def angularP(L r u w:ℝ):ℝ:=gamma L r u w*r^2*w
def energy(L r u w:ℝ):ℝ:=u*radialP L r u w+w*angularP L r u w-orbitLag L r u w

theorem actual_canonical_energy {L r u w:ℝ}(h:0<branch L r u w):
    energy L r u w=(gamma L r u w-1)/warp L r:=by
  let q:=sqrt (branch L r u w)
  have qp:0<q:=sqrt_pos.mpr h
  have qs:q^2=branch L r u w:=sq_sqrt h.le
  have hp:=warp_pos L r
  unfold energy radialP angularP orbitLag gamma
  change u*(q⁻¹*u)+w*(q⁻¹*r^2*w)-(1-q)/warp L r=(q⁻¹-1)/warp L r
  field_simp [qp.ne',hp.ne']
  unfold branch speedSq at qs
  linear_combination qs

theorem energy_gamma_readout {L r u w:ℝ}(h:0<branch L r u w):
    gamma L r u w=1+warp L r*energy L r u w:=by
  rw [actual_canonical_energy h]
  field_simp [(warp_pos L r).ne'];ring

theorem positive_energy_for_motion {L r u w:ℝ}(h:0<branch L r u w)(v:0<speedSq r u w):
    0<energy L r u w:=by
  rw [actual_canonical_energy h]
  have q:sqrt (branch L r u w)<1:=by
    rw [←sqrt_one];apply sqrt_lt_sqrt h.le
    unfold branch;linarith [mul_pos (warp_pos L r) v]
  have inv:1<gamma L r u w:=by rw [gamma,←one_div];apply (lt_div_iff₀ (sqrt_pos.mpr h)).mpr;simpa using q
  exact div_pos (sub_pos.mpr inv) (warp_pos L r)
#print axioms polar_curve_jets
#print axioms original_orbit_det
#print axioms actual_canonical_energy
end AdS5CFT4.Moduli.ProbeOrbit
