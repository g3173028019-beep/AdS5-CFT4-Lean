import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.D3WorldvolumeSchwarzschild
open Real Filter Set
open scoped Topology BigOperators

def f(m r:ℝ):ℝ:=1-2*m/r
def f1(m r:ℝ):ℝ:=2*m/r^2
def f2(m r:ℝ):ℝ:= -4*m/r^3
theorem actual_seed_jets {r:ℝ}(hr:0<r)(m:ℝ):HasDerivAt (f m) (f1 m r) r ∧ HasDerivAt (f1 m) (f2 m r) r:=by
  constructor
  · apply ((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_const r (2*m)).div (hasDerivAt_id r) hr.ne')).congr_deriv
    unfold f1;simp only [id_eq];field_simp [hr.ne'] <;>ring
  · apply ((hasDerivAt_const r (2*m)).div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.ne')).congr_deriv
    unfold f2;field_simp [hr.ne'] <;>ring

def warp(L u:ℝ):ℝ:=exp (u/L)
def warp1(L u:ℝ):ℝ:=warp L u/L
def warp2(L u:ℝ):ℝ:=warp L u/L^2
theorem actual_warp_jets(L u:ℝ):HasDerivAt (warp L) (warp1 L u) u ∧ HasDerivAt (warp1 L) (warp2 L u) u:=by
  have j:HasDerivAt (warp L) (warp1 L u) u:=by
    convert (((hasDerivAt_id u).div_const L).exp) using 1 <;> first | rfl | simp [warp,warp1,div_eq_mul_inv,mul_comm]
  refine ⟨j,?_⟩
  apply (j.div_const L).congr_deriv
  unfold warp1 warp2;ring

theorem actual_warp_coeff {L:ℝ}(hL:0<L)(u:ℝ):warp1 L u/warp L u=1/L ∧ warp2 L u/warp L u=1/L^2:=by
  have hw:warp L u≠0:=ne_of_gt (exp_pos _)
  unfold warp1 warp2
  constructor <;> field_simp [hw,hL.ne'] <;> ring

theorem actual_FG_scale {L z:ℝ}(hL:0<L)(hz:0<z):1/(warp L (-L*log (z/L)))^2=(z/L)^2:=by
  have e:warp L (-L*log (z/L))=(z/L)⁻¹:=by
    unfold warp
    rw [show -L*log (z/L)/L= -log (z/L) by field_simp [hL.ne'] <;>ring,Real.exp_neg,Real.exp_log (div_pos hz hL)]
  rw [e];field_simp [hz.ne',hL.ne'] <;>ring

def schPlanes(m r:ℝ):Fin 6→ℝ:=![f2 m r/2,f1 m r/(2*r),f1 m r/(2*r),-f1 m r/(2*r),-f1 m r/(2*r),(1-f m r)/r^2]
def planeSign:Fin 6→ℝ:= ![-1,-1,-1,1,1,1]
theorem actual_schPlanes {r:ℝ}(hr:0<r)(m:ℝ):schPlanes m r= ![-2*(m/r^3),m/r^3,m/r^3,-(m/r^3),-(m/r^3),2*(m/r^3)]:=by
  funext i;fin_cases i <;> simp [schPlanes,f,f1,f2] <;> field_simp [hr.ne'] <;> ring
def extPlanes(L z m r:ℝ):Fin 6→ℝ:=fun i=>(z/L)^2*schPlanes m r i-planeSign i/L^2
def radPlanes(L:ℝ):Fin 4→ℝ:=fun i=>-(if i=0 then -1 else 1)/L^2
def spherePlanes(L:ℝ):Fin 10→ℝ:=fun _=>1/L^2
def K4(m r:ℝ):ℝ:=4*∑ i:Fin 6,(schPlanes m r i)^2
def K10(L z m r:ℝ):ℝ:=4*((∑ i:Fin 6,(extPlanes L z m r i)^2)+(∑ i:Fin 4,(radPlanes L i)^2)+(∑ i:Fin 10,(spherePlanes L i)^2))
theorem actual_K4 {r:ℝ}(hr:0<r)(m:ℝ):K4 m r=48*m^2/r^6:=by
  unfold K4;rw [actual_schPlanes hr];simp [Fin.sum_univ_succ] <;>field_simp [hr.ne'] <;>ring
theorem actual_K10 {L r:ℝ}(hL:0<L)(hr:0<r)(z m:ℝ):K10 L z m r=80/L^4+(z/L)^4*(48*m^2/r^6):=by
  unfold K10 extPlanes radPlanes spherePlanes
  rw [actual_schPlanes hr]
  simp [planeSign,Fin.sum_univ_succ] <;>field_simp [hL.ne',hr.ne'] <;>ring
theorem actual_cross_vanish {r:ℝ}(hr:0<r)(m:ℝ):(∑ i:Fin 6,schPlanes m r i*planeSign i)=0:=by rw [actual_schPlanes hr];simp [planeSign,Fin.sum_univ_succ] <;>ring
theorem actual_throat_singularity {L m r:ℝ}(hL:0<L)(hm : 0 < m)(hr : 2*m < r):
    Tendsto (fun z:ℝ=>K10 L z m r) atTop atTop:=by
  have rp:0<r:=by linarith
  simp_rw [actual_K10 hL rp]
  have P:0<48*m^2/(L^4*r^6):=by positivity
  have Z:Tendsto (fun z:ℝ=>z^4*(48*m^2/(L^4*r^6))) atTop atTop:=
    (tendsto_pow_atTop (by norm_num:(4:ℕ)≠0)).atTop_mul_const P
  apply (tendsto_atTop_add_const_left _ (80/L^4) Z).congr'
  exact Eventually.of_forall (fun z=>by field_simp [hL.ne',rp.ne'] <;>ring)
#print axioms actual_seed_jets
#print axioms actual_K10
#print axioms actual_throat_singularity
end AdS5CFT4.Moduli.D3WorldvolumeSchwarzschild
