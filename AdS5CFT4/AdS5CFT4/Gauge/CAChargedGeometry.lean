import AdS5CFT4.Moduli.D3ChargedSolution
import AdS5CFT4.Gauge.CAPlanarNull

/-! Charged two-horizon planar RN-AdS5, canonical action convention
R+12/L²−F²/4. Genuine original charged Einstein equations and
Maxwell flux are reused. The two distinct positive roots are the
independent geometric parameters; their negative third root in
r² guarantees the interior static sign and simple horizon slopes.
No charged complexity result is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.CACharged
open Real Matrix
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix AdS5CFT4.Moduli.Charge
open scoped BigOperators

def mass (L u v:ℝ):ℝ:=(u^4+v^4+u^2*v^2)/L^2
def chargeSq (L u v:ℝ):ℝ:=3*u^2*v^2*(u^2+v^2)/L^2

theorem factorization {L u v a r:ℝ}(hL:0<L)(hr:0<r)
    (ha:a^2=chargeSq L u v):
    blackF L (mass L u v) a r=
      (r^2-u^2)*(r^2-v^2)*(r^2+u^2+v^2)/(L^2*r^4):=by
  unfold blackF mass
  rw [ha]
  unfold chargeSq
  field_simp [hL.ne',hr.ne']
  ring

theorem two_roots {L u v a:ℝ}(hL:0<L)(hu:0<u)(huv:u<v)(ha:a^2=chargeSq L u v):
    blackF L (mass L u v) a u=0∧blackF L (mass L u v) a v=0:=by
  rw [factorization hL hu ha,factorization hL (hu.trans huv) ha]
  simp

theorem interior_negative {L u v a r:ℝ}(hL:0<L)(hu:0<u)(hur:u<r)(hrv:r<v)
    (ha:a^2=chargeSq L u v):
    blackF L (mass L u v) a r<0:=by
  rw [factorization hL (hu.trans hur) ha]
  have hr:0<r:=hu.trans hur
  have hv:0<v:=hr.trans hrv
  have H:0<r^2-u^2:=sub_pos.2 (sq_lt_sq' (by linarith) hur)
  have J:r^2-v^2<0:=sub_neg.2 (sq_lt_sq' (by linarith) hrv)
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg H J) (by positivity)) (by positivity)

theorem horizon_slopes {L u v a:ℝ}(hL:0<L)(hu:0<u)(huv:u<v)(ha:a^2=chargeSq L u v):
    jetF L (mass L u v) a u=2*(u^2-v^2)*(2*u^2+v^2)/(L^2*u^3) ∧
    jetF L (mass L u v) a v=2*(v^2-u^2)*(u^2+2*v^2)/(L^2*v^3):=by
  unfold jetF mass
  rw [ha]
  unfold chargeSq
  constructor <;>field_simp [hL.ne',hu.ne',(hu.trans huv).ne'] <;>ring

theorem simple_slopes {L u v a:ℝ}(hL:0<L)(hu:0<u)(huv:u<v)(ha:a^2=chargeSq L u v):
    jetF L (mass L u v) a u<0∧0<jetF L (mass L u v) a v:=by
  obtain ⟨H,J⟩:=horizon_slopes hL hu huv ha
  have Q:u^2<v^2:=sq_lt_sq' (by linarith) huv
  have hv:0<v:=hu.trans huv
  rw [H,J]
  constructor
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.2 Q))
      (by positivity)) (by positivity)
  · exact div_pos (by positivity [sub_pos.2 Q]) (by positivity)

def scalarR (L m a H r:ℝ):ℝ:=sum5 (fun i=>sum5 (fun j=>
  inverse L r (blackF L m a r) i j*ricci L (blackF L m a) r i j))

def scalarF (L m a H r:ℝ):ℝ:=invariant L r (blackF L m a r) (exF (phi H a) r)

theorem original_scalars {L r:ℝ}(hL:0<L)(hr:0<r)(m a H:ℝ):
    scalarR L m a H r= -20/L^2-2*a^2/(3*r^6) ∧
    scalarF L m a H r= -8*a^2/r^6:=by
  constructor
  · unfold scalarR
    simp_rw [charged_Einstein hL hr H m a,show exF (phi H a) r=electric (fluxE a r) from
      funext₂ (exterior_electric (electric_gauge H a hr)),source_components]
    norm_num [sum5,inverse,metric,sourceCoeff,Fin.sum_univ_three,fluxE]
    field_simp [hL.ne',hr.ne']
    ring
  · rw [scalarF,show exF (phi H a) r=electric (fluxE a r) from
      funext₂ (exterior_electric (electric_gauge H a hr)),electric_invariant]
    unfold fluxE
    field_simp [hr.ne']
    ring

def bulkDensity (L G m a H r:ℝ):ℝ:=
  fiveVol L r (blackF L m a r)*(scalarR L m a H r+12/L^2-scalarF L m a H r/4)/(16*π*G)

theorem actual_bulk_density {L G r:ℝ}(hL:0<L)(hG:0<G)(hr:0<r)(m a H:ℝ):
    bulkDensity L G m a H r=(-8*r^3/L^2+4*a^2/(3*r^3))/(16*π*G*L^3):=by
  obtain ⟨R,F⟩:=original_scalars hL hr m a H
  rw [bulkDensity,fiveVol_eq hL hr,R,F]
  field_simp [hL.ne',hG.ne',hr.ne',Real.pi_ne_zero]
  ring

#print axioms factorization
#print axioms simple_slopes
#print axioms original_scalars
#print axioms actual_bulk_density
end AdS5CFT4.Gauge.CACharged
