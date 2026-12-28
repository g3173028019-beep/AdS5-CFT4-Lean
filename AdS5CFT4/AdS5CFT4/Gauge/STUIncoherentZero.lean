import AdS5CFT4.Gauge.STUIncoherentCoefficients
/-! Exact regular static limiting mode of all three coupled currents
for arbitrary independent unit-source vector a. The whole momentum
drag is retained. Derive actual radial derivatives and original
Maxwell equations, not only an equilibrium projection. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real AdS5CFT4.Moduli.STU
open scoped BigOperators
def overlap(Q:Charge)(a:Vec):ℝ:=∑i:Fin 3,sqrt (Q i)*a i
def modeA(Q:Charge)(a:Vec)(r:ℝ)(i:Fin 3):ℝ:=
    a i-sqrt (Q i)*overlap Q a/(2*B Q r i)
def modeV(Q:Charge)(M:ℝ)(a:Vec)(r:ℝ):ℝ:=sqrt M*overlap Q a*r^2/(2*P Q r)
def modeP(Q:Charge)(M:ℝ)(a:Vec)(r:ℝ)(i:Fin 3):ℝ:=
    sqrt (Q i)*overlap Q a*D Q M r/P Q r
theorem actual_A_jet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(a:Vec)(i:Fin 3):
    HasDerivAt (fun z=>modeA Q a z i) (sqrt (Q i)*overlap Q a*r/B Q r i^2) r:=by
  unfold modeA
  have Bp:=Bpos rp qp i
  have D:=((B_jet Q r i).const_mul 2)
  apply ((hasDerivAt_const r (sqrt (Q i)*overlap Q a)).div D (by positivity) |>.const_sub (a i)).congr_deriv
  field_simp [Bp.ne']
  <;>ring
theorem sum_charge_weight {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    (∑i:Fin 3,Q i/B Q r i)=3-r^2*c Q r:=by
  have H(i:Fin 3):Q i/B Q r i=1-r^2*w Q r i:=by unfold w;field_simp [(Bpos rp qp i).ne'];unfold B;ring
  simp_rw [H]
  unfold c
  norm_num [Fin.sum_univ_succ]
  ring
theorem weighted_mode {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(a:Vec):
    (∑i:Fin 3,sqrt (Q i)*modeA Q a r i)=overlap Q a*(r^2*c Q r-1)/2:=by
  have H(i:Fin 3):sqrt (Q i)*modeA Q a r i=
      sqrt (Q i)*a i-overlap Q a/2*(Q i/B Q r i):=by
    unfold modeA
    field_simp [(Bpos rp qp i).ne']
    linear_combination (-overlap Q a)* (sq_sqrt (qp i))
  simp_rw [H]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,sum_charge_weight rp qp]
  unfold overlap
  ring
theorem actual_V_jet {Q:Charge}{M r:ℝ}(mp:0<M)(rp:0<r)(qp:∀i,0≤Q i)(a:Vec):
    HasDerivAt (modeV Q M a) (-(∑i:Fin 3,coefficient Q M r i*modeA Q a r i)) r:=by
  have Pp:=Ppos rp qp
  have T:=((hasDerivAt_pow 2 r).div (P_jet rp qp) Pp.ne').const_mul (sqrt M*overlap Q a/2)
  have D:HasDerivAt (modeV Q M a) (sqrt M*overlap Q a*r*(1-r^2*c Q r)/P Q r) r:=by
    unfold modeV
    convert T using 1
    · funext z;simp only [Pi.div_apply];ring
    · field_simp [Pp.ne'];ring
  apply D.congr_deriv
  have A(i:Fin 3):coefficient Q M r i*modeA Q a r i=2*r*sqrt M/P Q r*(sqrt (Q i)*modeA Q a r i):=by
    rw [(physical_coefficients mp rp qp i).2.1]
    ring
  simp_rw [A]
  rw [←Finset.mul_sum,weighted_mode rp qp]
  ring
theorem original_radial_momentum {Q:Charge}{M r:ℝ}(mp:0<M)(rp:0<r)(qp:∀i,0≤Q i)(a:Vec)(i:Fin 3):
    kinetic Q M r i*deriv (fun z=>modeA Q a z i) r=modeP Q M a r i:=by
  rw [(physical_coefficients mp rp qp i).2.2,(actual_A_jet rp qp a i).deriv]
  unfold modeP
  field_simp [rp.ne',(Bpos rp qp i).ne',(Ppos rp qp).ne']
  <;>ring
theorem actual_mode_equations {Q:Charge}{M r:ℝ}(mp:0<M)(rp:0<r)(qp:∀i,0≤Q i)(a:Vec)(i:Fin 3):
    HasDerivAt (fun z=>modeP Q M a z i)
      (density Q M r i*(∑j:Fin 3,coefficient Q M r j*modeA Q a r j)) r:=by
  have Pp:=Ppos rp qp
  have T:=((D_jet rp qp M).div (P_jet rp qp) Pp.ne').const_mul (sqrt (Q i)*overlap Q a)
  have Eq : (fun y=>sqrt (Q i)*overlap Q a*(D Q M / P Q) y) = (fun z=>modeP Q M a z i) := by funext z;unfold modeP;simp only [Pi.div_apply];ring
  rw [Eq] at T
  apply T.congr_deriv
  have H(j:Fin 3):coefficient Q M r j*modeA Q a r j=2*r*sqrt M/P Q r*(sqrt (Q j)*modeA Q a r j):=by
    rw [(physical_coefficients mp rp qp j).2.1]
    ring
  simp_rw [H]
  rw [←Finset.mul_sum,weighted_mode rp qp,(physical_coefficients mp rp qp i).1]
  unfold D DD
  field_simp [Pp.ne']
  rw [sq_sqrt mp.le]
  ring
theorem actual_constant_momentum {Q:Charge}{M r:ℝ}(mp:0<M)(rp:0<r)(qp:∀i,0≤Q i)(a:Vec)(i:Fin 3):
    modeP Q M a r i+density Q M r i*modeV Q M a r=sqrt (Q i)*overlap Q a:=by
  rw [(physical_coefficients mp rp qp i).1]
  unfold modeP modeV D
  field_simp [(Ppos rp qp).ne']
  rw [sq_sqrt mp.le]
  ring
#print axioms actual_V_jet
#print axioms actual_mode_equations
#print axioms actual_constant_momentum
end AdS5CFT4.Gauge.STUIncoherent
