import AdS5CFT4.Perturbative.BESAllPhase
import Mathlib.Analysis.Normed.Group.FunctionSeries
/-! # Uniform real-momentum control of the actual finite-coupling BES phase.
The pair p,-p is a cyclic two-magnon state. We use the full independently
constructed charge series, not a truncated weak-coupling expansion.
The control is uniform for coupling in any fixed compact interval and
sufficiently small momentum; no mirror or wrapping contribution enters. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set MagnonRep
set_option backward.isDefEq.respectTransparency false
theorem energy_ge_one(g p:ℝ):1≤energy g p:=by
  unfold energy
  have E:Real.sqrt (1:ℝ)≤Real.sqrt (1+16*g^2*Real.sin (p/2)^2):=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg g) (sq_nonneg (Real.sin (p/2)))])
  simpa using E
theorem actual_amplitude_small(g p:ℝ):|amplitude g p|≤|g| * |p|:=by
  have D:0<1+energy g p:=by linarith [energy_ge_one g p]
  unfold amplitude ρ
  rw [abs_mul,abs_div,abs_of_pos D,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (div_le_iff₀ D).2
  calc
    _≤4*|p/2|:=mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _=2*|p|:=by rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)];ring
    _≤|p| * (1+energy g p):=by rw [mul_comm 2];exact mul_le_mul_of_nonneg_left (by linarith [energy_ge_one g p]) (abs_nonneg _)
theorem radius_pair_small(g p:ℝ):chargeRadius g p (-p)≤|g| * |p|:=by
  unfold chargeRadius
  apply max_le (actual_amplitude_small g p)
  simpa only [abs_neg] using actual_amplitude_small g (-p)
theorem amp_cont(g:ℝ):Continuous (amplitude g):=by
  have C:Continuous (energy g):=by unfold energy;fun_prop
  unfold amplitude ρ
  exact continuous_const.mul
    ((show Continuous (fun p:ℝ=>4*Real.sin (p/2)) by fun_prop).div
      (continuous_const.add C) (fun p=>by change 1+energy g p≠0;linarith [energy_ge_one g p]))
theorem pairTerm_cont(g:ℝ)(k:ℕ×ℕ):Continuous (fun p=>allTerm g p (-p) k):=by
  have C (n:ℕ):Continuous (fun p=>chargeReal g p n):=by
    unfold chargeReal
    have :=amp_cont g
    fun_prop
  have N (n:ℕ):Continuous (fun p=>chargeReal g (-p) n):=(C n).comp continuous_neg
  unfold allTerm chargeWedge
  split
  · exact continuous_const.mul (((C _).mul (N _)).sub ((N _).mul (C _)))
  · exact continuous_const
theorem pairPhase_contOn(g G:ℝ)(H:|g|≤G):
    ContinuousOn (fun p=>theta g p (-p)) (Icc (-(1/(2*(G+1)))) (1/(2*(G+1)))):=by
  have G0:0≤G:=(abs_nonneg _).trans H
  have S:=summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)
  have P:Summable (fun n:ℕ=>(1/2:ℝ)^(n+1)):=by simpa only [pow_succ] using S.mul_right (1/2)
  have A:=P.mul_of_nonneg P (fun _=>by positivity) (fun _=>by positivity)
  unfold theta
  apply continuousOn_tsum (fun k=>(pairTerm_cont g k).continuousOn)
    (A.mul_left (64*g^2*zeta 2))
  intro k p hp
  rw [Real.norm_eq_abs]
  have B:|p|≤1/(2*(G+1)):=abs_le.mpr hp
  have D:0<2*(G+1):=by positivity
  have R:chargeRadius g p (-p)≤1/2:=by
    apply (radius_pair_small g p).trans
    apply (mul_le_mul H B (abs_nonneg _) G0).trans
    rw [mul_one_div,div_le_iff₀ D];linarith
  have R0:=chargeRadius_nonneg g p (-p)
  calc
    _≤64*g^2*zeta 2*(chargeRadius g p (-p))^(k.1+1)*(chargeRadius g p (-p))^(k.2+1):=allTerm_bound _ _ _ _
    _≤64*g^2*zeta 2*((1/2:ℝ)^(k.1+1)*(1/2:ℝ)^(k.2+1)):=by
      have Z:0≤64*g^2*zeta 2:=by positivity [(zetaPos (s:=2) (by decide)).le]
      rw [mul_assoc]
      gcongr
theorem phase_bound_radius(g p:ℝ)(R:chargeRadius g p (-p)≤1/2):
    |theta g p (-p)|≤256*g^2*zeta 2*(chargeRadius g p (-p))^2:=by
  let r:=chargeRadius g p (-p)
  have R0:0≤r:=chargeRadius_nonneg _ _ _
  have S:=summable_geometric_of_lt_one R0 (show r<1 by linarith)
  have P:Summable (fun n:ℕ=>r^(n+1)):=by simpa only [pow_succ] using S.mul_right r
  have A:=P.mul_of_nonneg P (fun _=>by positivity) (fun _=>by positivity)
  let C:=64*g^2*zeta 2
  have C0:0≤C:=by positivity [(zetaPos (s:=2) (by decide)).le]
  have E:(∑'n:ℕ,r^(n+1))=r/(1-r):=by
    simp only [pow_succ,tsum_mul_right,tsum_geometric_of_lt_one R0 (show r<1 by linarith),div_eq_mul_inv]
    ring
  have F:(∑'k:ℕ×ℕ,C*(r^(k.1+1)*r^(k.2+1)))=C*(r/(1-r))^2:=by
    rw [tsum_mul_left,←P.tsum_mul_tsum P A,E,sq]
  have D:(∑'k:ℕ×ℕ,|allTerm g p (-p) k|)≤C*(r/(1-r))^2:=by
    rw [←F]
    apply (allPhase_abs_summable _ _ _).tsum_le_tsum _ (A.mul_left C)
    intro k
    exact (allTerm_bound _ _ _ _).trans_eq (by unfold C r;ring)
  have V:|theta g p (-p)|≤C*(r/(1-r))^2:=by
    unfold theta
    have Q : |∑'k,allTerm g p (-p) k| ≤ ∑'k,|allTerm g p (-p) k| := by
      have J : Summable (fun k=>‖allTerm g p (-p) k‖) := by
        simpa only [Real.norm_eq_abs] using allPhase_abs_summable g p (-p)
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm J
    exact Q.trans D
  have W:r/(1-r)≤2*r:=by
    rw [div_le_iff₀ (show 0<1-r by linarith)]
    nlinarith [mul_nonneg R0 (show 0≤1-2*r by linarith)]
  have U:0≤r/(1-r):=div_nonneg R0 (by linarith)
  calc
    _≤C*(r/(1-r))^2:=V
    _≤C*(2*r)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ U W _) C0
    _=_:=by unfold C r;ring
theorem uniform_small_pair(g G p:ℝ)(H:|g|≤G)(P:|p|≤1/(2*(G+1))):
    |theta g p (-p)|≤256*G^4*zeta 2*p^2:=by
  have G0:0≤G:=(abs_nonneg _).trans H
  have R:chargeRadius g p (-p)≤G*|p|:=(radius_pair_small _ _).trans
    (mul_le_mul_of_nonneg_right H (abs_nonneg _))
  have A:chargeRadius g p (-p)≤1/2:=by
    apply R.trans
    apply (mul_le_mul_of_nonneg_left P G0).trans
    rw [mul_one_div,div_le_iff₀ (by positivity:0<2*(G+1))]
    linarith
  have Z:0≤zeta 2:=(zetaPos (by decide)).le
  have E:g^2≤G^2:=by rw [←sq_abs g];exact pow_le_pow_left₀ (abs_nonneg _) H _
  have F:0≤chargeRadius g p (-p):=chargeRadius_nonneg _ _ _
  calc
    _≤256*g^2*zeta 2*(chargeRadius g p (-p))^2:=phase_bound_radius g p A
    _≤256*G^2*zeta 2*(G*|p|)^2:=by gcongr
    _=_:=by rw [mul_pow,sq_abs];ring
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.pairPhase_contOn
#print axioms AdS5CFT4.Perturbative.BES.uniform_small_pair
