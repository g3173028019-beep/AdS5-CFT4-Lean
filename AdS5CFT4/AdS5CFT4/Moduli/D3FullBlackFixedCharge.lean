import AdS5CFT4.Moduli.D3FullBlackArea
/-! Fixed RR charge L, varying genuine nonextremality κ=h⁴/C.
The physical temperature/area powers simplify exactly on this
original classical solution. This is not the near-horizon
AdS ensemble, and no GL threshold is inferred from heat capacity. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter
open scoped Topology
def fixedC(L k:ℝ):ℝ:=L^4/sqrt (1+k)
def fixedh(L k:ℝ):ℝ:=sqrt (sqrt (k*fixedC L k))
def fixedT(L k:ℝ):ℝ:=hawkingT (fixedC L k) (fixedh L k)
def fixedArea(L k:ℝ):ℝ:=areaDensity (fixedC L k) (fixedh L k)
def T4(L k:ℝ):ℝ:=k/(π^4*L^4*((1+k)*sqrt (1+k)))
def A8(L k:ℝ):ℝ:=L^40*k^6/(1+k)
theorem fixedC_pos {L k:ℝ}(lp:0<L)(kp:0<k):0<fixedC L k:=by unfold fixedC;positivity
theorem fixedh_pos {L k:ℝ}(lp:0<L)(kp:0<k):0<fixedh L k:=by unfold fixedh;positivity [fixedC_pos lp kp]
theorem fixedh_pow {L k:ℝ}(lp:0<L)(kp:0<k):(fixedh L k)^4=k*fixedC L k:=by
  unfold fixedh
  rw [show (sqrt (sqrt (k*fixedC L k)))^4=((sqrt (sqrt (k*fixedC L k)))^2)^2 by ring,
    sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity [fixedC_pos lp kp])]
theorem fixedC_square {L k:ℝ}(lp:0<L)(kp:0<k):(fixedC L k)^2=L^8/(1+k):=by
  unfold fixedC
  rw [div_pow,sq_sqrt (by positivity)]
  ring
theorem fixed_charge {L k:ℝ}(lp:0<L)(kp:0<k):
    L^8=fixedC L k*(fixedC L k+(fixedh L k)^4):=by
  rw [fixedh_pow lp kp,show fixedC L k*(fixedC L k+k*fixedC L k)=(fixedC L k)^2*(1+k) by ring,
    fixedC_square lp kp,div_mul_cancel₀ _ (show 1+k≠0 by positivity)]
theorem fixed_T4_formula {L k:ℝ}(lp:0<L)(kp:0<k):(fixedT L k)^4=T4 L k:=by
  unfold fixedT T4
  rw [temperature_four (fixedC_pos lp kp) (fixedh_pos lp kp),fixedh_pow lp kp,
    show k*fixedC L k+fixedC L k=(1+k)*fixedC L k by ring,mul_pow,fixedC_square lp kp]
  unfold fixedC
  have s:sqrt (1+k)≠0:=by positivity
  have e:=sq_sqrt (show 0≤1+k by positivity)
  field_simp [lp.ne',pi_pos.ne',show 1+k≠0 by positivity,s] <;>ring
theorem fixed_A8_formula {L k:ℝ}(lp:0<L)(kp:0<k):(fixedArea L k)^8=A8 L k:=by
  unfold fixedArea A8
  rw [area_eight (fixedC_pos lp kp) (fixedh_pos lp kp),fixedh_pow lp kp]
  calc _=k^6*((fixedC L k)^2)^5*(1+k)^4:=by ring
    _=_:=by rw [fixedC_square lp kp];field_simp [show 1+k≠0 by positivity] <;>ring
def slopeT4(L k:ℝ):ℝ:=(2-k)/(2*π^4*L^4*(1+k)^2*sqrt (1+k))
def slopeA8(L k:ℝ):ℝ:=L^40*k^5*(6+5*k)/(1+k)^2
theorem T4_jet {L k:ℝ}(lp:0<L)(kp:0<k):HasDerivAt (T4 L) (slopeT4 L k) k:=by
  have a:0<1+k:=by linarith
  have q:0<sqrt (1+k):=sqrt_pos.mpr a
  have h:HasDerivAt (fun x:ℝ=>1+x) 1 k:=(hasDerivAt_id k).const_add 1
  have j:=((h.fun_mul (h.sqrt a.ne')).const_mul (π^4*L^4))
  unfold T4 slopeT4
  apply ((hasDerivAt_id k).div j (show π^4*L^4*((1+k)*sqrt (1+k))≠0 by positivity)).congr_deriv
  simp only [id_eq]
  have e:=sq_sqrt a.le
  have D:1*sqrt (1+k)+(1+k)*(1/(2*sqrt (1+k)))=(3/2)*sqrt (1+k):=by
    field_simp [q.ne']
    linarith
  rw [D]
  field_simp [pi_pos.ne',lp.ne',a.ne',q.ne'] <;>ring
theorem A8_jet {L k:ℝ}(kp:0<k):HasDerivAt (A8 L) (slopeA8 L k) k:=by
  unfold A8 slopeA8
  apply ((((hasDerivAt_pow 6 k).const_mul (L^40)).div
    ((hasDerivAt_id k).const_add 1) (show 1+k≠0 by positivity))).congr_deriv
  simp only [id_eq]
  field_simp [show 1+k≠0 by positivity] <;>ring
theorem actual_Tpow_jet {L k:ℝ}(lp:0<L)(kp:0<k):
    HasDerivAt (fun x=>(fixedT L x)^4) (slopeT4 L k) k:=
  (T4_jet lp kp).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds kp] with x xp;exact fixed_T4_formula lp xp)
theorem actual_Apow_jet {L k:ℝ}(lp:0<L)(kp:0<k):
    HasDerivAt (fun x=>(fixedArea L x)^8) (slopeA8 L k) k:=
  (A8_jet kp).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds kp] with x xp;exact fixed_A8_formula lp xp)
theorem actual_Tpow_slope_sign {L k:ℝ}(lp:0<L)(kp:0<k):
    (0<deriv (fun x=>(fixedT L x)^4) k↔k<2)∧
    (deriv (fun x=>(fixedT L x)^4) k=0↔k=2)∧
    (deriv (fun x=>(fixedT L x)^4) k<0↔2<k):=by
  rw [(actual_Tpow_jet lp kp).deriv]
  unfold slopeT4
  have den:0<2*π^4*L^4*(1+k)^2*sqrt (1+k):=by positivity
  rw [div_pos_iff_of_pos_right den,div_eq_zero_iff,div_lt_iff₀ den]
  simp only [den.ne',or_false,zero_mul]
  constructor
  · constructor <;>intro j<;>linarith
  · constructor
    · constructor <;>intro j<;>linarith
    · constructor <;>intro j<;>linarith
theorem actual_Apow_slope_pos {L k:ℝ}(lp:0<L)(kp:0<k):
    0<deriv (fun x=>(fixedArea L x)^8) k:=by
  rw [(actual_Apow_jet lp kp).deriv]
  unfold slopeA8
  positivity
#print axioms fixed_charge
#print axioms actual_Tpow_slope_sign
#print axioms actual_Apow_slope_pos
end AdS5CFT4.Moduli.FullBlackD3
