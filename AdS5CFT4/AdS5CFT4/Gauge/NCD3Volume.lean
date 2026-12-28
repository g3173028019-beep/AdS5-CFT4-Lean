import AdS5CFT4.Gauge.NCD3Open
/-! Literal ten-dimensional string-frame and normalized Einstein-frame
metric at an arbitrary round S5 orthonormal frame point. The physical
Einstein metric is gs_IR^(-1/2) times this normalized metric; that
constant same factor occurs in the commutative comparison. Sphere
geometry and RR fields of the MR solution remain physical inputs. -/
noncomputable section
namespace AdS5CFT4.Gauge.NCD3
open Real Matrix
open scoped BigOperators
def black(h u:ℝ):ℝ:=1-h^4/u^4
def stringDiag(K β H u:ℝ):Fin 10→ℝ:=
  ![-K*u^2*black H u,K*u^2,K*u^2*hfun β u,K*u^2*hfun β u,
    K/(u^2*black H u),K,K,K,K,K]
def stringMetric(K β H u:ℝ):Matrix (Fin 10) (Fin 10) ℝ:=diagonal (stringDiag K β H u)
def inverseDiag(K β H u:ℝ):Fin 10→ℝ:=
  ![-(1/(K*u^2*black H u)),1/(K*u^2),1/(K*u^2*hfun β u),1/(K*u^2*hfun β u),
    u^2*black H u/K,1/K,1/K,1/K,1/K,1/K]
def einsteinWarp(β u:ℝ):ℝ:=sqrt (sqrt (1+β^2*u^4))
def einsteinDiag(K β H u:ℝ):Fin 10→ℝ:=fun i=>einsteinWarp β u*stringDiag K β H u i
theorem warp_pos(β u:ℝ):0<einsteinWarp β u:=by unfold einsteinWarp;positivity
theorem warp_pow4(β u:ℝ):einsteinWarp β u^4=1+β^2*u^4:=by
  unfold einsteinWarp
  calc
    _=(sqrt (sqrt (1+β^2*u^4))^2)^2:=by ring
    _=_:=by rw [sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity :0≤1+β^2*u^4)]
theorem actual_frame_relation {gs:ℝ}(gp:0<gs)(β u:ℝ):
    einsteinWarp β u^2*closedgs gs β u=gs:=by
  unfold einsteinWarp closedgs hfun
  have P:0<1+β^2*u^4:=by positivity
  rw [sq_sqrt (sqrt_nonneg _),sqrt_div (by norm_num),sqrt_one]
  field_simp [(sqrt_pos.mpr P).ne']
theorem black_pos {H u:ℝ}(hp:0≤H)(up:H<u):0<black H u:=by
  have U:0<u:=hp.trans_lt up
  unfold black
  exact sub_pos.mpr ((div_lt_one (by positivity :0<u^4)).mpr (pow_lt_pow_left₀ up hp (by decide)))
theorem actual_inverse {K H u:ℝ}(kp:0<K)(hp:0≤H)(up:H<u)(β:ℝ):
    stringMetric K β H u*diagonal (inverseDiag K β H u)=1:=by
  have U:=hp.trans_lt up
  have F:=black_pos hp up
  have B:=hpos β u
  rw [stringMetric,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases E:i=j
  · subst j
    fin_cases i <;>norm_num [stringDiag,inverseDiag,Matrix.one_apply,kp.ne',U.ne',F.ne',B.ne'] <;>
      field_simp [kp.ne',U.ne',F.ne',B.ne']
  · simp [Matrix.diagonal_apply_ne _ E,Matrix.one_apply,E]
theorem string_det {K H u:ℝ}(kp:0<K)(hp:0≤H)(up:H<u)(β:ℝ):
    (stringMetric K β H u).det= -K^10*u^6*hfun β u^2:=by
  have U:=hp.trans_lt up
  have F:=black_pos hp up
  rw [stringMetric,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ,stringDiag]
  field_simp [U.ne',F.ne'] <;>ring
def stringVolume(K β H u:ℝ):ℝ:=sqrt (-(stringMetric K β H u).det)
theorem physical_volume {K H u:ℝ}(kp:0<K)(hp:0≤H)(up:H<u)(β:ℝ):
    stringVolume K β H u=K^5*u^3*hfun β u:=by
  have U:=hp.trans_lt up
  unfold stringVolume
  rw [string_det kp hp up]
  apply (sqrt_eq_iff_eq_sq (by simp only [neg_mul,neg_neg]; positivity [hpos β u]) (by positivity [hpos β u])).mpr
  ring
def horizonSlice(K β H:ℝ):Fin 8→ℝ:=
  ![einsteinWarp β H*K*H^2,einsteinWarp β H*K*H^2*hfun β H,
    einsteinWarp β H*K*H^2*hfun β H,einsteinWarp β H*K,einsteinWarp β H*K,
    einsteinWarp β H*K,einsteinWarp β H*K,einsteinWarp β H*K]
def horizonArea(K β H:ℝ):ℝ:=sqrt ((diagonal (horizonSlice K β H)).det)
theorem actual_horizon_det {K H:ℝ}(kp:0<K)(hp:0<H)(β:ℝ):
    (diagonal (horizonSlice K β H)).det=K^8*H^6:=by
  rw [Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ,horizonSlice]
  calc
    _=K^8*H^6*(einsteinWarp β H^4*hfun β H)^2:=by ring
    _=_:=by rw [warp_pow4, mul_comm (1+β^2*H^4) (hfun β H),h_identity];ring
theorem actual_horizon_area {K H:ℝ}(kp:0<K)(hp:0<H)(β:ℝ):
    horizonArea K β H=K^4*H^3:=by
  unfold horizonArea
  rw [actual_horizon_det kp hp]
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  ring
theorem true_entropy_ratio {K H G:ℝ}(kp:0<K)(hp:0<H)(gp:0<G)(β:ℝ):
    (π^3*horizonArea K β H/(4*G))/(π^3*horizonArea K 0 H/(4*G))=1:=by
  rw [actual_horizon_area kp hp,actual_horizon_area kp hp]
  exact div_self (by positivity)
#print axioms physical_volume
#print axioms actual_inverse
#print axioms actual_frame_relation
#print axioms actual_horizon_area
#print axioms true_entropy_ratio
end AdS5CFT4.Gauge.NCD3
