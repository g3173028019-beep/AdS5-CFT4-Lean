import AdS5CFT4.Gauge.STUShockKruskal
/-! Physical pullback and horizon screening. The distributional classical
Einstein null-junction law is the sole shock-wave physical input; no
exact thermal OTO correlation function or Regge correction is asserted.
Independent regular electric/scalar matter is invariant on U=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUShock
open Real AdS5CFT4.Moduli.STU
open scoped BigOperators
variable {Q:Charge}{L h:ℝ}(d:Domain Q L h)
def Uc(k t:ℝ):ℝ:= -exp (-k*t)
def Vc(k t:ℝ):ℝ:=exp (k*t)
theorem U_jet(k t:ℝ):HasDerivAt (Uc k) (-k*Uc k t) t:=by
  unfold Uc;apply (((hasDerivAt_id' t).const_mul (-k)).exp.neg).congr_deriv;ring
theorem V_jet(k t:ℝ):HasDerivAt (Vc k) (k*Vc k t) t:=by
  unfold Vc;apply (((hasDerivAt_id' t).const_mul k).exp).congr_deriv;ring
include d
theorem true_UV {r:ℝ}(hr:h<r)(t:ℝ):
    Uc (kappa Q L h) (t-tortoise Q L h r)*Vc (kappa Q L h) (t+tortoise Q L h r)=Z Q L h r:=by
  rw [(true_chart d hr).1]
  unfold Uc Vc
  rw [neg_mul,←exp_add]
  congr 2;ring
theorem physical_lapse_pos {r:ℝ}(hr:h<r):0<fEF Q (horizonM Q h) L r:=by
  have H:=AdS5CFT4.Gauge.STUTensor.actual_full_exterior d.lp d.hp hr d.qp
    ((AdS5CFT4.Gauge.STUTensor.physical_nonextremality_iff d.lp d.hp d.qp).mp d.tp)
  unfold fEF;exact div_pos H (by positivity [root_pos Q r,d.lp])
theorem original_metric_pullback {v dr dt:ℝ}{r t:ℝ→ℝ}(hr:h<r v)
    (R:HasDerivAt r dr v)(T:HasDerivAt t dt v):
    2*coef Q L h (r v)*
      deriv (fun x=>Uc (kappa Q L h) (t x-tortoise Q L h (r x))) v*
      deriv (fun x=>Vc (kappa Q L h) (t x+tortoise Q L h (r x))) v=
    -fEF Q (horizonM Q h) L (r v)*dt^2+
      cEF Q (r v)^2/fEF Q (horizonM Q h) L (r v)*dr^2:=by
  let k:=kappa Q L h
  let f:=fEF Q (horizonM Q h) L (r v)
  let a:=cEF Q (r v)
  let u:=Uc k (t v-tortoise Q L h (r v))
  let w:=Vc k (t v+tortoise Q L h (r v))
  have J:HasDerivAt (fun x=>tortoise Q L h (r x)) (a/f*dr) v:=(true_tortoise_jet d.lp d.hp d.qp d.tp hr).comp v R
  have du:HasDerivAt (fun x=>Uc k (t x-tortoise Q L h (r x))) ((-k*u)*(dt-a/f*dr)) v:=
    (U_jet k _).comp v (T.fun_sub J)
  have dw:HasDerivAt (fun x=>Vc k (t x+tortoise Q L h (r x))) ((k*w)*(dt+a/f*dr)) v:=
    (V_jet k _).comp v (T.fun_add J)
  rw [du.deriv,dw.deriv]
  calc
    _= -(2*k^2*(u*w)*coef Q L h (r v))*(dt-a/f*dr)*(dt+a/f*dr):=by ring
    _=_:=by
      have E:=true_UV d hr (t v)
      change u*w=Z Q L h (r v) at E
      rw [E]
      change -(2*(kappa Q L h)^2*Z Q L h (r v)*coef Q L h (r v))*_ * _ = _
      rw [(true_chart d hr).2]
      have F:f≠0:=(physical_lapse_pos d hr).ne'
      change -f*(dt-a/f*dr)*(dt+a/f*dr)=-f*dt^2+a^2/f*dr^2
      field_simp [F] <;>ring
omit d
theorem c_pos(Q:Charge){h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):0<c Q h:=by
  unfold c w
  positivity [Bpos hp qp 0,Bpos hp qp 1,Bpos hp qp 2]
include d
theorem screen_pos:0<screenSq d:=by
  rw [physical_screen d]
  have C:0<cEF Q h:=by unfold cEF;positivity [root_pos Q h,d.hp]
  positivity [root_pos Q h,d.lp,d.hp,c_pos Q d.hp d.qp,kappa_pos d.lp d.hp d.qp d.tp]
def lyapunov:ℝ:=kappa Q L h
def butterfly:ℝ:=kappa Q L h/sqrt (screenSq d)
theorem true_butterfly:
    butterfly d ^ 2=1-1/(h^2*c Q h):=by
  have C:=c_pos Q d.hp d.qp
  have K:=kappa_pos d.lp d.hp d.qp d.tp
  have S:=screen_pos d
  unfold butterfly
  rw [div_pow,sq_sqrt S.le,physical_screen d]
  have R:=root_six d.hp d.qp
  have H:kappa Q L h=(P Q h*c Q h-horizonM Q h)/(L^2*rootP Q h^3):=by
    unfold kappa Temp
    rw [←root_three d.hp d.qp]
    field_simp [pi_ne_zero,d.lp.ne',(root_pos Q h).ne'] <;>ring
  have EQ:kappa Q L h ^ 2/(rootP Q h^2*h*c Q h*kappa Q L h/(L^2*cEF Q h))=
      kappa Q L h*L^2*cEF Q h/(rootP Q h^2*h*c Q h):=by
    unfold cEF;field_simp [d.lp.ne',d.hp.ne',C.ne',K.ne',(root_pos Q h).ne'] <;>ring
  rw [EQ,H,cEF,horizonM,←R]
  field_simp [d.lp.ne',d.hp.ne',C.ne',(root_pos Q h).ne'] <;>ring
theorem charge_sum_bound:0<h^2*c Q h ∧ h^2*c Q h≤3:=by
  have A(i:Fin 3):h^2*(B Q h i)⁻¹≤1:=by
    rw [←div_eq_mul_inv]
    exact (div_le_one (Bpos d.hp d.qp i)).mpr (by unfold B; linarith [d.qp i])
  constructor
  · positivity [d.hp,c_pos Q d.hp d.qp]
  · unfold c w
    linarith only [A 0,A 1,A 2]
theorem butterfly_bound:0<butterfly d^2 ∧ butterfly d^2≤2/3:=by
  constructor
  · unfold butterfly;positivity [kappa_pos d.lp d.hp d.qp d.tp,screen_pos d]
  · rw [true_butterfly d]
    have A:=charge_sum_bound d
    have B:(1:ℝ)/3≤1/(h^2*c Q h):=one_div_le_one_div_of_le A.1 A.2
    linarith
theorem charge_monotone {Q₂:Charge}(d₂:Domain Q₂ L h)(le:∀i,Q i≤Q₂ i):
    butterfly d₂^2≤butterfly d^2:=by
  rw [true_butterfly d₂,true_butterfly d]
  have A(i:Fin 3):(B Q₂ h i)⁻¹≤(B Q h i)⁻¹:=inv_le_inv₀ (Bpos d₂.hp d₂.qp i) (Bpos d.hp d.qp i) |>.mpr
    (by unfold B;linarith only [le i])
  have C:c Q₂ h≤c Q h:=by unfold c w;linarith only [A 0,A 1,A 2]
  have J:h^2*c Q₂ h≤h^2*c Q h:=mul_le_mul_of_nonneg_left C (sq_nonneg h)
  have I:=one_div_le_one_div_of_le (charge_sum_bound d₂).1 J
  linarith
theorem neutral_exact (d₀:Domain (fun _=>0) L h):
    butterfly d₀^2=2/3:=by
  rw [true_butterfly d₀]
  unfold c w B
  field_simp [d₀.hp.ne'] <;>ring
#print axioms original_metric_pullback
#print axioms true_butterfly
#print axioms butterfly_bound
#print axioms charge_monotone
end AdS5CFT4.Gauge.STUShock
