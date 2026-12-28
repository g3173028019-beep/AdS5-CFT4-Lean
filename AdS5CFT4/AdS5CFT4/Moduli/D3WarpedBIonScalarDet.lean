import AdS5CFT4.Moduli.D3BIonTransverseDet
/-! Genuine pure-electric BPS BIon in a warped source D3
background. The induced spectator scalar rank-one metric
increment is √h ε² dY⊗dY and e=p. The local warp h is permitted
to change with the scalar, not fixed by the old flat result.
We reuse the verified determinant polynomial after an exact
matrix scaling, not the old flat wave equation. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon.WarpedSpectator
open Real Matrix Filter Set
open scoped Matrix Topology

abbrev Vec:=Fin 4→ℝ
abbrev Mat:=Matrix (Fin 4) (Fin 4) ℝ

def original(h p ε:ℝ)(v:Vec):Mat:=
    let a:=(sqrt h)⁻¹
    !![-a,p,0,0;-p,a+sqrt h*p^2,0,0;0,0,a,0;0,0,0,a]+
      (sqrt h*ε^2) • Matrix.vecMulVec v v

def quad(h p:ℝ)(v:Vec):ℝ:= -(1+h*p^2)*(v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2

theorem exact_metric_scaling {h:ℝ}(hp:0<h)(p ε:ℝ)(v:Vec):
    original h p ε v=(sqrt h)⁻¹ • Transverse.flatMatrix (sqrt h*p) 0 (sqrt h*p) (sqrt h*ε) v:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    norm_num [original,Transverse.flatMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply] <;>
    field_simp [(sqrt_pos.mpr hp).ne'] <;>ring

theorem actual_warped_rank_one {h:ℝ}(hp:0<h)(p ε:ℝ)(v:Vec):
    -(original h p ε v).det=(1+ε^2*h*quad h p v)/h^2:=by
  have B:(sqrt h*p)^2=(0:ℝ)^2+(sqrt h*p)^2:=by ring
  rw [exact_metric_scaling hp,Matrix.det_smul,Fintype.card_fin,
    show -((sqrt h)⁻¹^4*(Transverse.flatMatrix (sqrt h*p) 0 (sqrt h*p) (sqrt h*ε) v).det)=
      (sqrt h)⁻¹^4*(-(Transverse.flatMatrix (sqrt h*p) 0 (sqrt h*p) (sqrt h*ε) v).det) by ring,
    Transverse.flat_rank_one B]
  simp only [zero_pow (by decide:2≠0),add_zero,one_pow,mul_one,mul_pow,sq_sqrt hp.le]
  unfold quad
  rw [show (sqrt h)⁻¹^4=(h^2)⁻¹ by rw [inv_pow,show (4:ℕ)=2*2 by norm_num,pow_mul,sq_sqrt hp.le]]
  ring

def lag(T h p ε:ℝ)(v:Vec):ℝ:=T*(h⁻¹-sqrt (-(original h p ε v).det))

theorem exact_positive_lag {h:ℝ}(hp:0<h)(T p ε:ℝ)(v:Vec):
    lag T h p ε v=T/h*(1-sqrt (1+ε^2*h*quad h p v)):=by
  unfold lag
  rw [actual_warped_rank_one hp,sqrt_div' _ (sq_nonneg h),sqrt_sq hp.le]
  ring

theorem actual_zero_lag {h:ℝ}(hp:0<h)(T p:ℝ)(v:Vec):lag T h p 0 v=0:=by
  rw [exact_positive_lag hp];norm_num

/-- Arbitrary continuous positive warp including a spectator's
transverse position dependence. The true WZ/DBI cancellation
makes the zero-gradient action vanish at every h: no y² mass
term from varying only the warp in this selected sector. -/
theorem actual_changing_warp_quadratic(T p:ℝ)(v:Vec)(h:ℝ→ℝ)
    (hc:ContinuousAt h 0)(hp:0<h 0):
    Tendsto (fun ε=>(lag T (h ε) p ε v-lag T (h 0) p 0 v)/ε^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-T*quad (h 0) p v/2)):=by
  let Q:=fun ε:ℝ=>quad (h ε) p v
  let R:=fun ε:ℝ=>1+ε^2*h ε*Q ε
  have Qc:ContinuousAt Q 0:=by unfold Q quad;fun_prop
  have Rc:ContinuousAt R 0:=by unfold R;fun_prop
  have E:R 0=1:=by unfold R;norm_num
  let G:=fun ε:ℝ=> -T*Q ε/(sqrt (R ε)+1)
  have Gc:ContinuousAt G 0:=((Qc.const_mul (-T)).div
    (Rc.sqrt.add continuousAt_const) (by rw [E];norm_num))
  have at0:G 0= -T*quad (h 0) p v/2:=by unfold G Q;rw [E,sqrt_one];ring
  rw [←at0]
  apply Gc.continuousWithinAt.tendsto.congr'
  have hh:∀ᶠ ε in 𝓝[≠](0:ℝ),0<h ε:=
    nhdsWithin_le_nhds (hc.tendsto.eventually (lt_mem_nhds hp))
  have rr:∀ᶠ ε in 𝓝[≠](0:ℝ),0<R ε:=
    nhdsWithin_le_nhds (Rc.tendsto.eventually (lt_mem_nhds (by rw [E];norm_num)))
  filter_upwards [hh,rr,self_mem_nhdsWithin] with ε he re hn
  rw [actual_zero_lag hp,sub_zero,exact_positive_lag he]
  change G ε=(T/h ε*(1-sqrt (R ε)))/ε^2
  have S:(1-sqrt (R ε))*(sqrt (R ε)+1)= -(ε^2*h ε*Q ε):=by
    have D:=sq_sqrt re.le
    unfold R at D ⊢
    nlinarith only [D]
  have den:0<sqrt (R ε)+1:=by positivity
  rw [show 1-sqrt (R ε)=-(ε^2*h ε*Q ε)/(sqrt (R ε)+1) from (eq_div_iff den.ne').mpr S]
  unfold G
  field_simp [he.ne',den.ne',show ε≠0 from hn]
  <;>ring

#print axioms exact_metric_scaling
#print axioms actual_warped_rank_one
#print axioms actual_changing_warp_quadratic
end AdS5CFT4.Moduli.D3BIon.WarpedSpectator
