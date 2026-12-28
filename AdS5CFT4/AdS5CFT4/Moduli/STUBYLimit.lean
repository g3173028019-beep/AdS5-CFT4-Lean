import AdS5CFT4.Moduli.STUBYCutoff
/-! Genuine UV limit of the fixed-scheme planar Brown–York energy
and pressure. Rationalize the cutoff cancellation first; no formal
series or exchange of a divergent difference is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Filter Set
open scoped Topology
def normB(Q:Charge)(i:Fin 3)(r:ℝ):ℝ:=1+Q i/r^2
def normP(Q:Charge)(r:ℝ):ℝ:=P Q r/r^6
def rootRatio(Q:Charge)(r:ℝ):ℝ:=rootP Q r^2/r^2
theorem invsq_zero:Tendsto (fun r:ℝ=>1/r^2) atTop (𝓝 0):=by
  simpa [one_div,inv_pow] using (tendsto_inv_atTop_zero : Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).pow 2
theorem invfour_zero:Tendsto (fun r:ℝ=>1/r^4) atTop (𝓝 0):=by
  simpa [one_div,inv_pow] using (tendsto_inv_atTop_zero : Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).pow 4
theorem normB_tendsto(Q:Charge)(i:Fin 3):Tendsto (normB Q i) atTop (𝓝 1):=by
  have h:=(invsq_zero.const_mul (Q i)).const_add 1
  unfold normB
  simpa [div_eq_mul_inv] using h
theorem normP_product {Q:Charge}{r:ℝ}(rp:0<r):
    normP Q r=normB Q 0 r*normB Q 1 r*normB Q 2 r:=by
  unfold normP normB P B
  field_simp [rp.ne'] <;>ring
theorem normP_tendsto(Q:Charge):Tendsto (normP Q) atTop (𝓝 1):=by
  have h:=((normB_tendsto Q 0).mul (normB_tendsto Q 1)).mul (normB_tendsto Q 2)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  exact (normP_product rp).symm
theorem rootRatio_cube {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    rootRatio Q r^3=normP Q r:=by
  unfold rootRatio normP
  rw [div_pow,←pow_mul,←pow_mul,show 2*3=6 by decide,root_six rp qp]
theorem rootRatio_tendsto {Q:Charge}(qp:∀i,0≤Q i):Tendsto (rootRatio Q) atTop (𝓝 1):=by
  apply tendsto_order.2;constructor
  · intro a ha
    by_cases ap:0≤a
    · have h:a^3<1:=by simpa using pow_lt_pow_left₀ ha ap (show 3≠0 by decide)
      filter_upwards [eventually_gt_atTop (0:ℝ),(normP_tendsto Q).eventually (eventually_gt_nhds h)] with r rp hr
      have q:0<rootRatio Q r:=by unfold rootRatio;positivity [root_pos Q r]
      rw [←rootRatio_cube rp qp] at hr
      exact (pow_lt_pow_iff_left₀ ap q.le (show 3≠0 by decide)).mp hr
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
      exact (lt_of_not_ge ap).trans (by unfold rootRatio;positivity [root_pos Q r])
  · intro b hb
    have bp:0<b:=zero_lt_one.trans hb
    have h:1<b^3:=by simpa using pow_lt_pow_left₀ hb zero_le_one (show 3≠0 by decide)
    filter_upwards [eventually_gt_atTop (0:ℝ),(normP_tendsto Q).eventually (eventually_lt_nhds h)] with r rp hr
    have q:0<rootRatio Q r:=by unfold rootRatio;positivity [root_pos Q r]
    rw [←rootRatio_cube rp qp] at hr
    exact (pow_lt_pow_iff_left₀ q.le bp.le (show 3≠0 by decide)).mp hr
theorem X_tendsto {Q:Charge}(qp:∀i,0≤Q i)(i:Fin 3):
    Tendsto (fun r=>exp (lX Q i r)) atTop (𝓝 1):=by
  have h:=(rootRatio_tendsto qp).div (normB_tendsto Q i) (by norm_num)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  change rootRatio Q r/normB Q i r=exp (lX Q i r)
  rw [X_actual rp qp]
  unfold rootRatio normB B
  field_simp [rp.ne',(Bpos rp qp i).ne'] <;>ring
theorem Xsum_tendsto {Q:Charge}(qp:∀i,0≤Q i):
    Tendsto (Xsum Q) atTop (𝓝 3):=by
  have h:=((X_tendsto qp 0).add (X_tendsto qp 1)).add (X_tendsto qp 2)
  norm_num at h ⊢
  exact h
theorem Fbar_tendsto(Q:Charge)(M:ℝ):Tendsto (Fbar Q M) atTop (𝓝 1):=by
  have h:=(((invfour_zero.const_mul M).div (normP_tendsto Q) (by norm_num)).const_sub 1)
  simp only [mul_zero,zero_div,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(normP_tendsto Q).eventually (eventually_gt_nhds (show 0<(1:ℝ) by norm_num))] with r rp np
  have hp:P Q r≠0:=by intro h;unfold normP at np;rw [h,zero_div] at np;exact (lt_irrefl _ np)
  unfold Fbar D normP
  change 1-M*(1/r^4)/(P Q r/r^6)=(P Q r-M*r^2)/P Q r
  field_simp [rp.ne',hp] <;>ring
theorem sqrtF_tendsto(Q:Charge)(M:ℝ):Tendsto (fun r=>sqrt (Fbar Q M r)) atTop (𝓝 1):=by
  simpa using (Fbar_tendsto Q M).sqrt
theorem radius4_root4 {Q:Charge}(qp:∀i,0≤Q i):
    Tendsto (fun r=>r^4/rootP Q r^4) atTop (𝓝 1):=by
  have e:=((rootRatio_tendsto qp).pow 2).inv₀ (by norm_num)
  simp only [one_pow,inv_one] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  change ((rootRatio Q r)^2)⁻¹=r^4/rootP Q r^4
  unfold rootRatio
  field_simp [rp.ne',(root_pos Q r).ne'] <;>ring
theorem rationalized {Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    r^4*(1-sqrt (Fbar Q M r))=M/(normP Q r*(1+sqrt (Fbar Q M r))):=by
  have fp:0<Fbar Q M r:=div_pos dp (Ppos rp qp)
  have se:sqrt (Fbar Q M r)^2=Fbar Q M r:=sq_sqrt fp.le
  have e:(1-sqrt (Fbar Q M r))*(1+sqrt (Fbar Q M r))=M*r^2/P Q r:=by
    calc
      _=1-sqrt (Fbar Q M r)^2:=by ring
      _=_:=by rw [se,Fbar,D];field_simp [(Ppos rp qp).ne'] <;>ring
  unfold normP
  apply (eq_div_iff (show P Q r/r^6*(1+sqrt (Fbar Q M r))≠0 by positivity [Ppos rp qp])).mpr
  calc
    _=P Q r/r^2*((1-sqrt (Fbar Q M r))*(1+sqrt (Fbar Q M r))):=by field_simp [rp.ne'] <;>ring
    _=_:=by rw [e];field_simp [rp.ne',(Ppos rp qp).ne'] <;>ring
def renEnergy(Q:Charge)(M L G r:ℝ):ℝ:=(r/L)^4*BYcutEnergy Q M L G r
def renPressure(Q:Charge)(M L G r:ℝ):ℝ:=(r/L)^4*BYcutPressure Q M L G r
theorem genuine_energy_limit {Q:Charge}{L G:ℝ}(lp:0<L)(gp:0<G)(qp:∀i,0≤Q i)(M:ℝ):
    Tendsto (renEnergy Q M L G) atTop (𝓝 (3*M/(16*π*G*L^5))):=by
  have h:=((Xsum_tendsto qp).mul
    ((tendsto_const_nhds (x:=M)).div ((normP_tendsto Q).mul ((sqrtF_tendsto Q M).const_add 1)) (by norm_num))).div_const (8*π*G*L^5)
  have e:3*(M/(1*(1+1)))/(8*π*G*L^5)=3*M/(16*π*G*L^5):=by ring
  rw [e] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(Fbar_tendsto Q M).eventually (eventually_gt_nhds (show 0<(1:ℝ) by norm_num))] with r rp fp
  have dp:0<D Q M r:=(div_pos_iff_of_pos_right (Ppos rp qp)).mp fp
  symm
  unfold renEnergy
  rw [actual_cutoff_energy lp rp qp dp G]
  calc
    _=Xsum Q r*(r^4*(1-sqrt (Fbar Q M r)))/(8*π*G*L^5):=by ring
    _=_:=by rw [rationalized rp qp dp];rfl
theorem genuine_pressure_limit {Q:Charge}{L G:ℝ}(lp:0<L)(gp:0<G)(qp:∀i,0≤Q i)(M:ℝ):
    Tendsto (renPressure Q M L G) atTop (𝓝 (M/(16*π*G*L^5))):=by
  have c:=((tendsto_const_nhds (x:=M)).div ((normP_tendsto Q).mul ((sqrtF_tendsto Q M).const_add 1)) (by norm_num))
  have a:=(Xsum_tendsto qp).mul (c.div (sqrtF_tendsto Q M) (by norm_num))
  have b:=((radius4_root4 qp).const_mul M).div (sqrtF_tendsto Q M) (by norm_num)
  have h:=(a.sub b).div_const (8*π*G*L^5)
  have e:(3*(M/(1*(1+1))/1)-M*1/1)/(8*π*G*L^5)=M/(16*π*G*L^5):=by ring
  rw [e] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(Fbar_tendsto Q M).eventually (eventually_gt_nhds (show 0<(1:ℝ) by norm_num))] with r rp fp
  have dp:0<D Q M r:=(div_pos_iff_of_pos_right (Ppos rp qp)).mp fp
  have sfp:0<sqrt (Fbar Q M r):=sqrt_pos.mpr fp
  symm
  unfold renPressure;rw [actual_cutoff_pressure lp rp qp dp G]
  have fact:r^4*(1/sqrt (Fbar Q M r)-1)=(r^4*(1-sqrt (Fbar Q M r)))/sqrt (Fbar Q M r):=by field_simp [sfp.ne'] <;>ring
  calc
    _=(Xsum Q r*(r^4*(1/sqrt (Fbar Q M r)-1))-M*(r^4/rootP Q r^4)/sqrt (Fbar Q M r))/(8*π*G*L^5):=by ring
    _=_:=by rw [fact,rationalized rp qp dp];rfl
#print axioms genuine_energy_limit
#print axioms genuine_pressure_limit
end AdS5CFT4.Moduli.STU
