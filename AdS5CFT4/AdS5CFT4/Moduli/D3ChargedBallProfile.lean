import AdS5CFT4.Moduli.D3ChargedBallCalibration
/-! Integrate the independent charge calibration along all actual
cutoff rays. True hemisphere comparison gives a jointly quadratic
error; signed sqrt tangent inequality covers both parameter signs
of 1−F, not an assumed positive heating perturbation. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedBall
open HeatBall MeasureTheory Filter Set
open scoped Interval Topology

theorem coeffs_continuous {α:Type*}[TopologicalSpace α]{s:Set α}{r z:α→ℝ}
    (rr:ContinuousOn r s)(zz:ContinuousOn z s)(zp:∀x∈s,0<z x):
    ContinuousOn (fun x=>A2 (r x) (z x)) s ∧
    ContinuousOn (fun x=>B2 (r x) (z x)) s ∧
    ContinuousOn (fun x=>P2 (r x) (z x)) s:=by
  have ss:ContinuousOn (fun x=>S (r x) (z x)) s:=((rr.pow 2).add (zz.pow 2)).sqrt
  have nz:∀x∈s,S (r x) (z x)≠0:=fun x hx=>(Spos _ (zp x hx)).ne'
  have n5:∀x∈s,5*S (r x) (z x)≠0:=fun x hx=>mul_ne_zero (by norm_num) (nz x hx)
  have n10:∀x∈s,10*S (r x) (z x)≠0:=fun x hx=>mul_ne_zero (by norm_num) (nz x hx)
  have n14:∀x∈s,14*S (r x) (z x)≠0:=fun x hx=>mul_ne_zero (by norm_num) (nz x hx)
  have n143:∀x∈s,14*(S (r x) (z x))^3≠0:=fun x hx=>mul_ne_zero (by norm_num) (pow_ne_zero _ (nz x hx))
  unfold A2 B2 P2
  refine ⟨?_,?_,?_⟩
  · exact (zz.pow 3).mul
      ((((continuousOn_const.mul (rr.pow 4)).div (continuousOn_const.mul ss) n5).sub
        ((ss.mul (rr.pow 2)).div_const 2)).sub
        ((rr.pow 6).div (continuousOn_const.mul (ss.pow 3)) n143))
  · exact (zz.pow 4).neg.mul (((rr.pow 3).div (continuousOn_const.mul ss) n10).add
      ((rr.pow 5).div (continuousOn_const.mul (ss.pow 3)) n143))
  · exact ((ss.neg.mul (rr.pow 5)).div_const 10).add ((rr.pow 7).div (continuousOn_const.mul ss) n14)

theorem compact_error_bound(b δ M:ℝ)(δp:0<δ):
    ∃C:ℝ,0≤C ∧∀r∈Icc 0 b,∀z∈Icc δ M,err r z≤C:=by
  let box:Set (ℝ×ℝ):=Icc 0 b ×ˢ Icc δ M
  have rr:ContinuousOn (fun x:ℝ×ℝ=>x.1) box:=continuous_fst.continuousOn
  have zz:ContinuousOn (fun x:ℝ×ℝ=>x.2) box:=continuous_snd.continuousOn
  have zp:∀x∈box,0<x.2:=fun x hx=>δp.trans_le hx.2.1
  have ss:ContinuousOn (fun x:ℝ×ℝ=>S x.1 x.2) box:=((rr.pow 2).add (zz.pow 2)).sqrt
  have nz:∀x∈box,10*(S x.1 x.2)^3≠0:=fun x hx=>mul_ne_zero (by norm_num) (pow_ne_zero _ (Spos _ (zp x hx)).ne')
  have ac:ContinuousOn (fun x:ℝ×ℝ=>A1 x.1 x.2) box:=by
    unfold A1
    exact (((rr.pow 2).mul (zz.pow 3)).mul ((continuousOn_const.mul (ss.pow 2)).sub (rr.pow 2))).div
      (continuousOn_const.mul (ss.pow 3)) nz
  have bc:ContinuousOn (fun x:ℝ×ℝ=>B1 x.1 x.2) box:=by
    unfold B1
    exact (((rr.pow 3).neg).mul (zz.pow 4)).div (continuousOn_const.mul (ss.pow 3)) nz
  obtain ⟨a2,b2,_⟩:=coeffs_continuous rr zz zp
  have a:ContinuousOn (fun x:ℝ×ℝ=>sizeA x.1 x.2) box:=ac.abs.add a2.abs
  have c:ContinuousOn (fun x:ℝ×ℝ=>sizeB x.1 x.2) box:=bc.abs.add b2.abs
  have f:ContinuousOn (fun x:ℝ×ℝ=>sizeF x.2) box:=(zz.pow 4).add (zz.pow 6)
  have h:ContinuousOn (fun x:ℝ×ℝ=>err x.1 x.2) box:=by
    unfold err
    exact (((a.pow 2).add (c.pow 2)).add ((continuousOn_const.mul f).mul c)).add (f.mul (c.pow 2))
  obtain ⟨C,hC⟩:=(isCompact_Icc.prod isCompact_Icc).bddAbove_image h
  exact ⟨max 0 C,le_max_left ..,fun r hr z hz=>
    (hC (mem_image_of_mem _ (show (r,z)∈box from ⟨hr,hz⟩))).trans (le_max_right ..)⟩

theorem continuous_jet2 {b ε:ℝ}(P:CutoffProfile b ε):
    ContinuousOn (fun r=>jet2 r (P.z r) (P.dz r)) (Icc 0 b):=by
  obtain ⟨a2,b2,_⟩:=coeffs_continuous (continuousOn_id (s:=Icc 0 b)) P.hcont P.pos
  unfold jet2 W
  exact (((continuousOn_id.pow 2).div (P.hcont.pow 3) (fun r hr=>pow_ne_zero _ (P.pos r hr).ne')).mul
    (a2.add (b2.mul P.hdcont)))

theorem integral_jet2 {b ε:ℝ}(hb:0≤b)(P:CutoffProfile b ε):
    (∫r in (0:ℝ)..b,jet2 r (P.z r) (P.dz r))=P2 b ε:=by
  obtain ⟨_,_,c⟩:=coeffs_continuous (continuousOn_id (s:=Icc 0 b)) P.hcont P.pos
  have h:=continuous_jet2 P
  rw [←uIcc_of_le hb] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb c
    (fun r hr=>P2_graph_derivative (P.pos _ (Ioo_subset_Icc_self hr)) (P.derivative r hr)) h.intervalIntegrable]
  simp [P.edge,P2]

theorem density_cont {b μ ν:ℝ}{z d:ℝ→ℝ}(cz:ContinuousOn z (Icc 0 b))(cd:ContinuousOn d (Icc 0 b))
    (zp:∀r∈Icc 0 b,0<z r)(hp:∀r∈Icc 0 b,0<F μ ν (z r)):
    ContinuousOn (fun r=>density μ ν r (z r) (d r)) (Icc 0 b):=by
  have fc:ContinuousOn (fun r=>F μ ν (z r)) (Icc 0 b):=by
    unfold F
    exact ((continuousOn_const.sub (continuousOn_const.mul (cz.pow 4))).add (continuousOn_const.mul (cz.pow 6)))
  unfold density W
  exact ((continuousOn_id.pow 2).div (cz.pow 3) (fun r hr=>pow_ne_zero _ (zp r hr).ne')).mul
    (continuousOn_const.add ((cd.pow 2).div fc (fun r hr=>(hp r hr).ne'))).sqrt

theorem profile_lower {b ε μ ν C:ℝ}(hb:0≤b)(P:CutoffProfile b ε)(m:0≤μ)(n:0≤ν)(small:μ+ν≤1)
    (Cp:0≤C)(he:∀r∈Icc 0 b,err r (P.z r)≤C)
    (hp:∀r∈Icc 0 b,0<F μ ν (P.z r)):
    ballPrimitive (b/ε)+μ*P1 b ε+ν*P2 b ε≤
      (1+C*(μ+ν)^2)*∫r in (0:ℝ)..b,density μ ν r (P.z r) (P.dz r):=by
  have c:=(profile_rect_cont P).1
  have d:=continuous_jet1 P
  have e:=continuous_jet2 P
  have f:=density_cont P.hcont P.hdcont P.pos hp
  rw [←uIcc_of_le hb] at c d e f
  have cd:IntervalIntegrable (fun r=>calibrationDensity r (P.z r) (P.dz r)+μ*jet1 r (P.z r) (P.dz r)) volume 0 b:=
    (c.add (continuousOn_const.mul d)).intervalIntegrable
  rw [←cal_int hb P,←integral_jet1 hb P,←integral_jet2 hb P,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add c.intervalIntegrable (d.intervalIntegrable.const_mul μ),
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add
      cd (e.intervalIntegrable.const_mul ν),
    ←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hb
    ((c.add (continuousOn_const.mul d)).add (continuousOn_const.mul e)).intervalIntegrable
    (continuousOn_const.mul f).intervalIntegrable
    (fun r hr=>pointwise_calibration r _ (P.pos r hr) m n small Cp (hp r hr) (he r hr))

theorem sqrt_upper_signed {a y:ℝ}(aP:0<a)(h:0≤a^2+y):
    Real.sqrt (a^2+y)≤a+y/(2*a):=by
  have hp:0≤a+y/(2*a):=by
    have H:-a≤y/(2*a):=(le_div_iff₀ (by positivity:0<2*a)).mpr (by nlinarith [h,sq_nonneg a])
    linarith
  apply le_of_sq_le_sq _ hp
  rw [Real.sq_sqrt h]
  field_simp [aP.ne']
  nlinarith only [sq_nonneg y]

theorem hemi_trial_bound {z μ ν:ℝ}(r:ℝ)(zp:0<z)(hp:0<F μ ν z):
    density μ ν r z (-(r/z))≤graphDensity r z (-(r/z))+
      ((μ-ν*z^2)/F μ ν z)*r^4/(2*S r z):=by
  let a:=S r z/z
  let e:=F μ ν z
  let ξ:=μ-ν*z^2
  have hs:=Spos r zp
  have ap:0<a:=div_pos hs zp
  have a2:a^2=1+(r/z)^2:=by unfold a;simp only [div_pow,Ssq];field_simp [zp.ne'];ring
  have inv:(1:ℝ)/e=1+ξ*z^4/e:=by
    calc
      _=(e+ξ*z^4)/e:=by congr 1;unfold e F ξ;ring
      _=_:=by rw [add_div,div_self (show e≠0 from hp.ne')]
  have b:1+(r/z)^2/e=a^2+ξ*z^4*(r/z)^2/e:=by
    calc
      _=1+(r/z)^2*(1/e):=by ring
      _=1+(r/z)^2*(1+ξ*z^4/e):=by rw [inv]
      _=_:=by rw [a2];ring

  have base:Real.sqrt (1+(r/z)^2)=a:=by rw [←a2,Real.sqrt_sq ap.le]
  have h:0≤a^2+ξ*z^4*(r/z)^2/e:=by rw [←b];positivity
  have wp:0≤W r z:=by unfold W;positivity
  change W r z*Real.sqrt (1+(-(r/z))^2/e)≤W r z*Real.sqrt (1+(-(r/z))^2)+_
  rw [neg_sq,base,b]
  refine (mul_le_mul_of_nonneg_left (sqrt_upper_signed ap h) wp).trans_eq ?_
  unfold W a e ξ
  field_simp [zp.ne',hs.ne',hp.ne'] <;>ring

def upperK(M:ℝ):ℝ:=2*M^4*(1+M^2)^2
theorem reciprocal_charge_bound {μ ν z M:ℝ}(m:0≤μ)(n:0≤ν)(zp:0≤z)(zM:z≤M)(hp:1/2≤F μ ν z):
    (μ-ν*z^2)/F μ ν z≤μ-ν*z^2+upperK M*(μ+ν)^2:=by
  let t:=μ+ν
  let ξ:=μ-ν*z^2
  have tp:0≤t:=add_nonneg m n
  have Mp:0≤M:=zp.trans zM
  have fp:0<F μ ν z:=by linarith
  have h:|ξ|≤t*(1+M^2):=by
    calc
      _=|μ*1+ν*(-z^2)|:=by unfold ξ;rw [mul_one,mul_neg,←sub_eq_add_neg]
      _≤t*(|1|+|-(z^2)|):=two_weight_bound m n _ _
      _≤_:=by simp [abs_of_nonneg (sq_nonneg z)];gcongr
  have hs:ξ^2≤(t*(1+M^2))^2:=(sq_le_sq).mpr (by simpa [abs_of_nonneg (by positivity:t*(1+M^2)≥0)] using h)
  have e:ξ/F μ ν z=ξ+z^4*ξ^2/F μ ν z:=by
    have hn:1-μ*z^4+ν*z^6≠0:=fp.ne'
    unfold F ξ
    field_simp [hn] <;>ring
  rw [show μ-ν*z^2=ξ from rfl,e]
  have hq:z^4*ξ^2/F μ ν z≤2*(M^4*(t*(1+M^2))^2):=by
    apply (div_le_iff₀ fp).mpr
    calc
      _≤M^4*(t*(1+M^2))^2:=by gcongr
      _=2*(M^4*(t*(1+M^2))^2)*(1/2):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hp (by positivity)
  unfold upperK
  linarith only [hq,show 2*(M^4*(t*(1+M^2))^2)=2*M^4*(1+M^2)^2*(μ+ν)^2 by unfold t;ring]

#print axioms profile_lower
#print axioms hemi_trial_bound
#print axioms reciprocal_charge_bound
end AdS5CFT4.Moduli.ChargedBall
