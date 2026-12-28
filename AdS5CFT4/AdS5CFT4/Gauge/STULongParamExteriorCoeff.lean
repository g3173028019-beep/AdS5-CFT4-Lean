import AdS5CFT4.Gauge.STULongParamHorizonFamily
/-! Actual joint continuity of every original regularized
coefficient at every strictly exterior radius, including the
genuine Cramer denominators. Thus the compact-band evolution
can also be done in the Banach space of charge families. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set AdS5CFT4.Moduli.STU
abbrev HX:=ℝ×ParamQ
def pHJ(z:HX):HorCoeff:=pH z.1 z.2
theorem param_ext_r_pos{z:HX}(zp:0<z.1):1<1+z.1:=by linarith
theorem pHJ_A_pos{z:HX}(zp:0<z.1):0<horizonA (paramQ z.2) 1 (1+z.1):=by
  have hp:(0:ℝ)<1:=by norm_num
  have H:=physical_ap hp (param_ext_r_pos zp) (param_charge_pos z.2) (param_temp_pos z.2)
  rw [horizon_factor _ hp] at H
  have X:1+z.1-1=z.1:=by ring
  rw [X] at H
  exact pos_of_mul_pos_right H zp.le
theorem pHJ_A_ne{z:HX}(zp:0<z.1):(pHJ z).A≠0:=
  ofReal_ne_zero.mpr (pHJ_A_pos zp).ne'
theorem pHJ_C_ne{z:HX}(zp:0<z.1):(pHJ z).C≠0:=
  ofReal_ne_zero.mpr (Ppos (by linarith:0<1+z.1) (param_charge_pos z.2)).ne'
theorem pHJ_det_ne{z:HX}(zp:0<z.1):horDet (pHJ z) 2 (I*4)≠0:=by
  have hp:(0:ℝ)<1:=by norm_num
  have hr:=param_ext_r_pos zp
  have qp:=param_charge_pos z.2
  have temp:=param_temp_pos z.2
  have X:1+z.1-1=z.1:=by ring
  have H:=actual_hor_bg hp hr qp temp
  dsimp only at H
  change horDet (physicalHor (paramQ z.2) 1 (1+z.1)) 2 (I*4)≠0
  rw [←H,hor_det_actual]
  · exact mul_ne_zero (ofReal_ne_zero.mpr (sub_pos.mpr hr).ne')
      (by simpa using physical_complex_det hp hr qp temp 2 4 (by norm_num) (by norm_num))
  · exact ofReal_ne_zero.mpr (sub_pos.mpr hr).ne'
structure ParamHorCont(z:HX):Prop where
  A:ContinuousAt (fun z=>(pHJ z).A) z
  C:ContinuousAt (fun z=>(pHJ z).C) z
  D:ContinuousAt (fun z=>(pHJ z).D) z
  α:ContinuousAt (fun z=>(pHJ z).α) z
  γ:ContinuousAt (fun z=>(pHJ z).γ) z
  Bp:ContinuousAt (fun z=>(pHJ z).Bp) z
  xp:∀i:N,ContinuousAt (fun z=>(pHJ z).xp i) z
  q:∀i:N,ContinuousAt (fun z=>(pHJ z).q i) z
  Y0:∀i:N,ContinuousAt (fun z=>(pHJ z).Y0 i) z
  U0:∀i:N,ContinuousAt (fun z=>(pHJ z).U0 i) z
  ell:ContinuousAt (fun z=>(pHJ z).ell) z
  ellq:∀i:N,ContinuousAt (fun z=>(pHJ z).ellq i) z
theorem param_hor_joint_cont{z:HX}(zp:0<z.1):ParamHorCont z:=by
  have R:Continuous (fun z:HX=>1+z.1):=by fun_prop
  have Q (i:N):Continuous (fun z:HX=>paramQ z.2 i):=(param_q_cont i).comp continuous_snd
  have M:Continuous (fun z:HX=>horizonM (paramQ z.2) 1):=param_m_cont.comp continuous_snd
  have rp:0<1+z.1:=by linarith
  have A0:horizonA (paramQ z.2) 1 (1+z.1)≠0:=(pHJ_A_pos zp).ne'
  have C0:pPoly (paramQ z.2) (1+z.1)≠0:=(Ppos rp (param_charge_pos z.2)).ne'
  have B0 (i:N):bPoly (paramQ z.2) (1+z.1) i≠0:=(Bpos rp (param_charge_pos z.2) i).ne'
  have A:ContinuousAt (fun z:HX=>horizonA (paramQ z.2) 1 (1+z.1)) z:=by
    unfold horizonA qSum qPair;fun_prop
  have B (i:N):ContinuousAt (fun z:HX=>bPoly (paramQ z.2) (1+z.1) i) z:=by
    unfold bPoly Moduli.STU.B;fun_prop
  have C:ContinuousAt (fun z:HX=>pPoly (paramQ z.2) (1+z.1)) z:=by
    exact ((B 0).mul (B 1)).mul (B 2)
  have W (i:N):ContinuousAt (fun z:HX=>w (paramQ z.2) (1+z.1) i) z:=(B i).inv₀ (B0 i)
  have CS:ContinuousAt (fun z:HX=>c (paramQ z.2) (1+z.1)) z:=((W 0).add (W 1)).add (W 2)
  have PD0:ContinuousAt (fun z:HX=>PD (paramQ z.2) (1+z.1)) z:=(((continuousAt_const (y:=(2:ℝ))).mul R.continuousAt).mul C).mul CS
  have DD0:ContinuousAt (fun z:HX=>DD (paramQ z.2) (horizonM (paramQ z.2) 1) (1+z.1)) z:=((continuousAt_const (y:=(2:ℝ))).mul R.continuousAt).mul ((C.mul CS).sub M.continuousAt)
  have α:=DD0.div A A0
  have X:ContinuousAt (fun z:HX=>z.1) z:=continuous_fst.continuousAt
  have L:=α.sub (X.div R.continuousAt rp.ne')
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Complex.continuous_ofReal.continuousAt.comp A
  · exact Complex.continuous_ofReal.continuousAt.comp C
  · exact Complex.continuous_ofReal.continuousAt.comp (((R.continuousAt.pow 2).mul C).div A A0)
  · exact Complex.continuous_ofReal.continuousAt.comp α
  · exact Complex.continuous_ofReal.continuousAt.comp (PD0.div C C0)
  · exact Complex.continuous_ofReal.continuousAt.comp ((R.continuousAt.mul CS).div continuousAt_const (by norm_num:(3:ℝ)≠0))
  · intro i
    exact Complex.continuous_ofReal.continuousAt.comp (((continuousAt_const (y:=(2:ℝ))).mul R.continuousAt).mul
      ((CS.div continuousAt_const (by norm_num:(3:ℝ)≠0)).sub (W i)))
  · intro i
    have F:=Real.continuous_sqrt.continuousAt.comp ((M.mul (Q i)).continuousAt (x:=z))
    exact (continuousAt_const (y:=(-2:ℂ))).mul (Complex.continuous_ofReal.continuousAt.comp F)
  · intro i
    have G:ContinuousAt (fun z:HX=>yRat (paramQ z.2) (1+z.1) i) z:=(continuousAt_const (y:=(1:ℝ))).div ((B i).pow 2) (pow_ne_zero 2 (B0 i))
    exact Complex.continuous_ofReal.continuousAt.comp G
  · intro i
    have G:ContinuousAt (fun z:HX=>uRat (paramQ z.2) (1+z.1) i) z:=((continuousAt_const (y:=(4:ℝ))).mul (B i)).div C C0
    exact Complex.continuous_ofReal.continuousAt.comp G
  · change ContinuousAt (fun z:HX=>((DD (paramQ z.2) (horizonM (paramQ z.2) 1) (1+z.1)/horizonA (paramQ z.2) 1 (1+z.1)-(1+z.1-1)/(1+z.1):ℝ):ℂ)) z
    simp only [add_sub_cancel_left]
    exact Complex.continuous_ofReal.continuousAt.comp L
  · intro i
    change ContinuousAt (fun z:HX=>((DD (paramQ z.2) (horizonM (paramQ z.2) 1) (1+z.1)/horizonA (paramQ z.2) 1 (1+z.1)-(1+z.1-1)/(1+z.1)-4*(1+z.1)*(1+z.1-1)/bPoly (paramQ z.2) (1+z.1) i:ℝ):ℂ)) z
    simp only [add_sub_cancel_left]
    have E:=(((continuousAt_const (y:=(4:ℝ))).mul R.continuousAt).mul X).div (B i) (B0 i)
    exact Complex.continuous_ofReal.continuousAt.comp (L.sub E)
#print axioms pHJ_det_ne
#print axioms param_hor_joint_cont
end AdS5CFT4.Gauge.STULongDual
