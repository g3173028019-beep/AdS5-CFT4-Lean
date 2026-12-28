import AdS5CFT4.Gauge.STULongParamExteriorFamily
/-! Independently reconstruct each actual physical exterior
solution from the common analytic horizon family. All
solutions use one common horizon band, not pointwise shrinking
initial radii. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.UniformRadial
open AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology
theorem actual_param_frob_eval{y:ℝ→ParamState}{dy:ParamState}{r:ℝ}(hr:1<r)
    (J:HasDerivAt y dy (r-1))
    (E:∀q:ParamQ,(r-1) • dy q=fuchsOperator (paramQ q) 1 2 4 r (y (r-1) q))(q:ParamQ):
    HasDerivAt (frobState (paramQ q) 1 2 (fun t=>y t q))
      (physSlope (paramQ q) 1 (param_charge_pos q) 2 4
        (r,frobState (paramQ q) 1 2 (fun t=>y t q) r)) r:=by
  have hp:(0:ℝ)<1:=by norm_num
  have hs:(0:ℝ)<(2:ℂ).re:=by norm_num
  have hk:(4:ℝ)≠0:=by norm_num
  have V:=family_eval_derivative J q
  have D:=E q
  have A:fuchsOperator (paramQ q) 1 2 4 r (y (r-1) q)=physicalFuchs (paramQ q) 1 2 4 r (y (r-1) q):=by
    simpa using actual_fuchs_operator_ext hp hr (param_charge_pos q) (param_temp_pos q) hs hk (y (r-1) q)
  rw [A] at D
  exact actual_frob_state_d hp hr (param_charge_pos q) (param_temp_pos q) hs hk V D
structure ParamMode(c:Fin 6→ℂ) where
  y : ℝ→ParamState
  analytic : AnalyticAt ℝ y 0
  seed : ∀q:ParamQ,y 0 q=physicalSeed (paramQ q) 1 2 4 c
  δ : ℝ
  δpos : 0<δ
  u : ParamQ→ℝ→State15
  evolution : ∀q:ParamQ,∀r:ℝ,1<r→HasDerivAt (u q) (physSlope (paramQ q) 1 (param_charge_pos q) 2 4 (r,u q r)) r
  matched : ∀q:ParamQ,EqOn (u q) (frobState (paramQ q) 1 2 (fun t=>y t q)) (Ioo 1 (1+δ))
theorem actual_param_global_modes(c:Fin 6→ℂ):Nonempty (ParamMode c):=by
  classical
  obtain ⟨y,dy,Y,S,δ,dp,J⟩:=actual_param_fuchs_solution c
  let r0:=1+δ/2
  have R0:r0∈Ioo (1:ℝ) (1+δ):=⟨by dsimp [r0];linarith,by dsimp [r0];linarith⟩
  have hp:(0:ℝ)<1:=by norm_num
  have hs:(2:ℂ).re≠0:=by norm_num
  have hk:(4:ℝ)≠0:=by norm_num
  let f(q:ParamQ):ℝ→State15:=frobState (paramQ q) 1 2 (fun t=>y t q)
  have E (q:ParamQ)(r:ℝ)(hr:r∈Ioo (1:ℝ) (1+δ)):
      HasDerivAt (f q) (physSlope (paramQ q) 1 (param_charge_pos q) 2 4 (r,f q r)) r:=by
    have V:=J (r-1) (sub_pos.mpr hr.1) (by linarith [hr.2])
    exact actual_param_frob_eval hr.1 V.1 (fun q=>by simpa only [add_sub_cancel_left,add_sub_cancel] using V.2 q) q
  have G (q:ParamQ):∃u:ℝ→State15,u r0=f q r0∧∀r:ℝ,1<r→
      HasDerivAt u (physSlope (paramQ q) 1 (param_charge_pos q) 2 4 (r,u r)) r:=
    actual_full_exterior_evolution hp R0.1 (param_charge_pos q) (param_temp_pos q) hs hk (f q r0)
  choose u u0 D using G
  refine ⟨⟨y,Y,S,δ,dp,u,D,?_⟩⟩
  intro q r R
  let l:ℝ:=(1+min r0 r)/2
  let b:ℝ:=(1+δ+max r0 r)/2
  have m:1<min r0 r:=lt_min R0.1 R.1
  have M:max r0 r<1+δ:=max_lt R0.2 R.2
  have ml:1<l:=by unfold l;linarith
  have mb:b<1+δ:=by unfold b;linarith
  have rI:r∈Ioo l b:=⟨by unfold l;linarith [min_le_right r0 r],by unfold b;linarith [le_max_right r0 r,R.2]⟩
  have r0I:r0∈Ioo l b:=⟨by unfold l;linarith [min_le_left r0 r],by unfold b;linarith [le_max_left r0 r,R0.2]⟩
  exact actual_compact_unique hp ml (param_charge_pos q) (param_temp_pos q) 2 4 hk hs r0I (u q) (f q)
    (fun t ht=>D q t (ml.trans ht.1)) (fun t ht=>E q t ⟨ml.trans ht.1,ht.2.trans mb⟩) (u0 q) rI
theorem param_frob_cont_fixed(y:ParamState)(r:ℝ):
    Continuous (fun q:ParamQ=>frobPhase (horNu (paramQ q) 1 2) (r-1) •
      horToStatic ((r-1:ℝ):ℂ) (y q)):=by
  have H:Continuous (fun q=>frobPhase (horNu (paramQ q) 1 2) (r-1)):=by
    unfold frobPhase
    have V:=param_ν_cont
    fun_prop
  have C:Continuous (fun q:ParamQ=>horToStatic ((r-1:ℝ):ℂ) (y q)):=by
    apply continuous_pi
    intro i
    fin_cases i <;>simp [horToStatic] <;>fun_prop
  exact H.smul C
theorem param_frob_read_cont(y:ℝ→ParamState)(r:ℝ)(hr:1<r):
    Continuous (fun q:ParamQ=>frobState (paramQ q) 1 2 (fun t=>y t q) r):=by
  have E:∀q:ParamQ,frobState (paramQ q) 1 2 (fun t=>y t q) r=
      frobPhase (horNu (paramQ q) 1 2) (r-1) • horToStatic ((r-1:ℝ):ℂ) (y (r-1) q):=fun q=>frob_state_scale _ hr _ _
  simp_rw [E]
  exact param_frob_cont_fixed (y (r-1)) r
theorem actual_param_global_cont{c:Fin 6→ℂ}(M:ParamMode c){r:ℝ}(hr:1<r):
    Continuous (fun q:ParamQ=>M.u q r):=by
  let x0:=M.δ/2
  let x:=r-1
  have x0p:0<x0:=by unfold x0;linarith [M.δpos]
  have xp:0<x:=sub_pos.mpr hr
  let l:ℝ:=min x0 x/2
  let b:ℝ:=max x0 x+1
  have lp:0<l:=by unfold l;exact div_pos (lt_min x0p xp) (by norm_num)
  have X0:x0∈Ioo l b:=⟨by unfold l;linarith [min_le_left x0 x],by unfold b;linarith [le_max_left x0 x]⟩
  have X:x∈Ioo l b:=⟨by unfold l;linarith [min_le_right x0 x],by unfold b;linarith [le_max_right x0 x]⟩
  obtain ⟨v,V,K⟩:=actual_param_compact_fuchs lp X0 (M.y x0)
  let f(q:ParamQ):ℝ→State15:=frobState (paramQ q) 1 2 (fun t=>v t q)
  have E (q:ParamQ)(t:ℝ)(ht:t∈Ioo (1+l) (1+b)):
      HasDerivAt (f q) (physSlope (paramQ q) 1 (param_charge_pos q) 2 4 (t,f q t)) t:=by
    have X:t-1∈Ioo l b:=⟨by linarith [ht.1],by linarith [ht.2]⟩
    have R:0<t-1:=lp.trans X.1
    have J:=K (t-1) X
    apply actual_param_frob_eval (sub_pos.mp R) J
    intro q
    change (t-1) • ((t-1)⁻¹ • familyOp (paramExtMatrix (t-1)) (v (t-1))) q=_
    simp only [ContinuousMap.smul_apply,smul_smul,mul_inv_cancel₀ R.ne',one_smul]
    change paramExtMatrix (t-1) q (v (t-1) q)=_
    rw [param_ext_matrix_read R,show 1+(t-1)=t by ring]
  have R0:1+x0∈Ioo (1:ℝ) (1+M.δ):=⟨by linarith,by dsimp [x0];linarith [M.δpos]⟩
  have I (q:ParamQ):M.u q (1+x0)=f q (1+x0):=by
    rw [M.matched q R0]
    unfold f frobState
    simp only [add_sub_cancel_left,V]
  have Z (q:ParamQ):M.u q r=f q r:=by
    have hp:(0:ℝ)<1:=by norm_num
    have hl:1<1+l:=by linarith
    have R0':1+x0∈Ioo (1+l) (1+b):=⟨by linarith [X0.1],by linarith [X0.2]⟩
    have R':r∈Ioo (1+l) (1+b):=⟨by dsimp [x] at X;linarith [X.1],by dsimp [x] at X;linarith [X.2]⟩
    exact actual_compact_unique hp hl (param_charge_pos q) (param_temp_pos q) 2 4 (by norm_num) (by norm_num) R0' (M.u q) (f q)
      (fun t ht=>M.evolution q t (hl.trans ht.1)) (fun t ht=>E q t ht) (I q) R'
  simp_rw [Z]
  exact param_frob_read_cont v r hr
#print axioms actual_param_global_modes
#print axioms actual_param_global_cont
end AdS5CFT4.Gauge.STULongDual
