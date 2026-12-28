import AdS5CFT4.Gauge.STULongParamCharge
/-! Uniform-in-charge analytic continuation of every actual
horizon coefficient in the common small unequal-charge
interval. The proof is in C(ParamQ,ℂ), not separate disks
whose radii might shrink to zero at the neutral limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.UniformRadial
open scoped Topology
structure ParamHorAnalytic(J:ℝ→ParamQ→HorCoeff):Prop where
  A:RA (fun t q=>(J t q).A)
  C:RA (fun t q=>(J t q).C)
  D:RA (fun t q=>(J t q).D)
  α:RA (fun t q=>(J t q).α)
  γ:RA (fun t q=>(J t q).γ)
  Bp:RA (fun t q=>(J t q).Bp)
  xp:∀i:N,RA (fun t q=>(J t q).xp i)
  q:∀i:N,RA (fun t q=>(J t q).q i)
  Y0:∀i:N,RA (fun t q=>(J t q).Y0 i)
  U0:∀i:N,RA (fun t q=>(J t q).U0 i)
  ell:RA (fun t q=>(J t q).ell)
  ellq:∀i:N,RA (fun t q=>(J t q).ellq i)
def pH(t:ℝ)(q:ParamQ):HorCoeff:=physicalHor (paramQ q) 1 (1+t)
theorem pH_A0(q:ParamQ):(pH 0 q).A≠0:=by
  unfold pH physicalHor
  simp only [add_zero]
  exact ofReal_ne_zero.mpr (horizonA_pos (by norm_num) (param_charge_pos q) (param_temp_pos q)).ne'
theorem pH_C0(q:ParamQ):(pH 0 q).C≠0:=by
  unfold pH physicalHor
  simp only [add_zero]
  exact ofReal_ne_zero.mpr (Ppos (by norm_num) (param_charge_pos q)).ne'
theorem pH_det0(q:ParamQ):horDet (pH 0 q) 2 (I*4)≠0:=by
  simpa [pH] using true_hor_det_nonzero (by norm_num:0<(1:ℝ)) (param_charge_pos q) (param_temp_pos q)
    (by norm_num:0<(2:ℂ).re) (by norm_num:(4:ℝ)≠0)
theorem pH_radial:RA (fun t:ℝ=>fun _:ParamQ=>((1+t:ℝ):ℂ)):=by
  exact ((RA.num 1).add RA.radial).congr fun t _=>by push_cast;rfl
theorem pH_b(i:N):RA (fun (t:ℝ) (q:ParamQ)=>((bPoly (paramQ q) (1+t) i:ℝ):ℂ)):=by
  have C:RA (fun (_:ℝ) (q:ParamQ)=>(paramQ q i:ℂ)):=RA.const _ (Complex.continuous_ofReal.comp (param_q_cont i))
  simpa [bPoly,Moduli.STU.B] using (pH_radial.pow 2).add C
theorem pH_b0(i:N)(q:ParamQ):((bPoly (paramQ q) (1+0) i:ℝ):ℂ)≠0:=by
  simpa using ofReal_ne_zero.mpr (Bpos (by norm_num:0<(1:ℝ)) (param_charge_pos q) i).ne'
theorem pH_p:RA (fun (t:ℝ) (q:ParamQ)=>((pPoly (paramQ q) (1+t):ℝ):ℂ)):=by
  simpa [pPoly,Moduli.STU.P,bPoly] using ((pH_b 0).mul (pH_b 1)).mul (pH_b 2)
theorem pH_m:RA (fun (_:ℝ) (q:ParamQ)=>(horizonM (paramQ q) 1:ℂ)):=RA.const _ (Complex.continuous_ofReal.comp param_m_cont)
theorem pH_A:RA (fun (t:ℝ) (q:ParamQ)=>((horizonA (paramQ q) 1 (1+t):ℝ):ℂ)):=by
  have QS:RA (fun (_:ℝ) (q:ParamQ)=>(qSum (paramQ q):ℂ)):=by
    have C (i:N):=param_q_cont i
    apply RA.const
    unfold qSum
    fun_prop
  have QP:RA (fun (_:ℝ) (q:ParamQ)=>(qPair (paramQ q):ℂ)):=by
    have C (i:N):=param_q_cont i
    apply RA.const
    unfold qPair
    fun_prop
  have R:=pH_radial
  have Z:= (R.add (RA.num 1)).mul (((((R.pow 4).add (R.pow 2)).add (RA.num 1)).add (QS.mul ((R.pow 2).add (RA.num 1)))).add QP |>.sub pH_m)
  simpa [horizonA] using Z
theorem param_hor_analytic:ParamHorAnalytic pH:=by
  have A:=pH_A
  have C:=pH_p
  have B (i:N):=pH_b i
  have B0 (i:N)(q:ParamQ):=((pH_b0 i q))
  have R:=pH_radial
  have W (i:N):RA (fun (t:ℝ) (q:ParamQ)=>(w (paramQ q) (1+t) i:ℂ)):=by
    simpa [w,bPoly] using (B i).inv (B0 i)
  have CS:RA (fun (t:ℝ) (q:ParamQ)=>(c (paramQ q) (1+t):ℂ)):=by simpa [c] using ((W 0).add (W 1)).add (W 2)
  have PD:RA (fun (t:ℝ) (q:ParamQ)=>(PD (paramQ q) (1+t):ℂ)):=by simpa [Moduli.STU.PD] using (((RA.num 2).mul R).mul C).mul CS
  have DD0:RA (fun (t:ℝ) (q:ParamQ)=>(DD (paramQ q) (horizonM (paramQ q) 1) (1+t):ℂ)):=by
    simpa [Moduli.STU.DD] using ((RA.num 2).mul R).mul ((C.mul CS).sub pH_m)
  have A0 (q:ParamQ):((horizonA (paramQ q) 1 (1+0):ℝ):ℂ)≠0:=pH_A0 q
  have C0 (q:ParamQ):((pPoly (paramQ q) (1+0):ℝ):ℂ)≠0:=pH_C0 q
  have aa:=DD0.div A A0
  have l:RA (fun (t:ℝ) (q:ParamQ)=>((DD (paramQ q) (horizonM (paramQ q) 1) (1+t)/horizonA (paramQ q) 1 (1+t)-t/(1+t):ℝ):ℂ)):=by
    simpa using aa.sub (RA.radial.div R (by intro q;norm_num))
  refine ⟨A,C,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [pH,physicalHor] using ((R.pow 2).mul C).div A A0
  · simpa [pH,physicalHor] using aa
  · simpa [pH,physicalHor] using PD.div C C0
  · simpa [pH,physicalHor,WD] using (R.mul CS).div (RA.num 3) (by intro q;norm_num)
  · intro i
    simpa [pH,physicalHor,XD] using ((RA.num 2).mul R).mul ((CS.div (RA.num 3) (by intro q;norm_num)).sub (W i))
  · intro i
    have H:=param_m_cont
    have C:=param_q_cont i
    apply RA.const
    change Continuous (fun q:ParamQ=>-2*(sqrt (horizonM (paramQ q) 1*paramQ q i):ℂ))
    fun_prop
  · intro i
    simpa [pH,physicalHor,yRat] using (RA.num 1).div ((B i).pow 2) (fun q=>pow_ne_zero _ (B0 i q))
  · intro i
    simpa [pH,physicalHor,uRat] using ((RA.num 4).mul (B i)).div C C0
  · simpa [pH,physicalHor,add_sub_cancel_left] using l
  · intro i
    simpa [pH,physicalHor,add_sub_cancel_left] using l.sub ((((RA.num 4).mul R).mul RA.radial).div (B i) (B0 i))
#print axioms param_hor_analytic
end AdS5CFT4.Gauge.STULongDual
