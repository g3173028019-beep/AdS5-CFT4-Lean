import AdS5CFT4.Gauge.STULongParamHorizonSource
/-! Uniform analytic actual inverse-radius coefficients at
the singular UV endpoint of the same unequal-charge family.
Unlike the selected horizon, the entire exact UV residue
is independent of the charge parameter. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.UniformRadial
def pUVJ(t:ℝ)(q:ParamQ):HorCoeff:=physicalUV (paramQ q) (horizonM (paramQ q) 1) t
def pUVA(t:ℝ)(q:ParamQ):ℂ:=aHatUV (paramQ q) (horizonM (paramQ q) 1) t
def pUVG(t:ℝ)(q:ParamQ):ℂ:=gHatUV (paramQ q) t
theorem pUV_A0(q:ParamQ):(pUVJ 0 q).A≠0:=by simp [pUVJ,physical_uv_zero]
theorem pUV_C0(q:ParamQ):(pUVJ 0 q).C≠0:=by simp [pUVJ,physical_uv_zero]
theorem pUV_det0(q:ParamQ):horDet (pUVJ 0 q) 2 (I*4)≠0:=by
  norm_num [pUVJ,physical_uv_zero,horDet,mul_pow,I_sq]
theorem param_uv_analytic:
    ParamHorAnalytic pUVJ∧RA pUVA∧RA pUVG:=by
  let T:RA (fun t:ℝ=>fun _:ParamQ=>(t:ℂ)):=RA.radial
  have Q (i:N):RA (fun (_:ℝ) (q:ParamQ)=>(paramQ q i:ℂ)):=RA.const _ (Complex.continuous_ofReal.comp (param_q_cont i))
  have B (i:N):RA (fun t q=>(bUV (paramQ q) t i:ℂ)):=by simpa [bUV] using (RAn 1).add ((Q i).mul (T.pow 2))
  have B0 (i:N)(q:ParamQ):(bUV (paramQ q) 0 i:ℂ)≠0:=by simp [bUV]
  have C:RA (fun t q=>(pUV (paramQ q) t:ℂ)):=by simpa [pUV] using ((B 0).mul (B 1)).mul (B 2)
  have C0 (q:ParamQ):(pUV (paramQ q) 0:ℂ)≠0:=by simp [pUV,bUV]
  have A:RA (fun t q=>(aUV (paramQ q) (horizonM (paramQ q) 1) t:ℂ)):=by
    simpa [aUV] using C.sub (pH_m.mul (T.pow 4))
  have A0 (q:ParamQ):(aUV (paramQ q) (horizonM (paramQ q) 1) 0:ℂ)≠0:=by simp [aUV,pUV,bUV]
  have W (i:N):RA (fun t q=>((1/bUV (paramQ q) t i:ℝ):ℂ)):=by
    simpa using (RAn 1).div (B i) (B0 i)
  have CS:RA (fun t q=>(cUV (paramQ q) t:ℂ)):=by simpa [cUV] using ((W 0).add (W 1)).add (W 2)
  have PA:RA (fun t q=>(pairUV (paramQ q) t:ℂ)):=by
    simpa [pairUV] using (((B 0).mul (B 1)).add ((B 0).mul (B 2))).add ((B 1).mul (B 2))
  have α:RA (fun t q=>(αUV (paramQ q) (horizonM (paramQ q) 1) t:ℂ)):=by
    simpa [αUV] using ((RAn 2).mul (PA.sub (pH_m.mul (T.pow 4)))).div A A0
  have γ:RA (fun t q=>(γUV (paramQ q) t:ℂ)):=by simpa [γUV] using ((RAn 2).mul PA).div C C0
  have H3:∀_:ParamQ,(3:ℂ)≠0:=fun _=>by norm_num
  have BP:=CS.div (RAn 3) H3
  have L:=α.sub (RAn 1)
  have Qs:RA (fun (_:ℝ) (q:ParamQ)=>(qSum (paramQ q):ℂ)):=by simpa [qSum] using ((Q 0).add (Q 1)).add (Q 2)
  have Qp:RA (fun (_:ℝ) (q:ParamQ)=>(qPair (paramQ q):ℂ)):=by
    simpa [qPair] using (((Q 0).mul (Q 1)).add ((Q 0).mul (Q 2))).add ((Q 1).mul (Q 2))
  have Qt:RA (fun (_:ℝ) (q:ParamQ)=>(qTriple (paramQ q):ℂ)):=by
    simpa [qTriple] using ((Q 0).mul (Q 1)).mul (Q 2)
  refine ⟨⟨A,C,?_,α,γ,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simpa [pUVJ,physicalUV] using C.div A A0
  · simpa [pUVJ,physicalUV] using BP
  · intro i;simpa [pUVJ,physicalUV] using (RAn 2).mul (BP.sub (W i))
  · intro i
    have H:=param_hor_analytic.q i
    exact H.congr fun t q=>rfl
  · intro i
    simpa [pUVJ,physicalUV] using (RAn 1).div ((B i).pow 2) (fun q=>pow_ne_zero _ (B0 i q))
  · intro i
    simpa [pUVJ,physicalUV] using ((RAn 4).mul (B i)).div C C0
  · simpa [pUVJ,physicalUV] using L
  · intro i
    simpa [pUVJ,physicalUV] using L.sub ((RAn 4).div (B i) (B0 i))
  · change RA (fun t q=>(aHatUV (paramQ q) (horizonM (paramQ q) 1) t:ℂ))
    simpa [aHatUV] using ((((RAn (-2)).mul Qs).add (((RAn 4).mul (pH_m.sub Qp)).mul (T.pow 2))).sub
      (((RAn 6).mul Qt).mul (T.pow 4))).div A A0
  · change RA (fun t q=>(gHatUV (paramQ q) t:ℂ))
    simpa [gHatUV] using ((((RAn (-2)).mul Qs).sub (((RAn 4).mul Qp).mul (T.pow 2))).sub
      (((RAn 6).mul Qt).mul (T.pow 4))).div C C0
#print axioms param_uv_analytic
end AdS5CFT4.Gauge.STULongDual
