import AdS5CFT4.Gauge.ChaosShootHorizon
/-! # Both logarithmic boundary shoots solve the physical resolved equation -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Real Complex Set Filter Rad Euler
open AdS5CFT4.Gauge.BulkSound (S xM extn ext_cont ext_val f)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open scoped Topology
def Uwave (p:Param) (src:ℂ) (V:X) (u:ℝ):ℂ × ℂ:=
  (UY p src u (Real.log u) (extn V.1 (2*u)) (extn V.2 (2*u)), UZ p src u (Real.log u) (extn V.1 (2*u)))
theorem umatch (p:Param) (src:ℂ) (V:X):Uwave p src V (1/2)=ustate p src V mid:=by
  have v(F:AdS5CFT4.Gauge.BulkSound.S):extn F 1=F mid:=ext_val _ mid
  have h:ur mid=1/2:=by norm_num [ur,mid]
  norm_num [Uwave,ustate,v,h]
theorem UV_D (p:Param) {u:ℝ} (hu:0<u):
   HasDerivAt (fun t:ℝ=>PY p t (Real.log t)) (PYd p u (Real.log u)) u ∧
   HasDerivAt (fun t:ℝ=>PZ p t (Real.log t)) (PZd p u (Real.log u)) u:=by
  have U:HasDerivAt (fun t:ℝ=>(t:ℂ)) (1:ℂ) u:=(hasDerivAt_id' u).ofReal_comp
  have L:= (Real.hasDerivAt_log hu.ne').ofReal_comp
  constructor
  · apply (((U.const_mul (R.eval p 0 uvA)).const_add 1).add (((U.pow 2).const_mul (R.eval p 0 logY)).mul L)).congr_deriv
    unfold PYd pyd;simp only [Pi.pow_apply];push_cast;field_simp [ofReal_ne_zero.mpr hu.ne'] <;> ring
  · apply (((U.const_mul (R.eval p 0 uvC)).mul L).add (((U.pow 2).const_mul (R.eval p 0 logZ)).mul L)).congr_deriv
    unfold PZd pzd;simp only [Pi.pow_apply];push_cast;field_simp [ofReal_ne_zero.mpr hu.ne'] <;> ring
theorem UV_yD {p:Param} {src:ℂ} {V:X} {u:ℝ} (hu:0<u) {y z:ℂ}
    (Y:HasDerivAt (fun t:ℝ=>extn V.1 (2*t)) y u) (Z:HasDerivAt (fun t:ℝ=>extn V.2 (2*t)) z u):
    HasDerivAt (Uwave p src V) (src*PYd p u (Real.log u)+2*(u:ℂ)*(extn V.2 (2*u)+R.eval p 0 uvB*extn V.1 (2*u)/2)+(u:ℂ)^2*(z+R.eval p 0 uvB*y/2),
    src*PZd p u (Real.log u)+extn V.1 (2*u)+(u:ℂ)*y) u:=by
  have U:HasDerivAt (fun t:ℝ=>(t:ℂ)) (1:ℂ) u:=(hasDerivAt_id' u).ofReal_comp
  obtain ⟨P,Q⟩:=UV_D p hu
  apply (((P.const_mul src).add ((U.pow 2).mul (Z.add ((Y.const_mul (R.eval p 0 uvB)).div_const 2)))).prodMk ((Q.const_mul src).add (U.mul Y))).congr_deriv
  ext1 <;>simp only [Pi.pow_apply,Pi.add_apply,Prod.fst,Prod.snd] <;>ring
attribute [local irreducible] UL
set_option maxHeartbeats 500000 in
theorem u_on_shell {p:Param} (P:Divs p) {V:X} (src vev:ℂ) (L:Law 1 (UG p src vev) V):
    physical p (Uwave p src V) (Ioo (0:ℝ) (1/2)):=by
  intro u hu
  let x:Seg:=⟨2*u,by linarith [hu.1],by linarith [hu.2]⟩
  have t:(x:ℝ)∈Ioo (0:ℝ) 1:=⟨by dsimp [x];linarith [hu.1],by dsimp [x];linarith [hu.2]⟩
  have urx:ur x=u:=by dsimp [x,ur];ring
  have U:uvRad x=(u:ℂ):=by rw [uv_val,urx]
  have uc:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.1.ne'
  have F:f (u:ℂ)≠0:=by unfold f;exact_mod_cast (show 1-u^2≠0 by nlinarith [mul_pos (show 0<1-u by linarith [hu.2]) (show 0<1+u by linarith [hu.1])])
  have std (i:Seg):Standard p (uvRad i):=⟨P.1,by rw [uv_val];exact_mod_cast (show 1+ur i≠0 by linarith [(uv_bounds i).1])⟩
  have hf (i:Seg):1-uvRad i*uvRad i≠0:=by rw [uv_val];exact_mod_cast (show 1-ur i*ur i≠0 by nlinarith [mul_pos (show 0<1-ur i by linarith [(uv_bounds i).2]) (show 0<1+ur i by linarith [(uv_bounds i).1])])
  have M(i:Seg):=uv_safe p (uvRad i) (std i) (hf i)
  have J(i:Seg):=forcing_safe p (uvRad i) (std i) (hf i)
  have K:=((uv_base_safe p 0 ⟨P.1,by norm_num⟩ (by norm_num)).2.1)
  have ec (a:R) (h:∀i:Seg,R.Safe p (uvRad i) a):UL p a x=R.eval p u a:=by rw [UL,R.eval_lift _ _ _ h,U]
  have ea:=ec _ (fun i=>(M i).1);have eb:=ec _ (fun i=>(M i).2.1);have ec':=ec _ (fun i=>(M i).2.2.1);have ed:=ec _ (fun i=>(M i).2.2.2)
  have ez:=ec _ (fun i=>(J i).2.2.1);have ezl:=ec _ (fun i=>(J i).2.2.2);have ey:=ec _ (fun i=>(J i).1);have eyl:=ec _ (fun i=>(J i).2.1)
  have ek:UL p b0 x=R.eval p 0 uvB:=by rw [ec b0 (fun i=>(R.atU_safe ..).2 K),b0,R.atU_val]
  have ev (W:AdS5CFT4.Gauge.BulkSound.S):extn W x=W x:=ext_val _ x
  have lo:logKernel x=(u:ℂ)*(Real.log u:ℂ):=by change ((ur x*Real.log (ur x):ℝ):ℂ)=_;rw [urx];push_cast;rfl
  let yy:= (UG p src vev).forcing+(UG p src vev).a*V.1+(UG p src vev).b*V.2
  let zz:= (UG p src vev).stable+(UG p src vev).c₁*V.1+(UG p src vev).d*V.2
  let dd:=((UG p src vev).at_tip x+(0-(1+1))*V.2 x)/((x:ℝ):ℂ)+zz x
  obtain ⟨dp,dq⟩:=physical_rows L.1 L.2 t
  have Y:HasDerivAt (extn V.1) (yy x) (x:ℝ):=by apply dp.congr_deriv;rw [ev]
  have Z:HasDerivAt (extn V.2) dd (x:ℝ):=by apply dq.congr_deriv;simp only [ev];rfl
  have DU:HasDerivAt (fun a:ℝ=>2*a) (2:ℝ) u:=by simpa using (hasDerivAt_id' u).const_mul 2
  have z1:HasDerivAt (fun a:ℝ=>extn V.1 (2*a)) (2*yy x) u:=by simpa only [Function.comp_def,Complex.real_smul,ofReal_ofNat] using Y.scomp_of_eq u DU (by rfl)
  have z2:HasDerivAt (fun a:ℝ=>extn V.2 (2*a)) (2*dd) u:=by simpa only [Function.comp_def,Complex.real_smul,ofReal_ofNat] using Z.scomp_of_eq u DU (by rfl)
  have Lf:2*yy x=R.eval p u uv.aa*V.1 x+R.eval p u uv.ab*V.2 x+src*(R.eval p u fZ+R.eval p u fZL*((u:ℂ)*(Real.log u:ℂ))):=by
    change 2*((src/2)*((UL p fZ x)+logKernel x*UL p fZL x)+1/2*UL p uv.aa x*V.1 x+1/2*UL p uv.ab x*V.2 x)=_
    rw [ea,eb,ez,ezl,lo];ring
  have Rf:(u:ℂ)*(2*dd)= -2*V.2 x+(u:ℂ)*(R.eval p u uv.ba*V.1 x+R.eval p u uv.bb*V.2 x)+
      src*(R.eval p u fY+R.eval p u fYL*((u:ℂ)*(Real.log u:ℂ)))-src*(R.eval p 0 uvB/2)*(u:ℂ)*(R.eval p u fZ+R.eval p u fZL*((u:ℂ)*(Real.log u:ℂ))):=by
    change (u:ℂ)*(2*((src*((UL p fY x+logKernel x*UL p fYL x)-(1/2*UL p b0 x)*uvRad x*(UL p fZ x+logKernel x*UL p fZL x))+(0-(1+1))*V.2 x)/((2*u:ℝ):ℂ)+(0+1/2*UL p uv.ba x*V.1 x+1/2*UL p uv.bb x*V.2 x)))=_
    rw [ec',ed,ey,eyl,ez,ezl,ek,U,lo];push_cast;field_simp [uc];ring
  have h:Standard p (u:ℂ):=U ▸ std x
  have n:1-(u:ℂ)*(u:ℂ)≠0:=U ▸ hf x
  have raw:=uv_raw p h n uc src (Real.log u) (V.1 x) (V.2 x) (2*yy x) (2*dd) Lf Rf
  apply (UV_yD hu.1 z1 z2).congr_deriv
  ext1 <;>simp only [slope,Uwave,Prod.fst,Prod.snd] <;>rw [show 2*u=(x:ℝ) from rfl,ev,ev]
  · apply (eq_div_iff F).mpr;rw [mul_comm];exact raw.1
  · apply (eq_div_iff F).mpr;rw [mul_comm];exact raw.2
#print axioms u_on_shell
end AdS5CFT4.Gauge.Chaos.Detune.Code
