import AdS5CFT4.Gauge.ChaosDetuneShoot
/-! # The incoming resolved shoot is a physical horizon solution
The two continuous compact functions are differentiated, transformed back
to (Y,Z), and tested in the original coefficient matrix. The value at the
horizon is the regular eigendirection even when e≠0. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Real Complex Set Filter Rad Euler
open AdS5CFT4.Gauge.BulkSound (S xM extn ext_cont ext_val f)
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open scoped Topology
def slope (p:Param) (u:ℂ) (w:ℂ × ℂ):ℂ × ℂ:=
 ((A p.1 p.2 u*w.1+B p.1 u*w.2)/f u,(C p.1 p.2 u*w.1+D p.1 p.2 u*w.2)/f u)
def physical (p:Param) (w:ℝ→ℂ × ℂ) (I:Set ℝ):Prop:=∀u∈I,HasDerivAt w (slope p u (w u)) u
def Hwave (p:Param) (V:X) (u:ℝ):ℂ × ℂ:=(hY p (extn V.1 (2*(1-u))) (extn V.2 (2*(1-u))),
  hZ p (extn V.1 (2*(1-u))) (extn V.2 (2*(1-u))))
theorem Hclosed (p:Param) (V:X):Continuous (Hwave p V):=by
  have a:=ext_cont V.1;have b:=ext_cont V.2;unfold Hwave hZ hY;fun_prop
theorem hmatch (p:Param) (V:X):Hwave p V (1/2)=hstate p V mid:=by
  have a(F:AdS5CFT4.Gauge.BulkSound.S):extn F 1=F mid:=ext_val _ mid
  norm_num [Hwave,hstate,a]
theorem Htip (p:Param) (V:X):Hwave p V 1=hstate p V AdS5CFT4.Gauge.VectorShear.zero:=by
  have a(F:AdS5CFT4.Gauge.BulkSound.S):extn F 0=F AdS5CFT4.Gauge.VectorShear.zero:=by
    have h:=ext_val F AdS5CFT4.Gauge.VectorShear.zero
    exact h
  simp [Hwave,hstate,a]
theorem h_diff {p:Param} (P:Divs p) {f:R} (H:∀x:Seg,R.Safe p (hrRad x) f) (h:R.Safe p 1 f) (x:Seg):
    ((x:ℝ):ℂ)*HL p f x =R.eval p (hrRad x) f-R.eval p 1 f:=by
  have T:=R.dd_val f p (hrRad x) 1 (H x) h
  change ((x:ℝ):ℂ)*((-1/2:ℂ)*R.lift hrRad p (R.dd 1 f) x)=_
  rw [R.eval_lift _ _ _ (fun x=>R.dd_safe f p _ _ (H x) h),T,hr_val];unfold hr ur;push_cast;ring
attribute [local irreducible] HL
set_option maxHeartbeats 400000 in
theorem h_on_shell {p:Param} (P:Divs p) {V:X} (L:Law 0 (HG p) V):physical p (Hwave p V) (Ioo (1/2:ℝ) 1):=by
  intro u hu
  let x:Seg:=⟨2*(1-u),by linarith [hu.2],by linarith [hu.1]⟩
  have t:(x:ℝ)∈Ioo (0:ℝ) 1:=⟨by dsimp [x];linarith [hu.2],by dsimp [x];linarith [hu.1]⟩
  have U:hrRad x=(u:ℂ):=by rw [hr_val];unfold hr ur;dsimp [x];push_cast;ring
  have N:1+(u:ℂ)≠0:=by exact_mod_cast (show 1+u≠0 by linarith [hu.1])
  have F:f (u:ℂ)≠0:=by unfold f;exact_mod_cast (show 1-u^2≠0 by nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0<1+u by linarith [hu.1])])
  have ev (W:AdS5CFT4.Gauge.BulkSound.S):extn W x=W x:=ext_val W x
  have T:=hor_safe p 1 P (by norm_num) one_ne_zero
  have J(z:Seg):=hor_safe p (hrRad z) P (by rw [hr_val];exact_mod_cast (show 1+hr z≠0 by linarith [(hr_bounds z).1])) (by rw [hr_val];exact_mod_cast (show hr z≠0 by linarith [(hr_bounds z).1]))
  obtain ⟨aa,ab,ba,bb⟩:=tip_matrix p P
  have d1:=h_diff P (fun z=>(J z).1) T.1 x;have d2:=h_diff P (fun z=>(J z).2.1) T.2.1 x
  have d3:=h_diff P (fun z=>(J z).2.2.1) T.2.2.1 x;have d4:=h_diff P (fun z=>(J z).2.2.2) T.2.2.2 x
  rw [U,aa,sub_zero] at d1;rw [U,ab,sub_zero] at d2;rw [U,ba,sub_zero] at d3;rw [U,bb] at d4
  let y:=HL p hor.aa x*V.1 x+HL p hor.ab x*V.2 x
  let z:=((lam p.1 p.2-1)*V.2 x)/((x:ℝ):ℂ)+HL p hor.ba x*V.1 x+HL p hor.bb x*V.2 x
  have n:((x:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr t.1.ne'
  obtain ⟨dp,dq⟩:=physical_rows L.1 L.2 t
  have yD:HasDerivAt (extn V.1) y (x:ℝ):=by
    apply dp.congr_deriv
    change extn ((0:AdS5CFT4.Gauge.BulkSound.S)+HL p hor.aa*V.1+HL p hor.ab*V.2) (x:ℝ)=y
    rw [ev];simp [y]
  have zD:HasDerivAt (extn V.2) z (x:ℝ):=by
    apply dq.congr_deriv
    simp only [ev,HG,ContinuousMap.zero_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,Nat.cast_zero,zero_add]
    unfold z;ring
  have P1:((x:ℝ):ℂ)*y=R.eval p u hor.aa*V.1 x+R.eval p u hor.ab*V.2 x:=by unfold y;linear_combination d1*V.1 x+d2*V.2 x
  have P2:((x:ℝ):ℂ)*z=R.eval p u hor.ba*V.1 x+R.eval p u hor.bb*V.2 x:=by unfold z;field_simp [n];linear_combination (V.1 x)*d3+(V.2 x)*d4
  have raw:=horizon_raw p (x:=((x:ℝ):ℂ)) (u:=(u:ℂ)) (by dsimp [x];push_cast;ring) N _ _ _ _ P1 P2
  have DU:HasDerivAt (fun a:ℝ=>2*(1-a)) (-2:ℝ) u:=by convert (((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).const_mul 2) using 1 <;>ring
  have YD:HasDerivAt (fun b:ℝ=>hY p (extn V.1 b) (extn V.2 b)) (hY p y z) (x:ℝ):=yD.add (zD.const_mul _)
  have ZD:HasDerivAt (fun b:ℝ=>hZ p (extn V.1 b) (extn V.2 b)) (hZ p y z) (x:ℝ):=(YD.const_mul _).add zD
  apply ((YD.scomp_of_eq u DU (by rfl)).prodMk (ZD.scomp_of_eq u DU (by rfl))).congr_deriv
  ext1 <;>simp only [slope,Hwave,Prod.fst,Prod.snd] <;>rw [show 2*(1-u)=(x:ℝ) from rfl,ev,ev]
  · exact (eq_div_iff F).mpr (by rw [mul_comm];simpa [Complex.real_smul] using raw.1)
  · exact (eq_div_iff F).mpr (by rw [mul_comm];simpa [Complex.real_smul] using raw.2)
#print axioms h_on_shell
end AdS5CFT4.Gauge.Chaos.Detune.Code
