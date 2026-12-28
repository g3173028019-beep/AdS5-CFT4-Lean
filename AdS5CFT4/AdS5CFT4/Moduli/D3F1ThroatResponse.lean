import Mathlib
/-! Fixed background F1 along an isolated D3-center ray. One small brane-parallel transverse coordinate. After Euclidean Fourier transform q=ω², the original quadratic NG density divided by T_F/2 is q y²+y'²/H. True positive singular H=Q/r⁴+g, where g is the bounded nonnegative warp contribution from other separated sources and the constant. No claim of real-time analytic continuation. -/
noncomputable section
namespace AdS5CFT4.Moduli.F1ThroatResponse
open Real Set MeasureTheory Filter
open scoped Interval Topology Matrix

def induced (h e p d:ℝ):Matrix (Fin 2) (Fin 2) ℝ :=
 !![(-1+e^2*p^2)/sqrt h,e^2*p*d/sqrt h;e^2*p*d/sqrt h,sqrt h+e^2*d^2/sqrt h]
lemma actual_det {h:ℝ}(hp:0<h)(e p d:ℝ):
 -(induced h e p d).det=1+e^2*(d^2/h-p^2):=by
 rw [induced,Matrix.det_fin_two]
 simp
 have S:=sq_sqrt hp.le
 field_simp [hp.ne',(sqrt_pos.2 hp).ne']
 rw [S];ring

def h0 (Q r:ℝ):ℝ:=Q/r^4
def warp (Q:ℝ)(g:ℝ→ℝ)(r:ℝ):ℝ:=h0 Q r+g r
def den (b R:ℝ):ℝ:=(1+b/R)*exp (-(b/R))
def u (b R r:ℝ):ℝ:=(1+b/r)*exp (-(b/r))/den b R
def f (q b R r:ℝ):ℝ:=q*r*exp (-(b/r))/den b R
lemma den_pos {b R:ℝ}(bp:0≤b)(Rp:0<R):0<den b R:=by unfold den;positivity
lemma ratio_jet (b:ℝ){r:ℝ}(rp:0<r):HasDerivAt (fun x:ℝ=>b/x) (-b/r^2) r:=by
 apply ((hasDerivAt_const r b).div (hasDerivAt_id r) rp.ne').congr_deriv
 simp <;> ring
lemma u_jet {q b R Q r:ℝ}(Qp:0<Q)(bp:0≤b)(Rp:0<R)(rp:0<r)(b2:b^2=q*Q):
 HasDerivAt (u b R) (h0 Q r*f q b R r) r:=by
 have D:=ratio_jet b rp
 have J:=((D.const_add 1).mul D.neg.exp).div_const (den b R)
 apply J.congr_deriv
 simp only [h0,f,Pi.neg_apply]
 field_simp [Qp.ne',rp.ne',(den_pos bp Rp).ne'] <;> nlinarith only [b2]
lemma f_jet (q b R:ℝ){r:ℝ}(rp:0<r):HasDerivAt (f q b R) (q*u b R r) r:=by
 have J:=(((hasDerivAt_id r).const_mul q).mul (ratio_jet b rp).neg.exp).div_const (den b R)
 apply J.congr_deriv
 unfold u
 simp only [Pi.neg_apply,id_eq]
 field_simp [rp.ne'] <;>ring
lemma u_end {b R:ℝ}(bp:0≤b)(Rp:0<R):u b R R=1:=by unfold u; exact div_self (den_pos bp Rp).ne'
lemma f_end (q:ℝ){b R:ℝ}(bp:0≤b)(Rp:0<R):f q b R R=q*R/(1+b/R):=by
 unfold f den
 field_simp [Real.exp_ne_zero,show 1+b/R≠0 by positivity]
lemma f_nonneg {q b R r:ℝ}(qp:0<q)(bp:0≤b)(Rp:0<R)(rp:0<r):0≤f q b R r:=by unfold f; exact div_nonneg (by positivity) (den_pos bp Rp).le
lemma f_le {q b R r:ℝ}(qp:0<q)(bp:0≤b)(Rp:0<R)(rp:0<r)(rR:r≤R):f q b R r≤q*r:=by
 have L:b/R≤b/r:=(div_le_div_iff₀ Rp rp).2 (mul_le_mul_of_nonneg_left rR bp)
 have E:exp (-(b/r))≤exp (-(b/R)):=exp_le_exp.mpr (neg_le_neg L)
 have A:exp (-(b/R))≤den b R:=by
  have B:1≤1+b/R:=by linarith [div_nonneg bp Rp.le]
  simpa [den] using mul_le_mul_of_nonneg_right B (exp_nonneg (-(b/R)))
 unfold f
 exact (div_le_iff₀ (den_pos bp Rp)).2 (mul_le_mul_of_nonneg_left (E.trans A) (by positivity))

structure Shape (e R:ℝ) where
 y : ℝ→ℝ
 d : ℝ→ℝ
 right : y R=1
 bound : ∀r∈Icc e R, 0≤y r ∧ y r≤1
 jet : ∀r∈Icc e R,HasDerivAt y (d r) r
 dc : ContinuousOn d (Icc e R)
lemma Shape.yc {e R:ℝ}(Y:Shape e R):ContinuousOn Y.y (Icc e R):=fun r hr=>(Y.jet r hr).continuousAt.continuousWithinAt
lemma hc (Q e R:ℝ)(ep:0<e):ContinuousOn (h0 Q) (Icc e R):=by
 unfold h0
 exact continuousOn_const.div (continuous_id.pow 4).continuousOn (fun r hr=>by change r^4≠0;exact pow_ne_zero _ (ep.trans_le hr.1).ne')
lemma uc {q b Q e R:ℝ}(Qp:0<Q)(bp:0≤b)(ep:0<e)(Rp:0<R)(b2:b^2=q*Q):ContinuousOn (u b R) (Icc e R):=
 fun r hr=>(u_jet Qp bp Rp (ep.trans_le hr.1) b2).continuousAt.continuousWithinAt
lemma fc (q b e R:ℝ)(ep:0<e):ContinuousOn (f q b R) (Icc e R):=
 fun r hr=>(f_jet q b R (ep.trans_le hr.1)).continuousAt.continuousWithinAt

def pure {q b Q e R:ℝ}(qp:0<q)(Qp:0<Q)(bp:0≤b)(ep:0<e)(Rp:0<R)(eR:e≤R)(b2:b^2=q*Q):Shape e R where
 y:=u b R
 d:=fun r=>h0 Q r*f q b R r
 right:=u_end bp Rp
 jet:=fun r hr=>u_jet Qp bp Rp (ep.trans_le hr.1) b2
 dc:=(hc Q e R ep).mul (fc q b e R ep)
 bound:=by
  have M:MonotoneOn (u b R) (Icc e R):=by
   apply monotoneOn_of_deriv_nonneg (convex_Icc e R) (uc Qp bp ep Rp b2)
   · intro r hr
     have z:=interior_subset hr
     exact (u_jet Qp bp Rp (ep.trans_le z.1) b2).differentiableAt.differentiableWithinAt
   · intro r hr
     have z:=interior_subset hr
     rw [(u_jet Qp bp Rp (ep.trans_le z.1) b2).deriv]
     exact mul_nonneg (by unfold h0;positivity) (f_nonneg qp bp Rp (ep.trans_le z.1))
  intro r hr
  refine ⟨?_,?_⟩
  · unfold u;have D:=den_pos bp Rp; have p:=ep.trans_le hr.1;positivity
  · rw [←u_end bp Rp]
    exact M hr ⟨eR,le_rfl⟩ hr.2

def density (q:ℝ)(H:ℝ→ℝ){e R:ℝ}(Y:Shape e R)(r:ℝ):ℝ:=Y.d r^2/H r+q*Y.y r^2
def energy (q:ℝ)(H:ℝ→ℝ){e R:ℝ}(Y:Shape e R):ℝ:=∫r in e..R,density q H Y r
lemma density_cont (q:ℝ)(H:ℝ→ℝ){e R:ℝ}(Y:Shape e R)(HC:ContinuousOn H (Icc e R))(HP:∀r∈Icc e R,0<H r):ContinuousOn (density q H Y) (Icc e R):=by
 unfold density
 exact ((Y.dc.pow 2).div HC (fun r hr=>(HP r hr).ne')).add ((Y.yc.pow 2).const_mul q)

def cutResponse (q Q:ℝ)(g:ℝ→ℝ)(e R:ℝ):ℝ:=sInf (Set.range (energy (e:=e) (R:=R) q (warp Q g)))
theorem actual_cut_bracket {q b Q e R M:ℝ}(qp:0<q)(Qp:0<Q)(bp:0≤b)(ep:0<e)(eR:e<R)(b2:b^2=q*Q)(M0:0≤M)
 (g:ℝ→ℝ)(gC:ContinuousOn g (Icc e R))(gB:∀r∈Icc e R,0≤g r ∧ g r≤M):
 f q b R R-M*q^2*R^3-2*q*e≤cutResponse q Q g e R ∧ cutResponse q Q g e R≤f q b R R:=by
 have Rp:0<R:=ep.trans eR
 let H:=warp Q g; let F:=f q b R; let U:=u b R
 let Y0:=pure qp Qp bp ep Rp eR.le b2
 have Hc:ContinuousOn H (Icc e R):=(hc Q e R ep).add gC
 have Hp (r:ℝ)(hr:r∈Icc e R):0<H r:=by
  have rp:=ep.trans_le hr.1
  unfold H warp h0; exact add_pos_of_pos_of_nonneg (by positivity) (gB r hr).1
 have Fc:ContinuousOn F (Icc e R):=fc q b e R ep
 have Uc:ContinuousOn U (Icc e R):=uc Qp bp ep Rp b2
 let B:=fun r:ℝ=>h0 Q r*F r^2+q*U r^2
 have Bc:ContinuousOn B (Icc e R):=((hc Q e R ep).mul (Fc.pow 2)).add ((Uc.pow 2).const_mul q)
 have Bint: (∫r in e..R,B r)=F R-F e*U e:=by
  have J (r:ℝ)(hr:r∈Icc e R):HasDerivAt (fun t=>F t*U t) (B r) r:=by
   apply ((f_jet q b R (ep.trans_le hr.1)).mul (u_jet Qp bp Rp (ep.trans_le hr.1) b2)).congr_deriv
   dsimp [B,F,U];ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr=>J r (by simpa [uIcc_of_le eR.le] using hr)) (Bc.intervalIntegrable_of_Icc eR.le)]
  simp [U,u_end bp Rp]
 have Yupper:energy q H Y0≤F R:=by
  have L:=intervalIntegral.integral_mono_on (μ:=volume) eR.le ((density_cont q H Y0 Hc Hp).intervalIntegrable_of_Icc eR.le) (Bc.intervalIntegrable_of_Icc eR.le) (fun r hr=>show density q H Y0 r≤B r from by
   have p:0<r:=ep.trans_le hr.1
   have hg:0≤g r:=(gB r hr).1
   have Z:0≤h0 Q r*(F r)^2*g r:=by unfold h0;positivity
   have W:(h0 Q r*F r)^2/H r≤h0 Q r*F r^2:=(div_le_iff₀ (Hp r hr)).2 (by dsimp [H,warp];nlinarith only [Z])
   dsimp [density,Y0,pure,B,U,F] at W ⊢;linarith only [W])
  rw [Bint] at L
  have eU:0≤F e*U e:=mul_nonneg (f_nonneg qp bp Rp ep) ((Y0.bound e ⟨le_rfl,eR.le⟩).1)
  exact le_trans L (by linarith)
 have Ylower (Y:Shape e R):F R-M*q^2*R^3-2*q*e≤energy q H Y:=by
  let A:=fun r:ℝ=>F r*Y.d r+q*(U r*Y.y r)
  let C:=M*q^2*R^2
  have Ac:ContinuousOn A (Icc e R):=(Fc.mul Y.dc).add ((Uc.mul Y.yc).const_mul q)
  have Aint:(∫r in e..R,A r)=F R-F e*Y.y e:=by
   have J (r:ℝ)(hr:r∈Icc e R):HasDerivAt (fun t=>F t*Y.y t) (A r) r:=by
    apply ((f_jet q b R (ep.trans_le hr.1)).mul (Y.jet r hr)).congr_deriv
    dsimp [A,F,U];ring
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr=>J r (by simpa [uIcc_of_le eR.le] using hr)) (Ac.intervalIntegrable_of_Icc eR.le),Y.right,mul_one]
  have L:=intervalIntegral.integral_mono_on (μ:=volume) eR.le ((((Ac.const_mul 2).sub Bc).sub continuousOn_const).intervalIntegrable_of_Icc eR.le) ((density_cont q H Y Hc Hp).intervalIntegrable_of_Icc eR.le) (fun r hr=>show 2*A r-B r-C≤density q H Y r from by
   have rp:=ep.trans_le hr.1
   have f0:0≤F r:=f_nonneg qp bp Rp rp
   have fR:F r≤q*R:=(f_le qp bp Rp rp hr.2).trans (mul_le_mul_of_nonneg_left hr.2 qp.le)
   have W:g r*F r^2≤C:=calc
    _≤M*F r^2:=mul_le_mul_of_nonneg_right (gB r hr).2 (sq_nonneg _)
    _≤M*(q*R)^2:=mul_le_mul_of_nonneg_left ((sq_le_sq₀ f0 (by positivity)).2 fR) M0
    _=C:=by unfold C;ring
   have J:0≤(Y.d r-H r*F r)^2/H r:=div_nonneg (sq_nonneg _) (Hp r hr).le
   have E:(Y.d r-H r*F r)^2/H r=Y.d r^2/H r-2*F r*Y.d r+H r*F r^2:=by field_simp [(Hp r hr).ne'];ring
   rw [E] at J
   have K:0≤q*(Y.y r-U r)^2:=mul_nonneg qp.le (sq_nonneg _)
   dsimp [A,B,density,H,warp] at J K W ⊢
   nlinarith only [J,K,W])
  have J1:=intervalIntegral.integral_sub (μ:=volume) (((Ac.const_mul 2).sub Bc).intervalIntegrable_of_Icc eR.le) (show IntervalIntegrable (fun _:ℝ=>C) volume e R from continuousOn_const.intervalIntegrable_of_Icc eR.le)
  have J2:=intervalIntegral.integral_sub (μ:=volume) ((Ac.const_mul 2).intervalIntegrable_of_Icc eR.le) (Bc.intervalIntegrable_of_Icc eR.le)
  have T1:(∫ r in e..R,2*A r-B r-C)=(∫ r in e..R,2*A r-B r)-(∫ _r:ℝ in e..R,C):=J1
  have T2:(∫ r in e..R,2*A r-B r)=(∫ r in e..R,2*A r)-(∫ r in e..R,B r):=J2
  change (∫ r in e..R,2*A r-B r-C)≤_ at L
  rw [T1,T2,intervalIntegral.integral_const_mul,Aint,Bint,intervalIntegral.integral_const,smul_eq_mul] at L
  have Ee:F e*Y.y e≤q*e:=calc
   _≤F e*1:=mul_le_mul_of_nonneg_left (Y.bound e ⟨le_rfl,eR.le⟩).2 (f_nonneg qp bp Rp ep)
   _≤q*e:=by simpa using f_le qp bp Rp ep eR.le
  have Eu:0≤F e*U e:=mul_nonneg (f_nonneg qp bp Rp ep) ((Y0.bound e ⟨le_rfl,eR.le⟩).1)
  have CE:0≤C*e:=by unfold C;positivity
  unfold C at L CE
  dsimp [energy,H,F] at L Ee Eu ⊢
  nlinarith only [L,Ee,Eu,CE]
 have Bdd:BddBelow (Set.range (energy (e:=e) (R:=R) q H)):=⟨_,by rintro _ ⟨Y,rfl⟩; exact Ylower Y⟩
 exact ⟨le_csInf ⟨_,⟨Y0,rfl⟩⟩ (by rintro _ ⟨Y,rfl⟩;exact Ylower Y),(csInf_le Bdd ⟨Y0,rfl⟩).trans Yupper⟩

def response (q Q:ℝ)(g:ℝ→ℝ)(R:ℝ):ℝ:=sSup ((fun e=>cutResponse q Q g e R) '' Ioo 0 R)
theorem actual_response_bracket {q b Q R M:ℝ}(qp:0<q)(Qp:0<Q)(bp:0≤b)(Rp:0<R)(b2:b^2=q*Q)(M0:0≤M)(g:ℝ→ℝ)(gC:ContinuousOn g (Icc 0 R))(gB:∀r∈Icc 0 R,0≤g r∧g r≤M):
 f q b R R-M*q^2*R^3≤response q Q g R ∧ response q Q g R≤f q b R R:=by
 let S:=(fun e=>cutResponse q Q g e R) '' Ioo 0 R
 have H (e:ℝ)(he:e∈Ioo 0 R):=actual_cut_bracket qp Qp bp he.1 he.2 b2 M0 g (gC.mono (fun r hr=>⟨he.1.le.trans hr.1,hr.2⟩)) (fun r hr=>gB r ⟨he.1.le.trans hr.1,hr.2⟩)
 have U (x:ℝ)(hx:x∈S):x≤f q b R R:=by obtain ⟨e,he,rfl⟩:=hx;exact (H e he).2
 have B:BddAbove S:=⟨_,U⟩
 have N:S.Nonempty:=⟨_,⟨R/2,⟨by linarith,by linarith⟩,rfl⟩⟩
 refine ⟨?_,csSup_le N U⟩
 by_contra! K
 let e:=min (R/2) ((f q b R R-M*q^2*R^3-response q Q g R)/(4*q))
 have ep:0<e:=lt_min (by positivity) (div_pos (sub_pos.mpr K) (by positivity))
 have eR:e<R:=(min_le_left _ _).trans_lt (by linarith)
 have L:=le_csSup B (show cutResponse q Q g e R∈S from ⟨e,⟨ep,eR⟩,rfl⟩)
 have E:4*q*e≤f q b R R-M*q^2*R^3-response q Q g R:=by
  have J:=(le_div_iff₀ (show 0<4*q by positivity)).1 (min_le_right (R/2) ((f q b R R-M*q^2*R^3-response q Q g R)/(4*q)))
  simpa [e,mul_comm] using J
 have I:=(H e ⟨ep,eR⟩).1
 change cutResponse q Q g e R≤response q Q g R at L
 nlinarith only [L,E,I,mul_pos qp ep]

theorem actual_limit {Q R M:ℝ}(Qp:0<Q)(Rp:0<R)(M0:0≤M)(g:ℝ→ℝ)(gC:ContinuousOn g (Icc 0 R))(gB:∀r∈Icc 0 R,0≤g r∧g r≤M):
 Tendsto (fun w:ℝ=>(w^2*R-response (w^2) Q g R)/w^3) (𝓝[>]0) (𝓝 (sqrt Q)):=by
 let v:=fun w:ℝ=>sqrt Q/(1+w*sqrt Q/R)
 have Z:ContinuousAt v 0:=by
  have H:Continuous (fun w:ℝ=>1+w*sqrt Q/R):=by fun_prop
  exact continuousAt_const.div H.continuousAt (by change 1+(0:ℝ)*sqrt Q/R≠0;norm_num)
 have L:Tendsto v (𝓝[>]0) (𝓝 (sqrt Q)):=by simpa [v] using Z.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
 have T:Tendsto (fun w:ℝ=>v w+M*w*R^3) (𝓝[>]0) (𝓝 (sqrt Q)):=by
  have J:ContinuousAt (fun w:ℝ=>v w+M*w*R^3) 0:=Z.add (by fun_prop)
  simpa [v] using J.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L T
 all_goals
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with w hw
  have wp:0<w:=hw
  have bp:0≤w*sqrt Q:=by positivity
  have b2:(w*sqrt Q)^2=w^2*Q:=by rw [mul_pow,sq_sqrt Qp.le]
  have D:=actual_response_bracket (show 0<w^2 by positivity) Qp bp Rp b2 M0 g gC gB
  rw [f_end _ bp Rp] at D
  have E:(w^2*R-w^2*R/(1+w*sqrt Q/R))/w^3=v w:=by
   unfold v;field_simp [wp.ne',Rp.ne',show 1+w*sqrt Q/R≠0 by positivity] <;>ring
  first
  | rw [←E];exact div_le_div_of_nonneg_right (sub_le_sub_left D.2 _) (by positivity)
  | have I:=div_le_div_of_nonneg_right (sub_le_sub_left D.1 (w^2*R)) (show 0≤w^3 by positivity)
    calc _≤_:=I
         _=v w+M*w*R^3:=by unfold v;field_simp [wp.ne',Rp.ne',show 1+w*sqrt Q/R≠0 by positivity] <;>ring
#print axioms actual_det
#print axioms actual_cut_bracket
#print axioms actual_response_bracket
#print axioms actual_limit
end AdS5CFT4.Moduli.F1ThroatResponse
