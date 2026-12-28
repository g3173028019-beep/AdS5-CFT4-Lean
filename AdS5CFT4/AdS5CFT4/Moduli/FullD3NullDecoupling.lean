import AdS5CFT4.Moduli.FullD3NullImpact
import AdS5CFT4.Moduli.D3BlackDecouplingScale
/-! Fixed physical RR charge nonextremal decoupling. The critical
geometrical-optics orbit lives at r≈sqrt(α′), not at fixed u=r/α′.
This exact scaling distinguishes flat asymptotic high-frequency
capture from the decoupled throat low-energy absorption dictionary. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Null
open Real Filter Set FullBlackD3.Decoupling
open scoped Topology

theorem critS_scale {B C a:ℝ}(Bp:0≤B)(Cp:0<C)(ap:0<a):
    critS (a^2*B) (a^2*C)=a^2*critS B C:=by
  have E:disc (a^2*B) (a^2*C)=a^4*disc B C:=by unfold disc;ring
  have D:= (roots_data Bp Cp).2.2
  unfold critS
  rw [E,sqrt_mul (pow_nonneg ap.le 4),show a^4=(a^2)^2 by ring,sqrt_sq (sq_nonneg _)]
  ring

theorem critR_scale {B C a:ℝ}(Bp:0≤B)(Cp:0<C)(ap:0<a):
    critR (a^2*B) (a^2*C)=sqrt a*critR B C:=by
  unfold critR
  rw [critS_scale Bp Cp ap,sqrt_mul (sq_nonneg _),sqrt_sq ap.le,sqrt_mul ap.le]

theorem potential_scale {B C a r:ℝ}(Cp:0<C)(ap:0<a)(rp:0<r):
    potential (a^2*B) (a^2*C) (sqrt a*r)=potential B C r/a:=by
  rw [potential_exact (by positivity:0<a^2*C) (by positivity:0<sqrt a*r),
    potential_exact Cp rp]
  unfold vX
  rw [mul_pow,sq_sqrt ap.le]
  field_simp [ap.ne',rp.ne',show r^4+C≠0 by positivity]
  <;>ring

theorem vMax_scale {B C a:ℝ}(Bp:0≤B)(Cp:0<C)(ap:0<a):
    vMax (a^2*B) (a^2*C)=vMax B C/a:=by
  unfold vMax
  rw [critR_scale Bp Cp ap,potential_scale Cp ap (critical_admissible Bp Cp).1.1]

theorem bCrit_scale {B C a:ℝ}(Bp:0≤B)(Cp:0<C)(ap:0<a):
    bCrit (a^2*B) (a^2*C)=sqrt a*bCrit B C:=by
  unfold bCrit
  rw [vMax_scale Bp Cp ap,sqrt_div (max_pos Bp Cp).le]
  field_simp [(sqrt_pos.mpr ap).ne',(sqrt_pos.mpr (max_pos Bp Cp)).ne']

def redB(uH a:ℝ):ℝ:=a^2*uH^4
def redR(lam uH a:ℝ):ℝ:=critR (redB uH a) (reducedC lam uH a)
def redImpact(lam uH a:ℝ):ℝ:=bCrit (redB uH a) (reducedC lam uH a)
def physicalR(lam uH a:ℝ):ℝ:=critR ((physicalH uH a)^4) (physicalC lam uH a)
def physicalImpact(lam uH a:ℝ):ℝ:=bCrit ((physicalH uH a)^4) (physicalC lam uH a)

theorem radius_scale_exact {lam a:ℝ}(lp:0<lam)(ap:0<a)(uH:ℝ):
    physicalR lam uH a=sqrt a*redR lam uH a:=by
  unfold physicalR redR physicalC
  rw [show (physicalH uH a)^4=a^2*redB uH a by unfold physicalH redB;ring]
  exact critR_scale (by unfold redB;positivity) (reducedC_pos lp uH a) ap

theorem impact_scale_exact {lam a:ℝ}(lp:0<lam)(ap:0<a)(uH:ℝ):
    physicalImpact lam uH a=sqrt a*redImpact lam uH a:=by
  unfold physicalImpact redImpact physicalC
  rw [show (physicalH uH a)^4=a^2*redB uH a by unfold physicalH redB;ring]
  exact bCrit_scale (by unfold redB;positivity) (reducedC_pos lp uH a) ap

theorem redR_cont {lam:ℝ}(lp:0<lam)(uH:ℝ):Continuous (redR lam uH):=by
  have C:=reducedC_cont lp uH
  unfold redR critR critS disc redB
  fun_prop

theorem redR_zero {lam:ℝ}(lp:0<lam)(uH:ℝ):redR lam uH 0=sqrt (sqrt lam):=by
  unfold redR redB
  rw [C0 lp]
  simp [critR,critS,disc,sqrt_sq lp.le] <;> ring

theorem physical_radius_limit {lam:ℝ}(lp:0<lam)(uH:ℝ):
    Tendsto (fun a:ℝ=>physicalR lam uH a/sqrt a) (𝓝[>]0) (𝓝 (sqrt (sqrt lam))):=by
  have H:=(redR_cont lp uH).continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Ioi 0)
  change Tendsto (redR lam uH) (𝓝[>]0) (𝓝 (redR lam uH 0)) at H
  rw [redR_zero lp] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a ap
  rw [radius_scale_exact lp (show 0<a from ap)]
  field_simp [(sqrt_pos.mpr (show 0<a from ap)).ne']

theorem redImpact_cont_at_zero {lam:ℝ}(lp:0<lam)(uH:ℝ):
    ContinuousAt (redImpact lam uH) 0:=by
  let V:ℝ→ℝ:=fun a=>vX (redB uH a) (reducedC lam uH a) ((redR lam uH a)^2)
  have E:(fun a=>vMax (redB uH a) (reducedC lam uH a))=V:=by
    funext a
    exact potential_exact (reducedC_pos lp uH a) (critical_admissible (by unfold redB;positivity) (reducedC_pos lp uH a)).1.1
  have rp:0<redR lam uH 0:=by rw [redR_zero lp];positivity
  have cp:0<reducedC lam uH 0:=reducedC_pos lp uH 0
  have K:ContinuousAt V 0:=by
    have R:= (redR_cont lp uH).continuousAt (x:=(0:ℝ))
    have C:= (reducedC_cont lp uH).continuousAt (x:=(0:ℝ))
    have B:Continuous (redB uH):=by unfold redB;fun_prop
    unfold V vX
    fun_prop (disch:=positivity [rp,cp])
  have P:0<V 0:=by rw [←E];exact max_pos (by unfold redB;positivity) cp
  have Eq (a:ℝ):vMax (redB uH a) (reducedC lam uH a)=V a:=congrFun E a
  unfold redImpact bCrit
  simp_rw [Eq]
  have W:ContinuousAt (fun a:ℝ=>sqrt (V a)) 0:=
    (Real.continuous_sqrt.continuousAt (x:=V 0)).comp (f:=V) K
  exact continuousAt_const.div W (sqrt_pos.mpr P).ne'

theorem redImpact_zero {lam:ℝ}(lp:0<lam)(uH:ℝ):
    redImpact lam uH 0=sqrt 2*sqrt (sqrt lam):=by
  unfold redImpact redB
  rw [C0 lp,zero_pow (by decide:2≠0),zero_mul]
  have Lp:0<sqrt (sqrt lam):=by positivity
  have E:(sqrt (sqrt lam))^4=lam:=by
    rw [show ∀x:ℝ,x^4=(x^2)^2 by intro x;ring,sq_sqrt (sqrt_nonneg _),sq_sqrt lp.le]
  calc bCrit 0 lam=bCrit 0 ((sqrt (sqrt lam))^4):=by rw [E]
       _=_:=extremal_impact Lp

theorem physical_impact_limit {lam:ℝ}(lp:0<lam)(uH:ℝ):
    Tendsto (fun a:ℝ=>physicalImpact lam uH a/sqrt a) (𝓝[>]0)
      (𝓝 (sqrt 2*sqrt (sqrt lam))):=by
  have H:=(redImpact_cont_at_zero lp uH).continuousWithinAt (s:=Ioi 0)
  change Tendsto (redImpact lam uH) (𝓝[>]0) (𝓝 (redImpact lam uH 0)) at H
  rw [redImpact_zero lp] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a ap
  rw [impact_scale_exact lp (show 0<a from ap)]
  field_simp [(sqrt_pos.mpr (show 0<a from ap)).ne']

theorem leaves_throat {lam:ℝ}(lp:0<lam)(uH:ℝ):
    Tendsto (fun a:ℝ=>physicalR lam uH a/a) (𝓝[>]0) atTop:=by
  have P:0<sqrt (sqrt lam):=by positivity
  have R:=physical_radius_limit lp uH
  have N:Tendsto (fun a:ℝ=>sqrt a) (𝓝[>]0) (𝓝 0):=by
    have H:=Real.continuous_sqrt.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Ioi 0)
    simpa [ContinuousWithinAt] using H
  refine tendsto_atTop.2 fun M=>?_
  let K:=max 1 M
  have Kp:0<K:=zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [R.eventually_const_lt (show sqrt (sqrt lam)/2<sqrt (sqrt lam) by linarith),
    N.eventually_lt_const (show 0<sqrt (sqrt lam)/(2*K) by positivity),self_mem_nhdsWithin] with a A B ap
  have ap':0<a:=ap
  have sp:=sqrt_pos.mpr ap'
  have E:physicalR lam uH a/a=(physicalR lam uH a/sqrt a)/sqrt a:=by
    calc physicalR lam uH a/a=physicalR lam uH a/(sqrt a*sqrt a):=by
            rw [←pow_two,sq_sqrt ap'.le]
         _=_:=by ring
  have V:K*sqrt a<sqrt (sqrt lam)/2:=by
    have J:K*sqrt a<K*(sqrt (sqrt lam)/(2*K)):=mul_lt_mul_of_pos_left B Kp
    have H:K*(sqrt (sqrt lam)/(2*K))=sqrt (sqrt lam)/2:=by field_simp [Kp.ne'] <;>ring
    rwa [H] at J
  calc M≤K:=le_max_right _ _
       _≤(physicalR lam uH a/sqrt a)/sqrt a:=(le_div_iff₀ sp).2 (V.trans A).le
       _=_:=E.symm

#print axioms radius_scale_exact
#print axioms impact_scale_exact
#print axioms physical_radius_limit
#print axioms physical_impact_limit
#print axioms leaves_throat
end AdS5CFT4.Moduli.FullBlackD3.Null
