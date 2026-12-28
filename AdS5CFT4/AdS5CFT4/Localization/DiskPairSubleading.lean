import AdS5CFT4.Localization.DiskPairMoment
/-! # First finite-distance correction of the literal BF two-disk exchange
The normalized leading kernel was already integrated on the whole
genuine pair of disk charts. Its first difference quotient at inverse
squared separation zero has an exact cancellation-free expression,
uniformly dominated on that same finite measure. The true mean of
the separation F is independently measured in DiskPairMoment.
This proves the first d⁻⁶ coefficient, rather than only a formal
Taylor expansion at each fixed point. It is a selected BF scalar
exchange correction, not an all-field supergravity sum.
-/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DiskPairSubleading
open DiskPairKernel DiskPairFarLimit DiskPairMoment
def crossGap(R T:ℝ)(p:Pair):ℝ:= (Fpair R T p)^2-(2*p.1.1*p.2.1)^2
def D(R T e:ℝ)(p:Pair):ℝ:=dbar R T p.1.1 p.2.1 p.1.2 p.2.2 e
def c(R T:ℝ):ℝ:=R*T/(2*π^2)
theorem D_eq(R T e:ℝ)(p:Pair):D R T e p=1+2*e^2*Fpair R T p+e^4*crossGap R T p:=by
  unfold D dbar ebar bbar crossGap Fpair;ring
theorem D_bound(R T e:ℝ)(p:Pair):1≤D R T e p:=dbar_bound _ _ _ _ _ _ _
theorem gap_nonneg(R T:ℝ)(p:Pair):0≤crossGap R T p:=by
  have H:0≤planeSq R T p.1.1 p.2.1 p.1.2 p.2.2:=by unfold planeSq;positivity
  have A:0≤Fpair R T p-2*p.1.1*p.2.1:=by unfold Fpair F;nlinarith [sq_nonneg (p.1.1-p.2.1)]
  have B:0≤Fpair R T p+2*p.1.1*p.2.1:=by unfold Fpair F;nlinarith [sq_nonneg (p.1.1+p.2.1)]
  unfold crossGap
  nlinarith only [mul_nonneg A B]
def corrected(R T e:ℝ)(p:Pair):ℝ:=
  -c R T*((Fpair R T p+e^2*crossGap R T p)/(D R T e p*sqrt (D R T e p))+
    (2*Fpair R T p+e^2*crossGap R T p)/(sqrt (D R T e p)*(sqrt (D R T e p)+1)))
theorem difference_exact {R T e:ℝ}(E:0<e)(p:Pair):
    (density R T e p-c R T)/e^2=corrected R T e p:=by
  let F:=Fpair R T p
  let H:=crossGap R T p
  let d:=D R T e p
  let s:=sqrt d
  have P:0<d:=(by norm_num : (0:ℝ)<1).trans_le (D_bound R T e p)
  have Q:0<s:=sqrt_pos.2 P
  have X:d=1+2*e^2*F+e^4*H:=D_eq R T e p
  have Y:s^2=d:=sq_sqrt P.le
  have A:(1+e^2*F)/(d*s)-1=((1+e^2*F)-d)/(d*s)+(1/s-1):=by
    field_simp [P.ne',Q.ne'] <;>ring
  have B:(1+e^2*F)-d=-(e^2)*(F+e^2*H):=by rw [X];ring
  have J:(1-s)*(s+1)=-(e^2)*(2*F+e^2*H):=by nlinarith only [X,Y]
  have K:1/s-1=-(e^2)*(2*F+e^2*H)/(s*(s+1)):=by
    calc _=(1-s)/s:=by field_simp [Q.ne'] <;>ring
         _=((1-s)*(s+1))/(s*(s+1)):=by field_simp [Q.ne',show s+1≠0 by positivity] <;>ring
         _=_:=by rw [J]
  change (c R T*(1+e^2*F)/(d*s)-c R T)/e^2=
    -c R T*((F+e^2*H)/(d*s)+(2*F+e^2*H)/(s*(s+1)))
  calc _=c R T*((1+e^2*F)/(d*s)-1)/e^2:=by ring
       _=_:=by rw [A,B,K];field_simp [E.ne',P.ne',Q.ne',show s+1≠0 by positivity] <;>ring
theorem zero_value(R T:ℝ)(p:Pair):corrected R T 0 p= -2*c R T*Fpair R T p:=by
  simp [corrected,D,dbar,ebar,bbar]
  ring
theorem zero_cont(R T:ℝ)(p:Pair):ContinuousAt (fun e ↦corrected R T e p) 0:=by
  unfold corrected D dbar ebar bbar
  fun_prop (disch:=norm_num)
theorem corrected_meas(R T e:ℝ):Measurable (corrected R T e):=by
  unfold corrected D dbar ebar bbar crossGap Fpair F planeSq x y radius
  fun_prop
theorem corrected_bound {R T e:ℝ}(R0:0<R)(T0:0<T)(E:e∈Icc (0:ℝ) 1){p:Pair}
    (P:p∈region R ×ˢ region T):
    |corrected R T e p|≤c R T*(3*(2*(R^2+T^2))+2*(2*(R^2+T^2))^2):=by
  let M:=2*(R^2+T^2)
  have F:0≤Fpair R T p ∧ Fpair R T p≤M:=F_bound R0 T0 P.1.1 P.2.1
  have H:0≤crossGap R T p:=gap_nonneg R T p
  have H1:crossGap R T p≤M^2:=by
    unfold crossGap
    nlinarith only [pow_le_pow_left₀ F.1 F.2 2,sq_nonneg (2*p.1.1*p.2.1)]
  have Z:0≤c R T:=by unfold c;positivity
  have E2:e^2≤1:=pow_le_one₀ E.1 E.2
  have D0:=D_bound R T e p
  have S0:=one_le_sqrt.2 D0
  have S1:1≤D R T e p*sqrt (D R T e p):=one_le_mul_of_one_le_of_one_le D0 S0
  have S2:1≤sqrt (D R T e p)*(sqrt (D R T e p)+1):=one_le_mul_of_one_le_of_one_le S0 (by linarith)
  have A:0≤Fpair R T p+e^2*crossGap R T p:=by exact add_nonneg F.1 (mul_nonneg (sq_nonneg e) H)
  have B:0≤2*Fpair R T p+e^2*crossGap R T p:=by exact add_nonneg (mul_nonneg (by norm_num) F.1) (mul_nonneg (sq_nonneg e) H)
  unfold corrected
  have DN:0≤D R T e p*sqrt (D R T e p):=by linarith
  have SN:0≤sqrt (D R T e p)*(sqrt (D R T e p)+1):=by linarith
  rw [abs_mul,abs_neg,abs_of_nonneg Z,abs_of_nonneg (add_nonneg (div_nonneg A DN) (div_nonneg B SN))]
  apply mul_le_mul_of_nonneg_left _ Z
  have J:=div_le_self A S1
  have K:=div_le_self B S2
  have L:e^2*crossGap R T p≤M^2:=(mul_le_mul_of_nonneg_right E2 H).trans (by simpa using H1)
  change _≤3*M+2*M^2
  linarith only [J,K,L,F.2]
theorem corrected_limit {R T:ℝ}(R0:0<R)(T0:0<T):
    Tendsto (fun e ↦∫p,corrected R T e p ∂pair R T) (𝓝[>] (0:ℝ))
      (𝓝 (-4*R^2*T^2*(R^2+T^2))):=by
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=pair R T) (l:=𝓝[>] (0:ℝ))
    (F:=fun e p ↦corrected R T e p) (f:=fun p ↦-2*c R T*Fpair R T p)
    (fun _ ↦c R T*(3*(2*(R^2+T^2))+2*(2*(R^2+T^2))^2))
    (Eventually.of_forall (fun e ↦(corrected_meas R T e).aestronglyMeasurable)) ?_ (integrable_const _) ?_
  · rw [integral_const_mul,F_moment R0 T0] at H
    have E:-2*c R T*((R^2+T^2)*(2*π*R*(2*π*T)))=-4*R^2*T^2*(R^2+T^2):=by unfold c;field_simp [pi_ne_zero] <;>ring
    rwa [E] at H
  · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e E U
    filter_upwards [pair_mem R T] with p P
    rw [Real.norm_eq_abs]
    exact corrected_bound R0 T0 ⟨E.out.le,U.le⟩ P
  · filter_upwards with p
    simpa only [zero_value] using (zero_cont R T p).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem true_subleading {R T:ℝ}(R0:0<R)(T0:0<T):
    Tendsto (fun e ↦(scaledIntegral R T e-2*R^2*T^2)/e^2) (𝓝[>] (0:ℝ))
      (𝓝 (-4*R^2*T^2*(R^2+T^2))):=by
  apply (corrected_limit R0 T0).congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  have C:(∫p:Pair,c R T ∂pair R T)=2*R^2*T^2:=by
    rw [integral_const,smul_eq_mul,pair_mass R0.le T0.le]
    unfold c;field_simp [pi_ne_zero] <;>ring
  unfold scaledIntegral
  rw [←C,←integral_sub (density_i R0 T0 e) (integrable_const _),←integral_div]
  apply integral_congr_ae
  filter_upwards with p
  exact (difference_exact E.out p).symm
#print axioms difference_exact
#print axioms true_subleading
end AdS5CFT4.Localization.DiskPairSubleading
