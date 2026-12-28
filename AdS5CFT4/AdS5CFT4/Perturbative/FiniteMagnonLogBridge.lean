import AdS5CFT4.Perturbative.FiniteMagnonChargeAsymptotic

/-! Actual travelling energy/length coefficient and the logarithmic
normalization. Reuse the exact complementary elliptic K log endpoint
historically proved in StaticMagnonEllipticLog.K_log_limit (same literal
quarter integral); it is an explicit hypothesis here to avoid a
large old post-reset compile closure. No elliptic expansion is assumed
beyond that previously verified one-term limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnonEdge
open Real Set Filter MeasureTheory
open scoped Topology Interval

def K(e:ℝ):ℝ:=∫ q in (0:ℝ)..(Real.pi/2),1/sqrt (cos q^2+e*sin q^2)
def b(v a:ℝ):ℝ:=c v+v^2*a
def eps(v a:ℝ):ℝ:=a/b v a
def hfac(v a:ℝ):ℝ:=sqrt (c v)*sqrt (1-a)/sqrt (b v a)
def totalE(v a:ℝ):ℝ:=
  c v*sqrt (1-a)*(∫ θ in (0:ℝ)..(Real.pi/2),1/Z a (w (c v) θ))
def spinJ(v a:ℝ):ℝ:=totalE v a-measuredE v a

theorem b_pos {v a:ℝ}(V:0<v)(U:v<1)(A:0<a):0<b v a:=by
  have C:0<c v:=(c_data V U).1
  unfold b
  positivity

theorem Z_elliptic {v a:ℝ}(V:0<v)(U:v<1)(A:0<a)(B:a<1)(θ:ℝ):
    Z a (w (c v) θ)=sqrt (b v a)*sqrt (sin θ^2+eps v a*cos θ^2):=by
  have C:0<c v:=(c_data V U).1
  have H:0<b v a:=b_pos V U A
  unfold Z w eps
  rw [←sqrt_mul H.le,mul_pow,sq_sqrt C.le]
  congr 1
  rw [mul_add,show b v a*(a/b v a*cos θ^2)=a*cos θ^2 by field_simp [H.ne'] <;>ring]
  unfold b c
  linear_combination -a*(sin_sq_add_cos_sq θ)

theorem actual_energy_K{v a:ℝ}(V:0<v)(U:v<1)(A:0<a)(B:a<1):
    totalE v a=c v*sqrt (1-a)/sqrt (b v a)*K (eps v a):=by
  have H:0<b v a:=b_pos V U A
  unfold totalE K
  have M:(∫ θ in (0:ℝ)..(Real.pi/2),1/Z a (w (c v) θ))=
      (1/sqrt (b v a))*(∫ q in (0:ℝ)..(Real.pi/2),1/sqrt (cos q^2+eps v a*sin q^2)):=by
    rw [←intervalIntegral.integral_const_mul]
    have E:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2)
      (fun q:ℝ=>(1/sqrt (b v a))*(1/sqrt (cos q^2+eps v a*sin q^2))) (Real.pi/2)
    simp only [sub_self,sub_zero] at E
    rw [←E]
    apply intervalIntegral.integral_congr
    intro θ _
    change 1/Z a (w (c v) θ)=(1/sqrt (b v a))*(1/sqrt (cos (Real.pi/2-θ)^2+eps v a*sin (Real.pi/2-θ)^2))
    simp [cos_pi_div_two_sub,sin_pi_div_two_sub,Z_elliptic V U A B,one_div,mul_inv_rev,mul_comm]
  rw [M];ring

theorem energy_ratio{v a:ℝ}(V:0<v)(U:v<1)(A:0<a)(B:a<1):
    totalE v a/sqrt (c v)=hfac v a*K (eps v a):=by
  have C:0<c v:=(c_data V U).1
  have H:sqrt (b v a)≠0:=sqrt_ne_zero'.mpr (b_pos V U A)
  rw [actual_energy_K V U A B]
  unfold hfac
  field_simp [H,sqrt_ne_zero'.mpr C]
  rw [sq_sqrt C.le]
  ring

theorem hfac_difference{v a:ℝ}(V:0<v)(U:v<1)(A:0<a)(B:a<1):
    hfac v a-1= -a/(b v a*(1+hfac v a)):=by
  have C:0<c v:=(c_data V U).1
  have H:0<b v a:=b_pos V U A
  have F:0<hfac v a:=by unfold hfac;positivity
  apply (eq_div_iff (mul_ne_zero H.ne' (by positivity))).mpr
  have E:(hfac v a)^2=c v*(1-a)/b v a:=by
    unfold hfac
    rw [div_pow,mul_pow,sq_sqrt C.le,sq_sqrt (sub_nonneg.mpr B.le),sq_sqrt H.le]
  have J:b v a*(hfac v a)^2=c v*(1-a):=by rw [E];field_simp [H.ne'] <;>ring
  unfold b c at J ⊢
  linear_combination J

theorem b_limit{v:ℝ}:
    Tendsto (b v) rightZero (𝓝 (c v)):=by
  have H:Continuous (b v):=by unfold b;fun_prop
  simpa [b] using H.continuousAt (x:=0).tendsto.mono_left
    (show rightZero ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)

theorem eps_limit{v:ℝ}(V:0<v)(U:v<1):
    Tendsto (eps v) rightZero rightZero:=by
  have C:0<c v:=(c_data V U).1
  have H:Tendsto (eps v) rightZero (𝓝 0):=by
    have T:=(show Tendsto (fun a:ℝ=>a) rightZero (𝓝 0) from nhdsWithin_le_nhds).div
      b_limit C.ne'
    simp only [zero_div] at T
    exact T.congr (fun x=>rfl)
  refine tendsto_nhdsWithin_iff.mpr ⟨H,?_⟩
  filter_upwards [right_small] with a A
  exact div_pos A.1 (b_pos V U A.1)

theorem hfac_limit{v:ℝ}(V:0<v)(U:v<1):
    Tendsto (hfac v) rightZero (𝓝 1):=by
  have C:0<c v:=(c_data V U).1
  have H:ContinuousAt (hfac v) 0:=by
    unfold hfac b
    have D:Continuous (fun a=>sqrt (c v+v^2*a)):=by fun_prop
    exact (by fun_prop:ContinuousAt (fun a=>sqrt (c v)*sqrt (1-a)) 0).div D.continuousAt
      (by simpa using sqrt_ne_zero'.mpr C)
  have E:=H.tendsto.mono_left (show rightZero ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  simpa [hfac,b,(sqrt_ne_zero'.mpr C)] using E

theorem aK_limit{v:ℝ}(V:0<v)(U:v<1)
    (Klog:Tendsto (fun e=>K e+log e/2) rightZero (𝓝 (log 4))):
    Tendsto (fun a=>a*K (eps v a)) rightZero (𝓝 0):=by
  have C:0<c v:=(c_data V U).1
  have H:Tendsto (fun a:ℝ=>a) rightZero (𝓝 0):=nhdsWithin_le_nhds
  have L:Tendsto (fun e:ℝ=>log e*e) rightZero (𝓝 0):=by
    simpa [rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have M:=(L.comp (eps_limit V U)).mul (b_limit (v:=v))
  have N:Tendsto (fun a=>a*log (eps v a)/2) rightZero (𝓝 0):=by
    simp only [zero_mul] at M
    have T:=M.div_const 2
    simp only [zero_div] at T
    refine T.congr' ?_
    filter_upwards [right_small] with a A
    change log (eps v a)*eps v a*b v a/2=a*log (eps v a)/2
    unfold eps
    field_simp [(b_pos V U A.1).ne'] <;>ring
  have T:=(H.mul (Klog.comp (eps_limit V U))).sub N
  simp only [zero_mul,sub_zero] at T
  exact T.congr (fun a=>by simp [Function.comp_def];ring)

theorem total_energy_log{v:ℝ}(V:0<v)(U:v<1)
    (Klog:Tendsto (fun e=>K e+log e/2) rightZero (𝓝 (log 4))):
    Tendsto (fun a=>totalE v a/sqrt (c v)+log a/2) rightZero
      (𝓝 (log 4+log (c v)/2)):=by
  have C:0<c v:=(c_data V U).1
  have M:=Klog.comp (eps_limit V U)
  have N:=(aK_limit V U Klog).neg.div ((b_limit (v:=v)).mul ((hfac_limit V U).const_add 1))
    (by positivity)
  have L:=((b_limit (v:=v)).log C.ne').div_const 2
  have E:=(M.add N).add L
  simp only [neg_zero,zero_div,add_zero] at E
  refine E.congr' ?_
  filter_upwards [right_small] with a A
  have P:(eps v a)≠0:=(div_pos A.1 (b_pos V U A.1)).ne'
  have B:(b v a)≠0:=(b_pos V U A.1).ne'
  change K (eps v a)+log (eps v a)/2+
    (-(a*K (eps v a)))/(b v a*(1+hfac v a))+log (b v a)/2=
      totalE v a/sqrt (c v)+log a/2
  rw [energy_ratio V U A.1 A.2,show -(a*K (eps v a))/(b v a*(1+hfac v a))=
    (hfac v a-1)*K (eps v a) by rw [hfac_difference V U A.1 A.2];ring]
  unfold eps
  rw [log_div A.1.ne' B]
  ring

#print axioms actual_energy_K
#print axioms total_energy_log
end AdS5CFT4.Perturbative.FiniteMagnonEdge
