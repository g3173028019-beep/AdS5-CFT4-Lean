import AdS5CFT4.Moduli.CoulombRotatingMesonJet
import AdS5CFT4.Moduli.D3ElectricAnnulusVariation
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
namespace AdS5CFT4.Moduli.CoulombRotatingMeson
open Real MeasureTheory Filter Set
open scoped Topology Interval
local notation "P" => (π/2:ℝ)

def eDen (u:ℝ):ℝ:=1/u^2
def jDen (r u:ℝ):ℝ:=r^2/u^2
def Jjet (s:ℝ):ℝ:=2*sin s*(R s-(3/4)*s*cos s)-2*sin s^2*U s
/-- Fixed coordinate s=α(ε)x, α′=-3/4. Pointwise jets of the actual
Noether densities after converting the moving endpoint. -/
theorem density_jets (s:ℝ){u r:ℝ→ℝ}(u0:u 0=1)(r0:r 0=sin s)
 (hu:HasDerivAt u (U s) 0)(hr:HasDerivAt r (R s-(3/4)*s*cos s) 0):
 HasDerivAt (fun ε=>eDen (u ε)) (-2*U s) 0 ∧
 HasDerivAt (fun ε=>jDen (r ε) (u ε)) (Jjet s) 0:=by
 have N:u 0^2≠0:=by rw[u0];norm_num
 constructor
 · have H:=(hasDerivAt_const (0:ℝ) (1:ℝ)).div (hu.pow 2) N
   convert H using 1
   · rfl
   · simp [u0,Pi.pow_apply] <;> ring
 · have H:=(hr.pow 2).div (hu.pow 2) N
   convert H using 1
   · rfl
   · simp [Jjet,u0,r0,Pi.pow_apply] <;> ring

theorem actual_change (f:ℝ→ℝ)(a:ℝ):
 (∫x in (0:ℝ)..a*P,f x)=a*(∫x in (0:ℝ)..P,f (a*x)):=by
 have H:=intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=P) f a
 simpa only [mul_zero,smul_eq_mul] using H.symm

def Uprim (s:ℝ):ℝ:= -s^3/6-s/4+sin (2*s)/8
lemma Uprim_jet (s:ℝ):HasDerivAt Uprim (U s) s:=by
 have I:=hasDerivAt_id s
 have H:=(((I.pow 3).const_mul (-1/6:ℝ)).sub (I.div_const 4)).add (((I.const_mul 2).sin).div_const 8)
 convert H using 1
 · funext x;simp [Uprim,Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Pi.div_apply] <;> ring
 · simp [U,Real.cos_two_mul_eq_one_sub,Pi.pow_apply] <;> ring
lemma integral_U:(∫s in (0:ℝ)..P,U s)= -π^3/48-π/8:=by
 have C:Continuous U:=by unfold U;fun_prop
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>Uprim_jet s) (C.intervalIntegrable _ _)]
 simp [Uprim,show 2*P=π by ring] <;> ring
lemma Jjet_expand (s:ℝ):Jjet s=7/16-cos (2*s)/2+cos (4*s)/16-s*sin (2*s):=by
 have C4:cos (4*s)=2*(1-2*sin s^2)^2-1:=by rw [show 4*s=2*(2*s) by ring,Real.cos_two_mul,Real.cos_two_mul_eq_one_sub]
 rw [C4,Real.cos_two_mul_eq_one_sub,Real.sin_two_mul]
 unfold Jjet R U
 nlinarith only [congrArg (fun x:ℝ=>sin s^2*x) (Real.sin_sq_add_cos_sq s)]
def Jprim (s:ℝ):ℝ:=7*s/16-sin (2*s)/2+sin (4*s)/64+s*cos (2*s)/2
lemma Jprim_jet (s:ℝ):HasDerivAt Jprim (Jjet s) s:=by
 have I:=hasDerivAt_id s
 have H:=(((I.const_mul (7/16:ℝ)).sub ((I.const_mul 2).sin.div_const 2)).add
   ((I.const_mul 4).sin.div_const 64)).add ((I.mul (I.const_mul 2).cos).div_const 2)
 convert H using 1
 · funext x;simp [Jprim,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.div_apply] <;> ring
 · simp [Jjet_expand,Pi.mul_apply] <;> ring
lemma integral_Jjet:(∫s in (0:ℝ)..P,Jjet s)= -π/32:=by
 have C:Continuous Jjet:=by unfold Jjet R U;fun_prop
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>Jprim_jet s) (C.intervalIntegrable _ _)]
 simp [Jprim,show 2*P=π by ring,show 4*P=2*π by ring] <;> ring

/-- Original KMMW hep-th/0304032 Eq4.6--7, conformal constraint
cancels their square-root factor. E/m=√ε Ecore, J/√λ=ε Jcore.
A genuine smooth extension of the local fixed-domain densities supplies
continuous derivative and pointwise derivative premises. -/
def Ecore (α:ℝ→ℝ)(u:ℝ→ℝ→ℝ)(ε:ℝ):ℝ:=2*α ε*u ε P*(∫s in (0:ℝ)..P,eDen (u ε s))
def Jcore (α:ℝ→ℝ)(r u:ℝ→ℝ→ℝ)(ε:ℝ):ℝ:=α ε/π*(∫s in (0:ℝ)..P,jDen (r ε s) (u ε s))
theorem actual_measured_coefficients (α:ℝ→ℝ)(r u DE DJ:ℝ→ℝ→ℝ)
 (α0:α 0=1)(A:HasDerivAt α (-3/4) 0)
 (u0:∀s,u 0 s=1)(r0:∀s,r 0 s=sin s)
 (HU:∀s,HasDerivAt (fun ε=>u ε s) (U s) 0)
 (HR:∀s,HasDerivAt (fun ε=>r ε s) (R s-(3/4)*s*cos s) 0)
 (CF:Continuous (fun p:ℝ×ℝ=>eDen (u p.1 p.2)))(CD:Continuous (fun p:ℝ×ℝ=>DE p.1 p.2))
 (CG:Continuous (fun p:ℝ×ℝ=>jDen (r p.1 p.2) (u p.1 p.2)))(CK:Continuous (fun p:ℝ×ℝ=>DJ p.1 p.2))
 (HE:∀e s,HasDerivAt (fun x=>eDen (u x s)) (DE e s) e)
 (HJ:∀e s,HasDerivAt (fun x=>jDen (r x s) (u x s)) (DJ e s) e):
 Ecore α u 0=π ∧ Jcore α r u 0=1/4 ∧
 HasDerivAt (Ecore α u) (-π*(3/4+π^2/24)) 0 ∧ HasDerivAt (Jcore α r u) (-7/32) 0:=by
 have ep:0≤P:=by positivity
 have E0:(∫s in (0:ℝ)..P,eDen (u 0 s))=P:=by simp [eDen,u0]
 have J0:(∫s in (0:ℝ)..P,jDen (r 0 s) (u 0 s))=π/4:=by simp [jDen,r0,u0,integral_sin_sq] <;> ring
 have Eeq:∀s,DE 0 s= -2*U s:=fun s=>(HE 0 s).unique (density_jets s (u0 s) (r0 s) (HU s) (HR s)).1
 have Jeq:∀s,DJ 0 s=Jjet s:=fun s=>(HJ 0 s).unique (density_jets s (u0 s) (r0 s) (HU s) (HR s)).2
 have E:=AdS5CFT4.Moduli.ElectricAnnulus.compact_integral_jet (fun e s=>eDen (u e s)) DE CF CD HE ep (x:=0)
 have J:=AdS5CFT4.Moduli.ElectricAnnulus.compact_integral_jet (fun e s=>jDen (r e s) (u e s)) DJ CG CK HJ ep (x:=0)
 have D₁:(∫s in (0:ℝ)..P,DE 0 s)= -2*(-π^3/48-π/8):=by simp_rw [Eeq];rw [intervalIntegral.integral_const_mul,integral_U]
 have D₂:(∫s in (0:ℝ)..P,DJ 0 s)= -π/32:=by simp_rw [Jeq];exact integral_Jjet
 refine ⟨?_,?_,?_,?_⟩
 · simp [Ecore,α0,u0,E0,eDen] <;> ring
 · rw [Jcore,α0,J0];field_simp [Real.pi_ne_zero] <;> ring
 · have H:=(((A.const_mul 2).mul (HU P)).mul E)
   convert H using 1
   · funext x; simp [Ecore,Pi.mul_apply] <;> ring
   · simp [α0,u0,E0,D₁,actual_endpoint.1,Pi.mul_apply,eDen] <;> ring
 · have H:=(A.div_const π).mul J
   convert H using 1
   · funext x;simp [Jcore,Pi.mul_apply] <;> ring
   · simp [α0,J0,D₂];field_simp [Real.pi_ne_zero] <;> ring

/-- Rigorous lower bound of the source's exact Beta constant. -/
def polyLow (x:ℝ):ℝ:=(35/16)*x-(35/16)*x^2+(21/16)*x^3-(5/16)*x^4
lemma polyLow_le {x:ℝ}(xp:0≤x):polyLow x≤sqrt x:=by
 let y:=sqrt x
 have yp:0≤y:=sqrt_nonneg _
 have Y:y^2=x:=sq_sqrt xp
 change polyLow x≤y
 rw [←Y]
 have E:y-polyLow (y^2)=y*(y-1)^4*(5*y^3+20*y^2+29*y+16)/16:=by unfold polyLow;ring
 have B:0≤y*(y-1)^4*(5*y^3+20*y^2+29*y+16)/16:=by positivity
 linarith
lemma sin_four_integral:(∫s in (0:ℝ)..P,sin s^4)=3*π/16:=by
 have E:(fun s:ℝ=>sin s^4)=fun s=>sin s^2-sin s^2*cos s^2:=by
   funext s;nlinarith only [congrArg (fun x:ℝ=>sin s^2*x) (Real.sin_sq_add_cos_sq s)]
 rw [E,intervalIntegral.integral_sub ((show Continuous (fun s:ℝ=>sin s^2) by fun_prop).intervalIntegrable _ _)
   ((show Continuous (fun s:ℝ=>sin s^2*cos s^2) by fun_prop).intervalIntegrable _ _),integral_sin_sq,integral_sin_sq_mul_cos_sq]
 simp [show 4*P=2*π by ring] <;> ring
lemma polynomial_integral:(1/2:ℝ)*(∫s in (0:ℝ)..P,polyLow (sin s))=49/32-155*π/512:=by
 unfold polyLow
 rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
   intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop)]
 simp only [intervalIntegral.integral_const_mul,integral_sin,integral_sin_sq,integral_sin_pow_three,sin_four_integral,
   Real.sin_zero,Real.cos_zero,Real.sin_pi_div_two,Real.cos_pi_div_two]
 ring
/-- Exact source C=B(3/4,1/2)/4=½∫√sin (Euler beta integral
identity input; historical width_gamma gives same normalized C). -/
theorem actual_pade_coefficient_strict {C:ℝ}(HC:C=(1/2)*(∫s in (0:ℝ)..P,sqrt (sin s))):
 0<C ∧ 1/C<π^2/8+1/2:=by
 have H:=intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ)≤P by positivity)
   ((show Continuous (fun s=>polyLow (sin s)) by unfold polyLow;fun_prop).intervalIntegrable _ _)
   ((show Continuous (fun s=>sqrt (sin s)) by fun_prop).intervalIntegrable _ _)
   (fun s hs=>polyLow_le (sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))))
 have B:49/32-155*π/512≤C:=by rw [HC,←polynomial_integral];linarith
 have C0:29/50<C:=by linarith [Real.pi_lt_d4]
 have Cp:0<C:=by linarith
 constructor
 · exact Cp
 · apply (div_lt_iff₀ Cp).mpr
   have Sq:(3.14:ℝ)^2<π^2:=(sq_lt_sq₀ (by norm_num) Real.pi_pos.le).mpr Real.pi_gt_d2
   have K:1<(29/50:ℝ)*(π^2/8+1/2):=by nlinarith only [Sq]
   have T:=mul_lt_mul_of_pos_right C0 (show 0<π^2/8+1/2 by positivity)
   linarith only [K,T]
def pade (C ε:ℝ):ℝ:=C/(C+ε)
theorem actual_pade_limit {C:ℝ}(Cp:0<C):Tendsto (fun ε:ℝ=>(1-pade C ε)/ε) (𝓝[>] 0) (𝓝 (1/C)):=by
 have D:ContinuousAt (fun ε:ℝ=>1/(C+ε)) 0:=by fun_prop (disch:=simpa using Cp.ne')
 have H:Tendsto (fun ε:ℝ=>1/(C+ε)) (𝓝[>] 0) (𝓝 (1/C)):=by simpa using D.tendsto.mono_left nhdsWithin_le_nhds
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε)
 unfold pade;field_simp [ep.ne',show C+ε≠0 by positivity] <;> ring

theorem actual_not_exact_pade (ue:ℝ→ℝ)(E0:ue 0=1)(E:HasDerivAt ue (U P) 0)
 {C:ℝ}(HC:C=(1/2)*(∫s in (0:ℝ)..P,sqrt (sin s))):¬ ue=ᶠ[𝓝[>] 0] pade C:=by
 intro H
 have D:=actual_depth_coefficient ue E0 E
 have K:=actual_pade_coefficient_strict HC
 have F:Tendsto (fun ε:ℝ=>(1-pade C ε)/ε) (𝓝[>] 0) (𝓝 (π^2/8+1/2)):=by
   apply D.congr'
   filter_upwards [H] with ε hε
   rw[hε]
 exact K.2.ne (tendsto_nhds_unique (actual_pade_limit K.1) F)

#print axioms density_jets
#print axioms actual_measured_coefficients
#print axioms actual_pade_coefficient_strict
#print axioms actual_not_exact_pade
end AdS5CFT4.Moduli.CoulombRotatingMeson
