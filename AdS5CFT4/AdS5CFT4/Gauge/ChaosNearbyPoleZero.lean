import AdS5CFT4.Gauge.ChaosDetuneEvans
import AdS5CFT4.Gauge.ChaosShootIFT
/-! # Reconstructed genuine nearby zero and pole curves
The implicit function is applied to the analytic determinants of actual
two-sided nonzero normalized shots in the resolved chart (e,r), not
to a hypothesized two-linear-factor correlator. The UV subtraction
convention is fixed. Pole and zero curves have distinct physical tangents.
-/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Complex Set Filter Rad Euler
open AdS5CFT4.Gauge.VectorShear (zero)
open scoped Topology ContDiff
abbrev ShootParam:=Rad.Param
def DEN (h n:ℝ):ShootParam→ℂ:=Evans h n 0 1
def NUM (h s:ℝ):ShootParam→ℂ:=Evans h s 1 0
def retarded (h n s:ℝ) (p:ShootParam):ℂ:= -NUM h s p/DEN h n p
def good (h n s:ℝ) (p:ShootParam):Prop:=
  Divs p ∧ ‖lam p.1 p.2‖<1 ∧ p.1≠1 ∧ Law 0 (HG p) (sol 0 h (HG p)) ∧
  Law 1 (UG p 0 1) (sol 1 n (UG p 0 1)) ∧ Law 1 (UG p 1 0) (sol 1 s (UG p 1 0)) ∧
  det (boundary s 1 0 p) (boundary n 0 1 p)≠0
private theorem at_tip_near (r:ℂ):∀ᶠ p:ShootParam in 𝓝 (0,r),Divs p ∧ ‖lam p.1 p.2‖<1 ∧ p.1≠1:=by
  have a:Continuous (fun p:ShootParam=>2+p.1):=by fun_prop
  have b:Continuous (fun p:ShootParam=>1-p.1*p.2):=by fun_prop
  have c:Continuous (fun p:ShootParam=>lam p.1 p.2):=by unfold lam;fun_prop
  have A:=a.continuousAt (x:=(0,r)) |>.eventually_ne (show 2+(0:ℂ)≠0 by norm_num)
  have B:=b.continuousAt (x:=(0,r)) |>.eventually_ne (show 1-(0:ℂ)*r≠0 by simp)
  have C:=c.continuousAt (x:=(0,r)) |>.norm.tendsto.eventually (Iio_mem_nhds (by norm_num [lam]:‖lam 0 r‖<(1:ℝ))) 
  have D:=continuous_fst.continuousAt (x:=((0:ℂ),r)) |>.eventually_ne (show (0:ℂ)≠1 by norm_num)
  filter_upwards [A,B,C,D] with p a b c d;exact ⟨⟨a,b⟩,c,d⟩
private theorem analytic_det {F G:ShootParam→ℂ × ℂ} {p:ShootParam}
    (a:ContDiffAt ℂ ω F p) (b:ContDiffAt ℂ ω G p):ContDiffAt ℂ ω (fun z=>det (F z) (G z)) p:=
  ((contDiffAt_fst.comp p a).mul (contDiffAt_snd.comp p b)).sub ((contDiffAt_snd.comp p a).mul (contDiffAt_fst.comp p b))
theorem local_shoots (r:ℂ):∃h n s:ℝ,
    ContDiffAt ℂ ω (DEN h n) (0,r) ∧ ContDiffAt ℂ ω (NUM h s) (0,r) ∧
    ∀ᶠ p:ShootParam in 𝓝 (0,r),good h n s p:=by
  obtain ⟨h,hh,hL⟩:=horizon_germ r
  obtain ⟨n,nn,nL⟩:=boundary_germ r 0 1
  obtain ⟨s,ss,sL⟩:=boundary_germ r 1 0
  have d:Divs (0,r):=by norm_num [Divs]
  have H:=analytic_horizon d hh
  have N:=analytic_U (0,r) d 0 1 n nn
  have S:=analytic_U (0,r) d 1 0 s ss
  have E:=analytic_det S N
  have En:det (boundary s 1 0 (0,r)) (boundary n 0 1 (0,r))≠0:=by
    rw [UV_midpoint nL.self_of_nhds sL.self_of_nhds];norm_num
  have ind:=E.continuousAt.eventually_ne En
  refine ⟨h,n,s,analytic_det H N,analytic_det H S,?_⟩
  filter_upwards [at_tip_near r,hL,nL,sL,ind] with p d h n s i
  exact ⟨d.1,d.2.1,d.2.2,h,n,s,i⟩
private theorem center_map (r:ℂ):Tendsto (fun t:ℂ=>((0:ℂ),t)) (𝓝 r) (𝓝 ((0:ℂ),r)):=
  (continuous_const.prodMk continuous_id).continuousAt
theorem pole_affine {h n s:ℝ} {b:ℂ} (G:∀ᶠ p:ShootParam in 𝓝 (0,b),good h n s p):
    ∀ᶠ t:ℂ in 𝓝 b,DEN h n (0,t)=(2/(3*Star.profile zero))*(t-Star.poleSlope):=by
  filter_upwards [(center_map b).eventually G] with t h
  exact pole_center_law h.2.2.2.1 h.2.2.2.2.1
theorem zero_affine {h n s:ℝ} {b:ℂ} (G:∀ᶠ p:ShootParam in 𝓝 (0,b),good h n s p):
    ∀ᶠ t:ℂ in 𝓝 b,NUM h s (0,t)=(2*Star.hv Star.fixedContact/3)*(t-Star.zeroSlope):=by
  filter_upwards [(center_map b).eventually G] with t h
  exact zero_center_law h.2.2.2.1 h.2.2.2.2.2.1
theorem graph_tendsto {r:ℂ→ℂ} {b:ℂ} (r0:r 0=b) (D:DifferentiableAt ℂ r 0):
    Tendsto (fun e:ℂ=>(e,r e)) (𝓝 0) (𝓝 (0,b)):=by
  have a:=continuous_id.continuousAt (x:=(0:ℂ)) |>.prodMk D.continuousAt
  simpa only [id_eq,r0] using a.tendsto
theorem actual_pole:
    ∃h n s:ℝ,∃r:ℂ→ℂ,r 0=Star.poleSlope ∧ DifferentiableAt ℂ r 0 ∧
      (∀ᶠ e:ℂ in 𝓝 0,good h n s (e,r e) ∧ DEN h n (e,r e)=0 ∧ NUM h s (e,r e)≠0) ∧
      (∀ᶠ p:ShootParam in 𝓝 (0,Star.poleSlope),DEN h n p=0 ↔ r p.1=p.2):=by
  obtain ⟨h,n,s,C,D,G⟩:=local_shoots Star.poleSlope
  have nz:2/(3*Star.profile zero)≠0:=div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Star.nonzero_normal)
  obtain ⟨r,r0,rd,R,J⟩:=resolved_IFT nz C (pole_affine G)
  have N0:NUM h s (0,Star.poleSlope)≠0:=by
    rw [(zero_affine G).self_of_nhds]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) Star.hv_nz) (by norm_num)) (sub_ne_zero.mpr Star.distinct_directions)
  have T:=graph_tendsto r0 rd
  refine ⟨h,n,s,r,r0,rd,?_,J⟩
  filter_upwards [T.eventually G,R,T.eventually (D.continuousAt.eventually_ne N0)] with e g z n
  exact ⟨g,z,n⟩
theorem actual_zero:
    ∃h n s:ℝ,∃r:ℂ→ℂ,r 0=Star.zeroSlope ∧ DifferentiableAt ℂ r 0 ∧
      (∀ᶠ e:ℂ in 𝓝 0,good h n s (e,r e) ∧ NUM h s (e,r e)=0 ∧ DEN h n (e,r e)≠0 ∧ retarded h n s (e,r e)=0) ∧
      (∀ᶠ p:ShootParam in 𝓝 (0,Star.zeroSlope),NUM h s p=0 ↔ r p.1=p.2):=by
  obtain ⟨h,n,s,C,D,G⟩:=local_shoots Star.zeroSlope
  have nz:2*Star.hv Star.fixedContact/3≠0:=div_ne_zero (mul_ne_zero (by norm_num) Star.hv_nz) (by norm_num)
  obtain ⟨r,r0,rd,R,J⟩:=resolved_IFT nz D (zero_affine G)
  have N0:DEN h n (0,Star.zeroSlope)≠0:=by
    rw [(pole_affine G).self_of_nhds]
    exact mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Star.nonzero_normal)) (sub_ne_zero.mpr Star.distinct_directions.symm)
  have T:=graph_tendsto r0 rd
  refine ⟨h,n,s,r,r0,rd,?_,J⟩
  filter_upwards [T.eventually G,R,T.eventually (C.continuousAt.eventually_ne N0)] with e g z n
  exact ⟨g,z,n,by unfold retarded;rw [z,neg_zero,zero_div]⟩
theorem readout (h n s:ℝ) {p:ShootParam} (den:DEN h n p≠0) {a:ℂ}:
    det (horizon h p) (boundary s 1 0 p+a•boundary n 0 1 p)=0 ↔ a=retarded h n s p:=by
  have e:det (horizon h p) (boundary s 1 0 p+a•boundary n 0 1 p)=NUM h s p+a*DEN h n p:=by
    unfold NUM DEN Evans det;simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  rw [e];unfold retarded;rw [eq_div_iff den];constructor <;>intro h <;>linear_combination h
#print axioms actual_pole
#print axioms actual_zero
#print axioms readout
end AdS5CFT4.Gauge.Chaos.Detune.Code

