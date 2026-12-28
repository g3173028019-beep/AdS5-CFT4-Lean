import AdS5CFT4.Protected.StressScalarConservation
import AdS5CFT4.Protected.VectorCurrentWard
/-! # Normalization of the physical T O₂ O₂ three-point tensor
A genuine sphere linking one insertion measures the dilation variation
−Δ⟨OO⟩. Unit conventions for the scalar leg and stress two-point are independent. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.StressScalar
open Real Filter Set MeasureTheory Metric
open scoped Topology
abbrev Sphere:=VectorExchange.Sphere
abbrev Ω:=VectorExchange.Ω
def atop (a:E4) (r:ℝ) (n:Sphere):=a+r • (n:E4)
private lemma unitN (n:Sphere):(∑ i:I,(n:E4) i^2)=1:=by
  have H:=mem_sphere_zero_iff_norm.mp n.2
  rw [←EuclideanSpace.real_norm_sq_eq,H];norm_num
private lemma rad (a:E4) {r:ℝ} (hr:0<r) (n:Sphere):dist (atop a r n) a=r:=by
  rw [atop,dist_eq_norm,add_sub_cancel_left,norm_smul,mem_sphere_zero_iff_norm.mp n.2,Real.norm_of_nonneg hr.le,mul_one]
private def safe (a b:E4) (r:ℝ) (n:Sphere):=max (q a b/8) (q (atop a r n) b)
private def leg (a b:E4) (r:ℝ) (n:Sphere) (i:I):=(n:E4) i-r*(atop a r n i-b i)/safe a b r n
private def lifted (coef:ℝ) (a b:E4) (r:ℝ) (n:Sphere) (i j:I):=coef/(q a b*safe a b r n)*
    (leg a b r n i*leg a b r n j-MaxwellSource.eta i j*(q a b/safe a b r n)/4)
private lemma genuine (coef:ℝ) {a b:E4} (ab:a≠b) {r:ℝ} (hr:0<r) (sm:r<dist a b/2) (n:Sphere) (i j:I):
    lifted coef a b r n i j=r^4*tensor coef (atop a r n) a b i j:=by
  have d:=dist_pos.mpr ab
  let x:=atop a r n
  have R:dist x a=r:=rad _ hr _
  have H:=dist_triangle a x b;rw [dist_comm a x,R] at H
  have L:dist a b/2<dist x b:=by linarith
  have lx:0<dist x b:=by linarith
  have B:q a b/8≤q x b:=by unfold q;nlinarith only [sq_nonneg (dist x b-dist a b/2),mul_nonneg (sub_nonneg.mpr L.le) d.le,sq_nonneg (dist a b)]
  have sf:safe a b r n=q x b:=max_eq_right B
  have C (i:I):x i=a i+r*(n:E4) i:=by simp [x,atop,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have F (i:I):r*D x a b i=leg a b r n i:=by
    unfold D A leg;rw [sf];change r*((x i-a i)/q x a-(x i-b i)/q x b)=(n:E4) i-r*(x i-b i)/q x b
    rw [C,q,R];field_simp [hr.ne',(sq_pos_of_pos lx).ne'] <;> ring
  unfold lifted tensor;rw [←F,←F,sf];unfold W size;change _=r^4*(coef*(1/(q a b*q x a*q x b))*(D x a b i*D x a b j-MaxwellSource.eta i j*(q a b/(q x a*q x b))/4))
  have qa:q x a=r^2:=by rw [q,R]
  rw [qa];field_simp [hr.ne',(qpos ab).ne',(show q x b≠0 from (sq_pos_of_pos lx).ne')] <;> ring

def sphereRead (coef:ℝ) (a b:E4) (r:ℝ):=∫ n:Sphere,∑ i:I,∑ j:I,
    (n:E4) i*(n:E4) j*(r^4*tensor coef (atop a r n) a b i j) ∂Ω
private def reg (coef:ℝ) (a b:E4) (r:ℝ) (n:Sphere):=
  ∑ i:I,∑ j:I,(n:E4) i*(n:E4) j*(lifted coef a b r n i j)
private lemma reg0 (coef:ℝ) {a b:E4} (ab:a≠b) (n:Sphere):
    reg coef a b 0 n=3*coef/(4*(q a b)^2):=by
  have Q:=qpos ab
  have S:safe a b 0 n=q a b:=by unfold safe atop;simp only [zero_smul,add_zero];rw [max_eq_right (by linarith)]
  have E (i j:I): (n:E4) i*(n:E4) j*lifted coef a b 0 n i j=
       (coef/(q a b)^2)*(((n:E4) i)^2*((n:E4) j)^2-(if i=j then ((n:E4) i)^2 else 0)/4):=by
    by_cases e:i=j
    · subst j;unfold lifted leg;simp only [S,zero_mul,zero_div,sub_zero,div_self Q.ne',MaxwellSource.eta,if_true];ring
    · unfold lifted leg;simp [S,MaxwellSource.eta,e];ring
  have O (i:I):(∑ j:I,(if i=j then ((n:E4) i)^2 else 0))=((n:E4) i)^2:=by simp
  have SS:(∑ i:I,∑ j:I,((n:E4) i)^2*((n:E4) j)^2)=1:=by simp_rw [←Finset.mul_sum,unitN,mul_one,unitN]
  unfold reg;simp_rw [E,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_div,O,unitN];rw [SS];ring
theorem linking (coef:ℝ) {a b:E4} (ab:a≠b):
    Tendsto (sphereRead coef a b) (𝓝[>] 0) (𝓝 ((2*π^2)*(3*coef/(4*(q a b)^2)))):=by
  have Q:=qpos ab
  have sf (x:ℝ) (n:Sphere):safe a b x n≠0:=(show 0<q a b/8 by positivity).trans_le (le_max_left ..) |>.ne'
  have C:Continuous (fun P:ℝ×Sphere=>reg coef a b P.1 P.2):=by
    unfold reg lifted leg
    have s:Continuous (fun P:ℝ×Sphere=>safe a b P.1 P.2):=by unfold safe q atop;fun_prop
    have k:Continuous (fun P:ℝ×Sphere=>(safe a b P.1 P.2)⁻¹):=s.inv₀ (fun P=>sf P.1 P.2)
    simp only [div_eq_mul_inv,mul_inv_rev];unfold atop
    fun_prop
  have H:Continuous (fun r=>∫ n:Sphere,reg coef a b r n ∂Ω):=by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous (μ:=Ω) (f:=reg coef a b) C (s:=univ) isCompact_univ
  have O:(∫ n:Sphere,reg coef a b 0 n ∂Ω)=(2*π^2)*(3*coef/(4*(q a b)^2)):=by
    simp_rw [reg0 coef ab];rw [integral_const,VectorExchange.sphere_area];rfl
  rw [←O];apply (H.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (half_pos (dist_pos.mpr ab))).filter_mono nhdsWithin_le_nhds] with r hr h
  unfold reg sphereRead;simp_rw [genuine coef ab hr h]

theorem dilation_ward_iff (coef:ℝ) {a b:E4} (ab:a≠b):
    Tendsto (sphereRead coef a b) (𝓝[>] 0) (𝓝 (-2*BF.normC/(dist a b)^4)) ↔
    coef= -4*BF.normC/(3*π^2):=by
  have H:=linking coef ab
  have Q:=dist_pos.mpr ab
  constructor
  · intro Y;have E:=tendsto_nhds_unique H Y;unfold q at E;field_simp [pi_ne_zero,Q.ne'] at E ⊢;nlinarith only [E]
  · intro E;have I:(2*π^2)*(3*coef/(4*(q a b)^2))= -2*BF.normC/(dist a b)^4:=by
      rw [E,q];field_simp [pi_ne_zero,Q.ne'] <;> ring
    simpa only [I] using H
end AdS5CFT4.Protected.Witten.StressScalar
#print axioms AdS5CFT4.Protected.Witten.StressScalar.dilation_ward_iff
