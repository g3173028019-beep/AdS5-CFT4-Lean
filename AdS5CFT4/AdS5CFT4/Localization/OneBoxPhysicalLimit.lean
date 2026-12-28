import AdS5CFT4.Localization.OneBoxPhysicalCovariance

/-! Simultaneous physical t=2πs limit of the actual one-box circle
integrated response. Both local differences are divided by s² before
taking their product, and joint domination justifies the s⁴ scaling.
-/
noncomputable section
open MeasureTheory Real Finset Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.OneBox
open MassLinear MassWilson ChiralQuadratic

def physicalConnected {N : ℕ} (s : ℝ) : ℝ :=
  connectedBox (N:=N) true (2*π*s) s
def physicalDenom {N : ℕ} (s : ℝ) : ℝ :=
  mean (traceCircle (N:=N) true (2*π*s))

local instance (N:ℕ):IsFiniteMeasure (weylMeasure N):=by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero:(1:ℝ)≠0)).1
  apply Integrable.of_integral_ne_zero
  rw [MassLinear.measure_one]
  exact (partition_pos N).ne'

theorem mean_const (N : ℕ) (c : ℝ) : mean (fun _ : cartan N ↦ c)=c := by
  unfold mean
  rw [show (fun _ : cartan N ↦ c)=(fun _ ↦ c*1) by simp,integral_const_mul,MassLinear.measure_one]
  field_simp [(partition_pos N).ne']
theorem mean_mul {N : ℕ} (f : cartan N→ℝ) (c : ℝ) :
    mean (fun x↦c*f x)=c*mean f := by unfold mean;rw [integral_const_mul];ring
theorem mean_add {N : ℕ} {f g : cartan N→ℝ}
    (F : Integrable f (weylMeasure N)) (G : Integrable g (weylMeasure N)) :
    mean (fun x↦f x+g x)=mean f+mean g := by unfold mean;rw [integral_add F G,add_div]

theorem phys_w {N : ℕ} {s : ℝ} (S0 : s≠0) (x : cartan N) :
    traceCircle true (2*π*s) x=1+s^2*wilsonPhysicalDiv s x := by
  unfold wilsonPhysicalDiv
  field_simp [S0] <;> ring
theorem phys_h {N : ℕ} {s : ℝ} (S0 : s≠0) (x : cartan N) :
    regularHessian (scaled s x)=regularHessian (0:cartan N)+s^2*localBoxDiv s x := by
  unfold localBoxDiv
  field_simp [S0] <;> ring

theorem phys_denom {N : ℕ} (hN : 0<N) {s : ℝ} (S0 : s≠0) (S : |s|≤1) :
    physicalDenom (N:=N) s=1+s^2*mean (wilsonPhysicalDiv (N:=N) s) := by
  unfold physicalDenom
  rw [show traceCircle (N:=N) true (2*π*s)=fun x ↦ 1+s^2*wilsonPhysicalDiv s x from funext (phys_w S0)]
  rw [mean_add (integrable_const _) ((div_wilson_i hN S).const_mul _),mean_const,mean_mul]

theorem phys_h_mean {N : ℕ} {s : ℝ} (S0 : s≠0) (S : |s|≤1) :
    mean (fun x : cartan N ↦ regularHessian (scaled s x)) =
      regularHessian (0:cartan N)+s^2*mean (localBoxDiv (N:=N) s) := by
  simp_rw [phys_h S0]
  rw [mean_add (integrable_const _) ((div_box_i S).const_mul _),mean_const,mean_mul]

theorem phys_pair_mean {N : ℕ} (hN : 0<N) {s : ℝ} (S0 : s≠0) (S : |s|≤1) :
    mean (fun x : cartan N ↦ traceCircle true (2*π*s) x*regularHessian (scaled s x)) =
      regularHessian (0:cartan N)*(physicalDenom (N:=N) s) +
        s^2*mean (localBoxDiv (N:=N) s) +
        s^4*mean (fun x : cartan N ↦ wilsonPhysicalDiv s x*localBoxDiv s x) := by
  have E (x : cartan N) : traceCircle true (2*π*s) x*regularHessian (scaled s x)=
      regularHessian (0:cartan N)*traceCircle true (2*π*s) x+s^2*localBoxDiv s x+s^4*(wilsonPhysicalDiv s x*localBoxDiv s x) := by
    conv_lhs => rw [phys_h S0]
    rw [phys_w S0]
    ring
  simp_rw [E]
  have W := observable_int (circleTest hN true (2*π*s))
  have I : Integrable (fun x : cartan N ↦ regularHessian (0:cartan N)*traceCircle true (2*π*s) x) (weylMeasure N) :=
    W.const_mul _
  have J := (div_box_i (N:=N) S).const_mul (s^2)
  have K := (div_product_i hN S).const_mul (s^4)
  have A : Integrable (fun x : cartan N ↦ regularHessian (0:cartan N)*traceCircle true (2*π*s) x+s^2*localBoxDiv s x) (weylMeasure N) := I.add J
  rw [mean_add A K,mean_add I J,mean_mul,mean_mul,mean_mul]
  rfl

theorem physical_identity {N : ℕ} (hN : 0<N) {s : ℝ} (S0 : s≠0) (S : |s|≤1) :
    physicalConnected (N:=N) s/s^4 =
      (mean (fun x : cartan N ↦ wilsonPhysicalDiv s x*localBoxDiv s x)-
        mean (wilsonPhysicalDiv (N:=N) s)*mean (localBoxDiv (N:=N) s))/physicalDenom (N:=N) s := by
  unfold physicalConnected
  rw [connectedBox_actual hN]
  have H : physicalDenom (N:=N) s ≠ 0 := by
    unfold physicalDenom mean
    exact div_ne_zero (wilsonDenom_pos hN true (2*π*s)).ne' (partition_pos N).ne'
  have F : boxHessian (N:=N) true (2*π*s) s/wilsonDenom (N:=N) true (2*π*s) =
      mean (fun x : cartan N ↦ traceCircle true (2*π*s) x*regularHessian (scaled s x))/physicalDenom (N:=N) s := by
    unfold physicalDenom boxHessian wilsonDenom mean
    field_simp [(wilsonDenom_pos hN true (2*π*s)).ne', (partition_pos N).ne']
  rw [F,phys_pair_mean hN S0 S]
  change (_ - mean (fun x : cartan N↦regularHessian (scaled s x)))/s^4=_
  rw [phys_h_mean S0 S]
  field_simp [S0,H]
  rw [phys_denom hN S0 S]
  ring

theorem mean_Q {N : ℕ} (hN : 0<N) : mean (Q (N:=N)) = d N := by
  have H:=(moments hN).1
  rw [MatrixStein.measured] at H
  simpa only [actual hN,mean] using H

theorem mean_Q_sq {N : ℕ} (hN : 0<N) :
    mean (fun x : cartan N↦(Q x)^2)=d N*(d N+2) := by
  have H:=(moments hN).2
  rw [MatrixStein.measured] at H
  simp_rw [map_pow,actual hN] at H
  exact H

def J (N : ℕ) : ℝ := ∫u:ℝ,Aweight (N-2) u

theorem limit_means {N : ℕ} (N2 : 2≤N) :
    mean (fun x : cartan N↦wilsonLocalLimit x*boxLocalLimit x)-
      mean (wilsonLocalLimit (N:=N))*mean (boxLocalLimit (N:=N)) = -4*π*J N*d N := by
  have hN:0<N:=by omega
  have N0:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
  have W(x : cartan N) : wilsonLocalLimit x=(2*π^2/N)*Q x := rfl
  have B(x : cartan N) : boxLocalLimit x= -(N:ℝ)*J N/π*Q x := by
    rw [boxLocalLimit,centered_pair hN]
    unfold J
    ring
  have P(x : cartan N) : wilsonLocalLimit x*boxLocalLimit x= -2*π*J N*(Q x)^2 := by
    rw [W,B]
    field_simp [N0,Real.pi_ne_zero] <;> ring
  rw [show (fun x : cartan N↦wilsonLocalLimit x*boxLocalLimit x)=fun x↦ -2*π*J N*(Q x)^2 from funext P,
      show wilsonLocalLimit (N:=N)=fun x↦(2*π^2/N)*Q x from funext W,
      show boxLocalLimit (N:=N)=fun x↦ -(N:ℝ)*J N/π*Q x from funext B,
      mean_mul,mean_mul,mean_mul,mean_Q hN,mean_Q_sq hN]
  field_simp [N0,Real.pi_ne_zero] <;> ring

theorem physical_s4_limit {N : ℕ} (N2 : 2≤N) :
    Tendsto (fun s↦physicalConnected (N:=N) s/s^4) (𝓝[≠] (0:ℝ))
      (𝓝 (-4*π*J N*d N)) := by
  have hN:0<N:=by omega
  have U := mean_wilson_limit hN
  have V := mean_box_limit N2
  have M := mean_joint_limit N2
  have P : Tendsto (physicalDenom (N:=N)) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    have D : Tendsto (fun s:ℝ↦s^2) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have C : Continuous (fun s:ℝ↦s^2) := by fun_prop
      simpa using (C.tendsto 0).mono_left nhdsWithin_le_nhds
    have H := (tendsto_const_nhds (x:=(1:ℝ))).add (D.mul U)
    simp only [zero_mul,add_zero] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num))] with s S0 S
    exact (phys_denom hN S0 (abs_le.mpr S)).symm
  have H := (M.sub (U.mul V)).div P (show (1:ℝ)≠0 by norm_num)
  rw [div_one,limit_means N2] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Icc_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num))] with s S0 S
  exact (physical_identity hN S0 (abs_le.mpr S)).symm

#print axioms physical_identity
#print axioms physical_s4_limit
end AdS5CFT4.Localization.OneBox
