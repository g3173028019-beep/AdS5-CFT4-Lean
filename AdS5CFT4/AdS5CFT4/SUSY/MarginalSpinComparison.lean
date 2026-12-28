import AdS5CFT4.SUSY.MarginalSpinRatio
import AdS5CFT4.SUSY.MarginalDescendantComparison
/-! Actual all-spin scalar-family inverse-gap control from the
measured positive angular coefficients and their real recurrence.
The power sequence and right-infinitesimal chart reuse the
previous genuinely differentiated scalar-family tools. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Filter Set MarginalDescendant
open scoped Topology

lemma ratio_eventually_compare{R:ℝ→ℝ}{k q:ℝ}(J:HasDerivAt R k 0)(Z:R 0=1)(hq:k+q<0):
 ∀ᶠ n:ℕ in atTop,R (((n:ℝ)+1)⁻¹)≤(1+(((n:ℝ)+1)⁻¹))^(-q):=by
 have P:=((hasDerivAt_id' (0:ℝ)).const_add 1)
 have D:HasDerivAt (fun x:ℝ=>(1+x)^(-q)) (-q) 0:=by
   convert P.rpow_const (p:= -q) (by norm_num) using 1
   norm_num
 have H:HasDerivAt (fun x=>R x-(1+x)^(-q)) (k+q) 0:=by
   convert J.sub D using 1 <;>ring
 have T:Tendsto (fun n:ℕ=>(((n:ℝ)+1)⁻¹)⁻¹*
      (R (((n:ℝ)+1)⁻¹)-(1+(((n:ℝ)+1)⁻¹))^(-q))) atTop (𝓝 (k+q)):=by
   simpa [Function.comp_def,Z] using H.tendsto_slope_zero_right.comp inv_nat_succ_tendsto_right
 filter_upwards [T.eventually (Iio_mem_nhds hq)] with n hn
 exact le_of_lt (sub_neg.mp (neg_of_mul_neg_right hn (by positivity)))

lemma recurrence_power_major{w:ℕ→ℝ}{R:ℝ→ℝ}{q:ℝ}
    (P:∀n,0≤w n)(step:∀n,w (n+1)=R (((n:ℝ)+1)⁻¹)*w n)
    (H:∀ᶠ n:ℕ in atTop,R (((n:ℝ)+1)⁻¹)≤(1+(((n:ℝ)+1)⁻¹))^(-q)):
 ∃N:ℕ,∀n:ℕ,w (N+n)≤(w N/powerCompare q N)*powerCompare q (N+n):=by
 obtain ⟨N,hN⟩:=eventually_atTop.1 H
 let C:=w N/powerCompare q N
 refine ⟨N,?_⟩
 change ∀n,w (N+n)≤C*powerCompare q (N+n)
 intro n
 induction n with
 | zero=>
   simp only [Nat.add_zero]
   unfold C
   field_simp [(powerCompare_pos q N).ne'] <;>exact le_rfl
 | succ n ih=>
   rw [show N+(n+1)=N+n+1 by omega,step,powerCompare_step]
   have A:=hN (N+n) (by omega)
   have B:0≤(1+(((N+n:ℕ):ℝ)+1)⁻¹)^(-q):=by positivity
   calc
     _≤(1+(((N+n:ℕ):ℝ)+1)⁻¹)^(-q)*w (N+n):=mul_le_mul_of_nonneg_right A (P _)
     _≤(1+(((N+n:ℕ):ℝ)+1)⁻¹)^(-q)*(C*powerCompare q (N+n)):=mul_le_mul_of_nonneg_left ih B
     _=_:=by ring

theorem actual_spinScaled_summable(d:Packet)(p:ℕ)(h:1<2*d.external+p-4):
 Summable (spinScaled d p):=by
 let q:ℝ:=(1+(2*d.external+p-4))/2
 have hq1:1<q:=by unfold q;linarith
 have hq2:4-2*d.external-p+q<0:=by unfold q;linarith
 have A:=ratio_eventually_compare (actual_spinRatio_derivative d p) (spinRatioFun_at_zero d p) hq2
 obtain ⟨N,H⟩:=recurrence_power_major (spinScaled_nonneg d p) (actual_spinScaled_step d p) A
 have P:Summable (powerCompare q):=by
   have G:=Real.summable_nat_rpow.mpr (show -q< -1 by linarith)
   have K:Summable (fun n:ℕ=>(((n+1:ℕ):ℝ))^(-q)):=(summable_nat_add_iff 1).2 G
   change Summable (fun n:ℕ=>((n:ℝ)+1)^(-q))
   simpa only [Nat.cast_add,Nat.cast_one] using K
 have Q:Summable (fun n:ℕ=>powerCompare q (N+n)):=by
   simpa [Nat.add_comm] using (summable_nat_add_iff N).2 P
 have R:=Q.mul_left (spinScaled d p N/powerCompare q N)
 have B:=Summable.of_nonneg_of_le (fun n=>spinScaled_nonneg d p _) H R
 exact (summable_nat_add_iff N).1 (by simpa [Nat.add_comm] using B)

def spinGap(d:Packet)(n:ℕ):ℝ:=d.dim+d.spin+2*n-d.external
def spinMoment(d:Packet)(p n:ℕ):ℝ:=scalarCoeff d n/|spinGap d n|^p
lemma spinGap_eventual(d:Packet):∀ᶠ n:ℕ in atTop,(n:ℝ)+1≤spinGap d n:=by
 have H:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 filter_upwards [H.eventually_ge_atTop (d.external-d.dim-d.spin+1)] with n hn
 unfold spinGap;linarith
lemma spinMoment_nonneg(d:Packet)(p n:ℕ):0≤spinMoment d p n:=by
 unfold spinMoment
 positivity [scalarCoeff_nonneg d n]
theorem actual_spinMoment_summable(d:Packet)(p:ℕ)(h:1<2*d.external+p-4):
 Summable (spinMoment d p):=by
 have M:=actual_spinScaled_summable d p h
 obtain ⟨N,H⟩:=eventually_atTop.1 (spinGap_eventual d)
 have A:∀n:ℕ,spinMoment d p (n+N)≤spinScaled d p (n+N):=by
   intro n
   have B:=H (n+N) (by omega)
   have C:0<((n+N:ℕ):ℝ)+1:=by positivity
   have D:0<spinGap d (n+N):=C.trans_le B
   unfold spinMoment spinScaled
   rw [abs_of_pos D]
   exact div_le_div_of_nonneg_left (scalarCoeff_nonneg d _) (pow_pos C _) (pow_le_pow_left₀ C.le B p)
 exact (summable_nat_add_iff N).1 (Summable.of_nonneg_of_le (fun n=>spinMoment_nonneg d p _) A ((summable_nat_add_iff N).2 M))

theorem actual_spinFH_convergence(d:Packet)(h:2<d.external):Summable (spinMoment d 1):=
 actual_spinMoment_summable d 1 (by norm_num;linarith)
theorem actual_spinQGT_convergence(d:Packet)(h:3/2<d.external):Summable (spinMoment d 2):=
 actual_spinMoment_summable d 2 (by norm_num;linarith)
#print axioms actual_spinMoment_summable
#print axioms actual_spinFH_convergence
#print axioms actual_spinQGT_convergence
end AdS5CFT4.SUSY.MarginalSpin
