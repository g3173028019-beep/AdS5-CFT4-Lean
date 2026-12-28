import AdS5CFT4.Gauge.CurrentCylinderKillingMoments
/-! Independent selected ℓ=1 transverse current dictionary.
The genuine CFT Hopf vector projection is evaluated using its
measured cosine moment parameter derivative, then compared to
the absolutely convergent actual Maxwell radial residue sum. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder.Killing
open Real Filter Set
open scoped Topology
open AdS5CFT4.Gauge.GlobalMaxwell.Residue (poleWeight true_pole_weight)
def cparam(r:ℝ):ℝ:=(1+r^2)/(2*r)
lemma cparam_pos {r:ℝ}(rp:0<r)(rh:r<1):1<cparam r:=by
  have H:0<(r-1)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr rh.ne)
  unfold cparam
  apply (lt_div_iff₀ (by positivity:0<2*r)).2
  nlinarith
lemma cparam_relation {r:ℝ}(rp:0<r):2*cparam r*r=1+r^2:=by
  unfold cparam;field_simp [rp.ne'] <;>ring
lemma cparam_jet {r:ℝ}(rp:0<r):
    HasDerivAt cparam ((r^2-1)/(2*r^2)) r:=by
  convert (((hasDerivAt_id r).pow 2).const_add 1).div
    ((hasDerivAt_id r).const_mul 2) (show 2*r≠0 by positivity) using 1
  · funext t; simp [cparam,id_eq] <;>ring
  · simp only [Pi.pow_apply,id_eq]
    field_simp [rp.ne'] <;>ring

theorem exact_J {r:ℝ}(rp:0<r)(rh:r<1):
    J (cparam r)=4*π*r^4*(3-r^2)/(1-r^2)^3:=by
  have d:0<1-r^2:=by nlinarith
  have A:= (J_parameter (cparam_pos rp rh)).comp r (cparam_jet rp)
  have B:HasDerivAt (fun t:ℝ=>2*π*t^3/(1-t^2)) (2*π*r^2*(3-r^2)/(1-r^2)^2) r:=by
    convert (((hasDerivAt_id r).pow 3).const_mul (2*π)).div
      ((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_id r).pow 2)) d.ne' using 1
    · funext t;rfl
    · simp only [Pi.pow_apply,Pi.sub_apply,id_eq]
      field_simp [d.ne'] <;>ring
  have H: (fun t=>moment (cparam t) 2)=ᶠ[𝓝 r] fun t=>2*π*t^3/(1-t^2):=by
    filter_upwards [Ioo_mem_nhds rp rh] with t ht
    exact exact_moment ht.1 ht.2 (cparam_pos ht.1 ht.2) (cparam_relation ht.1) 2
  have Q:=A.unique (B.congr_of_eventuallyEq H)
  field_simp [rp.ne',d.ne'] at Q ⊢
  linear_combination Q

theorem actual_Killing_response {s:ℝ}(sp:0<s)(C:ℝ):
    project C (cosh s)=2*C*π^2/3*exp (-s)^4*(3-exp (-s)^2)/(1-exp (-s)^2)^3:=by
  obtain ⟨rp,rh,cp,H⟩:=actual_radial_time sp
  have P:cosh s=cparam (exp (-s)):=by
    unfold cparam
    apply (eq_div_iff (show 2*exp (-s)≠0 by positivity)).2
    linear_combination H
  rw [actual_projection_formula cp,I2_I1 cp,I1_J cp,P,exact_J rp rh]
  ring

theorem measured_transverse_sum {r:ℝ}(rp:0<r)(rh:r<1):
    HasSum (fun n:ℕ=>((n:ℝ)+1)*(n+3)*r^(4+2*n))
      (r^4*(3-r^2)/(1-r^2)^3):=by
  have p:0≤r^2:=by positivity
  have q:r^2<1:=by nlinarith
  have d:0<1-r^2:=sub_pos.mpr q
  have Z:‖r^2‖<1:=by simpa [Real.norm_of_nonneg p] using q
  have A:HasSum (fun n:ℕ=>(n:ℝ)^2*(r^2)^n) (r^2*(1+r^2)/(1-r^2)^3):=
    hasSum_sq_mul_geometric_of_norm_lt_one Z
  have B:HasSum (fun n:ℕ=>(n:ℝ)*(r^2)^n) (r^2/(1-r^2)^2):=
    hasSum_coe_mul_geometric_of_norm_lt_one Z
  have H:=((A.add (B.mul_left 4)).add ((hasSum_geometric_of_lt_one p q).mul_left 3)).mul_left (r^4)
  convert H using 1
  · funext n
    rw [pow_add,pow_mul]
    ring
  · field_simp [d.ne'] <;>ring

theorem true_Killing_dictionary {L g2 s:ℝ}(lp:0<L)(gp:0<g2)(sp:0<s):
    HasSum (fun n=>poleWeight L g2 1 n*exp (-s)^(4+2*n))
      (project (6*L/(π^2*g2)) (cosh s)):=by
  obtain ⟨rp,rh,_,_⟩:=actual_radial_time sp
  have H:=(measured_transverse_sum rp rh).mul_left (4*L/g2)
  simp_rw [true_pole_weight lp gp]
  rw [actual_Killing_response sp]
  convert H using 1
  · funext n;push_cast;ring
  · field_simp [pi_ne_zero,gp.ne'] <;>ring

#print axioms exact_J
#print axioms actual_Killing_response
#print axioms true_Killing_dictionary
end AdS5CFT4.Gauge.CurrentCylinder.Killing
