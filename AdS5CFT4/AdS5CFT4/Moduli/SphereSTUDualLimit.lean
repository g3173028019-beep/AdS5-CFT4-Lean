import AdS5CFT4.Moduli.SphereSTUDualAsymptotic
/-! Exact UV large-angular-momentum test sequence, not a full
spectrum. The horizon-gauge chemical potential χ=Ainf is the
same measured source as in the free ordinary ensemble. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUDualProbe
open Real SphereSTUOne Filter Set
open scoped Topology

theorem invr2_zero:Tendsto (fun r:ℝ=>1/r^2) atTop (𝓝 0):=by
  simpa [one_div,inv_pow] using (tendsto_inv_atTop_zero : Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).pow 2
theorem t_limit(q:ℝ):Tendsto (t q) atTop (𝓝 0):=by
  unfold t
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop q
    (tendsto_pow_atTop (by decide:2≠0):Tendsto (fun r:ℝ=>r^2) atTop atTop))
theorem radius_ratio{q:ℝ}(qp:0≤q):Tendsto (fun r:ℝ=>r^2/(r^2+q)) atTop (𝓝 1):=by
  have J:=((t_limit q).const_mul q).const_sub 1
  simp at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  unfold t
  field_simp [(denom_pos qp rp).ne'] <;>ring

theorem W_limit(q h:ℝ):Tendsto (W q h) atTop (𝓝 1):=by
  have I:=(invr2_zero.const_mul (mAt 1 q h)).const_sub 1
  have J:=(((I.mul (t_limit q)).const_add 1).mul ((t_limit q).const_add 1)).sqrt
  change Tendsto (fun r=>sqrt ((1+(1-mAt 1 q h/r^2)*t q r)*(1+t q r))) _ _
  simpa [div_eq_mul_inv] using J

theorem genuine_rem_limit{q:ℝ}(qp:0≤q)(h:ℝ):Tendsto (rem q h) atTop (𝓝 (remLimit q h)):=by
  have A:=(t_limit q).const_mul (q^2) |>.sub_const q
  have ratio:=radius_ratio qp
  have B:=((ratio.const_mul (mAt 1 q h)).mul ((t_limit q).const_add 1)).div
     (((W_limit q h).add_const 1).add (t_limit q)) (by norm_num)
  have C:=ratio.const_mul (aAt 1 q h)
  have E:=((A.sub B).add C).add_const (h^4)
  convert E using 1
  · funext r;simp only [Pi.div_apply];unfold rem t;ring
  · unfold remLimit;ring

theorem true_large_charge_energy{q h:ℝ}(qp:0≤q)(hp:0<h):
    Tendsto (fun r=>trialEnergy q h r-(1-Ainf q h)*r^2) atTop (𝓝 (remLimit q h)):=by
  apply (genuine_rem_limit qp h).congr'
  filter_upwards [eventually_gt_atTop h] with r hr
  rw [exact_trial_remainder qp hp hr];ring

theorem chi_sq_excess{q h:ℝ}(qp:0≤q)(hp:0<h):
    Ainf q h^2-1=h^2*(q-1)/(h^2+q):=by
  unfold Ainf potential
  rw [div_pow,a_square one_pos hp qp]
  norm_num
  field_simp [(denom_pos qp hp).ne'] <;>ring
theorem chi_gt_one_iff{q h:ℝ}(qp:0≤q)(hp:0<h):
    1<Ainf q h ↔ 1<q:=by
  have E:=chi_sq_excess qp hp
  have N:0≤Ainf q h:=by unfold Ainf potential aAt;positivity [denom_pos qp hp]
  constructor
  · intro C
    have V:0<Ainf q h^2-1:=by nlinarith
    rw [E,div_pos_iff_of_pos_right (denom_pos qp hp)] at V
    by_contra hq
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) (by linarith))) V
  · intro C
    have V:0<h^2*(q-1)/(h^2+q):=by positivity [sub_pos.mpr C,denom_pos qp hp]
    rw [←E] at V
    by_contra hχ
    have M:Ainf q h^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt hχ)) (show 0≤1+Ainf q h by linarith)]
    linarith

theorem probe_runaway{q h:ℝ}(qp:1<q)(hp:0<h):Tendsto (trialEnergy q h) atTop atBot:=by
  have Q:0≤q:=by linarith
  have χ:1<Ainf q h:=(chi_gt_one_iff Q hp).mpr qp
  have L:Tendsto (fun r:ℝ=>(1-Ainf q h)*r^2) atTop atBot:=
    (tendsto_pow_atTop (by decide:2≠0):Tendsto (fun r:ℝ=>r^2) atTop atTop).const_mul_atTop_of_neg (by linarith)
  have E:=true_large_charge_energy Q hp
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [(tendsto_atBot.mp L (b-remLimit q h-1)),E.eventually_lt_const (show remLimit q h<remLimit q h+1 by linarith)] with r hr er
  linarith

theorem threshold_constant{h:ℝ}(hp:0<h):
    Ainf 1 h=1 ∧ Tendsto (trialEnergy 1 h) atTop (𝓝 (h^4/2)):=by
  have E:=chi_sq_excess (q:=1) (by norm_num) hp
  norm_num at E
  have N:0≤Ainf 1 h:=by unfold Ainf potential aAt;positivity
  have C:Ainf 1 h=1:=by nlinarith
  have A:aAt 1 1 h=h^2+1:=by
    unfold Ainf potential at C
    exact (div_eq_one_iff_eq (by positivity)).mp C
  have D:remLimit 1 h=h^4/2:=by
    unfold remLimit mAt
    rw [A]
    norm_num
    ring
  refine ⟨C,?_⟩
  have L:=true_large_charge_energy (q:=1) (by norm_num) hp
  simpa [C,D] using L

#print axioms true_large_charge_energy
#print axioms chi_gt_one_iff
#print axioms probe_runaway
#print axioms threshold_constant
end AdS5CFT4.Moduli.SphereSTUDualProbe
