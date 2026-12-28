import AdS5CFT4.Moduli.CoulombInstantonScalar
import AdS5CFT4.Protected.BulkSourceNormalization
/-! Actual finite four-dimensional covariant scalar kinetic
integral for the constrained instanton profile. Reuse the
independently integrated true 4d source mass at powers 3,4;
no radial ansatz normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInstanton
open AdS5CFT4.Localization.BPSTConnection
open AdS5CFT4.Protected.Witten
open Real MeasureTheory Set Filter
open scoped BigOperators Topology

def bulkPow (ρ:ℝ)(k:ℕ)(x:E4):ℝ:=1/(‖x‖^2+ρ^2)^k

theorem actual_peak_three {ρ:ℝ}(rp:0<ρ)(x:E4):
    boundaryPeak 3 ρ 0 x=(2*ρ^2/π^2)*bulkPow ρ 3 x:=by
  have dp:0<‖x‖^2+ρ^2:=by positivity
  unfold boundaryPeak scalarBulkKernel bulkPow
  rw [mass_four (by norm_num: (2:ℝ)<3),dist_zero_left]
  norm_num [Real.rpow_neg_eq_inv_rpow]
  field_simp [rp.ne',dp.ne',Real.pi_ne_zero] <;>ring

theorem actual_peak_four {ρ:ℝ}(rp:0<ρ)(x:E4):
    boundaryPeak 4 ρ 0 x=(6*ρ^4/π^2)*bulkPow ρ 4 x:=by
  have dp:0<‖x‖^2+ρ^2:=by positivity
  unfold boundaryPeak scalarBulkKernel bulkPow
  rw [mass_four (by norm_num: (2:ℝ)<4),dist_zero_left]
  norm_num
  field_simp [dp.ne',Real.pi_ne_zero] <;>ring

theorem actual_inv_three {ρ:ℝ}(rp:0<ρ):
    (∫x:E4,bulkPow ρ 3 x)=π^2/(2*ρ^2):=by
  have H:=boundaryPeak_integral (d:=3) (by norm_num) rp (0:E4)
  simp_rw [actual_peak_three rp,integral_const_mul] at H
  apply (eq_div_iff (by positivity: (2*ρ^2:ℝ)≠0)).mpr
  have H1:=congrArg (fun y:ℝ=>y*π^2) H
  field_simp [Real.pi_ne_zero] at H1
  linarith

theorem actual_inv_four {ρ:ℝ}(rp:0<ρ):
    (∫x:E4,bulkPow ρ 4 x)=π^2/(6*ρ^4):=by
  have H:=boundaryPeak_integral (d:=4) (by norm_num) rp (0:E4)
  simp_rw [actual_peak_four rp,integral_const_mul] at H
  apply (eq_div_iff (by positivity: (6*ρ^4:ℝ)≠0)).mpr
  have H1:=congrArg (fun y:ℝ=>y*π^2) H
  field_simp [Real.pi_ne_zero] at H1
  linarith

def moment(ρ:ℝ)(x:E4):ℝ:=ρ^4*‖x‖^2/(‖x‖^2+ρ^2)^4

theorem moment_identity {ρ:ℝ}(rp:0<ρ)(x:E4):
    moment ρ x=ρ^4*(bulkPow ρ 3 x-ρ^2*bulkPow ρ 4 x):=by
  have dp:0<‖x‖^2+ρ^2:=by positivity
  unfold moment bulkPow
  field_simp [dp.ne'] <;>ring

theorem actual_moment_integral {ρ:ℝ}(rp:0<ρ):
    (∫x:E4,moment ρ x)=π^2*ρ^2/3:=by
  have I3:Integrable (bulkPow ρ 3):=Integrable.of_integral_ne_zero (by rw [actual_inv_three rp];positivity)
  have I4:Integrable (bulkPow ρ 4):=Integrable.of_integral_ne_zero (by rw [actual_inv_four rp];positivity)
  simp_rw [moment_identity rp]
  rw [integral_const_mul,integral_sub I3 (I4.const_mul (ρ^2)),integral_const_mul,actual_inv_three rp,actual_inv_four rp]
  field_simp [rp.ne'] <;>ring

def actualKinetic(ρ:ℝ)(v:Color)(x:E4):ℝ:=
  ∑i:Fin 4,∑a:Fin 3,(covGradient ρ v (fun j=>x j) i a)^2

theorem actual_kinetic_ae {ρ:ℝ}(rp:0<ρ)(v:Color):
    actualKinetic ρ v =ᵐ[(volume:Measure E4)] fun x=>12*scalarSq v*moment ρ x:=by
  filter_upwards [volume.ae_ne (0:E4)] with x hx
  have E:n2 (fun j=>x j)=‖x‖^2:=by rw [EuclideanSpace.real_norm_sq_eq];rfl
  have xp:0<n2 (fun j=>x j):=by rw [E];exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  unfold actualKinetic moment
  rw [actual_scalar_norm rp v _ xp]
  unfold D
  rw [E]
  ring

theorem actual_full_kinetic {ρ:ℝ}(rp:0<ρ)(v:Color):
    (∫x:E4,actualKinetic ρ v x)=4*π^2*ρ^2*scalarSq v:=by
  rw [integral_congr_ae (actual_kinetic_ae rp v),integral_const_mul,actual_moment_integral rp]
  ring

-- Anti-Hermitian color generators with -Tr(t_a t_b)=δ_ab/2.
-- With scalar action -1/g² Tr(Dφ Dφ), the coefficient is 1/(2g²).
def liftingAction(ρ g:ℝ)(v:Color):ℝ:=(1/(2*g^2))*∫x:E4,actualKinetic ρ v x

theorem actual_lifting_action {ρ g:ℝ}(rp:0<ρ)(gp:0<g)(v:Color):
    liftingAction ρ g v=2*π^2*ρ^2*scalarSq v/g^2:=by
  unfold liftingAction
  rw [actual_full_kinetic rp]
  field_simp [gp.ne'] <;>ring

theorem size_lift_strict {ρ1 ρ2 g:ℝ}(p1:0<ρ1)(h:ρ1<ρ2)(gp:0<g)(v:Color)
    (vn:0<scalarSq v):liftingAction ρ1 g v<liftingAction ρ2 g v:=by
  rw [actual_lifting_action p1 gp,actual_lifting_action (p1.trans h) gp]
  apply div_lt_div_of_pos_right _ (by positivity)
  have p:0<2*π^2*scalarSq v:=by positivity
  have hn:ρ1^2<ρ2^2:=by nlinarith
  nlinarith [mul_lt_mul_of_pos_left hn p]

#print axioms actual_full_kinetic
#print axioms actual_lifting_action
#print axioms size_lift_strict
end AdS5CFT4.Moduli.CoulombInstanton
