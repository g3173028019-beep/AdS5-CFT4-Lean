import AdS5CFT4.Moduli.D3EllipsoidFiveAxisNear
import AdS5CFT4.Moduli.D3ParallelSection
/-! Actual Cartesian log-warp gradient on the unique zero
spectator axis. The derivative is computed in the original
confocal root coordinates and feeds the existing genuine
worldvolume orthonormal sectional curvature. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Finset Filter Set
open scoped BigOperators Topology

def activeInvSum (a:R6)(j:Fin 6)(r:ℝ):ℝ:=∑i∈axes5 j,(r^2+a i)⁻¹

theorem near_radius_eq {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r):
    radiusSq a (nearObserver j r)=r^2:=
  radius_unique (five_axes_nonnegative az ap) (sq_pos_of_pos rp) (near_axis_confocal az rp)

theorem near_invP {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r)(i:Fin 6):
    invP a (nearObserver j r) i=(r^2+a i)⁻¹:=by
  rw [invP,near_radius_eq az ap rp]
  rfl

theorem near_z {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r)(i:Fin 6):
    z a (nearObserver j r) i=(if i=j then r⁻¹ else 0):=by
  unfold z
  rw [near_radius_eq az ap rp]
  by_cases h:i=j
  · subst i; simp [nearObserver,nearAxis,p,az]
    field_simp [rp.ne']
  · simp [nearObserver,nearAxis,h]

theorem near_sGrad {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r)(i:Fin 6):
    sGrad a (nearObserver j r) i=(if i=j then 2*r else 0):=by
  rw [sGrad,near_z az ap rp,near_axis_D az ap rp]
  split_ifs
  · field_simp [rp.ne']
  · ring

theorem near_momentE {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r):
    momentE a (nearObserver j r)=(r^4)⁻¹:=by
  unfold momentE
  have H(i:Fin 6):z a (nearObserver j r) i^2*invP a (nearObserver j r) i=
      if i=j then (r^4)⁻¹ else 0:=by
    rw [near_z az ap rp,near_invP az ap rp]
    by_cases h:i=j
    · subst i;simp [az,inv_pow]
      ring
    · simp [h]
  simp_rw [H]
  simp

theorem near_momentB {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r):
    momentB a (nearObserver j r)=activeInvSum a j r+(r^2)⁻¹:=by
  unfold momentB
  simp_rw [near_invP az ap rp]
  rw [←sum_erase_add univ (fun i=>(r^2+a i)⁻¹) (mem_univ j)]
  simp [activeInvSum,axes5,az]

theorem actual_near_log_gradient {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r)(i:Fin 6):
    G a (nearObserver j r) i=(if i=j then 1/r-r*activeInvSum a j r else 0):=by
  unfold G K
  rw [near_sGrad az ap rp,near_momentE az ap rp,near_momentB az ap rp,near_axis_D az ap rp,near_invP az ap rp]
  by_cases h:i=j
  · subst i;simp [az]
    field_simp [rp.ne'];ring
  · simp [h]

theorem actual_near_grad_norm {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r):
    Warp.norm2 (dA a (nearObserver j r))=((1/r-r*activeInvSum a j r)/4)^2:=by
  unfold Warp.norm2 dA
  have H(i:Fin 6):(G a (nearObserver j r) i/4)*(G a (nearObserver j r) i/4)=
      if i=j then ((1/r-r*activeInvSum a j r)/4)^2 else 0:=by
    rw [actual_near_log_gradient az ap rp]
    split_ifs <;>ring
  simp_rw [H]
  simp

theorem activeInv_continuous (a:R6)(j:Fin 6)(ap:∀i,i≠j→0<a i):Continuous (activeInvSum a j):=by
  unfold activeInvSum
  apply continuous_finsetSum
  intro i hi
  exact ((continuous_id.pow 2).add continuous_const).inv₀
    (fun r=>(add_pos_of_nonneg_of_pos (sq_nonneg r) (ap i (by simpa [axes5] using hi))).ne')

theorem actual_near_grad_scaled_limit {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i):
    Tendsto (fun r:ℝ=>r^2*Warp.norm2 (dA a (nearObserver j r))) (𝓝[>] 0) (𝓝 (1/16)):=by
  have C:Continuous (fun r:ℝ=>((1-r^2*activeInvSum a j r)/4)^2):=by
    have H:=activeInv_continuous a j ap
    fun_prop
  have H:Tendsto (fun r:ℝ=>((1-r^2*activeInvSum a j r)/4)^2) (𝓝 0) (𝓝 (1/16)):=by
    have H:((1-(0:ℝ)^2*activeInvSum a j 0)/4)^2=1/16:=by norm_num
    simpa only [H] using (C.continuousAt (x:=0)).tendsto
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
  rw [actual_near_grad_norm az ap hr]
  have hn:r≠0:=hr.ne'
  field_simp [hn] <;> ring

#print axioms actual_near_log_gradient
#print axioms actual_near_grad_scaled_limit
end AdS5CFT4.Moduli.Ellipsoid
