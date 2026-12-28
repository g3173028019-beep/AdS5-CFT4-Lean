import AdS5CFT4.Gauge.STUCriticalBulkEOM
import AdS5CFT4.Gauge.STUCriticalBulkJets
/-! The same EF parameter tangent retains a fixed smooth horizon,
finite scalar values, vanishing regular horizon electric gauge
potential and fixed Hawking temperature. Its true horizon area
varies. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter AdS5CFT4.Moduli.STU
open scoped Topology
def fixedArea(T x:ℝ):ℝ:=hPath T x^3*root x
theorem positive_horizon_frame {T:ℝ}(tp:0<T)(x:ℝ):
    0<Xp T 0 x∧0<Cp T 0 x:=by
  have H:=Hp_pos tp (le_refl 0) x
  exact ⟨mul_pos (pow_pos (rPath_pos tp (le_refl 0) x) 2)
    (rpow_pos_of_pos H _),rpow_pos_of_pos H _⟩
theorem actual_horizon_F {T:ℝ}(tp:0<T)(x:ℝ):Fp T 0 x=0:=by
  unfold Fp lapse0 qPath MPath rPath H0
  rw [zero_add]
  have h:=hPath_pos tp x
  have E:hPath T x^2*(1+hPath T x^2*x^2/hPath T x^2)-
      hPath T x^4*(1+x^2)/hPath T x^2=0:=by field_simp [h.ne'];ring
  rw [E,zero_mul]
theorem actual_horizon_A {T:ℝ}(tp:0<T){x:ℝ}(xp:0<x):Ap T 0 x=0:=by
  rw [actual_Ap_is_original tp (le_refl 0) xp]
  unfold electro0 rPath
  rw [zero_add,sub_self,mul_zero]
theorem actual_critical_horizon_jets {T:ℝ}(tp:0<T):
    FDp T 0 criticalX=0∧ADp T 0 criticalX=0:=by
  have A:Ap T 0=ᶠ[𝓝 criticalX](fun _=>0):=
    (eventually_gt_nhds criticalX_pos).mono (fun x xp=>actual_horizon_A tp xp)
  constructor
  · have F:Fp T 0=(fun _=>0):=funext (actual_horizon_F tp)
    rw [←(actual_Fp_jet tp (le_refl 0) criticalX).deriv,F,deriv_const]
  · rw [←(actual_Ap_jet tp (le_refl 0) criticalX).deriv,A.deriv_eq,deriv_const]
theorem actual_horizon_nonaffinity_constant {T x:ℝ}(tp:0<T)(xp:0<x)(k:Ix):
    efChristoffel (fEF (Qp T x) (MPath T x) 1) (cEF (Qp T x)) (xEF (Qp T x) 1)
      (hPath T x) k .t .t=if k=.t then 2*π*T else 0:=by
  have H:=hPath_pos tp x
  have M:horizonM (Qp T x) (hPath T x)=MPath T x:=(single_horizon H xp).1
  rw [←M,actual_horizon_nonaffinity (by norm_num) H (actual_path_charge_nonneg T x)]
  rw [show Temp (Qp T x) 1 (hPath T x)=T by
    unfold Qp
    rw [(physical_state H xp (show 0<(1:ℝ) by norm_num)).1];exact (actual_fixed_temperature tp x).2.1]
theorem actual_horizon_area {T x:ℝ}(tp:0<T)(xp:0<x):
    sqrt (Xp T 0 x^3)=fixedArea T x:=by
  have H:=hPath_pos tp x
  have E:Xp T 0 x=xEF (Qp T x) 1 (hPath T x):=by
    unfold Xp qPath rPath
    rw [zero_add,←(actual_single_EF (h:=hPath T x) (x:=x) H).1]
    rfl
  rw [E,horizon_area (by norm_num) H (actual_path_charge_nonneg T x),one_pow,div_one]
  exact (single_horizon H xp).2.1
theorem actual_area_tangent {T:ℝ}(tp:0<T):
    HasDerivAt (fixedArea T) (-(fixedArea T criticalX)*criticalX/6) criticalX:=by
  unfold fixedArea
  apply (((actual_h_jet T criticalX).pow 3).mul (true_Hroot_jet criticalX)).congr_deriv
  rw [actual_critical_hD]
  have X:root criticalX^2=3:=by rw [show root criticalX^2=1+criticalX^2 from sq_sqrt (by positivity),criticalX_sq];norm_num
  norm_num
  field_simp [(root_pos criticalX).ne']
  ring_nf
  rw [X]
  ring
theorem nonzero_area_density {T:ℝ}(tp:0<T):deriv (fixedArea T) criticalX<0:=by
  rw [(actual_area_tangent tp).deriv]
  have H:0<fixedArea T criticalX:=by unfold fixedArea;positivity [hPath_pos tp criticalX,root_pos criticalX]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr H) criticalX_pos) (by norm_num)
#print axioms actual_critical_horizon_jets
#print axioms actual_horizon_nonaffinity_constant
#print axioms actual_area_tangent
#print axioms nonzero_area_density
end AdS5CFT4.Gauge.STUCritical
