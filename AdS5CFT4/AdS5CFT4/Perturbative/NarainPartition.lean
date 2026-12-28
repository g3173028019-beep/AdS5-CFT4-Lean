import AdS5CFT4.Perturbative.NarainWindingModular
import AdS5CFT4.Perturbative.NarainRadiusDuality

/-! Free compact-boson torus partition with the physical nonzero
oscillator determinant |η|⁻² supplied independently. Actual
Hamiltonian lattice, winding saddles and modular covariance are
proved; no interacting AdS-circle duality is inferred. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Complex

def compactZ(k:ℝ)(τ:ℂ):ℂ:=hamZ k τ.re τ.im/(‖ModularForm.eta τ‖^2:ℝ)
def compactWinding(k:ℝ)(τ:ℂ):ℂ:=windZ k τ.re τ.im/(‖ModularForm.eta τ‖^2:ℝ)

theorem compact_eq {k:ℝ}(hk:0<k){τ:ℂ}(h:0<τ.im):compactZ k τ=compactWinding k τ:=by
  unfold compactZ compactWinding
  rw [winding_hamiltonian_equality hk h]

theorem etaT_norm : ‖GSO.EtaTphase‖=1:=by
  unfold GSO.EtaTphase
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.div_im,Complex.div_re,Complex.normSq_apply]

theorem eta_norm_T(τ:ℂ):‖ModularForm.eta (τ+1)‖=‖ModularForm.eta τ‖:=by
  rw [GSO.eta_T,norm_mul,etaT_norm,one_mul]

theorem eta_normSq_S {τ:ℂ}(h:0<τ.im):
    ‖ModularForm.eta (GSO.Sarg τ)‖^2=‖τ‖*‖ModularForm.eta τ‖^2:=by
  rw [GSO.eta_S h,norm_mul,mul_pow]
  have H:=congrArg norm (GSO.eta_root_sq τ)
  simp only [norm_pow,norm_mul,norm_neg,norm_I,one_mul] at H
  rw [H]

theorem compactWinding_T(k:ℝ)(τ:ℂ):compactWinding k (τ+1)=compactWinding k τ:=by
  unfold compactWinding
  rw [windZ_T,eta_norm_T]

theorem compactWinding_S {k:ℝ}(hk:0<k){τ:ℂ}(h:0<τ.im):
    compactWinding k (GSO.Sarg τ)=compactWinding k τ:=by
  unfold compactWinding
  rw [windZ_S hk h,eta_normSq_S h]
  push_cast
  have H:(‖τ‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr (GSO.upper_ne_zero h)
  have E:(‖ModularForm.eta τ‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero h)
  field_simp [H,E]

theorem compact_T {k:ℝ}(hk:0<k){τ:ℂ}(h:0<τ.im):
    compactZ k (τ+1)=compactZ k τ:=by
  have H:0<(τ+1).im:=by simpa using h
  rw [compact_eq hk H,compact_eq hk h,compactWinding_T]

theorem compact_S {k:ℝ}(hk:0<k){τ:ℂ}(h:0<τ.im):
    compactZ k (GSO.Sarg τ)=compactZ k τ:=by
  have H:0<(GSO.Sarg τ).im:=by
    rw [GSO.im_Sarg]
    exact div_pos h (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (GSO.upper_ne_zero h)))
  rw [compact_eq hk H,compact_eq hk h,compactWinding_S hk h]

theorem ham_dual_weight {k:ℝ}(hk:0<k)(x y:ℝ)(z:ℤ×ℤ):
    hamWeight (1/k) x y z=hamWeight k x y (z.2,z.1):=by
  unfold hamWeight
  congr 1
  push_cast
  have H:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  field_simp [H]
  ring

theorem ham_dual{k:ℝ}(hk:0<k)(x y:ℝ):
    hamZ (1/k) x y=hamZ k x y:=by
  unfold hamZ
  rw [←(Equiv.prodComm ℤ ℤ).tsum_eq (hamWeight k x y)]
  exact tsum_congr (ham_dual_weight hk x y)

theorem compact_dual{k:ℝ}(hk:0<k)(τ:ℂ):compactZ (1/k) τ=compactZ k τ:=by
  unfold compactZ
  rw [ham_dual hk]

theorem radius_partition_dual {R α:ℝ}(hR:0<R)(hα:0<α)(τ:ℂ):
    compactZ ((dualR R α)^2/α) τ=compactZ (R^2/α) τ:=by
  have E:(dualR R α)^2/α=1/(R^2/α):=by
    unfold dualR
    field_simp [hR.ne',hα.ne']
  rw [E,compact_dual (by positivity)]

#print axioms compact_T
#print axioms compact_S
#print axioms radius_partition_dual
end AdS5CFT4.Perturbative.Narain
