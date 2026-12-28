import AdS5CFT4.Perturbative.HubbardFiniteImage
import Mathlib.Topology.Order.IntermediateValue

/-! Existence and uniform exponential approach of the
selected quarter-turn finite-ring bound branch at fixed
positive coupling and physical hopping. The length may be
chosen along the physical momentum/twist branch; existence
below is in the reduced equation with b held fixed. No
claim of uniqueness near the dissolution threshold. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hubbard
open Set Filter Real
open scoped Topology

def residue(b U:ℝ)(L:ℕ)(r:ℝ):ℝ:=
  b*(r⁻¹-r)-U*(1-r^(2*L))/(1+r^(2*L))

theorem infinite_contact {b U:ℝ}(B:0<b)(V:0<U):
    b*((rho b U)⁻¹-rho b U)=U:=by
  have H:=bulk B V
  rw [←contact B V] at H
  have R:rho b U≠0:=(rho_interval B V).1.ne'
  field_simp [R]
  nlinarith

theorem residue_left {b U:ℝ}(B:0<b)(V:0<U)(L:ℕ):
    0≤residue b U L (rho b U):=by
  unfold residue
  rw [infinite_contact B V]
  have R:(0:ℝ)≤rho b U:=(rho_interval B V).1.le
  have Z:0≤(rho b U)^(2*L):=pow_nonneg R _
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (by linarith : 0<1+(rho b U)^(2*L))).2
  nlinarith [mul_nonneg V.le Z]

theorem residue_continuous {b U R:ℝ}(B:0<b)(V:0<U)(L:ℕ):
    ContinuousOn (residue b U L) (Icc (rho b U) R):=by
  have A:ContinuousOn (fun r:ℝ=>r⁻¹) (Icc (rho b U) R):=
    continuous_id.continuousOn.inv₀ (fun r hr => (lt_of_lt_of_le (rho_interval B V).1 hr.1).ne')
  have P:ContinuousOn (fun r:ℝ=>r^(2*L)) (Icc (rho b U) R):=
    continuous_id.continuousOn.pow _
  have C:ContinuousOn (fun r:ℝ=>U*(1-r^(2*L))/(1+r^(2*L))) (Icc (rho b U) R):=
    ((continuousOn_const.sub P).const_mul U).div (continuousOn_const.add P)
      (fun r hr=>ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
        (pow_nonneg ((rho_interval B V).1.trans_le hr.1).le _)))
  exact ((A.sub continuous_id.continuousOn).const_mul b).sub C

theorem residue_right {b U R:ℝ}(B:0<b)(V:0<U)(A:rho b U<R)(C:R<1):
    ∀ᶠ L:ℕ in atTop,residue b U L R<0:=by
  have P:0<R:=(rho_interval B V).1.trans A
  have I:R⁻¹<(rho b U)⁻¹:=(inv_lt_inv₀ P (rho_interval B V).1).2 A
  have K:b*(R⁻¹-R)-U<0:=by
    rw [←infinite_contact B V]
    exact sub_neg.mpr (mul_lt_mul_of_pos_left (by linarith) B)
  have S:Tendsto (fun n:ℕ=>R^(2*n)) atTop (𝓝 0):=by
    simp_rw [pow_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith)
  have Q:Tendsto (fun n:ℕ=>U*(1-R^(2*n))/(1+R^(2*n))) atTop (𝓝 U):=by
    have E:=(((tendsto_const_nhds (x:=1)).sub S).const_mul U).div
      ((tendsto_const_nhds (x:=1)).add S) (by norm_num : (1:ℝ)+0≠0)
    convert E using 1
    simp
  have F:Tendsto (fun n:ℕ=>residue b U n R) atTop (𝓝 (b*(R⁻¹-R)-U)):=
    tendsto_const_nhds.sub Q
  exact F.eventually_lt_const K

theorem ring_energy_infinite {b U:ℝ}(B:0<b)(V:0<U):
    ringEnergy b U (rho b U)=energy b U:=by
  unfold ringEnergy
  have H:=infinite_contact B V
  rw [←contact B V]
  linarith

theorem actual_finite_root {b U R:ℝ}(B:0<b)(V:0<U)(A:rho b U<R)(C:R<1):
    ∀ᶠ L:ℕ in atTop,∃r∈Icc (rho b U) R,
      residue b U L r=0 ∧
      r-rho b U≤(2*U/b)*R^(2*L) ∧
      |ringEnergy b U r-energy b U|≤2*U*R^(2*L):=by
  filter_upwards [residue_right B V A C] with L K
  obtain ⟨r,hr,E⟩:=intermediate_value_Icc' A.le (residue_continuous B V L)
    (show (0:ℝ)∈Icc (residue b U L R) (residue b U L (rho b U)) from
      ⟨K.le,residue_left B V L⟩)
  have RN:0<r:=(rho_interval B V).1.trans_le hr.1
  have I:r⁻¹≤(rho b U)⁻¹:=(inv_le_inv₀ RN (rho_interval B V).1).2 hr.1
  have T:0≤r^(2*L):=by positivity
  have Q:b*((rho b U)⁻¹-rho b U)-b*(r⁻¹-r)=
      2*U*r^(2*L)/(1+r^(2*L)):=by
    unfold residue at E
    rw [infinite_contact B V,sub_eq_zero.mp E]
    field_simp [show 1+r^(2*L)≠0 by positivity] <;>ring
  have S:2*U*r^(2*L)/(1+r^(2*L))≤2*U*R^(2*L):=by
    calc _≤2*U*r^(2*L):=div_le_self (by positivity) (by linarith)
         _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ RN.le hr.2 _) (by positivity)
  have X:=mul_nonneg B.le (sub_nonneg.mpr I)
  have Y:=mul_nonneg B.le (sub_nonneg.mpr hr.1)
  refine ⟨r,hr,E,?_,?_⟩
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ B).2
    nlinarith [Q,S,X]
  · rw [←ring_energy_infinite B V,abs_le]
    unfold ringEnergy
    constructor <;>nlinarith [Q,S,X,Y]

/-- The real IVT root indeed produces a nonzero finite-image
state satisfying the actual selected contact equation. -/
theorem actual_root_contact {b U r:ℝ}{L:ℕ}(R:0<r)(S:r<1)(H:1≤L)
    (E:residue b U L r=0):
    image r L 0≠0 ∧
    (b:ℂ)*(image r L 1-Complex.I*image r L (L-1))=(ringEnergy b U r:ℂ)*image r L 0:=by
  constructor
  · rw [contact_image]
    have T:(r:ℝ)^L<1:=by simpa using pow_lt_one₀ R.le S (show L≠0 by omega)
    have P:0<(1-(r^L)^2:ℝ):=by nlinarith [pow_nonneg R.le L]
    have Q: (1-winding r L^2:ℂ)≠0:=by
      unfold winding;rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub]
      exact_mod_cast P.ne'
    exact div_ne_zero Q (image_den_ne r L)
  · rw [finite_contact_iff b U r L R H]
    unfold residue at E
    have T:=congrArg Complex.ofReal (sub_eq_zero.mp E)
    push_cast at T
    unfold winding
    rw [show 2*L=L*2 by omega,pow_mul] at T
    exact T.symm

#print axioms actual_finite_root
#print axioms actual_root_contact
end AdS5CFT4.Perturbative.Hubbard
