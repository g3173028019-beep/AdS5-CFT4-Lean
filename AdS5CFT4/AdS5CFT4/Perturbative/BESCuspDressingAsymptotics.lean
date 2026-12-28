import AdS5CFT4.Perturbative.BESCuspDressingShift
/-! # A uniform g¹⁰ remainder on an actual weak-coupling neighborhood.
No g-dependent hidden constant remains in the first dressing shift. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real Filter
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false
def Fcap:ℝ:=2*(1+2*moment 1)
def Dcap:ℝ:=2*(moment 2)^2*(1+4*moment 1*Fcap)
def shiftCap:ℝ:=64*((4*Dcap*moment 1+((7/3)*moment 4+4*moment 2*moment 1*Fcap)*moment 2+
  (4/3)*moment 2*moment 4)/2+moment 2*moment 4/2)
theorem Fcap_pos:0<Fcap:=by unfold Fcap;positivity [(moment_pos 1 (by decide))]
theorem Dcap_pos:0<Dcap:=by unfold Dcap;positivity [(moment_pos 1 (by decide)),(moment_pos 2 (by decide)),Fcap_pos]
theorem small_half:∀ᶠ g:ℝ in 𝓝 0,|g|≤1 ∧ contraction g (fullKernel g)<1/2:=by
  have C:Continuous (fun g:ℝ=>contraction g (fullKernel g)):=by unfold contraction fullKernel major;fun_prop
  have L:Tendsto (fun g:ℝ=>contraction g (fullKernel g)) (𝓝 0) (𝓝 0):=by
    simpa [contraction] using (C.continuousAt (x:=0)).tendsto
  have A:∀ᶠ g:ℝ in 𝓝 0,|g|≤1:=by
    apply Filter.Eventually.mono (Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)) (fun x X=>abs_le.mpr ⟨X.1.le,X.2.le⟩)
  exact A.and (L.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)))
theorem Fcap_bound (g:ℝ) (H:contraction g (fullKernel g)<1) (G:g^2≤1)
    (S:contraction g (fullKernel g)<1/2):‖fullSolution g H‖≤Fcap:=by
  have M:0≤moment 1:=(moment_pos 1 (by decide)).le
  have P:0<1-contraction g (fullKernel g):=sub_pos.mpr H
  have A:=solve_norm g (fullKernel g) H
  change ‖fullSolution g H‖≤(1+2*g^2*moment 1)/(1-contraction g (fullKernel g)) at A
  apply A.trans
  apply (div_le_iff₀ P).mpr
  unfold Fcap
  have B:2*g^2*moment 1≤2*moment 1:=by nlinarith [mul_le_mul_of_nonneg_right G M]
  nlinarith [mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤1-contraction g (fullKernel g) by linarith) (show 0≤2*(1+2*moment 1) by positivity)]
theorem Dcap_bound (g:ℝ) (H:contraction g (fullKernel g)<1) (G:g^2≤1)
    (S:contraction g (fullKernel g)<1/2):D g H≤g^4*Dcap:=by
  have M:0≤moment 1:=(moment_pos 1 (by decide)).le
  have E:4*g^2*moment 1≤contraction g (fullKernel g):=by
    change 4*g^2*moment 1≤4*g^2*(1+2*g^2*moment 1)*moment 1
    nlinarith [show 0≤8*g^4*(moment 1)^2 by positivity]
  have P:0<1-4*g^2*moment 1:=by linarith
  apply (D_bound g H).trans
  apply (div_le_iff₀ P).mpr
  have A:1+4*g^2*moment 1*‖fullSolution g H‖≤1+4*moment 1*Fcap:=by
    apply add_le_add (le_refl _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (show 4*g^2≤4 by linarith) M) (Fcap_bound g H G S) (norm_nonneg _) (by positivity)
  have B:=mul_le_mul_of_nonneg_left A (show 0≤g^4*(moment 2)^2 by positivity)
  have C:=mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤1-4*g^2*moment 1 by linarith) (show 0≤g^4*Dcap by positivity [Dcap_pos])
  exact B.trans ((show g^4*(moment 2)^2*(1+4*moment 1*Fcap)=g^4*Dcap*(1/2) by unfold Dcap;ring).le.trans C)
theorem shift_uniform (g:ℝ) (H:contraction g (fullKernel g)<1) (G:g^2≤1)
    (S:contraction g (fullKernel g)<1/2):
    |16*g^2*fullSolution g H 0-16*g^2*mainSolution g H 0+128*g^8*(zeta 3)^2|≤g^10*shiftCap:=by
  have A:residueA g H≤g^6*(4*Dcap):=by unfold residueA;exact (mul_le_mul_of_nonneg_left (Dcap_bound g H G S) (show 0≤4*g^2 by positivity)).trans_eq (by ring)
  have B:residueB g H≤g^6*((7/3)*moment 4+4*moment 2*moment 1*Fcap):=by
    unfold residueB
    calc _≤(7/3)*g^6*moment 4+4*g^6*moment 2*moment 1*Fcap:=add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (Fcap_bound g H G S)
        (show 0≤4*g^6*moment 2*moment 1 by positivity [(moment_pos 2 (by decide)).le,(moment_pos 1 (by decide)).le]))
         _=_:=by ring
  apply (actual_dressing_shift g H).trans
  calc
    _≤64*g^4*((g^6*(4*Dcap)*moment 1+g^6*((7/3)*moment 4+4*moment 2*moment 1*Fcap)*moment 2+
      residueC g*moment 4)/2+g^6*moment 2*moment 4/2):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add _ (le_refl _)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply add_le_add _ (le_refl _)
      exact add_le_add (mul_le_mul_of_nonneg_right A (moment_pos 1 (by decide)).le) (mul_le_mul_of_nonneg_right B (moment_pos 2 (by decide)).le)
    _=_:=by unfold residueC shiftCap;ring
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.shift_uniform
