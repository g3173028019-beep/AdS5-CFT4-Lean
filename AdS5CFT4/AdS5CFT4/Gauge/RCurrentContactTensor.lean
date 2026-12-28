import AdS5CFT4.Protected.RCurrentNormalization
import Mathlib.Analysis.InnerProductSpace.Calculus
/-! # Transverse differential extension really restricts to the measured current tensor
Compute actual Fréchet-coordinate Hessians of |x|⁻⁴. The four-dimensional trace
is essential: the coefficient in the protected source/Wick convention is 1/12. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDistribution
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.MaxwellSource Real Filter
open scoped Topology
def axis (i:Idx):E4:=EuclideanSpace.single i 1
def D (i:Idx) (f:E4→ℝ) (x:E4):ℝ:=fderiv ℝ f x (axis i)
def P (k:ℕ) (x:E4):ℝ:=((‖x‖^2)^k)⁻¹
private def gradCL (k:ℕ) (x:E4):E4→L[ℝ]ℝ:=
  (-(k:ℝ)*(‖x‖^2)^(k-1)/((‖x‖^2)^k)^2) • (2 • innerSL ℝ x)
private lemma radialD (k:ℕ) {x:E4} (h:x≠0):HasFDerivAt (P k) (gradCL k x) x:=by
  have n:‖x‖≠0:=norm_ne_zero_iff.mpr h
  have H:=((hasDerivAt_pow k (‖x‖^2)).inv (pow_ne_zero k (pow_ne_zero 2 n))).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  convert H using 1
  · rfl
  · unfold gradCL;congr 2;ring
private lemma evaluate (k:ℕ) {x:E4} (h:x≠0) (i:Idx) (hk:0<k):
    gradCL k x (axis i)= -2*k*x i*P (k+1) x:=by
  have n:‖x‖≠0:=norm_ne_zero_iff.mpr h
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [gradCL,P,axis,innerSL_apply_apply,EuclideanSpace.inner_single_right,smul_eq_mul,pow_succ]
  field_simp [n] <;>ring

theorem gradient {x:E4} (h:x≠0) (i:Idx):D i (P 2) x= -4*x i*P 3 x:=by
  rw [D,(radialD 2 h).fderiv,evaluate 2 h i (by decide)];norm_num

private lemma coord_axis (i j:Idx):axis j i=eta i j:=by
  by_cases H:i=j
  · subst j;simp [axis,eta]
  · simp [axis,eta,EuclideanSpace.single,PiLp.single_apply,H,Ne.symm H]

theorem hessian {x:E4} (h:x≠0) (i j:Idx):D j (D i (P 2)) x=
    -4*eta i j*P 3 x+24*x i*x j*P 4 x:=by
  have near:D i (P 2)=ᶠ[𝓝 x](fun y:E4=> -4*y i*P 3 y):=(eventually_ne_nhds h).mono (fun y hy=>gradient hy i)
  have co:HasFDerivAt (fun y:E4=>y i) (PiLp.proj 2 (fun _:Idx=>ℝ) i) x:=
    (PiLp.proj 2 (fun _:Idx=>ℝ) i:E4→L[ℝ]ℝ).hasFDerivAt
  have F:=(co.const_mul (-4)).mul (radialD 3 h)
  change fderiv ℝ (D i (P 2)) x (axis j)=_
  rw [near.fderiv_eq (𝕜:=ℝ)]
  change fderiv ℝ ((fun y:E4=> -4*y i)*P 3) x (axis j)=_
  rw [F.fderiv]
  change (-4*x i)*(gradCL 3 x (axis j))+P 3 x*(-4*axis j i)=_
  rw [evaluate 3 h j (by decide),coord_axis];norm_num;ring

def transverse (i j:Idx) (f:E4→ℝ) (x:E4):ℝ:=
  eta i j*(∑k:Idx,D k (D k f) x)-D j (D i f) x
theorem separated {x:E4} (h:x≠0) (i j:Idx):transverse i j (P 2) x/12=twoPoint x 0 i j:=by
  unfold transverse;simp_rw [hessian h]
  have S: (∑ k:Idx,(-4*eta k k*P 3 x+24*x k*x k*P 4 x))=8*P 3 x:=by
    simp only [eta,ite_true,Finset.sum_add_distrib,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have K:(∑k:Idx,24*x k*x k*P 4 x)=24*(∑k:Idx,(x k)^2)*P 4 x:=by
      simp [Fin.sum_univ_four];ring
    rw [K,←EuclideanSpace.real_norm_sq_eq]
    unfold P;field_simp [norm_ne_zero_iff.mpr h] <;>ring
  rw [S];simp [twoPoint,I2,P,dist_eq_norm]
  field_simp [norm_ne_zero_iff.mpr h] <;>ring
#print axioms hessian
#print axioms separated
end AdS5CFT4.Gauge.RDistribution
