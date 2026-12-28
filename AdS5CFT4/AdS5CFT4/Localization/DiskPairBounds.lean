import AdS5CFT4.Localization.DiskPairSubleading
/-! # Uniform finite-separation bounds on the actual selected BF exchange
The exact density of the two independent hemispheres is squeezed
by the positive chordal kernel and its convex axial comparison.
The sharp lower bound uses the true first moment of F over the
whole pair of disk charts. It reproduces the first subleading
far-distance coefficient but is valid at every nonzero separation.
The bound concerns the canonical BF exchange only, not the complete
connected correlator or the Gross–Ooguri saddle transition.
-/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.DiskPairBounds
open DiskPairKernel DiskPairFarLimit DiskPairMoment DiskPairSubleading
def u(R T e:ℝ)(p:Pair):ℝ:=1+e^2*Fpair R T p
def v(R T e:ℝ):ℝ:=1+e^2*(R^2+T^2)
theorem u_pos(R T e:ℝ)(p:Pair):0<u R T e p:=by
  unfold u Fpair F planeSq;positivity
theorem v_pos(R T e:ℝ):0<v R T e:=by unfold v;positivity
theorem tangent {a b:ℝ}(A:0<a)(B:0<b):
    1/b^2-2*(a-b)/b^3≤1/a^2:=by
  have P:0≤(a-b)^2*(2*a+b)/(a^2*b^3):=by positivity
  have E:1/a^2-(1/b^2-2*(a-b)/b^3)=(a-b)^2*(2*a+b)/(a^2*b^3):=by
    field_simp [A.ne',B.ne'] <;>ring
  linarith only [P,E]
theorem density_squeeze {R T:ℝ}(R0:0<R)(T0:0<T)(e:ℝ)(p:Pair):
    c R T/(u R T e p)^2≤density R T e p ∧ density R T e p≤c R T:=by
  let a:=u R T e p
  let d:=D R T e p
  have A:0<a:=u_pos R T e p
  have B:1≤d:=D_bound R T e p
  have B0:0<d:=lt_of_lt_of_le zero_lt_one B
  have C:0≤c R T:=by unfold c;positivity
  have S:0<sqrt d:=sqrt_pos.2 B0
  have F0:0≤Fpair R T p:=by unfold Fpair F planeSq;positivity
  have H:d≤a^2:=by
    unfold d a u D dbar ebar bbar Fpair
    nlinarith only [sq_nonneg (2*e^2*p.1.1*p.2.1)]
  have J:a≤d:=by
    change u R T e p≤D R T e p
    rw [D_eq]
    unfold u
    nlinarith only [mul_nonneg (sq_nonneg e) F0,mul_nonneg (by positivity : 0≤e^4) (gap_nonneg R T p)]
  have K:sqrt d≤a:=by
    exact (sq_le_sq₀ (sqrt_nonneg _) A.le).1 (by rw [sq_sqrt B0.le];exact H)
  have L:d*sqrt d≤a^2*a:=mul_le_mul H K S.le (sq_nonneg a)
  have M:a≤d*sqrt d:=J.trans (by nlinarith only [mul_nonneg B0.le (sub_nonneg.mpr (one_le_sqrt.2 B))])
  change c R T/a^2≤c R T*a/(d*sqrt d) ∧ c R T*a/(d*sqrt d)≤c R T
  constructor
  · apply (div_le_div_iff₀ (sq_pos_of_pos A) (mul_pos B0 S)).2
    nlinarith only [mul_le_mul_of_nonneg_left L C]
  · apply (div_le_iff₀ (mul_pos B0 S)).2
    exact mul_le_mul_of_nonneg_left M C
def affine(R T e:ℝ)(p:Pair):ℝ:=
  c R T*((1/(v R T e)^2)-2*(u R T e p-v R T e)/(v R T e)^3)
theorem affine_le {R T:ℝ}(R0:0<R)(T0:0<T)(e:ℝ)(p:Pair):
    affine R T e p≤density R T e p:=by
  apply le_trans _ (density_squeeze R0 T0 e p).1
  unfold affine
  calc
    _≤c R T*(1/(u R T e p)^2):=mul_le_mul_of_nonneg_left (tangent (u_pos R T e p) (v_pos R T e)) (by unfold c;positivity)
    _=_:=by ring
theorem affine_expansion(R T e:ℝ)(p:Pair):
    affine R T e p=c R T/(v R T e)^2-(2*c R T*e^2/(v R T e)^3)*(Fpair R T p-(R^2+T^2)):=by
  unfold affine u v
  ring
theorem centered_i {R T:ℝ}(R0:0<R)(T0:0<T):
    Integrable (fun p:Pair ↦Fpair R T p-(R^2+T^2)) (pair R T):=
  (F_i R0 T0).sub (integrable_const _)
theorem centered_exact {R T:ℝ}(R0:0<R)(T0:0<T):
    (∫p:Pair,Fpair R T p-(R^2+T^2) ∂pair R T)=0:=by
  rw [integral_sub (F_i R0 T0) (integrable_const _),F_moment R0 T0,integral_const,smul_eq_mul,pair_mass R0.le T0.le]
  ring
theorem affine_i {R T:ℝ}(R0:0<R)(T0:0<T)(e:ℝ):
    Integrable (affine R T e) (pair R T):=by
  have H:Integrable (fun p:Pair ↦c R T/(v R T e)^2-(2*c R T*e^2/(v R T e)^3)*(Fpair R T p-(R^2+T^2))) (pair R T):=
    (integrable_const _).sub ((centered_i R0 T0).const_mul _)
  simpa only [←affine_expansion] using H
theorem affine_value {R T:ℝ}(R0:0<R)(T0:0<T)(e:ℝ):
    (∫p,affine R T e p ∂pair R T)=2*R^2*T^2/(v R T e)^2:=by
  simp only [affine_expansion]
  rw [integral_sub (integrable_const _) ((centered_i R0 T0).const_mul _),integral_const_mul,centered_exact R0 T0,mul_zero,sub_zero,
    integral_const,smul_eq_mul,pair_mass R0.le T0.le]
  unfold c
  field_simp [pi_ne_zero,(v_pos R T e).ne'] <;>ring
theorem scaled_bounds {R T:ℝ}(R0:0<R)(T0:0<T)(e:ℝ):
    2*R^2*T^2/(v R T e)^2≤scaledIntegral R T e ∧
    scaledIntegral R T e≤2*R^2*T^2:=by
  constructor
  · rw [←affine_value R0 T0 e]
    exact integral_mono (affine_i R0 T0 e) (density_i R0 T0 e) (affine_le R0 T0 e)
  · calc
      scaledIntegral R T e≤∫p:Pair,c R T ∂pair R T:=
        integral_mono (density_i R0 T0 e) (integrable_const _) (fun p ↦(density_squeeze R0 T0 e p).2)
      _=2*R^2*T^2:=by
        rw [integral_const,smul_eq_mul,pair_mass R0.le T0.le]
        unfold c;field_simp [pi_ne_zero] <;>ring
theorem true_bounds {R T d:ℝ}(R0:0<R)(T0:0<T)(D0:0<d):
    2*R^2*T^2/(d^2+R^2+T^2)^2≤exchange R T d ∧
    exchange R T d≤2*R^2*T^2/d^4:=by
  have E:0<1/d:=one_div_pos.mpr D0
  have S:=scaled_bounds R0 T0 (1/d)
  have X:=exchange_exact R0 T0 E
  rw [one_div_div,div_one] at X
  have A:(1/d)^4*(2*R^2*T^2/(v R T (1/d))^2)=2*R^2*T^2/(d^2+R^2+T^2)^2:=by
    unfold v
    field_simp [D0.ne',show d^2+R^2+T^2≠0 by positivity] <;>ring
  have B:(1/d)^4*(2*R^2*T^2)=2*R^2*T^2/d^4:=by ring
  rw [X,←A,←B]
  exact ⟨mul_le_mul_of_nonneg_left S.1 (by positivity),mul_le_mul_of_nonneg_left S.2 (by positivity)⟩
#print axioms density_squeeze
#print axioms true_bounds
end AdS5CFT4.Localization.DiskPairBounds
