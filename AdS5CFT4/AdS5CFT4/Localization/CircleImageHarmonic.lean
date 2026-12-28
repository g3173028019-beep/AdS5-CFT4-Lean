import AdS5CFT4.Localization.CircleImageAverage
import AdS5CFT4.Localization.CircleImageJets
/-! # Real second derivatives of the actual infinite periodic image sum
The central Laplacian cancellation alone is insufficient. Around
any positive noncompact radius r, use a fixed lower radius r/2
to dominate radial jets by the already-summable image profile.
For shifts of z by less than r, squared reference distance is
at most three times the shifted one, so the same fixed image
profile (times 3^p and the local jet constants) dominates both
periodic derivatives. Actual Mathlib termwise derivative theorem
on a preconnected open interval gives first and second derivatives
of the original infinite series. Only then sum the central PDE.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.CircleImageHarmonic
open CircleImageKernel CircleImageAverage CircleImageJets

def term(p r L z:ℝ)(n:ℤ):ℝ:=kernel p r (z+L*n)
theorem term_scale(p:ℝ){r L:ℝ}(R:0<r)(L0:0<L)(z:ℝ)(n:ℤ):
    term p r L z n=r^(-2*p)*scaled p (L/r) (z/L+n):=by
  unfold term
  rw [kernel_as_scaled p R]
  unfold scaled
  congr 2
  field_simp [R.ne',L0.ne']
  <;>ring
theorem term_summable{p r L:ℝ}(P:1 ≤ p)(R:0<r)(L0:0<L)(z:ℝ):
    Summable (term p r L z):=by
  exact ((actual_summable P (div_pos L0 R) (z/L)).mul_left _).congr
    (fun n↦(term_scale p R L0 z n).symm)
theorem decreasing_distance{p a b c d:ℝ}(P:0 ≤ p)(A:0<denom a b)(H:denom a b ≤ denom c d):
    kernel p c d ≤ kernel p a b:=
  Real.rpow_le_rpow_of_nonpos A H (neg_nonpos.mpr P)

theorem shift_dist{r L z x:ℝ}(R:0<r)(X:z-r<x∧x<z+r)(n:ℤ):
    denom r (z+L*n) ≤ 3*denom r (x+L*n):=by
  have Q:(z-x)^2 ≤ r^2:=by
    nlinarith only [mul_nonneg (show 0 ≤ r-(z-x) by linarith [X.1]) (show 0 ≤ r+(z-x) by linarith [X.2])]
  unfold denom
  nlinarith only [Q,sq_nonneg ((x+L*n)-(z-x))]
theorem shift_kernel_bound{p r L z x:ℝ}(P:0 ≤ p)(R:0<r)(X:z-r<x∧x<z+r)(n:ℤ):
    term p r L x n ≤ 3^p*term p r L z n:=by
  have A:0<denom r (z+L*n):=by unfold denom;positivity
  have B:0<denom r (z+L*n)/3:=by positivity
  have D:denom r (z+L*n)/3 ≤ denom r (x+L*n):=by linarith [shift_dist (L:=L) R X n]
  have K:=Real.rpow_le_rpow_of_nonpos B D (neg_nonpos.mpr P)
  rw [Real.div_rpow A.le (by norm_num:0 ≤ (3:ℝ)),Real.rpow_neg (by norm_num:0 ≤ (3:ℝ))] at K
  unfold term kernel
  change (denom r (x+L*n))^(-p) ≤ 3^p*(denom r (z+L*n))^(-p)
  simpa [div_inv_eq_mul,mul_comm] using K

/-- Shared genuine derivative extraction, used with radial and angular
slices below. Bounds on both jets, on an actual open interval, justify
the derivative of the actual derivative of the infinite sum. -/
theorem two_derivatives{f f1 f2:ℤ→ℝ→ℝ}{u1 u2:ℤ→ℝ}{s:Set ℝ}{x:ℝ}
    (O:IsOpen s)(C:IsPreconnected s)(X:x∈s)
    (S0:Summable (fun n↦f n x))(S1:Summable u1)(S2:Summable u2)
    (J1:∀n y,y∈s→HasDerivAt (f n) (f1 n y) y)
    (J2:∀n y,y∈s→HasDerivAt (f1 n) (f2 n y) y)
    (B1:∀n y,y∈s→‖f1 n y‖ ≤ u1 n)(B2:∀n y,y∈s→‖f2 n y‖ ≤ u2 n):
    HasDerivAt (fun y↦∑'n,f n y) (∑'n,f1 n x) x ∧
    HasDerivAt (fun y↦deriv (fun z↦∑'n,f n z) y) (∑'n,f2 n x) x ∧
    Summable (fun n↦f1 n x) ∧ Summable (fun n↦f2 n x):=by
  have D1(y:ℝ)(Y:y∈s):HasDerivAt (fun z↦∑'n,f n z) (∑'n,f1 n y) y:=
    hasDerivAt_tsum_of_isPreconnected S1 O C J1 B1 X S0 Y
  have Q1:Summable (fun n↦f1 n x):=Summable.of_norm_bounded S1 (fun n↦B1 n x X)
  have Q2:Summable (fun n↦f2 n x):=Summable.of_norm_bounded S2 (fun n↦B2 n x X)
  have D2:=hasDerivAt_tsum_of_isPreconnected S2 O C J2 B2 X Q1 X
  have E:(fun y↦deriv (fun z↦∑'n,f n z) y)=ᶠ[𝓝 x](fun y↦∑'n,f1 n y):=by
    filter_upwards [O.mem_nhds X] with y Y
    exact (D1 y Y).deriv
  exact ⟨D1 x X,D2.congr_of_eventuallyEq E,Q1,Q2⟩

def radial1(p L z:ℝ)(n:ℤ)(x:ℝ):ℝ:=jet1 p (z+L*n) x
def radial2(p L z:ℝ)(n:ℤ)(x:ℝ):ℝ:=jet2 p (z+L*n) x
theorem radial_jets{p r L:ℝ}(P:1 ≤ p)(R:0<r)(L0:0<L)(z:ℝ):
    HasDerivAt (fun x↦physical p x L z) (∑'n,radial1 p L z n r) r ∧
    HasDerivAt (fun x↦deriv (fun y↦physical p y L z) x) (∑'n,radial2 p L z n r) r ∧
    Summable (fun n↦radial1 p L z n r) ∧ Summable (fun n↦radial2 p L z n r):=by
  let a:=r/2
  have A:0<a:=by unfold a;positivity
  let C1:=2*p/a
  let C2:=(2*p+4*p*(p+1))/a^2
  have B1:0 ≤ C1:=by unfold C1;positivity
  have B2:0 ≤ C2:=by unfold C2;positivity
  have S:=term_summable P A L0 z
  let f:ℤ→ℝ→ℝ:=fun n x↦kernel p (z+L*n) x
  have F(x:ℝ):(∑'n,f n x)=physical p x L z:=by
    unfold f physical
    apply tsum_congr;intro n;exact kernel_sym p _ _
  have S0:Summable (fun n↦f n r):=(term_summable P R L0 z).congr (fun n↦kernel_sym p r _)
  have X:r∈Ioi a:=Set.mem_Ioi.mpr (by unfold a;linarith)
  have D(n:ℤ)(x:ℝ)(X:x∈Ioi a):a^2 ≤ denom (z+L*n) x:=by
    have X0:=Set.mem_Ioi.mp X
    unfold denom
    nlinarith only [mul_nonneg (sub_nonneg.mpr X0.le) (show 0 ≤ x+a by linarith),sq_nonneg (z+L*n)]
  have J1(n:ℤ)(x:ℝ)(X:x∈Ioi a):HasDerivAt (f n) (radial1 p L z n x) x:=
    kernel_first p (lt_of_lt_of_le (by positivity) (D n x X))
  have J2(n:ℤ)(x:ℝ)(X:x∈Ioi a):HasDerivAt (radial1 p L z n) (radial2 p L z n x) x:=
    kernel_second p (lt_of_lt_of_le (by positivity) (D n x X))
  have K(n:ℤ)(x:ℝ)(X:x∈Ioi a):kernel p (z+L*n) x ≤ term p a L z n:=by
    have X0:=Set.mem_Ioi.mp X
    unfold term
    apply decreasing_distance (by linarith:0 ≤ p) (by unfold denom;positivity)
    unfold denom
    nlinarith only [mul_nonneg (sub_nonneg.mpr X0.le) (show 0 ≤ x+a by linarith)]
  have U1(n:ℤ)(x:ℝ)(X:x∈Ioi a):‖radial1 p L z n x‖ ≤ C1*term p a L z n:=by
    rw [Real.norm_eq_abs]
    exact (first_bound (show 0 ≤ p by linarith) A (D n x X)).trans (mul_le_mul_of_nonneg_left (K n x X) B1)
  have U2(n:ℤ)(x:ℝ)(X:x∈Ioi a):‖radial2 p L z n x‖ ≤ C2*term p a L z n:=by
    rw [Real.norm_eq_abs]
    exact (second_bound (show 0 ≤ p by linarith) A (D n x X)).trans (mul_le_mul_of_nonneg_left (K n x X) B2)
  have H:=two_derivatives isOpen_Ioi (convex_Ioi a).isPreconnected X S0 (S.mul_left C1) (S.mul_left C2) J1 J2 U1 U2
  simpa only [F] using H

def circle1(p r L:ℝ)(n:ℤ)(x:ℝ):ℝ:=jet1 p r (x+L*n)
def circle2(p r L:ℝ)(n:ℤ)(x:ℝ):ℝ:=jet2 p r (x+L*n)
theorem circle_jets{p r L:ℝ}(P:1 ≤ p)(R:0<r)(L0:0<L)(z:ℝ):
    HasDerivAt (fun x↦physical p r L x) (∑'n,circle1 p r L n z) z ∧
    HasDerivAt (fun x↦deriv (fun y↦physical p r L y) x) (∑'n,circle2 p r L n z) z ∧
    Summable (fun n↦circle1 p r L n z) ∧ Summable (fun n↦circle2 p r L n z):=by
  let f:ℤ→ℝ→ℝ:=fun n x↦term p r L x n
  let C1:=2*p/r
  let C2:=(2*p+4*p*(p+1))/r^2
  have B1:0 ≤ C1:=by unfold C1;positivity
  have B2:0 ≤ C2:=by unfold C2;positivity
  have S:=term_summable P R L0 z
  have X:z∈Ioo (z-r) (z+r):=⟨by linarith,by linarith⟩
  have D(n:ℤ)(x:ℝ):r^2 ≤ denom r (x+L*n):=by unfold denom;linarith [sq_nonneg (x+L*n)]
  have J1(n:ℤ)(x:ℝ)(_X:x∈Ioo (z-r) (z+r)):HasDerivAt (f n) (circle1 p r L n x) x:=by
    have H:=kernel_first p (lt_of_lt_of_le (by positivity) (D n x))
    have Q:=H.comp x ((hasDerivAt_id' x).add_const (L*n))
    simpa [f,term,circle1,Function.comp_def] using Q
  have J2(n:ℤ)(x:ℝ)(_X:x∈Ioo (z-r) (z+r)):HasDerivAt (circle1 p r L n) (circle2 p r L n x) x:=by
    have H:=kernel_second p (lt_of_lt_of_le (by positivity) (D n x))
    have Q:=H.comp x ((hasDerivAt_id' x).add_const (L*n))
    unfold circle1 circle2
    simpa [Function.comp_def] using Q
  have U1(n:ℤ)(x:ℝ)(X:x∈Ioo (z-r) (z+r)):‖circle1 p r L n x‖ ≤ (C1*3^p)*term p r L z n:=by
    rw [Real.norm_eq_abs]
    have H:=first_bound (show 0 ≤ p by linarith) R (D n x)
    exact H.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (shift_kernel_bound (show 0≤p by linarith) (L:=L) R X n) B1)
  have U2(n:ℤ)(x:ℝ)(X:x∈Ioo (z-r) (z+r)):‖circle2 p r L n x‖ ≤ (C2*3^p)*term p r L z n:=by
    rw [Real.norm_eq_abs]
    have H:=second_bound (show 0 ≤ p by linarith) R (D n x)
    apply H.trans
    change C2*term p r L x n≤(C2*3^p)*term p r L z n
    calc _ ≤ C2*(3^p*term p r L z n) := mul_le_mul_of_nonneg_left (shift_kernel_bound (show 0≤p by linarith) (L:=L) R X n) B2
         _ = _ := by ring
  exact two_derivatives isOpen_Ioo (convex_Ioo (z-r) (z+r)).isPreconnected X S
    (S.mul_left _) (S.mul_left _) J1 J2 U1 U2
theorem actual_periodic_harmonic{p r L:ℝ}(P:1 ≤ p)(R:0<r)(L0:0<L)(z:ℝ):
    deriv (fun x↦deriv (fun y↦physical p y L z) x) r+
    deriv (fun x↦deriv (fun y↦physical p r L y) x) z+
    2*p/r*deriv (fun y↦physical p y L z) r=0:=by
  obtain ⟨D,D2,S,S2⟩:=radial_jets P R L0 z
  obtain ⟨E,E2,U,U2⟩:=circle_jets P R L0 z
  rw [D.deriv,D2.deriv,E2.deriv,←Summable.tsum_add S2 U2,←tsum_mul_left,
    ←Summable.tsum_add (S2.add U2) (S.mul_left (2*p/r))]
  unfold radial1 radial2 circle2
  simp_rw [central_harmonic p R]
  simp
#print axioms two_derivatives
#print axioms radial_jets
#print axioms circle_jets
#print axioms actual_periodic_harmonic
end AdS5CFT4.Localization.CircleImageHarmonic
