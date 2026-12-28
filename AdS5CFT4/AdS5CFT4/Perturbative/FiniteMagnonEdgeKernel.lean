import Mathlib

/-! Actual boundary layer of the finite travelling giant-magnon
turning point. The elementary positive kernel is integrated by a
true primitive rather than assuming a formal elliptic asymptotic. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnonEdge
open Real Set Filter MeasureTheory
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def w(c θ:ℝ):ℝ:=sqrt c*sin θ
def z(a x:ℝ):ℝ:=sqrt (a+x^2)
def ideal(a x:ℝ):ℝ:=a/(z a x*(z a x+x)^2)
def ratio(a x:ℝ):ℝ:=a/(z a x+x)^2
abbrev rightZero:Filter ℝ:=𝓝[>] (0:ℝ)

theorem z_pos {a:ℝ}(A:0<a)(x:ℝ):0<z a x:=sqrt_pos.mpr (by positivity)
theorem z_sq {a:ℝ}(A:0<a)(x:ℝ):(z a x)^2=a+x^2:=sq_sqrt (by positivity)
theorem z_gt_abs {a:ℝ}(A:0<a)(x:ℝ):|x|<z a x:=by
  rw [←sqrt_sq_eq_abs]
  exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)
theorem z_add_pos {a:ℝ}(A:0<a)(x:ℝ):0<z a x+x:=by
  have H:=z_gt_abs A x
  linarith [neg_le_abs x]

theorem z_jet {a:ℝ}(A:0<a)(x:ℝ):
    HasDerivAt (z a) (x/z a x) x:=by
  have E:=(((hasDerivAt_pow 2 x).const_add a).sqrt (by positivity : a+x^2≠0))
  convert E using 1 <;> unfold z <;> norm_num <;>
    field_simp [sqrt_ne_zero'.mpr (show 0<a+x^2 by positivity)] <;>ring

theorem ratio_jet {a:ℝ}(A:0<a)(x:ℝ):
    HasDerivAt (ratio a) (-2*ideal a x) x:=by
  have F:=((z_jet A x).add (hasDerivAt_id x)).pow 2
  have D: z a x+x≠0:=(z_add_pos A x).ne'
  have Z: z a x≠0:=(z_pos A x).ne'
  have H:=(hasDerivAt_const x a).div F (pow_ne_zero 2 D)
  convert H using 1
  · funext y;rfl
  · unfold ideal
    simp only [Pi.pow_apply,Pi.add_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    change -2*(a/(z a x*(z a x+x)^2))=
      (0*(z a x+x)^2-a*(2*(z a x+x)*(x/z a x+1)))/((z a x+x)^2)^2
    field_simp [D,Z] <;>ring

theorem ideal_cont {a:ℝ}(A:0<a):Continuous (ideal a):=by
  have Z:Continuous (z a):=continuous_iff_continuousAt.mpr (fun x=>(z_jet A x).continuousAt)
  unfold ideal
  exact continuous_const.div (Z.mul ((Z.add continuous_id).pow 2))
    (fun x=>mul_ne_zero (z_pos A x).ne' (pow_ne_zero 2 (z_add_pos A x).ne'))

theorem ideal_nonneg{a:ℝ}(A:0<a)(x:ℝ):0 ≤ ideal a x:=by
  unfold ideal
  exact div_nonneg A.le (mul_nonneg (z_pos A x).le (sq_nonneg _))

theorem weighted_ideal_bound{a:ℝ}(A:0<a){x:ℝ}(X:0 ≤ x):
    x^2*ideal a x ≤ sqrt a:=by
  have Z:0<z a x:=z_pos A x
  have D:0<z a x+x:=z_add_pos A x
  have V:sqrt a ≤ z a x:=sqrt_le_sqrt (by linarith [sq_nonneg x])
  have R:(x/(z a x+x))^2 ≤ 1:=by
    have T:0 ≤ x/(z a x+x):=div_nonneg X D.le
    have U:x/(z a x+x) ≤ 1:=(div_le_one D).mpr (by linarith)
    nlinarith
  have E:a/z a x ≤ sqrt a:=by
    apply (div_le_iff₀ Z).mpr
    have H:=mul_le_mul_of_nonneg_left V (sqrt_nonneg a)
    rwa [←pow_two,sq_sqrt A.le] at H
  calc
    _ = (a/z a x)*(x/(z a x+x))^2:=by unfold ideal;field_simp [Z.ne',D.ne'] <;>ring
    _  ≤  sqrt a:=(mul_le_of_le_one_right (by positivity) R).trans E

theorem exact_weighted_mass{a c:ℝ}(A:0<a)(C:0<c):
    (∫ θ in (0:ℝ)..(Real.pi/2),ideal a (w c θ)*(sqrt c*cos θ))=
      (1-ratio a (sqrt c))/2:=by
  have H(θ:ℝ):HasDerivAt (w c) (sqrt c*cos θ) θ:=
    (Real.hasDerivAt_sin θ).const_mul (sqrt c)
  have F(θ:ℝ):HasDerivAt (fun θ=> -(ratio a (w c θ))/2)
      (ideal a (w c θ)*(sqrt c*cos θ)) θ:=by
    convert (((ratio_jet A (w c θ)).comp θ (H θ)).neg.div_const 2) using 1
    · funext t; simp [Function.comp_def] <;> ring
    · ring
  have K:Continuous (fun θ=>ideal a (w c θ)*(sqrt c*cos θ)):=
    ((ideal_cont A).comp (by unfold w;fun_prop)).mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>F θ) (K.intervalIntegrable _ _)]
  have R:ratio a 0=1:=by
    unfold ratio z
    simp [sq_sqrt A.le,A.ne']
  simp [w,R]
  ring

def mass(a c:ℝ):ℝ:=∫ θ in (0:ℝ)..(Real.pi/2),ideal a (w c θ)
def weightedMass(a c:ℝ):ℝ:=∫ θ in (0:ℝ)..(Real.pi/2),ideal a (w c θ)*(cos θ)

theorem mass_compare {a c:ℝ}(A:0<a)(C:0<c):
    0 ≤ mass a c-weightedMass a c ∧
      mass a c-weightedMass a c ≤ Real.pi/2*sqrt a/c:=by
  have I:Continuous (fun θ=>ideal a (w c θ)):=(ideal_cont A).comp (by unfold w;fun_prop)
  have J:Continuous (fun θ=>ideal a (w c θ)*cos θ):=I.mul continuous_cos
  unfold mass weightedMass
  rw [←intervalIntegral.integral_sub (I.intervalIntegrable ..) (J.intervalIntegrable ..)]
  have E(θ:ℝ)(θm:θ∈Icc (0:ℝ) (Real.pi/2)):0 ≤ ideal a (w c θ)-ideal a (w c θ)*cos θ ∧
      ideal a (w c θ)-ideal a (w c θ)*cos θ ≤ sqrt a/c:=by
    have K:0 ≤ cos θ:=cos_nonneg_of_mem_Icc ⟨by linarith [θm.1,Real.pi_pos],θm.2⟩
    have L:0 ≤ sin θ:=sin_nonneg_of_nonneg_of_le_pi θm.1 (by linarith [θm.2,Real.pi_pos])
    have T:0 ≤ w c θ:=by unfold w;positivity
    have S:=weighted_ideal_bound A T
    have W:w c θ^2=c*sin θ^2:=by unfold w;rw [mul_pow,sq_sqrt C.le]
    have Q:1-cos θ ≤ sin θ^2:=by
      nlinarith [sin_sq_add_cos_sq θ,cos_le_one θ,mul_nonneg K (sub_nonneg.mpr (cos_le_one θ))]
    refine ⟨by nlinarith [mul_nonneg (ideal_nonneg A (w c θ)) (sub_nonneg.mpr (cos_le_one θ))],?_⟩
    apply (le_div_iff₀ C).mpr
    have Y:=mul_le_mul_of_nonneg_left Q (ideal_nonneg A (w c θ))
    rw [W] at S
    nlinarith [mul_le_mul_of_nonneg_right Y C.le]
  have P:0 ≤ Real.pi/2:=by positivity
  refine ⟨intervalIntegral.integral_nonneg P (fun θ M=>(E θ M).1),?_⟩
  have F:Continuous (fun _ : ℝ=>sqrt a/c):=continuous_const
  have T:=intervalIntegral.integral_mono_on P ((I.sub J).intervalIntegrable (μ:=volume) 0 (Real.pi/2))
    (F.intervalIntegrable (μ:=volume) 0 (Real.pi/2)) (fun θ M=>(E θ M).2)
  simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm,div_eq_mul_inv,mul_assoc] using T

#print axioms exact_weighted_mass
#print axioms mass_compare
end AdS5CFT4.Perturbative.FiniteMagnonEdge
