import AdS5CFT4.Perturbative.GKPLongitudinalFoldRiccati
import Mathlib.Analysis.Calculus.LHopital

/-! Exact regular longitudinal zero-frequency fluctuation near the
true static-gauge fold. Reduction of order starts at the fold through
the *actual continuous* W²/(W')², not an integral of a singular ansatz.
Scope is a local open half interval and h=0. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set Filter MeasureTheory
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

theorem fold_neighborhood(p:Modulus):
    ∃d>0,∀x∈Ioo 0 d,radialVelocity p x≠0 ∧ accel p x≠0:=by
  have E:∀ᶠ x in 𝓝[>] 0,radialVelocity p x≠0 ∧ accel p x≠0:=by
    have A:∀ᶠ x in 𝓝 (0:ℝ),accel p x≠0:=
      (accel_jet p 0).continuousAt.eventually_ne (by rw [accel_at_fold];exact neg_ne_zero.mpr (foldScale_pos p).ne')
    filter_upwards [(W_slope_fold p).eventually_ne (neg_ne_zero.mpr (foldScale_pos p).ne'),
      A.filter_mono nhdsWithin_le_nhds] with x W V
    exact ⟨fun N=>W (by rw [N,zero_div]),V⟩
  exact (mem_nhdsGT_iff_exists_Ioo_subset.mp E)

def foldCoeff(p:Modulus)(x:ℝ):ℝ:=(radialVelocity p x)^2/(accel p x)^2
def foldPrimitive(p:Modulus)(x:ℝ):ℝ:=∫y in (0:ℝ)..x,foldCoeff p y
def longRegular(p:Modulus)(x:ℝ):ℝ:=foldQ p x*foldPrimitive p x
def longRegularVel(p:Modulus)(x:ℝ):ℝ:=
    foldQvel p x*foldPrimitive p x+radialVelocity p x/accel p x

theorem foldCoeff_contAt(p:Modulus)(x:ℝ)(N:accel p x≠0):ContinuousAt (foldCoeff p) x:=
  (((W_jet p x).pow 2).div ((accel_jet p x).pow 2) (pow_ne_zero 2 N)).continuousAt

theorem foldPrimitive_jet(p:Modulus){d:ℝ}(D:0<d)
    (H:∀y∈Ioo 0 d,radialVelocity p y≠0 ∧ accel p y≠0)
    {x:ℝ}(X:x∈Ico 0 d):HasDerivAt (foldPrimitive p) (foldCoeff p x) x:=by
  have A(y:ℝ)(Y:y∈Icc 0 x):accel p y≠0:=by
    rcases eq_or_lt_of_le Y.1 with Z|P
    · rw [←Z,accel_at_fold];exact neg_ne_zero.mpr (foldScale_pos p).ne'
    · exact (H y ⟨P,Y.2.trans_lt X.2⟩).2
  have C:ContinuousOn (foldCoeff p) (uIcc 0 x):=by
    rw [uIcc_of_le X.1]
    exact fun y Y=>(foldCoeff_contAt p y (A y Y)).continuousWithinAt
  have M:Measurable (foldCoeff p):=by
    have W:Continuous (radialVelocity p):=continuous_iff_continuousAt.mpr (fun t=>(W_jet p t).continuousAt)
    have V:Continuous (accel p):=continuous_iff_continuousAt.mpr (fun t=>(accel_jet p t).continuousAt)
    unfold foldCoeff
    exact (W.pow 2).measurable.div (V.pow 2).measurable
  exact intervalIntegral.integral_hasDerivAt_right C.intervalIntegrable
    M.aestronglyMeasurable.stronglyMeasurableAtFilter (foldCoeff_contAt p x (A x ⟨X.1,le_rfl⟩))

theorem actual_long_regular_jet(p:Modulus){d:ℝ}(D:0<d)
    (H:∀y∈Ioo 0 d,radialVelocity p y≠0 ∧ accel p y≠0)
    {x:ℝ}(X:x∈Ioo 0 d):HasDerivAt (longRegular p) (longRegularVel p x) x:=by
  obtain ⟨W,A⟩:=H x X
  have U:=(foldQ_jet p x W).mul (foldPrimitive_jet p D H ⟨X.1.le,X.2⟩)
  convert U using 1
  · rfl
  · unfold longRegularVel foldCoeff foldQ
    field_simp [W,A]
    <;>ring

theorem actual_long_regular_second(p:Modulus){d:ℝ}(D:0<d)
    (H:∀y∈Ioo 0 d,radialVelocity p y≠0 ∧ accel p y≠0)
    {x:ℝ}(X:x∈Ioo 0 d):
    HasDerivAt (longRegularVel p) (longV p x*longRegular p x) x:=by
  obtain ⟨W,A⟩:=H x X
  have U:=((foldQ_second p x W).mul (foldPrimitive_jet p D H ⟨X.1.le,X.2⟩)).add
    ((W_jet p x).div (accel_jet p x) A)
  convert U using 1
  · rfl
  · unfold longRegular foldCoeff foldQvel
    field_simp [W,A]
    linear_combination -(W_energy p x)

theorem actual_fold_wronskian(p:Modulus)(x:ℝ)(W:radialVelocity p x≠0)(A:accel p x≠0):
    foldQ p x*longRegularVel p x-foldQvel p x*longRegular p x=1:=by
  unfold longRegularVel longRegular foldQ
  field_simp [W,A]
  <;>ring

theorem foldCoeff_scaled_limit(p:Modulus):
    Tendsto (fun x:ℝ=>foldCoeff p x/x^2) (𝓝[>] 0) (𝓝 1):=by
  have E:Tendsto (accel p) (𝓝[>] 0) (𝓝 (-foldScale p)):=by
    rw [←accel_at_fold]
    exact (accel_jet p 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have H:=((W_slope_fold p).pow 2).div (E.pow 2) (pow_ne_zero _ (neg_ne_zero.mpr (foldScale_pos p).ne'))
  rw [div_self (pow_ne_zero _ (neg_ne_zero.mpr (foldScale_pos p).ne'))] at H
  apply H.congr'
  exact Eventually.of_forall (fun x=>by
    change (radialVelocity p x/x)^2/(accel p x)^2=foldCoeff p x/x^2
    rw [div_pow,foldCoeff]
    simp only [div_eq_mul_inv]
    ring)

theorem foldPrimitive_scaled_limit(p:Modulus):
    Tendsto (fun x:ℝ=>foldPrimitive p x/x^3) (𝓝[>] 0) (𝓝 (1/3)):=by
  obtain ⟨d,D,H⟩:=fold_neighborhood p
  have P:Tendsto (foldPrimitive p) (𝓝[>] 0) (𝓝 0):=by
    have C:HasDerivAt (foldPrimitive p) (foldCoeff p 0) 0:=foldPrimitive_jet p D H ⟨le_rfl,D⟩
    have E:=C.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simpa [foldPrimitive] using E
  have Z:Tendsto (fun x:ℝ=>x^3) (𝓝[>] 0) (𝓝 0):=by
    simpa using ((tendsto_id (α:=ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)) :
      Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0)).pow 3
  have V:Tendsto (fun x:ℝ=>foldCoeff p x/(3*x^2)) (𝓝[>] 0) (𝓝 (1/3)):=by
    have B: Tendsto (fun x:ℝ=>(foldCoeff p x/x^2)/3) (𝓝[>] 0) (𝓝 (1/3)) :=
      (foldCoeff_scaled_limit p).div_const 3
    apply B.congr'
    exact Eventually.of_forall (fun x=>by simp [div_eq_mul_inv,mul_inv_rev];ring)
  have J(x:ℝ):HasDerivAt (fun t:ℝ=>t^3) (3*x^2) x:=by
    convert ((hasDerivAt_id x).pow 3) using 1
    · rfl
    · norm_num
  exact HasDerivAt.lhopital_zero_right_on_Ioo D
    (fun x X=>foldPrimitive_jet p D H ⟨X.1.le,X.2⟩)
    (fun x _=>J x)
    (fun x X=>by positivity [X.1]) P Z V

theorem actual_long_regular_scaled_limit(p:Modulus):
    Tendsto (fun x:ℝ=>longRegular p x/x^2) (𝓝[>] 0) (𝓝 (1/3)):=by
  have H: Tendsto (fun x:ℝ=>(x*foldQ p x)*(foldPrimitive p x/x^3))
      (𝓝[>] 0) (𝓝 (1*(1/3))) :=(fold_quotient_limit p).mul (foldPrimitive_scaled_limit p)
  rw [one_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x X
  unfold longRegular
  field_simp [(show x>0 from X).ne']
  <;>ring

#print axioms actual_long_regular_second
#print axioms actual_fold_wronskian
#print axioms actual_long_regular_scaled_limit
end AdS5CFT4.Perturbative.GKP.Lame
