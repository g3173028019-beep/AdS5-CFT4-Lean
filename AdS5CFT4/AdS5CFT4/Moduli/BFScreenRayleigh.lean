import AdS5CFT4.Moduli.BFScreenEnergy
/-! The true BF=−4 static variational gap in the regular
source-free class. The Rayleigh infimum lies in [4/3,2] in
units πT, and any actual regular separated mode satisfies
the lower bound. The existence of a minimizing eigenfunction
in the full closed form domain is not inferred from this
inequality. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval

def rayleigh(A:RegularCore):ℝ:=energy A.Y A.D/weight A.Y
def gapSq:ℝ:=sInf (Set.range rayleigh)
def constantCore:RegularCore where
  Y:=fun _=>1
  D:=fun _=>0
  C:=continuousOn_const
  CD:=continuousOn_const
  deriv_interior:=fun z _=>hasDerivAt_const z 1
  nonzero:=⟨1/2,by norm_num,one_ne_zero⟩

theorem rayleigh_lower(A:RegularCore):4/3 ≤ rayleigh A:=by
  unfold rayleigh
  exact (le_div_iff₀ (core_weight_pos A)).mpr (by simpa using BF_core_lower A)

theorem constant_core_quotient:rayleigh constantCore=2:=by
  have E:energy constantCore.Y constantCore.D=1:=by
    unfold energy reg constantCore
    simp only [zero_pow (by decide:2≠0),mul_zero,zero_add,one_pow,mul_one]
    have H(z:ℝ)(hz:z∈Ioo (0:ℝ) 1):HasDerivAt (fun t:ℝ=>t^4) (4*z^3) z:=by
      convert hasDerivAt_pow 4 z using 1 <;>norm_num
    have I:ContinuousOn (fun t:ℝ=>t^4) (Icc 0 1):=by fun_prop
    have B:ContinuousOn (fun t:ℝ=>4*t^3) (Icc 0 1):=by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one I H (B.intervalIntegrable_of_Icc zero_le_one)]
    norm_num
  have W:weight constantCore.Y=1/2:=by
    unfold weight wt constantCore
    simp only [one_pow,mul_one]
    have H(z:ℝ)(hz:z∈Ioo (0:ℝ) 1):HasDerivAt (fun t:ℝ=>t^2/2) z z:=by
      convert (hasDerivAt_pow 2 z).div_const 2 using 1 <;>ring
    have I:ContinuousOn (fun t:ℝ=>t^2/2) (Icc 0 1):=by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one I H
      (continuousOn_id.intervalIntegrable_of_Icc zero_le_one)]
    norm_num
  rw [rayleigh,E,W]
  norm_num
theorem BF_screen_variational_bounds:4/3 ≤ gapSq ∧ gapSq ≤ 2:=by
  have N:(Set.range rayleigh).Nonempty:=⟨rayleigh constantCore,⟨constantCore,rfl⟩⟩
  have L:BddBelow (Set.range rayleigh):=⟨4/3,by rintro _ ⟨a,rfl⟩;exact rayleigh_lower a⟩
  constructor
  · exact le_csInf N (by rintro _ ⟨a,rfl⟩;exact rayleigh_lower a)
  · unfold gapSq
    rw [←constant_core_quotient]
    exact csInf_le L ⟨constantCore,rfl⟩

theorem actual_regular_mode_rayleigh(A:RegularCore)(m:ℝ)
    (E:∀z∈Ioo (0:ℝ) 1,HasDerivAt (flux A.Y A.D) (4*z^3*A.Y z-m^2*z*A.Y z) z):
    energy A.Y A.D=m^2*weight A.Y:=by
  have Y:=A.C
  have D:=A.CD
  have X:ContinuousOn (fun z:ℝ=>z) (Icc 0 1):=continuous_id.continuousOn
  have B:ContinuousOn f (Icc 0 1):=continuousOn_const.sub (X.pow 4)
  have C:ContinuousOn (fun z=>A.Y z*flux A.Y A.D z) (Icc (0:ℝ) 1):=Y.mul ((X.mul B).mul D)
  have R:=core_regular_density A
  have W:=core_weight_cont A
  have F(z:ℝ)(hz:z∈Ioo (0:ℝ) 1):HasDerivAt (fun z=>A.Y z*flux A.Y A.D z)
      (reg z (A.Y z) (A.D z)-m^2*wt z (A.Y z)) z:=by
    apply ((A.deriv_interior z hz).mul (E z hz)).congr_deriv
    unfold flux reg wt;ring
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C F
    ((R.sub (W.const_mul (m^2))).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_sub (R.intervalIntegrable_of_Icc zero_le_one) ((W.const_mul (m^2)).intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_const_mul] at I
  simp [flux,f] at I
  unfold energy weight
  linarith

theorem actual_regular_mode_gap(A:RegularCore){m:ℝ}(m0:0 ≤ m)
    (E:∀z∈Ioo (0:ℝ) 1,HasDerivAt (flux A.Y A.D) (4*z^3*A.Y z-m^2*z*A.Y z) z):
    sqrt (4/3) ≤ m:=by
  have B:=BF_core_lower A
  have P:=core_weight_pos A
  rw [actual_regular_mode_rayleigh A m E] at B
  have M:4/3 ≤ m^2:=by apply (mul_le_mul_iff_right₀ P).mp;simpa [mul_comm] using B
  exact (sq_le_sq₀ (sqrt_nonneg _) m0).mp (by rw [sq_sqrt (by norm_num:0 ≤ (4/3:ℝ))];exact M)

theorem physical_variational_mass{T:ℝ}(Tp:0<T):
    sqrt (4/3)*π*T ≤ π*T*sqrt gapSq ∧ π*T*sqrt gapSq ≤ sqrt 2*π*T:=by
  have B:=BF_screen_variational_bounds
  have F:sqrt (4/3) ≤ sqrt gapSq:=sqrt_le_sqrt B.1
  have P:=mul_nonneg pi_pos.le Tp.le
  constructor
  · calc _=π*T*sqrt (4/3):=by ring
         _ ≤ _:=mul_le_mul_of_nonneg_left F P
  · calc _ ≤ π*T*sqrt 2:=mul_le_mul_of_nonneg_left (sqrt_le_sqrt B.2) P
         _=_:=by ring

#print axioms BF_screen_variational_bounds
#print axioms actual_regular_mode_gap
#print axioms physical_variational_mass
end AdS5CFT4.Moduli.BFScreen
