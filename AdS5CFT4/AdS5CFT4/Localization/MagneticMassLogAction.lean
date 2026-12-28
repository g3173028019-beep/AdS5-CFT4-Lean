import AdS5CFT4.Localization.MagneticMassWeak
/-! # Full mass-relative perturbative magnetic determinant at fixed rank
Both conjugate poles, the actual minuscule equatorial factors, and
the neutral Cartan hypermultiplet contribution are assembled before
integrating. The polynomial term in log Barnes G is common with
the ordinary sphere determinant and cancels in the relative log. -/
open Real Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.MagneticMassMeasure
open HalfShiftBarnes MagneticMassRoot MagneticEquatorMass

def diagCount(N:ℕ):ℝ:=2*((N-1:ℕ):ℝ)

def L{N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N)(m:ℝ):=
  diagCount N*delta 0 0 m+
    (∑p∈neutral a,lgPair false (s*gap x p.1 p.2) m)+
    (∑i∈others a,lgPair true (s*gap x i a) m)
def L1{N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N)(m:ℝ):=
  diagCount N*slope 0 0 m+
    (∑p∈neutral a,lsPair false (s*gap x p.1 p.2) m)+
    (∑i∈others a,lsPair true (s*gap x i a) m)
def L2{N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N)(m:ℝ):=
  diagCount N*curvature 0 0 m+
    (∑p∈neutral a,lcPair false (s*gap x p.1 p.2) m)+
    (∑i∈others a,lcPair true (s*gap x i a) m)

theorem L_first{N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N)(m:ℝ):
    HasDerivAt (L a s x) (L1 a s x m) m:=by
  have A:=(delta_first (d:=0) (by norm_num) 0 m).const_mul (diagCount N)
  have B:=HasDerivAt.fun_sum (u:=neutral a) (fun p _↦first false (s*gap x p.1 p.2) m)
  have C:=HasDerivAt.fun_sum (u:=others a) (fun i _↦first true (s*gap x i a) m)
  exact (A.fun_add B).fun_add C

theorem L_second{N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N)(m:ℝ):
    HasDerivAt (L1 a s x) (L2 a s x m) m:=by
  have A:=(slope_second (d:=0) (by norm_num) 0 m).const_mul (diagCount N)
  have B:=HasDerivAt.fun_sum (u:=neutral a) (fun p _↦second false (s*gap x p.1 p.2) m)
  have C:=HasDerivAt.fun_sum (u:=others a) (fun i _↦second true (s*gap x i a) m)
  exact (A.fun_add B).fun_add C

@[simp] theorem L_zero{N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N):L a s x 0=0:=by simp [L]
@[simp] theorem L1_zero{N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N):L1 a s x 0=0:=by simp [L1]

theorem lc_at_zero(c:Bool)(y:ℝ):lcPair c y 0=insertPair c y:=by
  rw [←pair_hessian,show deriv (lgPair c y)=lsPair c y from funext (fun m↦(first c y m).deriv),
    (second c y 0).deriv]

@[simp] theorem L2_zero{N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N):L2 a s x 0=insertion a s x:=by
  simp [L2,insertion,lc_at_zero,curvature_zero,kernel_unshifted_zero]

theorem curvature_eq {d:ℝ}(D:|d|≤1/2)(y m:ℝ):
    curvature d y m=(kernel d (y-m)+kernel d (y+m))/2:=by
  unfold curvature km kernel
  rw [tsum_div_const,(summable_mode D _).tsum_add (summable_mode D _)]

theorem moment_two_nonneg:0≤MassKernel.moment 2:=tsum_nonneg (fun j↦by have P:=MassKernel.p_pos j;positivity)

theorem curvature_bound{d:ℝ}(D:|d|≤1/2)(y m:ℝ):
    |curvature d y m|≤(5+12*(|y|+|m|))*MassKernel.moment 2:=by
  have M:=moment_two_nonneg
  have A:=kernel_linear D (y-m)
  have B:=kernel_linear D (y+m)
  rw [curvature_eq D,abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
  apply (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans
  nlinarith only [A,B,mul_nonneg M (sub_nonneg.mpr (abs_sub y m)),
    mul_nonneg M (sub_nonneg.mpr (abs_add_le y m))]

theorem lc_bound(c:Bool)(y m:ℝ):
    |lcPair c y m|≤4*(5+12*(|y|+|m|))*MassKernel.moment 2+π^2:=by
  have A:=curvature_bound (shift_valid c) y m
  have B:=curvature_bound (neg_shift_valid c) y m
  have C0:=curvature_bound (d:=0) (by norm_num) y m
  have E:=MagneticEquatorMass.curvature_bound y m
  unfold lcPair
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  have V:=abs_add_le (curvature (shift c) y m) (curvature (-shift c) y m)
  cases c <;> simp [abs_of_nonneg E.1] <;> nlinarith

theorem delta_meas(d m:ℝ):Measurable (fun y:ℝ↦delta d y m):=by
  unfold delta dm logMode
  exact Measurable.tsum (fun j↦by fun_prop)
theorem slope_meas(d m:ℝ):Measurable (fun y:ℝ↦slope d y m):=by
  unfold HalfShiftBarnes.slope sm slopeMode
  exact Measurable.tsum (fun j↦by fun_prop)
theorem curvature_meas(d m:ℝ):Measurable (fun y:ℝ↦curvature d y m):=by
  unfold curvature km mode
  exact Measurable.tsum (fun j↦by fun_prop)

theorem lg_pair_meas(c:Bool)(m:ℝ):Measurable (fun y:ℝ↦lgPair c y m):=by
  unfold lgPair
  have A:=((delta_meas (shift c) m).add (delta_meas (-shift c) m)).const_mul 2
  cases c
  · simpa using A
  · exact A.add (by unfold lg;fun_prop)

theorem ls_pair_meas(c:Bool)(m:ℝ):Measurable (fun y:ℝ↦lsPair c y m):=by
  unfold lsPair
  have A:=((slope_meas (shift c) m).add (slope_meas (-shift c) m)).const_mul 2
  cases c
  · simpa using A
  · exact A.add (by unfold ls;fun_prop)

theorem lc_pair_meas(c:Bool)(m:ℝ):Measurable (fun y:ℝ↦lcPair c y m):=by
  unfold lcPair
  have A:=((curvature_meas (shift c) m).add (curvature_meas (-shift c) m)).const_mul 2
  cases c
  · simpa using A
  · exact A.add (by unfold lc;fun_prop)

theorem L_meas{N:ℕ}(a:Fin N)(s m:ℝ):Measurable (fun x↦L a s x m):=by
  unfold L
  exact (measurable_const.add (Finset.measurable_sum _ (fun p _↦(lg_pair_meas false m).comp (by unfold gap;fun_prop)))).add
    (Finset.measurable_sum _ (fun i _↦(lg_pair_meas true m).comp (by unfold gap;fun_prop)))
theorem L1_meas{N:ℕ}(a:Fin N)(s m:ℝ):Measurable (fun x↦L1 a s x m):=by
  unfold L1
  exact (measurable_const.add (Finset.measurable_sum _ (fun p _↦(ls_pair_meas false m).comp (by unfold gap;fun_prop)))).add
    (Finset.measurable_sum _ (fun i _↦(ls_pair_meas true m).comp (by unfold gap;fun_prop)))
theorem L2_meas{N:ℕ}(a:Fin N)(s m:ℝ):Measurable (fun x↦L2 a s x m):=by
  unfold L2
  exact (measurable_const.add (Finset.measurable_sum _ (fun p _↦(lc_pair_meas false m).comp (by unfold gap;fun_prop)))).add
    (Finset.measurable_sum _ (fun i _↦(lc_pair_meas true m).comp (by unfold gap;fun_prop)))

#print axioms L_second
#print axioms L2_zero
#print axioms lc_bound
end AdS5CFT4.Localization.MagneticMassMeasure
