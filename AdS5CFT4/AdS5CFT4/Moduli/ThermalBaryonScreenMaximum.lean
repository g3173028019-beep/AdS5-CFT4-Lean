import AdS5CFT4.Moduli.ThermalBaryonScreenBranch
/-! Actual compact branch: no global stability interpretation.
For fixed horizon and allowed endpoint fraction, the classical
allowed connected family has a finite positive maximum boundary
radius strictly between the two collapsed endpoints. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalBaryon
open Real Set Filter MeasureTheory
open scoped Topology Interval
set_option maxHeartbeats 1000000

def screenBox(a:ℝ):Set (ℝ×ℝ):=Icc (minRedshift a) 1×ˢ Icc 0 1
def screenKernel(a:ℝ)(p:ℝ×ℝ):ℝ:=radiusKernel (branchZ p.1) (branchGamma a p.1) p.2

theorem gamma_cont_at {a t:ℝ}(a0:5/8<a)(tp:0<t):ContinuousAt (branchGamma a) t:=by
  unfold branchGamma branchCos
  fun_prop (disch:=positivity [tp,show 0<a by linarith])

theorem kernel_cont_at {a:ℝ}(a0:5/8<a)(a1:a≤1){t u:ℝ}
    (T:t∈Icc (minRedshift a) 1)(U:u∈Icc (0:ℝ) 1):
    ContinuousAt (screenKernel a) (t,u):=by
  have D:=compact_den_pos (z_range T) (gamma_range a0 a1 T) U
  have Z:Continuous (branchZ):=by unfold branchZ;fun_prop
  have Z':ContinuousAt (fun p:ℝ×ℝ=>branchZ p.1) (t,u):=Z.continuousAt.comp continuousAt_fst
  have G:ContinuousAt (fun p:ℝ×ℝ=>branchGamma a p.1) (t,u):=(gamma_cont_at a0 (t_pos T)).comp (f:=fun p:ℝ×ℝ=>p.1) continuousAt_fst
  have V:ContinuousAt (fun p:ℝ×ℝ=>p.2^4) (t,u):=continuousAt_snd.pow 4
  have C1base:ContinuousAt (fun p:ℝ×ℝ=>den1 (branchZ p.1) p.2) (t,u):=by
    unfold den1
    exact continuousAt_const.sub (Z'.mul V)
  have C2base:ContinuousAt (fun p:ℝ×ℝ=>den2 (branchZ p.1) (branchGamma a p.1) p.2) (t,u):=by
    unfold den2
    exact continuousAt_const.sub ((Z'.add ((G.pow 2).mul (continuousAt_const.sub Z'))).mul V)
  have C1:ContinuousAt (fun p:ℝ×ℝ=>sqrt (den1 (branchZ p.1) p.2)) (t,u):=
    Real.continuous_sqrt.continuousAt.comp (f:=fun p:ℝ×ℝ=>den1 (branchZ p.1) p.2) C1base
  have C2:ContinuousAt (fun p:ℝ×ℝ=>sqrt (den2 (branchZ p.1) (branchGamma a p.1) p.2)) (t,u):=
    Real.continuous_sqrt.continuousAt.comp (f:=fun p:ℝ×ℝ=>den2 (branchZ p.1) (branchGamma a p.1) p.2) C2base
  have N:ContinuousAt (fun p:ℝ×ℝ=>p.2^2) (t,u):=continuousAt_snd.pow 2
  unfold screenKernel radiusKernel
  apply N.div (C1.mul C2)
  exact mul_ne_zero (sqrt_pos.mpr D.1).ne' (sqrt_pos.mpr D.2).ne'

theorem integral_continuousOn {a:ℝ}(a0:5/8<a)(a1:a≤1):
    ContinuousOn (fun t=>∫u in (0:ℝ)..1,screenKernel a (t,u)) (Icc (minRedshift a) 1):=by
  have C:ContinuousOn (screenKernel a) (screenBox a):=by
    rintro ⟨t,u⟩ ⟨T,U⟩
    exact (kernel_cont_at a0 a1 T U).continuousWithinAt
  obtain ⟨M,bnd⟩:BddAbove ((fun p:ℝ×ℝ=>‖screenKernel a p‖) '' screenBox a):=
    (isCompact_Icc.prod isCompact_Icc).bddAbove_image C.norm
  simp_rw [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)]
  apply continuousOn_of_dominated (μ:=volume.restrict (Ioc (0:ℝ) 1)) (bound:=fun _=>M)
  · intro t T
    apply Measurable.aestronglyMeasurable
    unfold screenKernel radiusKernel den1 den2 branchZ branchGamma branchCos;fun_prop
  · intro t T
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u U
    exact bnd (mem_image_of_mem _ (show (t,u)∈screenBox a from ⟨T,⟨U.1.le,U.2⟩⟩))
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u U
    intro t T
    have J:ContinuousAt (fun x:ℝ=>(x,u)) t:=continuousAt_id.prodMk continuousAt_const
    exact ((kernel_cont_at a0 a1 T ⟨U.1.le,U.2⟩).comp (f:=fun x:ℝ=>(x,u)) J).continuousWithinAt

theorem scaled_continuousOn(L H:ℝ){a:ℝ}(a0:5/8<a)(a1:a≤1):
    ContinuousOn (scaledRadius L H a) (Icc (minRedshift a) 1):=by
  have I:=integral_continuousOn a0 a1
  have G:ContinuousOn (branchGamma a) (Icc (minRedshift a) 1):=fun t T=>(gamma_cont_at a0 (t_pos T)).continuousWithinAt
  unfold scaledRadius
  have P:ContinuousOn (fun t:ℝ=>L^2/H*sqrt (sqrt (branchZ t))*branchGamma a t*t) (Icc (minRedshift a) 1):=by
    unfold branchZ;fun_prop
  exact P.mul I

theorem endpoint_min(L H:ℝ){a:ℝ}(a0:5/8<a):scaledRadius L H a (minRedshift a)=0:=by
  simp [scaledRadius,gamma_min a0]
theorem endpoint_UV(L H a:ℝ):scaledRadius L H a 1=0:=by
  norm_num [scaledRadius,branchZ]

theorem actual_interior_positive{L H a t:ℝ}(Lp:0<L)(Hp:0<H)(a0:5/8<a)(a1:a≤1)
    (T:t∈Ioo (minRedshift a) 1):
    0<scaledRadius L H a t:=by
  have T':t∈Icc (minRedshift a) 1:=⟨T.1.le,T.2.le⟩
  have tp:=t_pos T'
  have Z:=z_range T'
  have zp:0<branchZ t:=by unfold branchZ;nlinarith [mul_pos (sub_pos.mpr T.2) (show 0<1+t by positivity)]
  have G:=gamma_range a0 a1 T'
  have C:=branchCos_pos a0 a1 T'
  have S:=cos_strict a0 T
  have gp:0<branchGamma a t:=sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr S) (show 0<1+branchCos a t by linarith)])
  have K:ContinuousOn (screenKernel a ∘ fun u:ℝ=>(t,u)) (Icc 0 1):=by
    intro u U
    exact ((kernel_cont_at a0 a1 T' U).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have J:IntervalIntegrable (screenKernel a ∘ fun u:ℝ=>(t,u)) volume 0 1:=K.intervalIntegrable_of_Icc (by norm_num)
  have I:0<∫u in (0:ℝ)..1,radiusKernel (branchZ t) (branchGamma a t) u:=by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on J
    · intro u U
      have D:=compact_den_pos Z G ⟨U.1.le,U.2.le⟩
      unfold screenKernel Function.comp radiusKernel
      exact div_pos (sq_pos_of_pos U.1) (mul_pos (sqrt_pos.mpr D.1) (sqrt_pos.mpr D.2))
    · norm_num
  unfold scaledRadius
  positivity [sqrt_pos.mpr (sqrt_pos.mpr zp),gp,tp,I]

theorem classical_maximum {L H a:ℝ}(Lp:0<L)(Hp:0<H)(a0:5/8<a)(a1:a≤1):
    ∃t∈Ioo (minRedshift a) 1,0<scaledRadius L H a t ∧
      ∀u∈Icc (minRedshift a) 1,scaledRadius L H a u≤scaledRadius L H a t:=by
  have M:=minRedshift_lt_one a0
  obtain ⟨t,T,h⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr M.le) (scaled_continuousOn L H a0 a1)
  let s:ℝ:=(minRedshift a+1)/2
  have S:s∈Ioo (minRedshift a) 1:=⟨by dsimp [s];linarith,by dsimp [s];linarith⟩
  have P:0<scaledRadius L H a t:=(actual_interior_positive Lp Hp a0 a1 S).trans_le (h ⟨S.1.le,S.2.le⟩)
  have N:minRedshift a<t:=by
    by_contra! F
    have E:t=minRedshift a:=le_antisymm F T.1
    rw [E,endpoint_min L H a0] at P
    exact (lt_irrefl 0 P)
  have U:t<1:=by
    by_contra! F
    have E:t=1:=le_antisymm T.2 F
    rw [E,endpoint_UV] at P
    exact (lt_irrefl 0 P)
  exact ⟨t,⟨N,U⟩,P,fun u U=>h U⟩

#print axioms integral_continuousOn
#print axioms actual_interior_positive
#print axioms classical_maximum
end AdS5CFT4.Moduli.ThermalBaryon
