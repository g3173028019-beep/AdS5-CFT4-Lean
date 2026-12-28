import AdS5CFT4.Gauge.STUGrandZeroHorizonJets
/-! Real horizon finite jets extend through the physical smooth
ingoing section: original B_i>0 and rootP>0 at R=0.
No D denominator appears in the tangent expressions. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero.Horizon
open Real Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
theorem regular_r(K:ℝ)(x:Charge):Continuous (fun R=>r K R x):=by unfold r;fun_prop
theorem regular_B(K:ℝ)(x:Charge)(i:Fin 3):Continuous (fun R=>B0 K R x i):=by
  unfold B0 AdS5CFT4.Moduli.STU.B;exact ((regular_r K x).pow 2).add continuous_const
theorem regular_bDot(K:ℝ)(x z:Charge)(i:Fin 3):Continuous (fun R=>bDot K R x z i):=by
  unfold bDot;exact (((regular_r K x).const_mul 2).mul_const _).add continuous_const
theorem regular_P(K:ℝ)(x:Charge):Continuous (fun R=>P0 K R x):=
  ((regular_B K x 0).mul (regular_B K x 1)).mul (regular_B K x 2)
theorem regular_D(K:ℝ)(x:Charge):Continuous (fun R=>D0 K R x):=
  (regular_P K x).sub (((regular_r K x).pow 2).const_mul (M K))
theorem regular_L{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    ContinuousAt (fun s=>Ldot K s x z) R:=by
  unfold Ldot
  exact ((((regular_bDot K x z 0).continuousAt.div (regular_B K x 0).continuousAt (B0_pos hK hR x 0).ne').add
    ((regular_bDot K x z 1).continuousAt.div (regular_B K x 1).continuousAt (B0_pos hK hR x 1).ne')).add
    ((regular_bDot K x z 2).continuousAt.div (regular_B K x 2).continuousAt (B0_pos hK hR x 2).ne'))
theorem regular_root{K R:ℝ}(hK:0<K)(hR:0≤R)(x:Charge):
    ContinuousAt (fun s=>root K s x) R:=by
  unfold root rootP
  exact Real.continuous_exp.continuousAt.comp (((regular_P K x).continuousAt.log (P0_pos hK hR x).ne').div_const 6)
theorem regular_rootDot{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    ContinuousAt (fun s=>rootDot K s x z) R:=
  (((regular_root hK hR x).mul (regular_L hK hR x z)).div_const 6)
theorem regular_dDot{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    ContinuousAt (fun s=>dDot K s x z) R:=by
  unfold dDot pDot
  exact (((regular_P K x).continuousAt.mul (regular_L hK hR x z)).sub
    (((((regular_r K x).const_mul 2).mul_const _).const_mul (M K)).continuousAt))
theorem actual_regular_all{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    ContinuousAt (fun s=>xDot K s x z) R∧
    ContinuousAt (fun s=>cDot K s x z) R∧
    ContinuousAt (fun s=>fDot K s x z) R∧
    (∀i,ContinuousAt (fun s=>scalarDot K s x z i) R)∧
    (∀i,ContinuousAt (fun s=>aDot K s x z i) R):=by
  have root1:=regular_root hK hR x
  have rd:=regular_rootDot hK hR x z
  have r0:=root_pos (Q K x) (r K R x)
  have L:=regular_L hK hR x z
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold xDot;exact (root1.const_mul 2).mul rd
  · unfold cDot
    exact ((root1.const_mul (rDot K x z)).sub ((regular_r K x).continuousAt.mul rd)).div
      (root1.pow 2) (pow_ne_zero _ r0.ne')
  · unfold fDot
    exact ((regular_dDot hK hR x z).div (root1.pow 4) (pow_ne_zero _ r0.ne')).sub
      ((((regular_D K x).continuousAt.mul_const 4).mul rd).div (root1.pow 5) (pow_ne_zero _ r0.ne'))
  · intro i;unfold scalarDot
    exact (L.div_const 3).sub ((regular_bDot K x z i).continuousAt.div
      (regular_B K x i).continuousAt (B0_pos hK hR x i).ne')
  · intro i;unfold aDot
    have b0:=B0_pos hK hR x i
    have B1:ContinuousAt (fun s=>B0 K s x i) R:=(regular_B K x i).continuousAt
    exact (continuousAt_const.sub (continuousAt_const.div B1 b0.ne')).add
      ((((regular_bDot K x z i).continuousAt.const_mul (J K x i)).div
        (B1.pow 2) (pow_ne_zero _ b0.ne')))
theorem actual_horizon_regular{K:ℝ}(hK:0<K)(x:Charge):
    0<cEF (Q K x) (h K x)∧0<xEF (Q K x) 1 (h K x):=by
  have H:=h_pos hK x
  have V:=root_pos (Q K x) (h K x)
  unfold cEF xEF
  exact ⟨div_pos H V,div_pos (sq_pos_of_pos V) (by norm_num)⟩
theorem actual_fixed_nonaffinity{K:ℝ}(hK:0<K){x z:Charge}(Z:∀i,STUGrandZero.B x z i=0)(k:Ix):
    HasDerivAt (fun t=>efChristoffel (fEF (Q K (path x z t)) (M K) 1)
      (cEF (Q K (path x z t))) (xEF (Q K (path x z t)) 1)
      (h K (path x z t)) k .t .t) 0 0:=by
  have E:(fun t=>efChristoffel (fEF (Q K (path x z t)) (M K) 1)
      (cEF (Q K (path x z t))) (xEF (Q K (path x z t)) 1)
      (h K (path x z t)) k .t .t)=(fun t=>if k=.t then twoPiT K (path x z t) else 0):=by
    funext t
    rw [←horizon_M hK,actual_horizon_nonaffinity (by norm_num) (h_pos hK _) (Q_nn K _),actual_T hK]
  rw [E]
  by_cases H:k=.t
  · simp only [H,if_pos]
    have J:=Treadout K x z
    rw [Z 0,Z 1,Z 2] at J
    simpa only [mul_zero,zero_div,add_zero] using J
  · simp only [H,if_false]
    exact hasDerivAt_const _ _
#print axioms actual_regular_all
#print axioms actual_fixed_nonaffinity
end AdS5CFT4.Gauge.STUGrandZero.Horizon
