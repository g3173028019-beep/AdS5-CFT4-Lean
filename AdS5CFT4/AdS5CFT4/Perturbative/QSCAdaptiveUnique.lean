import AdS5CFT4.Perturbative.QSCAdaptiveSeedComparison
import AdS5CFT4.Perturbative.QSCKonishiAdaptiveGlobal

/-! Unique true adaptive normalized transfer for a
fixed nonlinear trial source and physical dimension,
independent of the chosen admissible charge cap, seed
order, actual finite polynomial or continuation
height. This is uniqueness of the mixed-Q response,
not uniqueness or existence of a physical gluing zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open scoped Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

theorem adaptive_high_independent_of_le {p r:ℂ→Vec4}{d:ℝ}{q l:ℕ}
    (S:KinMatrixSeed p r d (adaptiveOrder q))(T:KinMatrixSeed p r d (adaptiveOrder l))
    (B:SeedBounds S)(C:SeedBounds T)(F:q≤l)(D:4<d)(J:NonintegerDim d)
    (Q:ChargeCap d q)(L:ChargeCap d l)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (A:∀a,p 0 a*r 0 a=kinProducts d a)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)
    (Z:High B.radius z)(W:High C.radius z):S.adaptiveQ z=T.adaptiveQ z:=by
  have O:adaptiveOrder q≤adaptiveOrder l:=by unfold adaptiveOrder;omega
  obtain ⟨G,GC,E⟩:=adaptive_seed_difference S (T.lowerOrder _ O) (by unfold adaptiveOrder;omega) D J P R A
  have E0(w:ℂ):T.matrix w-S.matrix w=w^(2*adaptiveOrder q) • G w:=E w
  have H:=GC.tendsto.comp (vertical_inverse_tendsto z B.radius Z)
  let K:=‖G 0‖+1
  have M:∀ᶠ n in atTop,‖G (rising z n)⁻¹‖≤K:=
    (H.norm.eventually_lt_const (by unfold K;linarith)).mono (fun _=>LT.lt.le)
  let f:ℕ→Mat4:=fun n=>(S.full (rising z n))⁻¹*T.full (rising z n)
  have A0:∀ᶠ n in atTop,‖f n-1‖≤B.cap*K/‖rising z n‖^(2*q+8):=
    M.mono (fun n N0=>adaptive_seed_relative_bound S T B G E0 D Q _ (high_rising _ _ Z n) K N0)
  have B0:Tendsto (fun n:ℕ=>B.cap*K/‖rising z n‖^(2*q+8)) atTop (𝓝 0):=by
    have V:=((vertical_inverse_tendsto z B.radius Z).norm.pow (2*q+8)).const_mul (B.cap*K)
    simpa only [norm_inv,norm_zero,zero_pow (by omega:2*q+8≠0),mul_zero,inv_pow,div_eq_mul_inv] using V
  have G0:Tendsto (fun n=>f n-1) atTop (𝓝 (0:Mat4)):=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) A0 B0)
  have G1:Tendsto f atTop (𝓝 1):=by
    have V:=G0.add (tendsto_const_nhds (x:=(1:Mat4)))
    rw [zero_add] at V
    exact V.congr (fun n=>sub_add_cancel _ _)
  have B1:=(adaptive_finite_limit S B D Q N z Z).mul G1
  rw [mul_one] at B1
  have B2:Tendsto (fun n=>zChain (physicalPChart p) (physicalRChart r) z n*T.full (rising z n))
      atTop (𝓝 (S.adaptiveQ z)):=by
    apply B1.congr
    intro n
    change zChain (physicalPChart p) (physicalRChart r) z n*S.full (rising z n)*f n=_
    unfold f
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (S.full _),mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (high_full_seed_det S B _ (high_rising _ _ Z n))),one_mul]
  exact tendsto_nhds_unique B2 (adaptive_finite_limit T C D L N z W)

theorem adaptive_high_independent {p r:ℂ→Vec4}{d:ℝ}{q l:ℕ}
    (S:KinMatrixSeed p r d (adaptiveOrder q))(T:KinMatrixSeed p r d (adaptiveOrder l))
    (B:SeedBounds S)(C:SeedBounds T)(D:4<d)(J:NonintegerDim d)
    (Q:ChargeCap d q)(L:ChargeCap d l)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (A:∀a,p 0 a*r 0 a=kinProducts d a)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)
    (Z:High B.radius z)(W:High C.radius z):S.adaptiveQ z=T.adaptiveQ z:=by
  rcases le_total q l with H|H
  · exact adaptive_high_independent_of_le S T B C H D J Q L P R A N z Z W
  · exact (adaptive_high_independent_of_le T S C B H D J L Q P R A N z W Z).symm

theorem AdaptiveMixed.canonical {d:ℝ}{X:KonishiUpperData d}{q l:ℕ}(S:AdaptiveMixed X q)(T:AdaptiveMixed X l)
    (D:4<d)(J:NonintegerDim d)(Q:ChargeCap d q)(L:ChargeCap d l):
    S.solution.Q=T.solution.Q:=by
  funext z
  rw [S.exactQ,T.exactQ]
  obtain ⟨n,Z⟩:=above_exists (max S.upperHeight T.upperHeight) z
  have H:Above S.upperHeight (rising z n):=(le_max_left _ _).trans_lt Z
  have K:Above T.upperHeight (rising z n):=(le_max_right _ _).trans_lt Z
  rw [extend_at_any_height _ _ _ _ S.forward z n H,extend_at_any_height _ _ _ _ T.forward z n K,
    adaptive_high_independent S.seed T.seed S.bounds T.bounds D J Q L X.evenP X.evenR X.leadingProducts X.reducedNull _
      (S.high _ H) (T.high _ K)]

#print axioms adaptive_high_independent
#print axioms AdaptiveMixed.canonical
end AdS5CFT4.Perturbative.QSC.MixedQ
