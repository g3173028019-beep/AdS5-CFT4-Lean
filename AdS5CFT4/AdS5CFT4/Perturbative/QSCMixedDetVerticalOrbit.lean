import AdS5CFT4.Perturbative.QSCMixedDetAsymptotic

/-! The physical mixed Q determinant on one regular vertical
orbit is its actual large imaginary rapidity leading
determinant. Only the actual QQ and P^a P_a equations on
that orbit plus the genuine normalized asymptotics are
needed, not an assumed entire single-sheet identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter BigOperators
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def verticalQQ(p r:ℂ→Vec4)(q:ℂ→Mat4)(u:ℂ):Prop:=
  ∀n:ℕ,QQAt p r q (rising u n) ∧ r (rising u n)⬝ᵥp (rising u n)=0

def verticalZ(u:ℂ)(n:ℕ):ℂ:=rising u n-I/2

theorem transport_at(p r:ℂ→Vec4)(q:ℂ→Mat4)(u:ℂ)(H:QQAt p r q u):
    lower q u=U (p u) (r u)*upper q u:=by
  unfold U
  rw [add_mul,one_mul]
  calc
    lower q u=upper q u-(upper q u-lower q u):=by abel
    _=upper q u-(-(vecMulVec (p u) (r u)*upper q u)):=by rw [H]
    _=_:=by abel

theorem vertical_det(p r:ℂ→Vec4)(q:ℂ→Mat4)(u:ℂ)(H:verticalQQ p r q u)(n:ℕ):
    det (q (verticalZ u n))=det (lower q u):=by
  induction n with
  | zero=>simp [verticalZ,rising,lower]
  | succ n ih=>
    change det (lower q (rising u (n+1)))=_
    rw [lower_rising_succ]
    have E:=congrArg det (transport_at p r q (rising u n) (H n).1)
    rw [det_mul,U_det_one _ _ (H n).2,one_mul] at E
    rw [←E]
    exact ih

theorem eventually_vertical_nonzero(u:ℂ):∀ᶠ n:ℕ in atTop,verticalZ u n≠0:=by
  have H:Tendsto (fun n:ℕ=>(verticalZ u n).im) atTop atTop:=by
    have A:=tendsto_atTop_add_const_right atTop (u.im-1/2) (tendsto_natCast_atTop_atTop (R:=ℝ))
    convert A using 1
    funext n
    simp [verticalZ,rising,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.div_ofNat_im]
    ring
  filter_upwards [H.eventually_gt_atTop 0] with n N
  intro E
  rw [E,Complex.zero_im] at N
  exact lt_irrefl _ N

def VerticalLeading(q:ℂ→Mat4)(m h:Vec4)(u:ℂ)(C:Mat4):Prop:=
  ∀a i:Fin 4,Tendsto (fun n:ℕ=>powerNormalized m h (q (verticalZ u n)) (verticalZ u n) a i)
    atTop (𝓝 (C a i))

theorem actual_vertical_det_limit(p r:ℂ→Vec4)(q:ℂ→Mat4)(u:ℂ)(H:verticalQQ p r q u)
    (m h:Vec4)(S:(∑a:Fin 4,m a)=∑i:Fin 4,h i)(C:Mat4)(L:VerticalLeading q m h u C):
    det (lower q u)=det C:=by
  have N:Tendsto (fun n:ℕ=>powerNormalized m h (q (verticalZ u n)) (verticalZ u n)) atTop (𝓝 C):=by
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro i
    exact L a i
  have T:= (show Continuous (fun Q:Mat4=>det Q) from continuous_id.matrix_det).continuousAt.tendsto.comp N
  have E:(fun n:ℕ=>det (powerNormalized m h (q (verticalZ u n)) (verticalZ u n)))=ᶠ[atTop]
      (fun _=>det (lower q u)):=by
    filter_upwards [eventually_vertical_nonzero u] with n Z
    rw [←determinant_power_normalized m h _ _ Z S,vertical_det p r q u H]
  have K:Tendsto (fun _:ℕ=>det (lower q u)) atTop (𝓝 (det C)):=T.congr' E
  exact tendsto_nhds_unique tendsto_const_nhds K

theorem actual_vertical_inverse_nonsingular(p r:ℂ→Vec4)(q:ℂ→Mat4)(u:ℂ)(H:verticalQQ p r q u)
    (m h:Vec4)(S:(∑a:Fin 4,m a)=∑i:Fin 4,h i)(C:Mat4)(L:VerticalLeading q m h u C)
    (N:det C≠0):det (upper q u)≠0:=by
  have H0 : QQAt p r q u := by simpa [rising] using (H 0).1
  have E:=congrArg det (transport_at p r q u H0)
  have R:r u⬝ᵥp u=0:=by simpa [rising] using (H 0).2
  rw [det_mul,U_det_one _ _ R,one_mul] at E
  rw [←E,actual_vertical_det_limit p r q u H m h S C L]
  exact N

#print axioms actual_vertical_det_limit
#print axioms actual_vertical_inverse_nonsingular
end AdS5CFT4.Perturbative.QSC.MixedQ
