import AdS5CFT4.Moduli.CoulombBerryFrame
/-! Curvature of the Grassmann connection in the actual positive
mass eigenframe. In an orthonormal tangent plane to the real
Coulomb S5, its two tangent derivative insertions give a
nonzero anti-Hermitian matrix, not a scalar Berry phase. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding.Berry
open SUSY.Scalar SUSY.MassiveRest Matrix Real
open scoped Matrix InnerProductSpace Matrix.Norms.Elementwise

def frameVariation(v:E6):Frame:=amp • vstack (massMap v) 0

theorem actual_unit_tangent {n v:E6}(t:ℝ)(ht:t=0):
    deriv (circleFrame n v) t=frameVariation v:=by
  subst t
  rw [(actual_frame_deriv n v 0).deriv]
  simp [tangentFrame,circleTangent,frameVariation]

theorem variation_gram (v w:E6):
    (frameVariation v)ᴴ*frameVariation w=(1/2:ℂ) • ((massMap v)ᴴ*massMap w):=by
  unfold frameVariation
  rw [Matrix.conjTranspose_smul,amp_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,amp_square,
    stack_gram]
  simp

theorem frame_variation_pair (n v:E6):
    (positiveFrame (massMap n))ᴴ*frameVariation v=(1/2:ℂ) • leftMaurer n v:=by
  unfold positiveFrame frameVariation leftMaurer
  rw [Matrix.conjTranspose_smul,amp_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,amp_square,
    stack_gram]
  simp

theorem transverse_pair {n v w:E6}(hn:‖n‖=1)(ht:inner ℝ n v=0):
    leftMaurer n v*leftMaurer n w= -((massMap v)ᴴ*massMap w):=by
  unfold leftMaurer
  rw [tangent_right_swap ht]
  simp only [neg_mul]
  rw [show (massMap v)ᴴ*massMap n*((massMap n)ᴴ*massMap w)=
    (massMap v)ᴴ*(massMap n*(massMap n)ᴴ)*massMap w by simp only [Matrix.mul_assoc],
    unitary_right hn,Matrix.mul_one]

def curvatureInsert (n v w:E6):M4:=
    (frameVariation v)ᴴ*(1-plusProjector (massMap n))*frameVariation w

def actualCurvature (n v w:E6):M4:=curvatureInsert n v w-curvatureInsert n w v

theorem actual_curvature_insert {n v w:E6}(hn:‖n‖=1)(ht:inner ℝ n v=0):
    curvatureInsert n v w=(1/4:ℂ) • ((massMap v)ᴴ*massMap w):=by
  let V:=frameVariation v
  let W:=frameVariation w
  let Q:=positiveFrame (massMap n)
  have hV:Vᴴ*Q= -((1/2:ℂ) • leftMaurer n v):=by
    have H:=congrArg Matrix.conjTranspose (frame_variation_pair n v)
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at H
    simpa [Matrix.conjTranspose_smul,K_star ht] using H
  have hW:Qᴴ*W=(1/2:ℂ) • leftMaurer n w:=frame_variation_pair n w
  unfold curvatureInsert
  rw [←positive_projector hn]
  change Vᴴ*(1-Q*Qᴴ)*W=_
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
    show Vᴴ*(Q*Qᴴ)*W=(Vᴴ*Q)*(Qᴴ*W) by simp only [Matrix.mul_assoc],
    hV,hW,neg_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    transverse_pair hn ht,smul_neg,neg_neg,show Vᴴ*W=_ from variation_gram v w]
  module

theorem actual_curvature_formula {n v w:E6}(hn:‖n‖=1)
    (hv:inner ℝ n v=0)(hw:inner ℝ n w=0):
    actualCurvature n v w= -(1/4:ℂ) •
      (leftMaurer n v*leftMaurer n w-leftMaurer n w*leftMaurer n v):=by
  unfold actualCurvature
  rw [actual_curvature_insert hn hv,actual_curvature_insert hn hw,
    transverse_pair hn hv,transverse_pair hn hw]
  module

theorem orthogonal_curvature {n v w:E6}(hn:‖n‖=1)
    (hv:inner ℝ n v=0)(hw:inner ℝ n w=0)(orth:inner ℝ v w=0):
    actualCurvature n v w=(1/2:ℂ) • ((massMap v)ᴴ*massMap w):=by
  unfold actualCurvature
  rw [actual_curvature_insert hn hv,actual_curvature_insert hn hw,
    show (massMap w)ᴴ*massMap v= -((massMap v)ᴴ*massMap w) by
      rw [tangent_right_swap orth,neg_neg]]
  module

theorem actual_nonzero_curvature {n v w:E6}(hn:‖n‖=1)
    (hv:‖v‖=1)(hw:‖w‖=1)(hvt:inner ℝ n v=0)(hwt:inner ℝ n w=0)
    (orth:inner ℝ v w=0):actualCurvature n v w≠0:=by
  rw [orthogonal_curvature hn hvt hwt orth]
  intro H
  have X:(massMap v)ᴴ*massMap w=0:=by
    rcases smul_eq_zero.mp H with h|h
    · norm_num at h
    · exact h
  have H:massMap v*((massMap v)ᴴ*massMap w)*(massMap w)ᴴ=1:=by
    rw [←Matrix.mul_assoc,unitary_right hv,Matrix.one_mul,unitary_right hw]
  rw [X,Matrix.mul_zero,Matrix.zero_mul] at H
  exact zero_ne_one H

#print axioms actual_unit_tangent
#print axioms actual_curvature_formula
#print axioms actual_nonzero_curvature
end AdS5CFT4.Moduli.YukawaWinding.Berry
