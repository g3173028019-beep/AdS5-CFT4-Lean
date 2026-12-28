import AdS5CFT4.Gauge.MagneticHotFirstIntegrals
/-! Selected IIB spatial theta-gradient plasma (Mateos--Trancanelli
arXiv:1106.1637v2). The effective 5d Einstein-frame action input is
R+12/L²−(∂φ)²/2−exp(2φ)(∂χ)²/2, χ=a z_parallel.
Reuse only the actual generic proper-radial wall metric, derivative
and Ricci tensors. The earlier Maxwell magnetic source is NOT
used here. Existence of a global nonlinear black-brane branch is
not part of this selected local derivation. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Set Filter AdS5CFT4.Gauge.MagneticWall AdS5CFT4.Gauge.MagneticHot
open scoped Topology ContDiff
structure Regular (m:Warp)(φ:ℝ→ℝ):Prop where
  positive:∀r:ℝ,0<r→0<m.n r ∧ 0<m.z r ∧ 0<m.w r
  jets:∀r:ℝ,0<r→ContDiffAt ℝ 2 m.n r ∧ ContDiffAt ℝ 2 m.z r ∧ ContDiffAt ℝ 2 m.w r ∧ ContDiffAt ℝ 2 φ r
def dilGradient(d:ℝ)(i:Dir):ℝ:=if i=none then d else 0
def axGradient(a:ℝ)(i:Dir):ℝ:=if i=some 1 then a else 0
def coord(q:Dir→ℝ)(i:Dir)(x:ℝ)(j:Dir):ℝ:=if i=j then x else q j
def axion(a:ℝ)(q:Dir→ℝ):ℝ:=a*q (some 1)
theorem true_axion_gradient(a:ℝ)(q:Dir→ℝ)(i:Dir):
    HasDerivAt (fun x=>axion a (coord q i x)) (axGradient a i) (q i):=by
  by_cases H:i=some 1
  · subst i;simpa [axion,coord,axGradient] using (hasDerivAt_id' (q (some 1))).const_mul a
  · simp [axion,coord,axGradient,H];exact hasDerivAt_const _ _
theorem true_dil_gradient(φ:ℝ→ℝ)(q:Dir→ℝ)(D:DifferentiableAt ℝ φ (q none))(i:Dir):
    HasDerivAt (fun x=>φ (coord q i x none)) (dilGradient (deriv φ (q none)) i) (q i):=by
  by_cases H:i=none
  · subst i;simpa [coord,dilGradient] using D.hasDerivAt
  · simp [coord,dilGradient,H];exact hasDerivAt_const _ _
def scalarSquare(z:Ax→ℝ)(d:Dir→ℝ):ℝ:=∑i:Dir,(d i)^2/diag z i
theorem actual_scalar_norms (m:Warp)(r a d:ℝ):
    scalarSquare (factors m r) (dilGradient d)=d^2 ∧
    scalarSquare (factors m r) (axGradient a)=a^2/(m.z r)^2:=by
  constructor <;>norm_num [scalarSquare,dilGradient,axGradient,factors,diag,Fintype.sum_option,Fin.sum_univ_four]
def density (m:Warp)(r a f d:ℝ):ℝ:=
  -(volume4 m r)/2*(scalarSquare (factors m r) (dilGradient d)+exp (2*f)*scalarSquare (factors m r) (axGradient a))
theorem actual_density (m:Warp)(r a f d:ℝ):
    density m r a f d= -(volume4 m r)/2*(d^2+exp (2*f)*a^2/(m.z r)^2):=by
  unfold density;rw [(actual_scalar_norms m r a d).1,(actual_scalar_norms m r a d).2];ring
theorem actual_scalar_variation(m:Warp)(r a f d:ℝ):
    HasDerivAt (fun x=>density m r a x d) (-(volume4 m r)*exp (2*f)*a^2/(m.z r)^2) f ∧
    HasDerivAt (fun x=>density m r a f x) (-(volume4 m r)*d) d:=by
  constructor
  · simp_rw [actual_density]
    have P:=((((hasDerivAt_id' f).const_mul 2).exp).mul_const (a^2)).div_const ((m.z r)^2)
    apply ((P.const_add (d^2)).const_mul (-(volume4 m r)/2)).congr_deriv
    ring
  · simp_rw [actual_density]
    apply ((((hasDerivAt_id' d).pow 2).add_const (exp (2*f)*a^2/(m.z r)^2)).const_mul (-(volume4 m r)/2)).congr_deriv
    ring
def axMass(m:Warp)(φ:ℝ→ℝ)(a r:ℝ):ℝ:=exp (2*φ r)*a^2/(m.z r)^2
def source(m:Warp)(φ:ℝ→ℝ)(a r:ℝ)(i j:Dir):ℝ:=
  (dilGradient (deriv φ r) i*dilGradient (deriv φ r) j+
      exp (2*φ r)*axGradient a i*axGradient a j)/2
def dilFlux(m:Warp)(φ:ℝ→ℝ)(r:ℝ):ℝ:=volume4 m r*deriv φ r
def EinsteinRows(L:ℝ)(m:Warp)(φ:ℝ→ℝ)(a r:ℝ):Prop:=∀i j:Dir,
  ric (factors m r) (slopes m r) (acceleration m r) i j+
    4/L^2*grid (factors m r) i j=source m φ a r i j
structure OnShell(L:ℝ)(m:Warp)(φ:ℝ→ℝ)(a:ℝ):Prop where
  reg:Regular m φ
  einstein:∀r:ℝ,0<r→EinsteinRows L m φ a r
  dilaton:∀r:ℝ,0<r→HasDerivAt (dilFlux m φ) (volume4 m r*axMass m φ a r) r
theorem real_geometry {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r):
    (∀i:Ax,HasDerivAt (fun t=>factors m t i) (2*factors m r i*slopes m r i) r) ∧
    (∀i:Ax,HasDerivAt (fun t=>slopes m t i) (acceleration m r i) r):=by
  obtain ⟨n,z,w⟩:=reg.positive r rp
  obtain ⟨N,Z,W,_⟩:=reg.jets r rp
  constructor
  · intro i;fin_cases i
    · exact ((jet n N |>.pow 2).neg).congr_deriv (by simp [factors,slopes];ring)
    · exact ((jet z Z).pow 2).congr_deriv (by simp [factors,slopes];ring)
    · exact ((jet w W).pow 2).congr_deriv (by simp [factors,slopes];ring)
    · exact ((jet w W).pow 2).congr_deriv (by simp [factors,slopes];ring)
  · intro i;fin_cases i
    · exact (dj n N).hasDerivAt
    · exact (dj z Z).hasDerivAt
    · exact (dj w W).hasDerivAt
    · exact (dj w W).hasDerivAt
theorem actual_christoffel_jet {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r)(k i j:Dir):
    HasDerivAt (fun t=>ch (factors m t) (slopes m t) k i j)
      (ch1 (factors m r) (slopes m r) (acceleration m r) k i j) r:=
  actual_connection_jet _ (real_geometry reg rp).1 (real_geometry reg rp).2 k i j
theorem actual_volume_jet {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r):
    HasDerivAt (volume4 m) (volume4 m r*theta m r) r:=by
  obtain ⟨n,z,w⟩:=reg.positive r rp
  obtain ⟨N,Z,W,_⟩:=reg.jets r rp
  apply (((jet n N).mul (jet z Z)).mul ((jet w W).pow 2)).congr_deriv
  simp [volume4,theta];ring
theorem actual_spatial_Einstein_difference {L a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(rp:0<r):
    deriv (lnD m.z) r-deriv (lnD m.w) r=
      -axMass m φ a r/2-theta m r*(lnD m.z r-lnD m.w r):=by
  obtain ⟨n,z,w⟩:=h.reg.positive r rp
  have A:=h.einstein r rp (some 1) (some 1)
  have B:=h.einstein r rp (some 2) (some 2)
  have T:(∑j:Ax,slopes m r j)=theta m r:=by simp [slopes,theta,Fin.sum_univ_four];ring
  rw [ricci_ff,T] at A B
  simp [source,dilGradient,axGradient,factors,slopes,acceleration,grid,diag] at A B
  have A':deriv (lnD m.z) r+theta m r*lnD m.z r=4/L^2-axMass m φ a r/2:=by
    apply mul_right_cancel₀ (b:=(m.z r)^2) (pow_ne_zero _ z.ne')
    unfold axMass
    change -(m.z r^2*(deriv (lnD m.z) r+theta m r*lnD m.z r))+4/L^2*m.z r^2=exp (2*φ r)*a*a/2 at A
    calc
      _=4/L^2*m.z r^2-exp (2*φ r)*a*a/2:=by linear_combination -A
      _=_:=by field_simp [z.ne']
  have B':deriv (lnD m.w) r+theta m r*lnD m.w r=4/L^2:=by
    apply mul_right_cancel₀ (b:=(m.w r)^2) (pow_ne_zero _ w.ne')
    change -(m.w r^2*(deriv (lnD m.w) r+theta m r*lnD m.w r))+4/L^2*m.w r^2=0 at B
    linear_combination -B
  linear_combination A'-B'
#print axioms actual_scalar_variation
#print axioms actual_christoffel_jet
#print axioms actual_spatial_Einstein_difference
end AdS5CFT4.Gauge.AxionPlasma
