import AdS5CFT4.Localization.N1StarWallChain
import AdS5CFT4.Localization.N1StarWallProfile
/-! # Explicit irreducible N=1* classical wall and exact tension
Let c=m/√2>0. The genuine finite-rank scalar profile is
X_i=i c f(x) J_i with f the logistic above and m=√2 c.
It saturates the true full matrix square and D terms, has
vanishing color current termwise, and its finite tension equals
twice the independently measured physical superpotential jump.
This is one sign/phase and one rank-k block into the zero vacuum,
not the complete quantum wall spectrum or backreacted PS geometry.
-/
noncomputable section
open Matrix Finset Real Complex MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.N1StarWall
open RankJumpNahm
open N1StarPotential (F W energy)
open BetaSuperpotential (norm2 D)
open N1StarD5Potential (norm_scale spin_norm)
def spinWeight(k:ℕ):ℝ:=(k:ℝ)*((k:ℝ)^2-1)/4
def mass(c:ℝ):ℝ:=Real.sqrt 2*c
def wallField{k:ℕ}(c x:ℝ)(T:RankJumpNahm.M k):RankJumpNahm.M k:=ray c (profile (mass c) x) T
def wallVelocity{k:ℕ}(c x:ℝ)(T:RankJumpNahm.M k):RankJumpNahm.M k:=ray c (speed (mass c) x) T
def density(k:ℕ)(g c x:ℝ):ℝ:=
  Ewall g (c:ℂ) (wallField c x (X k)) (wallField c x (Y k)) (wallField c x (Z k))
    (wallVelocity c x (X k)) (wallVelocity c x (Y k)) (wallVelocity c x (Z k))
def physicalFactor(k:ℕ)(g c:ℝ):ℝ:=4*Real.sqrt 2*c^3*spinWeight k/g^2

theorem ray_jet{k:ℕ}(c:ℝ)(T:RankJumpNahm.M k){f:ℝ→ℝ}{x v:ℝ}(H:HasDerivAt f v x):
    Jet x (fun t↦ray c (f t) T) (ray c v T):=by
  intro i j
  unfold ray
  simp only [Matrix.smul_apply,smul_eq_mul]
  exact (((H.const_mul c).ofReal_comp.const_mul Complex.I).mul_const (T i j))
theorem wall_jet{k:ℕ}(c x:ℝ)(T:RankJumpNahm.M k):
    Jet x (fun t↦wallField c t T) (wallVelocity c x T):=
  ray_jet c T (profile_D (mass c) x)
theorem ray_current{k:ℕ}(c f v:ℝ){T:RankJumpNahm.M k}(H:T.IsHermitian):
    BetaSuperpotential.comm (ray c f T) (ray c v T)ᴴ=0:=by
  unfold ray BetaSuperpotential.comm
  rw [Matrix.conjTranspose_smul,H.eq]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm (star (Complex.I*((c*v:ℝ):ℂ))),sub_self]
theorem wall_gradient(k:ℕ)(c x:ℝ):
    gradSq (c:ℂ) (wallField c x (X k)) (wallField c x (Y k)) (wallField c x (Z k))
      (wallVelocity c x (X k)) (wallVelocity c x (Y k)) (wallVelocity c x (Z k))=0:=by
  unfold gradSq wallField wallVelocity speed mass
  have E:BetaSuperpotential.norm2 (0:RankJumpNahm.M k)=0:=(BetaSuperpotential.norm_zero _).mpr rfl
  rw [ray_gradient c _ (hermitianX k) YZ,ray_gradient c _ (hermitianY k) ZX,
    ray_gradient c _ (hermitianZ k) XY,E]
  ring
theorem ray_kin(k:ℕ)(c v:ℝ):kin (ray c v (X k)) (ray c v (Y k)) (ray c v (Z k))=
    c^2*v^2*spinWeight k:=by
  unfold kin
  simp_rw [ray_norm,←mul_add]
  rw [spin_norm,spinWeight]
theorem ray_energy(k:ℕ)(c f:ℝ):
    energy (c:ℂ) (ray c f (X k)) (ray c f (Y k)) (ray c f (Z k))=
      c^4*f^2*(1-f)^2*spinWeight k:=by
  unfold energy
  rw [ray_F c f YZ,ray_F c f ZX,ray_F c f XY,ray_D]
  have J:BetaSuperpotential.norm2 (0:RankJumpNahm.M k)=0:=(BetaSuperpotential.norm_zero _).mpr rfl
  simp only [J,add_zero,norm_scale,←mul_add]
  rw [spin_norm,spinWeight]
  simp only [Complex.normSq_mul,Complex.normSq_I,one_mul,Complex.normSq_ofReal]
  ring

theorem ray_chiral{k:ℕ}(c f:ℝ)(T:RankJumpNahm.M k):
    ray c f T=N1StarVacuum.chiral ((c*f:ℝ):ℂ) T:=rfl
theorem ray_W(k:ℕ)(c f:ℝ):
    W (c:ℂ) (ray c f (X k)) (ray c f (Y k)) (ray c f (Z k))=
      ((-c^3*spinWeight k*(f^2/2-f^3/3):ℝ):ℂ):=by
  let d:ℂ:=((c*f:ℝ):ℂ)
  let A:=N1StarVacuum.chiral d (X k)
  let B:=N1StarVacuum.chiral d (Y k)
  let C:=N1StarVacuum.chiral d (Z k)
  have J:=N1StarVacuum.critical_value k d
  have S:=congrArg trace (N1StarVacuum.chiral_casimir k d)
  simp only [trace_add,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at S
  change trace (A*A)+trace (B*B)+trace (C*C)=_ at S
  simp only [ray_chiral]
  change W (c:ℂ) A B C=_
  calc
    _=W d A B C+((c:ℂ)-d)/2*(trace (A*A)+trace (B*B)+trace (C*C)):=by unfold W;ring
    _=_ :=by
      rw [show W d A B C= -d^3*(k:ℂ)*((k:ℂ)^2-1)/24 from J,S]
      unfold d spinWeight
      push_cast;ring
theorem ray_Wre(k:ℕ)(c f:ℝ):
    (W (c:ℂ) (ray c f (X k)) (ray c f (Y k)) (ray c f (Z k))).re=
      -c^3*spinWeight k*(f^2/2-f^3/3):=by
  rw [ray_W]
  exact Complex.ofReal_re _
theorem wall_Wre(k:ℕ)(c x:ℝ):
    (W (c:ℂ) (wallField c x (X k)) (wallField c x (Y k)) (wallField c x (Z k))).re=
      -c^3*spinWeight k*primitive (mass c) x:=by
  exact ray_Wre k c (profile (mass c) x)

theorem actual_density(k:ℕ)(g c x:ℝ):
    density k g c x=physicalFactor k g c*(mass c*shape (mass c) x):=by
  unfold density Ewall wallField wallVelocity
  rw [ray_kin,ray_energy]
  unfold physicalFactor speed mass shape
  ring_nf
  -- sqrt² 2 is the only non-polynomial constant.
  rw [show (Real.sqrt 2)^2=2 by norm_num]
  <;>ring
theorem density_integrable(k:ℕ)(g:ℝ){c:ℝ}(H:0<c):
    Integrable (density k g c):=by
  have M:0 < mass c:=by unfold mass;positivity
  rw [show density k g c=(fun x↦physicalFactor k g c*(mass c*shape (mass c) x)) from funext (actual_density k g c)]
  exact (primitive_integrable M).const_mul _
theorem tension(k:ℕ)(g:ℝ){c:ℝ}(H:0<c):
    (∫x,density k g c x)=physicalFactor k g c/6:=by
  have M:0 < mass c:=by unfold mass;positivity
  have E:=integral_of_hasDerivAt_of_tendsto (prim_D (mass c)) (primitive_integrable M) (prim_left M) (prim_right M)
  rw [sub_zero] at E
  rw [show density k g c=(fun x↦physicalFactor k g c*(mass c*shape (mass c) x)) from funext (actual_density k g c)]
  rw [integral_const_mul,E]
  ring
theorem physical_tension(k:ℕ)(g:ℝ){m:ℝ}(M:0 < m):
    (∫x,density k g (m/Real.sqrt 2) x)=m^3*(k:ℝ)*((k:ℝ)^2-1)/(12*g^2):=by
  have C:0 < m/Real.sqrt 2:=by positivity
  rw [tension k g C]
  unfold physicalFactor spinWeight
  by_cases G:g=0
  · simp [G]
  · field_simp [G,show Real.sqrt (2:ℝ)≠0 by positivity]
    rw [show (Real.sqrt 2)^2=2 by norm_num]
    ring
theorem exact_W_jump_tension(k:ℕ)(g:ℝ){c:ℝ}(C:0<c):
    (∫x,density k g c x)=-(4*Real.sqrt 2/g^2)*
      ((W (c:ℂ) (ray c 1 (X k)) (ray c 1 (Y k)) (ray c 1 (Z k))).re-
        (W (c:ℂ) (ray c 0 (X k)) (ray c 0 (Y k)) (ray c 0 (Z k))).re):=by
  rw [ray_Wre,ray_Wre,tension k g C]
  unfold physicalFactor
  ring

/-- The explicit wall attains the full-path lower bound among
the stated differentiable matrix class with these asymptotic W
values, not merely a stationary logistic restricted ansatz. -/
theorem global_wall_min(k:ℕ){g c:ℝ}(G:0<g)(C:0<c)
    (A B C0 Ap Bp Cp:ℝ→RankJumpNahm.M k)
    (HA:∀t,Jet t A (Ap t))(HB:∀t,Jet t B (Bp t))(HC:∀t,Jet t C0 (Cp t))
    (JE:Integrable (fun t↦Ewall g (c:ℂ) (A t) (B t) (C0 t) (Ap t) (Bp t) (Cp t)))
    (JW:Integrable (fun t↦flux (c:ℂ) (A t) (B t) (C0 t) (Ap t) (Bp t) (Cp t)))
    (L:Tendsto (fun t↦(W (c:ℂ) (A t) (B t) (C0 t)).re) atBot (𝓝 0))
    (R:Tendsto (fun t↦(W (c:ℂ) (A t) (B t) (C0 t)).re) atTop (𝓝 (-c^3*spinWeight k/6))):
    (∫x,density k g c x)≤∫t,Ewall g (c:ℂ) (A t) (B t) (C0 t) (Ap t) (Bp t) (Cp t):=by
  have J:=global_wall_bound G (c:ℂ) A B C0 Ap Bp Cp HA HB HC JE JW L R
  rw [tension k g C]
  unfold physicalFactor
  convert J using 1 <;>ring
#print axioms wall_jet
#print axioms wall_gradient
#print axioms physical_tension
#print axioms exact_W_jump_tension
#print axioms global_wall_min
end AdS5CFT4.Localization.N1StarWall
