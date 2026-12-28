import AdS5CFT4.Localization.CommutingCylinder
import AdS5CFT4.Perturbative.PPWaveWorldsheet
/-! # Actual root oscillator of the selected cylinder matrix model
The interaction is the actual quadraticCoefficient of the original
four-dimensional scalar potential (Moduli.scalarPotential_quadratic_limit).
Both ordered root directions occur in the sum and a Hermitian root and its
conjugate have equal norm. After canonical rescaling and integrating
S³, the per-ordered-root potential is 1/2|y|²+g²/(4V) wedge².
The five transverse complex root polarizations are the complement of
the actual longitudinal gauge direction. Restrict to any fixed such
polarization and real-valued amplitude; its genuine time derivative
Euler equation determines the positive frequency. Free oscillator
quantization, zero-point subtraction and neglect of interactions are
effective inputs of the string-bit model, not proved for full SYM.
-/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CommutingOscillator
open Moduli CommutingCylinder

def posScale{n:ℕ}(s:ℝ)(x:Positions n):Positions n:=fun a i ↦s*x a i
def vectorScale(s:ℝ)(y:ComplexSix):ComplexSix:=fun i ↦(s:ℂ)*y i
theorem diag_scale{n:ℕ}(s:ℝ)(x:Positions n):
    scalarScale s (diagonalScalars x)=diagonalScalars (posScale s x):=by
  funext i;ext a b
  by_cases e:a=b<;>simp [scalarScale,diagonalScalars,posScale,e,Complex.ofReal_mul]
theorem displacement_scale{n:ℕ}(s:ℝ)(x:Positions n)(a b:Fin n):
    displacement (posScale s x) a b=fun i ↦s*displacement x a b i:=by
  funext i;simp [displacement,posScale,mul_sub]
theorem wedge_scale(s:ℝ)(d:RealSix)(y:ComplexSix):
    wedgeSq (fun i ↦s*d i) (vectorScale s y)=s^4*wedgeSq d y:=by
  unfold wedgeSq vectorScale
  simp only [Complex.ofReal_mul]
  have E(i j:Fin 6):(s:ℂ)*(d i:ℂ)*((s:ℂ)*y j)-(s:ℂ)*(d j:ℂ)*((s:ℂ)*y i)=
      ((s^2:ℝ):ℂ)*((d i:ℂ)*y j-(d j:ℂ)*y i):=by push_cast;ring
  simp_rw [E,Complex.normSq_mul,Complex.normSq_ofReal,←mul_sum]
  ring

/-- Literal true root interaction coefficient in the rescaled integrated
scalar action, not a mass inserted from magnon symmetry. -/
theorem integrated_hessian{n:ℕ}{g:ℝ}(G:g≠0)(x:Positions n)(Y:Scalars n):
    volume3*quadraticCoefficient g (posScale (scale g) x) (scalarScale (scale g) Y)=
    (g^2/(4*volume3))*
      ∑a:Fin n,∑b:Fin n,wedgeSq (displacement x a b) (fun i↦Y i a b):=by
  rw [quadraticCoefficient_roots]
  simp_rw [displacement_scale,show ∀a b:Fin n,(fun i ↦scalarScale (scale g) Y i a b)=
    vectorScale (scale g) (fun i↦Y i a b) by intros;rfl,wedge_scale,←mul_sum]
  rw [show (scale g)^4=((scale g)^2)^2 by ring,scale_sq]
  field_simp [G,volume3_pos.ne']
  <;>ring

def omegaSq(g:ℝ)(d:RealSix):ℝ:=1+g^2/volume3*massSq d
def omega(g:ℝ)(d:RealSix):ℝ:=sqrt (omegaSq g d)
theorem massSq_nonneg(d:RealSix):0≤massSq d:=sum_nonneg (fun _ _↦sq_nonneg _)
theorem omega_pos(g:ℝ)(d:RealSix):0<omega g d:=by
  unfold omega omegaSq
  exact sqrt_pos.mpr (by positivity [massSq_nonneg d,volume3_pos])
theorem omega_square(g:ℝ)(d:RealSix):omega g d^2=omegaSq g d:=by
  unfold omega omegaSq;exact sq_sqrt (by positivity [massSq_nonneg d,volume3_pos])
def potential(g:ℝ)(d:RealSix)(y:ComplexSix):ℝ:=
  rootNormSq y/2+g^2/(4*volume3)*wedgeSq d y
def lagrangian(g:ℝ)(d:RealSix)(y:ComplexSix)(q v:ℝ):ℝ:=
  rootNormSq (vectorScale v y)/2-potential g d (vectorScale q y)
theorem norm_scale(s:ℝ)(y:ComplexSix):rootNormSq (vectorScale s y)=s^2*rootNormSq y:=by
  unfold rootNormSq vectorScale
  simp_rw [Complex.normSq_mul,Complex.normSq_ofReal,←mul_sum];ring
theorem long_scale(s:ℝ)(d:RealSix)(y:ComplexSix):
    longitudinal d (vectorScale s y)=(s:ℂ)*longitudinal d y:=by
  unfold longitudinal vectorScale;rw [mul_sum]
  apply sum_congr rfl;intro i _;ring
theorem norm_pos{y:ComplexSix}(H:y≠0):0<rootNormSq y:=by
  by_contra! h
  have E:rootNormSq y=0:=le_antisymm h (sum_nonneg (fun _ _ ↦Complex.normSq_nonneg _))
  have Q:= (sum_eq_zero_iff_of_nonneg (fun i (_:i∈univ)↦Complex.normSq_nonneg (y i))).mp E
  apply H;funext i;exact Complex.normSq_eq_zero.mp (Q i (mem_univ i))
theorem transverse_potential(g:ℝ)(d:RealSix){y:ComplexSix}(T:longitudinal d y=0):
    potential g d y=omegaSq g d*rootNormSq y/2:=by
  rw [potential,wedge_gram,T,Complex.normSq_zero]
  unfold omegaSq
  ring
theorem actual_mode_lagrangian(g:ℝ)(d:RealSix){y:ComplexSix}(T:longitudinal d y=0)(q v:ℝ):
    lagrangian g d y q v=rootNormSq y*(v^2-omegaSq g d*q^2)/2:=by
  rw [lagrangian,transverse_potential g d (by rw [long_scale,T,mul_zero]),norm_scale,norm_scale]
  ring
theorem kinetic_derivative(g:ℝ)(d:RealSix){y:ComplexSix}(T:longitudinal d y=0)(q v:ℝ):
    HasDerivAt (lagrangian g d y q) (rootNormSq y*v) v:=by
  have E:=((((hasDerivAt_id v).pow 2).sub_const (omegaSq g d*q^2)).const_mul (rootNormSq y)).div_const 2
  convert E using 1
  · funext v;exact actual_mode_lagrangian g d T q v
  · simp [id];ring
theorem position_derivative(g:ℝ)(d:RealSix){y:ComplexSix}(T:longitudinal d y=0)(q v:ℝ):
    HasDerivAt (fun q↦lagrangian g d y q v) (-rootNormSq y*omegaSq g d*q) q:=by
  have E:=(((((hasDerivAt_id q).pow 2).const_mul (omegaSq g d)).const_sub (v^2)).const_mul (rootNormSq y)).div_const 2
  convert E using 1
  · funext q;exact actual_mode_lagrangian g d T q v
  · simp [id];ring

def euler(g:ℝ)(d:RealSix)(y:ComplexSix)(q:ℝ→ℝ)(t:ℝ):ℝ:=
  deriv (fun s↦deriv (lagrangian g d y (q s)) (deriv q s)) t-
    deriv (fun z↦lagrangian g d y z (deriv q t)) (q t)
theorem actual_euler(g:ℝ)(d:RealSix){y:ComplexSix}(T:longitudinal d y=0){q:ℝ→ℝ}{t a:ℝ}
    (D:HasDerivAt (deriv q) a t):
    euler g d y q t=rootNormSq y*(a+omegaSq g d*q t):=by
  unfold euler
  simp_rw [(kinetic_derivative g d T _ _).deriv,(position_derivative g d T _ _).deriv]
  rw [(D.const_mul (rootNormSq y)).deriv]
  ring
theorem actual_cosine(g:ℝ)(d:RealSix){y:ComplexSix}(T:longitudinal d y=0)(H:y≠0)
    {w:ℝ}(W:0≤w):
    (∀t,euler g d y (fun t ↦cos (w*t)) t=0)↔w=omega g d:=by
  have D(t:ℝ):HasDerivAt (deriv (fun t:ℝ↦cos (w*t))) (-w^2*cos (w*t)) t:=by
    have A(s:ℝ):deriv (fun t:ℝ↦cos (w*t)) s= -w*sin (w*s):=by
      have E : HasDerivAt (fun x:ℝ ↦cos (w*x)) (-w*sin (w*s)) s:=by
        convert (((hasDerivAt_id s).const_mul w).cos) using 1 <;> simp [id] <;> ring
      exact E.deriv
    rw [funext A]
    convert (((hasDerivAt_id t).const_mul w).sin.const_mul (-w)) using 1 <;> simp [id] <;> ring
  constructor
  · intro J
    have E:=J 0
    rw [actual_euler g d T (D 0)] at E
    simp only [mul_zero,cos_zero,mul_one] at E
    have F: -w^2+omegaSq g d=0:=(mul_eq_zero.mp E).resolve_left (norm_pos H).ne'
    nlinarith [omega_square g d,omega_pos g d]
  · rintro rfl t
    rw [actual_euler g d T (D t),omega_square];ring

#print axioms integrated_hessian
#print axioms actual_mode_lagrangian
#print axioms actual_euler
#print axioms actual_cosine
end AdS5CFT4.Localization.CommutingOscillator
