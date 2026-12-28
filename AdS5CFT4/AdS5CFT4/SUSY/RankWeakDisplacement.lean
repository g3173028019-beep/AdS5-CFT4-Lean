import AdS5CFT4.Localization.RankJumpMoment
import AdS5CFT4.SUSY.RankGraphMass
/-! Actual weak collective rank-jump scalar φ_i=t_i f, along the
three-dimensional irreducible Nahm residue t_i. The ordinary N=4
bosonic convention is (1/gYM²) Tr[(Dφ_i)²−Σ_{i<j}[φ_i,φ_j]²].
The gauge singlet direction has zero gauge current since [t_i,t_i]=0.
This is a selected classical fluctuation, not all hard mixed modes. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankWeakDisplacement
open Matrix Real
open AdS5CFT4.Localization.RankJumpNahm (M X Y Z comm XY YZ ZX casimir)
def cas(k:ℕ):M k:=X k*X k+Y k*Y k+Z k*Z k
def vec(T:M k)(f:ℝ):M k:=(f:ℂ) • T
lemma actual_kinetic(k:ℕ)(f:ℝ):
 vec (X k) f*vec (X k) f+vec (Y k) f*vec (Y k) f+
   vec (Z k) f*vec (Z k) f=((f:ℂ)^2) • cas k:=by
 unfold vec cas
 simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_add,pow_two]
lemma comm_scale(A B:M k)(f:ℝ):
 comm (vec A f) (vec B f)=((f:ℂ)^2) • comm A B:=by
 unfold AdS5CFT4.Localization.RankJumpNahm.comm vec
 simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_sub,pow_two]
def sqPot(k:ℕ)(f:ℝ):M k:=
 -(comm (vec (X k) f) (vec (Y k) f))^2-
 (comm (vec (Y k) f) (vec (Z k) f))^2-
 (comm (vec (Z k) f) (vec (X k) f))^2
theorem actual_potential(k:ℕ)(f:ℝ):sqPot k f=(f:ℂ)^4 • cas k:=by
 unfold sqPot cas
 rw [comm_scale,comm_scale,comm_scale,XY,YZ,ZX]
 simp only [smul_smul,pow_two,Matrix.smul_mul,Matrix.mul_smul]
 have C:((f:ℂ)*(f:ℂ)*Complex.I)*((f:ℂ)*(f:ℂ)*Complex.I)= -((f:ℂ)^4):=by
  rw [show ((f:ℂ)*(f:ℂ)*Complex.I)*((f:ℂ)*(f:ℂ)*Complex.I)=
      (f:ℂ)^4*Complex.I^2 by ring,Complex.I_sq];ring
 simp only [C,neg_smul,pow_two]
 module
def color(k:ℕ):ℝ:=(k:ℝ)*((k:ℝ)^2-1)/4
theorem measured_color(k:ℕ):(cas k).trace=(color k:ℂ):=by
 unfold cas color
 rw [casimir,Matrix.trace_smul,Matrix.trace_one]
 simp [Fintype.card_fin]
 push_cast
 ring
theorem trace_reduced(k:ℕ)(f h:ℝ):
 (vec (X k) h*vec (X k) h+vec (Y k) h*vec (Y k) h+
   vec (Z k) h*vec (Z k) h+sqPot k f).trace=
 ((color k*(h^2+f^4):ℝ):ℂ):=by
 rw [actual_kinetic,actual_potential,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,measured_color]
 push_cast
 simp
 ring
def amp(f h:ℝ)(η v:ℝ)(t:ℝ):ℝ:=(h+t*v)^2+(f+t*η)^4
theorem hessian(f h η v:ℝ):
 HasDerivAt (deriv (amp f h η v)) (2*(v^2+6*f^2*η^2)) 0:=by
 have J(t:ℝ):HasDerivAt (amp f h η v)
     (2*(h+t*v)*v+4*(f+t*η)^3*η) t:=by
  unfold amp
  have H:=((hasDerivAt_id' t).mul_const v).const_add h
  have G:=((hasDerivAt_id' t).mul_const η).const_add f
  apply ((H.pow 2).add (G.pow 4)).congr_deriv
  norm_num <;>ring
 rw [show deriv (amp f h η v)=fun t=>2*(h+t*v)*v+4*(f+t*η)^3*η from funext fun t=>(J t).deriv]
 have H:=((hasDerivAt_id' (0:ℝ)).mul_const v).const_add h
 have G:=((hasDerivAt_id' (0:ℝ)).mul_const η).const_add f
 apply (((H.const_mul 2).mul_const v).add (((G.pow 3).const_mul 4).mul_const η)).congr_deriv
 norm_num <;>ring
theorem Weyl_mass_boundary(φ:ℝ→ℝ)(u par:ℝ){z:ℝ}(P:0<z)(H:HasDerivAt φ u z):
 HasDerivAt (fun t=> -(φ t^2/t^3))
   ((u/z-φ z/z^2)^2+par/z^2+6*φ z^2/z^4-
      ((u^2+par)/z^2+4*φ z^2/z^4)) z:=by
 have D:HasDerivAt (fun t:ℝ=>t^3) (3*z^2) z:=by simpa using hasDerivAt_pow 3 z
 apply (((H.pow 2).div D (pow_ne_zero 3 P.ne')).neg).congr_deriv
 simp only [Pi.pow_apply]
 field_simp [P.ne'] <;>ring
#print axioms actual_potential
#print axioms trace_reduced
#print axioms hessian
#print axioms Weyl_mass_boundary
end AdS5CFT4.SUSY.RankWeakDisplacement
