import AdS5CFT4.Protected.IIBThreeFormProduct
/-! KK mass equation of the complex two-form. The independent IIB
linearized input is d*G=iF5∧G (constant axiodilaton, zero background
three-form), in the canonical normalization of the already checked
D3 RR flux. One also requires an actual sphere scalar Laplace mode.
The local ten-dimensional equation is reduced here before diagonalizing.
References: Gauntlett et al. arXiv:0707.2315 Appendix A.3 (G∧F5
ordered there); Arutyunov--Frolov hep-th/9807046 on AdS5 two-forms.
No claim of the full interacting IIB system is made. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators
def eigenvalue(k:ℕ)(L:ℝ):ℝ:=(k:ℝ)*(k+4)/L^2
lemma top_star(L:ℝ)(Y:Chart→ℂ)(y:Chart):
 starFieldS L 0 (yField Y) y univ=(((sScale L y)^5:ℝ):ℂ)*Y y:=by
 unfold starFieldS starS hScale yField
 rw [compl_univ]
 norm_num [signS,sort5]
/-- Reduction of every (3,5) component of the original linearized IIB
three-form equation. The sphere eigenmode is the independently
defined differential relation d_S* d_SY=-λ *_S Y; no 5d mass input. -/
theorem reduced_equation(L:ℝ)(B:Field)(Y:Chart→ℂ)(x:ProductChart)(lam:ℝ)
 (hAB:smoothAt (starFieldA L 3 (d5 B)) x.1)
 (hAY:smoothAt (starFieldS L 0 (yField Y)) x.2)
 (hBB:smoothAt (starFieldA L 2 B) x.1)
 (hBY:smoothAt (starFieldS L 1 (d5 (yField Y))) x.2)
 (hLap:d5 (starFieldS L 1 (d5 (yField Y))) x.2 univ=
   -(lam:ℂ)*starFieldS L 0 (yField Y) x.2 univ)
 (hNZ:starFieldS L 0 (yField Y) x.2 univ≠0)
 (I:Slot)(hi:I.card=3)
 (eom:d10 (starG L B Y) x I univ=Complex.I*rrMagneticWedge L B Y x I):
 d5 (starFieldA L 3 (d5 B)) x.1 I-(lam:ℂ)*starFieldA L 2 B x.1 I=
 -(Complex.I*(4/L:ℝ))*d5 B x.1 I:=by
 rw [(differentiated_star L B Y x hAB hAY hBB hBY I univ).1 hi (by simp),hLap,rr_magnetic_read L B Y x I hi] at eom
 have S:=top_star L Y x.2
 apply mul_right_cancel₀ hNZ
 rw [S]
 rw [S] at eom
 linear_combination eom
/-- The (4,4) constraint: for a nonconstant selected harmonic, its
nonzero angular derivative makes d_A*B=0, without assuming a gauge. -/
theorem reduced_constraint(L:ℝ)(B:Field)(Y:Chart→ℂ)(x:ProductChart)
 (hAB:smoothAt (starFieldA L 3 (d5 B)) x.1)
 (hAY:smoothAt (starFieldS L 0 (yField Y)) x.2)
 (hBB:smoothAt (starFieldA L 2 B) x.1)
 (hBY:smoothAt (starFieldS L 1 (d5 (yField Y))) x.2)
 (I J:Slot)(hi:I.card=4)(hj:J.card=4)
 (hNZ:starFieldS L 1 (d5 (yField Y)) x.2 J≠0)
 (eom:d10 (starG L B Y) x I J=0):
 d5 (starFieldA L 2 B) x.1 I=0:=by
 rw [(differentiated_star L B Y x hAB hAY hBB hBY I J).2 hi hj,neg_eq_zero,mul_eq_zero] at eom
 exact eom.resolve_right hNZ
def cscale(c:ℂ)(B:Field):Field:=fun x I=>c*B x I
lemma d5_scale(c:ℂ)(B:Field)(x:Chart)(I:Slot)(h:smoothAt B x):
 d5 (cscale c B) x I=c*d5 B x I:=by
 unfold d5 cscale
 have E(i:Idx):partDeriv (fun y=>c*B y (I.erase i)) x i=c*partDeriv (fun y=>B y (I.erase i)) x i:=by
   unfold partDeriv
   rw [((h (I.erase i)).hasFDerivAt.const_mul c).fderiv]
   rfl
 simp_rw [E,mul_sum]
 apply sum_congr rfl;intro i h;ring
def massOp(L:ℝ)(B:Field):Field:=cscale Complex.I (starFieldA L 3 (d5 B))
theorem mass_op_scale(L:ℝ)(c:ℂ)(B:Field)(x:Chart)(I:Slot)(h:smoothAt B x):
 massOp L (cscale c B) x I=c*massOp L B x I:=by
 unfold massOp cscale starFieldA starA
 have E:=d5_scale c B x Iᶜ h
 unfold cscale at E
 rw [E]
 ring
/-- Actual first-order operator squared, from the negative
Lorentzian Hodge square and the real RR coefficient. -/
theorem mass_polynomial{L:ℝ}(hL:0<L)(B:Field)(x:Chart)(hx:0<x 4)(lam:ℝ)
 (hReg:smoothAt (starFieldA L 3 (d5 B)) x)
 (E:∀I:Slot,I.card=3→d5 (starFieldA L 3 (d5 B)) x I-(lam:ℂ)*starFieldA L 2 B x I=
 -(Complex.I*(4/L:ℝ))*d5 B x I)(I:Slot)(hi:I.card=2):
 massOp L (massOp L B) x I-(4/L:ℝ)*massOp L B x I-(lam:ℂ)*B x I=0:=by
 let a:=aScale L x
 let C:ℂ:=(hScale a 3:ℂ)*(signA Iᶜ:ℂ)
 have H:=E Iᶜ (by simp [card_compl,hi])
 have S:=star_square (a:=a) (positive_a hL hx).ne' (B x) I hi
 change C*starFieldA L 2 B x Iᶜ= -B x I at S
 have T:massOp L (massOp L B) x I= -C*d5 (starFieldA L 3 (d5 B)) x Iᶜ:=by
   unfold massOp
   change Complex.I*(C*d5 (cscale Complex.I (starFieldA L 3 (d5 B))) x Iᶜ)=_
   rw [d5_scale _ _ _ _ hReg]
   calc _=(Complex.I*Complex.I)*(C*d5 (starFieldA L 3 (d5 B)) x Iᶜ):=by ring
    _=_:=by rw [Complex.I_mul_I];ring
 rw [T]
 change -C*d5 (starFieldA L 3 (d5 B)) x Iᶜ-(4/L:ℝ)*(Complex.I*(C*d5 B x Iᶜ))-(lam:ℂ)*B x I=0
 linear_combination -C*H-(lam:ℂ)*S
/-- For any nonzero first-order eigenmode, the two signed masses are
the physical -k/L and (k+4)/L branches. -/
theorem eigen_roots{L:ℝ}(hL:0<L)(k:ℕ)(B:Field)(m:ℝ)(x:Chart)(I:Slot)(hI:I.card=2)
 (hB:smoothAt B x)(hn:B x I≠0)
 (mode:massOp L B=cscale (m:ℂ) B)
 (poly:massOp L (massOp L B) x I-(4/L:ℝ)*massOp L B x I-(eigenvalue k L:ℂ)*B x I=0):
 m*L= -(k:ℝ) ∨ m*L=(k:ℝ)+4:=by
 have E:=congrFun (congrFun mode x) I
 rw [mode,mass_op_scale L _ B x I hB,E] at poly
 unfold cscale at poly
 have H:((m:ℂ)^2-(4/L:ℝ)*(m:ℂ)-(eigenvalue k L:ℂ))*B x I=0:=by linear_combination poly
 have A:= (mul_eq_zero.mp H).resolve_right hn
 have R:m^2-(4/L)*m-eigenvalue k L=0:=by exact_mod_cast A
 have Z:(m*L+(k:ℝ))*(m*L-((k:ℝ)+4))=0:=by
   unfold eigenvalue at R
   field_simp [hL.ne'] at R
   linear_combination R
 rcases mul_eq_zero.mp Z with Z|Z
 · left;linarith
 · right;linarith
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.reduced_equation
#print axioms AdS5CFT4.Protected.KK.ThreeForm.mass_polynomial
#print axioms AdS5CFT4.Protected.KK.ThreeForm.eigen_roots
