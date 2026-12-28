import AdS5CFT4.Perturbative.BassoBesselContour
/-! # Single-valued Bethe resolvent fixes the small-spin anomalous dimension
Inputs: the physical linearized mode-scaled SL₂ Bethe ODE in the bulk and
analytic regularity at the Zhukovsky endpoints. Neither a Bessel law,
a residue vanishing, nor a standing wave energy is an assumption. FTC on
one actual circle and its computed Laurent periods force the exact slope.
Identifying this analytic resolvent with the full QSC is still physical
input. No assertion about finite spin, arbitrary mode, or finite N. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Basso
open Complex MeasureTheory Filter Set Angular
set_option linter.unusedSimpArgs false
def ratioSlope (j:ℕ) (L:ℝ):=L*bessel (j+1) L/(j*bessel j L)
def circleEq (k:ℕ) (S L:ℂ) (R:ℝ) (G:ℂ→ℂ):=
  ∀x:ℂ,‖x‖=R→DifferentiableAt ℂ G x ∧
    kinetic x*deriv G x+drift (k+1) L x*G x=forcing S L (G 0) (G 1) (G (-1)) x

theorem vanishing_period {k:ℕ} {S:ℂ} {R L:ℝ} (RR:0<R) (T:R<1) 
    (G:ℂ→ℂ) (P:regularAt (k+1) S L (G 0) (G 1) (G (-1)) G 1)
    (M:regularAt (k+1) S L (G 0) (G 1) (G (-1)) G (-1)) (C:circleEq k S L R G):
    let j:ℂ:=k+1
    let Γ:=G (-1)-G 1
    (-(L:ℂ)/(4*j)*I)*(Γ*j*avg (radMode (k+1) L R)+(L:ℂ)*S*avg (radMode (k+2) L R))=0:=by
  let j:ℂ:=k+1;let Γ:=G (-1)-G 1;let B:ℂ:= -(L:ℂ)/(4*j)*I
  let Z:=circleMap (0:ℂ) R
  let F:=primitive k S (L:ℂ) Γ G ∘ Z
  let W:=fun θ=>B*(Γ*j*radMode (k+1) L R θ+(L:ℂ)*S*radMode (k+2) L R θ)
  have cont:Continuous W:=continuous_const.mul ((continuous_const.mul (rad_cont _ _ _)).add (continuous_const.mul (rad_cont _ _ _)))
  have A (θ:ℝ):HasDerivAt F (W θ) θ:=by
    have N:‖Z θ‖=R:=by dsimp [Z];simp [abs_of_pos RR]
    have X:Z θ≠0:=by intro h;rw [h,norm_zero] at N;linarith
    have D:(Z θ)^2-1≠0:=by
      intro h;have u:=congrArg norm (sub_eq_zero.mp h);rw [norm_pow,norm_one,N] at u;nlinarith
    obtain ⟨V,K⟩:=C (Z θ) N
    have H:=(primitive_jet G P M X D V K).scomp θ (hasDerivAt_circleMap 0 R θ)
    apply H.congr_deriv
    dsimp only [W,B,radMode,smul_eq_mul,Z,Γ,j];rw [pow_succ,pow_succ];ring
  have integral:(∫θ in (0:ℝ)..2*Real.pi,W θ)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>A θ) (cont.intervalIntegrable _ _)]
    have per:Z (2*Real.pi)=Z 0:=by simpa only [zero_add] using periodic_circleMap 0 R 0
    simp only [F,Function.comp_apply,per,sub_self]
  have Z0:avg W=0:=by unfold avg;rw [integral,mul_zero]
  change B*(_+_)=0
  unfold avg;unfold avg W at Z0
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((rad_cont _ _ _).intervalIntegrable (μ:=volume) _ _ |>.const_mul _)
    ((rad_cont _ _ _).intervalIntegrable (μ:=volume) _ _ |>.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at Z0
  linear_combination Z0

theorem anomalous_dimension {k:ℕ} {S:ℂ} {R L:ℝ} (RR:0<R) (T:R<1) (LL:0<L) 
    (G:ℂ→ℂ) (P:regularAt (k+1) S L (G 0) (G 1) (G (-1)) G 1)
    (M:regularAt (k+1) S L (G 0) (G 1) (G (-1)) G (-1)) (C:circleEq k S L R G):
    G (-1)-G 1=S*(ratioSlope (k+1) L:ℝ):=by
  have A:=vanishing_period RR T G P M C
  dsimp only at A;rw [rad_moment _ RR LL.le,rad_moment _ RR LL.le] at A
  have J:(k:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero k
  have B:(bessel (k+1) L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (first_term_pos _ LL).ne'
  have U: -(L:ℂ)/(4*((k:ℂ)+1))*I≠0:=mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr LL.ne')) (mul_ne_zero (by norm_num) J)) I_ne_zero
  have V:= (mul_eq_zero.mp A).resolve_left U
  rw [show k+2=(k+1)+1 by omega,pow_succ (-1:ℂ) (k+1)] at V
  have W:(-1:ℂ)^(k+1) * ((G (-1)-G 1)*(k+1)*bessel (k+1) L-(L:ℂ)*S*bessel (k+2) L)=0:=by linear_combination V
  have D:=(mul_eq_zero.mp W).resolve_left (pow_ne_zero _ (by norm_num))
  unfold ratioSlope;push_cast;field_simp [B,J];linear_combination D
end AdS5CFT4.Perturbative.Basso
#print axioms AdS5CFT4.Perturbative.Basso.anomalous_dimension
