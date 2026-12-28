import AdS5CFT4.Gauge.RindlerGaussReduction
import AdS5CFT4.Gauge.RindlerGaussPolynomial
/-! Genuine family of selected terminating scalar QNM candidates.
ν is any signed nonzero hyperbolic momentum (both signs correspond
to the same ν² eigenvalue); Δ>2 selects the standard normalizable
branch. Their geometric boundary conditions are checked separately.
No completeness claim for a full quasinormal spectrum. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Set Polynomial
open scoped Polynomial
def qOmega(n:ℕ)(Δ ν:ℝ):ℂ:=(ν:ℂ)-I*((Δ:ℂ)-1+2*n)
def qA(n:ℕ)(Δ ν:ℝ):ℂ:= -I*qOmega n Δ ν/2
def qB(Δ:ℝ):ℂ:=(Δ:ℂ)/2
def qb(n:ℕ)(ν:ℝ):ℂ:= -(n:ℂ)-I*(ν:ℂ)
def qc(n:ℕ)(Δ ν:ℝ):ℂ:=2-(Δ:ℂ)-2*n-I*(ν:ℂ)
def qP(n:ℕ)(Δ ν:ℝ):ℂ[X]:=gaussPoly n (qb n ν) (qc n Δ ν)
def qCompact(n:ℕ)(Δ ν:ℝ):CompactMode:=factoredMode (qP n Δ ν) (qA n Δ ν) (qB Δ)
def qRadial(L:ℝ)(lp:0<L)(n:ℕ)(Δ ν:ℝ):RadialMode L:=liftMode L lp (qCompact n Δ ν)
theorem q_nonresonance(n:ℕ)(Δ:ℝ){ν:ℝ}(H:ν≠0)(k:ℕ):(k:ℂ)+qc n Δ ν≠0:=by
  intro Q
  have E:=congrArg Complex.im Q
  simp [qc,Complex.mul_re,Complex.mul_im] at E
  exact H E
theorem indicial_A (n:ℕ)(Δ ν:ℝ):
    (qA n Δ ν)^2= -(qOmega n Δ ν)^2/4:=by
  unfold qA
  rw [div_pow,mul_pow,neg_sq,Complex.I_sq]
  ring
theorem indicial_B (Δ:ℝ):(qB Δ)*(qB Δ-2)=((Δ*(Δ-4):ℝ):ℂ)/4:=by unfold qB;push_cast;ring
theorem q_parameters (n:ℕ)(Δ ν:ℝ):
    1+2*qA n Δ ν=qc n Δ ν ∧
    2*(qA n Δ ν+qB Δ)=1-(n:ℂ)+qb n ν ∧
    -((qA n Δ ν+qB Δ-1/2)^2+(ν:ℂ)^2/4)=(n:ℂ)*qb n ν:=by
  unfold qA qB qOmega qb qc
  constructor
  · ring_nf;simp [Complex.I_sq];ring
  constructor
  · ring_nf;simp [Complex.I_sq];ring
  · ring_nf;simp [Complex.I_sq,Complex.I_pow_three];ring
theorem q_compact_equation (n:ℕ)(Δ:ℝ){ν:ℝ}(H:ν≠0){x:ℝ}(X:x∈Ioo (0:ℝ) 1):
    compactRow (qOmega n Δ ν) ν (Δ*(Δ-4)) x
      ((qCompact n Δ ν).F x) ((qCompact n Δ ν).B x) ((qCompact n Δ ν).C x)=0:=by
  unfold qCompact factoredMode
  simp only
  rw [genuine_gauss_reduction _ _ _ _ _ _ X (indicial_A n Δ ν) (indicial_B Δ)]
  rw [(q_parameters n Δ ν).1,(q_parameters n Δ ν).2.1]
  have G:=gauss_poly_equation n (qb n ν) (qc n Δ ν) (x:ℂ) (q_nonresonance n Δ H)
  unfold qP
  have K:= (q_parameters n Δ ν).2.2
  -- The constant coefficient is −a b = n b.
  have K':((qA n Δ ν+qB Δ-1/2)^2+(ν:ℂ)^2/4)= -(n:ℂ)*qb n ν:=by linear_combination -K
  rw [K']
  have E:(x:ℂ)*(1-(x:ℂ))*(gaussPoly n (qb n ν) (qc n Δ ν)).derivative.derivative.eval (x:ℂ)+
      (qc n Δ ν-(1-(n:ℂ)+qb n ν)*(x:ℂ))*(gaussPoly n (qb n ν) (qc n Δ ν)).derivative.eval (x:ℂ)-
      (-(n:ℂ)*qb n ν)*(gaussPoly n (qb n ν) (qc n Δ ν)).eval (x:ℂ)=0:=by linear_combination G
  rw [E,mul_zero]
theorem original_qnm_solution {L:ℝ}(lp:0<L)(n:ℕ)(Δ:ℝ){ν:ℝ}(H:ν≠0)(q:Idx→ℝ)(rp:L<q 1):
    originalEL L (qOmega n Δ ν/(L:ℂ)) ν (Δ*(Δ-4)/L^2) (qRadial L lp n Δ ν).R q=0:=by
  rw [mode_on_shell_iff lp rp (qRadial L lp n Δ ν)]
  unfold qRadial
  rw [actual_radial_transform lp rp (qCompact n Δ ν)]
  have W:qOmega n Δ ν/(L:ℂ)*(L:ℂ)=qOmega n Δ ν:=by field_simp [Complex.ofReal_ne_zero.mpr lp.ne']
  have M:Δ*(Δ-4)/L^2*L^2=Δ*(Δ-4):=by field_simp [lp.ne']
  rw [W,M,q_compact_equation n Δ H (compact_inside lp rp),mul_zero]
theorem damped_frequency (n:ℕ){Δ:ℝ}(D:2<Δ)(ν:ℝ):
    (qOmega n Δ ν).re=ν ∧ (qOmega n Δ ν).im= -(Δ-1+2*n) ∧ (qOmega n Δ ν).im<0:=by
  simp [qOmega,Complex.mul_re,Complex.mul_im]
  linarith [show 0≤(n:ℝ) by positivity]
#print axioms original_qnm_solution
#print axioms damped_frequency
end AdS5CFT4.Gauge.Rindler
