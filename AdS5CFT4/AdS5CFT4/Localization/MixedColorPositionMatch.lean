import AdS5CFT4.Localization.MixedColorMarked
import AdS5CFT4.Localization.MixedColorDiagonal
import AdS5CFT4.Localization.MassLocalChargeFour
import AdS5CFT4.SUSY.OneLoopIntegrated
/-! # Independent weak 22pp position-space and localization coefficients
Physical diagram input: D'Alessandro–Genovese hep-th/0504061v2
Eq.(23) gives the one-loop active-pair color and the scalar box.
Paul–Perlmutter–Raj arXiv:2209.06639 Eq.(E.2) writes the reduced
one-loop function as −2 C_1 (u/v) Φ¹; the extra free propagator
normalization relative to equal external legs is 1/(4π²).
We compute its genuine all-charge finite-color coefficient via the
marked contraction, and reuse the independent actual four-dimensional
box period. The localization prescription (2.14) and flavor Ward
identification are separate physical inputs, not assumed in either
mathematical calculation.
-/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.MixedColor
open AdS5CFT4.SUSY.BoxPeriod
open MassLocal MatrixStein

variable{ι:Type*}[Fintype ι][DecidableEq ι]{N:ℕ}

def freeColor(F G:Form N ι)(c:ℂ):ℝ:=(wickColor F G c).re
def C1(F G:Form N ι)(c:ℂ):ℝ:=(markedColor F G c).re/(4*π^2)

theorem C1_actual(F G:Form N ι)(c:ℂ){k l:ι}(KL:k≠l)(P:2≤Fintype.card ι):
    C1 F G c=(N:ℝ)*(Fintype.card ι:ℝ)*freeColor F G c/(16*π^2):=by
  have H:=congrArg Complex.re (marked_ratio F G c KL P)
  norm_num [Complex.mul_re] at H
  unfold C1 freeColor
  field_simp [Real.pi_ne_zero]
  linarith only [H]

/-- PPR (2.13), (E.5) normalization; one fourth the DGW -8/π kernel. -/
def iTwoPPR(T:ℝ→ℝ→ℝ):ℝ:=iTwo T/4

def reducedOne(F G:Form N ι)(c:ℂ)(r θ:ℝ):ℝ:=-2*C1 F G c*ladder r θ

theorem iTwo_line(a:ℝ):iTwoPPR (fun r θ↦a*ladder r θ)=a*iTwoPPR ladder:=by
  unfold iTwoPPR iTwo
  have E(r:ℝ):(∫θ,r^3*sin θ^2/(Localization.BoxAngular.D r θ)^2*(a*ladder r θ) ∂Localization.BoxParameter.angles)=
      a*(∫θ,r^3*sin θ^2/(Localization.BoxAngular.D r θ)^2*ladder r θ ∂Localization.BoxParameter.angles):=by
    rw [←integral_const_mul]
    congr 1
    funext θ
    ring
  simp_rw [E,integral_const_mul]
  ring

theorem pp_box:iTwoPPR ladder=-3*MassKernel.moment 3:=by
  unfold iTwoPPR
  rw [box_integral]
  ring

theorem position_first_coefficient(F G:Form N ι)(c:ℂ){k l:ι}(KL:k≠l)(P:2≤Fintype.card ι):
    iTwoPPR (reducedOne F G c)=3*N*(Fintype.card ι:ℝ)*MassKernel.moment 3*freeColor F G c/(8*π^2):=by
  change iTwoPPR (fun r θ↦(-2*C1 F G c)*ladder r θ)=_
  rw [iTwo_line,pp_box,C1_actual F G c KL P]
  ring

variable{κ:Type*}[Fintype κ][DecidableEq κ]

/-- In the matched charge J, normalize a true moving sphere primary
by its conformal measured norm, multiply by R_J/4 as in PPR (2.14).
Then the independently verified position-space coefficient times
16π² (g²=16π²s²) is exactly the resulting leading Barnes-scale jet.
The comparison requires the usual physical source/operator dictionary
and no assumption of equality of the two integrals. -/
theorem moving_position_match(N0:0<N)(F G:Form N ι)(c:ℂ){k l:ι}(KL:k≠l)
    (P:2≤Fintype.card ι)(B:κ→MassLocal.Poly N)(p:MassLocal.Poly N)
    (O:∀s i,cross B p s 0 i=0)(D:∀s,(gram B s 0).det≠0)
    (neutral:MatrixVectorField.V 0 p=0)
    (normalEuler:W (p*(MatrixVectorField.V 1 p-MvPolynomial.C (Fintype.card ι:ℝ)*p))=0)
    (WN:W (p*p)≠0):
    Tendsto (fun s:ℝ↦(freeColor F G c/(4*W (p*p)))*
      (deriv (deriv (fun m↦localMoment (primary B p s m*primary B p s m) s m)) 0/s^2))
      (𝓝[≠] 0) (𝓝 (16*π^2*iTwoPPR (reducedOne F G c))):=by
  have T:=(moving_charge_coefficient (J:=Fintype.card ι) N0 B p O D neutral normalEuler).const_mul
    (freeColor F G c/(4*W (p*p)))
  rw [position_first_coefficient F G c KL P]
  convert T using 1
  field_simp [WN,Real.pi_ne_zero] <;> ring

/-- The explicit radial double trace uses the actual symmetrized
two-quadratic color product and the actual moving charge-four source.
In PPR conventions p=4 has common color factor 2⁴/4²=1. -/
theorem radial_four_position{N:ℕ}(N2:2≤N):
    let F:=doubleTrace (by omega:0<N) 2 2
    Tendsto (fun s:ℝ↦(freeColor F F 1/(4*W (p4 N*p4 N)))*
      (deriv (deriv (fun m↦localMoment
       (primary (lower4 N) (p4 N) s m*primary (lower4 N) (p4 N) s m) s m)) 0/s^2))
      (𝓝[≠] 0) (𝓝 (16*π^2*iTwoPPR (reducedOne F F 1))):=by
  have N0:0<N:=by omega
  let F:=doubleTrace N0 2 2
  have D0:0<ChiralQuadratic.d N:=by
    have H:(2:ℝ)≤N:=by exact_mod_cast N2
    unfold ChiralQuadratic.d;nlinarith
  have WN:W (p4 N*p4 N)≠0:=by rw [p4_norm N0];positivity
  have P:2≤Fintype.card (Fin 2⊕Fin 2):=by simp
  have H:=moving_position_match N0 F F 1
    (show (Sum.inl (0:Fin 2):Fin 2⊕Fin 2)≠Sum.inl 1 by simp) P
    (lower4 N) (p4 N) (lower4_orthogonal N0) (lower4_det_nonzero N2) (p4_center N0)
    (by simpa using p4_normalEuler N0) WN
  exact H

#print axioms position_first_coefficient
#print axioms moving_position_match
#print axioms radial_four_position
end AdS5CFT4.Localization.MixedColor
