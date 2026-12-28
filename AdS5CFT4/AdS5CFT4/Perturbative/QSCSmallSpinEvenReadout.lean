import AdS5CFT4.Perturbative.QSCSmallSpinEvenAsymptotic
import AdS5CFT4.Perturbative.QSCSmallSpinTwistTwoReadout
/-! Arbitrary fixed even twist J=2(k+1): the actual finite-g
leading QSC solution has normalized A-products and the same
Basso small-spin slope. No integer-spin or finite-S claim. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Filter
open scoped Topology
open AdS5CFT4.Perturbative.Basso (bessel first_term_pos)

def Jtw(k:ℕ):ℕ:=2*k+2
def epsilonEven(g:ℝ)(k:ℕ):ℂ:=
  (Real.sqrt (Real.pi/((Jtw k:ℝ)*bessel (Jtw k) (2*chargeC g))):ℂ)*(1+I)
def slopeEven(g:ℝ)(k:ℕ):ℂ:=(2*chargeC g:ℝ)/(Jtw k:ℝ)*Icoeff (chargeC g) (Jtw k+1)/Icoeff (chargeC g) (Jtw k)

def EAone(g:ℝ)(k:ℕ)(e:ℂ):ℂ:=(g:ℂ)^(k+1)*e
def EAtwo(g:ℝ)(k:ℕ)(e:ℂ):ℂ:=(g:ℂ)^(k+2)*(-e*Icoeff (chargeC g) (2*k+3))
def EAthree(g:ℝ)(k:ℕ)(e:ℂ):ℂ:= -e/(g:ℂ)^(k+1)
def EAfour(g:ℝ)(k:ℕ)(e:ℂ):ℂ:=(-e*Icoeff (chargeC g) (2*k+1))/(g:ℂ)^k

theorem actual_even_A(g:ℝ)(k:ℕ)(G:0<g)(e:ℂ):
    Tendsto (fun x:ℝ=>(uniformU g (x:ℂ))^(k+1)*Pone (k+1) e (x:ℂ)) atTop (𝓝 (EAone g k e)) ∧
    Tendsto (fun x:ℝ=>(uniformU g (x:ℂ))^(k+2)*Ptwo (chargeC g) (k+1) e (x:ℂ)) atTop (𝓝 (EAtwo g k e)) ∧
    Tendsto (fun x:ℝ=>Pthree (k+1) e (x:ℂ)/(uniformU g (x:ℂ))^(k+1)) atTop (𝓝 (EAthree g k e)) ∧
    Tendsto (fun x:ℝ=>Pfour (chargeC g) (k+1) e (x:ℂ)/(uniformU g (x:ℂ))^k) atTop (𝓝 (EAfour g k e)):=
  ⟨even_Aone g k e,even_Atwo g k e G,even_Athree g k e G,even_Afour g k e G⟩

theorem Jtw_pos(k:ℕ):0<Jtw k:=by unfold Jtw;omega

theorem epsilonEven_sq(g:ℝ)(k:ℕ)(G:0<g):
    epsilonEven g k^2=2*(Real.pi:ℂ)*I/((Jtw k:ℂ)*Icoeff (chargeC g) (Jtw k)):=by
  have P:=first_term_pos (Jtw k) (by positivity [chargeC_pos g G]:0<2*chargeC g)
  have N:0<(Jtw k:ℝ):=by exact_mod_cast Jtw_pos k
  unfold epsilonEven Icoeff
  rw [mul_pow,←Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rw [show (1+I)^2=2*I by rw [add_sq,I_sq];ring]
  ring

theorem EAproducts(g:ℝ)(k:ℕ)(e:ℂ)(G:0<g):
    EAone g k e*EAfour g k e= -e^2*(g:ℂ)*Icoeff (chargeC g) (2*k+1) ∧
    EAtwo g k e*EAthree g k e=e^2*(g:ℂ)*Icoeff (chargeC g) (2*k+3):=by
  have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  constructor
  · unfold EAone EAfour
    rw [pow_succ]
    field_simp [pow_ne_zero _ N]
  · unfold EAtwo EAthree
    rw [pow_succ (g:ℂ) (k+1)]
    field_simp [pow_ne_zero _ N]

theorem Icoeff_gap(g:ℝ)(k:ℕ)(G:0<g):
    Icoeff (chargeC g) (2*k+1)-Icoeff (chargeC g) (2*k+3)=
      (Jtw k:ℂ)/(chargeC g:ℂ)*Icoeff (chargeC g) (Jtw k):=by
  have H:=Icoeff_rec (chargeC g) (2*k+1) (chargeC_pos g G)
  rw [show 2*k+1+2=2*k+3 by omega,show 2*k+1+1=Jtw k by unfold Jtw;omega] at H
  rw [H]
  unfold Jtw
  push_cast
  ring

theorem normalized_even(g:ℝ)(k:ℕ)(G:0<g):
    I*(EAone g k (epsilonEven g k)*EAfour g k (epsilonEven g k)+
       EAtwo g k (epsilonEven g k)*EAthree g k (epsilonEven g k))=1 ∧
    -2*I*EAtwo g k (epsilonEven g k)*EAthree g k (epsilonEven g k)=slopeEven g k:=by
  have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  have C:=chargeC_pos g G
  have C0:(chargeC g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr C.ne'
  have B:Icoeff (chargeC g) (Jtw k)≠0:=Icoeff_ne_zero _ _ C
  have J0:(Jtw k:ℂ)≠0:=by exact_mod_cast (Jtw_pos k).ne'
  have ⟨A,D⟩:=EAproducts g k (epsilonEven g k) G
  constructor
  · rw [A,D]
    rw [show I*(-epsilonEven g k^2*(g:ℂ)*Icoeff (chargeC g) (2*k+1)+
      epsilonEven g k^2*(g:ℂ)*Icoeff (chargeC g) (2*k+3))=
        -I*epsilonEven g k^2*(g:ℂ)*(Icoeff (chargeC g) (2*k+1)-
        Icoeff (chargeC g) (2*k+3)) by ring,Icoeff_gap g k G,epsilonEven_sq g k G]
    have E:(chargeC g:ℂ)=2*(Real.pi:ℂ)*(g:ℂ):=by unfold chargeC;push_cast;ring
    rw [E]
    field_simp [N,B,J0,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [I_sq]
    ring
  · rw [show -2*I*EAtwo g k (epsilonEven g k)*EAthree g k (epsilonEven g k)=
      -2*I*(EAtwo g k (epsilonEven g k)*EAthree g k (epsilonEven g k)) by ring,D,epsilonEven_sq g k G]
    unfold slopeEven
    rw [show Jtw k+1=2*k+3 by unfold Jtw;omega]
    push_cast
    have E:(chargeC g:ℂ)=2*(Real.pi:ℂ)*(g:ℂ):=by unfold chargeC;push_cast;ring
    rw [E]
    field_simp [B,J0]
    rw [I_sq]
    ring

theorem even_slope_dictionary(g:ℝ)(k:ℕ):
    slopeEven g k=
      ((4*Real.pi*g)*bessel (Jtw k+1) (4*Real.pi*g)/((Jtw k:ℝ)*bessel (Jtw k) (4*Real.pi*g)):ℝ):=by
  unfold slopeEven chargeC Icoeff
  rw [show 2*(2*Real.pi*g)=4*Real.pi*g by ring]
  push_cast
  ring

#print axioms actual_even_A
#print axioms normalized_even
#print axioms even_slope_dictionary
end AdS5CFT4.Perturbative.QSC.SmallSpin
