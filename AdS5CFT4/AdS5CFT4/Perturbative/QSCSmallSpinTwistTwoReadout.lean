import AdS5CFT4.Perturbative.QSCSmallSpinTwistTwoAsymptotic
import AdS5CFT4.Perturbative.QSCSmallSpinChargeJets
/-! Normalized twist-two small-spin trajectory at finite
arbitrary positive g. Measured A-products and the literal
finite-g QSC asymptotic charge jets give the slope function,
with the independently checked Bessel recurrence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex
open AdS5CFT4.Perturbative.Basso (bessel first_term_pos)
open AdS5CFT4.Localization.ChiralBesselRecurrence (mode_rec)
open AdS5CFT4.Localization.ChiralEdgeLimit (edgeI)

theorem Icoeff_ne_zero(c:ℝ)(j:ℕ)(C:0<c):Icoeff c j≠0:=
  Complex.ofReal_ne_zero.mpr (first_term_pos j (by positivity : 0<2*c)).ne'

theorem Icoeff_rec(c:ℝ)(k:ℕ)(C:0<c):
    Icoeff c (k+2)=Icoeff c k-((k+1:ℝ):ℂ)/(c:ℂ)*Icoeff c (k+1):=by
  have A:=mode_rec k (show 0<c^2 by positivity)
  unfold Icoeff bessel
  rw [show (2*c)^2/4=c^2 by ring]
  rw [Real.sqrt_sq C.le] at A
  exact_mod_cast A

def chargeC(g:ℝ):ℝ:=2*Real.pi*g
def normEps(g:ℝ):ℂ:=(Real.sqrt (Real.pi/(2*bessel 2 (2*chargeC g))):ℂ)*(1+I)
def physicalSlope(g:ℝ):ℂ:=(chargeC g:ℂ)*Icoeff (chargeC g) 3/Icoeff (chargeC g) 2

def Aone(g:ℝ)(ε:ℂ):ℂ:=ε*g
def Atwo(g:ℝ)(ε:ℂ):ℂ:= -ε*(g:ℂ)^2*Icoeff (chargeC g) 3
def Athree(g:ℝ)(ε:ℂ):ℂ:= -ε/g
def Afour(g:ℝ)(ε:ℂ):ℂ:= -ε*Icoeff (chargeC g) 1

theorem chargeC_pos(g:ℝ)(G:0<g):0<chargeC g:=by unfold chargeC;positivity

theorem normEps_sq(g:ℝ)(G:0<g):
    normEps g^2=(Real.pi:ℂ)*I/Icoeff (chargeC g) 2:=by
  have P:=first_term_pos 2 (by positivity [chargeC_pos g G]:0<2*chargeC g)
  unfold normEps Icoeff
  rw [mul_pow,←Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rw [show (1+I)^2=2*I by rw [add_sq,I_sq];ring]
  ring

theorem actual_A_readout(g:ℝ)(G:0<g)(ε:ℂ):
    Filter.Tendsto (fun x:ℝ=>uniformU g (x:ℂ)*Pone 1 ε (x:ℂ)) Filter.atTop (nhds (Aone g ε)) ∧
    Filter.Tendsto (fun x:ℝ=>(uniformU g (x:ℂ))^2*Ptwo (chargeC g) 1 ε (x:ℂ)) Filter.atTop (nhds (Atwo g ε)) ∧
    Filter.Tendsto (fun x:ℝ=>Pthree 1 ε (x:ℂ)/uniformU g (x:ℂ)) Filter.atTop (nhds (Athree g ε)) ∧
    Filter.Tendsto (fun x:ℝ=>Pfour (chargeC g) 1 ε (x:ℂ)) Filter.atTop (nhds (Afour g ε)):=
  ⟨twistTwo_Pone_asym g ε,twistTwo_Ptwo_asym g ε G,twistTwo_Pthree_asym g ε G,twistTwo_Pfour_asym g ε G⟩

theorem normalized_spin_readout(g:ℝ)(G:0<g):
    I*(Aone g (normEps g)*Afour g (normEps g)+Atwo g (normEps g)*Athree g (normEps g))=1 ∧
    -2*I*Atwo g (normEps g)*Athree g (normEps g)=physicalSlope g:=by
  have C:=chargeC_pos g G
  have N:Icoeff (chargeC g) 2≠0:=Icoeff_ne_zero _ _ C
  have D:(chargeC g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr C.ne'
  have E:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  have R:=Icoeff_rec (chargeC g) 1 C
  norm_num at R
  constructor
  · unfold Aone Atwo Athree Afour
    have A:I*(normEps g*(g:ℂ)*(-normEps g*Icoeff (chargeC g) 1)+
      (-normEps g*(g:ℂ)^2*Icoeff (chargeC g) 3)*(-normEps g/(g:ℂ)))=
      I*normEps g^2*(g:ℂ)*(Icoeff (chargeC g) 3-Icoeff (chargeC g) 1):=by
      field_simp [E];ring
    rw [A,normEps_sq g G,show Icoeff (chargeC g) 3-Icoeff (chargeC g) 1= -2/(chargeC g:ℂ)*Icoeff (chargeC g) 2 by rw [R];ring]
    unfold chargeC
    push_cast
    field_simp [N,E,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [I_sq]
    ring_nf
    rw [show Real.pi*g*2=chargeC g by unfold chargeC;ring]
    exact mul_inv_cancel₀ N
  · unfold Atwo Athree physicalSlope
    have A:-2*I*(-normEps g*(g:ℂ)^2*Icoeff (chargeC g) 3)*(-normEps g/(g:ℂ))=
      -2*I*(normEps g)^2*(g:ℂ)*Icoeff (chargeC g) 3:=by field_simp [E] <;> ring
    rw [A,normEps_sq g G]
    unfold chargeC
    push_cast
    field_simp [N]
    rw [I_sq];ring

theorem slope_dictionary(g:ℝ):
    physicalSlope g = ((4*Real.pi*g)*bessel 3 (4*Real.pi*g)/(2*bessel 2 (4*Real.pi*g)):ℝ):=by
  unfold physicalSlope chargeC Icoeff
  rw [show 2*(2*Real.pi*g)=4*Real.pi*g by ring]
  push_cast
  ring

#print axioms actual_A_readout
#print axioms normalized_spin_readout
#print axioms slope_dictionary
end AdS5CFT4.Perturbative.QSC.SmallSpin
