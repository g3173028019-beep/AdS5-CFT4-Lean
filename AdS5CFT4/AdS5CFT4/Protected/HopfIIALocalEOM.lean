import AdS5CFT4.Protected.HopfIIAContractions
import AdS5CFT4.Protected.HopfCPRicci
import AdS5CFT4.Moduli.D3ThroatFrames

/-! Selected local IIA string-frame Einstein and dilaton
component equations after Hopf T-duality. Physical equations
input (F₀=F₂=0, constant Φ, only magnetic F₄ in non-democratic
formulation): Ric−(H⋅H)/4=(e^{2Φ}/2)[(F₄⋅F₄)/3!−g F₄²/(2·4!)],
R−H²/12=0. The H and dressed F₄ amplitudes are independently
read from actual dual NS variation/flux and RR Page rule.
Product Ricci uses the old actual AdS5 Einstein block and the
checked CP² Kähler Ricci formula; local flat circle has Ric=0.
No nonspin global type-IIA supersymmetry, full RR/NS form
cohomology, quantum winding modes or global EOM construction. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Real Finset
open scoped BigOperators
abbrev Ten:=F⊕F

def sig(i:Ten):ℝ:=match i with
  | .inl p=>if p=0 then -1 else 1
  | .inr _=>1
def tenEta(i j:Ten):ℝ:=if i=j then sig i else 0
def tenH(a:ℝ)(i j k:Ten):ℝ:=match i,j,k with
  | .inr p,.inr q,.inr r=>Hcomp a p q r
  | _,_,_=>0
def tenF(b:ℝ)(i j k l:Ten):ℝ:=match i,j,k,l with
  | .inr p,.inr q,.inr r,.inr s=>Fcomp b p q r s
  | _,_,_,_=>0
def tenHcontract(a:ℝ)(i j:Ten):ℝ:=∑m:Ten,∑n:Ten,sig m*sig n*tenH a i m n*tenH a j m n
def tenFcontract(b:ℝ)(i j:Ten):ℝ:=∑m:Ten,∑n:Ten,∑p:Ten,sig m*sig n*sig p*tenF b i m n p*tenF b j m n p

theorem measured_ten_H(a:ℝ)(i j:Ten):tenHcontract a i j=match i,j with
  | .inr p,.inr q=>Hcontract a p q
  | _,_=>0:=by
  cases i <;>cases j <;>simp [tenHcontract,tenH,sig,Fintype.sum_sum_type,Hcontract]
theorem measured_ten_F(b:ℝ)(i j:Ten):tenFcontract b i j=match i,j with
  | .inr p,.inr q=>Fcontract b p q
  | _,_=>0:=by
  cases i <;>cases j <;>simp [tenFcontract,tenF,sig,Fintype.sum_sum_type,Fcontract]

def Hsquare(a:ℝ):ℝ:=∑i:Ten,sig i*tenHcontract a i i
def Fsquare(b:ℝ):ℝ:=∑i:Ten,sig i*tenFcontract b i i
lemma actual_Hsquare(a:ℝ):Hsquare a=12*a^2:=by
  unfold Hsquare;simp [Fintype.sum_sum_type,measured_ten_H,sig,Hcomponents,Fin.sum_univ_succ];ring
lemma actual_Fsquare(b:ℝ):Fsquare b=24*b^2:=by
  unfold Fsquare;simp [Fintype.sum_sum_type,measured_ten_F,sig,Fcomponents,Fin.sum_univ_succ];ring

def selectedRicci(L:ℝ)(i j:Ten):ℝ:=if i=j then match i with
  | .inl _=> -4/L^2*sig i
  | .inr p=>if p=4 then 0 else 6/L^2
  else 0
def scalarCurvature(L:ℝ):ℝ:=∑i:Ten,sig i*selectedRicci L i i
lemma actual_scalar_curvature(L:ℝ):scalarCurvature L=4/L^2:=by
  unfold scalarCurvature;simp [Fintype.sum_sum_type,selectedRicci,sig,Fin.sum_univ_succ];ring

def RRstress(b:ℝ)(i j:Ten):ℝ:=1/2*(tenFcontract b i j/6-tenEta i j*Fsquare b/48)
theorem all_IIA_Einstein_components(L:ℝ)(hL:0<L)(i j:Ten):
    selectedRicci L i j-tenHcontract (2/L) i j/4=RRstress (4/L) i j:=by
  unfold RRstress
  rw [measured_ten_H,measured_ten_F,actual_Fsquare]
  cases i with
  | inl p=>
    cases j with
    | inl q=>
      by_cases h:p=q <;>simp [selectedRicci,tenEta,h,sig] <;>split_ifs <;>field_simp [hL.ne'] <;> ring
    | inr q=>simp [selectedRicci,tenEta,sig]
  | inr p=>
    cases j with
    | inl q=>simp [selectedRicci,tenEta,sig]
    | inr q=>
      simp only [Hcomponents,Fcomponents]
      by_cases h:p=q
      · subst q;by_cases P:p=4 <;>simp [selectedRicci,tenEta,sig,P] <;>field_simp [hL.ne'] <;>ring
      · simp [selectedRicci,tenEta,sig,h]

theorem actual_constant_dilaton(L:ℝ)(hL:0<L):scalarCurvature L-Hsquare (2/L)/12=0:=by
  rw [actual_scalar_curvature,actual_Hsquare];field_simp [hL.ne'] <;> ring


open AdS5CFT4.Moduli AdS5CFT4.Moduli.IIB AdS5CFT4.Perturbative.Penrose in
theorem actual_AdS_block(L z:ℝ)(hL:0<L)(hz:0<z)(x:Four)(s:FiveSphere)(i j:Fin 5):
    selectedRicci L (.inl i) (.inl j)=quadricRicci adsSign (-1) (ambientCoords (poinc z x))
      (ambientCoords (AF L z x i)) (ambientCoords (AF L z x j)):=by
  rw [(block_ricci hL hz x s i j).1]
  by_cases h:i=j <;> simp [selectedRicci,flat5,sig,h] <;>split_ifs <;>ring

theorem actual_adapted_CP2_block(L:ℝ)(hL:0<L)(u v z:U)(i j:Fin 4)
    (hFrame:L^2*fs u v z=(if i=j then 1 else 0)):
    KahlerRicciFormula u v z=selectedRicci L (.inr i.castSucc) (.inr j.castSucc):=by
  rw [Einstein_CP2_from_Kahler]
  by_cases h:i=j
  · subst j
    simp at hFrame
    simp [selectedRicci,show i.castSucc≠(4:Fin 5) by exact Fin.castSucc_ne_last i]
    field_simp [hL.ne'];nlinarith only [hFrame]
  · have N:i.castSucc≠j.castSucc:=by simpa using h
    simp [selectedRicci,N,h] at hFrame ⊢
    have Z:fs u v z=0:=hFrame.resolve_left hL.ne'
    simp [Z]

/-- The physical normalized form amplitudes obtained from the
actual selected Hopf chart and magnetic RR source identify the
frame EOM check; no inferred stress coefficients. -/
theorem selected_HopfIIA_solution(gs L α:ℝ)(hg:0<gs)(hL:0<L)(hα:0<α):
    (∀u v z:U,KahlerRicciFormula u v z=6*fs u v z) ∧
    (∀i j:Ten,selectedRicci L i j-tenHcontract (2/L) i j/4=
      RRstress (dualCoupling gs L α*(4*L^4/(gs*sqrt α)/L^4)) i j) ∧
    scalarCurvature L-Hsquare (2/L)/12=0:=by
  rw [actual_dressed_Four gs L α hg hL hα]
  exact ⟨Einstein_CP2_from_Kahler,all_IIA_Einstein_components L hL,actual_constant_dilaton L hL⟩
#print axioms measured_ten_H
#print axioms measured_ten_F
#print axioms all_IIA_Einstein_components
#print axioms selected_HopfIIA_solution
end AdS5CFT4.Protected.HopfT
