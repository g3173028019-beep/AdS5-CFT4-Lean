import AdS5CFT4.Perturbative.NearBMNQuarticCoefficient
import AdS5CFT4.Perturbative.GiantMagnonFluctJet
/-! # Actual light-cone gauge quartic bosonic action (near BMN)
Physical input Klose–McLoughlin–Roiban–Zarembo hep-th/0611169 Eq.(4.16),
overall coupling stripped, metric (+−) on the worldsheet. All external
momenta incoming, derivative source weights −iε and +ip follow from
actual plane waves. Preserve both SO(4) flavor blocks and the universal
gauge-dependent quartic term for general gauge parameter a.
-/ 
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN
open Finset MvPolynomial Complex
open AdS5CFT4.Perturbative.GiantMagnon.Fluct (plane plane_jet)

abbrev Mom := Fin 4→ℂ
def ones : Mom := fun _=>1
def tWeight (e : Mom) : Mom := fun i=> -I*e i
def xWeight (p : Mom) : Mom := fun i=> I*p i

theorem time_source_weight (e : Mom) (i : Fin 4) :
    HasDerivAt (plane (-e i)) (tWeight e i) 0 := by
  have D:=plane_jet (-e i) 0
  convert D using 1
  simp [tWeight,plane] <;>ring

theorem space_source_weight (p : Mom) (i : Fin 4) :
    HasDerivAt (plane (p i)) (xWeight p i) 0 := by
  have D:=plane_jet (p i) 0
  convert D using 1
  simp [xWeight,plane]

theorem bi_add (f g : BForm) : bi (fun i j=>f i j+g i j)=bi f+bi g := by
  unfold bi
  simp [map_add,Finset.sum_add_distrib]
theorem bi_scale (c : ℂ) (f : BForm) : bi (fun i j=>c*f i j)=C c*bi f := by
  unfold bi
  rw [Finset.mul_sum]
  simp only [C_mul_monomial]

def quadratic (f : BForm) := bi f
def E2 (f : BForm) (e : Mom) := bi (weighted f e e)
def P2 (f : BForm) (p : Mom) := bi (weighted f p p)
def EP (f : BForm) (e p : Mom) := bi (weighted f e p)

def T2 (f : BForm) (e : Mom) := bi (weighted f (tWeight e) (tWeight e))
def X2 (f : BForm) (p : Mom) := bi (weighted f (xWeight p) (xWeight p))
def TX (f : BForm) (e p : Mom) := bi (weighted f (tWeight e) (xWeight p))

theorem actual_T2 (f : BForm) (e : Mom) : T2 f e=C (-1)*E2 f e := by
  unfold T2 E2;rw [←bi_scale]
  congr 1
  funext i j
  unfold weighted tWeight
  linear_combination e i*e j*f i j*Complex.I_sq

theorem actual_X2 (f : BForm) (p : Mom) : X2 f p=C (-1)*P2 f p := by
  unfold X2 P2;rw [←bi_scale]
  congr 1
  funext i j
  unfold weighted xWeight
  linear_combination p i*p j*f i j*Complex.I_sq

theorem actual_TX (f : BForm) (e p : Mom) : TX f e p=EP f e p := by
  unfold TX EP
  congr 1
  funext i j
  unfold weighted tWeight xWeight
  linear_combination -e i*p j*f i j*Complex.I_sq

def total (Y Z : BForm) : BForm := fun i j=>Y i j+Z i j
def gaugePart (a : ℂ) (f : BForm) (e p : Mom) : Poly :=
  C (-(1-2*a)/8)*(bi f)^2+
  C ((1-2*a)/4)*((E2 f e)^2+(P2 f p)^2-C 2*(EP f e p)^2)-
  C ((1-2*a)/8)*(E2 f e-P2 f p)^2

/-- Literal Eq.(4.16) with both flavor blocks and derivative contractions. -/
def sourceAction (a : ℂ) (Y Z : BForm) (e p : Mom) : Poly :=
  C (1/4)*(bi Z)*(T2 Z e-X2 Z p)-C (1/4)*(bi Y)*(T2 Y e-X2 Y p)+
    C (1/4)*(bi Y-bi Z)*(T2 (total Y Z) e+X2 (total Y Z) p)-
    C ((1-2*a)/8)*(bi (total Y Z))^2+
    C ((1-2*a)/4)*((T2 (total Y Z) e)^2+(X2 (total Y Z) p)^2-
      C 2*(TX (total Y Z) e p)^2)-
    C ((1-2*a)/8)*(T2 (total Y Z) e-X2 (total Y Z) p)^2

def independentPart (Y Z : BForm) (e p : Mom) : Poly :=
  C (-1/2)*(bi Y)*(P2 Y p)+C (1/2)*(bi Z)*(P2 Z p)-
  C (1/4)*(bi Y)*(E2 Z e+P2 Z p)+C (1/4)*(bi Z)*(E2 Y e+P2 Y p)

theorem E2_total (Y Z : BForm) (e : Mom) : E2 (total Y Z) e=E2 Y e+E2 Z e := by
  unfold E2;rw [←bi_add];congr 1;funext i j;unfold weighted total;ring
theorem P2_total (Y Z : BForm) (p : Mom) : P2 (total Y Z) p=P2 Y p+P2 Z p := by
  unfold P2;rw [←bi_add];congr 1;funext i j;unfold weighted total;ring

theorem actual_action_split (a : ℂ) (Y Z : BForm) (e p : Mom) :
    sourceAction a Y Z e p=independentPart Y Z e p+gaugePart a (total Y Z) e p := by
  unfold sourceAction gaugePart independentPart
  simp_rw [actual_T2,actual_X2,actual_TX,E2_total,P2_total]
  have C2:(C (2:ℂ):Poly)=2:=map_natCast C 2
  have H:(C (1/2:ℂ):Poly)=2*C (1/4:ℂ) := by
    rw [←C2,←map_mul]
    congr 1;norm_num
  have N:(C (-1/2:ℂ):Poly)= -(2*C (1/4:ℂ)) := by
    rw [show (-1/2:ℂ)= -(1/2:ℂ) by ring,map_neg,H]
  have G:(C (-(1-2*a)/8):Poly)= -C ((1-2*a)/8) := by
    rw [show -(1-2*a)/8= -((1-2*a)/8) by ring,map_neg]
  rw [N,H,G]
  simp only [map_neg,C_1,neg_one_mul]
  ring

end AdS5CFT4.Perturbative.NearBMN
#print axioms AdS5CFT4.Perturbative.NearBMN.time_source_weight
#print axioms AdS5CFT4.Perturbative.NearBMN.actual_action_split
