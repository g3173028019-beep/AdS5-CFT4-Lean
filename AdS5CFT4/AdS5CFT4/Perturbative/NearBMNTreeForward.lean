import AdS5CFT4.Perturbative.NearBMNQuarticChannels
import Mathlib.Data.Fin.VecNotation
/-! # Actual on-shell forward four-boson worldsheet vertex.
All incoming momenta (e,p),(f,q),(−e,−p),(−f,−q), with unit masses.
The gauge-dependent term survives only the identity pairing and is
proportional to the square of the two-body flux. Both pure sphere
and pure AdS vertices include the actual exchange and trace channel.
-/ 
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN
open MvPolynomial

def legs (a b : ℂ) : Mom := ![a,b,-a,-b]
def flux (e f p q : ℂ) : ℂ := f*p-e*q
def pairDot (e f p q : ℂ) : ℂ := e*f-p*q

theorem flux_identity (e f p q : ℂ) (E : e^2=p^2+1) (F : f^2=q^2+1) :
    (pairDot e f p q)^2-(flux e f p q)^2=1 := by
  -- parenthesized definitions below avoid interpreting the last q as q²
  change (e*f-p*q)^2-(f*p-e*q)^2=1
  linear_combination (f^2-q^2)*E+F

def lorentz (e f p q : ℂ) : BForm := metric (legs e f) (legs p q)
theorem lorentz_eq (e f p q : ℂ) (i j : Fin 4) : lorentz e f p q i j=metric (legs e f) (legs p q) i j:=rfl

theorem lorentz_rows (e f p q : ℂ) (E : e^2=p^2+1) (F : f^2=q^2+1) :
    lorentz e f p q 0 1=pairDot e f p q ∧
    lorentz e f p q 2 3=pairDot e f p q ∧
    lorentz e f p q 0 2= -1 ∧ lorentz e f p q 1 3= -1 ∧
    lorentz e f p q 0 3= -pairDot e f p q ∧ lorentz e f p q 1 2= -pairDot e f p q := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals simp [lorentz,metric,legs,pairDot,E,F]
  all_goals ring_nf <;> (try rw [E]) <;> (try rw [F]) <;>ring

theorem gauge_forward (a e f p q : ℂ) (G : BForm) (H : ∀i j,G i j=G j i)
    (E : e^2=p^2+1) (F : f^2=q^2+1) :
    readout (gaugePart a G (legs e f) (legs p q))=
    2*(1-2*a)*(flux e f p q)^2*G 0 2*G 1 3 := by
  rw [gauge_channels]
  simp only [gauge_channel_value _ _ _ _ H]
  simp only [←lorentz_eq]
  have R:=lorentz_rows e f p q E F
  rcases R with ⟨r01,r23,r02,r13,r03,r12⟩
  have S (i j : Fin 4) : lorentz e f p q i j=lorentz e f p q j i := by
    unfold lorentz metric;ring
  simp only [S 1 0,S 2 0,S 3 0,S 2 1,S 3 1,S 3 2,
    r01,r23,r02,r13,r03,r12]
  linear_combination 2*(1-2*a)*G 0 2*G 1 3*flux_identity e f p q E F

theorem sphere_forward (a e f p q : ℂ) (Y : BForm) (H : ∀i j,Y i j=Y j i)
    (E : e^2=p^2+1) (F : f^2=q^2+1) :
    readout (sourceAction a Y 0 (legs e f) (legs p q))=
    (2*(p^2+q^2)+2*(1-2*a)*(flux e f p q)^2)*Y 0 2*Y 1 3+
      4*p*q*Y 0 3*Y 1 2-4*p*q*Y 0 1*Y 2 3 := by
  rw [actual_action_split,readout_add,independent_channels]
  have T : total Y 0=Y := by funext i j;simp [total]
  rw [T,gauge_forward a e f p q Y H E F]
  unfold independentCh PP EE channel weighted
  simp [legs]
  simp only [H 1 0,H 2 0,H 3 0,H 2 1,H 3 1,H 3 2]
  ring

theorem AdS_forward (a e f p q : ℂ) (Z : BForm) (H : ∀i j,Z i j=Z j i)
    (E : e^2=p^2+1) (F : f^2=q^2+1) :
    readout (sourceAction a 0 Z (legs e f) (legs p q))=
    (-2*(p^2+q^2)+2*(1-2*a)*(flux e f p q)^2)*Z 0 2*Z 1 3-
      4*p*q*Z 0 3*Z 1 2+4*p*q*Z 0 1*Z 2 3 := by
  rw [actual_action_split,readout_add,independent_channels]
  have T : total 0 Z=Z := by funext i j;simp [total]
  rw [T,gauge_forward a e f p q Z H E F]
  unfold independentCh PP EE channel weighted
  simp [legs]
  simp only [H 1 0,H 2 0,H 3 0,H 2 1,H 3 1,H 3 2]
  ring

end AdS5CFT4.Perturbative.NearBMN
#print axioms AdS5CFT4.Perturbative.NearBMN.gauge_forward
#print axioms AdS5CFT4.Perturbative.NearBMN.sphere_forward
