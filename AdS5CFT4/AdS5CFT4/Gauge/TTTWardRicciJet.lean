import AdS5CFT4.Gauge.TTTWardBlock
import AdS5CFT4.Gauge.IIBLinearConnection
/-! Actual intrinsic Ricci second-order amplitude coefficient,
using the original coordinate-derived metric-jet Ricci from
IIBLinearConnection in this dimension. Required for the genuine
curvature-square boundary counterterm; not a guessed contact
polynomial. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.GravitonCubic Matrix
open AdS5CFT4.Gauge.IIBLinear (ricciJet gammaPart gammaVariation invVariation low gamma)
open scoped BigOperators

abbrev DD:=I→I→M
def gammaPartN(H:M)(D:I→M)(E:DD)(t:ℝ)(a k i j:I):ℝ:=
    ∑l:I,(-t*(GravitonCubic.inv H t*D a*GravitonCubic.inv H t) k l*lowerGamma D l i j+
      GravitonCubic.inv H t k l*lowerGamma (E a) l i j)
def gammaPart0(E:DD)(a k i j:I):ℝ:=lowerGamma (E a) k i j
def gammaPart1(H:M)(D:I→M)(E:DD)(a k i j:I):ℝ:=
    ∑l:I,(-D a k l*lowerGamma D l i j-H k l*lowerGamma (E a) l i j)

def ricciN(H:M)(D:I→M)(E:DD)(t:ℝ)(i j:I):ℝ:=
    (∑k:I,(gammaPartN H D E t k k i j-gammaPartN H D E t j k i k))+
    t*(∑k:I,∑l:I,(gammaN H D t k k l*gammaN H D t l i j-
      gammaN H D t k j l*gammaN H D t l i k))
def ricci1(E:DD)(i j:I):ℝ:=
    ∑k:I,(gammaPart0 E k k i j-gammaPart0 E j k i k)
def ricci2(H:M)(D:I→M)(E:DD)(i j:I):ℝ:=
    (∑k:I,(gammaPart1 H D E k k i j-gammaPart1 H D E j k i k))+
    ∑k:I,∑l:I,(lowerGamma D k k l*lowerGamma D l i j-
      lowerGamma D k j l*lowerGamma D l i k)

theorem low_scale(D:I→M)(t:ℝ)(k i j:I):
    low (fun a=>t•D a) k i j=t*lowerGamma D k i j:=by
  unfold low lowerGamma
  simp only [Matrix.smul_apply,smul_eq_mul]
  ring
theorem gamma_scale(H:M)(D:I→M)(t:ℝ)(k i j:I):
    gamma (metric H t) (fun a=>t•D a) k i j=t*gammaN H D t k i j:=by
  unfold gamma gammaN GravitonCubic.inv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [low_scale]
  ring

theorem actual_gammaPart_scale(H:M)(D:I→M)(E:DD)(t:ℝ)(a k i j:I):
    gammaPart (metric H t) (fun a=>t•D a) (fun a b=>t•E a b) a k i j=
      t*gammaPartN H D E t a k i j:=by
  unfold gammaPart gammaVariation gammaPartN invVariation
  simp_rw [low_scale]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have H1:-(metric H t)⁻¹*(t•D a)*(metric H t)⁻¹= -t • (GravitonCubic.inv H t*D a*GravitonCubic.inv H t):=by
    simp only [Matrix.mul_smul,Matrix.smul_mul,neg_smul,Matrix.neg_mul,smul_neg,GravitonCubic.inv]
  rw [H1]
  simp only [Matrix.smul_apply,smul_eq_mul,GravitonCubic.inv]
  ring

set_option maxHeartbeats 600000 in
theorem actual_Ricci_factor(H:M)(D:I→M)(E:DD)(t:ℝ)(i j:I):
    ricciJet (metric H t) (fun a=>t•D a) (fun a b=>t•E a b) i j=t*ricciN H D E t i j:=by
  have A:(∑k:I,(gammaPart (metric H t) (fun a=>t•D a) (fun a b=>t•E a b) k k i j-
      gammaPart (metric H t) (fun a=>t•D a) (fun a b=>t•E a b) j k i k))=
      t*(∑k:I,(gammaPartN H D E t k k i j-gammaPartN H D E t j k i k)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [actual_gammaPart_scale,actual_gammaPart_scale]
    ring
  have B:(∑k:I,∑l:I,(gamma (metric H t) (fun a=>t•D a) k k l*
      gamma (metric H t) (fun a=>t•D a) l i j-gamma (metric H t) (fun a=>t•D a) k j l*
      gamma (metric H t) (fun a=>t•D a) l i k))=
      t*t*(∑k:I,∑l:I,(gammaN H D t k k l*gammaN H D t l i j-
      gammaN H D t k j l*gammaN H D t l i k)):=by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [gamma_scale,gamma_scale,gamma_scale,gamma_scale]
    ring
  unfold ricciJet ricciN
  rw [A,B]
  ring

theorem gammaPartN_zero(H:M)(D:I→M)(E:DD)(a k i j:I):
    gammaPartN H D E 0 a k i j=gammaPart0 E a k i j:=by
  simp [gammaPartN,gammaPart0,Matrix.one_apply]

theorem gammaPartN_jet(H:M)(D:I→M)(E:DD)(a k i j:I):
    HasDerivAt (fun t=>gammaPartN H D E t a k i j) (gammaPart1 H D E a k i j) 0:=by
  unfold gammaPartN gammaPart1
  apply HasDerivAt.fun_sum
  intro l _
  have C:DifferentiableAt ℝ (fun t:ℝ=>(GravitonCubic.inv H t*D a*GravitonCubic.inv H t) k l) 0:=by
    have cc (i j:I):DifferentiableAt ℝ (fun t:ℝ=>GravitonCubic.inv H t i j) 0:=(actual_inverse_jet H i j).differentiableAt
    simp only [Matrix.mul_apply,Fin.sum_univ_four]
    fun_prop
  have N:=((hasDerivAt_id' (0:ℝ)).neg.fun_mul C.hasDerivAt).mul_const (lowerGamma D l i j)
  have M0:HasDerivAt (fun t=> -t*(GravitonCubic.inv H t*D a*GravitonCubic.inv H t) k l*lowerGamma D l i j)
      (-D a k l*lowerGamma D l i j) 0:=by simpa [inv_zero] using N
  apply (M0.fun_add ((actual_inverse_jet H k l).mul_const (lowerGamma (E a) l i j))).congr_deriv
  ring

theorem actual_ricciN_zero(H:M)(D:I→M)(E:DD)(i j:I):
    ricciN H D E 0 i j=ricci1 E i j:=by
  simp [ricciN,ricci1,gammaPartN_zero]

theorem actual_ricciN_jet(H:M)(D:I→M)(E:DD)(i j:I):
    HasDerivAt (fun t=>ricciN H D E t i j) (ricci2 H D E i j) 0:=by
  unfold ricciN ricci2
  have J:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>
    (gammaPartN_jet H D E k k i j).fun_sub (gammaPartN_jet H D E j k i k))
  have C:DifferentiableAt ℝ (fun t=>∑k:I,∑l:I,(gammaN H D t k k l*gammaN H D t l i j-
    gammaN H D t k j l*gammaN H D t l i k)) 0:=by
    have c (a b j:I):DifferentiableAt ℝ (fun t=>gammaN H D t a b j) 0:=(gamma_jet H D a b j).differentiableAt
    simp only [Fin.sum_univ_four]
    fun_prop
  have T:HasDerivAt (fun t=>t*(∑k:I,∑l:I,(gammaN H D t k k l*gammaN H D t l i j-
      gammaN H D t k j l*gammaN H D t l i k)))
      (∑k:I,∑l:I,(lowerGamma D k k l*lowerGamma D l i j-
      lowerGamma D k j l*lowerGamma D l i k)) 0:=by
    simpa using (hasDerivAt_id' (0:ℝ)).fun_mul C.hasDerivAt
  exact J.fun_add T
#print axioms actual_Ricci_factor
#print axioms actual_ricciN_jet
end AdS5CFT4.Gauge.TTTWard
