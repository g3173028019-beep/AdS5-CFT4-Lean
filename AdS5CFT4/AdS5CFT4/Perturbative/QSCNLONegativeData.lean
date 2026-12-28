import AdS5CFT4.Perturbative.QSCNLOLaurentDataProjectors

/-! Literal exterior-decaying Laurent data and true support
under the verified convolution algebra. Used to bind actual
Γ′ source pieces, not merely assume arbitrary analytic tails. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex
open AdS5CFT4.Perturbative.QSC.Curvature (mode mode_pow circle)
open AdS5CFT4.Perturbative.QSC.ShortCut (sourceSeries)
set_option backward.isDefEq.respectTransparency false

def Data.nonPos(c:Data):Prop:=∀k:ℤ,0<k→c.coeff k=0
def Data.strictNeg(c:Data):Prop:=∀k:ℤ,0≤k→c.coeff k=0

theorem Data.nonPos_of_strictNeg{c:Data}(C:c.strictNeg):c.nonPos:=fun k K=>C k K.le

theorem Data.nonPos_add{c d:Data}(C:c.nonPos)(D:d.nonPos):(c.add d).nonPos:=by
  intro k K
  change c.coeff k+d.coeff k=0
  rw [C k K,D k K,add_zero]

theorem Data.nonPos_scale(a:ℂ){c:Data}(C:c.nonPos):(c.scale a).nonPos:=by
  intro k K;change a*c.coeff k=0;rw [C k K,mul_zero]

theorem Data.nonPos_mul{c d:Data}(C:c.nonPos)(D:d.nonPos):(c.mul d).nonPos:=by
  intro k K
  change conv c.coeff d.coeff k=0
  unfold conv
  have Z:(fun j=>c.coeff j*d.coeff (k-j))=fun _=>0:=by
    funext j
    by_cases J:0<j
    · rw [C j J,zero_mul]
    · rw [D (k-j) (by omega),mul_zero]
  rw [Z,tsum_zero]

theorem Data.strictNeg_add{c d:Data}(C:c.strictNeg)(D:d.strictNeg):(c.add d).strictNeg:=by
  intro k K;change c.coeff k+d.coeff k=0;rw [C k K,D k K,add_zero]

theorem Data.strictNeg_scale(a:ℂ){c:Data}(C:c.strictNeg):(c.scale a).strictNeg:=by
  intro k K;change a*c.coeff k=0;rw [C k K,mul_zero]

theorem Data.strictNeg_mul{c d:Data}(C:c.strictNeg)(D:d.nonPos):(c.mul d).strictNeg:=by
  intro k K
  change conv c.coeff d.coeff k=0
  unfold conv
  have Z:(fun j=>c.coeff j*d.coeff (k-j))=fun _=>0:=by
    funext j
    by_cases J:0≤j
    · rw [C j J,zero_mul]
    · rw [D (k-j) (by omega),mul_zero]
  rw [Z,tsum_zero]

def Data.monomial(a:ℂ)(k:ℤ):Data:=⟨fun j=>if j=k then a else 0,by
  have E:(fun j:ℤ=>‖if j=k then a else 0‖)=fun j=>if j=k then ‖a‖ else 0:=by
    funext j;by_cases H:j=k <;>simp [H]
  rw [E]
  exact (hasSum_ite_eq _ _).summable⟩

theorem Data.read_monomial(a:ℂ)(k:ℤ)(θ:ℝ):(Data.monomial a k).read θ=a*mode k θ:=by
  unfold Data.read Data.monomial measured
  dsimp only
  rw [tsum_eq_single k]
  · simp
  · intro j N;simp [N]

theorem Data.monomial_nonPos(a:ℂ){k:ℤ}(K:k≤0):(Data.monomial a k).nonPos:=by
  intro j J
  change (if j=k then a else 0)=0
  rw [if_neg (by omega)]

theorem Data.monomial_strictNeg(a:ℂ){k:ℤ}(K:k<0):(Data.monomial a k).strictNeg:=by
  intro j J
  change (if j=k then a else 0)=0
  rw [if_neg (by omega)]

theorem strictNeg_read_eq_negPart{c:Data}(C:c.strictNeg)(θ:ℝ):c.read θ=negPart c.coeff θ:=by
  unfold Data.read
  rw [actual_measured_split _ c.absSum,C 0 (by decide)]
  have P:posPart c.coeff θ=0:=by
    unfold posPart
    have E:∀n:ℕ,c.coeff (posIndex n)=0:=fun n=>C _ (by unfold posIndex;omega)
    simp [E]
  rw [P,add_zero,zero_add]

theorem strictNeg_read_boundary{c:Data}(C:c.strictNeg)(θ:ℝ):
    c.read θ=(circle θ)⁻¹*sourceSeries (negCoeff c.coeff) (circle θ)⁻¹:=by
  rw [strictNeg_read_eq_negPart C,actual_neg_boundary]

#print axioms Data.strictNeg_mul
#print axioms strictNeg_read_boundary
end AdS5CFT4.Perturbative.QSC.NLOLaurent
