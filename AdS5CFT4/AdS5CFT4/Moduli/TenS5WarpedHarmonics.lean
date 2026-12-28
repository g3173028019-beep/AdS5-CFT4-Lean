import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.WarpedHarmonics
open MvPolynomial Finset
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev V (ι : Type*) := ι → ℝ
abbrev P (ι : Type*) := MvPolynomial ι ℝ

def delta (t y : V ι) : ℝ := ∑ i, t i * y i * y i
def s (t y v : V ι) : ℝ := ∑ i, t i * y i * v i
def flux (t y v : V ι) (i : ι) : ℝ := t i * (delta t y * v i - y i * s t y v)
def eu (u v : V ι) : ℝ := ∑ i, u i * v i
def invMetric (t u v : V ι) : ℝ := ∑ i, u i * (v i / t i)
lemma actual_tangent (t y v : V ι) : eu y (flux t y v) = 0 := by
  have E(i:ι):y i*flux t y v i=delta t y*(t i*y i*v i)-s t y v*(t i*y i*y i):=by unfold flux;ring
  unfold eu
  simp_rw [E]
  rw [sum_sub_distrib,←mul_sum,←mul_sum]
  change delta t y*s t y v-s t y v*delta t y=0
  ring
lemma actual_inverse_pair (t y v p : V ι) (ht : ∀i, t i ≠ 0) (hp : eu y p = 0) :
    invMetric t p (flux t y v) = delta t y * eu p v := by
  have E : invMetric t p (flux t y v) = delta t y * eu p v - s t y v * eu y p := by
    unfold invMetric eu flux
    rw [mul_sum, mul_sum, ←sum_sub_distrib]
    apply sum_congr rfl; intro i _; field_simp [ht i] <;> ring
  rw [E,hp,mul_zero,sub_zero]
/-- Unique inverse-vector solve for the original restricted metric
T^{-1}, multiplied by the measured warp Δ. -/
theorem actual_inverse_unique (t y v w : V ι) (ht : ∀i, 0 < t i)
    (hw : eu y w = 0)
    (hpair : ∀p : V ι, eu y p = 0 → invMetric t p w = delta t y * eu p v) :
    w = flux t y v := by
  let z : V ι := fun i => w i - flux t y v i
  have hz : eu y z = 0 := by
    unfold eu z
    simp_rw [mul_sub,sum_sub_distrib]
    change eu y w - eu y (flux t y v) = 0
    rw [hw,actual_tangent,sub_self]
  have E := hpair z hz
  rw [←actual_inverse_pair t y v z (fun i => (ht i).ne') hz] at E
  have Z : ∑i, (z i)^2 / t i = 0 := by
    calc
      _ = invMetric t z w - invMetric t z (flux t y v) := by
        unfold invMetric
        rw [←sum_sub_distrib]
        apply sum_congr rfl; intro i _; dsimp [z]; ring
      _ = 0 := sub_eq_zero.mpr E
  have H := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => div_nonneg (sq_nonneg (z i)) (ht i).le)).mp Z
  funext i
  have h := H i (mem_univ i)
  have q : z i = 0 := by
    have d := (div_eq_zero_iff.mp h).resolve_right (ht i).ne'
    exact pow_eq_zero_iff (by decide : 2≠0) |>.mp d
  exact sub_eq_zero.mp q

/-- SO(d) generator with ordinary polynomial partial derivatives. -/
def rot (i j : ι) (F : P ι) : P ι := X j * pderiv i F - X i * pderiv j F
def polyFlux (t : V ι) (F : P ι) (i : ι) : P ι :=
  ∑j,C (t i*t j) * (X j * rot i j F)
def polyDiv (t : V ι) (F : P ι) : P ι := ∑ i,pderiv i (polyFlux t F i)
lemma actual_flux_eval (t y : V ι) (F : P ι) (i : ι) :
    eval y (polyFlux t F i) = flux t y (fun j => eval y (pderiv j F)) i := by
  simp only [polyFlux,rot,map_sum,map_mul,map_sub,eval_X,eval_C,flux,delta,s]
  rw [mul_sub,mul_sum,sum_mul,mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl; intro j _; ring
lemma rot_anti (i j : ι) (F : P ι) : rot j i F = -rot i j F := by
  unfold rot; ring
lemma divPair (i j : ι) (F : P ι) :
    pderiv i (X j * rot i j F) + pderiv j (X i * rot j i F) = rot i j (rot i j F) := by
  by_cases h : i=j
  · subst j; simp [rot]
  rw [rot_anti i j F]
  simp [rot,pderiv_mul,pderiv_X,Pi.single_apply,h,Ne.symm h] <;> ring
/-- Exact unweighted-round divergence of the volume-weighted true
angular flux = weighted rotation Casimir (ordered pairs /2). -/
theorem actual_rotation_operator (t : V ι) (F : P ι) :
    polyDiv t F = C (1/2:ℝ) * ∑i,∑j,C (t i*t j) * rot i j (rot i j F) := by
  let A (i j : ι) := C (t i*t j) * pderiv i (X j * rot i j F)
  let B (i j : ι) := C (t i*t j) * pderiv j (X i * rot j i F)
  have E : polyDiv t F = ∑i,∑j,A i j := by simp [polyDiv,polyFlux,pderiv_C_mul,A]
  have S : (∑i,∑j,B i j) = ∑i,∑j,A i j := by
    rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    dsimp [A,B]; rw [mul_comm (t j) (t i)]
  have H : 2 * polyDiv t F = ∑i,∑j,C (t i*t j) * rot i j (rot i j F) := by
    calc
      _ = (∑i,∑j,A i j) + (∑i,∑j,B i j) := by rw [E,S]; ring
      _ = _ := by
        rw [←sum_add_distrib]; apply sum_congr rfl; intro i _
        rw [←sum_add_distrib]; apply sum_congr rfl; intro j _
        dsimp [A,B]; rw [←mul_add,divPair]
  rw [←H,←mul_assoc]
  have z : C (1/2:ℝ) * (2:P ι) = 1 := by
    rw [show (2:P ι)=C (2:ℝ) from (map_ofNat (C : ℝ →+* P ι) 2).symm,←map_mul]; norm_num
  rw [z,one_mul]

def flatLap (F : P ι) : P ι := ∑i,pderiv i (pderiv i F)
lemma lap_deriv (i : ι) (F : P ι) : flatLap (pderiv i F) = pderiv i (flatLap F) := by
  unfold flatLap; rw [map_sum]; apply sum_congr rfl; intro j _
  rw [pderiv_comm j i F,pderiv_comm j i (pderiv j F)]
lemma lap_X (i : ι) (F : P ι) : flatLap (X i * F) = X i * flatLap F + 2*pderiv i F := by
  have E (j : ι) : pderiv j (pderiv j (X i * F)) =
      X i * pderiv j (pderiv j F) + (if j=i then 2*pderiv i F else 0) := by
    by_cases h:j=i
    · subst j; simp [pderiv_mul]; ring
    · simp [pderiv_mul,pderiv_X,Pi.single_apply,h]
  unfold flatLap; simp_rw [E,sum_add_distrib,←mul_sum]; simp
lemma lap_sub (F G : P ι) : flatLap (F-G) = flatLap F-flatLap G := by
  simp [flatLap,sum_sub_distrib]
lemma lap_sum {α : Type*} (S : Finset α) (F : α → P ι) :
    flatLap (∑i∈S,F i) = ∑i∈S,flatLap (F i) := by
  unfold flatLap; simp only [map_sum]; rw [sum_comm]
lemma lap_C (a : ℝ) (F : P ι) : flatLap (C a*F) = C a*flatLap F := by
  simp [flatLap,pderiv_C_mul,mul_sum]
lemma lap_rot (i j : ι) (F : P ι) : flatLap (rot i j F) = rot i j (flatLap F) := by
  unfold rot; rw [lap_sub,lap_X,lap_X,lap_deriv,lap_deriv,pderiv_comm j i F]; ring
lemma rot_homogeneous (i j : ι) (F : P ι) (k : ℕ) (h : F.IsHomogeneous k) :
    (rot i j F).IsHomogeneous k := by
  cases k with
  | zero =>
    have E := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous ι).mpr h)
    rw [E]; simp [rot,isHomogeneous_zero]
  | succ k =>
    have h₁ := (isHomogeneous_X ℝ j).mul (h.pderiv (i:=i))
    have h₂ := (isHomogeneous_X ℝ i).mul (h.pderiv (i:=j))
    simpa [rot,Nat.add_comm] using h₁.sub h₂
theorem actual_degree_closed (t : V ι) (F : P ι) (k : ℕ) (h : F.IsHomogeneous k) (hf : flatLap F=0) :
    (polyDiv t F).IsHomogeneous k ∧ flatLap (polyDiv t F)=0 := by
  rw [actual_rotation_operator]
  constructor
  · apply IsHomogeneous.C_mul
    apply IsHomogeneous.sum; intro i _
    apply IsHomogeneous.sum; intro j _
    exact (rot_homogeneous i j _ k (rot_homogeneous i j F k h)).C_mul _
  · simp only [lap_C,lap_sum]
    simp_rw [lap_rot,hf]
    simp [rot]

lemma linear_pair (t : V ι) (a i j : ι) :
    C (t i*t j) * rot i j (rot i j (X a : P ι)) =
    (if i=a then -C (t a*t j)*X a else 0) +
    (if j=a then -C (t i*t a)*X a else 0) +
    (if i=a then if j=a then 2*C (t a*t a)*X a else 0 else 0) := by
  by_cases hi:i=a <;> by_cases hj:j=a
  · subst i; subst j; simp [rot]; ring
  · subst i; simp [rot,pderiv_mul,pderiv_X,Pi.single_apply,hj,Ne.symm hj] <;> ring
  · subst j; simp [rot,pderiv_mul,pderiv_X,Pi.single_apply,hi,Ne.symm hi] <;> ring
  · simp [rot,pderiv_mul,pderiv_X,Pi.single_apply,hi,hj,Ne.symm hi,Ne.symm hj]
theorem actual_linear_mass (t : V ι) (a : ι) : polyDiv t (X a) = -C (t a*((∑i,t i)-t a))*X a := by
  rw [actual_rotation_operator]
  simp_rw [linear_pair,sum_add_distrib]
  have A : (∑i:ι,∑j:ι,if i=a then -C (t a*t j)*X a else 0) = ∑j:ι,-C (t a*t j)*X a := by rw [sum_comm]; simp
  have B : (∑i:ι,∑j:ι,if j=a then -C (t i*t a)*X a else 0) = ∑i:ι,-C (t i*t a)*X a := by simp
  have D : (∑i:ι,∑j:ι,if i=a then if j=a then 2*C (t a*t a)*X a else 0 else 0) = 2*C (t a*t a)*X a := by simp
  rw [A,B,D]
  have E : (∑j:ι,-C (t a*t j)*X a) = -C (t a*(∑j,t j))*X a := by
    rw [←sum_mul,sum_neg_distrib,←map_sum,←mul_sum]
  have H : (∑i:ι,-C (t i*t a)*X a) = ∑i:ι,-C (t a*t i)*X a := by
    apply sum_congr rfl; intro i _; rw [mul_comm (t i) (t a)]
  rw [H,E,mul_sub,map_sub]
  simp only [map_mul]
  have z : C (1/2:ℝ) * (2:P ι) = 1 := by rw [show (2:P ι)=C (2:ℝ) from (map_ofNat (C : ℝ →+* P ι) 2).symm,←map_mul]; norm_num
  linear_combination (C (t a) * (C (t a) - C (∑i,t i)) * X a) * z
#print axioms actual_inverse_unique
#print axioms actual_flux_eval
#print axioms actual_rotation_operator
#print axioms actual_degree_closed
#print axioms actual_linear_mass
end AdS5CFT4.Moduli.WarpedHarmonics
