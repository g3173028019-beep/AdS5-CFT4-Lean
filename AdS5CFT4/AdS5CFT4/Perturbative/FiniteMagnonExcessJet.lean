import AdS5CFT4.Perturbative.FiniteMagnonEdgeMassLimit

/-! Exact local difference quotient of the actual finite travelling
charge combination e−v p/2; its singular boundary layer survives
even though its pointwise limiting derivative is regular. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnonEdge
open Real Set Filter MeasureTheory
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def k(v a:ℝ):ℝ:=(1-v^2)*sqrt (1-a)-1+v^2*(1-a)
def energyDensity(v a x:ℝ):ℝ:=Z a x+k v a/Z a x
def momentumDensity(v a x:ℝ):ℝ:=v*x^2/(Z a x*(1-x^2))
def momentumZero(v x:ℝ):ℝ:=v*x/(1-x^2)
def comboJet(v a x:ℝ):ℝ:=
  (energyDensity v a x-v*momentumDensity v a x-
    (x-v*momentumZero v x))/a

theorem Z_sub{a x:ℝ}(A:0<a)(B:a<1)(X:0 ≤ x):
    Z a x-x=a*(1-x^2)/(Z a x+x):=by
  apply (eq_div_iff (show Z a x+x≠0 by linarith [Z_pos A B x])).mpr
  nlinarith only [Z_sq A B x]

theorem sqrt_sub{a:ℝ}(A:0<a)(B:a<1):
    sqrt (1-a)-1= -a/(1+sqrt (1-a)):=by
  apply (eq_div_iff (by positivity : 1+sqrt (1-a)≠0)).mpr
  nlinarith only [sq_sqrt (show 0 ≤ 1-a by linarith)]

theorem combo_reduction(v a x:ℝ)(A:0<a)(B:a<1)(X:0 ≤ x)(Y:x<1):
    comboJet v a x=(1-v^2-x^2)/(Z a x+x)-
      (1-v^2)/((1+sqrt (1-a))*Z a x):=by
  let c:=1-v^2
  have P:Z a x≠0:=(Z_pos A B x).ne'
  have Q:Z a x+x≠0:=by linarith [Z_pos A B x]
  have R:1-x^2≠0:=by nlinarith
  have S:1+sqrt (1-a)≠0:=by positivity
  have E:energyDensity v a x-v*momentumDensity v a x=
      (x^2*(c-x^2)/(1-x^2)+a*(c-x^2)+c*(sqrt (1-a)-1))/Z a x:=by
    unfold energyDensity momentumDensity k
    rw [show Z a x+((1-v^2)*sqrt (1-a)-1+v^2*(1-a))/Z a x=
      ((Z a x)^2+(1-v^2)*sqrt (1-a)-1+v^2*(1-a))/Z a x by field_simp [P] <;> ring]
    rw [Z_sq A B]
    dsimp [c]
    field_simp [P,R] <;> ring
  have F:x-v*momentumZero v x=x*(c-x^2)/(1-x^2):=by
    unfold momentumZero c
    field_simp [R] <;>ring
  unfold comboJet
  rw [E,F]
  have G:((x^2*(c-x^2)/(1-x^2)+a*(c-x^2)+c*(sqrt (1-a)-1))/Z a x-
      x*(c-x^2)/(1-x^2))/a=
      (x*(x-Z a x)*(c-x^2)/(1-x^2)+a*(c-x^2)+c*(sqrt (1-a)-1))/(Z a x*a):=by
    field_simp [A.ne',P,R] <;>ring
  rw [G,show x-Z a x= -(Z a x-x) by ring,Z_sub A B X,sqrt_sub A B]
  change _=(c-x^2)/(Z a x+x)-c/((1+sqrt (1-a))*Z a x)
  field_simp [A.ne',P,Q,R,S] <;>ring

theorem boundary_identity(v a x:ℝ)(A:0<a)(B:a<1)(X:0 ≤ x)(Y:x<1):
    comboJet v a x= -x^2/(Z a x+x)+(1-v^2)/(1+sqrt (1-a))*curved a x+
      (1-v^2)*(sqrt (1-a)-1)/((1+sqrt (1-a))*(Z a x+x)):=by
  rw [combo_reduction v a x A B X Y]
  have P:Z a x≠0:=(Z_pos A B x).ne'
  have Q:Z a x+x≠0:=by linarith [Z_pos A B x]
  have S:1+sqrt (1-a)≠0:=by positivity
  have K:curved a x=(Z a x-x)/(Z a x*(Z a x+x)):=by
    rw [Z_sub A B X]
    unfold curved
    field_simp [P,Q] <;>ring
  rw [K]
  field_simp [P,Q,S] <;>ring

theorem momentum_sub(v a x:ℝ)(A:0<a)(B:a<1)(X:0 ≤ x)(Y:x<1):
    momentumZero v x-momentumDensity v a x=v*a*x/(Z a x*(Z a x+x)):=by
  have P:Z a x≠0:=(Z_pos A B x).ne'
  have Q:Z a x+x≠0:=by linarith [Z_pos A B x]
  have R:1-x^2≠0:=by nlinarith
  unfold momentumZero momentumDensity
  rw [show v*x/(1-x^2)-v*x^2/(Z a x*(1-x^2))=
      v*x*(Z a x-x)/(Z a x*(1-x^2)) by field_simp [P,R] <;>ring,Z_sub A B X]
  field_simp [P,Q,R] <;>ring

#print axioms boundary_identity
#print axioms momentum_sub
end AdS5CFT4.Perturbative.FiniteMagnonEdge
