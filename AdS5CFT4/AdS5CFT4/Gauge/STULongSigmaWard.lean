import AdS5CFT4.Gauge.STULongLinearEinstein
/-! Actual matter divergence of the three-dimensional Einstein
sigma model at a Lorentzian normal event. The Hessian is symmetric
because it is that of a genuine scalar. This is the local Noether
identity needed to propagate radial Einstein constraints. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
abbrev Hess:=N→N→ℝ
def wStress(Y0:ℝ)(u:V)(a b:N):ℝ:=
  Y0/2*(u a*u b-m0 a b*norm u/2)
def dotη(u v:V):ℝ:=∑a:N,η a*u a*v a
def boxη(H:Hess):ℝ:=∑a:N,η a*H a a
def normJet(u v:V):ℝ:=2*dotη u v
theorem actual_normη(u:V):norm u=dotη u u:=by
  norm_num [norm,dotη,Fin.sum_univ_three,η];ring
theorem actual_norm_jet(u v:V):
    HasDerivAt (fun ε:ℝ=>norm (fun a=>u a+ε*v a)) (normJet u v) 0:=by
  have E (a:N):HasDerivAt (fun ε:ℝ=>u a+ε*v a) (v a) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v a)).const_add (u a)
  unfold norm normJet dotη
  simp only [Fin.sum_univ_three]
  apply ((((E 0).pow 2).neg.add ((E 1).pow 2)).add ((E 2).pow 2)).congr_deriv
  norm_num [η] <;>ring
def wStressJet(Y0:ℝ)(Yd u v:V)(c a b:N):ℝ:=
  Yd c/2*(u a*u b-m0 a b*norm u/2)+
    Y0/2*(v a*u b+u a*v b-m0 a b*normJet u v/2)
theorem actual_weighted_stress_jet(Y0:ℝ)(Yd u v:V)(c a b:N):
    HasDerivAt (fun ε:ℝ=>wStress (Y0+ε*Yd c) (fun a=>u a+ε*v a) a b)
      (wStressJet Y0 Yd u v c a b) 0:=by
  have E (a:N):HasDerivAt (fun ε:ℝ=>u a+ε*v a) (v a) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v a)).const_add (u a)
  have W:=((hasDerivAt_id' (0:ℝ)).mul_const (Yd c)).const_add Y0
  unfold wStress wStressJet
  apply ((W.div_const 2).mul (((E a).mul (E b)).sub (((actual_norm_jet u v).const_mul (m0 a b)).div_const 2))).congr_deriv
  simp <;>ring
def divW(Y0:ℝ)(Yd u:V)(H:Hess)(b:N):ℝ:=
  ∑a:N,η a*wStressJet Y0 Yd u (H a) a a b
theorem actual_conservation_identity(Y0:ℝ)(Yd u:V)(H:Hess)
    (sym:∀a b,H a b=H b a)(b:N):
    divW Y0 Yd u H b=(dotη Yd u+Y0*boxη H)*u b/2-Yd b*norm u/4:=by
  unfold divW wStressJet normJet dotη boxη
  rw [actual_normη]
  fin_cases b <;>norm_num [m0,η,δ,dotη,Fin.sum_univ_three]
  all_goals simp only [sym 1 0,sym 2 0,sym 2 1] <;>ring
#print axioms actual_weighted_stress_jet
#print axioms actual_conservation_identity
end AdS5CFT4.Gauge.STULongDual
