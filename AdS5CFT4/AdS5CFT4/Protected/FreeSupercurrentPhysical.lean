import AdS5CFT4.Protected.FreeSupercurrentClifford
import AdS5CFT4.Gauge.FreeMaxwellShear

/-! Literal directional boundary derivatives of the selected free
Maxwell–gaugino current. Independent Maxwell Bianchi/equations
and free Weyl equation are imposed on those actual jets. No claim
that the three adjoint chiral multiplets or interactions vanish. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5.FreeCurrent
open AdS5CFT4.SUSY.SchurKK AdS5CFT4.Gauge.FreeVector Matrix Finset
open scoped BigOperators
abbrev R4:=AdS5CFT4.Gauge.Point
def Fjet(F:R4→D→D→ℂ)(x:R4)(a b c:D):ℂ:=deriv (fun t:ℝ=>F (axisShift x a t) b c) 0
def gjet(g:R4→V)(x:R4)(a:D):V:=fun j=>deriv (fun t:ℝ=>g (axisShift x a t) j) 0
lemma shift0(x:R4)(a:D):axisShift x a 0=x:=by ext i;simp [axisShift]
lemma actual_current_jet(F:R4→D→D→ℂ)(g:R4→V)(x:R4)(a:D)(j:Spin)
    (hF:∀b c:D,DifferentiableAt ℝ (fun t:ℝ=>F (axisShift x a t) b c) 0)
    (hg:∀k:Spin,DifferentiableAt ℝ (fun t:ℝ=>g (axisShift x a t) k) 0):
    HasDerivAt (fun t:ℝ=>current (F (axisShift x a t)) (g (axisShift x a t)) a j)
        ((current (Fjet F x a) (g x) a+current (F x) (gjet g x a) a) j) 0:=by
  have A(b c:D):HasDerivAt (fun t:ℝ=>F (axisShift x a t) b c) (Fjet F x a b c) 0:=(hF b c).hasDerivAt
  have B(k:Spin):HasDerivAt (fun t:ℝ=>g (axisShift x a t) k) (gjet g x a k) 0:=(hg k).hasDerivAt
  have spinJet (b c:D):HasDerivAt (fun t:ℝ=>((γ2 b c*γ a) *ᵥg (axisShift x a t)) j)
      (((γ2 b c*γ a) *ᵥgjet g x a) j) 0:=by
    simp only [Matrix.mulVec,dotProduct];apply HasDerivAt.fun_sum;intro k hk;exact (B k).const_mul _
  have E(b c:D):HasDerivAt (fun t:ℝ=>F (axisShift x a t) b c*((γ2 b c*γ a) *ᵥg (axisShift x a t)) j)
      (Fjet F x a b c*((γ2 b c*γ a) *ᵥg x) j+F x b c*((γ2 b c*γ a) *ᵥgjet g x a) j) 0:=by
    simpa only [shift0] using (A b c).fun_mul (spinJet b c)
  have H:=((HasDerivAt.fun_sum (u:=univ) (fun b _=>HasDerivAt.fun_sum (u:=univ) (fun c _=>E b c))).const_mul (1/2:ℂ))
  simpa only [current,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,mul_add] using H
theorem physical_free_conservation(F:R4→D→D→ℂ)(g:R4→V)(x:R4)
    (hF:∀a b c:D,DifferentiableAt ℝ (fun t:ℝ=>F (axisShift x a t) b c) 0)
    (hg:∀a:D,∀j:Spin,DifferentiableAt ℝ (fun t:ℝ=>g (axisShift x a t) j) 0)
    (hB:∀a b c:D,Fjet F x a b c+Fjet F x b c a+Fjet F x c a b=0)
    (hM:∀c:D,∑a:D,Fjet F x a a c=0)
    (hA:∀a b c:D,Fjet F x a b c= -Fjet F x a c b)
    (hDirac:∑a:D,γ a *ᵥgjet g x a=0):
    (∑a:D,fun j:Spin=>deriv (fun t:ℝ=>current (F (axisShift x a t)) (g (axisShift x a t)) a j) 0)=0:=by
  have E(a:D):(fun j:Spin=>deriv (fun t:ℝ=>current (F (axisShift x a t)) (g (axisShift x a t)) a j) 0)=
      current (Fjet F x a) (g x) a+current (F x) (gjet g x a) a:=by
    funext j;exact (actual_current_jet F g x a j (hF a) (hg a)).deriv
  simp_rw [E]
  exact Maxwell_spinor_current_conservation (F x) (g x) (Fjet F x) (gjet g x) hB hM hA hDirac
#print axioms actual_current_jet
#print axioms physical_free_conservation
end AdS5CFT4.Protected.RS5.FreeCurrent
