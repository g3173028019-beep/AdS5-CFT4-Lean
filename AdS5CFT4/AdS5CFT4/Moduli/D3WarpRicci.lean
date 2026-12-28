import AdS5CFT4.Moduli.D3WarpConnection

/-! Cartesian trace of the true warping connection. The second
derivative inputs used below are the (not necessarily diagonal) Hessian
of A; the final Ricci tensor does not depend on its traceless part. -/
noncomputable section
namespace AdS5CFT4.Moduli.Warp
open Real Filter
open scoped BigOperators Topology
open Ix
abbrev Der := Fin 6→ℝ
abbrev Hess := Fin 6→Fin 6→ℝ
def dΓ (h:ℝ) (u:Der) (D:Hess):Ix→Ix→Ix→Ix→ℝ
  | t r,p i,p j,t a | t r,p i,t a,p j => -kd i j*D a r
  | t r,t a,p i,p j => h*ηm i j*(D a r-4*u r*u a)
  | t r,t a,t b,t c => kd a b*D c r+kd a c*D b r-kd b c*D a r
  | _,_,_,_ => 0

theorem derivative_symbols {A:D3Transverse→ℝ} {u:D3Transverse→Der} {y:D3Transverse} {D:Hess}
    (da:∀r,HasDerivAt (fun s:ℝ↦A (y+s • transverseAxis r)) (u y r) 0)
    (du:∀a r,HasDerivAt (fun s:ℝ↦u (y+s • transverseAxis r) a) (D a r) 0)
    (k i j l:Ix) :
    coordD k (fun w↦Γ (exp (-4*A w)) (u w) i j l) y=dΓ (exp (-4*A y)) (u y) D k i j l := by
  cases k with
  | p _ => rfl
  | t r =>
    cases i <;> cases j <;> cases l <;> simp only [coordD,cartesianPartial,Γ,dΓ]
    all_goals first | exact (hasDerivAt_const _ _).deriv | skip
    all_goals first | apply HasDerivAt.deriv; exact (du _ r).const_mul _ | skip
    · convert (((((da r).const_mul (-4)).exp).mul_const _).fun_mul (du _ r)).deriv using 1 <;> simp <;> ring
    · exact (((du _ r).const_mul _).fun_add ((du _ r).const_mul _)).fun_sub ((du _ r).const_mul _) |>.deriv

def dTerm (h:ℝ) (u:Der) (D:Hess) (i j:Ix) :=
  tot (fun k↦dΓ h u D k k i j-dΓ h u D j k i k)
def trΓ (h:ℝ) (u:Der) (j:Ix) := tot fun k↦Γ h u k j k
def trTerm (h:ℝ) (u:Der) (i j:Ix) := tot fun l↦trΓ h u l*Γ h u l i j
def matTerm (h:ℝ) (u:Der) (i j:Ix) :=
  tot fun k↦tot fun l↦Γ h u k j l*Γ h u l i k
def norm2 (u:Der) := ∑a,u a*u a
def trD (D:Hess) := ∑a,D a a

theorem trace_symbols (h:ℝ) (u:Der) (j:Ix) :
    trΓ h u j=match j with | p _=>0 | t a=>2*u a := by
  cases j <;> simp [trΓ,tot,Γ,kd,ite_mul,mul_ite,Finset.sum_add_distrib,Finset.sum_sub_distrib,eq_comm] <;> ring

theorem derivative_trace (h:ℝ) (u:Der) (D:Hess) (sym:∀a b,D a b=D b a) (i j:Ix) :
    dTerm h u D i j=match i,j with
      | p m,p n=>h*ηm m n*(trD D-4*norm2 u)
      | t a,t b=> -kd a b*trD D
      | _,_=>0 := by
  cases i <;> cases j <;> simp [dTerm,tot,dΓ,kd,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ite_mul,mul_ite,Finset.sum_ite_irrel,norm2,trD,mul_sub,←Finset.mul_sum]
  all_goals first | congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring | skip
  all_goals try ring

  · left; rw [Finset.sum_mul]
  · rename_i a b; rw [sym a b]; ring

theorem trace_term (h:ℝ) (u:Der) (i j:Ix) :
    trTerm h u i j=match i,j with
      | p m,p n=>2*h*ηm m n*norm2 u
      | t a,t b=>4*u a*u b-2*kd a b*norm2 u
      | _,_=>0 := by
  cases i <;> cases j <;> simp [trTerm,trace_symbols,tot,Γ,kd,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ite_mul,mul_ite,mul_sub,mul_add,Finset.sum_ite_irrel,norm2,Finset.mul_sum]
  all_goals first | apply Finset.sum_congr rfl; intro a _; ring | skip
  all_goals try ring

#print axioms derivative_symbols
#print axioms derivative_trace
end AdS5CFT4.Moduli.Warp
