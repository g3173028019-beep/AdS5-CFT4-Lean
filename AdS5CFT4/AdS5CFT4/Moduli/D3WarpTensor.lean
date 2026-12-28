import AdS5CFT4.Moduli.D3WarpRicci

/-! Complete Cartesian 10d Ricci, before using the harmonic equation.
The 4+6 split cancels all Hessian terms except its ordinary trace,
and all mixed tangent entries vanish. -/
noncomputable section
namespace AdS5CFT4.Moduli.Warp
open Real Filter
open scoped BigOperators Topology
open Ix

theorem product_trace (h:ℝ) (u:Der) (i j:Ix) :
    matTerm h u i j=match i,j with
      | p m,p n=> -2*h*ηm m n*norm2 u
      | t a,t b=>12*u a*u b-2*kd a b*norm2 u
      | _,_=>0 := by
  cases i <;> cases j <;> simp [matTerm,tot,Γ,kd,ηm,mul_add,mul_sub,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_mul,mul_ite,Finset.sum_ite_irrel,
    Finset.mul_sum,norm2]
  all_goals try ring
  · rename_i a b; by_cases e:a=b
    · subst b; simp only [ite_true]; simp_rw [←Finset.sum_mul,←Finset.mul_sum]; ring
    · simp [e,Ne.symm e]
  · rename_i a b; by_cases e:a=b
    · subst b; simp only [ite_true]; rw [←Finset.sum_mul]; ring
    · simp [e,Ne.symm e]

def tensor (h:ℝ) (u:Der) (d:ℝ):Ix→Ix→ℝ
  | p i,p j=>h*ηm i j*d
  | t a,t b=> -kd a b*d-8*u a*u b
  | _,_=>0
/-- True coordinate connection and actual directional derivatives; no
symbol table or Ricci expression is input to this definition. -/
def cartRicci (A:D3Transverse→ℝ) (y:D3Transverse) (i j:Ix):ℝ :=
  tot (fun k↦coordD k (fun z↦connection A z k i j) y-coordD j (fun z↦connection A z k i k) y)+
  tot (fun l↦(tot (fun k↦connection A y k l k))*connection A y l i j)-
  tot (fun k↦tot (fun l↦connection A y k j l*connection A y l i k))

theorem actual_Ricci {A:D3Transverse→ℝ} {u:D3Transverse→Der} {y:D3Transverse} {D:Hess}
    (nA:∀ᶠ w in 𝓝 y,∀r,HasDerivAt (fun s:ℝ↦A (w+s • transverseAxis r)) (u w r) 0)
    (du:∀a r,HasDerivAt (fun s:ℝ↦u (y+s • transverseAxis r) a) (D a r) 0)
    (sym:∀a b,D a b=D b a) (i j:Ix) :
    cartRicci A y i j=tensor (exp (-4*A y)) (u y) (trD D) i j := by
  let h:=exp (-4*A y)
  have da:=Filter.Eventually.self_of_nhds nA
  have dcon (r k i j:Ix):coordD r (fun z↦connection A z k i j) y=dΓ h (u y) D r k i j := by
    rw [←derivative_symbols da du]
    cases r with
    | p _ => rfl
    | t a =>
      have c:ContinuousAt (fun s:ℝ↦y+s • transverseAxis a) 0 := by fun_prop
      have ci:Tendsto (fun s:ℝ↦y+s • transverseAxis a) (𝓝 0) (𝓝 y) := by simpa only [zero_smul,add_zero] using c.tendsto
      have n:=ci.eventually nA
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [n] with t ht; exact connection_components ht k i j
  have con (k i j:Ix):connection A y k i j=Γ h (u y) k i j := connection_components da k i j
  unfold cartRicci; simp only [dcon,con]
  change dTerm h (u y) D i j+trTerm h (u y) i j-matTerm h (u y) i j=_
  rw [derivative_trace h (u y) D sym,trace_term,product_trace]
  cases i <;> cases j <;> simp [tensor,h] <;> ring

#print axioms actual_Ricci
end AdS5CFT4.Moduli.Warp
