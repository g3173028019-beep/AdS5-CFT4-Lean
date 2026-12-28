import AdS5CFT4.Moduli.D3ShellShearRicciRows
/-! Evaluate the genuine differentiated connection of a generic
diagonal warped fiber. The cancellation of its quadratic own
gradient term is exact, before any special D3 profile or Einstein
condition is substituted. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Shear
open Real Finset
open scoped BigOperators

def second(F:Fiber)(a:Fin 2)(t r:ℝ)(i:Fin 8):ℝ:=part a (fun t r=>fpart F a t r i) t r
def secondReg(F:Fiber)(t r:ℝ)(i:Fin 8):Prop:=
  DifferentiableAt ℝ (fun s=>fpart F 0 s r i) t ∧
    DifferentiableAt ℝ (fun s=>fpart F 1 t s i) r

def bJet(A:ℝ→ℝ)(r:ℝ)(a:Fin 2):ℝ:= ![0,-2*deriv A r*exp (-2*A r)] a

theorem base_inv_zero(A:ℝ→ℝ)(r:ℝ):baseInv A r 0= -exp (2*A r):=by
  simp [baseInv,base,Real.exp_neg]
theorem base_inv_one(A:ℝ→ℝ)(r:ℝ):baseInv A r 1=exp (-2*A r):=by
  simp [baseInv,base,Real.exp_neg]

theorem radial_base_inv_jet {A:ℝ→ℝ}{r:ℝ}(hA:DifferentiableAt ℝ A r):
    HasDerivAt (fun r=>baseInv A r 1) (bJet A r 1) r:=by
  simp_rw [base_inv_one]
  apply ((hA.hasDerivAt.const_mul (-2)).exp).congr_deriv
  simp [bJet]
  ring

theorem actual_upper_part(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(hA:DifferentiableAt ℝ A r)
    (hF:reg F t r)(i:Fin 8)(hS:secondReg F t r i)(a:Fin 2):
    part a (fun t r=>upper A F a t r i) t r=
      -(bJet A r a*fib F t r i*fpart F a t r i+
        baseInv A r a*(2*fib F t r i*fpart F a t r i)*fpart F a t r i+
        baseInv A r a*fib F t r i*second F a t r i):=by
  fin_cases a
  · have J:HasDerivAt (fun s=>fib F s r i) (2*fib F t r i*fpart F 0 t r i) t:=by
      have H:=((hF i).1.hasDerivAt.const_mul 2).exp
      apply H.congr_deriv
      simp [fib,fpart,part];ring
    have K:HasDerivAt (fun s=>fpart F 0 s r i) (second F 0 t r i) t:=hS.1.hasDerivAt
    have L:=(((hasDerivAt_const t (baseInv A r 0)).fun_mul J).fun_mul K).fun_neg
    change deriv (fun s=> -(baseInv A r 0)*fib F s r i*fpart F 0 s r i) t=_
    have E:(fun s=> -(baseInv A r 0)*fib F s r i*fpart F 0 s r i)=
        fun s=> -(baseInv A r 0*fib F s r i*fpart F 0 s r i):=by funext s;ring
    rw [E,L.deriv]
    simp [bJet]
  · have J:HasDerivAt (fun s=>fib F t s i) (2*fib F t r i*fpart F 1 t r i) r:=by
      have H:=((hF i).2.hasDerivAt.const_mul 2).exp
      apply H.congr_deriv
      simp [fib,fpart,part];ring
    have K:HasDerivAt (fun s=>fpart F 1 t s i) (second F 1 t r i) r:=hS.2.hasDerivAt
    have L:=(((radial_base_inv_jet hA).fun_mul J).fun_mul K).fun_neg
    change deriv (fun s=> -(baseInv A s 1)*fib F t s i*fpart F 1 t s i) r=_
    have E:(fun s=> -(baseInv A s 1)*fib F t s i*fpart F 1 t s i)=
        fun s=> -(baseInv A s 1*fib F t s i*fpart F 1 t s i):=by funext s;ring
    rw [E,L.deriv]
    change _=-(bJet A r 1*fib F t r i*fpart F 1 t r i+
      baseInv A r 1*(2*fib F t r i*fpart F 1 t r i)*fpart F 1 t r i+
      baseInv A r 1*fib F t r i*second F 1 t r i)
    ring

theorem true_mixed_ricci(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(rp:0<r)
    (hF:∀t r,0 < r → reg F t r)(hA:DifferentiableAt ℝ A r)(i:Fin 8)(hS:secondReg F t r i):
    fiberRicci A F t r i /fib F t r i=
      ∑a:Fin 2,-(baseInv A r a*second F a t r i+
        (bJet A r a+baseInv A r a*(∑j:Fin 8,fpart F a t r j))*fpart F a t r i):=by
  rw [original_fiber_ricci A F t r rp hF hA i,Finset.sum_div]
  apply sum_congr rfl
  intro a _
  rw [actual_upper_part A F t r hA (hF t r rp) i hS]
  unfold upper
  field_simp [show fib F t r i≠0 by unfold fib;positivity]
  ring

#print axioms radial_base_inv_jet
#print axioms actual_upper_part
#print axioms true_mixed_ricci
end AdS5CFT4.Moduli.UniformShell.Shear
