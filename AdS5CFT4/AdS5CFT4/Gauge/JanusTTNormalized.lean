import AdS5CFT4.Gauge.JanusTTRicciRows
/-! Original normalized Ricci difference uses the actual mixed
Christoffel contractions, including the z-height terms. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTT
open Real
open scoped BigOperators Topology
def reg2(F:Fiber)(t r:ℝ):Prop:=
  ∀i,DifferentiableAt ℝ (fun s=>fpart F 0 s r i) t ∧
    DifferentiableAt ℝ (fun s=>fpart F 1 t s i) r
def fsecond(F:Fiber)(a:Fin 2)(t r:ℝ)(i:Fin 3):ℝ:=
  part a (fun t r=>fpart F a t r i) t r
def invSlope(A:ℝ→ℝ)(t r:ℝ)(a:Fin 2):ℝ:=![0,2*r/exp (2*A t)] a
lemma invForm(A:ℝ→ℝ)(t r:ℝ)(rp:0<r):
    baseInv A t r 1=r^2/exp (2*A t):=by
  change (exp (2*A t)/r^2)⁻¹=_
  simp [inv_div]
lemma upper_jet(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(rp:0<r)(hF:reg F t r)(h2:reg2 F t r)(a:Fin 2)(i:Fin 3):
    part a (fun t r=>upper A F a t r i) t r=
      -(invSlope A t r a)*fib F t r i*fpart F a t r i-
      2*baseInv A t r a*fib F t r i*(fpart F a t r i)^2-
      baseInv A t r a*fib F t r i*fsecond F a t r i:=by
  fin_cases a
  · have G:HasDerivAt (fun x=>fib F x r i) (2*fib F t r i*fpart F 0 t r i) t:=by
      apply ((((hF i).1.hasDerivAt.const_mul 2).exp).const_mul (sg i)).congr_deriv
      change _=2*(sg i*exp (2*F t r i))*deriv (fun s=>F s r i) t
      ring
    have B:HasDerivAt (fun x=>baseInv A x r 0) 0 t:=by
      change HasDerivAt (fun _ :ℝ=> (1:ℝ)⁻¹) 0 t
      exact hasDerivAt_const _ _
    have J:=(((B.neg).mul G).mul (h2 i).1.hasDerivAt).deriv
    change deriv (fun x=>-baseInv A x r 0*fib F x r i*fpart F 0 x r i) t=_
    rw [show deriv (fun x=>-baseInv A x r 0*fib F x r i*fpart F 0 x r i) t = _ from J]
    change _ = -(0:ℝ)*fib F t r i*fpart F 0 t r i-2*baseInv A t r 0*fib F t r i*(fpart F 0 t r i)^2-baseInv A t r 0*fib F t r i*deriv (fun x=>fpart F 0 x r i) t
    simp only [Pi.neg_apply,Pi.mul_apply]
    ring
  · have G:HasDerivAt (fun x=>fib F t x i) (2*fib F t r i*fpart F 1 t r i) r:=by
      apply ((((hF i).2.hasDerivAt.const_mul 2).exp).const_mul (sg i)).congr_deriv
      change _=2*(sg i*exp (2*F t r i))*deriv (fun s=>F t s i) r
      ring
    have B:HasDerivAt (fun x=>baseInv A t x 1) (2*r/exp (2*A t)) r:=by
      have K:HasDerivAt (fun x=>x^2/exp (2*A t)) (2*r/exp (2*A t)) r:=by
        convert (hasDerivAt_pow 2 r).div_const (exp (2*A t)) using 1 <;> norm_num
      apply K.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds rp] with s hs
      exact invForm A t s hs
    have J:=(((B.neg).mul G).mul (h2 i).2.hasDerivAt).deriv
    change deriv (fun x=>-baseInv A t x 1*fib F t x i*fpart F 1 t x i) r=_
    rw [show deriv (fun x=>-baseInv A t x 1*fib F t x i*fpart F 1 t x i) r = _ from J]
    change _ = -(2*r/exp (2*A t))*fib F t r i*fpart F 1 t r i-2*baseInv A t r 1*fib F t r i*(fpart F 1 t r i)^2-baseInv A t r 1*fib F t r i*deriv (fun x=>fpart F 1 t x i) r
    simp only [Pi.neg_apply,Pi.mul_apply]
    ring
theorem normalized_ricci(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(rp:0<r)
    (hF:∀t r,0<r → reg F t r)(hA:DifferentiableAt ℝ A t)(h2:reg2 F t r)(i:Fin 3):
    fiberRicci A F t r i/fib F t r i=
      -∑a:Fin 2,(baseInv A t r a*fsecond F a t r i+
        (invSlope A t r a+baseInv A t r a*(![deriv A t,-1/r] a+∑j:Fin 3,fpart F a t r j))*fpart F a t r i):=by
  rw [original_fiber_ricci A F t r rp hF hA]
  simp_rw [upper_jet A F t r rp (hF t r rp) h2]
  simp only [upper,Fin.sum_univ_two]
  field_simp [fib_ne]
  ring
#print axioms upper_jet
#print axioms normalized_ricci
end AdS5CFT4.Gauge.JanusTT
