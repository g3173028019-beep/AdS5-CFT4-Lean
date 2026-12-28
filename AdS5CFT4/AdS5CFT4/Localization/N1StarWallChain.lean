import AdS5CFT4.Localization.N1StarWallAlgebra
/-! # True W derivative along arbitrary finite-color real paths
The total derivative in the wall square is a literal derivative
of the original complex trace superpotential for entrywise
differentiable matrix paths. Prove it using finite matrix products
and cyclic trace; no preassigned dW/dx. The resulting finite and
infinite energy lower bounds apply to the stated integrable paths.
-/
noncomputable section
open Matrix Finset MeasureTheory Real Complex Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.N1StarWall
open N1StarPotential (F W)
variable {k:ℕ}
def Jet(x:ℝ)(A:ℝ→RankJumpNahm.M k)(Ap:RankJumpNahm.M k):Prop:=
  ∀i j:Fin k,HasDerivAt (fun t↦A t i j) (Ap i j) x
theorem jet_add{x:ℝ}{A B:ℝ→RankJumpNahm.M k}{Ap Bp:RankJumpNahm.M k}
    (H:Jet x A Ap)(J:Jet x B Bp):Jet x (fun t↦A t+B t) (Ap+Bp):=fun i j↦
  (H i j).add (J i j)
theorem jet_sub{x:ℝ}{A B:ℝ→RankJumpNahm.M k}{Ap Bp:RankJumpNahm.M k}
    (H:Jet x A Ap)(J:Jet x B Bp):Jet x (fun t↦A t-B t) (Ap-Bp):=fun i j↦
  (H i j).sub (J i j)
theorem jet_mul{x:ℝ}{A B:ℝ→RankJumpNahm.M k}{Ap Bp:RankJumpNahm.M k}
    (H:Jet x A Ap)(J:Jet x B Bp):Jet x (fun t↦A t*B t) (Ap*B x+A x*Bp):=by
  intro i j
  have E:=HasDerivAt.fun_sum (u:=Finset.univ) (fun l (_:l∈Finset.univ)↦(H i l).mul (J l j))
  simpa only [Matrix.mul_apply,Matrix.add_apply,sum_add_distrib,add_comm,Pi.mul_apply] using E
theorem jet_trace{x:ℝ}{A:ℝ→RankJumpNahm.M k}{Ap:RankJumpNahm.M k}
    (H:Jet x A Ap):HasDerivAt (fun t↦trace (A t)) (trace Ap) x:=by
  unfold trace
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i (_:i∈Finset.univ)↦H i i)

theorem W_D{x:ℝ}(c:ℂ){X Y Z:ℝ→RankJumpNahm.M k}{Xp Yp Zp:RankJumpNahm.M k}
    (HX:Jet x X Xp)(HY:Jet x Y Yp)(HZ:Jet x Z Zp):
    HasDerivAt (fun t↦W c (X t) (Y t) (Z t))
      (trace (Xp*F c (X x) (Y x) (Z x))+trace (Yp*F c (Y x) (Z x) (X x))+
        trace (Zp*F c (Z x) (X x) (Y x))) x:=by
  have A:=jet_trace (jet_sub (jet_mul (jet_mul HX HY) HZ) (jet_mul (jet_mul HX HZ) HY))
  have B:=(((jet_trace (jet_mul HX HX)).add (jet_trace (jet_mul HY HY))).add (jet_trace (jet_mul HZ HZ))).const_mul (c/2)
  have J:=A.add B
  have E:(fun t↦W c (X t) (Y t) (Z t))=
      fun t↦trace (X t*Y t*Z t-X t*Z t*Y t)+c/2*(trace (X t*X t)+trace (Y t*Y t)+trace (Z t*Z t)):=by
    funext t;unfold W BetaSuperpotential.W;simp
  rw [E]
  apply J.congr_deriv
  unfold F BetaSuperpotential.comm
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,trace_add,trace_sub,
    trace_smul,smul_eq_mul,←Matrix.mul_assoc]
  rw [BetaSuperpotential.trace_cycle (X x) Yp (Z x),
    BetaSuperpotential.trace_cycle (X x) Zp (Y x),
    BetaSuperpotential.trace_cycle (X x) (Y x) Zp,
    BetaSuperpotential.trace_cycle (Y x) Zp (X x),
    BetaSuperpotential.trace_cycle (X x) (Z x) Yp,
    BetaSuperpotential.trace_cycle (Z x) Yp (X x),
    trace_mul_comm (X x) Xp,trace_mul_comm (Y x) Yp,trace_mul_comm (Z x) Zp]
  ring

theorem W_re_D{x:ℝ}(c:ℂ){X Y Z:ℝ→RankJumpNahm.M k}{Xp Yp Zp:RankJumpNahm.M k}
    (HX:Jet x X Xp)(HY:Jet x Y Yp)(HZ:Jet x Z Zp):
    HasDerivAt (fun t↦(W c (X t) (Y t) (Z t)).re)
      (flux c (X x) (Y x) (Z x) Xp Yp Zp) x:=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (W_D c HX HY HZ)

theorem finite_wall_bound{g:ℝ}(G:0<g)(c:ℂ){a b:ℝ}(AB:a≤b)
    (X Y Z Xp Yp Zp:ℝ→RankJumpNahm.M k)
    (HX:∀t,Jet t X (Xp t))(HY:∀t,Jet t Y (Yp t))(HZ:∀t,Jet t Z (Zp t))
    (JE:IntervalIntegrable (fun t↦Ewall g c (X t) (Y t) (Z t) (Xp t) (Yp t) (Zp t)) volume a b)
    (JW:IntervalIntegrable (fun t↦flux c (X t) (Y t) (Z t) (Xp t) (Yp t) (Zp t)) volume a b):
    -(4*Real.sqrt 2/g^2)*((W c (X b) (Y b) (Z b)).re-(W c (X a) (Y a) (Z a)).re)
      ≤∫t in a..b,Ewall g c (X t) (Y t) (Z t) (Xp t) (Yp t) (Zp t):=by
  have Fcont:Continuous (fun t↦(W c (X t) (Y t) (Z t)).re):=
    continuous_iff_continuousAt.mpr (fun t↦(W_re_D c (HX t) (HY t) (HZ t)).continuousAt)
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le AB Fcont.continuousOn
      (fun t _↦W_re_D c (HX t) (HY t) (HZ t)) JW
  have P:=intervalIntegral.integral_mono_on AB (JW.const_mul (-(4*Real.sqrt 2/g^2))) JE
    (fun t _↦pointwise_bound G c (X t) (Y t) (Z t) (Xp t) (Yp t) (Zp t))
  rw [intervalIntegral.integral_const_mul,J] at P
  exact P

theorem global_wall_bound{g:ℝ}(G:0<g)(c:ℂ)
    (X Y Z Xp Yp Zp:ℝ→RankJumpNahm.M k)
    (HX:∀t,Jet t X (Xp t))(HY:∀t,Jet t Y (Yp t))(HZ:∀t,Jet t Z (Zp t))
    (JE:Integrable (fun t↦Ewall g c (X t) (Y t) (Z t) (Xp t) (Yp t) (Zp t)))
    (JW:Integrable (fun t↦flux c (X t) (Y t) (Z t) (Xp t) (Yp t) (Zp t)))
    {u v:ℝ}(U:Tendsto (fun t↦(W c (X t) (Y t) (Z t)).re) atBot (𝓝 u))
    (V:Tendsto (fun t↦(W c (X t) (Y t) (Z t)).re) atTop (𝓝 v)):
    -(4*Real.sqrt 2/g^2)*(v-u)≤∫t,Ewall g c (X t) (Y t) (Z t) (Xp t) (Yp t) (Zp t):=by
  have J:=integral_of_hasDerivAt_of_tendsto (fun t↦W_re_D c (HX t) (HY t) (HZ t)) JW U V
  have P:=integral_mono (JW.const_mul (-(4*Real.sqrt 2/g^2))) JE
    (fun t↦pointwise_bound G c (X t) (Y t) (Z t) (Xp t) (Yp t) (Zp t))
  rw [integral_const_mul,J] at P
  exact P
#print axioms W_D
#print axioms finite_wall_bound
#print axioms global_wall_bound
end AdS5CFT4.Localization.N1StarWall
