import AdS5CFT4.Moduli.CoulombKineticSpecial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Fixed-time minimum of the actual commuting kinetic action on
labelled C¹ lifts, whose terminal labels may be permuted. Use
actual FTC, the measured square gap, and an explicit affine
vacuum path (allowed to pass through collision strata). -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombKinetic
open Matrix Finset Set MeasureTheory CoulombDistance
open scoped Matrix BigOperators

structure Lift {N:ℕ}(T:ℝ)(x y:Positions N)(σ:Equiv.Perm (Fin N)) where
  position : ℝ→Positions N
  velocity : ℝ→Positions N
  start : position 0=x
  finish : ∀a I,position T a I=y (σ a) I
  jet : ∀t a I,HasDerivAt (fun s=>position s a I) (velocity t a I) t
  continuity : ∀a I,Continuous (fun t=>velocity t a I)

def action {N:ℕ}(g T:ℝ)(V:ℝ→Positions N):ℝ:=∫t in 0..T,flatEnergy g (V t)

theorem scalar_least {T:ℝ}(Tp:0<T)(f V:ℝ→ℝ)(d:∀t,HasDerivAt f (V t) t)(C:Continuous V):
    (f T-f 0)^2/T≤∫t in 0..T,(V t)^2:=by
  let m:ℝ:=(f T-f 0)/T
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T)
    (fun t _=>d t) (C.intervalIntegrable 0 T)
  have H:0≤∫t in 0..T,(V t-m)^2:=intervalIntegral.integral_nonneg Tp.le fun _ _=>sq_nonneg _
  simp_rw [show ∀t,(V t-m)^2=(V t)^2-(2*m)*V t+m^2 by intro t;ring] at H
  rw [intervalIntegral.integral_add (f:=fun t:ℝ=>V t^2-2*m*V t) (g:=fun _=>m^2) (((C.pow 2).sub (C.const_mul (2*m))).intervalIntegrable 0 T)
    (continuous_const.intervalIntegrable 0 T),intervalIntegral.integral_sub
    (f:=fun t:ℝ=>V t^2) (g:=fun t:ℝ=>2*m*V t)
    ((C.pow 2).intervalIntegrable _ _) ((C.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,I,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  have E:(f T-f 0)^2/T=2*m*(f T-f 0)-T*m^2:=by
    unfold m;field_simp [Tp.ne'];ring
  linarith

theorem action_expand {N:ℕ}(g T:ℝ)(V:ℝ→Positions N)(C:∀a I,Continuous (fun t=>V t a I)):
    action g T V=(∑I,∑a,∫t in 0..T,(V t a I)^2)/(2*g^2):=by
  unfold action flatEnergy flatNumerator
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (f:=fun I:Fin 6=>fun t:ℝ=>∑a:Fin N,(V t a I)^2) (fun I _=>
    (continuous_finsetSum _ (fun a _=>(C a I).pow 2)).intervalIntegrable _ _)]
  congr 1
  apply sum_congr rfl
  intro I _
  exact intervalIntegral.integral_finsetSum (f:=fun a:Fin N=>fun t:ℝ=>(V t a I)^2) (fun a _=>(C a I).pow 2 |>.intervalIntegrable _ _)

theorem path_action_lower {N:ℕ}{T:ℝ}(Tp:0<T)(g:ℝ)(x y:Positions N)(σ:Equiv.Perm (Fin N))
    (P:Lift T x y σ):permCost x y σ/(2*g^2*T)≤action g T P.velocity:=by
  rw [action_expand g T _ P.continuity,show permCost x y σ/(2*g^2*T)=
    (permCost x y σ/T)/(2*g^2) by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold permCost pairCost
  simp_rw [sum_div]
  rw [sum_comm]
  apply sum_le_sum
  intro I _
  apply sum_le_sum
  intro a _
  have H:=scalar_least Tp (fun t=>P.position t a I) (fun t=>P.velocity t a I)
    (fun t=>P.jet t a I) (P.continuity a I)
  rw [P.start,P.finish] at H
  rwa [show (x a I-y (σ a) I)^2=(y (σ a) I-x a I)^2 by ring]

def affineLift {N:ℕ}{T:ℝ}(Tp:0<T)(x y:Positions N)(σ:Equiv.Perm (Fin N)):Lift T x y σ where
  position t a I:=x a I+t/T*(y (σ a) I-x a I)
  velocity _ a I:=(y (σ a) I-x a I)/T
  start:=by funext a I;simp
  finish:=by intro a I;field_simp [Tp.ne'];ring
  jet:=by
    intro t a I
    apply ((((hasDerivAt_id t).div_const T).mul_const (y (σ a) I-x a I)).const_add (x a I)).congr_deriv
    ring
  continuity:=fun _ _=>continuous_const

theorem affine_action {N:ℕ}{T:ℝ}(Tp:0<T)(g:ℝ)(x y:Positions N)(σ:Equiv.Perm (Fin N)):
    action g T (affineLift Tp x y σ).velocity=permCost x y σ/(2*g^2*T):=by
  unfold action flatEnergy flatNumerator permCost pairCost
  change (∫ _t:ℝ in 0..T,((∑I,∑a,((y (σ a) I-x a I)/T)^2)/(2*g^2)))=_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  simp_rw [div_pow,←sum_div]
  rw [sum_comm (f:=fun I:Fin 6=>fun a:Fin N=>(y (σ a) I-x a I)^2)]
  simp_rw [show ∀a:Fin N,∀I:Fin 6,(y (σ a) I-x a I)^2=(x a I-y (σ a) I)^2 by intros;ring]
  by_cases hg:g=0
  · simp [hg]
  · field_simp [Tp.ne',hg] <;>ring

theorem true_path_minimum {N:ℕ}{T:ℝ}(Tp:0<T)(g:ℝ)(x y:Positions N):
    ∃σ:Equiv.Perm (Fin N),
      (∀U:UnitaryColor N,permCost x y σ≤gaugeCost (diagonalScalars x) (diagonalScalars y) U) ∧
      IsLeast {e:ℝ|∃(τ:Equiv.Perm (Fin N))(P:Lift T x y τ),e=action g T P.velocity}
        (permCost x y σ/(2*g^2*T)):=by
  obtain ⟨σ,hm,hu,_⟩:=minimum_assignment x y
  refine ⟨σ,hu,?_,?_⟩
  · exact ⟨σ,affineLift Tp x y σ,(affine_action Tp g x y σ).symm⟩
  · intro e he
    obtain ⟨τ,P,rfl⟩:=he
    exact (div_le_div_of_nonneg_right (hm τ) (by positivity)).trans (path_action_lower Tp g x y τ P)

theorem lift_actual_vacuum {N:ℕ}(T g:ℝ)(x y:Positions N)(σ:Equiv.Perm (Fin N))
    (P:Lift T x y σ)(t:ℝ)(hg:g≠0):
    scalarPotential g (diagonalScalars (P.position t))=0 ∧
    gauss (P.position t) (P.velocity t) 0 0=0 ∧
    energy g (P.position t) (P.velocity t) 0 0=flatEnergy g (P.velocity t):=by
  have G:gauss (P.position t) (P.velocity t) 0 0=0:=by
    rw [gauss_iff_residual];intro a b _;simp
  refine ⟨(scalarPotential_zero_iff hg (diagonalScalars_hermitian (P.position t))).mpr
    (fun I J=>Matrix.commute_diagonal _ _),G, (energy_equal_iff_gauss hg _ _ _ _).mpr G⟩

theorem lift_entry_jet {N:ℕ}{T:ℝ}{x y:Positions N}{σ:Equiv.Perm (Fin N)}
    (P:Lift T x y σ)(t:ℝ)(I:Fin 6)(a b:Fin N):
    HasDerivAt (fun s:ℝ=>diagonalScalars (P.position s) I a b)
      (diagonalScalars (P.velocity t) I a b) t:=by
  by_cases h:a=b
  · subst b;simpa [diagonalScalars] using (P.jet t a I).ofReal_comp
  · simpa [diagonalScalars,Matrix.diagonal_apply_ne _ h] using hasDerivAt_const t (0:ℂ)

#print axioms scalar_least
#print axioms true_path_minimum
#print axioms lift_actual_vacuum
#print axioms lift_entry_jet
end AdS5CFT4.Moduli.CoulombKinetic
