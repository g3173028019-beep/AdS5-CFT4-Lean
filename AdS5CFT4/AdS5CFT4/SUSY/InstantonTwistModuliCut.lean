import AdS5CFT4.SUSY.InstantonTwistModuliProjection
/-! Integrate the already computed genuine light-ray contours
over real instanton center and size. The three-insertion D
function uses the positive half line; the logarithmically
divergent two-insertion integral retains a positive size cut.
No unregulated divergent D66 is equated to a finite number. -/
noncomputable section
namespace AdS5CFT4.SUSY.InstantonTwist
open Finset Metric Set Complex MeasureTheory
open scoped Topology

def threeBareD(p q:E4)(Δ:ℕ):ℂ:=
 ∫ρ:ℝ in Ioi 0,∫x:E4,D6ΔΔDensity ρ x p q Δ
def threePhysicalProjection(p q:E4)(n:C4)(S Δ:ℕ):ℂ:=
 ∫ρ:ℝ in Ioi 0,∫x:E4,threeModuliProjected ρ x p q n S Δ
theorem actual_three_D_selection(p q:E4)(n:C4)(S Δ:ℕ):
 threePhysicalProjection p q n S Δ=if S=2 then 6*threeBareD p q Δ else 0:=by
 by_cases hs:S=2
 · rw [if_pos hs,threePhysicalProjection,threeBareD,←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioi
   intro ρ hρ
   change (∫x:E4,threeModuliProjected ρ x p q n S Δ)=6*(∫x:E4,D6ΔΔDensity ρ x p q Δ)
   rw [←integral_const_mul]
   apply integral_congr_ae
   filter_upwards [] with x
   exact (actual_three_moduli_projection ρ x p q n S Δ hρ).trans (if_pos hs)
 · rw [if_neg hs,threePhysicalProjection]
   have H:(∫ρ:ℝ in Ioi 0,∫x:E4,threeModuliProjected ρ x p q n S Δ)=∫ρ:ℝ in Ioi 0,(0:ℂ):=by
     apply setIntegral_congr_fun measurableSet_Ioi
     intro ρ hρ
     calc _=∫x:E4,(0:ℂ):=by
            apply integral_congr_ae
            filter_upwards [] with x
            exact (actual_three_moduli_projection ρ x p q n S Δ hρ).trans (if_neg hs)
          _=0:=integral_zero _ _
   rw [H,integral_zero]

def twoBareCut(y:E4)(s:Set ℝ):ℂ:=∫ρ:ℝ in s,∫x:E4,D66Density ρ x y
def twoPhysicalCut(y:E4)(n:C4)(S T:ℕ)(s:Set ℝ):ℂ:=
 ∫ρ:ℝ in s,∫x:E4,twoModuliProjected ρ x y n S T
theorem actual_two_D_selection(y:E4)(n:C4)(S T:ℕ)(s:Set ℝ)(hs:MeasurableSet s)
    (hp:s⊆Ioi (0:ℝ)):
 twoPhysicalCut y n S T s=if S=2∧T=2 then 36*twoBareCut y s else 0:=by
 by_cases E:S=2∧T=2
 · rw [if_pos E,twoPhysicalCut,twoBareCut,←integral_const_mul]
   apply setIntegral_congr_fun hs
   intro ρ hρ
   change (∫x:E4,twoModuliProjected ρ x y n S T)=36*(∫x:E4,D66Density ρ x y)
   rw [←integral_const_mul]
   apply integral_congr_ae
   filter_upwards [] with x
   exact (actual_two_moduli_projection ρ x y n S T (hp hρ)).trans (if_pos E)
 · rw [if_neg E,twoPhysicalCut]
   have H:(∫ρ:ℝ in s,∫x:E4,twoModuliProjected ρ x y n S T)=∫ρ:ℝ in s,(0:ℂ):=by
     apply setIntegral_congr_fun hs
     intro ρ hρ
     calc _=∫x:E4,(0:ℂ):=by
            apply integral_congr_ae
            filter_upwards [] with x
            exact (actual_two_moduli_projection ρ x y n S T (hp hρ)).trans (if_neg E)
          _=0:=integral_zero _ _
   rw [H,integral_zero]
theorem actual_two_cutoff_selection(y:E4)(n:C4)(S T:ℕ)(ε R:ℝ)(hε:0<ε):
 twoPhysicalCut y n S T (Icc ε R)=if S=2∧T=2 then 36*twoBareCut y (Icc ε R) else 0:=
 actual_two_D_selection y n S T _ measurableSet_Icc (fun ρ hρ=>lt_of_lt_of_le hε hρ.1)
#print axioms actual_three_D_selection
#print axioms actual_two_cutoff_selection
end AdS5CFT4.SUSY.InstantonTwist
