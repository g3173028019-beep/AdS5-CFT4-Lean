import AdS5CFT4.Perturbative.SpinLongWave
import AdS5CFT4.Perturbative.HopfSpinString
import AdS5CFT4.Perturbative.FastStringLimit

/-! # Independent gauge and string gradient energies for smooth closed profiles

For any smooth normalized spinor loop with a closed horizontal lift we build
the actual uniform Hopf-charge worldsheet Cauchy data, satisfy both Virasoro
constraints, and integrate the positive global-time density. Its large-spin
excess-energy functional equals that measured on the coherent one-loop
chain. This is an initial-data energy dictionary: global-in-time classical
evolution and general cyclic quantum projection are not asserted.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Filter Complex Real MeasureTheory
open scoped Topology BigOperators

def strain (u v : ℝ→Spinor) (x : ℝ) :=
  (∑ q : Fin 3,(dbloch (u x) (v x) q)^2)/(16*π^2)
def density (T J : ℝ) (u v : ℝ→Spinor) (x : ℝ) :=
  Real.sqrt (J^2+T^2*strain u v x)/T

theorem strain_pos (u v : ℝ→Spinor) (x : ℝ) : 0≤strain u v x := by unfold strain;positivity

theorem worldsheet_data {T J : ℝ} (t : 0<T) (j : 0<J) (u v : ℝ→Spinor)
    (unit : ∀ x,mag (u x)=1) (hor : ∀ x,(sip (u x) (v x)).im=0) (x : ℝ) :
    T*inner ℝ (s5 (phaseV 1 (u x))) (s5 (phaseV (J/T) (u x)))=J ∧
    inner ℝ (s5 (phaseV (J/T) (u x))) (s5 (v x))=0 ∧
    (density T J u v x)^2=inner ℝ (s5 (phaseV (J/T) (u x))) (s5 (phaseV (J/T) (u x)))+
         inner ℝ (s5 (v x)) (s5 (v x))/(2*π)^2 := by
  constructor
  · rw [spin_noether T (J/T) _ (unit x)];field_simp
  apply (initial_virasoro _ _ (unit x) (div_ne_zero j.ne' t.ne')).2
  refine ⟨hor x,?_⟩
  rw [density,div_pow,Real.sq_sqrt (by positivity [strain_pos u v x])]
  change _= (J/T)^2+strain u v x
  field_simp

theorem charge_integrals {T J : ℝ} (t : 0<T) (j : 0<J) (u v : ℝ→Spinor)
    (unit : ∀ x,mag (u x)=1) (hor : ∀ x,(sip (u x) (v x)).im=0) :
    (∫ x in 0..1,T*inner ℝ (s5 (phaseV 1 (u x))) (s5 (phaseV (J/T) (u x))))=J ∧
    (∫ x in 0..1,T*density T J u v x)=energy J (T^2) (strain u v) := by
  constructor
  · simp [(worldsheet_data t j u v unit hor _).1]
  · simp [density,energy];field_simp

theorem common_functional {T : ℝ} (t : 0<T) (u v : ℝ→Spinor) (unit : ∀ x,mag (u x)=1)
    (closed : u 1=u 0) (hor : ∀ x,(sip (u x) (v x)).im=0)
    (D : ∀ x b, HasDerivAt (fun z=>u z b) (v x b) x)
    (C : ∀ q,Continuous (fun x=>dbloch (u x) (v x) q)) :
    let target:=(∑ q : Fin 3,∫ x in 0..1,(dbloch (u x) (v x) q)^2)/(32*π^2)
    Tendsto (gauge u) atTop (𝓝 target) ∧
    Tendsto (fun n : ℕ=>(((n:ℝ)+2)/T^2)*
      ((∫ x in 0..1,T*density T ((n:ℝ)+2) u v x)-((n:ℝ)+2))) atTop (𝓝 target) := by
  dsimp only
  refine ⟨gauge_continuum _ unit closed _ (fun q x=>dbloch_deriv (D x) q) C,?_⟩
  have c : Continuous (strain u v) := by unfold strain;fun_prop
  have V:= (string_energy_limit _ c (strain_pos u v) (sq_pos_of_pos t)).comp (tendsto_add_atTop_nat 1)
  have E (n : ℕ) := (charge_integrals (J:=(n:ℝ)+2) t (by positivity) u v unit hor).2
  simp only [Function.comp_def,Nat.cast_add_one] at V
  have shift (n : ℕ) : (n:ℝ)+1+1=(n:ℝ)+2 := by ring
  simp only [shift] at V
  simp only [E]
  convert V using 2
  unfold strain
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (f:=fun q x=>(dbloch (u x) (v x) q)^2) (fun q _=>((C q).pow 2).intervalIntegrable _ _)]
  ring

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.worldsheet_data
#print axioms AdS5CFT4.Perturbative.LongWave.common_functional
