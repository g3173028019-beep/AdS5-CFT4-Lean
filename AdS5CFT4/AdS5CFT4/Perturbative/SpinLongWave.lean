import AdS5CFT4.Perturbative.SpinContinuumGrid
import AdS5CFT4.Perturbative.SpinBlochBond

/-! # The three-component continuum Dirichlet functional from the one-loop row

In unit period x=σ/(2π), the normalized observable J <D₂> / λ
tends to (32π²)⁻¹ ∫ |∂ₓn|². The bond at the seam is included by periodic
closure of the spinor, and the computation is for the coherent product in
the unconstrained spin space. Separate cyclic projection is necessary in
general; it was performed exactly for the circular family.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Finset Complex Filter
open scoped BigOperators Topology
set_option linter.unusedSimpArgs false

def sample (u : ℝ→Spinor) (n : ℕ) (i : Fin (n+2)) : Spinor := u (site (n+1) i.val)
def gauge (u : ℝ→Spinor) (n : ℕ) : ℝ :=
  ((n:ℝ)+2)/(8*Real.pi^2) * ∑ i : Fin (n+2), (bondElement (sample u n) i (finRotate (n+2) i)).re

theorem shifted_value (u : ℝ→Spinor) (period : u 1=u 0) (n : ℕ) (i : Fin (n+2)) :
    sample u n (finRotate (n+2) i)=u (site (n+1) (i.val+1)) := by
  unfold sample
  rw [coe_finRotate]
  split
  next h=>
    subst i
    simp only [site,Nat.cast_zero,zero_mul,Fin.val_last]
    rw [Nat.cast_add_one,dx_total,period]
  next h=>rfl

theorem gauge_grid (u : ℝ→Spinor) (hu : ∀ x,mag (u x)=1) (period : u 1=u 0) (n : ℕ) :
    gauge u n = (∑ q : Fin 3, chordSum (fun x=>bloch (u x) q) (n+1))/(32*Real.pi^2) := by
  have ne (i : Fin (n+2)) : i≠finRotate (n+2) i := by
    intro h
    have v:=congrArg Fin.val h
    rw [coe_finRotate] at v
    split at v
    next e=>simp [e] at v
    next e=>omega
  have E (i : Fin (n+2)) :
    (bondElement (sample u n) i (finRotate (n+2) i)).re=
    (∑ q : Fin 3,(bloch (u (site (n+1) (i.val+1))) q-bloch (u (site (n+1) i.val)) q)^2)/4 := by
    rw [exact_bloch_bond (sample u n) (fun i=>hu _) (ne i),Complex.ofReal_re,shifted_value u period]
    simp only [sample]
    congr 1; apply Finset.sum_congr rfl;intro q _;ring
  unfold gauge
  simp only [E,←Finset.sum_div]
  rw [Finset.sum_comm]
  have a:=dx_total (n+1)
  have pos:dx (n+1)≠0:=(dx_pos _).ne'
  have factor (y : ℝ) : dx (n+1)*(y/dx (n+1))^2=((n:ℝ)+2)*y^2 := by
    have t : ((n:ℝ)+2)*dx (n+1)=1 := by push_cast at a;linear_combination a
    field_simp [pos];linear_combination -y^2*t
  let f (j : ℕ) (q : Fin 3) := (bloch (u (site (n+1) (j+1))) q-bloch (u (site (n+1) j)) q)^2
  have B (q : Fin 3) : (∑ i : Fin (n+2),f i.val q)=∑ j ∈ range (n+2),f j q :=
    Fin.sum_univ_eq_sum_range (fun j=>f j q) _
  change ((n:ℝ)+2)/(8*Real.pi^2)*((∑ q : Fin 3,∑ i : Fin (n+2),f i.val q)/4)=_
  simp only [chordSum,factor,←Finset.mul_sum,B]
  change _ = ((n:ℝ)+2)*(∑ q : Fin 3,∑ j ∈ range (n+2),f j q)/(32*Real.pi^2)
  ring

theorem gauge_continuum (u : ℝ→Spinor) (hu : ∀ x,mag (u x)=1) (period : u 1=u 0)
    (v : Fin 3→ℝ→ℝ) (D : ∀ q x,HasDerivAt (fun t=>bloch (u t) q) (v q x) x)
    (C : ∀ q,Continuous (v q)) :
    Tendsto (gauge u) atTop (𝓝 ((∑ q : Fin 3,∫ x in 0..1,(v q x)^2)/(32*Real.pi^2))) := by
  simp only [funext (gauge_grid u hu period)]
  apply Filter.Tendsto.div_const
  exact tendsto_finsetSum _ fun q _=>(chord_limit _ _ (D q) (C q)).comp (tendsto_add_atTop_nat 1)

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.gauge_continuum
