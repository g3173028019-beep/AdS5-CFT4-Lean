import AdS5CFT4.Moduli.D3DoubleSpin
import AdS5CFT4.SUSY.ZaremboSpin
/-! Actual chiral Spin(10) restriction in the two active
planes of the mixed background. The four active labels
may be chosen as spatial 1,2,3 and internal scalar 5;
the fifth oscillator still imposes ten-dimensional chirality,
giving actual multiplicity four for each pair of signs.
-/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger.MixedSpin
open Real Matrix Finset AdS5CFT4.SUSY.Zarembo AdS4CFT3.HopfClifford
open scoped BigOperators
abbrev Chiral:Type:={s:S10 // parity s.1*occ s.2=1}
def basis(j:Chiral):V:=fun s=>if s=j.1 then 1 else 0
def actualGenerator(a b:ℝ):EndV:=(a:ℂ) • P 0+(b:ℂ) • P 1
def chiralMatrix(a b:ℝ):Matrix Chiral Chiral ℂ:=fun i j=>actualGenerator a b (basis j) i.1
def weight(a b:ℝ)(i:Chiral):ℝ:=a*(occupancy 0 i.1.1:ℝ)+b*(occupancy 1 i.1.1:ℝ)
theorem actual_positive_chiral_basis(j:Chiral):chir (basis j)=basis j:=by
  funext ⟨s,t⟩
  rw [chir_read]
  by_cases e:(s,t)=j.1
  · have h:parity s*occ t=1:=by
      have J:=j.2
      rw [←e] at J
      exact J
    have h':(parity s:ℂ)*(occ t:ℂ)=1:=by exact_mod_cast h
    rw [h',one_mul]
  · simp [basis,e]
theorem actual_chiral_diagonal(a b:ℝ):chiralMatrix a b=diagonal (fun i=> (weight a b i:ℂ)):=by
  ext i j
  unfold chiralMatrix actualGenerator
  change (a:ℂ)*P 0 (basis j) (i.1.1,i.1.2)+(b:ℂ)*P 1 (basis j) (i.1.1,i.1.2)=_
  rw [P_read,P_read]
  unfold basis weight
  rw [diagonal_apply]
  by_cases h:i=j
  · subst j
    simp [mul_assoc]
  · have e:i.1≠j.1:=fun h' => h (Subtype.ext h')
    simp [h,e]
def sector(x y:Bool):Finset Chiral:=
    univ.filter (fun s=>decide (0∈s.1.1)=x ∧ decide (1∈s.1.1)=y)
theorem actual_sector_card(x y:Bool):(sector x y).card=4:=by
  cases x <;>cases y <;>decide
theorem sector_sum(a b:ℝ)(x y:Bool):
    (∑i:Chiral,if decide (0∈i.1.1)=x ∧ decide (1∈i.1.1)=y then
      exp (a*(occ x:ℝ)+b*(occ y:ℝ)) else 0)=4*exp (a*(occ x:ℝ)+b*(occ y:ℝ)):=by
  rw [←Finset.sum_filter]
  change (∑i∈sector x y,exp (a*(occ x:ℝ)+b*(occ y:ℝ)))=_
  rw [Finset.sum_const,actual_sector_card]
  simp [nsmul_eq_mul]
theorem actual_chiral_real_heat(a b:ℝ):
    (∑i:Chiral,exp (weight a b i))=16*cosh a*cosh b:=by
  have E(i:Chiral):exp (weight a b i)=
    (if decide (0∈i.1.1)=false ∧ decide (1∈i.1.1)=false then exp (a*(occ false:ℝ)+b*(occ false:ℝ)) else 0)+
    (if decide (0∈i.1.1)=false ∧ decide (1∈i.1.1)=true then exp (a*(occ false:ℝ)+b*(occ true:ℝ)) else 0)+
    (if decide (0∈i.1.1)=true ∧ decide (1∈i.1.1)=false then exp (a*(occ true:ℝ)+b*(occ false:ℝ)) else 0)+
    (if decide (0∈i.1.1)=true ∧ decide (1∈i.1.1)=true then exp (a*(occ true:ℝ)+b*(occ true:ℝ)) else 0):=by
    by_cases h0:0∈i.1.1 <;> by_cases h1:1∈i.1.1 <;> simp [weight,occupancy,occ,h0,h1]
  simp_rw [E]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
  rw [sector_sum,sector_sum,sector_sum,sector_sum]
  simp [occ,Real.exp_add,Real.cosh_eq]
  ring
theorem actual_chiral_spin_heat(a b:ℝ):
    (NormedSpace.exp (chiralMatrix a b)).trace=((16*cosh a*cosh b:ℝ):ℂ):=by
  rw [actual_chiral_diagonal,Matrix.exp_diagonal,Matrix.trace_diagonal]
  simp only [Pi.coe_exp,←Complex.exp_eq_exp_ℂ,←Complex.ofReal_exp,←Complex.ofReal_sum,actual_chiral_real_heat]
/-- The vector consists of the two actual active skew blocks of
the dimensionally reduced two-form and six spectator directions.
The original background-field Gaussian vector/ghost/squared
fermion weights are the same prescription as in D3DoubleSpin. -/
def mixedTrace(a b:ℝ):ℝ:=
    ((NormedSpace.exp (vSpin (2*a))).trace+(NormedSpace.exp (vSpin (2*b))).trace+
      (∑_:Fin 6,(1:ℂ))-(∑_:Fin 2,(1:ℂ))-(NormedSpace.exp (chiralMatrix a b)).trace/2).re
theorem actual_mixed_spin_trace(a b:ℝ):mixedTrace a b=doubleTrace a b:=by
  unfold mixedTrace doubleTrace
  rw [actual_chiral_spin_heat,four_spin_heat]
  simp <;>ring
#print axioms actual_positive_chiral_basis
#print axioms actual_chiral_spin_heat
#print axioms actual_mixed_spin_trace
end AdS5CFT4.Moduli.Schwinger.MixedSpin
