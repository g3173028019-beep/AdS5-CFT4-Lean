import AdS5CFT4.Perturbative.KonishiMirrorTower
import AdS5CFT4.Perturbative.KonishiGaugeGraphs
import AdS5CFT4.Perturbative.KonishiAsymptoticRoots

/-! # First actual finite-volume crossing of the planar Konishi spectrum

The physical length-four trace is distinct from the virtual mirror charge.
The convergent sum of the signed integrals of (67) corrects the *two*
asymptotic physical magnon energies. This entry point compares the actual
result to the independent four-dimensional chiral supergraph operator.
No assumption equates the two coefficients. Scope is g⁸ only. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Konishi
open Real Filter MeasureTheory PowerSeries

def rawTerm (n : ℕ) :=(∫ q:ℝ,raw ((n:ℝ)+1) (q^2))/(2*π)
theorem original_terms (n : ℕ) :
    Integrable (fun q:ℝ=>raw ((n:ℝ)+1) (q^2)) ∧ rawTerm n=(∫q:ℝ,kernel n q)/(2*π):=by
  have E:(fun q:ℝ=>raw ((n:ℝ)+1) (q^2))=ᵐ[volume]kernel n:=by
    cases n with
    | zero=>simpa using first_ae
    | succ k=>filter_upwards with q;change raw _ _=raw _ _;congr 1;push_cast;ring
  exact ⟨((mirror_integral n).1).congr E.symm,congrArg (fun x:ℝ=>x/(2*π)) (integral_congr_ae E)⟩

theorem original_tower : HasSum rawTerm wrap:=by
  rw [show rawTerm=(fun n:ℕ=>(∫q:ℝ,kernel n q)/(2*π)) from funext (fun n=>(original_terms n).2)];exact tower

theorem strict_correction : wrap≤ -3979944/31213 ∧ wrap<0:=by
  have h:=tower.neg
  have U (i : ℕ) : 0≤-((∫q:ℝ,kernel i q)/(2*π)):=neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (integral_nonpos (kernel_le i)) (by positivity))
  have Hz:=h.summable.le_tsum 0 (fun j _=>U j)
  rw [h.tsum_eq] at Hz
  have I:= (mirror_integral 0).2
  norm_num [value,pairVal,coreVal,c1,c2,c3,c4,scaleD,u,b,dm,f0,W] at I
  change -((∫q:ℝ,kernel 0 q)/(2*π))≤ -wrap at Hz
  constructor <;>linarith

def finite4 : ℝ := -2496+576*zeta 3-1440*zeta 5

/-- No postulated asymptotic energy: every admissible physical two-root
jet gives the same independent gauge coefficient after the real mirror sum. -/
theorem four_loop {x e G : ABA.Series} (x0 : coeff 0 x=3/4) (e0 : coeff 0 e=1)
    (G0 : coeff 0 G=72*zeta 3)
    (mass : ABA.jetEq 4 (e*e) (C 1+C 16*(X*x)))
    (bethe : ABA.jetEq 3 (ABA.quant x e) (X^3*G)) :
    2*coeff 1 e=12 ∧ 2*coeff 2 e= -48 ∧ 2*coeff 3 e=336 ∧
    2*coeff 4 e+∑' n,rawTerm n=finite4:=by
  obtain ⟨A,B,C,D⟩:=ABA.energy_coeff _ x0 e0 G0 mass bethe
  rw [A,B,C,D,original_tower.tsum_eq];unfold finite4 wrap;constructor <;>try norm_num
  ring

theorem full_trace_test {ι:Type*} [Fintype ι] [DecidableEq ι] {x e G : ABA.Series}
    (x0 : coeff 0 x=3/4) (e0 : coeff 0 e=1) (G0 : coeff 0 G=72*zeta 3)
    (mass : ABA.jetEq 4 (e*e) (C 1+C 16*(X*x)))
    (bethe : ABA.jetEq 3 (ABA.quant x e) (X^3*G)) (d : ℂ) :
    Chiral.graphAction (zeta 3) (zeta 5) (4*(zeta 3:ℂ)) (-4) d
       (fun s=>Chiral.delta s (Chiral.trWord (ι:=ι) (R:=ℂ))) =
      ((2*coeff 4 e+∑' n,rawTerm n : ℝ):ℂ) • Chiral.descendant:=by
  rw [(four_loop x0 e0 G0 mass bethe).2.2.2,Chiral.field_result];unfold finite4;push_cast;rfl

end AdS5CFT4.Perturbative.Konishi
#print axioms AdS5CFT4.Perturbative.Konishi.original_tower
#print axioms AdS5CFT4.Perturbative.Konishi.full_trace_test
