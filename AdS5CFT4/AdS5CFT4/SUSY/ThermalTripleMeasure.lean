import AdS5CFT4.SUSY.ThermalTripleHSCountable
import AdS5CFT4.SUSY.ThermalLehmannFrequencyRead
/-! Ordered three-point thermal spectral data in the same actual discrete
orthonormal energy frame. Reference quadratic source traces at β/3
suffice for true two-sided Hilbert--Schmidt smearing β/6. Thus the
actual cyclic complex amplitude with equal imaginary-time separations
is absolutely summable, without any positivity of the triple product. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalTriple
open Real Complex MeasureTheory BigOperators Filter
open scoped Topology
open AdS5CFT4.SUSY.RadialDuhamel (smearSource actual_smeared_source_read)
open AdS5CFT4.SUSY.ThermalLehmann (oscillation oscillation_norm continuous_oscillation)

def reference(E:ℕ→ℝ)(β:ℝ)(A:Source):Prop:=
  Summable (fun p:ℕ×ℕ=>Real.exp (-(β/3)*E p.1)*‖A p.1 p.2‖^2)

structure Data where
  energy:ℕ→ℝ
  nonnegative:∀i,0≤energy i
  beta:ℝ
  beta_pos:0<beta
  finiteZ:Summable (fun i=>Real.exp (-beta*energy i))
  A:Source
  B:Source
  C:Source
  refA:reference energy beta A
  refB:reference energy beta B
  refC:reference energy beta C

def partition(d:Data):ℝ:=∑'i,Real.exp (-d.beta*d.energy i)

lemma partition_pos(d:Data):0<partition d:=
  (Real.exp_pos (-d.beta*d.energy 0)).trans_le
    (d.finiteZ.le_tsum 0 (fun _ _=>(Real.exp_pos _).le))

lemma actual_smear_reference(E:ℕ→ℝ)(G:∀i,0≤E i)(β:ℝ)(hβ:0<β)(A:Source)
    (R:reference E β A):HS (smearSource E (β/6) A):=by
  unfold HS
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) ?_ R
  intro p
  rw [actual_smeared_source_read,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow,pow_two (Real.exp _),←Real.exp_add,
    show -(β/6)*(E p.1+E p.2)+ -(β/6)*(E p.1+E p.2)=-(β/3)*(E p.1+E p.2) by ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have W:0≤(β/3)*E p.2:=mul_nonneg (by positivity) (G p.2)
  linarith [mul_add (-(β/3)) (E p.1) (E p.2)]

def smear(d:Data)(A:Source):Source:=smearSource d.energy (d.beta/6) A

def weight(d:Data)(p:Triple):ℂ:=cycle (smear d d.A) (smear d d.B) (smear d d.C) p/(partition d:ℂ)

theorem actual_weight_read(d:Data)(p:Triple):
    weight d p=(Real.exp (-(d.beta/3)*(d.energy p.1+d.energy p.2.1+d.energy p.2.2)):ℂ)*
      cycle d.A d.B d.C p/(partition d:ℂ):=by
  unfold weight cycle smear
  simp_rw [actual_smeared_source_read]
  have E:(Real.exp (-(d.beta/6)*(d.energy p.1+d.energy p.2.1)):ℂ)*
      (Real.exp (-(d.beta/6)*(d.energy p.2.1+d.energy p.2.2)):ℂ)*
      (Real.exp (-(d.beta/6)*(d.energy p.2.2+d.energy p.1)):ℂ)=
      (Real.exp (-(d.beta/3)*(d.energy p.1+d.energy p.2.1+d.energy p.2.2)):ℂ):=by
    rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←Real.exp_add,←Real.exp_add]
    congr 2;ring
  rw [←E]
  ring

theorem actual_weight_abs_summable(d:Data):Summable (fun p=>‖weight d p‖):=by
  unfold weight
  simp_rw [norm_div]
  apply Summable.div_const
  exact actual_triple_abs_summable _ _ _
    (actual_smear_reference _ d.nonnegative _ d.beta_pos _ d.refA)
    (actual_smear_reference _ d.nonnegative _ d.beta_pos _ d.refB)
    (actual_smear_reference _ d.nonnegative _ d.beta_pos _ d.refC)

def gap1(d:Data)(p:Triple):ℝ:=d.energy p.2.1-d.energy p.1
def gap2(d:Data)(p:Triple):ℝ:=d.energy p.2.2-d.energy p.2.1

def cell(d:Data)(p:Triple)(t u:ℝ):ℂ:=
  weight d p*oscillation (gap1 d p) t*oscillation (gap2 d p) u

def correlator(d:Data)(t u:ℝ):ℂ:=∑'p:Triple,cell d p t u

lemma cell_norm(d:Data)(p:Triple)(t u:ℝ):‖cell d p t u‖=‖weight d p‖:=by
  simp [cell,norm_mul,oscillation_norm]

theorem actual_correlator_abs(d:Data)(t u:ℝ):Summable (fun p=>‖cell d p t u‖):=by
  simpa only [cell_norm] using actual_weight_abs_summable d

#print axioms actual_smear_reference
#print axioms actual_weight_read
#print axioms actual_weight_abs_summable
end AdS5CFT4.SUSY.ThermalTriple
