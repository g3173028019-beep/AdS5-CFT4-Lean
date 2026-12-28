import AdS5CFT4.Gauge.HotShearGeometry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Real homogeneous volume-preserving boundary metric strain
ds²=−dt²+exp(β(t))dx²+exp(−β(t))dy²+dz². The time-dependent
metric is an external geometric source, not a scalar coupling.
Compute actual Christoffel, shear and covariant energy Ward from
this literal metric. First-order Landau stress is the conventional
hydrodynamic constitutive input. -/
noncomputable section
namespace AdS5CFT4.Gauge.Strain
open Real Matrix
open scoped BigOperators
abbrev Ix:=Fin 4
abbrev Sp:=Fin 3
def σ:Sp→ℝ:=HotShear.σ
def spaceG(β:ℝ)(i:Sp):ℝ:=exp (σ i*β)
def met(β:ℝ)(i j:Ix):ℝ:=if i=j then ![-1,spaceG β 0,spaceG β 1,spaceG β 2] i else 0
def inv(β:ℝ)(i j:Ix):ℝ:=if i=j then ![-1,(spaceG β 0)⁻¹,(spaceG β 1)⁻¹,(spaceG β 2)⁻¹] i else 0
def metricD(β d:ℝ)(i j k:Ix):ℝ:= if i=0∧j=k then ![0,σ 0*d*spaceG β 0,σ 1*d*spaceG β 1,σ 2*d*spaceG β 2] j else 0
def conn(β d:ℝ)(i j k:Ix):ℝ:=∑a:Ix,inv β i a/2*(metricD β d j a k+metricD β d k a j-metricD β d a j k)
def symbols(β d:ℝ)(i j k:Ix):ℝ:=
    if i=0∧j=k then ![0,σ 0*d*spaceG β 0/2,σ 1*d*spaceG β 1/2,σ 2*d*spaceG β 2/2] j
    else if j=0∧i=k then ![0,σ 0*d/2,σ 1*d/2,σ 2*d/2] i
    else if k=0∧i=j then ![0,σ 0*d/2,σ 1*d/2,σ 2*d/2] i else 0
theorem sigma_trace:∑i:Sp,σ i=0:=by norm_num [σ,HotShear.σ,Fin.sum_univ_succ]
theorem sigma_square:∑i:Sp,(σ i)^2=2:=by norm_num [σ,HotShear.σ,Fin.sum_univ_succ]
theorem actual_space_jets {β:ℝ→ℝ}{t d:ℝ}(D:HasDerivAt β d t)(i:Sp):
    HasDerivAt (fun s=>spaceG (β s) i) (σ i*d*spaceG (β t) i) t:=by unfold spaceG;exact ((D.const_mul (σ i)).exp).congr_deriv (by ring)
theorem actual_inverse(β:ℝ)(i j:Ix):
    (∑k:Ix,met β i k*inv β k j)=if i=j then 1 else 0:=by
  fin_cases i <;>fin_cases j <;>norm_num [met,inv,spaceG,σ,HotShear.σ,Fin.sum_univ_succ] <;>field_simp [exp_ne_zero]
theorem actual_connection(β d:ℝ)(i j k:Ix):conn β d i j k=symbols β d i j k:=by
  fin_cases i <;>fin_cases j <;>fin_cases k <;>
    norm_num [conn,symbols,inv,metricD,σ,HotShear.σ,spaceG,Fin.sum_univ_succ] <;>field_simp [exp_ne_zero] <;>ring
theorem actual_volume(β:ℝ):
    (∏i:Sp,spaceG β i)=1:=by
  norm_num [Fin.prod_univ_succ,spaceG,σ,HotShear.σ,exp_neg,exp_ne_zero]
def stress(β d E P η:ℝ)(i j:Ix):ℝ:=if i=j then ![E,(P-η*σ 0*d)/spaceG β 0,(P-η*σ 1*d)/spaceG β 1,(P-η*σ 2*d)/spaceG β 2] i else 0
def divergence(β d E P η Ed:ℝ)(j:Ix):ℝ:=
    (if j=0 then Ed else 0)+∑i:Ix,∑k:Ix,
      (conn β d i i k*stress β d E P η k j+conn β d j i k*stress β d E P η i k)
theorem actual_stress_divergence(β d E P η Ed:ℝ)(j:Ix):
    divergence β d E P η Ed j=if j=0 then Ed-η*d^2 else 0:=by
  unfold divergence
  simp_rw [actual_connection]
  fin_cases j <;>norm_num [symbols,stress,spaceG,σ,HotShear.σ,Fin.sum_univ_succ] <;>
    field_simp [exp_ne_zero] <;>ring
theorem actual_work_identity(β d E P η Ed:ℝ):
    (∀j:Ix,divergence β d E P η Ed j=0) ↔ Ed=η*d^2:=by
  constructor
  · intro H
    have Q:=H 0
    rw [actual_stress_divergence] at Q
    simpa [sub_eq_zero] using Q
  · intro H j
    rw [actual_stress_divergence,H,sub_self]
    split <;>rfl
def mixedShear(d:ℝ)(i j:Sp):ℝ:=if i=j then σ i*d/2 else 0
theorem actual_boundary_shear(β d:ℝ)(i j:Sp):conn β d i.succ 0 j.succ=mixedShear d i j:=by
  rw [actual_connection]
  fin_cases i <;>fin_cases j <;>norm_num [symbols,mixedShear]
theorem actual_shear_expansion(d:ℝ):
    (∑i:Sp,mixedShear d i i)=0∧(∑i:Sp,∑j:Sp,(mixedShear d i j)^2)=d^2/2:=by
  norm_num [mixedShear,σ,HotShear.σ,Fin.sum_univ_succ]
  constructor <;>ring
#print axioms actual_connection
#print axioms actual_work_identity
#print axioms actual_boundary_shear
end AdS5CFT4.Gauge.Strain
