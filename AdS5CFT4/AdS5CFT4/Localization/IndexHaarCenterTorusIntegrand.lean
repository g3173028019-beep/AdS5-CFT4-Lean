import AdS5CFT4.Localization.IndexHaarCenterCover
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Actual physical center-neutral Weyl integrand on the compact
torus: the Vandermonde norm and all integer winding trace norms are
literally invariant under common phase. No density factor changes
under the normalized finite cover. -/
namespace AdS5CFT4.Localization.IndexHaarStable.CenterTorus
open MeasureTheory Finset Filter Complex SchurGas
open scoped Topology
noncomputable section

def tphase(x:C):ℂ:=((AddCircle.toCircle x):Circle)
theorem phase_mk(x:ℝ):tphase ((x:ℝ):C)=phase x:=by
  unfold tphase
  rw [AddCircle.toCircle_apply_mk,Circle.coe_exp]
  simp [phase]
theorem tphase_mul(x y:C):tphase (x+y)=tphase x*tphase y:=by
  unfold tphase;rw [AddCircle.toCircle_add,Circle.coe_mul]
theorem tphase_norm(x:C):‖tphase x‖=1:=Circle.norm_coe _
@[fun_prop] theorem tphase_cont:Continuous tphase:=by
  exact (continuous_subtype_val.comp AddCircle.continuous_toCircle)

def ttraceSquare {n:ℕ}(i:ℕ)(x:Torus n):ℝ:=‖∑j:Fin n,tphase (x j)^(i+1)‖^2
def tdensity {n:ℕ}(x:Torus n):ℝ:=‖(Matrix.vandermonde (fun j=>tphase (x j))).det‖^2/(n.factorial:ℝ)
def texponent {n:ℕ}(c:ℕ→ℝ)(x:Torus n):ℝ:=∑'i,c i*(ttraceSquare i x-1)/((i+1:ℕ):ℝ)
def tintegrand {n:ℕ}(c:ℕ→ℝ)(x:Torus n):ℝ:=tdensity x*Real.exp (texponent c x)

theorem square_invariant {n:ℕ}(i:ℕ)(x:Torus n)(θ:C):
    ttraceSquare i (translate x θ)=ttraceSquare i x:=by
  unfold ttraceSquare translate
  simp_rw [tphase_mul,mul_pow,←sum_mul,norm_mul,norm_pow,tphase_norm,one_pow,mul_one]

theorem density_invariant {n:ℕ}(x:Torus n)(θ:C):
    tdensity (translate x θ)=tdensity x:=by
  unfold tdensity translate
  simp_rw [Matrix.det_vandermonde,tphase_mul,←sub_mul]
  simp only [norm_prod,norm_mul,tphase_norm,mul_one]

theorem integral_invariant {n:ℕ}(c:ℕ→ℝ)(x:Torus n)(θ:C):
    tintegrand c (translate x θ)=tintegrand c x:=by
  unfold tintegrand texponent
  simp_rw [density_invariant,square_invariant]

theorem ttrace_cont(n i:ℕ):Continuous (ttraceSquare (n:=n) i):=by
  unfold ttraceSquare;fun_prop (disch:=exact tphase_cont)
theorem tdensity_cont(n:ℕ):Continuous (tdensity (n:=n)):=by
  unfold tdensity
  simp_rw [Matrix.det_vandermonde]
  fun_prop (disch:=exact tphase_cont)
theorem tintegrand_meas(n:ℕ)(c:ℕ→ℝ):Measurable (tintegrand (n:=n) c):=by
  have F:Measurable (texponent (n:=n) c):=by
    unfold texponent
    exact Measurable.tsum (fun i=>
      (measurable_const.mul ((ttrace_cont n i).measurable.sub measurable_const)).div_const _)
  exact (tdensity_cont n).measurable.mul (Real.continuous_exp.measurable.comp F)

def roll {n:ℕ}(x:Fin n→ℝ):Torus n:=fun i=>(x i:C)

theorem roll_preserves(n:ℕ):MeasurePreserving (roll (n:=n)) (angles n) volume:=by
  exact measurePreserving_pi (fun _=>SchurGas.circle) (fun _:Fin n=>volume)
    (fun _=>by simpa [SchurGas.circle] using UnitAddCircle.measurePreserving_mk 0)

theorem integrand_roll {n:ℕ}(c:ℕ→ℝ)(x:Fin n→ℝ):
    tintegrand c (roll x)=realDensity x*Real.exp (adjointExponent c x):=by
  unfold tintegrand tdensity texponent ttraceSquare realDensity ordinaryVander adjointExponent traceSquare IndexHaar.holD roll
  simp_rw [phase_mk]

theorem original_torus_read(n:ℕ)(c:ℕ→ℝ):
    centerSubtractedIndex n c=∫x:Torus n,tintegrand c x:=by
  unfold centerSubtractedIndex
  rw [←(roll_preserves n).map_eq,integral_map (roll_preserves n).measurable.aemeasurable (tintegrand_meas n c).aestronglyMeasurable]
  simp_rw [integrand_roll]

theorem determinant_one_angular_integral(n:ℕ)(c:ℕ→ℝ):
    centerSubtractedIndex (n+1) c=∫s:Torus n,tintegrand c (special s):=by
  rw [original_torus_read]
  exact center_invariant_integral n (tintegrand c) (tintegrand_meas _ c) (integral_invariant c)

#print axioms integral_invariant
#print axioms determinant_one_angular_integral
end
end AdS5CFT4.Localization.IndexHaarStable.CenterTorus
